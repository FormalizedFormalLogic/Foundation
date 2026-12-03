module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Stone
public import Foundation.FirstOrder.SetTheory.Filter.Uniform
public import Mathlib.Order.Heyting.Regular
public import Mathlib.Tactic.FinCases

/-!
# Complete Boolean algebras, complete subalgebras, quotients, and completions

This file develops completeness and completions for internal Boolean algebras over `Z` / `ZF`:
- Arbitrary joins (`IsBooleanJoin`), complete, `κ`-complete, and `σ`-complete Boolean algebras,
  ideals, and filters (`IsCompleteBooleanAlgebraOn`, `IsCardinalCompleteBooleanAlgebraOn`,
  `IsSigmaCompleteBooleanAlgebraOn`), plus interval completeness
  (`IsCompleteBooleanAlgebraOn.interval_isComplete`),
- Dense subalgebras (`IsDenseBooleanSubalgebraOn`), literal completions (`IsBooleanCompletionOn`),
  and lower cuts (`booleanLowerCut`),
- Complete subalgebras (`IsCompleteBooleanSubalgebraOn`, `completelyGeneratedBooleanSubalgebra`),
  complete homomorphisms and embeddings (`IsCompleteBooleanHomomorphism`,
  `IsCompleteBooleanEmbedding`),
- `κ`-complete quotient algebras (choice-free bound preservation for source families, and
  `IsCardinalCompleteBooleanAlgebraOn.quotient_exists` under `HasChoice`),
- Regular cuts of a preorder (`IsCutPreorderOn`, `IsRegularCut`, `regularCuts`, `cutHeyting`,
  `regularCuts_algebra`, `regularCuts_complete`), principal cuts of a Boolean algebra
  (`booleanPositive`, `principal_regular`),
- Choice-free existence (`exists_regularCut_completion`, `exists_completion`) and uniqueness up to
  unique isomorphism fixing the dense subalgebra (`exists_isomorphism`,
  `existsUnique_isomorphism`) of the completion of an internal Boolean algebra.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 7]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Completeness of Boolean algebras, ideals, and filters -/

section CompletenessZ

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- `b` is an upper bound of `H` in `B`. -/
def BooleanUpperBound (B m c z H b : V) : Prop :=
  b ∈ B ∧ ∀ a ∈ H, ⟨a, b⟩ₖ ∈ booleanOrder B m c z

/-- `b` is the least upper bound (join) of `H` in `B`. -/
def IsBooleanJoin (B m c z H b : V) : Prop :=
  BooleanUpperBound B m c z H b ∧
    ∀ d : V, BooleanUpperBound B m c z H d → ⟨b, d⟩ₖ ∈ booleanOrder B m c z

instance BooleanUpperBound.definable :
    Language.DefinableRel₆ ℒₛₑₜ (BooleanUpperBound (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun B m c z H b : V ↦
      b ∈ B ∧ ∀ a ∈ H, a ∈ B ∧ b ∈ B ∧ m ‘ ⟨a, c ‘ b⟩ₖ = z) := by zdef
  exact hd.of_iff fun v ↦ by simp only [BooleanUpperBound, mem_booleanOrder, booleanDifference]

instance IsBooleanJoin.definable : Language.DefinableRel₆ ℒₛₑₜ (IsBooleanJoin (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun B m c z H b : V ↦
      (b ∈ B ∧ ∀ a ∈ H, a ∈ B ∧ b ∈ B ∧ m ‘ ⟨a, c ‘ b⟩ₖ = z) ∧
      ∀ d : V, (d ∈ B ∧ ∀ a ∈ H, a ∈ B ∧ d ∈ B ∧ m ‘ ⟨a, c ‘ d⟩ₖ = z) →
        b ∈ B ∧ d ∈ B ∧ m ‘ ⟨b, c ‘ d⟩ₖ = z) := by zdef
  exact hd.of_iff fun v ↦ by
    simp only [IsBooleanJoin, BooleanUpperBound, mem_booleanOrder, booleanDifference]

/-- Complete Boolean algebra: every subset of `B` (including `∅`) has a join and a meet. -/
def IsCompleteBooleanAlgebraOn (B j m c z o : V) : Prop :=
  IsBooleanAlgebraOn B j m c z o ∧ ∀ H : V, H ⊆ B →
    (∃ b, IsBooleanJoin B m c z H b) ∧ (∃ b, IsBooleanMeet B m c z H b)

/-- `κ`-complete Boolean algebra: every subset of `B` of cardinality `< κ` has a join and meet. -/
def IsCardinalCompleteBooleanAlgebraOn (B j m c z o κ : V) : Prop :=
  IsBooleanAlgebraOn B j m c z o ∧ ∀ H : V, H ⊆ B → H <# κ →
    (∃ b, IsBooleanJoin B m c z H b) ∧ (∃ b, IsBooleanMeet B m c z H b)

/-- `σ`-complete Boolean algebra: every countable subset of `B` has a join and a meet. -/
def IsSigmaCompleteBooleanAlgebraOn (B j m c z o : V) : Prop :=
  IsBooleanAlgebraOn B j m c z o ∧ ∀ H : V, H ⊆ B → H ≤# (ω : V) →
    (∃ b, IsBooleanJoin B m c z H b) ∧ (∃ b, IsBooleanMeet B m c z H b)

/-- `κ`-complete Boolean ideal: closed under all existing joins of `< κ`-sized subfamilies. -/
def IsCardinalCompleteBooleanIdealOn (I B j m c z o κ : V) : Prop :=
  IsBooleanIdealOn I B j m c z o ∧ ∀ H : V, H ⊆ I → H <# κ →
    ∀ b, IsBooleanJoin B m c z H b → b ∈ I

/-- `κ`-complete Boolean filter: closed under all existing meets of `< κ`-sized subfamilies. -/
def IsCardinalCompleteBooleanFilterOn (F B j m c z o κ : V) : Prop :=
  IsBooleanFilterOn F B j m c z o ∧ ∀ H : V, H ⊆ F → H <# κ →
    ∀ b, IsBooleanMeet B m c z H b → b ∈ F

def IsSigmaCompleteBooleanIdealOn (I B j m c z o : V) : Prop :=
  IsBooleanIdealOn I B j m c z o ∧ ∀ H : V, H ⊆ I → H ≤# (ω : V) →
    ∀ b, IsBooleanJoin B m c z H b → b ∈ I

def IsSigmaCompleteBooleanFilterOn (F B j m c z o : V) : Prop :=
  IsBooleanFilterOn F B j m c z o ∧ ∀ H : V, H ⊆ F → H ≤# (ω : V) →
    ∀ b, IsBooleanMeet B m c z H b → b ∈ F

instance IsCompleteBooleanAlgebraOn.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsCompleteBooleanAlgebraOn (V := V)) := by
  unfold IsCompleteBooleanAlgebraOn
  refine Language.Definable.and IsBooleanAlgebraOn.definable
    (Language.Definable.all (Language.Definable.imp (by zdef)
      (Language.Definable.and (Language.Definable.exs ?_) (Language.Definable.exs ?_))))
  · exact IsBooleanJoin.definable.retraction ![2, 4, 5, 6, 1, 0]
  · exact IsBooleanMeet.definable.retraction ![2, 4, 5, 6, 1, 0]

instance IsCardinalCompleteBooleanAlgebraOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 7 → V ↦
      IsCardinalCompleteBooleanAlgebraOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsCardinalCompleteBooleanAlgebraOn
  refine Language.Definable.and
    (IsBooleanAlgebraOn.definable.retraction (fun i : Fin 6 ↦ Fin.castLE (by decide) i))
    (Language.Definable.all (Language.Definable.imp (by zdef) (Language.Definable.imp (by zdef)
      (Language.Definable.and (Language.Definable.exs ?_) (Language.Definable.exs ?_)))))
  · exact IsBooleanJoin.definable.retraction ![2, 4, 5, 6, 1, 0]
  · exact IsBooleanMeet.definable.retraction ![2, 4, 5, 6, 1, 0]

instance IsSigmaCompleteBooleanAlgebraOn.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsSigmaCompleteBooleanAlgebraOn (V := V)) := by
  unfold IsSigmaCompleteBooleanAlgebraOn
  refine Language.Definable.and IsBooleanAlgebraOn.definable
    (Language.Definable.all (Language.Definable.imp (by zdef) (Language.Definable.imp (by zdef)
      (Language.Definable.and (Language.Definable.exs ?_) (Language.Definable.exs ?_)))))
  · exact IsBooleanJoin.definable.retraction ![2, 4, 5, 6, 1, 0]
  · exact IsBooleanMeet.definable.retraction ![2, 4, 5, 6, 1, 0]

instance IsCardinalCompleteBooleanIdealOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 8 → V ↦
      IsCardinalCompleteBooleanIdealOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) := by
  unfold IsCardinalCompleteBooleanIdealOn
  refine Language.Definable.and
    (IsBooleanIdealOn.definable.retraction ![0, 1, 2, 3, 4, 5, 6])
    (Language.Definable.all (Language.Definable.imp (by zdef) (Language.Definable.imp (by zdef)
      (Language.Definable.all (Language.Definable.imp ?_ (by zdef))))))
  exact IsBooleanJoin.definable.retraction ![3, 5, 6, 7, 1, 0]

instance IsCardinalCompleteBooleanFilterOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 8 → V ↦
      IsCardinalCompleteBooleanFilterOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) := by
  unfold IsCardinalCompleteBooleanFilterOn
  refine Language.Definable.and
    (IsBooleanFilterOn.definable.retraction ![0, 1, 2, 3, 4, 5, 6])
    (Language.Definable.all (Language.Definable.imp (by zdef) (Language.Definable.imp (by zdef)
      (Language.Definable.all (Language.Definable.imp ?_ (by zdef))))))
  exact IsBooleanMeet.definable.retraction ![3, 5, 6, 7, 1, 0]

instance IsSigmaCompleteBooleanIdealOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 7 → V ↦
      IsSigmaCompleteBooleanIdealOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsSigmaCompleteBooleanIdealOn
  refine Language.Definable.and IsBooleanIdealOn.definable
    (Language.Definable.all (Language.Definable.imp (by zdef) (Language.Definable.imp (by zdef)
      (Language.Definable.all (Language.Definable.imp ?_ (by zdef))))))
  exact IsBooleanJoin.definable.retraction ![3, 5, 6, 7, 1, 0]

instance IsSigmaCompleteBooleanFilterOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 7 → V ↦
      IsSigmaCompleteBooleanFilterOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsSigmaCompleteBooleanFilterOn
  refine Language.Definable.and IsBooleanFilterOn.definable
    (Language.Definable.all (Language.Definable.imp (by zdef) (Language.Definable.imp (by zdef)
      (Language.Definable.all (Language.Definable.imp ?_ (by zdef))))))
  exact IsBooleanMeet.definable.retraction ![3, 5, 6, 7, 1, 0]

namespace IsBooleanAlgebraOn

variable {B j m c z o H a b : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem booleanJoin_unique (ha : IsBooleanJoin B m c z H a)
    (hb : IsBooleanJoin B m c z H b) : a = b :=
  h.order_antisymm ha.1.1 hb.1.1 (ha.2 b hb.1) (hb.2 a ha.1)

theorem booleanMeet_unique (ha : IsBooleanMeet B m c z H a)
    (hb : IsBooleanMeet B m c z H b) : a = b :=
  h.order_antisymm ha.1.1 hb.1.1 (hb.2 a ha.1) (ha.2 b hb.1)

theorem booleanJoin_empty : IsBooleanJoin B m c z ∅ z :=
  ⟨⟨h.zero_mem, fun _ ha ↦ (not_mem_empty ha).elim⟩, fun _ hd ↦ h.zero_le hd.1⟩

theorem booleanMeet_empty : IsBooleanMeet B m c z ∅ o :=
  ⟨⟨h.one_mem, fun _ ha ↦ (not_mem_empty ha).elim⟩, fun _ hd ↦ h.le_one hd.1⟩

/-- Subtracting a fixed element preserves every existing join. -/
theorem booleanJoin_difference_image {g : V} (hHB : H ⊆ B)
    (ha : IsBooleanJoin B m c z H a) (hb : b ∈ B)
    (hg : g ∈ B ^ H) (hgv : ∀ x ∈ H, g ‘ x = booleanDifference m c x b) :
    IsBooleanJoin B m c z (range g) (booleanDifference m c a b) := by
  let _ := h.carrierAlgebra
  refine ⟨⟨h.difference_mem ha.1.1 hb, fun y hy ↦ ?_⟩, fun d hd ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := function_range_preimage hg hy
    rw [hgv x hx]
    change (⟨x, hHB x hx⟩ : {x : V // x ∈ B}) ⊓ ⟨c ‘ b, h.compl_mem hb⟩ ≤
      (⟨a, ha.1.1⟩ : {x : V // x ∈ B}) ⊓ ⟨c ‘ b, h.compl_mem hb⟩
    exact inf_le_inf_right (⟨c ‘ b, h.compl_mem hb⟩ : {x : V // x ∈ B})
      (show (⟨x, hHB x hx⟩ : {x : V // x ∈ B}) ≤ ⟨a, ha.1.1⟩ from ha.1.2 x hx)
  · have hxd : ∀ (x : V) (hx : x ∈ H), (⟨x, hHB x hx⟩ : {x : V // x ∈ B}) ≤
        (⟨b, hb⟩ : {x : V // x ∈ B}) ⊔ ⟨d, hd.1⟩ := by
      intro x hx
      apply sdiff_le_iff.mp
      change ⟨booleanDifference m c x b, d⟩ₖ ∈ booleanOrder B m c z
      rw [← hgv x hx]
      exact hd.2 _ (value_mem_range hg hx)
    exact sdiff_le_iff.mpr (show (⟨a, ha.1.1⟩ : {x : V // x ∈ B}) ≤
      (⟨b, hb⟩ : {x : V // x ∈ B}) ⊔ ⟨d, hd.1⟩ from ha.2 _ ⟨h.join_mem hb hd.1, hxd⟩)

/-- Dual distributive law: subtracting an existing meet from a fixed element gives the join of
the corresponding differences. -/
theorem booleanMeet_difference_image {g : V} (hHB : H ⊆ B)
    (ha : IsBooleanMeet B m c z H a) (hb : b ∈ B)
    (hg : g ∈ B ^ H) (hgv : ∀ x ∈ H, g ‘ x = booleanDifference m c b x) :
    IsBooleanJoin B m c z (range g) (booleanDifference m c b a) := by
  let _ := h.carrierAlgebra
  refine ⟨⟨h.difference_mem hb ha.1.1, fun y hy ↦ ?_⟩, fun d hd ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := function_range_preimage hg hy
    rw [hgv x hx]
    change (⟨b, hb⟩ : {x : V // x ∈ B}) ⊓ (⟨x, hHB x hx⟩ : {x : V // x ∈ B})ᶜ ≤
      (⟨b, hb⟩ : {x : V // x ∈ B}) ⊓ (⟨a, ha.1.1⟩ : {x : V // x ∈ B})ᶜ
    exact sdiff_le_sdiff_left (c := (⟨b, hb⟩ : {x : V // x ∈ B}))
      (show (⟨a, ha.1.1⟩ : {x : V // x ∈ B}) ≤ ⟨x, hHB x hx⟩ from ha.1.2 x hx)
  · change (⟨b, hb⟩ : {x : V // x ∈ B}) \ ⟨a, ha.1.1⟩ ≤ ⟨d, hd.1⟩
    rw [sdiff_le_comm]
    refine ha.2 _ ⟨h.difference_mem hb hd.1, fun x hx ↦ ?_⟩
    change (⟨b, hb⟩ : {x : V // x ∈ B}) \ ⟨d, hd.1⟩ ≤ ⟨x, hHB x hx⟩
    rw [sdiff_le_comm]
    change ⟨booleanDifference m c b x, d⟩ₖ ∈ booleanOrder B m c z
    rw [← hgv x hx]
    exact hd.2 _ (value_mem_range hg hx)

theorem interval_meet_value {p x y : V} (hp : p ∈ B)
    (hx : x ∈ booleanInterval B m p) (hy : y ∈ booleanInterval B m p) :
    (m ↾ (booleanInterval B m p ×ˢ booleanInterval B m p)) ‘ ⟨x, y⟩ₖ = m ‘ ⟨x, y⟩ₖ := by
  have hSub : booleanInterval B m p ×ˢ booleanInterval B m p ⊆ B ×ˢ B := fun q hq ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_prod_iff.mp hq
    exact kpair_mem_iff.mpr ⟨(mem_booleanInterval.mp hu).1, (mem_booleanInterval.mp hv).1⟩
  have hf := restrict_mem_function_of_mapsTo h.meet_function hSub (D := booleanInterval B m p)
    fun q hq ↦ by
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_prod_iff.mp hq
      exact h.interval_meet_mem hp hu hv
  exact restrict_value_eq_on_domain h.meet_function hf (kpair_mem_iff.mpr ⟨hx, hy⟩)

theorem interval_order_iff {p x y : V} (hp : p ∈ B) (hpz : p ≠ z)
    (hx : x ∈ booleanInterval B m p) (hy : y ∈ booleanInterval B m p) :
    ⟨x, y⟩ₖ ∈ booleanOrder (booleanInterval B m p)
      (m ↾ (booleanInterval B m p ×ˢ booleanInterval B m p))
      (booleanIntervalComplement B m c p) z ↔ ⟨x, y⟩ₖ ∈ booleanOrder B m c z := by
  rw [(h.interval_isBooleanAlgebra hp hpz).order_iff_meet_eq hx hy,
    h.interval_meet_value hp hx hy,
    h.order_iff_meet_eq (mem_booleanInterval.mp hx).1 (mem_booleanInterval.mp hy).1]

theorem interval_subset_of_le {p q : V} (hp : p ∈ B) (hq : q ∈ B)
    (hpq : ⟨p, q⟩ₖ ∈ booleanOrder B m c z) :
    booleanInterval B m p ⊆ booleanInterval B m q := fun _ hx ↦ by
  obtain ⟨hxB, hxp⟩ := (h.mem_interval_iff_le hp).mp hx
  exact (h.mem_interval_iff_le hq).mpr ⟨hxB, h.order_trans hxB hp hq hxp hpq⟩

end IsBooleanAlgebraOn

/-- Every nonzero principal interval of a complete Boolean algebra is complete. -/
theorem IsCompleteBooleanAlgebraOn.interval_isComplete {B j m c z o p : V}
    (h : IsCompleteBooleanAlgebraOn B j m c z o) (hp : p ∈ B) (hpz : p ≠ z) :
    IsCompleteBooleanAlgebraOn (booleanInterval B m p)
      (j ↾ (booleanInterval B m p ×ˢ booleanInterval B m p))
      (m ↾ (booleanInterval B m p ×ˢ booleanInterval B m p))
      (booleanIntervalComplement B m c p) z p := by
  let I := booleanInterval B m p
  have hSub : I ⊆ B := fun _ hx ↦ (mem_booleanInterval.mp hx).1
  have hOrd {x y : V} (hx : x ∈ I) (hy : y ∈ I) :
      ⟨x, y⟩ₖ ∈ booleanOrder I (m ↾ (I ×ˢ I)) (booleanIntervalComplement B m c p) z ↔
        ⟨x, y⟩ₖ ∈ booleanOrder B m c z := h.1.interval_order_iff hp hpz hx hy
  refine ⟨h.1.interval_isBooleanAlgebra hp hpz, fun H hH ↦ ?_⟩
  have hHB : H ⊆ B := subset_trans hH hSub
  constructor
  · obtain ⟨s, hs⟩ := (h.2 H hHB).1
    have hsp := hs.2 p ⟨hp, fun a ha ↦ ((h.1.mem_interval_iff_le hp).mp (hH a ha)).2⟩
    have hsI : s ∈ I := (h.1.mem_interval_iff_le hp).mpr ⟨hs.1.1, hsp⟩
    exact ⟨s, ⟨hsI, fun a ha ↦ (hOrd (hH a ha) hsI).mpr (hs.1.2 a ha)⟩, fun d hd ↦
      (hOrd hsI hd.1).mpr (hs.2 d ⟨hSub d hd.1, fun a ha ↦ (hOrd (hH a ha) hd.1).mp (hd.2 a ha)⟩)⟩
  · have hIns : insert p H ⊆ B := fun a ha ↦
      (mem_insert.mp ha).elim (fun he ↦ he ▸ hp) (hHB a)
    obtain ⟨t, ht⟩ := (h.2 (insert p H) hIns).2
    have htI : t ∈ I := (h.1.mem_interval_iff_le hp).mpr
      ⟨ht.1.1, ht.1.2 p (mem_insert.mpr (Or.inl rfl))⟩
    refine ⟨t, ⟨htI, fun a ha ↦ (hOrd htI (hH a ha)).mpr
      (ht.1.2 a (mem_insert.mpr (Or.inr ha)))⟩, fun d hd ↦ ?_⟩
    refine (hOrd hd.1 htI).mpr (ht.2 d ⟨hSub d hd.1, fun a ha ↦ ?_⟩)
    rcases mem_insert.mp ha with rfl | haH
    · exact ((h.1.mem_interval_iff_le hp).mp hd.1).2
    · exact (hOrd hd.1 (hH a haH)).mp (hd.2 a haH)

/-! ### Dense subalgebras, complete subalgebras, and complete homomorphisms -/

/-- Order-dense subalgebra: every nonzero element of `B` lies above some nonzero element of `A`. -/
def IsDenseBooleanSubalgebraOn (A B j m c z o : V) : Prop :=
  IsBooleanSubalgebraOn A B j m c z o ∧
    ∀ b ∈ B, b ≠ z → ∃ a ∈ A, a ≠ z ∧ ⟨a, b⟩ₖ ∈ booleanOrder B m c z

instance IsDenseBooleanSubalgebraOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsDenseBooleanSubalgebraOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
      IsBooleanSubalgebraOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ∧
      ∀ b ∈ v 1, b ≠ v 5 → ∃ a ∈ v 0, a ≠ v 5 ∧
        a ∈ v 1 ∧ b ∈ v 1 ∧ (v 3) ‘ ⟨a, (v 4) ‘ b⟩ₖ = v 5) := by
    unfold IsBooleanSubalgebraOn; zdef
  exact hd.of_iff fun v ↦ by
    simp only [IsDenseBooleanSubalgebraOn, mem_booleanOrder, booleanDifference]

/-- Literal-inclusion completion of `(A, j, m, c, z, o)` inside `(B, J, M, C, z, o)`. -/
def IsBooleanCompletionOn (A j m c z o B J M C : V) : Prop :=
  IsCompleteBooleanAlgebraOn B J M C z o ∧ IsDenseBooleanSubalgebraOn A B J M C z o ∧
    j = J ↾ (A ×ˢ A) ∧ m = M ↾ (A ×ˢ A) ∧ c = C ↾ A

instance IsBooleanCompletionOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 10 → V ↦
    IsBooleanCompletionOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)) := by
  unfold IsBooleanCompletionOn
  refine Language.Definable.and
    (IsCompleteBooleanAlgebraOn.definable.retraction ![6, 7, 8, 9, 4, 5])
    (Language.Definable.and
      (IsDenseBooleanSubalgebraOn.definable.retraction ![0, 6, 7, 8, 9, 4, 5]) (by zdef))

/-- Lower cut `{a ∈ A | ⟨a, x⟩ₖ ∈ R}` of `x` on `A`. -/
noncomputable def booleanLowerCut (A R x : V) : V := {a ∈ A ; ⟨a, x⟩ₖ ∈ R}

@[simp] theorem mem_booleanLowerCut {A R x a : V} :
    a ∈ booleanLowerCut A R x ↔ a ∈ A ∧ ⟨a, x⟩ₖ ∈ R := mem_sep_iff

instance booleanLowerCut.definable : ℒₛₑₜ-function₃[V] booleanLowerCut := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H A R x : V ↦ ∀ a, a ∈ H ↔ a ∈ A ∧ ⟨a, x⟩ₖ ∈ R) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanLowerCut (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_booleanLowerCut]

namespace IsDenseBooleanSubalgebraOn

variable {A B j m c z o : V} (hA : IsDenseBooleanSubalgebraOn A B j m c z o)
variable (hB : IsBooleanAlgebraOn B j m c z o)
include hA hB

theorem order_iff {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ⟨x, y⟩ₖ ∈ booleanOrder B m c z ↔
      ∀ a ∈ A, ⟨a, x⟩ₖ ∈ booleanOrder B m c z → ⟨a, y⟩ₖ ∈ booleanOrder B m c z := by
  refine ⟨fun hxy a ha hax ↦ hB.order_trans (hA.1.subset_carrier a ha) hx hy hax hxy,
    fun hTest ↦ ?_⟩
  by_contra hNot
  have hDiff : booleanDifference m c x y ≠ z := fun he ↦ hNot (mem_booleanOrder.mpr ⟨hx, hy, he⟩)
  obtain ⟨a, ha, haz, haDiff⟩ := hA.2 _ (hB.difference_mem hx hy) hDiff
  let _ := hB.carrierAlgebra
  let a' : {t : V // t ∈ B} := ⟨a, hA.1.subset_carrier a ha⟩
  let x' : {t : V // t ∈ B} := ⟨x, hx⟩
  let y' : {t : V // t ∈ B} := ⟨y, hy⟩
  have hd : a' ≤ x' ⊓ y'ᶜ := haDiff
  have hax : a' ≤ x' := hd.trans inf_le_left
  have hac : a' ≤ y'ᶜ := hd.trans inf_le_right
  have hay : a' ≤ y' := hTest a ha hax
  have hb : a' ≤ ⊥ := by simpa using le_inf hay hac
  exact haz (congrArg Subtype.val (le_antisymm hb bot_le))

theorem lowerCut_eq_iff {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    booleanLowerCut A (booleanOrder B m c z) x =
      booleanLowerCut A (booleanOrder B m c z) y ↔ x = y := by
  refine ⟨fun he ↦ hB.order_antisymm hx hy
    ((hA.order_iff hB hx hy).mpr fun a ha hax ↦
      (mem_booleanLowerCut.mp (he ▸ mem_booleanLowerCut.mpr ⟨ha, hax⟩)).2)
    ((hA.order_iff hB hy hx).mpr fun a ha hay ↦
      (mem_booleanLowerCut.mp (he.symm ▸ mem_booleanLowerCut.mpr ⟨ha, hay⟩)).2), ?_⟩
  rintro rfl; rfl

theorem join_lowerCut {x : V} (hx : x ∈ B) :
    IsBooleanJoin B m c z (booleanLowerCut A (booleanOrder B m c z) x) x :=
  ⟨⟨hx, fun _ ha ↦ (mem_booleanLowerCut.mp ha).2⟩, fun _ hy ↦
    (hA.order_iff hB hx hy.1).mpr fun a ha hax ↦ hy.2 a (mem_booleanLowerCut.mpr ⟨ha, hax⟩)⟩

end IsDenseBooleanSubalgebraOn

namespace IsBooleanCompletionOn

variable {A j m c z o B J M C : V} (h : IsBooleanCompletionOn A j m c z o B J M C)
include h

theorem source_algebra : IsBooleanAlgebraOn A j m c z o := by
  rw [h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  exact h.2.1.1.isBooleanAlgebra_restrict h.1.1

theorem order_on_source {a b : V} (ha : a ∈ A) (hb : b ∈ A) :
    ⟨a, b⟩ₖ ∈ booleanOrder B M C z ↔ ⟨a, b⟩ₖ ∈ booleanOrder A m c z := by
  rw [h.1.1.order_iff_meet_eq (h.2.1.1.subset_carrier a ha) (h.2.1.1.subset_carrier b hb),
    h.source_algebra.order_iff_meet_eq ha hb]
  have hm := h.source_algebra.meet_function
  rw [h.2.2.2.1] at hm
  rw [h.2.2.2.1, restrict_value_eq_on_domain h.1.1.meet_function hm (kpair_mem_iff.mpr ⟨ha, hb⟩)]

theorem compl_on_source {a : V} (ha : a ∈ A) : C ‘ a = c ‘ a := by
  have hc := h.source_algebra.compl_function
  rw [h.2.2.2.2] at hc
  rw [h.2.2.2.2, restrict_value_eq_on_domain h.1.1.compl_function hc ha]

end IsBooleanCompletionOn

/-- Closure under ambient joins and meets of subsets of `A`. -/
def BooleanBoundsClosed (A B m c z : V) : Prop :=
  ∀ H : V, H ⊆ A → ∀ s : V,
    (IsBooleanJoin B m c z H s → s ∈ A) ∧ (IsBooleanMeet B m c z H s → s ∈ A)

instance BooleanBoundsClosed.definable : ℒₛₑₜ-relation₅[V] BooleanBoundsClosed := by
  unfold BooleanBoundsClosed
  refine Language.Definable.all (Language.Definable.imp (by zdef)
    (Language.Definable.all (Language.Definable.and
      (Language.Definable.imp ?_ (by zdef)) (Language.Definable.imp ?_ (by zdef)))))
  · exact IsBooleanJoin.definable.retraction ![3, 4, 5, 6, 1, 0]
  · exact IsBooleanMeet.definable.retraction ![3, 4, 5, 6, 1, 0]

def IsCompleteBooleanSubalgebraOn (A B j m c z o : V) : Prop :=
  IsCompleteBooleanAlgebraOn B j m c z o ∧ IsBooleanSubalgebraOn A B j m c z o ∧
    BooleanBoundsClosed A B m c z

instance IsCompleteBooleanSubalgebraOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsCompleteBooleanSubalgebraOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsCompleteBooleanSubalgebraOn
  refine Language.Definable.and
    (IsCompleteBooleanAlgebraOn.definable.retraction ![1, 2, 3, 4, 5, 6])
    (Language.Definable.and IsBooleanSubalgebraOn.definable
      (BooleanBoundsClosed.definable.retraction ![0, 1, 3, 4, 5]))

namespace IsBooleanSubalgebraOn

variable {A B j m c z o : V} (hA : IsBooleanSubalgebraOn A B j m c z o)
variable (hB : IsBooleanAlgebraOn B j m c z o)
include hA hB

theorem restricted_order_iff {a b : V} (ha : a ∈ A) (hb : b ∈ A) :
    ⟨a, b⟩ₖ ∈ booleanOrder A (m ↾ (A ×ˢ A)) (c ↾ A) z ↔ ⟨a, b⟩ₖ ∈ booleanOrder B m c z := by
  have hAA := hA.isBooleanAlgebra_restrict hB
  rw [hAA.order_iff_meet_eq ha hb, hB.order_iff_meet_eq (hA.1 a ha) (hA.1 b hb),
    restrict_value_eq_on_domain hB.meet_function hAA.meet_function (kpair_mem_iff.mpr ⟨ha, hb⟩)]

theorem join_restrict {H s : V} (hH : H ⊆ A) (hs : s ∈ A) (hJoin : IsBooleanJoin B m c z H s) :
    IsBooleanJoin A (m ↾ (A ×ˢ A)) (c ↾ A) z H s :=
  ⟨⟨hs, fun a ha ↦ (hA.restricted_order_iff hB (hH a ha) hs).mpr (hJoin.1.2 a ha)⟩, fun d hd ↦
    (hA.restricted_order_iff hB hs hd.1).mpr (hJoin.2 d
      ⟨hA.1 d hd.1, fun a ha ↦ (hA.restricted_order_iff hB (hH a ha) hd.1).mp (hd.2 a ha)⟩)⟩

theorem meet_restrict {H s : V} (hH : H ⊆ A) (hs : s ∈ A) (hMeet : IsBooleanMeet B m c z H s) :
    IsBooleanMeet A (m ↾ (A ×ˢ A)) (c ↾ A) z H s :=
  ⟨⟨hs, fun a ha ↦ (hA.restricted_order_iff hB hs (hH a ha)).mpr (hMeet.1.2 a ha)⟩, fun d hd ↦
    (hA.restricted_order_iff hB hd.1 hs).mpr (hMeet.2 d
      ⟨hA.1 d hd.1, fun a ha ↦ (hA.restricted_order_iff hB hd.1 (hH a ha)).mp (hd.2 a ha)⟩)⟩

end IsBooleanSubalgebraOn

namespace IsCompleteBooleanSubalgebraOn

variable {A B j m c z o : V} (h : IsCompleteBooleanSubalgebraOn A B j m c z o)
include h

theorem isComplete_restrict :
    IsCompleteBooleanAlgebraOn A (j ↾ (A ×ˢ A)) (m ↾ (A ×ˢ A)) (c ↾ A) z o := by
  refine ⟨h.2.1.isBooleanAlgebra_restrict h.1.1, fun H hH ↦ ?_⟩
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := h.1.2 H (subset_trans hH h.2.1.1)
  exact ⟨⟨s, h.2.1.join_restrict h.1.1 hH ((h.2.2 H hH s).1 hs) hs⟩,
    ⟨t, h.2.1.meet_restrict h.1.1 hH ((h.2.2 H hH t).2 ht) ht⟩⟩

theorem join_in_ambient {H s : V} (hH : H ⊆ A)
    (hs : IsBooleanJoin A (m ↾ (A ×ˢ A)) (c ↾ A) z H s) : IsBooleanJoin B m c z H s := by
  obtain ⟨t, ht⟩ := (h.1.2 H (subset_trans hH h.2.1.1)).1
  exact h.isComplete_restrict.1.booleanJoin_unique
    (h.2.1.join_restrict h.1.1 hH ((h.2.2 H hH t).1 ht) ht) hs ▸ ht

theorem meet_in_ambient {H s : V} (hH : H ⊆ A)
    (hs : IsBooleanMeet A (m ↾ (A ×ˢ A)) (c ↾ A) z H s) : IsBooleanMeet B m c z H s := by
  obtain ⟨t, ht⟩ := (h.1.2 H (subset_trans hH h.2.1.1)).2
  exact h.isComplete_restrict.1.booleanMeet_unique
    (h.2.1.meet_restrict h.1.1 hH ((h.2.2 H hH t).2 ht) ht) hs ▸ ht

end IsCompleteBooleanSubalgebraOn

namespace IsCompleteBooleanAlgebraOn

variable {B j m c z o : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
include h

theorem self_completeSubalgebra : IsCompleteBooleanSubalgebraOn B B j m c z o :=
  ⟨h, h.1.self_subalgebra, fun _ _ _ ↦ ⟨fun hs ↦ hs.1.1, fun hs ↦ hs.1.1⟩⟩

theorem completeSubalgebra_intersectionWithin {K : V}
    (hK : ∀ A ∈ K, IsCompleteBooleanSubalgebraOn A B j m c z o) :
    IsCompleteBooleanSubalgebraOn (intersectionWithin B K) B j m c z o := by
  refine ⟨h, h.1.subalgebra_intersectionWithin fun A hA ↦ (hK A hA).2.1, fun H hH s ↦ ?_⟩
  have hHA : ∀ A ∈ K, H ⊆ A := fun A hA x hx ↦ (mem_intersectionWithin.mp (hH x hx)).2 A hA
  exact ⟨fun hs ↦ mem_intersectionWithin.mpr
      ⟨hs.1.1, fun A hA ↦ ((hK A hA).2.2 H (hHA A hA) s).1 hs⟩,
    fun hs ↦ mem_intersectionWithin.mpr
      ⟨hs.1.1, fun A hA ↦ ((hK A hA).2.2 H (hHA A hA) s).2 hs⟩⟩

end IsCompleteBooleanAlgebraOn

noncomputable def completeBooleanSubalgebrasContaining (S B j m c z o : V) : V :=
  sep (℘ B) (fun A ↦ IsCompleteBooleanSubalgebraOn A B j m c z o ∧ S ⊆ A)
    (by
      unfold IsCompleteBooleanSubalgebraOn
      refine Language.Definable.and
        (Language.Definable.and (Language.Definable.const _)
          (Language.Definable.and (by unfold IsBooleanSubalgebraOn; zdef)
            (Language.DefinableRel₅.comp (P := BooleanBoundsClosed)
              (by zdef) (by zdef) (by zdef) (by zdef) (by zdef))))
        (by zdef))

@[simp] theorem mem_completeBooleanSubalgebrasContaining {S B j m c z o A : V} :
    A ∈ completeBooleanSubalgebrasContaining S B j m c z o ↔
      IsCompleteBooleanSubalgebraOn A B j m c z o ∧ S ⊆ A := by
  simp only [completeBooleanSubalgebrasContaining, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun h ↦ ⟨h.1.2.1.1, h⟩⟩

instance completeBooleanSubalgebrasContaining.definable : Language.DefinableFunction ℒₛₑₜ
    (fun v : Fin 7 → V ↦
      completeBooleanSubalgebrasContaining (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 8 → V ↦ ∀ A,
      A ∈ v 0 ↔ IsCompleteBooleanSubalgebraOn A (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ∧ v 1 ⊆ A) := by
    refine Language.Definable.all (Language.Definable.biconditional (by zdef)
      (Language.Definable.and ?_ (by zdef)))
    exact IsCompleteBooleanSubalgebraOn.definable.retraction ![0, 3, 4, 5, 6, 7, 8]
  refine hd.of_iff fun v ↦ ?_
  change v 0 = completeBooleanSubalgebrasContaining (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ↔ _
  simp only [mem_ext_iff, mem_completeBooleanSubalgebrasContaining]

noncomputable def completelyGeneratedBooleanSubalgebra (S B j m c z o : V) : V :=
  intersectionWithin B (completeBooleanSubalgebrasContaining S B j m c z o)

instance completelyGeneratedBooleanSubalgebra.definable : Language.DefinableFunction ℒₛₑₜ
    (fun v : Fin 7 → V ↦
      completelyGeneratedBooleanSubalgebra (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold completelyGeneratedBooleanSubalgebra
  exact Language.DefinableFunction₂.comp (F := intersectionWithin) (by zdef)
    completeBooleanSubalgebrasContaining.definable

namespace IsCompleteBooleanAlgebraOn

variable {B j m c z o : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
include h

theorem completelyGenerated_isCompleteSubalgebra (S : V) :
    IsCompleteBooleanSubalgebraOn (completelyGeneratedBooleanSubalgebra S B j m c z o)
      B j m c z o :=
  h.completeSubalgebra_intersectionWithin fun _ hA ↦
    (mem_completeBooleanSubalgebrasContaining.mp hA).1

omit h in
theorem subset_completelyGenerated {S : V} (hS : S ⊆ B) :
    S ⊆ completelyGeneratedBooleanSubalgebra S B j m c z o := fun x hx ↦
  mem_intersectionWithin.mpr ⟨hS x hx, fun _ hA ↦
    (mem_completeBooleanSubalgebrasContaining.mp hA).2 x hx⟩

omit h in
theorem completelyGenerated_least {S A : V} (hA : IsCompleteBooleanSubalgebraOn A B j m c z o)
    (hSA : S ⊆ A) : completelyGeneratedBooleanSubalgebra S B j m c z o ⊆ A := fun _ hx ↦
  (mem_intersectionWithin.mp hx).2 A (mem_completeBooleanSubalgebrasContaining.mpr ⟨hA, hSA⟩)

theorem completelyGenerated_unique {S A : V} (hS : S ⊆ B)
    (hA : IsCompleteBooleanSubalgebraOn A B j m c z o) (hSA : S ⊆ A)
    (hLeast : ∀ D : V, IsCompleteBooleanSubalgebraOn D B j m c z o → S ⊆ D → A ⊆ D) :
    A = completelyGeneratedBooleanSubalgebra S B j m c z o :=
  subset_antisymm
    (hLeast _ (h.completelyGenerated_isCompleteSubalgebra S) (subset_completelyGenerated hS))
    (completelyGenerated_least hA hSA)

end IsCompleteBooleanAlgebraOn

/-- Preservation of all existing set-indexed joins and meets. -/
def PreservesBooleanBounds (f B D m c z M C Z : V) : Prop :=
  ∀ H : V, H ⊆ B → ∀ s : V,
    (IsBooleanJoin B m c z H s → IsBooleanJoin D M C Z (f “ H) (f ‘ s)) ∧
    (IsBooleanMeet B m c z H s → IsBooleanMeet D M C Z (f “ H) (f ‘ s))

instance PreservesBooleanBounds.definable : Language.Definable ℒₛₑₜ (fun v : Fin 9 → V ↦
    PreservesBooleanBounds (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) := by
  unfold PreservesBooleanBounds
  refine Language.Definable.all (Language.Definable.imp (by zdef)
    (Language.Definable.all (Language.Definable.and
      (Language.Definable.imp ?_ ?_) (Language.Definable.imp ?_ ?_))))
  · exact IsBooleanJoin.definable.retraction ![3, 5, 6, 7, 1, 0]
  · exact Language.Definable.substitution
      (f := ![(fun v : Fin 11 → V ↦ v 4), (fun v ↦ v 8), (fun v ↦ v 9),
        (fun v ↦ v 10), (fun v ↦ image (v 2) (v 1)), (fun v ↦ value (v 2) (v 0))])
      IsBooleanJoin.definable (by intro i; fin_cases i <;> dsimp <;> zdef)
  · exact IsBooleanMeet.definable.retraction ![3, 5, 6, 7, 1, 0]
  · exact Language.Definable.substitution
      (f := ![(fun v : Fin 11 → V ↦ v 4), (fun v ↦ v 8), (fun v ↦ v 9),
        (fun v ↦ v 10), (fun v ↦ image (v 2) (v 1)), (fun v ↦ value (v 2) (v 0))])
      IsBooleanMeet.definable (by intro i; fin_cases i <;> dsimp <;> zdef)

def IsCompleteBooleanHomomorphism (f B D j m c z o J M C Z O : V) : Prop :=
  IsBooleanHomomorphism f B D j m c z o J M C Z O ∧ PreservesBooleanBounds f B D m c z M C Z

def IsCompleteBooleanEmbedding (f B D j m c z o J M C Z O : V) : Prop :=
  IsCompleteBooleanHomomorphism f B D j m c z o J M C Z O ∧ Injective f

instance IsCompleteBooleanHomomorphism.definable : Language.Definable ℒₛₑₜ (fun v : Fin 13 → V ↦
    IsCompleteBooleanHomomorphism (v 0) (v 1) (v 2) (v 3) (v 4)
      (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)) := by
  unfold IsCompleteBooleanHomomorphism
  exact Language.Definable.and IsBooleanHomomorphism.definable
    (PreservesBooleanBounds.definable.retraction ![0, 1, 2, 4, 5, 6, 9, 10, 11])

instance IsCompleteBooleanEmbedding.definable : Language.Definable ℒₛₑₜ (fun v : Fin 13 → V ↦
    IsCompleteBooleanEmbedding (v 0) (v 1) (v 2) (v 3) (v 4)
      (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)) := by
  unfold IsCompleteBooleanEmbedding
  exact Language.Definable.and IsCompleteBooleanHomomorphism.definable (by zdef)

theorem function_value_mem_image {f B D H a : V} (hf : f ∈ D ^ B) (haB : a ∈ B) (ha : a ∈ H) :
    f ‘ a ∈ f “ H := by
  obtain ⟨_, hab, _⟩ := exists_unique_of_mem_function hf a haB
  exact mem_image_iff.mpr ⟨a, ha, (value_eq_of_kpair_mem hf hab).symm ▸ hab⟩

namespace IsBooleanIsomorphism

variable {f B D j m c z o J M C Z O : V}
variable (hf : IsBooleanIsomorphism f B D j m c z o J M C Z O)
variable (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O)
include hf hB hD

theorem preserves_join {H s : V} (hH : H ⊆ B) (hs : IsBooleanJoin B m c z H s) :
    IsBooleanJoin D M C Z (f “ H) (f ‘ s) := by
  have hHom := hf.1.1
  refine ⟨⟨hHom.value_mem hs.1.1, fun y hy ↦ ?_⟩, fun y hy ↦ ?_⟩
  · obtain ⟨a, ha, hay⟩ := mem_image_iff.mp hy
    rw [← value_eq_of_kpair_mem hHom.mem_function hay]
    exact hHom.preserves_order hB hD (hH a ha) hs.1.1 (hs.1.2 a ha)
  · obtain ⟨b, hb, rfl⟩ := function_range_preimage hHom.mem_function (hf.2.symm ▸ hy.1)
    exact hHom.preserves_order hB hD hs.1.1 hb <| hs.2 b ⟨hb, fun a ha ↦
      (hHom.order_iff_of_injective hB hD hf.1.2 (hH a ha) hb).mp
        (hy.2 _ (function_value_mem_image hHom.mem_function (hH a ha) ha))⟩

theorem preserves_meet {H s : V} (hH : H ⊆ B) (hs : IsBooleanMeet B m c z H s) :
    IsBooleanMeet D M C Z (f “ H) (f ‘ s) := by
  have hHom := hf.1.1
  refine ⟨⟨hHom.value_mem hs.1.1, fun y hy ↦ ?_⟩, fun y hy ↦ ?_⟩
  · obtain ⟨a, ha, hay⟩ := mem_image_iff.mp hy
    rw [← value_eq_of_kpair_mem hHom.mem_function hay]
    exact hHom.preserves_order hB hD hs.1.1 (hH a ha) (hs.1.2 a ha)
  · obtain ⟨b, hb, rfl⟩ := function_range_preimage hHom.mem_function (hf.2.symm ▸ hy.1)
    exact hHom.preserves_order hB hD hb hs.1.1 <| hs.2 b ⟨hb, fun a ha ↦
      (hHom.order_iff_of_injective hB hD hf.1.2 hb (hH a ha)).mp
        (hy.2 _ (function_value_mem_image hHom.mem_function (hH a ha) ha))⟩

theorem isCompleteHomomorphism : IsCompleteBooleanHomomorphism f B D j m c z o J M C Z O :=
  ⟨hf.1.1, fun _ hH _ ↦ ⟨hf.preserves_join hB hD hH, hf.preserves_meet hB hD hH⟩⟩

theorem isCompleteEmbedding : IsCompleteBooleanEmbedding f B D j m c z o J M C Z O :=
  ⟨hf.isCompleteHomomorphism hB hD, hf.1.2⟩

end IsBooleanIsomorphism

/-! ### Regular cuts of a preorder and Boolean completion existence -/

/-- A reflexive transitive relation on `P` (for Boolean algebras, `P = B \ {z}`). -/
def IsCutPreorderOn (P R : V) : Prop :=
  (∀ x ∈ P, ⟨x, x⟩ₖ ∈ R) ∧
    ∀ x ∈ P, ∀ y ∈ P, ∀ t ∈ P, ⟨x, y⟩ₖ ∈ R → ⟨y, t⟩ₖ ∈ R → ⟨x, t⟩ₖ ∈ R

/-- A downward-closed subset of `(P, R)`. -/
def IsDownwardCut (P R U : V) : Prop :=
  U ⊆ P ∧ ∀ x ∈ U, ∀ y ∈ P, ⟨y, x⟩ₖ ∈ R → y ∈ U

instance IsDownwardCut.definable : ℒₛₑₜ-relation₃[V] IsDownwardCut := by
  unfold IsDownwardCut; zdef

/-- The principal downward cut `{x ∈ P | ⟨x, a⟩ₖ ∈ R}`. -/
noncomputable def principalCut (P R a : V) : V := {x ∈ P ; ⟨x, a⟩ₖ ∈ R}

@[simp] theorem mem_principalCut {P R a x : V} :
    x ∈ principalCut P R a ↔ x ∈ P ∧ ⟨x, a⟩ₖ ∈ R := mem_sep_iff

instance principalCut.definable : ℒₛₑₜ-function₃[V] principalCut := by
  have hd : ℒₛₑₜ-relation₄[V] (fun U P R a : V ↦ ∀ x, x ∈ U ↔ x ∈ P ∧ ⟨x, a⟩ₖ ∈ R) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = principalCut (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_principalCut]

/-- Heyting implication on downward cuts of `(P, R)`. -/
noncomputable def cutImp (P R U W : V) : V :=
  {x ∈ P ; ∀ y ∈ P, ⟨y, x⟩ₖ ∈ R → y ∈ U → y ∈ W}

@[simp] theorem mem_cutImp {P R U W x : V} :
    x ∈ cutImp P R U W ↔ x ∈ P ∧ ∀ y ∈ P, ⟨y, x⟩ₖ ∈ R → y ∈ U → y ∈ W := mem_sep_iff

instance cutImp.definable : ℒₛₑₜ-function₄[V] cutImp := by
  have hd : ℒₛₑₜ-relation₅[V] (fun T P R U W : V ↦ ∀ x, x ∈ T ↔
      x ∈ P ∧ ∀ y ∈ P, ⟨y, x⟩ₖ ∈ R → y ∈ U → y ∈ W) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = cutImp (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_cutImp]

noncomputable def cutNeg (P R U : V) : V := cutImp P R U ∅

noncomputable def regularizeCut (P R U : V) : V := cutNeg P R (cutNeg P R U)

instance cutNeg.definable : ℒₛₑₜ-function₃[V] cutNeg := by
  unfold cutNeg
  exact Language.DefinableFunction₄.comp (F := cutImp) (by zdef) (by zdef) (by zdef) (by zdef)

instance regularizeCut.definable : ℒₛₑₜ-function₃[V] regularizeCut := by
  unfold regularizeCut; zdef

@[simp] theorem mem_cutNeg {P R U x : V} :
    x ∈ cutNeg P R U ↔ x ∈ P ∧ ∀ y ∈ P, ⟨y, x⟩ₖ ∈ R → y ∉ U := by
  simp [cutNeg]

/-- A regular cut is a downward cut equal to its double pseudocomplement. -/
def IsRegularCut (P R U : V) : Prop := IsDownwardCut P R U ∧ regularizeCut P R U = U

instance IsRegularCut.definable : ℒₛₑₜ-relation₃[V] IsRegularCut := by
  unfold IsRegularCut; zdef

noncomputable def regularCuts (P R : V) : V := {U ∈ ℘ P ; IsRegularCut P R U}

@[simp] theorem mem_regularCuts {P R U : V} : U ∈ regularCuts P R ↔ IsRegularCut P R U := by
  simp only [regularCuts, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun h ↦ ⟨h.1.1, h⟩⟩

instance regularCuts.definable : ℒₛₑₜ-function₂[V] regularCuts := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Q P R : V ↦ ∀ U, U ∈ Q ↔ IsRegularCut P R U) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = regularCuts (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_regularCuts]

namespace IsCutPreorderOn

variable {P R : V} (h : IsCutPreorderOn P R)

theorem empty_cut : IsDownwardCut P R ∅ :=
  ⟨empty_subset P, fun _ hx ↦ (not_mem_empty hx).elim⟩

theorem whole_cut : IsDownwardCut P R P := ⟨subset_refl P, fun _ _ _ hy _ ↦ hy⟩

theorem inter_cut {U W : V} (hU : IsDownwardCut P R U) (hW : IsDownwardCut P R W) :
    IsDownwardCut P R (U ∩ W) :=
  ⟨fun x hx ↦ hU.1 x (mem_inter_iff.mp hx).1, fun x hx y hy hyx ↦
    mem_inter_iff.mpr
      ⟨hU.2 x (mem_inter_iff.mp hx).1 y hy hyx, hW.2 x (mem_inter_iff.mp hx).2 y hy hyx⟩⟩

theorem union_cut {U W : V} (hU : IsDownwardCut P R U) (hW : IsDownwardCut P R W) :
    IsDownwardCut P R (U ∪ W) :=
  ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hU.1 x) (hW.1 x), fun x hx y hy hyx ↦
    mem_union_iff.mpr
      ((mem_union_iff.mp hx).imp (fun hx ↦ hU.2 x hx y hy hyx) (fun hx ↦ hW.2 x hx y hy hyx))⟩

include h

theorem imp_cut (U W : V) : IsDownwardCut P R (cutImp P R U W) :=
  ⟨sep_subset, fun x hx y hy hyx ↦ by
    obtain ⟨hxP, hx⟩ := mem_cutImp.mp hx
    exact mem_cutImp.mpr ⟨hy, fun t ht hty htU ↦ hx t ht (h.2 t ht y hy x hxP hty hyx) htU⟩⟩

/-- Heyting algebra structure on internal downward cuts of `(P, R)`. -/
@[instance_reducible]
noncomputable def cutHeyting : HeytingAlgebra {U : V // IsDownwardCut P R U} where
  le U W := U.val ⊆ W.val
  le_refl U := subset_refl U.val
  le_trans _ _ _ := subset_trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (subset_antisymm h₁ h₂)
  sup U W := ⟨U.val ∪ W.val, union_cut U.property W.property⟩
  inf U W := ⟨U.val ∩ W.val, inter_cut U.property W.property⟩
  le_sup_left _ _ := fun _ hx ↦ mem_union_iff.mpr (Or.inl hx)
  le_sup_right _ _ := fun _ hx ↦ mem_union_iff.mpr (Or.inr hx)
  sup_le _ _ _ h₁ h₂ := fun x hx ↦ (mem_union_iff.mp hx).elim (h₁ x) (h₂ x)
  inf_le_left _ _ := fun _ hx ↦ (mem_inter_iff.mp hx).1
  inf_le_right _ _ := fun _ hx ↦ (mem_inter_iff.mp hx).2
  le_inf _ _ _ h₁ h₂ := fun x hx ↦ mem_inter_iff.mpr ⟨h₁ x hx, h₂ x hx⟩
  top := ⟨P, whole_cut⟩
  le_top U := U.property.1
  bot := ⟨∅, empty_cut⟩
  bot_le U := empty_subset U.val
  himp U W := ⟨cutImp P R U.val W.val, h.imp_cut _ _⟩
  compl U := ⟨cutNeg P R U.val, h.imp_cut _ _⟩
  himp_bot _ := rfl
  le_himp_iff U W _ :=
    ⟨fun hSub x hx ↦ by
      obtain ⟨hxU, hxW⟩ := mem_inter_iff.mp hx
      exact (mem_cutImp.mp (hSub x hxU)).2 x (U.property.1 x hxU) (h.1 x (U.property.1 x hxU)) hxW,
     fun hSub x hx ↦ mem_cutImp.mpr ⟨U.property.1 x hx, fun y hy hyx hyW ↦
      hSub y (mem_inter_iff.mpr ⟨U.property.2 x hx y hy hyx, hyW⟩)⟩⟩

theorem neg_cut (U : V) : IsDownwardCut P R (cutNeg P R U) := h.imp_cut U ∅
theorem regularize_cut (U : V) : IsDownwardCut P R (regularizeCut P R U) := h.neg_cut _

theorem subset_regularize {U : V} (hU : IsDownwardCut P R U) : U ⊆ regularizeCut P R U := by
  let _ := h.cutHeyting
  exact le_compl_compl (a := (⟨U, hU⟩ : {U : V // IsDownwardCut P R U}))

omit h in
theorem regularize_mono {U W : V} (hUW : U ⊆ W) : regularizeCut P R U ⊆ regularizeCut P R W := by
  intro x hx
  obtain ⟨hxP, hx⟩ := mem_cutNeg.mp hx
  exact mem_cutNeg.mpr ⟨hxP, fun y hy hyx hyN ↦ hx y hy hyx <|
    mem_cutNeg.mpr ⟨hy, fun t ht hty htU ↦ (mem_cutNeg.mp hyN).2 t ht hty (hUW t htU)⟩⟩

theorem neg_regular {U : V} (hU : IsDownwardCut P R U) : IsRegularCut P R (cutNeg P R U) := by
  let _ := h.cutHeyting
  exact ⟨h.neg_cut U,
    congrArg Subtype.val (Heyting.isRegular_compl (⟨U, hU⟩ : {U : V // IsDownwardCut P R U}))⟩

theorem regularize_regular (U : V) : IsRegularCut P R (regularizeCut P R U) :=
  h.neg_regular (h.neg_cut U)

omit h in
theorem regularize_least {U W : V} (hUW : U ⊆ W) (hW : IsRegularCut P R W) :
    regularizeCut P R U ⊆ W := hW.2 ▸ regularize_mono hUW

theorem regular_iff_witness {U : V} (hU : IsDownwardCut P R U) :
    IsRegularCut P R U ↔ ∀ x ∈ P, x ∉ U → ∃ y ∈ P, ⟨y, x⟩ₖ ∈ R ∧ y ∈ cutNeg P R U := by
  classical
  refine ⟨fun hReg x hx hxU ↦ ?_, fun hW ↦ ⟨hU, subset_antisymm (fun x hx ↦ ?_)
    (h.subset_regularize hU)⟩⟩
  · have hxN : x ∉ regularizeCut P R U := hReg.2.symm ▸ hxU
    simpa only [regularizeCut, mem_cutNeg, hx, true_and, not_forall, not_not, exists_prop] using hxN
  · by_contra hxU
    obtain ⟨y, hy, hyx, hyN⟩ := hW x (mem_cutNeg.mp hx).1 hxU
    exact (mem_cutNeg.mp hx).2 y hy hyx hyN

omit h in
theorem mem_regularize_iff {U x : V} : x ∈ regularizeCut P R U ↔
    x ∈ P ∧ ∀ y ∈ P, ⟨y, x⟩ₖ ∈ R → IsNonempty (principalCut P R y ∩ U) := by
  classical
  simp only [regularizeCut, mem_cutNeg, not_and, not_forall, not_not, exists_prop]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun y hy hyx ↦ ?_⟩, fun ⟨hx, h⟩ ↦ ⟨hx, fun y hy hyx _ ↦ ?_⟩⟩
  · obtain ⟨t, ht, hty, htU⟩ := h y hy hyx hy
    exact ⟨t, mem_inter_iff.mpr ⟨mem_principalCut.mpr ⟨ht, hty⟩, htU⟩⟩
  · obtain ⟨t, ht⟩ := h y hy hyx
    obtain ⟨htC, htU⟩ := mem_inter_iff.mp ht
    exact ⟨t, (mem_principalCut.mp htC).1, (mem_principalCut.mp htC).2, htU⟩

theorem intersection_regular {H : V} (hH : ∀ U ∈ H, IsRegularCut P R U) :
    IsRegularCut P R (intersectionWithin P H) := by
  have hCut : IsDownwardCut P R (intersectionWithin P H) :=
    ⟨sep_subset, fun x hx y hy hyx ↦ mem_intersectionWithin.mpr
      ⟨hy, fun U hU ↦ (hH U hU).1.2 x ((mem_intersectionWithin.mp hx).2 U hU) y hy hyx⟩⟩
  refine ⟨hCut, subset_antisymm (fun x hx ↦ ?_) (h.subset_regularize hCut)⟩
  exact mem_intersectionWithin.mpr ⟨(h.regularize_cut _).1 x hx, fun U hU ↦
    regularize_least (fun _ ht ↦ (mem_intersectionWithin.mp ht).2 U hU) (hH U hU) x hx⟩

theorem empty_regular : IsRegularCut P R ∅ := by
  let _ := h.cutHeyting
  exact ⟨empty_cut,
    congrArg Subtype.val (Heyting.isRegular_bot (α := {U : V // IsDownwardCut P R U}))⟩

theorem whole_regular : IsRegularCut P R P := by
  let _ := h.cutHeyting
  exact ⟨whole_cut,
    congrArg Subtype.val (Heyting.isRegular_top (α := {U : V // IsDownwardCut P R U}))⟩

theorem inter_regular {U W : V} (hU : IsRegularCut P R U) (hW : IsRegularCut P R W) :
    IsRegularCut P R (U ∩ W) := by
  let _ := h.cutHeyting
  have hu : Heyting.IsRegular (⟨U, hU.1⟩ : {U : V // IsDownwardCut P R U}) := Subtype.ext hU.2
  have hw : Heyting.IsRegular (⟨W, hW.1⟩ : {U : V // IsDownwardCut P R U}) := Subtype.ext hW.2
  exact ⟨inter_cut hU.1 hW.1, congrArg Subtype.val (hu.inf hw)⟩

/-- The regular cuts of a nonempty preorder form an internal Boolean algebra. -/
theorem regularCuts_algebra (hP : IsNonempty P) : ∃ J M C,
    IsBooleanAlgebraOn (regularCuts P R) J M C ∅ P ∧
    (∀ U ∈ regularCuts P R, ∀ W ∈ regularCuts P R, J ‘ ⟨U, W⟩ₖ = regularizeCut P R (U ∪ W)) ∧
    (∀ U ∈ regularCuts P R, ∀ W ∈ regularCuts P R, M ‘ ⟨U, W⟩ₖ = U ∩ W) ∧
    (∀ U ∈ regularCuts P R, C ‘ U = cutNeg P R U) := by
  let Q := regularCuts P R
  have hJoin : ∀ U ∈ Q, ∀ W ∈ Q, regularizeCut P R (U ∪ W) ∈ Q :=
    fun U _ W _ ↦ mem_regularCuts.mpr (h.regularize_regular (U ∪ W))
  have hMeet : ∀ U ∈ Q, ∀ W ∈ Q, U ∩ W ∈ Q :=
    fun _ hU _ hW ↦
      mem_regularCuts.mpr (h.inter_regular (mem_regularCuts.mp hU) (mem_regularCuts.mp hW))
  have hNeg : ∀ U ∈ Q, cutNeg P R U ∈ Q :=
    fun _ hU ↦ mem_regularCuts.mpr (h.neg_regular (mem_regularCuts.mp hU).1)
  obtain ⟨J, hJ, hJv⟩ := exists_binaryOperation_on Q (fun U W ↦ regularizeCut P R (U ∪ W))
    (by zdef) hJoin
  obtain ⟨M, hM, hMv⟩ := exists_binaryOperation_on Q (fun U W ↦ U ∩ W) (by zdef) hMeet
  have hCdef : ℒₛₑₜ-function₁[V] (cutNeg P R) := by zdef
  let C := graphOfDefinable Q Q (cutNeg P R) hCdef
  have hC : C ∈ Q ^ Q := graphOfDefinable_mem_function hCdef hNeg
  have hCv : ∀ U ∈ Q, C ‘ U = cutNeg P R U := fun U hU ↦
    value_eq_of_kpair_mem hC (kpair_mem_graphOfDefinable_iff.mpr ⟨hU, hNeg U hU, rfl⟩)
  let _ := h.cutHeyting
  let view : (U : V) → U ∈ Q → Heyting.Regular {U : V // IsDownwardCut P R U} :=
    fun U hU ↦ ⟨⟨U, (mem_regularCuts.mp hU).1⟩, Subtype.ext (mem_regularCuts.mp hU).2⟩
  let val : Heyting.Regular {U : V // IsDownwardCut P R U} → V := fun U ↦ U.val.val
  refine ⟨J, M, C, ?_, hJv, hMv, hCv⟩
  change IsBooleanAlgebraOn Q J M C ∅ P
  refine ⟨hJ, hM, hC, mem_regularCuts.mpr h.empty_regular,
    mem_regularCuts.mpr h.whole_regular, (ne_empty_iff_isNonempty.mpr hP).symm, ?_, ?_, ?_⟩
  · intro U hU W hW
    simp only [hJv, hMv, hU, hW, hJoin, hMeet]
    exact ⟨congrArg val (sup_comm (view U hU) (view W hW)),
      congrArg val (inf_comm (view U hU) (view W hW)),
      congrArg val (sup_inf_self (a := view U hU) (b := view W hW)),
      congrArg val (inf_sup_self (a := view U hU) (b := view W hW))⟩
  · intro U hU W hW T hT
    simp only [hJv, hMv, hU, hW, hT, hJoin, hMeet]
    exact ⟨congrArg val (sup_assoc (view U hU) (view W hW) (view T hT)),
      congrArg val (inf_assoc (view U hU) (view W hW) (view T hT)),
      congrArg val (sup_inf_left (view U hU) (view W hW) (view T hT)),
      congrArg val (inf_sup_left (view U hU) (view W hW) (view T hT))⟩
  · intro U hU
    rw [hCv U hU, hJv U hU _ (hNeg U hU), hMv U hU _ (hNeg U hU)]
    exact ⟨congrArg val (sup_compl_eq_top (x := view U hU)),
      congrArg val (inf_compl_eq_bot (a := view U hU))⟩

theorem regularize_eq_intersection {U : V} (hU : IsDownwardCut P R U) :
    regularizeCut P R U = intersectionWithin P {W ∈ regularCuts P R ; U ⊆ W} :=
  subset_antisymm
    (fun x hx ↦ mem_intersectionWithin.mpr ⟨(h.regularize_cut U).1 x hx, fun _ hW ↦ by
      obtain ⟨hW, hUW⟩ := mem_sep_iff.mp hW
      exact regularize_least hUW (mem_regularCuts.mp hW) x hx⟩)
    (fun _ hx ↦ (mem_intersectionWithin.mp hx).2 _
      (mem_sep_iff.mpr ⟨mem_regularCuts.mpr (h.regularize_regular U), h.subset_regularize hU⟩))

end IsCutPreorderOn

theorem regularCut_order_iff {P R J M C U W : V}
    (hBA : IsBooleanAlgebraOn (regularCuts P R) J M C ∅ P)
    (hMv : ∀ U ∈ regularCuts P R, ∀ W ∈ regularCuts P R, M ‘ ⟨U, W⟩ₖ = U ∩ W)
    (hU : U ∈ regularCuts P R) (hW : W ∈ regularCuts P R) :
    ⟨U, W⟩ₖ ∈ booleanOrder (regularCuts P R) M C ∅ ↔ U ⊆ W := by
  rw [hBA.order_iff_meet_eq hU hW, hMv U hU W hW]
  exact ⟨fun he _ hx ↦ (mem_inter_iff.mp (he.symm ▸ hx)).2, fun hSub ↦ by
    ext x; simp only [mem_inter_iff]; exact ⟨And.left, fun hx ↦ ⟨hx, hSub x hx⟩⟩⟩

theorem IsCutPreorderOn.regularCuts_complete {P R J M C : V} (h : IsCutPreorderOn P R)
    (hBA : IsBooleanAlgebraOn (regularCuts P R) J M C ∅ P)
    (hMv : ∀ U ∈ regularCuts P R, ∀ W ∈ regularCuts P R, M ‘ ⟨U, W⟩ₖ = U ∩ W) :
    IsCompleteBooleanAlgebraOn (regularCuts P R) J M C ∅ P := by
  refine ⟨hBA, fun H hH ↦ ?_⟩
  have hReg : ∀ U ∈ H, IsRegularCut P R U := fun U hU ↦ mem_regularCuts.mp (hH U hU)
  have hUnion : IsDownwardCut P R (⋃ˢ H) :=
    ⟨fun x hx ↦ by obtain ⟨U, hU, hx⟩ := mem_sUnion_iff.mp hx; exact (hReg U hU).1.1 x hx,
     fun x hx y hy hyx ↦ by
       obtain ⟨U, hU, hx⟩ := mem_sUnion_iff.mp hx
       exact mem_sUnion_iff.mpr ⟨U, hU, (hReg U hU).1.2 x hx y hy hyx⟩⟩
  have hSup := mem_regularCuts.mpr (h.regularize_regular (⋃ˢ H))
  have hInf := mem_regularCuts.mpr (h.intersection_regular hReg)
  refine ⟨⟨regularizeCut P R (⋃ˢ H), ⟨hSup, fun U hU ↦
    (regularCut_order_iff hBA hMv (hH U hU) hSup).mpr
      (subset_trans (subset_sUnion_of_mem hU) (h.subset_regularize hUnion))⟩, fun W hW ↦
    (regularCut_order_iff hBA hMv hSup hW.1).mpr
      (regularize_least (fun x hx ↦ by
        obtain ⟨U, hU, hx⟩ := mem_sUnion_iff.mp hx
        exact (regularCut_order_iff hBA hMv (hH U hU) hW.1).mp (hW.2 U hU) x hx)
        (mem_regularCuts.mp hW.1))⟩,
    ⟨intersectionWithin P H, ⟨hInf, fun U hU ↦
      (regularCut_order_iff hBA hMv hInf (hH U hU)).mpr
        fun _ hx ↦ (mem_intersectionWithin.mp hx).2 U hU⟩, fun W hW ↦
      (regularCut_order_iff hBA hMv hW.1 hInf).mpr fun x hx ↦
        mem_intersectionWithin.mpr ⟨(mem_regularCuts.mp hW.1).1.1 x hx, fun U hU ↦
          (regularCut_order_iff hBA hMv hW.1 (hH U hU)).mp (hW.2 U hU) x hx⟩⟩⟩

theorem cutNeg_union (P R U W : V) : cutNeg P R (U ∪ W) = cutNeg P R U ∩ cutNeg P R W := by
  ext x
  simp only [mem_cutNeg, mem_inter_iff, mem_union_iff, not_or, forall_and]
  tauto

theorem mem_cutNeg_iff_disjoint {P R U x : V} :
    x ∈ cutNeg P R U ↔ x ∈ P ∧ principalCut P R x ∩ U = ∅ := by
  rw [mem_cutNeg]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun he y hy hyx hyU ↦
    not_mem_empty (he ▸ mem_inter_iff.mpr ⟨mem_principalCut.mpr ⟨hy, hyx⟩, hyU⟩)⟩
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ (not_mem_empty hy).elim⟩
  obtain ⟨hyC, hyU⟩ := mem_inter_iff.mp hy
  obtain ⟨hyP, hyx⟩ := mem_principalCut.mp hyC
  exact (h y hyP hyx hyU).elim

/-- The positive cone `B \ {z}` of a Boolean algebra. -/
noncomputable def booleanPositive (B z : V) : V := {a ∈ B ; a ≠ z}

@[simp] theorem mem_booleanPositive {B z a : V} :
    a ∈ booleanPositive B z ↔ a ∈ B ∧ a ≠ z := mem_sep_iff

instance booleanPositive.definable : ℒₛₑₜ-function₂[V] booleanPositive := by
  have hd : ℒₛₑₜ-relation₃[V] (fun P B z : V ↦ ∀ a, a ∈ P ↔ a ∈ B ∧ a ≠ z) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanPositive (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_booleanPositive]

/-- Embedding formulation of a Boolean completion: a Boolean embedding with dense image in a
complete Boolean algebra. -/
def IsBooleanCompletionEmbedding (f B D j m c z o J M C Z O : V) : Prop :=
  IsBooleanEmbedding f B D j m c z o J M C Z O ∧
    IsCompleteBooleanAlgebraOn D J M C Z O ∧
    IsDenseBooleanSubalgebraOn (range f) D J M C Z O

instance IsBooleanCompletionEmbedding.definable : Language.Definable ℒₛₑₜ (fun v : Fin 13 → V ↦
    IsBooleanCompletionEmbedding (v 0) (v 1) (v 2) (v 3) (v 4)
      (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12)) := by
  unfold IsBooleanCompletionEmbedding
  refine Language.Definable.and IsBooleanEmbedding.definable
    (Language.Definable.and
      (IsCompleteBooleanAlgebraOn.definable.retraction ![2, 8, 9, 10, 11, 12]) ?_)
  exact Language.Definable.substitution
    (f := ![(fun v : Fin 13 → V ↦ range (v 0)), (fun v ↦ v 2), (fun v ↦ v 8), (fun v ↦ v 9),
      (fun v ↦ v 10), (fun v ↦ v 11), (fun v ↦ v 12)])
    IsDenseBooleanSubalgebraOn.definable (by intro i; fin_cases i <;> dsimp <;> zdef)

namespace IsBooleanAlgebraOn

variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem positive_cutPreorder : IsCutPreorderOn (booleanPositive B z) (booleanOrder B m c z) :=
  ⟨fun _ hx ↦ h.order_refl (mem_booleanPositive.mp hx).1,
   fun _ hx _ hy _ ht ↦ h.order_trans (mem_booleanPositive.mp hx).1
     (mem_booleanPositive.mp hy).1 (mem_booleanPositive.mp ht).1⟩

theorem positive_nonempty : IsNonempty (booleanPositive B z) :=
  ⟨o, mem_booleanPositive.mpr ⟨h.one_mem, h.zero_ne_one.symm⟩⟩

theorem eq_zero_of_below_complements {x a : V} (hx : x ∈ B) (ha : a ∈ B)
    (hxa : ⟨x, a⟩ₖ ∈ booleanOrder B m c z) (hxc : ⟨x, c ‘ a⟩ₖ ∈ booleanOrder B m c z) : x = z := by
  have hh := h.le_meet ha (h.compl_mem ha) hx hxa hxc
  rw [h.meet_compl ha] at hh
  exact h.order_antisymm hx h.zero_mem hh (h.zero_le hx)

theorem principal_isCut {a : V} (ha : a ∈ B) :
    IsDownwardCut (booleanPositive B z) (booleanOrder B m c z)
      (principalCut (booleanPositive B z) (booleanOrder B m c z) a) :=
  ⟨sep_subset, fun _ hx _ hy hyx ↦ by
    obtain ⟨hxP, hxa⟩ := mem_principalCut.mp hx
    exact mem_principalCut.mpr
      ⟨hy, h.order_trans (mem_booleanPositive.mp hy).1 (mem_booleanPositive.mp hxP).1 ha hyx hxa⟩⟩

theorem neg_principal {a : V} (ha : a ∈ B) :
    cutNeg (booleanPositive B z) (booleanOrder B m c z)
      (principalCut (booleanPositive B z) (booleanOrder B m c z) a) =
    principalCut (booleanPositive B z) (booleanOrder B m c z) (c ‘ a) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxP, hxN⟩ := mem_cutNeg.mp hx
    have hxB := (mem_booleanPositive.mp hxP).1
    have hMeet : m ‘ ⟨x, a⟩ₖ = z := by
      by_contra hNe
      have ht := mem_booleanPositive.mpr ⟨h.meet_mem hxB ha, hNe⟩
      exact hxN _ ht (h.meet_le_left hxB ha) (mem_principalCut.mpr ⟨ht, h.meet_le_right hxB ha⟩)
    refine mem_principalCut.mpr ⟨hxP, mem_booleanOrder.mpr ⟨hxB, h.compl_mem ha, ?_⟩⟩
    unfold booleanDifference; rwa [h.compl_involutive ha]
  · intro hx
    obtain ⟨hxP, hxc⟩ := mem_principalCut.mp hx
    refine mem_cutNeg.mpr ⟨hxP, fun y hy hyx hya ↦ ?_⟩
    have hyB := (mem_booleanPositive.mp hy).1
    exact (mem_booleanPositive.mp hy).2 (h.eq_zero_of_below_complements hyB ha
      (mem_principalCut.mp hya).2
      (h.order_trans hyB (mem_booleanPositive.mp hxP).1 (h.compl_mem ha) hyx hxc))

theorem principal_regular {a : V} (ha : a ∈ B) :
    IsRegularCut (booleanPositive B z) (booleanOrder B m c z)
      (principalCut (booleanPositive B z) (booleanOrder B m c z) a) := by
  refine ⟨h.principal_isCut ha, ?_⟩
  unfold regularizeCut
  rw [h.neg_principal ha, h.neg_principal (h.compl_mem ha), h.compl_involutive ha]

theorem principal_zero : principalCut (booleanPositive B z) (booleanOrder B m c z) z = ∅ := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ (not_mem_empty hx).elim⟩
  obtain ⟨hxP, hxz⟩ := mem_principalCut.mp hx
  obtain ⟨hxB, hxNe⟩ := mem_booleanPositive.mp hxP
  exact (hxNe (h.order_antisymm hxB h.zero_mem hxz (h.zero_le hxB))).elim

theorem principal_one :
    principalCut (booleanPositive B z) (booleanOrder B m c z) o = booleanPositive B z := by
  ext x
  simp only [mem_principalCut]
  exact ⟨And.left, fun hx ↦ ⟨hx, h.le_one (mem_booleanPositive.mp hx).1⟩⟩

theorem principal_meet {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    principalCut (booleanPositive B z) (booleanOrder B m c z) (m ‘ ⟨a, b⟩ₖ) =
      principalCut (booleanPositive B z) (booleanOrder B m c z) a ∩
      principalCut (booleanPositive B z) (booleanOrder B m c z) b := by
  ext x
  simp only [mem_inter_iff, mem_principalCut]
  refine ⟨fun ⟨hx, hxm⟩ ↦ ?_, fun ⟨⟨hx, hxa⟩, ⟨_, hxb⟩⟩ ↦
    ⟨hx, h.le_meet ha hb (mem_booleanPositive.mp hx).1 hxa hxb⟩⟩
  have hxB := (mem_booleanPositive.mp hx).1
  exact ⟨⟨hx, h.order_trans hxB (h.meet_mem ha hb) ha hxm (h.meet_le_left ha hb)⟩,
    ⟨hx, h.order_trans hxB (h.meet_mem ha hb) hb hxm (h.meet_le_right ha hb)⟩⟩

theorem principal_subset_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    principalCut (booleanPositive B z) (booleanOrder B m c z) a ⊆
      principalCut (booleanPositive B z) (booleanOrder B m c z) b ↔
      ⟨a, b⟩ₖ ∈ booleanOrder B m c z := by
  constructor
  · intro hSub
    by_cases haz : a = z
    · simpa only [haz] using h.zero_le hb
    · exact (mem_principalCut.mp (hSub a (mem_principalCut.mpr
        ⟨mem_booleanPositive.mpr ⟨ha, haz⟩, h.order_refl ha⟩))).2
  · intro hab x hx
    obtain ⟨hxP, hxa⟩ := mem_principalCut.mp hx
    exact mem_principalCut.mpr ⟨hxP, h.order_trans (mem_booleanPositive.mp hxP).1 ha hb hxa hab⟩

theorem principal_injective {a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (he : principalCut (booleanPositive B z) (booleanOrder B m c z) a =
      principalCut (booleanPositive B z) (booleanOrder B m c z) b) : a = b :=
  h.order_antisymm ha hb ((h.principal_subset_iff ha hb).mp (he ▸ subset_refl _))
    ((h.principal_subset_iff hb ha).mp (he.symm ▸ subset_refl _))

theorem cut_contains_principal {U : V}
    (hU : IsDownwardCut (booleanPositive B z) (booleanOrder B m c z) U) (hNe : IsNonempty U) :
    ∃ a ∈ B, a ≠ z ∧ IsNonempty (principalCut (booleanPositive B z) (booleanOrder B m c z) a) ∧
      principalCut (booleanPositive B z) (booleanOrder B m c z) a ⊆ U := by
  obtain ⟨a, ha⟩ := hNe
  have haP := hU.1 a ha
  obtain ⟨haB, haNe⟩ := mem_booleanPositive.mp haP
  exact ⟨a, haB, haNe, ⟨a, mem_principalCut.mpr ⟨haP, h.order_refl haB⟩⟩,
    fun x hx ↦ hU.2 a ha x (mem_principalCut.mp hx).1 (mem_principalCut.mp hx).2⟩

theorem principal_join {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    principalCut (booleanPositive B z) (booleanOrder B m c z) (j ‘ ⟨a, b⟩ₖ) =
    regularizeCut (booleanPositive B z) (booleanOrder B m c z)
      (principalCut (booleanPositive B z) (booleanOrder B m c z) a ∪
       principalCut (booleanPositive B z) (booleanOrder B m c z) b) := by
  unfold regularizeCut
  rw [cutNeg_union, h.neg_principal ha, h.neg_principal hb,
    ← h.principal_meet (h.compl_mem ha) (h.compl_mem hb),
    h.neg_principal (h.meet_mem (h.compl_mem ha) (h.compl_mem hb)),
    h.deMorgan_meet (h.compl_mem ha) (h.compl_mem hb), h.compl_involutive ha, h.compl_involutive hb]

/-- Choice-free existence of the regular-cut completion of an internal Boolean algebra. -/
theorem exists_regularCut_completion :
    let P := booleanPositive B z
    let R := booleanOrder B m c z
    let Q := regularCuts P R
    ∃ J M C f,
      IsCompleteBooleanAlgebraOn Q J M C ∅ P ∧
      IsBooleanEmbedding f B Q j m c z o J M C ∅ P ∧
      IsDenseBooleanSubalgebraOn (range f) Q J M C ∅ P ∧
      (∀ a ∈ B, f ‘ a = principalCut P R a) ∧
      (∀ U ∈ Q, ∀ W ∈ Q, J ‘ ⟨U, W⟩ₖ = regularizeCut P R (U ∪ W)) ∧
      (∀ U ∈ Q, ∀ W ∈ Q, M ‘ ⟨U, W⟩ₖ = U ∩ W) ∧
      (∀ U ∈ Q, C ‘ U = cutNeg P R U) := by
  let P := booleanPositive B z
  let R := booleanOrder B m c z
  let Q := regularCuts P R
  have hPre := h.positive_cutPreorder
  obtain ⟨J, M, C, hQ, hJv, hMv, hCv⟩ := hPre.regularCuts_algebra h.positive_nonempty
  have hComplete := hPre.regularCuts_complete hQ hMv
  have hPr : ∀ a ∈ B, principalCut P R a ∈ Q :=
    fun _ ha ↦ mem_regularCuts.mpr (h.principal_regular ha)
  have hfDef : ℒₛₑₜ-function₁[V] (principalCut P R) := by zdef
  let f := graphOfDefinable B Q (principalCut P R) hfDef
  have hf : f ∈ Q ^ B := graphOfDefinable_mem_function hfDef hPr
  have hfv : ∀ a ∈ B, f ‘ a = principalCut P R a := fun a ha ↦
    value_eq_of_kpair_mem hf (kpair_mem_graphOfDefinable_iff.mpr ⟨ha, hPr a ha, rfl⟩)
  have hHom : IsBooleanHomomorphism f B Q j m c z o J M C ∅ P :=
    ⟨hf, (hfv z h.zero_mem).trans h.principal_zero, (hfv o h.one_mem).trans h.principal_one,
     fun a ha b hb ↦ by
       rw [hfv _ (h.join_mem ha hb), hfv a ha, hfv b hb, hJv _ (hPr a ha) _ (hPr b hb)]
       exact h.principal_join ha hb,
     fun a ha b hb ↦ by
       rw [hfv _ (h.meet_mem ha hb), hfv a ha, hfv b hb, hMv _ (hPr a ha) _ (hPr b hb)]
       exact h.principal_meet ha hb,
     fun a ha ↦ by
       rw [hfv _ (h.compl_mem ha), hfv a ha, hCv _ (hPr a ha)]
       exact (h.neg_principal ha).symm⟩
  have hInj : Injective f := fun a b t hat hbt ↦ by
    have ha := (mem_of_mem_functions hf hat).1
    have hb := (mem_of_mem_functions hf hbt).1
    refine h.principal_injective ha hb ?_
    rw [← hfv a ha, ← hfv b hb]
    exact (value_eq_of_kpair_mem hf hat).trans (value_eq_of_kpair_mem hf hbt).symm
  have hDense : IsDenseBooleanSubalgebraOn (range f) Q J M C ∅ P :=
    ⟨hHom.range_isSubalgebra h, fun U hU hUNe ↦ by
      obtain ⟨a, ha, _, hNe, hSub⟩ := h.cut_contains_principal (mem_regularCuts.mp hU).1
        (ne_empty_iff_isNonempty.mp hUNe)
      exact ⟨principalCut P R a, hfv a ha ▸ value_mem_range hf ha,
        ne_empty_iff_isNonempty.mpr hNe, (regularCut_order_iff hQ hMv (hPr a ha) hU).mpr hSub⟩⟩
  exact ⟨J, M, C, f, hComplete, ⟨hHom, hInj⟩, hDense, hfv, hJv, hMv, hCv⟩

theorem exists_completion_of_isomorphic_copy :
    ∃ A Q J M C Z O f : V,
      IsBooleanCompletionOn A (J ↾ (A ×ˢ A)) (M ↾ (A ×ˢ A)) (C ↾ A) Z O Q J M C ∧
      IsBooleanIsomorphism f B A j m c z o (J ↾ (A ×ˢ A)) (M ↾ (A ×ˢ A)) (C ↾ A) Z O := by
  obtain ⟨J, M, C, f, hQ, hEmb, hDense, _⟩ := h.exists_regularCut_completion
  exact ⟨range f, regularCuts (booleanPositive B z) (booleanOrder B m c z), J, M, C, ∅,
    booleanPositive B z, f, ⟨hQ, hDense, rfl, rfl, rfl⟩, (hEmb.isomorphism_to_range h hQ.1).2⟩

/-- Every internal Boolean algebra admits a completion embedding (choice-free, in `Z`). -/
theorem exists_completion :
    ∃ D J M C Z O f : V, IsBooleanCompletionEmbedding f B D j m c z o J M C Z O := by
  obtain ⟨J, M, C, f, hQ, hEmb, hDense, _⟩ := h.exists_regularCut_completion
  exact ⟨regularCuts (booleanPositive B z) (booleanOrder B m c z), J, M, C, ∅,
    booleanPositive B z, f, hEmb, hQ, hDense⟩

end IsBooleanAlgebraOn

/-! ### Uniqueness of Boolean completions -/

namespace IsBooleanCompletionOn

variable {A j m c z o B J M C D K N E : V}
variable (hB : IsBooleanCompletionOn A j m c z o B J M C)
variable (hD : IsBooleanCompletionOn A j m c z o D K N E)
include hB hD

theorem join_lowerCut_same_cut {x y : V} (hx : x ∈ B)
    (hy : IsBooleanJoin D N E z (booleanLowerCut A (booleanOrder B M C z) x) y) :
    booleanLowerCut A (booleanOrder D N E z) y = booleanLowerCut A (booleanOrder B M C z) x := by
  ext a
  refine ⟨fun ha ↦ ?_, fun ha ↦
    mem_booleanLowerCut.mpr ⟨(mem_booleanLowerCut.mp ha).1, hy.1.2 a ha⟩⟩
  obtain ⟨haA, hay⟩ := mem_booleanLowerCut.mp ha
  refine mem_booleanLowerCut.mpr ⟨haA, ?_⟩
  have haB := hB.2.1.1.subset_carrier a haA
  by_contra hNot
  have hDiff : booleanDifference M C a x ≠ z := fun he ↦ hNot (mem_booleanOrder.mpr ⟨haB, hx, he⟩)
  obtain ⟨d, hdA, hdz, hdDiff⟩ := hB.2.1.2 _ (hB.1.1.difference_mem haB hx) hDiff
  have hdB := hB.2.1.1.subset_carrier d hdA
  have hdD := hD.2.1.1.subset_carrier d hdA
  have hda : ⟨d, a⟩ₖ ∈ booleanOrder B M C z :=
    hB.1.1.order_trans hdB (hB.1.1.difference_mem haB hx) haB hdDiff
      (hB.1.1.meet_le_left haB (hB.1.1.compl_mem hx))
  have hxCd : ⟨x, C ‘ d⟩ₖ ∈ booleanOrder B M C z := by
    let _ := hB.1.1.carrierAlgebra
    have hd : (⟨d, hdB⟩ : {t : V // t ∈ B}) ≤ (⟨x, hx⟩ : {t : V // t ∈ B})ᶜ :=
      hB.1.1.order_trans hdB (hB.1.1.difference_mem haB hx) (hB.1.1.compl_mem hx) hdDiff
        (hB.1.1.meet_le_right haB (hB.1.1.compl_mem hx))
    exact le_compl_comm.mp hd
  have hCdA := hB.2.1.1.compl_mem hdA
  have hComp : C ‘ d = E ‘ d := (hB.compl_on_source hdA).trans (hD.compl_on_source hdA).symm
  have hUpper : BooleanUpperBound D N E z (booleanLowerCut A (booleanOrder B M C z) x) (E ‘ d) :=
    ⟨hD.1.1.compl_mem hdD, fun b hb ↦ by
      obtain ⟨hbA, hbx⟩ := mem_booleanLowerCut.mp hb
      have hbc := hB.1.1.order_trans (hB.2.1.1.subset_carrier b hbA) hx
        (hB.1.1.compl_mem hdB) hbx hxCd
      simpa only [hComp] using
        (hD.order_on_source hbA hCdA).mpr ((hB.order_on_source hbA hCdA).mp hbc)⟩
  have hdaD := (hD.order_on_source hdA haA).mpr ((hB.order_on_source hdA haA).mp hda)
  have hdy := hD.1.1.order_trans hdD (hD.2.1.1.subset_carrier a haA) hy.1.1 hdaD hay
  have hdEd := hD.1.1.order_trans hdD hy.1.1 (hD.1.1.compl_mem hdD) hdy (hy.2 _ hUpper)
  have he := (hD.1.1.order_iff_meet_eq hdD (hD.1.1.compl_mem hdD)).mp hdEd
  exact hdz (he.symm.trans (hD.1.1.meet_compl hdD))

omit hB in
theorem exists_lowerCut_map : ∃ f, f ∈ D ^ B ∧ ∀ x ∈ B,
    IsBooleanJoin D N E z (booleanLowerCut A (booleanOrder B M C z) x) (f ‘ x) := by
  let f : V := sep (B ×ˢ D) (fun p ↦ IsBooleanJoin D N E z
    (booleanLowerCut A (booleanOrder B M C z) (kpair.π₁ p)) (kpair.π₂ p))
      (by unfold IsBooleanJoin BooleanUpperBound; zdef)
  have hPair : ∀ x y : V, ⟨x, y⟩ₖ ∈ f ↔ x ∈ B ∧ y ∈ D ∧
      IsBooleanJoin D N E z (booleanLowerCut A (booleanOrder B M C z) x) y := fun x y ↦ by
    simp [f, and_assoc]
  have hf : f ∈ D ^ B := mem_function.intro sep_subset fun x hx ↦ by
    obtain ⟨y, hy⟩ := (hD.1.2 (booleanLowerCut A (booleanOrder B M C z) x)
      fun a ha ↦ hD.2.1.1.subset_carrier a (mem_booleanLowerCut.mp ha).1).1
    exact ⟨y, (hPair x y).mpr ⟨hx, hy.1.1, hy⟩, fun w hw ↦
      hD.1.1.booleanJoin_unique ((hPair x w).mp hw).2.2 hy⟩
  refine ⟨f, hf, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, _⟩ := exists_unique_of_mem_function hf x hx
  rw [value_eq_of_kpair_mem hf hy]
  exact ((hPair x y).mp hy).2.2

theorem lowerCut_map_order_iff {f x y : V} (hf : f ∈ D ^ B)
    (hCut : ∀ x ∈ B, booleanLowerCut A (booleanOrder D N E z) (f ‘ x) =
      booleanLowerCut A (booleanOrder B M C z) x) (hx : x ∈ B) (hy : y ∈ B) :
    ⟨x, y⟩ₖ ∈ booleanOrder B M C z ↔ ⟨f ‘ x, f ‘ y⟩ₖ ∈ booleanOrder D N E z := by
  have hfx := range_subset_of_mem_function hf _ (value_mem_range hf hx)
  have hfy := range_subset_of_mem_function hf _ (value_mem_range hf hy)
  constructor
  · intro hxy
    refine (hD.2.1.order_iff hD.1.1 hfx hfy).mpr fun a ha hafx ↦ ?_
    have hax : a ∈ booleanLowerCut A (booleanOrder B M C z) x :=
      hCut x hx ▸ mem_booleanLowerCut.mpr ⟨ha, hafx⟩
    have hay := hB.1.1.order_trans (hB.2.1.1.subset_carrier a ha) hx hy
      (mem_booleanLowerCut.mp hax).2 hxy
    exact (mem_booleanLowerCut.mp ((hCut y hy).symm ▸ mem_booleanLowerCut.mpr ⟨ha, hay⟩)).2
  · intro hxy
    refine (hB.2.1.order_iff hB.1.1 hx hy).mpr fun a ha hax ↦ ?_
    have hafx : a ∈ booleanLowerCut A (booleanOrder D N E z) (f ‘ x) :=
      (hCut x hx).symm ▸ mem_booleanLowerCut.mpr ⟨ha, hax⟩
    have hafy := hD.1.1.order_trans (hD.2.1.1.subset_carrier a ha) hfx hfy
      (mem_booleanLowerCut.mp hafx).2 hxy
    exact (mem_booleanLowerCut.mp (hCut y hy ▸ mem_booleanLowerCut.mpr ⟨ha, hafy⟩)).2

/-- Any two completions of `A` are isomorphic via the lower-cut join map fixing `A` pointwise. -/
theorem exists_isomorphism : ∃ f g,
    IsBooleanIsomorphism f B D J M C z o K N E z o ∧
    IsBooleanIsomorphism g D B K N E z o J M C z o ∧
    (∀ a ∈ A, f ‘ a = a) ∧
    (∀ x ∈ B, g ‘ (f ‘ x) = x) ∧ (∀ y ∈ D, f ‘ (g ‘ y) = y) ∧
    (∀ x ∈ B, IsBooleanJoin D N E z (booleanLowerCut A (booleanOrder B M C z) x) (f ‘ x)) ∧
    (∀ y ∈ D, IsBooleanJoin B M C z (booleanLowerCut A (booleanOrder D N E z) y) (g ‘ y)) := by
  obtain ⟨f, hf, hJoinf⟩ := exists_lowerCut_map (B := B) (M := M) (C := C) hD
  obtain ⟨g, hg, hJoing⟩ := exists_lowerCut_map (B := D) (M := N) (C := E) hB
  have hfVal : ∀ x ∈ B, f ‘ x ∈ D := fun _ hx ↦
    range_subset_of_mem_function hf _ (value_mem_range hf hx)
  have hgVal : ∀ y ∈ D, g ‘ y ∈ B := fun _ hy ↦
    range_subset_of_mem_function hg _ (value_mem_range hg hy)
  have hCutf := fun x hx ↦ hB.join_lowerCut_same_cut hD hx (hJoinf x hx)
  have hCutg := fun y hy ↦ hD.join_lowerCut_same_cut hB hy (hJoing y hy)
  have hgf : ∀ x ∈ B, g ‘ (f ‘ x) = x := fun x hx ↦
    (hB.2.1.lowerCut_eq_iff hB.1.1 (hgVal _ (hfVal x hx)) hx).mp
      ((hCutg _ (hfVal x hx)).trans (hCutf x hx))
  have hfg : ∀ y ∈ D, f ‘ (g ‘ y) = y := fun y hy ↦
    (hD.2.1.lowerCut_eq_iff hD.1.1 (hfVal _ (hgVal y hy)) hy).mp
      ((hCutf _ (hgVal y hy)).trans (hCutg y hy))
  have hInjf : Injective f := fun x y _ hxt hyt ↦ by
    have hx := (mem_of_mem_functions hf hxt).1
    have hy := (mem_of_mem_functions hf hyt).1
    have he : f ‘ x = f ‘ y :=
      (value_eq_of_kpair_mem hf hxt).trans (value_eq_of_kpair_mem hf hyt).symm
    exact (hgf x hx).symm.trans ((congrArg (fun t ↦ g ‘ t) he).trans (hgf y hy))
  have hInjg : Injective g := fun x y _ hxt hyt ↦ by
    have hx := (mem_of_mem_functions hg hxt).1
    have hy := (mem_of_mem_functions hg hyt).1
    have he : g ‘ x = g ‘ y :=
      (value_eq_of_kpair_mem hg hxt).trans (value_eq_of_kpair_mem hg hyt).symm
    exact (hfg x hx).symm.trans ((congrArg (fun t ↦ f ‘ t) he).trans (hfg y hy))
  have hOntof : range f = D := subset_antisymm (range_subset_of_mem_function hf) fun y hy ↦ by
    rw [← hfg y hy]; exact value_mem_range hf (hgVal y hy)
  have hOntog : range g = B := subset_antisymm (range_subset_of_mem_function hg) fun x hx ↦ by
    rw [← hgf x hx]; exact value_mem_range hg (hfVal x hx)
  have hIsof : IsOrderIso (booleanOrder B M C z) B (booleanOrder D N E z) D f :=
    ⟨hf, hInjf, hOntof, fun _ hx _ hy ↦ hB.lowerCut_map_order_iff hD hf hCutf hx hy⟩
  have hIsog : IsOrderIso (booleanOrder D N E z) D (booleanOrder B M C z) B g :=
    ⟨hg, hInjg, hOntog, fun _ hx _ hy ↦ hD.lowerCut_map_order_iff hB hg hCutg hx hy⟩
  refine ⟨f, g, hIsof.isBooleanIsomorphism hB.1.1 hD.1.1,
    hIsog.isBooleanIsomorphism hD.1.1 hB.1.1, fun a ha ↦ ?_, hgf, hfg, hJoinf, hJoing⟩
  have haB := hB.2.1.1.subset_carrier a ha
  have haD := hD.2.1.1.subset_carrier a ha
  apply (hD.2.1.lowerCut_eq_iff hD.1.1 (hfVal a haB) haD).mp
  rw [hCutf a haB]
  ext b
  simp only [mem_booleanLowerCut]
  exact and_congr_right fun hb ↦ (hB.order_on_source hb ha).trans (hD.order_on_source hb ha).symm

theorem isomorphism_lowerCut {f x : V}
    (hf : IsBooleanIsomorphism f B D J M C z o K N E z o)
    (hFix : ∀ a ∈ A, f ‘ a = a) (hx : x ∈ B) :
    booleanLowerCut A (booleanOrder D N E z) (f ‘ x) =
      booleanLowerCut A (booleanOrder B M C z) x := by
  ext a
  simp only [mem_booleanLowerCut]
  refine and_congr_right fun ha ↦ ?_
  have he := hf.1.1.order_iff_of_injective hB.1.1 hD.1.1 hf.1.2 (hB.2.1.1.subset_carrier a ha) hx
  simpa only [hFix a ha] using he

theorem isomorphism_unique {f g : V}
    (hf : IsBooleanIsomorphism f B D J M C z o K N E z o)
    (hg : IsBooleanIsomorphism g B D J M C z o K N E z o)
    (hFixf : ∀ a ∈ A, f ‘ a = a) (hFixg : ∀ a ∈ A, g ‘ a = a) : f = g := by
  have hVal : ∀ x ∈ B, f ‘ x = g ‘ x := fun x hx ↦
    (hD.2.1.lowerCut_eq_iff hD.1.1 (hf.1.1.value_mem hx) (hg.1.1.value_mem hx)).mp <|
      (hB.isomorphism_lowerCut hD hf hFixf hx).trans (hB.isomorphism_lowerCut hD hg hFixg hx).symm
  refine function_ext hf.1.1.mem_function hg.1.1.mem_function fun x hx y _ hxy ↦ ?_
  obtain ⟨t, ht, _⟩ := exists_unique_of_mem_function hg.1.1.mem_function x hx
  have he : t = y := (value_eq_of_kpair_mem hg.1.1.mem_function ht).symm.trans
    ((hVal x hx).symm.trans (value_eq_of_kpair_mem hf.1.1.mem_function hxy))
  exact he ▸ ht

/-- Completions are unique up to unique Boolean isomorphism fixing `A` pointwise. -/
theorem existsUnique_isomorphism : ∃! f,
    IsBooleanIsomorphism f B D J M C z o K N E z o ∧ ∀ a ∈ A, f ‘ a = a := by
  obtain ⟨f, _, hf, _, hFix, _⟩ := hB.exists_isomorphism hD
  exact ⟨f, ⟨hf, hFix⟩, fun _ hg ↦ hB.isomorphism_unique hD hg.1 hf hg.2 hFix⟩

end IsBooleanCompletionOn

end CompletenessZ

/-! ### `σ`-completeness equivalence and `κ`-complete quotients -/

section CompletenessZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem isSigmaCompleteBooleanAlgebraOn_iff_cardinalComplete_omega_one {B j m c z o : V} :
    IsSigmaCompleteBooleanAlgebraOn B j m c z o ↔
      IsCardinalCompleteBooleanAlgebraOn B j m c z o (hartogs (ω : V)) := by
  simp only [IsSigmaCompleteBooleanAlgebraOn, IsCardinalCompleteBooleanAlgebraOn,
    cardLT_hartogs_iff_cardLE_of_isCardinal isCardinal_ω]

theorem isSigmaCompleteBooleanIdealOn_iff_cardinalComplete_omega_one {I B j m c z o : V} :
    IsSigmaCompleteBooleanIdealOn I B j m c z o ↔
      IsCardinalCompleteBooleanIdealOn I B j m c z o (hartogs (ω : V)) := by
  simp only [IsSigmaCompleteBooleanIdealOn, IsCardinalCompleteBooleanIdealOn,
    cardLT_hartogs_iff_cardLE_of_isCardinal isCardinal_ω]

theorem isSigmaCompleteBooleanFilterOn_iff_cardinalComplete_omega_one {F B j m c z o : V} :
    IsSigmaCompleteBooleanFilterOn F B j m c z o ↔
      IsCardinalCompleteBooleanFilterOn F B j m c z o (hartogs (ω : V)) := by
  simp only [IsSigmaCompleteBooleanFilterOn, IsCardinalCompleteBooleanFilterOn,
    cardLT_hartogs_iff_cardLE_of_isCardinal isCardinal_ω]

/-- Images of well-orderably `< κ` domains have cardinality `< κ` in `ZF`. -/
theorem range_cardLT_of_domain_cardLT {f X Y κ : V} (hκ : IsCardinal κ)
    (hf : f ∈ Y ^ X) (hX : X <# κ) : range f <# κ := by
  obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal hκ.1 hX.1
  have hle := hR.cardLE_of_surjective (mem_function_range_of_mem_function hf) rfl
  exact ⟨hle.trans hX.1, fun hBack ↦ hX.2 (hBack.trans hle)⟩

namespace IsBooleanHomomorphism

variable {f B D j m c z o J M C Z O κ : V}
variable (hf : IsBooleanHomomorphism f B D j m c z o J M C Z O)
variable (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O)
include hf hB hD

omit hD in
theorem difference_mem_kernel_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    booleanDifference m c a b ∈ booleanKernel f B Z ↔
      ⟨f ‘ a, f ‘ b⟩ₖ ∈ booleanOrder D M C Z := by
  rw [mem_booleanKernel, mem_booleanOrder]
  have he : f ‘ (booleanDifference m c a b) = booleanDifference M C (f ‘ a) (f ‘ b) := by
    unfold booleanDifference; rw [hf.map_meet ha (hB.compl_mem hb), hf.map_compl hb]
  simp only [hB.difference_mem ha hb, hf.value_mem ha, hf.value_mem hb, true_and, he]

/-- A surjective homomorphism with a `κ`-complete kernel preserves all existing `< κ` joins. -/
theorem preserves_small_join (hOnto : range f = D) (hκ : IsCardinal κ)
    (hI : IsCardinalCompleteBooleanIdealOn (booleanKernel f B Z) B j m c z o κ)
    {H s : V} (hHB : H ⊆ B) (hSmall : H <# κ) (hs : IsBooleanJoin B m c z H s) :
    IsBooleanJoin D M C Z (f “ H) (f ‘ s) := by
  refine ⟨⟨hf.value_mem hs.1.1, fun y hy ↦ ?_⟩, fun y hy ↦ ?_⟩
  · obtain ⟨a, ha, hay⟩ := mem_image_iff.mp hy
    rw [← value_eq_of_kpair_mem hf.mem_function hay]
    exact hf.preserves_order hB hD (hHB a ha) hs.1.1 (hs.1.2 a ha)
  · obtain ⟨b, hb, rfl⟩ := function_range_preimage hf.mem_function (hOnto.symm ▸ hy.1)
    have hgDef : ℒₛₑₜ-function₁[V] (fun a ↦ booleanDifference m c a b) := by
      unfold booleanDifference; zdef
    let g := graphOfDefinable H B (fun a ↦ booleanDifference m c a b) hgDef
    have hg : g ∈ B ^ H := graphOfDefinable_mem_function hgDef fun a ha ↦
      hB.difference_mem (hHB a ha) hb
    have hgv : ∀ a ∈ H, g ‘ a = booleanDifference m c a b := fun a ha ↦
      value_eq_of_kpair_mem hg
        (kpair_mem_graphOfDefinable_iff.mpr ⟨ha, hB.difference_mem (hHB a ha) hb, rfl⟩)
    have hSub : range g ⊆ booleanKernel f B Z := fun t ht ↦ by
      obtain ⟨a, ha, rfl⟩ := function_range_preimage hg ht
      rw [hgv a ha, hf.difference_mem_kernel_iff hB (hHB a ha) hb]
      exact hy.2 _ (function_value_mem_image hf.mem_function (hHB a ha) ha)
    exact (hf.difference_mem_kernel_iff hB hs.1.1 hb).mp <|
      hI.2 _ hSub (range_cardLT_of_domain_cardLT hκ hg hSmall) _
        (hB.booleanJoin_difference_image hHB hs hb hg hgv)

/-- A surjective homomorphism with a `κ`-complete kernel preserves all existing `< κ` meets. -/
theorem preserves_small_meet (hOnto : range f = D) (hκ : IsCardinal κ)
    (hI : IsCardinalCompleteBooleanIdealOn (booleanKernel f B Z) B j m c z o κ)
    {H s : V} (hHB : H ⊆ B) (hSmall : H <# κ) (hs : IsBooleanMeet B m c z H s) :
    IsBooleanMeet D M C Z (f “ H) (f ‘ s) := by
  refine ⟨⟨hf.value_mem hs.1.1, fun y hy ↦ ?_⟩, fun y hy ↦ ?_⟩
  · obtain ⟨a, ha, hay⟩ := mem_image_iff.mp hy
    rw [← value_eq_of_kpair_mem hf.mem_function hay]
    exact hf.preserves_order hB hD hs.1.1 (hHB a ha) (hs.1.2 a ha)
  · obtain ⟨b, hb, rfl⟩ := function_range_preimage hf.mem_function (hOnto.symm ▸ hy.1)
    have hgDef : ℒₛₑₜ-function₁[V] (fun a ↦ booleanDifference m c b a) := by
      unfold booleanDifference; zdef
    let g := graphOfDefinable H B (fun a ↦ booleanDifference m c b a) hgDef
    have hg : g ∈ B ^ H := graphOfDefinable_mem_function hgDef fun a ha ↦
      hB.difference_mem hb (hHB a ha)
    have hgv : ∀ a ∈ H, g ‘ a = booleanDifference m c b a := fun a ha ↦
      value_eq_of_kpair_mem hg
        (kpair_mem_graphOfDefinable_iff.mpr ⟨ha, hB.difference_mem hb (hHB a ha), rfl⟩)
    have hSub : range g ⊆ booleanKernel f B Z := fun t ht ↦ by
      obtain ⟨a, ha, rfl⟩ := function_range_preimage hg ht
      rw [hgv a ha, hf.difference_mem_kernel_iff hB hb (hHB a ha)]
      exact hy.2 _ (function_value_mem_image hf.mem_function (hHB a ha) ha)
    exact (hf.difference_mem_kernel_iff hB hb hs.1.1).mp <|
      hI.2 _ hSub (range_cardLT_of_domain_cardLT hκ hg hSmall) _
        (hB.booleanMeet_difference_image hHB hs hb hg hgv)

end IsBooleanHomomorphism

/-- Choice-free quotient construction preserving all existing `< κ` joins and meets of source
representatives. -/
theorem IsCardinalCompleteBooleanIdealOn.quotient_preserving_bounds
    {I B j m c z o κ : V} (hI : IsCardinalCompleteBooleanIdealOn I B j m c z o κ)
    (hB : IsBooleanAlgebraOn B j m c z o) (hκ : IsCardinal κ) :
    let R := booleanIdealRelation I B j m c
    let Q := booleanQuotient I B j m c
    ∃ J M C π,
      IsBooleanAlgebraOn Q J M C (eqClass R B z) (eqClass R B o) ∧
      IsBooleanHomomorphism π B Q j m c z o J M C (eqClass R B z) (eqClass R B o) ∧
      range π = Q ∧ (∀ a ∈ B, π ‘ a = eqClass R B a) ∧
      booleanKernel π B (eqClass R B z) = I ∧
      ∀ H, H ⊆ B → H <# κ → ∀ s,
        (IsBooleanJoin B m c z H s → IsBooleanJoin Q M C (eqClass R B z) (π “ H) (π ‘ s)) ∧
        (IsBooleanMeet B m c z H s → IsBooleanMeet Q M C (eqClass R B z) (π “ H) (π ‘ s)) := by
  obtain ⟨J, M, C, π, hQ, hπ, hOnto, hVal, hKer⟩ := hB.quotient_exists hI.1
  exact ⟨J, M, C, π, hQ, hπ, hOnto, hVal, hKer, fun _ hHB hSmall _ ↦
    ⟨hπ.preserves_small_join hB hQ hOnto hκ (hKer.symm ▸ hI) hHB hSmall,
     hπ.preserves_small_meet hB hQ hOnto hκ (hKer.symm ▸ hI) hHB hSmall⟩⟩

/-- Under `HasChoice`, every surjective internal function has a right inverse. -/
theorem HasChoice.exists_function_section (hAC : HasChoice V) {f X Y : V}
    (hf : f ∈ Y ^ X) (hOnto : range f = Y) :
    ∃ g, g ∈ X ^ Y ∧ ∀ y ∈ Y, f ‘ (g ‘ y) = y := by
  obtain ⟨c, _, hc⟩ := hAC.exists_power_choiceFunction X
  let fiber : V → V := fun y ↦ {x ∈ X ; f ‘ x = y}
  have hFiber : ∀ y ∈ Y, c ‘ (fiber y) ∈ fiber y := fun y hy ↦ by
    refine hc _ sep_subset ?_
    obtain ⟨x, hx, hxy⟩ := function_range_preimage hf (hOnto.symm ▸ hy)
    exact ⟨x, mem_sep_iff.mpr ⟨hx, hxy⟩⟩
  have hFiberDef : ℒₛₑₜ-function₁[V] fiber := by
    have hd : ℒₛₑₜ-relation[V] (fun A y : V ↦ ∀ x, x ∈ A ↔ x ∈ X ∧ f ‘ x = y) := by zdef
    refine hd.of_iff fun v ↦ ?_
    change v 0 = fiber (v 1) ↔ _
    simp only [mem_ext_iff, fiber, mem_sep_iff]
  have hDef : ℒₛₑₜ-function₁[V] (fun y ↦ c ‘ (fiber y)) := by zdef
  let g := graphOfDefinable Y X (fun y ↦ c ‘ (fiber y)) hDef
  have hg : g ∈ X ^ Y := graphOfDefinable_mem_function hDef fun y hy ↦
    (mem_sep_iff.mp (hFiber y hy)).1
  refine ⟨g, hg, fun y hy ↦ ?_⟩
  rw [value_eq_of_kpair_mem hg
    (kpair_mem_graphOfDefinable_iff.mpr ⟨hy, (mem_sep_iff.mp (hFiber y hy)).1, rfl⟩)]
  exact (mem_sep_iff.mp (hFiber y hy)).2

/-- Under `HasChoice`, a `< κ` subset of the codomain lifts to a `< κ` subset of the domain. -/
theorem HasChoice.exists_small_preimage (hAC : HasChoice V) {f X Y H κ : V}
    (hf : f ∈ Y ^ X) (hOnto : range f = Y) (hHY : H ⊆ Y) (hH : H <# κ) :
    ∃ A, A ⊆ X ∧ A <# κ ∧ (f “ A) = H := by
  obtain ⟨g, hg, hgf⟩ := hAC.exists_function_section hf hOnto
  have hgH := restrict_mem_function_of_mapsTo hg hHY fun y hy ↦
    range_subset_of_mem_function hg _ (value_mem_range hg (hHY y hy))
  have hle : (g “ H) ≤# H := hAC.range_cardLE hgH
  refine ⟨g “ H, image_subset_of_mem_function hg,
    ⟨hle.trans hH.1, fun hBack ↦ hH.2 (hBack.trans hle)⟩, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨_, hx, hxy⟩ := mem_image_iff.mp hy
    obtain ⟨t, ht, htx⟩ := mem_image_iff.mp hx
    have htxv := value_eq_of_kpair_mem hg htx
    have hxyv := value_eq_of_kpair_mem hf hxy
    have he : y = t :=
      hxyv.symm.trans ((congrArg (fun x ↦ f ‘ x) htxv.symm).trans (hgf t (hHY t ht)))
    exact he.symm ▸ ht
  · intro hy
    obtain ⟨x, hx, _⟩ := exists_unique_of_mem_function hg y (hHY y hy)
    have hxv := value_eq_of_kpair_mem hg hx
    have hxX := (mem_of_mem_functions hg hx).2
    obtain ⟨t, ht, _⟩ := exists_unique_of_mem_function hf x hxX
    have htv := value_eq_of_kpair_mem hf ht
    have he : t = y :=
      htv.symm.trans ((congrArg (fun x ↦ f ‘ x) hxv.symm).trans (hgf y (hHY y hy)))
    exact mem_image_iff.mpr ⟨x, mem_image_iff.mpr ⟨y, hy, hx⟩, he ▸ ht⟩

theorem IsBooleanHomomorphism.cardinalComplete_of_surjective
    {f B D j m c z o J M C Z O κ : V}
    (hf : IsBooleanHomomorphism f B D j m c z o J M C Z O)
    (hAC : HasChoice V) (hκ : IsCardinal κ)
    (hB : IsCardinalCompleteBooleanAlgebraOn B j m c z o κ)
    (hD : IsBooleanAlgebraOn D J M C Z O) (hOnto : range f = D)
    (hI : IsCardinalCompleteBooleanIdealOn (booleanKernel f B Z) B j m c z o κ) :
    IsCardinalCompleteBooleanAlgebraOn D J M C Z O κ := by
  refine ⟨hD, fun H hHD hSmall ↦ ?_⟩
  obtain ⟨A, hAB, hASmall, hAH⟩ := hAC.exists_small_preimage hf.mem_function hOnto hHD hSmall
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hB.2 A hAB hASmall
  exact ⟨⟨f ‘ s, hAH ▸ hf.preserves_small_join hB.1 hD hOnto hκ hI hAB hASmall hs⟩,
    ⟨f ‘ t, hAH ▸ hf.preserves_small_meet hB.1 hD hOnto hκ hI hAB hASmall ht⟩⟩

/-- Quotient of a `κ`-complete Boolean algebra by a `κ`-complete ideal is `κ`-complete (under
`HasChoice`). -/
theorem IsCardinalCompleteBooleanAlgebraOn.quotient_exists
    {I B j m c z o κ : V} (hB : IsCardinalCompleteBooleanAlgebraOn B j m c z o κ)
    (hAC : HasChoice V) (hκ : IsCardinal κ)
    (hI : IsCardinalCompleteBooleanIdealOn I B j m c z o κ) :
    let R := booleanIdealRelation I B j m c
    let Q := booleanQuotient I B j m c
    ∃ J M C π,
      IsCardinalCompleteBooleanAlgebraOn Q J M C (eqClass R B z) (eqClass R B o) κ ∧
      IsBooleanHomomorphism π B Q j m c z o J M C (eqClass R B z) (eqClass R B o) ∧
      range π = Q ∧ (∀ a ∈ B, π ‘ a = eqClass R B a) ∧
      booleanKernel π B (eqClass R B z) = I := by
  obtain ⟨J, M, C, π, hQ, hπ, hOnto, hVal, hKer⟩ := hB.1.quotient_exists hI.1
  exact ⟨J, M, C, π, hπ.cardinalComplete_of_surjective hAC hκ hB hQ hOnto (hKer.symm ▸ hI),
    hπ, hOnto, hVal, hKer⟩

end CompletenessZF

end FFL.FirstOrder.SetTheory
