module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Completion

/-!
# Abstract Boolean-Valued Models and First-Order Soundness

Abstract Boolean-valued semantics over a complete Boolean algebra `(B, j, m, c, z, o)`
for any set-coded universe `M`, together with syntactic soundness for first-order proofs.

## References

- [Jec03, Chapter 14]
- [Sch14, Chapter 4]
-/

@[expose] public section

/-! ## BooleanValuedModel -/

namespace FFL.FirstOrder.SetTheory

/-! ### Boolean-Valued Structures and Formula Valuation in Pure Z

Given a complete Boolean algebra `(B, j, m, c, z, o)` and a domain set `M` equipped with internal
functions `eqV, memV ∈ B ^ (M ×ˢ M)` satisfying the four Boolean-valued equality and congruence
axioms (reflexivity, symmetry, transitivity with meet `m`, and congruence of `memV` under `eqV`
with meet `m`), we define the Boolean truth value `booleanVal B j m c z o M eqV memV e ε φ ∈ B`
for every first-order formula `φ : Semiformula ℒₛₑₜ ξ n` and assignment into `M`.

Key features:
- Works in pure `Z` (`[V↓[ℒₛₑₜ] ⊧* 𝗭]`), choice-free and without Replacement: at each quantifier
  step we prove first-order definability of the value graph so that the set of instance values
  `{⟦φ(x, e)⟧ | x ∈ M} ⊆ B` exists by Separation on `B`.
- Establishes the exact connective laws (`∼`, `⋏`, `⋎`, `🡒`, `🡘`), quantifier join/meet
  characterizations, and full rewriting compatibility (`booleanVal_rew`). -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-! ### Additional Boolean Algebra Order & Connective Laws -/

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem compl_zero : c ‘ z = o :=
  (h.compl_unique h.zero_mem h.one_mem (h.join_one h.zero_mem) (h.meet_one h.zero_mem)).symm

theorem compl_one : c ‘ o = z :=
  (h.compl_unique h.one_mem h.zero_mem (h.join_zero h.one_mem) (h.meet_zero h.one_mem)).symm

theorem meet_eq_one_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    m ‘ ⟨a, b⟩ₖ = o ↔ a = o ∧ b = o := by
  constructor
  · intro hEq
    refine ⟨h.order_antisymm ha h.one_mem (h.le_one ha) ?_,
      h.order_antisymm hb h.one_mem (h.le_one hb) ?_⟩
    · exact hEq ▸ h.meet_le_left ha hb
    · exact hEq ▸ h.meet_le_right ha hb
  · rintro ⟨rfl, rfl⟩
    exact h.meet_self h.one_mem

theorem join_eq_zero_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    j ‘ ⟨a, b⟩ₖ = z ↔ a = z ∧ b = z :=
  h.dual.meet_eq_one_iff ha hb

theorem join_mono {a₁ a₂ b₁ b₂ : V}
    (ha₁ : a₁ ∈ B) (ha₂ : a₂ ∈ B) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (ha : ⟨a₁, a₂⟩ₖ ∈ booleanOrder B m c z) (hb : ⟨b₁, b₂⟩ₖ ∈ booleanOrder B m c z) :
    ⟨j ‘ ⟨a₁, b₁⟩ₖ, j ‘ ⟨a₂, b₂⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
  h.join_le ha₁ hb₁ (h.join_mem ha₂ hb₂)
    (h.order_trans ha₁ ha₂ (h.join_mem ha₂ hb₂) ha (h.le_join_left ha₂ hb₂))
    (h.order_trans hb₁ hb₂ (h.join_mem ha₂ hb₂) hb (h.le_join_right ha₂ hb₂))

theorem meet_mono {a₁ a₂ b₁ b₂ : V}
    (ha₁ : a₁ ∈ B) (ha₂ : a₂ ∈ B) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (ha : ⟨a₁, a₂⟩ₖ ∈ booleanOrder B m c z) (hb : ⟨b₁, b₂⟩ₖ ∈ booleanOrder B m c z) :
    ⟨m ‘ ⟨a₁, b₁⟩ₖ, m ‘ ⟨a₂, b₂⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
  h.le_meet ha₂ hb₂ (h.meet_mem ha₁ hb₁)
    (h.order_trans (h.meet_mem ha₁ hb₁) ha₁ ha₂ (h.meet_le_left ha₁ hb₁) ha)
    (h.order_trans (h.meet_mem ha₁ hb₁) hb₁ hb₂ (h.meet_le_right ha₁ hb₁) hb)

theorem compl_le_compl_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    ⟨c ‘ b, c ‘ a⟩ₖ ∈ booleanOrder B m c z ↔ ⟨a, b⟩ₖ ∈ booleanOrder B m c z := by
  simp only [mem_booleanOrder, ha, hb, h.compl_mem ha, h.compl_mem hb, true_and, booleanDifference]
  rw [h.compl_involutive ha, h.meet_comm (h.compl_mem hb) ha]

/-- Boolean implication `c ‘ a ⊔ b` equals `o` if and only if `a ≤_B b`. -/
theorem join_compl_eq_one_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    j ‘ ⟨c ‘ a, b⟩ₖ = o ↔ ⟨a, b⟩ₖ ∈ booleanOrder B m c z := by
  simp only [mem_booleanOrder, ha, hb, true_and, booleanDifference]
  constructor
  · intro hEq
    have hC : c ‘ (j ‘ ⟨c ‘ a, b⟩ₖ) = c ‘ o := congrArg (value c) hEq
    rw [h.deMorgan_join (h.compl_mem ha) hb, h.compl_involutive ha, h.compl_one] at hC
    exact hC
  · intro hZero
    have hC : c ‘ (m ‘ ⟨a, c ‘ b⟩ₖ) = c ‘ z := congrArg (value c) hZero
    rw [h.deMorgan_meet ha (h.compl_mem hb), h.compl_involutive hb, h.compl_zero] at hC
    exact hC

/-- `c ‘ a ≤_B b` if and only if `a ⊔ b = o`. -/
theorem compl_le_iff_join_eq_one {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    ⟨c ‘ a, b⟩ₖ ∈ booleanOrder B m c z ↔ j ‘ ⟨a, b⟩ₖ = o := by
  rw [← h.join_compl_eq_one_iff (h.compl_mem ha) hb, h.compl_involutive ha]

/-- Boolean biconditional `(c ‘ a ⊔ b) ⊓ (c ‘ b ⊔ a)` equals `o` if and only if `a = b`. -/
theorem biconditional_eq_one_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    m ‘ ⟨j ‘ ⟨c ‘ a, b⟩ₖ, j ‘ ⟨c ‘ b, a⟩ₖ⟩ₖ = o ↔ a = b := by
  rw [h.meet_eq_one_iff (h.join_mem (h.compl_mem ha) hb) (h.join_mem (h.compl_mem hb) ha),
    h.join_compl_eq_one_iff ha hb, h.join_compl_eq_one_iff hb ha]
  exact ⟨fun ⟨hab, hba⟩ ↦ h.order_antisymm ha hb hab hba,
    fun hEq ↦ hEq ▸ ⟨h.order_refl ha, h.order_refl ha⟩⟩

theorem eq_one_of_one_le {a : V} (ha : a ∈ B) (hLe : ⟨o, a⟩ₖ ∈ booleanOrder B m c z) : a = o :=
  h.order_antisymm ha h.one_mem (h.le_one ha) hLe

end IsBooleanAlgebraOn

/-! ### Boolean Family Joins and Meets -/

/-- `b` is the least upper bound in `B` of the family `{f x | x ∈ M}`. -/
def IsBooleanFamilyJoin (B m c z M : V) (f : V → V) (b : V) : Prop :=
  b ∈ B ∧
  (∀ x ∈ M, ⟨f x, b⟩ₖ ∈ booleanOrder B m c z) ∧
  ∀ d ∈ B, (∀ x ∈ M, ⟨f x, d⟩ₖ ∈ booleanOrder B m c z) → ⟨b, d⟩ₖ ∈ booleanOrder B m c z

/-- `b` is the greatest lower bound in `B` of the family `{f x | x ∈ M}`. -/
def IsBooleanFamilyMeet (B m c z M : V) (f : V → V) (b : V) : Prop :=
  b ∈ B ∧
  (∀ x ∈ M, ⟨b, f x⟩ₖ ∈ booleanOrder B m c z) ∧
  ∀ d ∈ B, (∀ x ∈ M, ⟨d, f x⟩ₖ ∈ booleanOrder B m c z) → ⟨d, b⟩ₖ ∈ booleanOrder B m c z

/-- The unique least upper bound in `B` of `{f x | x ∈ M}` (when it exists). -/
noncomputable def booleanFamilyJoin (B m c z M : V) (f : V → V) : V :=
  Classical.epsilon (IsBooleanFamilyJoin B m c z M f)

/-- The unique greatest lower bound in `B` of `{f x | x ∈ M}` (when it exists). -/
noncomputable def booleanFamilyMeet (B m c z M : V) (f : V → V) : V :=
  Classical.epsilon (IsBooleanFamilyMeet B m c z M f)

theorem isBooleanFamilyJoin_of_isBooleanJoin {B m c z M H b : V} {f : V → V}
    (hH : ∀ y, y ∈ H ↔ ∃ x ∈ M, y = f x)
    (hb : IsBooleanJoin B m c z H b) :
    IsBooleanFamilyJoin B m c z M f b := by
  refine ⟨hb.1.1, ?_, ?_⟩
  · intro x hx
    exact hb.1.2 (f x) ((hH (f x)).mpr ⟨x, hx, rfl⟩)
  · intro d hd hBound
    apply hb.2 d
    refine ⟨hd, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := (hH y).mp hy
    exact hBound x hx

theorem isBooleanFamilyMeet_of_isBooleanMeet {B m c z M H b : V} {f : V → V}
    (hH : ∀ y, y ∈ H ↔ ∃ x ∈ M, y = f x)
    (hb : IsBooleanMeet B m c z H b) :
    IsBooleanFamilyMeet B m c z M f b := by
  refine ⟨hb.1.1, ?_, ?_⟩
  · intro x hx
    exact hb.1.2 (f x) ((hH (f x)).mpr ⟨x, hx, rfl⟩)
  · intro d hd hBound
    apply hb.2 d
    refine ⟨hd, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := (hH y).mp hy
    exact hBound x hx

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem isBooleanFamilyJoin_unique {M : V} {f : V → V} {b₁ b₂ : V}
    (hb₁ : IsBooleanFamilyJoin B m c z M f b₁) (hb₂ : IsBooleanFamilyJoin B m c z M f b₂) :
    b₁ = b₂ :=
  h.order_antisymm hb₁.1 hb₂.1 (hb₁.2.2 b₂ hb₂.1 hb₂.2.1) (hb₂.2.2 b₁ hb₁.1 hb₁.2.1)

theorem isBooleanFamilyMeet_unique {M : V} {f : V → V} {b₁ b₂ : V}
    (hb₁ : IsBooleanFamilyMeet B m c z M f b₁) (hb₂ : IsBooleanFamilyMeet B m c z M f b₂) :
    b₁ = b₂ :=
  h.order_antisymm hb₁.1 hb₂.1 (hb₂.2.2 b₁ hb₁.1 hb₁.2.1) (hb₁.2.2 b₂ hb₂.1 hb₂.2.1)

theorem booleanFamilyJoin_eq_of {M : V} {f : V → V} {b : V}
    (hb : IsBooleanFamilyJoin B m c z M f b) :
    booleanFamilyJoin B m c z M f = b :=
  h.isBooleanFamilyJoin_unique (Classical.epsilon_spec ⟨b, hb⟩) hb

theorem booleanFamilyMeet_eq_of {M : V} {f : V → V} {b : V}
    (hb : IsBooleanFamilyMeet B m c z M f b) :
    booleanFamilyMeet B m c z M f = b :=
  h.isBooleanFamilyMeet_unique (Classical.epsilon_spec ⟨b, hb⟩) hb

/-- Infinite De Morgan law: the complement of a family join is the family meet of complements. -/
theorem isBooleanFamilyJoin_compl_iff {M : V} {f : V → V} {b : V}
    (hf : ∀ x ∈ M, f x ∈ B) (hb : b ∈ B) :
    IsBooleanFamilyJoin B m c z M f b ↔
      IsBooleanFamilyMeet B m c z M (fun x ↦ c ‘ (f x)) (c ‘ b) := by
  constructor
  · intro hJ
    refine ⟨h.compl_mem hb, ?_, ?_⟩
    · intro x hx
      exact (h.compl_le_compl_iff (hf x hx) hb).mpr (hJ.2.1 x hx)
    · intro d hd hLow
      have hcd : c ‘ d ∈ B := h.compl_mem hd
      have hUb : ∀ x ∈ M, ⟨f x, c ‘ d⟩ₖ ∈ booleanOrder B m c z := by
        intro x hx
        have hxLe := (h.compl_le_compl_iff hd (h.compl_mem (hf x hx))).mpr (hLow x hx)
        rwa [h.compl_involutive (hf x hx)] at hxLe
      have hbLe := hJ.2.2 (c ‘ d) hcd hUb
      have hOut := (h.compl_le_compl_iff hb hcd).mpr hbLe
      rwa [h.compl_involutive hd] at hOut
  · intro hM
    refine ⟨hb, ?_, ?_⟩
    · intro x hx
      exact (h.compl_le_compl_iff (hf x hx) hb).mp (hM.2.1 x hx)
    · intro d hd hUb
      have hcd : c ‘ d ∈ B := h.compl_mem hd
      have hLow : ∀ x ∈ M, ⟨c ‘ d, c ‘ (f x)⟩ₖ ∈ booleanOrder B m c z := fun x hx ↦
        (h.compl_le_compl_iff (hf x hx) hd).mpr (hUb x hx)
      exact (h.compl_le_compl_iff hb hd).mp (hM.2.2 (c ‘ d) hcd hLow)

/-- Dual infinite De Morgan law: the complement of a family meet is the family join of
complements. -/
theorem isBooleanFamilyMeet_compl_iff {M : V} {f : V → V} {b : V}
    (hf : ∀ x ∈ M, f x ∈ B) (hb : b ∈ B) :
    IsBooleanFamilyMeet B m c z M f b ↔
      IsBooleanFamilyJoin B m c z M (fun x ↦ c ‘ (f x)) (c ‘ b) := by
  have h1 := h.isBooleanFamilyJoin_compl_iff (M := M) (f := fun x ↦ c ‘ (f x)) (b := c ‘ b)
    (fun x hx ↦ h.compl_mem (hf x hx)) (h.compl_mem hb)
  rw [h.compl_involutive hb] at h1
  have hEq : IsBooleanFamilyMeet B m c z M (fun x ↦ c ‘ (c ‘ (f x))) b ↔
      IsBooleanFamilyMeet B m c z M f b := by
    simp only [IsBooleanFamilyMeet]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · exact forall₂_congr fun x hx ↦ by rw [h.compl_involutive (hf x hx)]
    · exact forall₂_congr fun d _ ↦ imp_congr_left
        (forall₂_congr fun x hx ↦ by rw [h.compl_involutive (hf x hx)])
  exact (hEq.symm.trans h1.symm)

theorem isBooleanFamilyJoin_empty {f : V → V} : IsBooleanFamilyJoin B m c z ∅ f z :=
  ⟨h.zero_mem, fun _ hx ↦ False.elim (not_mem_empty hx), fun _ hd _ ↦ h.zero_le hd⟩

theorem isBooleanFamilyMeet_empty {f : V → V} : IsBooleanFamilyMeet B m c z ∅ f o :=
  ⟨h.one_mem, fun _ hx ↦ False.elim (not_mem_empty hx), fun _ hd _ ↦ h.le_one hd⟩

end IsBooleanAlgebraOn

/-! ### Boolean-Valued Structures -/

/-- A Boolean-valued set-theoretic structure `(M, eqV, memV)` over a complete Boolean algebra
`(B, j, m, c, z, o)`: `eqV, memV ∈ B ^ (M ×ˢ M)` satisfy Boolean reflexivity, symmetry,
transitivity (with meet `m`), and congruence of `memV` with respect to `eqV` (with meet `m`). -/
def IsBooleanValuedStructureOn (B j m c z o M eqV memV : V) : Prop :=
  IsCompleteBooleanAlgebraOn B j m c z o ∧
  eqV ∈ B ^ (M ×ˢ M) ∧
  memV ∈ B ^ (M ×ˢ M) ∧
  (∀ x ∈ M, eqV ‘ ⟨x, x⟩ₖ = o) ∧
  (∀ x ∈ M, ∀ y ∈ M, eqV ‘ ⟨x, y⟩ₖ = eqV ‘ ⟨y, x⟩ₖ) ∧
  (∀ x ∈ M, ∀ y ∈ M, ∀ w ∈ M,
    ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨y, w⟩ₖ⟩ₖ, eqV ‘ ⟨x, w⟩ₖ⟩ₖ ∈ booleanOrder B m c z) ∧
  (∀ x ∈ M, ∀ y ∈ M, ∀ x' ∈ M, ∀ y' ∈ M,
    ⟨m ‘ ⟨m ‘ ⟨memV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨x', x⟩ₖ⟩ₖ, eqV ‘ ⟨y', y⟩ₖ⟩ₖ,
      memV ‘ ⟨x', y'⟩ₖ⟩ₖ ∈ booleanOrder B m c z)

namespace IsBooleanValuedStructureOn
variable {B j m c z o M eqV memV : V} (h : IsBooleanValuedStructureOn B j m c z o M eqV memV)
include h

theorem isComplete : IsCompleteBooleanAlgebraOn B j m c z o := h.1
theorem isBoolean : IsBooleanAlgebraOn B j m c z o := h.1.1
theorem eqFun : eqV ∈ B ^ (M ×ˢ M) := h.2.1
theorem memFun : memV ∈ B ^ (M ×ˢ M) := h.2.2.1

theorem eqVal_mem {x y : V} (hx : x ∈ M) (hy : y ∈ M) : eqV ‘ ⟨x, y⟩ₖ ∈ B :=
  range_subset_of_mem_function h.eqFun _ (value_mem_range h.eqFun (kpair_mem_iff.mpr ⟨hx, hy⟩))

theorem memVal_mem {x y : V} (hx : x ∈ M) (hy : y ∈ M) : memV ‘ ⟨x, y⟩ₖ ∈ B :=
  range_subset_of_mem_function h.memFun _ (value_mem_range h.memFun (kpair_mem_iff.mpr ⟨hx, hy⟩))

theorem eqVal_refl {x : V} (hx : x ∈ M) : eqV ‘ ⟨x, x⟩ₖ = o := h.2.2.2.1 x hx

theorem eqVal_symm {x y : V} (hx : x ∈ M) (hy : y ∈ M) :
    eqV ‘ ⟨x, y⟩ₖ = eqV ‘ ⟨y, x⟩ₖ := h.2.2.2.2.1 x hx y hy

theorem eqVal_trans {x y w : V} (hx : x ∈ M) (hy : y ∈ M) (hw : w ∈ M) :
    ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨y, w⟩ₖ⟩ₖ, eqV ‘ ⟨x, w⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
  h.2.2.2.2.2.1 x hx y hy w hw

theorem memVal_congr {x y x' y' : V} (hx : x ∈ M) (hy : y ∈ M) (hx' : x' ∈ M) (hy' : y' ∈ M) :
    ⟨m ‘ ⟨m ‘ ⟨memV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨x', x⟩ₖ⟩ₖ, eqV ‘ ⟨y', y⟩ₖ⟩ₖ,
      memV ‘ ⟨x', y'⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
  h.2.2.2.2.2.2 x hx y hy x' hx' y' hy'

/-- Equality itself is congruent with respect to `eqV`. -/
theorem eqVal_congr {x y x' y' : V} (hx : x ∈ M) (hy : y ∈ M) (hx' : x' ∈ M) (hy' : y' ∈ M) :
    ⟨m ‘ ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨x', x⟩ₖ⟩ₖ, eqV ‘ ⟨y', y⟩ₖ⟩ₖ,
      eqV ‘ ⟨x', y'⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := h.isBoolean
  have hxy := h.eqVal_mem hx hy
  have hx'x := h.eqVal_mem hx' hx
  have hy'y := h.eqVal_mem hy' hy
  have hyy' := h.eqVal_mem hy hy'
  have hx'y := h.eqVal_mem hx' hy
  have h1 : ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨x', x⟩ₖ⟩ₖ, eqV ‘ ⟨x', y⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
    rw [hB.meet_comm hxy hx'x]
    exact h.eqVal_trans hx' hx hy
  have h2 : ⟨m ‘ ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨x', x⟩ₖ⟩ₖ, eqV ‘ ⟨y', y⟩ₖ⟩ₖ,
      m ‘ ⟨eqV ‘ ⟨x', y⟩ₖ, eqV ‘ ⟨y, y'⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
    rw [h.eqVal_symm hy' hy]
    exact hB.meet_mono (hB.meet_mem hxy hx'x) hx'y hyy' hyy' h1 (hB.order_refl hyy')
  exact hB.order_trans (hB.meet_mem (hB.meet_mem hxy hx'x) hy'y) (hB.meet_mem hx'y hyy')
    (h.eqVal_mem hx' hy') h2 (h.eqVal_trans hx' hy hy')

/-- Right-side substitution into `memV`: `memV(x, y) ⊓ eqV(y, y') ≤_B memV(x, y')`. -/
theorem memVal_congr_right {x y y' : V} (hx : x ∈ M) (hy : y ∈ M) (hy' : y' ∈ M) :
    ⟨m ‘ ⟨memV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨y, y'⟩ₖ⟩ₖ, memV ‘ ⟨x, y'⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := h.isBoolean
  have h1 := h.memVal_congr hx hy hx hy'
  rw [h.eqVal_refl hx, hB.meet_one (h.memVal_mem hx hy), h.eqVal_symm hy' hy] at h1
  exact h1

/-- Left-side substitution into `memV`: `memV(x, y) ⊓ eqV(x, x') ≤_B memV(x', y)`. -/
theorem memVal_congr_left {x y x' : V} (hx : x ∈ M) (hy : y ∈ M) (hx' : x' ∈ M) :
    ⟨m ‘ ⟨memV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨x, x'⟩ₖ⟩ₖ, memV ‘ ⟨x', y⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := h.isBoolean
  have h1 := h.memVal_congr hx hy hx' hy
  rw [h.eqVal_refl hy, hB.meet_one (hB.meet_mem (h.memVal_mem hx hy) (h.eqVal_mem hx' hx)),
    h.eqVal_symm hx' hx] at h1
  exact h1

end IsBooleanValuedStructureOn

/-! ### Boolean Valuation of First-Order Formulas -/

/-- The Boolean truth value `⟦φ⟧` of a first-order formula `φ : Semiformula ℒₛₑₜ ξ n` in a
Boolean-valued structure `(B, j, m, c, z, o, M, eqV, memV)` under assignments `e : Fin n → V`
and `ε : ξ → V`. -/
noncomputable def booleanVal {ξ : Type*} {n : ℕ}
    (B j m c z o M eqV memV : V)
    (e : Fin n → V) (ε : ξ → V) : Semiformula ℒₛₑₜ ξ n → V
  | ⊤ => o
  | ⊥ => z
  | .rel r v =>
    match r with
    | Language.Set.Rel.eq => eqV ‘ ⟨(v 0).val (M := V) e ε, (v 1).val (M := V) e ε⟩ₖ
    | Language.Set.Rel.mem => memV ‘ ⟨(v 0).val (M := V) e ε, (v 1).val (M := V) e ε⟩ₖ
  | .nrel r v =>
    match r with
    | Language.Set.Rel.eq => c ‘ (eqV ‘ ⟨(v 0).val (M := V) e ε, (v 1).val (M := V) e ε⟩ₖ)
    | Language.Set.Rel.mem => c ‘ (memV ‘ ⟨(v 0).val (M := V) e ε, (v 1).val (M := V) e ε⟩ₖ)
  | φ ⋏ ψ =>
    m ‘ ⟨booleanVal B j m c z o M eqV memV e ε φ, booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ
  | φ ⋎ ψ =>
    j ‘ ⟨booleanVal B j m c z o M eqV memV e ε φ, booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ
  | ∀¹ φ =>
    booleanFamilyMeet B m c z M (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ)
  | ∃¹ φ =>
    booleanFamilyJoin B m c z M (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ)

/-- The Boolean truth value of a closed sentence `σ : Sentence ℒₛₑₜ`. -/
noncomputable abbrev booleanValSentence (B j m c z o M eqV memV : V) (σ : Sentence ℒₛₑₜ) : V :=
  booleanVal B j m c z o M eqV memV ![] Empty.elim σ

/-- A sentence holds in a Boolean-valued structure when its Boolean value is `o`. -/
def BooleanModelsSentence (B j m c z o M eqV memV : V) (σ : Sentence ℒₛₑₜ) : Prop :=
  booleanValSentence B j m c z o M eqV memV σ = o

/-- A theory holds in a Boolean-valued structure when every sentence in it evaluates to `o`. -/
def BooleanModelsTheory (B j m c z o M eqV memV : V) (T : Theory ℒₛₑₜ) : Prop :=
  ∀ σ ∈ T, BooleanModelsSentence B j m c z o M eqV memV σ

section BasicEquations
variable {B j m c z o M eqV memV : V} {ξ : Type*} {n : ℕ}

@[simp] theorem booleanVal_verum (e : Fin n → V) (ε : ξ → V) :
    booleanVal B j m c z o M eqV memV e ε ⊤ = o := rfl

@[simp] theorem booleanVal_falsum (e : Fin n → V) (ε : ξ → V) :
    booleanVal B j m c z o M eqV memV e ε ⊥ = z := rfl

@[simp] theorem booleanVal_rel_eq (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (.rel Language.Set.Rel.eq v) =
      eqV ‘ ⟨(v 0).val (M := V) e ε, (v 1).val (M := V) e ε⟩ₖ := rfl

@[simp] theorem booleanVal_rel_mem (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (.rel Language.Set.Rel.mem v) =
      memV ‘ ⟨(v 0).val (M := V) e ε, (v 1).val (M := V) e ε⟩ₖ := rfl

@[simp] theorem booleanVal_nrel_eq (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (.nrel Language.Set.Rel.eq v) =
      c ‘ (eqV ‘ ⟨(v 0).val (M := V) e ε, (v 1).val (M := V) e ε⟩ₖ) := rfl

@[simp] theorem booleanVal_nrel_mem (e : Fin n → V) (ε : ξ → V) (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (.nrel Language.Set.Rel.mem v) =
      c ‘ (memV ‘ ⟨(v 0).val (M := V) e ε, (v 1).val (M := V) e ε⟩ₖ) := rfl

@[simp] theorem booleanVal_and (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (φ ⋏ ψ) =
      m ‘ ⟨booleanVal B j m c z o M eqV memV e ε φ,
           booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ := rfl

@[simp] theorem booleanVal_or (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (φ ⋎ ψ) =
      j ‘ ⟨booleanVal B j m c z o M eqV memV e ε φ,
           booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ := rfl

@[simp] theorem booleanVal_all (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    booleanVal B j m c z o M eqV memV e ε (∀¹ φ) =
      booleanFamilyMeet B m c z M (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ) := rfl

@[simp] theorem booleanVal_exs (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    booleanVal B j m c z o M eqV memV e ε (∃¹ φ) =
      booleanFamilyJoin B m c z M (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ) := rfl

/-- Syntactic rewriting commutes with Boolean valuation. -/
theorem booleanVal_rew {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ}
    (e₂ : Fin n₂ → V) (ε₂ : ξ₂ → V)
    (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (φ : Semiformula ℒₛₑₜ ξ₁ n₁) :
    booleanVal B j m c z o M eqV memV e₂ ε₂ (ω ▹ φ) =
    booleanVal B j m c z o M eqV memV
      (Semiterm.val (M := V) e₂ ε₂ ∘ ω ∘ Semiterm.bvar)
      (Semiterm.val (M := V) e₂ ε₂ ∘ ω ∘ Semiterm.fvar) φ := by
  match φ with
  | ⊤ => rfl
  | ⊥ => rfl
  | .rel r v =>
    cases r <;> simp [Semiterm.val_rew]
  | .nrel r v =>
    cases r <;> simp [Semiterm.val_rew]
  | φ ⋏ ψ =>
    simp only [LogicalConnective.HomClass.map_and, booleanVal_and,
      booleanVal_rew e₂ ε₂ ω φ, booleanVal_rew e₂ ε₂ ω ψ]
  | φ ⋎ ψ =>
    simp only [LogicalConnective.HomClass.map_or, booleanVal_or,
      booleanVal_rew e₂ ε₂ ω φ, booleanVal_rew e₂ ε₂ ω ψ]
  | ∀¹ φ =>
    simp only [Rewriting.app_all, booleanVal_all]
    congr 1
    funext x
    rw [booleanVal_rew (x :> e₂) ε₂ ω.q φ]
    congr 1
    · funext i
      cases i using Fin.cases <;> simp [Function.comp_def]
    · funext a
      simp [Function.comp_def]
  | ∃¹ φ =>
    simp only [Rewriting.app_exs, booleanVal_exs]
    congr 1
    funext x
    rw [booleanVal_rew (x :> e₂) ε₂ ω.q φ]
    congr 1
    · funext i
      cases i using Fin.cases <;> simp [Function.comp_def]
    · funext a
      simp [Function.comp_def]

theorem booleanVal_substs {k : ℕ} (e : Fin n → V) (ε : ξ → V)
    (w : Fin k → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ k) :
    booleanVal B j m c z o M eqV memV e ε (φ ⇜ w) =
    booleanVal B j m c z o M eqV memV (fun i ↦ (w i).val (M := V) e ε) ε φ := by
  rw [booleanVal_rew]
  congr 1

theorem booleanVal_emb {ξ' : Type*} (e : Fin n → V) (ε : ξ' → V) (φ : Semisentence ℒₛₑₜ n) :
    booleanVal B j m c z o M eqV memV e ε (Rewriting.emb φ : Semiformula ℒₛₑₜ ξ' n) =
    booleanVal B j m c z o M eqV memV e Empty.elim φ := by
  rw [booleanVal_rew]
  congr 1
  · funext a
    exact Empty.elim a

theorem booleanVal_shift (e : Fin n → V) (ε : ℕ → V) (a : V) (φ : Semiproposition ℒₛₑₜ n) :
    booleanVal B j m c z o M eqV memV e (a :>ₙ ε) (Rewriting.shift φ) =
    booleanVal B j m c z o M eqV memV e ε φ := by
  rw [booleanVal_rew]
  congr 1

theorem booleanVal_free (e : Fin n → V) (ε : ℕ → V) (a : V)
    (φ : Semiproposition ℒₛₑₜ (n + 1)) :
    booleanVal B j m c z o M eqV memV e (a :>ₙ ε) (Rewriting.free φ) =
    booleanVal B j m c z o M eqV memV (e <: a) ε φ := by
  rw [booleanVal_rew]
  congr 1
  funext i
  cases i using Fin.lastCases with
  | last => simp [Function.comp_def]
  | cast i => simp [Function.comp_def]

theorem booleanVal_free_zero (ε : ℕ → V) (a : V) (φ : Semiproposition ℒₛₑₜ 1) :
    booleanVal B j m c z o M eqV memV ![] (a :>ₙ ε) (Rewriting.free φ) =
    booleanVal B j m c z o M eqV memV ![a] ε φ := by
  rw [booleanVal_free]
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp

theorem booleanVal_subst_single (ε : ℕ → V) (t : Term ℒₛₑₜ ℕ)
    (φ : Semiproposition ℒₛₑₜ 1) :
    booleanVal B j m c z o M eqV memV ![] ε (φ/[t]) =
    booleanVal B j m c z o M eqV memV ![t.val (M := V) ![] ε] ε φ := by
  rw [booleanVal_substs]
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp

theorem booleanVal_congr_fvars [DecidableEq ξ] {n : ℕ} {e : Fin n → V} {ε₁ ε₂ : ξ → V}
    {φ : Semiformula ℒₛₑₜ ξ n}
    (hEq : ∀ a, φ.FVar? a → ε₁ a = ε₂ a) :
    booleanVal B j m c z o M eqV memV e ε₁ φ =
    booleanVal B j m c z o M eqV memV e ε₂ φ := by
  match φ with
  | ⊤ => rfl
  | ⊥ => rfl
  | .rel r v =>
    cases r with
    | eq =>
      have hTerm (i : Fin 2) : (v i).val (M := V) e ε₁ = (v i).val (M := V) e ε₂ := by
        cases hvi : v i with
        | bvar _ => rfl
        | fvar a => exact hEq a (by rw [Semiformula.fvar?_rel]; exact ⟨i, by simp [hvi]⟩)
        | func f _ => exact Empty.elim f
      simp only [booleanVal_rel_eq, hTerm 0, hTerm 1]
    | mem =>
      have hTerm (i : Fin 2) : (v i).val (M := V) e ε₁ = (v i).val (M := V) e ε₂ := by
        cases hvi : v i with
        | bvar _ => rfl
        | fvar a => exact hEq a (by rw [Semiformula.fvar?_rel]; exact ⟨i, by simp [hvi]⟩)
        | func f _ => exact Empty.elim f
      simp only [booleanVal_rel_mem, hTerm 0, hTerm 1]
  | .nrel r v =>
    cases r with
    | eq =>
      have hTerm (i : Fin 2) : (v i).val (M := V) e ε₁ = (v i).val (M := V) e ε₂ := by
        cases hvi : v i with
        | bvar _ => rfl
        | fvar a => exact hEq a (by rw [Semiformula.fvar?_nrel]; exact ⟨i, by simp [hvi]⟩)
        | func f _ => exact Empty.elim f
      simp only [booleanVal_nrel_eq, hTerm 0, hTerm 1]
    | mem =>
      have hTerm (i : Fin 2) : (v i).val (M := V) e ε₁ = (v i).val (M := V) e ε₂ := by
        cases hvi : v i with
        | bvar _ => rfl
        | fvar a => exact hEq a (by rw [Semiformula.fvar?_nrel]; exact ⟨i, by simp [hvi]⟩)
        | func f _ => exact Empty.elim f
      simp only [booleanVal_nrel_mem, hTerm 0, hTerm 1]
  | φ ⋏ ψ =>
    simp only [booleanVal_and,
      booleanVal_congr_fvars (φ := φ) (fun a ha ↦ hEq a (by simp [ha])),
      booleanVal_congr_fvars (φ := ψ) (fun a ha ↦ hEq a (by simp [ha]))]
  | φ ⋎ ψ =>
    simp only [booleanVal_or,
      booleanVal_congr_fvars (φ := φ) (fun a ha ↦ hEq a (by simp [ha])),
      booleanVal_congr_fvars (φ := ψ) (fun a ha ↦ hEq a (by simp [ha]))]
  | ∀¹ φ =>
    simp only [booleanVal_all]
    congr 1
    funext x
    exact booleanVal_congr_fvars (φ := φ) (fun a ha ↦ hEq a (by simpa using ha))
  | ∃¹ φ =>
    simp only [booleanVal_exs]
    congr 1
    funext x
    exact booleanVal_congr_fvars (φ := φ) (fun a ha ↦ hEq a (by simpa using ha))

end BasicEquations

/-! ### Definability and Membership in Pure Z -/

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
private theorem semiterm_val_mem {ξ : Type*} {n : ℕ} {M : V}
    (t : Semiterm ℒₛₑₜ ξ n) {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M) :
    t.val (M := V) e ε ∈ M := by
  cases t with
  | bvar i => exact he i
  | fvar a => exact hε a
  | func f _ => exact Empty.elim f

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
private theorem semiterm_val_definable {ξ : Type*} {n : ℕ} (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    Language.DefinableFunction ℒₛₑₜ (fun e : Fin n → V ↦ t.val (M := V) e ε) := by
  cases t with
  | bvar i => exact Language.DefinableFunction.projection i
  | fvar a => exact Language.DefinableFunction.const (ε a)
  | func f _ => exact Empty.elim f

private theorem definable_binOp_graph {n : ℕ} {R₁ R₂ : (Fin (n + 1) → V) → Prop} (op : V)
    (hR₁ : Language.Definable ℒₛₑₜ R₁) (hR₂ : Language.Definable ℒₛₑₜ R₂) :
    Language.Definable ℒₛₑₜ (fun v : Fin (n + 1) → V ↦
      ∃ u : V, ∃ w : V, R₁ (u :> (v ·.succ)) ∧ R₂ (w :> (v ·.succ)) ∧ v 0 = op ‘ ⟨u, w⟩ₖ) := by
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.and
  · have hr := hR₁.retraction (1 :> fun i : Fin n ↦ i.succ.succ.succ)
    apply hr.of_iff
    intro x
    apply iff_of_eq
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  · apply Language.Definable.and
    · have hr := hR₂.retraction (0 :> fun i : Fin n ↦ i.succ.succ.succ)
      apply hr.of_iff
      intro x
      apply iff_of_eq
      congr 1
      funext i
      cases i using Fin.cases <;> rfl
    · exact Language.DefinableRel.comp (P := Eq)
        (Language.DefinableFunction.projection (2 : Fin (n + 3)))
        (Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction.const op)
          (Language.DefinableFunction₂.comp (F := kpair)
            (Language.DefinableFunction.projection (1 : Fin (n + 3)))
            (Language.DefinableFunction.projection (0 : Fin (n + 3)))))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
private theorem definable_image_pred {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (M : V) (e : Fin n → V) (hR : Language.Definable ℒₛₑₜ R) :
    ℒₛₑₜ-predicate[V] (fun y : V ↦ ∃ x : V, x ∈ M ∧ R (y :> x :> e)) := by
  apply Language.Definable.exs
  apply Language.Definable.and
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const M)
      (Language.DefinableFunction.projection (0 : Fin 2))
  · let f : Fin (n + 2) → (Fin 2 → V) → V :=
      (fun w ↦ w 1) :> (fun w ↦ w 0) :> fun i _ ↦ e i
    have hf : ∀ i, Language.DefinableFunction ℒₛₑₜ (f i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact Language.DefinableFunction.projection (1 : Fin 2)
      | succ i =>
        cases i using Fin.cases with
        | zero => exact Language.DefinableFunction.projection (0 : Fin 2)
        | succ j => exact Language.DefinableFunction.const (e j)
    have hs := Language.Definable.substitution hR hf
    apply hs.of_iff
    intro w
    apply iff_of_eq
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

private theorem definable_familyUpperBound_rel {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B M O : V) (hR : Language.Definable ℒₛₑₜ R) :
    Language.Definable ℒₛₑₜ (fun v : Fin (n + 1) → V ↦
      v 0 ∈ B ∧ ∀ x : V, x ∈ M → ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨y, v 0⟩ₖ ∈ O) := by
  apply Language.Definable.and
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const B)
      (Language.DefinableFunction.projection (0 : Fin (n + 1)))
  · apply Language.Definable.all
    apply Language.Definable.imp
    · exact Language.DefinableRel.comp (P := Membership.mem)
        (Language.DefinableFunction.const M)
        (Language.DefinableFunction.projection (0 : Fin (n + 2)))
    · apply Language.Definable.all
      apply Language.Definable.imp
      · have hr := hR.retraction (0 :> 1 :> fun i : Fin n ↦ i.succ.succ.succ)
        apply hr.of_iff
        intro w
        apply iff_of_eq
        congr 1
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
      · exact Language.DefinableRel.comp (P := Membership.mem)
          (Language.DefinableFunction.const O)
          (Language.DefinableFunction₂.comp (F := kpair)
            (Language.DefinableFunction.projection (0 : Fin (n + 3)))
            (Language.DefinableFunction.projection (2 : Fin (n + 3))))

private theorem definable_familyLowerBound_rel {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B M O : V) (hR : Language.Definable ℒₛₑₜ R) :
    Language.Definable ℒₛₑₜ (fun v : Fin (n + 1) → V ↦
      v 0 ∈ B ∧ ∀ x : V, x ∈ M → ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨v 0, y⟩ₖ ∈ O) := by
  apply Language.Definable.and
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const B)
      (Language.DefinableFunction.projection (0 : Fin (n + 1)))
  · apply Language.Definable.all
    apply Language.Definable.imp
    · exact Language.DefinableRel.comp (P := Membership.mem)
        (Language.DefinableFunction.const M)
        (Language.DefinableFunction.projection (0 : Fin (n + 2)))
    · apply Language.Definable.all
      apply Language.Definable.imp
      · have hr := hR.retraction (0 :> 1 :> fun i : Fin n ↦ i.succ.succ.succ)
        apply hr.of_iff
        intro w
        apply iff_of_eq
        congr 1
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
      · exact Language.DefinableRel.comp (P := Membership.mem)
          (Language.DefinableFunction.const O)
          (Language.DefinableFunction₂.comp (F := kpair)
            (Language.DefinableFunction.projection (2 : Fin (n + 3)))
            (Language.DefinableFunction.projection (0 : Fin (n + 3))))

private theorem definable_familyJoin_graph {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B M O : V) (hR : Language.Definable ℒₛₑₜ R) :
    Language.Definable ℒₛₑₜ (fun v : Fin (n + 1) → V ↦
      (v 0 ∈ B ∧ ∀ x : V, x ∈ M → ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨y, v 0⟩ₖ ∈ O) ∧
      ∀ d : V,
        (d ∈ B ∧ ∀ x : V, x ∈ M → ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨y, d⟩ₖ ∈ O) →
        ⟨v 0, d⟩ₖ ∈ O) := by
  have hUB := definable_familyUpperBound_rel B M O hR
  apply Language.Definable.and hUB
  apply Language.Definable.all
  apply Language.Definable.imp
  · have hr := hUB.retraction (0 :> fun i : Fin n ↦ i.succ.succ)
    apply hr.of_iff
    intro w
    apply iff_of_eq
    congr 1
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const O)
      (Language.DefinableFunction₂.comp (F := kpair)
        (Language.DefinableFunction.projection (1 : Fin (n + 2)))
        (Language.DefinableFunction.projection (0 : Fin (n + 2))))

private theorem definable_familyMeet_graph {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B M O : V) (hR : Language.Definable ℒₛₑₜ R) :
    Language.Definable ℒₛₑₜ (fun v : Fin (n + 1) → V ↦
      (v 0 ∈ B ∧ ∀ x : V, x ∈ M → ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨v 0, y⟩ₖ ∈ O) ∧
      ∀ d : V,
        (d ∈ B ∧ ∀ x : V, x ∈ M → ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨d, y⟩ₖ ∈ O) →
        ⟨d, v 0⟩ₖ ∈ O) := by
  have hLB := definable_familyLowerBound_rel B M O hR
  apply Language.Definable.and hLB
  apply Language.Definable.all
  apply Language.Definable.imp
  · have hr := hLB.retraction (0 :> fun i : Fin n ↦ i.succ.succ)
    apply hr.of_iff
    intro w
    apply iff_of_eq
    congr 1
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const O)
      (Language.DefinableFunction₂.comp (F := kpair)
        (Language.DefinableFunction.projection (0 : Fin (n + 2)))
        (Language.DefinableFunction.projection (1 : Fin (n + 2))))

namespace IsBooleanValuedStructureOn
variable {B j m c z o M eqV memV : V} (h : IsBooleanValuedStructureOn B j m c z o M eqV memV)
include h

/-- Core well-definedness & definability theorem (pure `Z`): for every formula `φ` and parameter
assignment `ε : ξ → M`, `booleanVal` always lands in `B` on `M`-tuples and its graph on `M`-tuples
is first-order definable over `V`. -/
theorem booleanVal_mem_and_definable {ξ : Type*} {n : ℕ}
    (ε : ξ → V) (hε : ∀ a, ε a ∈ M) (φ : Semiformula ℒₛₑₜ ξ n) :
    (∀ e : Fin n → V, (∀ i, e i ∈ M) → booleanVal B j m c z o M eqV memV e ε φ ∈ B) ∧
    ∃ R : (Fin (n + 1) → V) → Prop,
      Language.Definable ℒₛₑₜ R ∧
      ∀ (e : Fin n → V), (∀ i, e i ∈ M) →
        ∀ b : V, R (b :> e) ↔ b = booleanVal B j m c z o M eqV memV e ε φ := by
  have hB := h.isBoolean
  induction φ with
  | verum =>
    refine ⟨fun _ _ ↦ hB.one_mem, fun v ↦ v 0 = o,
      Language.DefinableFunction.const o, fun _ _ _ ↦ Iff.rfl⟩
  | falsum =>
    refine ⟨fun _ _ ↦ hB.zero_mem, fun v ↦ v 0 = z,
      Language.DefinableFunction.const z, fun _ _ _ ↦ Iff.rfl⟩
  | rel r v =>
    cases r with
    | eq =>
      refine ⟨fun e he ↦ h.eqVal_mem (semiterm_val_mem (v 0) he hε) (semiterm_val_mem (v 1) he hε),
        _, Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction.const eqV)
          (Language.DefinableFunction₂.comp (F := kpair)
            (semiterm_val_definable ε (v 0)) (semiterm_val_definable ε (v 1))),
        fun _ _ _ ↦ Iff.rfl⟩
    | mem =>
      refine ⟨fun e he ↦ h.memVal_mem (semiterm_val_mem (v 0) he hε) (semiterm_val_mem (v 1) he hε),
        _, Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction.const memV)
          (Language.DefinableFunction₂.comp (F := kpair)
            (semiterm_val_definable ε (v 0)) (semiterm_val_definable ε (v 1))),
        fun _ _ _ ↦ Iff.rfl⟩
  | nrel r v =>
    cases r with
    | eq =>
      refine ⟨fun e he ↦ hB.compl_mem
          (h.eqVal_mem (semiterm_val_mem (v 0) he hε) (semiterm_val_mem (v 1) he hε)),
        _, Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction.const c)
          (Language.DefinableFunction₂.comp (F := value)
            (Language.DefinableFunction.const eqV)
            (Language.DefinableFunction₂.comp (F := kpair)
              (semiterm_val_definable ε (v 0)) (semiterm_val_definable ε (v 1)))),
        fun _ _ _ ↦ Iff.rfl⟩
    | mem =>
      refine ⟨fun e he ↦ hB.compl_mem
          (h.memVal_mem (semiterm_val_mem (v 0) he hε) (semiterm_val_mem (v 1) he hε)),
        _, Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction.const c)
          (Language.DefinableFunction₂.comp (F := value)
            (Language.DefinableFunction.const memV)
            (Language.DefinableFunction₂.comp (F := kpair)
              (semiterm_val_definable ε (v 0)) (semiterm_val_definable ε (v 1)))),
        fun _ _ _ ↦ Iff.rfl⟩
  | and φ ψ ihφ ihψ =>
    obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := ihφ
    obtain ⟨hMemψ, Rψ, hDefψ, hSpecψ⟩ := ihψ
    refine ⟨fun e he ↦ hB.meet_mem (hMemφ e he) (hMemψ e he),
      _, definable_binOp_graph m hDefφ hDefψ, ?_⟩
    intro e he b
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨u, w, hu, hw, rfl⟩
      rw [(hSpecφ e he u).mp hu, (hSpecψ e he w).mp hw]
      rfl
    · rintro rfl
      exact ⟨_, _, (hSpecφ e he _).mpr rfl, (hSpecψ e he _).mpr rfl, rfl⟩
  | or φ ψ ihφ ihψ =>
    obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := ihφ
    obtain ⟨hMemψ, Rψ, hDefψ, hSpecψ⟩ := ihψ
    refine ⟨fun e he ↦ hB.join_mem (hMemφ e he) (hMemψ e he),
      _, definable_binOp_graph j hDefφ hDefψ, ?_⟩
    intro e he b
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨u, w, hu, hw, rfl⟩
      rw [(hSpecφ e he u).mp hu, (hSpecψ e he w).mp hw]
      rfl
    · rintro rfl
      exact ⟨_, _, (hSpecφ e he _).mpr rfl, (hSpecψ e he _).mpr rfl, rfl⟩
  | all φ ih =>
    obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := ih
    have hMeetExists : ∀ (e : Fin _ → V), (∀ i, e i ∈ M) →
        IsBooleanFamilyMeet B m c z M
          (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ)
          (booleanVal B j m c z o M eqV memV e ε (∀¹ φ)) := by
      intro e he
      let H : V := sep B (fun y ↦ ∃ x : V, x ∈ M ∧ Rφ (y :> x :> e))
        (definable_image_pred M e hDefφ)
      have hH : ∀ y, y ∈ H ↔ ∃ x ∈ M, y = booleanVal B j m c z o M eqV memV (x :> e) ε φ := by
        intro y
        simp only [H, mem_sep_iff]
        constructor
        · rintro ⟨_, x, hx, hRxy⟩
          exact ⟨x, hx, (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hRxy⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨hMemφ (x :> e) (fun i ↦ Fin.cases hx he i), x, hx,
            (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl⟩
      obtain ⟨b₀, hb₀⟩ := (h.isComplete.2 H sep_subset).2
      have hFam := isBooleanFamilyMeet_of_isBooleanMeet hH hb₀
      rw [booleanVal_all, hB.booleanFamilyMeet_eq_of hFam]
      exact hFam
    refine ⟨fun e he ↦ (hMeetExists e he).1,
      _, definable_familyMeet_graph B M (booleanOrder B m c z) hDefφ, ?_⟩
    intro e he b
    have hEqLB (d : V) :
        (∀ x : V, x ∈ M → ∀ y : V, Rφ (y :> x :> e) → ⟨d, y⟩ₖ ∈ booleanOrder B m c z) ↔
        (∀ x ∈ M, ⟨d, booleanVal B j m c z o M eqV memV (x :> e) ε φ⟩ₖ ∈ booleanOrder B m c z) := by
      constructor
      · intro hAll x hx
        exact hAll x hx _ ((hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl)
      · intro hAll x hx y hy
        rw [(hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hy]
        exact hAll x hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨⟨hbB, hLB⟩, hGreat⟩
      have hFam : IsBooleanFamilyMeet B m c z M
          (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ) b :=
        ⟨hbB, (hEqLB b).mp hLB, fun d hd hD ↦ hGreat d ⟨hd, (hEqLB d).mpr hD⟩⟩
      exact hB.isBooleanFamilyMeet_unique hFam (hMeetExists e he)
    · rintro rfl
      have hM := hMeetExists e he
      exact ⟨⟨hM.1, (hEqLB _).mpr hM.2.1⟩, fun d ⟨hd, hD⟩ ↦ hM.2.2 d hd ((hEqLB d).mp hD)⟩
  | exs φ ih =>
    obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := ih
    have hJoinExists : ∀ (e : Fin _ → V), (∀ i, e i ∈ M) →
        IsBooleanFamilyJoin B m c z M
          (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ)
          (booleanVal B j m c z o M eqV memV e ε (∃¹ φ)) := by
      intro e he
      let H : V := sep B (fun y ↦ ∃ x : V, x ∈ M ∧ Rφ (y :> x :> e))
        (definable_image_pred M e hDefφ)
      have hH : ∀ y, y ∈ H ↔ ∃ x ∈ M, y = booleanVal B j m c z o M eqV memV (x :> e) ε φ := by
        intro y
        simp only [H, mem_sep_iff]
        constructor
        · rintro ⟨_, x, hx, hRxy⟩
          exact ⟨x, hx, (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hRxy⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨hMemφ (x :> e) (fun i ↦ Fin.cases hx he i), x, hx,
            (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl⟩
      obtain ⟨b₀, hb₀⟩ := (h.isComplete.2 H sep_subset).1
      have hFam := isBooleanFamilyJoin_of_isBooleanJoin hH hb₀
      rw [booleanVal_exs, hB.booleanFamilyJoin_eq_of hFam]
      exact hFam
    refine ⟨fun e he ↦ (hJoinExists e he).1,
      _, definable_familyJoin_graph B M (booleanOrder B m c z) hDefφ, ?_⟩
    intro e he b
    have hEqUB (d : V) :
        (∀ x : V, x ∈ M → ∀ y : V, Rφ (y :> x :> e) → ⟨y, d⟩ₖ ∈ booleanOrder B m c z) ↔
        (∀ x ∈ M, ⟨booleanVal B j m c z o M eqV memV (x :> e) ε φ, d⟩ₖ ∈ booleanOrder B m c z) := by
      constructor
      · intro hAll x hx
        exact hAll x hx _ ((hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl)
      · intro hAll x hx y hy
        rw [(hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hy]
        exact hAll x hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨⟨hbB, hUB⟩, hLeast⟩
      have hFam : IsBooleanFamilyJoin B m c z M
          (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ) b :=
        ⟨hbB, (hEqUB b).mp hUB, fun d hd hD ↦ hLeast d ⟨hd, (hEqUB d).mpr hD⟩⟩
      exact hB.isBooleanFamilyJoin_unique hFam (hJoinExists e he)
    · rintro rfl
      have hJ := hJoinExists e he
      exact ⟨⟨hJ.1, (hEqUB _).mpr hJ.2.1⟩, fun d ⟨hd, hD⟩ ↦ hJ.2.2 d hd ((hEqUB d).mp hD)⟩

theorem booleanVal_mem {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε φ ∈ B :=
  (h.booleanVal_mem_and_definable ε hε φ).1 e he

theorem booleanValSentence_mem (σ : Sentence ℒₛₑₜ) :
    booleanValSentence B j m c z o M eqV memV σ ∈ B :=
  h.booleanVal_mem (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a) σ

/-- For `∃¹ φ`, the Boolean value is the least upper bound of `{⟦φ(x, e)⟧ | x ∈ M}` in `B`,
realized as an internal subset `H ⊆ B`. -/
theorem booleanVal_exs_exists_joinSet {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ∃ H : V, H ⊆ B ∧
      (∀ y, y ∈ H ↔ ∃ x ∈ M, y = booleanVal B j m c z o M eqV memV (x :> e) ε φ) ∧
      IsBooleanJoin B m c z H (booleanVal B j m c z o M eqV memV e ε (∃¹ φ)) := by
  have hB := h.isBoolean
  obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := h.booleanVal_mem_and_definable ε hε φ
  let H : V := sep B (fun y ↦ ∃ x : V, x ∈ M ∧ Rφ (y :> x :> e))
    (definable_image_pred M e hDefφ)
  have hH : ∀ y, y ∈ H ↔ ∃ x ∈ M, y = booleanVal B j m c z o M eqV memV (x :> e) ε φ := by
    intro y
    simp only [H, mem_sep_iff]
    constructor
    · rintro ⟨_, x, hx, hRxy⟩
      exact ⟨x, hx, (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hRxy⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hMemφ (x :> e) (fun i ↦ Fin.cases hx he i), x, hx,
        (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl⟩
  obtain ⟨b₀, hb₀⟩ := (h.isComplete.2 H sep_subset).1
  have hFam := isBooleanFamilyJoin_of_isBooleanJoin hH hb₀
  refine ⟨H, sep_subset, hH, ?_⟩
  rw [booleanVal_exs, hB.booleanFamilyJoin_eq_of hFam]
  exact hb₀

/-- For `∀¹ φ`, the Boolean value is the greatest lower bound of `{⟦φ(x, e)⟧ | x ∈ M}` in `B`,
realized as an internal subset `H ⊆ B`. -/
theorem booleanVal_all_exists_meetSet {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ∃ H : V, H ⊆ B ∧
      (∀ y, y ∈ H ↔ ∃ x ∈ M, y = booleanVal B j m c z o M eqV memV (x :> e) ε φ) ∧
      IsBooleanMeet B m c z H (booleanVal B j m c z o M eqV memV e ε (∀¹ φ)) := by
  have hB := h.isBoolean
  obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := h.booleanVal_mem_and_definable ε hε φ
  let H : V := sep B (fun y ↦ ∃ x : V, x ∈ M ∧ Rφ (y :> x :> e))
    (definable_image_pred M e hDefφ)
  have hH : ∀ y, y ∈ H ↔ ∃ x ∈ M, y = booleanVal B j m c z o M eqV memV (x :> e) ε φ := by
    intro y
    simp only [H, mem_sep_iff]
    constructor
    · rintro ⟨_, x, hx, hRxy⟩
      exact ⟨x, hx, (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hRxy⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hMemφ (x :> e) (fun i ↦ Fin.cases hx he i), x, hx,
        (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl⟩
  obtain ⟨b₀, hb₀⟩ := (h.isComplete.2 H sep_subset).2
  have hFam := isBooleanFamilyMeet_of_isBooleanMeet hH hb₀
  refine ⟨H, sep_subset, hH, ?_⟩
  rw [booleanVal_all, hB.booleanFamilyMeet_eq_of hFam]
  exact hb₀

theorem booleanVal_exs_isFamilyJoin {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    IsBooleanFamilyJoin B m c z M
      (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ)
      (booleanVal B j m c z o M eqV memV e ε (∃¹ φ)) := by
  obtain ⟨_, _, hH, hJoin⟩ := h.booleanVal_exs_exists_joinSet he hε φ
  exact isBooleanFamilyJoin_of_isBooleanJoin hH hJoin

theorem booleanVal_all_isFamilyMeet {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    IsBooleanFamilyMeet B m c z M
      (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε φ)
      (booleanVal B j m c z o M eqV memV e ε (∀¹ φ)) := by
  obtain ⟨_, _, hH, hMeet⟩ := h.booleanVal_all_exists_meetSet he hε φ
  exact isBooleanFamilyMeet_of_isBooleanMeet hH hMeet

/-! ### Negation, Implication, Biconditional, and Quantifier Laws -/

/-- Negation is mapped to Boolean complement on all formulas. -/
theorem booleanVal_neg {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (∼φ) =
      c ‘ (booleanVal B j m c z o M eqV memV e ε φ) := by
  have hB := h.isBoolean
  induction φ with
  | verum => exact hB.compl_one.symm
  | falsum => exact hB.compl_zero.symm
  | rel r v => cases r <;> rfl
  | nrel r v =>
    cases r with
    | eq =>
      exact (hB.compl_involutive
        (h.eqVal_mem (semiterm_val_mem (v 0) he hε) (semiterm_val_mem (v 1) he hε))).symm
    | mem =>
      exact (hB.compl_involutive
        (h.memVal_mem (semiterm_val_mem (v 0) he hε) (semiterm_val_mem (v 1) he hε))).symm
  | and φ ψ ihφ ihψ =>
    change j ‘ ⟨booleanVal B j m c z o M eqV memV e ε (∼φ),
                booleanVal B j m c z o M eqV memV e ε (∼ψ)⟩ₖ = _
    rw [ihφ he, ihψ he]
    exact (hB.deMorgan_meet (h.booleanVal_mem he hε φ) (h.booleanVal_mem he hε ψ)).symm
  | or φ ψ ihφ ihψ =>
    change m ‘ ⟨booleanVal B j m c z o M eqV memV e ε (∼φ),
                booleanVal B j m c z o M eqV memV e ε (∼ψ)⟩ₖ = _
    rw [ihφ he, ihψ he]
    exact (hB.deMorgan_join (h.booleanVal_mem he hε φ) (h.booleanVal_mem he hε ψ)).symm
  | all φ ih =>
    have hMeet := h.booleanVal_all_isFamilyMeet he hε φ
    have hJoinC := (hB.isBooleanFamilyMeet_compl_iff
      (fun x hx ↦ h.booleanVal_mem (fun i ↦ Fin.cases hx he i) hε φ) hMeet.1).mp hMeet
    have hJoinNeg : IsBooleanFamilyJoin B m c z M
        (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε (∼φ))
        (c ‘ (booleanVal B j m c z o M eqV memV e ε (∀¹ φ))) := by
      refine ⟨hJoinC.1, fun x hx ↦ ?_, fun d hd hUb ↦ hJoinC.2.2 d hd (fun x hx ↦ ?_)⟩
      · dsimp only
        rw [ih (fun i ↦ Fin.cases hx he i)]
        exact hJoinC.2.1 x hx
      · dsimp only
        rw [← ih (fun i ↦ Fin.cases hx he i)]
        exact hUb x hx
    exact hB.booleanFamilyJoin_eq_of hJoinNeg
  | exs φ ih =>
    have hJoin := h.booleanVal_exs_isFamilyJoin he hε φ
    have hMeetC := (hB.isBooleanFamilyJoin_compl_iff
      (fun x hx ↦ h.booleanVal_mem (fun i ↦ Fin.cases hx he i) hε φ) hJoin.1).mp hJoin
    have hMeetNeg : IsBooleanFamilyMeet B m c z M
        (fun x ↦ booleanVal B j m c z o M eqV memV (x :> e) ε (∼φ))
        (c ‘ (booleanVal B j m c z o M eqV memV e ε (∃¹ φ))) := by
      refine ⟨hMeetC.1, fun x hx ↦ ?_, fun d hd hLow ↦ hMeetC.2.2 d hd (fun x hx ↦ ?_)⟩
      · dsimp only
        rw [ih (fun i ↦ Fin.cases hx he i)]
        exact hMeetC.2.1 x hx
      · dsimp only
        rw [← ih (fun i ↦ Fin.cases hx he i)]
        exact hLow x hx
    exact hB.booleanFamilyMeet_eq_of hMeetNeg

theorem booleanVal_imp {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (φ 🡒 ψ) =
      j ‘ ⟨c ‘ (booleanVal B j m c z o M eqV memV e ε φ),
           booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ := by
  change j ‘ ⟨booleanVal B j m c z o M eqV memV e ε (∼φ),
              booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ = _
  rw [h.booleanVal_neg he hε φ]

theorem booleanVal_iff {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (φ 🡘 ψ) =
      m ‘ ⟨j ‘ ⟨c ‘ (booleanVal B j m c z o M eqV memV e ε φ),
                booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ,
           j ‘ ⟨c ‘ (booleanVal B j m c z o M eqV memV e ε ψ),
                booleanVal B j m c z o M eqV memV e ε φ⟩ₖ⟩ₖ := by
  change m ‘ ⟨booleanVal B j m c z o M eqV memV e ε (φ 🡒 ψ),
              booleanVal B j m c z o M eqV memV e ε (ψ 🡒 φ)⟩ₖ = _
  rw [h.booleanVal_imp he hε φ ψ, h.booleanVal_imp he hε ψ φ]

/-- Implication `φ 🡒 ψ` evaluates to `o` if and only if `⟦φ⟧ ≤_B ⟦ψ⟧`. -/
theorem booleanVal_imp_eq_one_iff {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (φ 🡒 ψ) = o ↔
      ⟨booleanVal B j m c z o M eqV memV e ε φ,
       booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ ∈ booleanOrder B m c z := by
  rw [h.booleanVal_imp he hε φ ψ]
  exact h.isBoolean.join_compl_eq_one_iff (h.booleanVal_mem he hε φ) (h.booleanVal_mem he hε ψ)

/-- Biconditional `φ 🡘 ψ` evaluates to `o` if and only if `⟦φ⟧ = ⟦ψ⟧`. -/
theorem booleanVal_iff_eq_one_iff {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (φ 🡘 ψ) = o ↔
      booleanVal B j m c z o M eqV memV e ε φ =
      booleanVal B j m c z o M eqV memV e ε ψ := by
  rw [h.booleanVal_iff he hε φ ψ]
  exact h.isBoolean.biconditional_eq_one_iff (h.booleanVal_mem he hε φ) (h.booleanVal_mem he hε ψ)

theorem booleanVal_and_eq_one_iff {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (φ ⋏ ψ) = o ↔
      booleanVal B j m c z o M eqV memV e ε φ = o ∧
      booleanVal B j m c z o M eqV memV e ε ψ = o :=
  h.isBoolean.meet_eq_one_iff (h.booleanVal_mem he hε φ) (h.booleanVal_mem he hε ψ)

theorem booleanVal_all_eq_one_iff {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    booleanVal B j m c z o M eqV memV e ε (∀¹ φ) = o ↔
      ∀ x ∈ M, booleanVal B j m c z o M eqV memV (x :> e) ε φ = o := by
  have hB := h.isBoolean
  have hMeet := h.booleanVal_all_isFamilyMeet he hε φ
  constructor
  · intro hAll x hx
    have hLe := hMeet.2.1 x hx
    rw [hAll] at hLe
    exact hB.eq_one_of_one_le (h.booleanVal_mem (fun i ↦ Fin.cases hx he i) hε φ) hLe
  · intro hInst
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro x hx
    dsimp only
    rw [hInst x hx]
    exact hB.order_refl hB.one_mem

theorem booleanVal_all_le_inst {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) {x : V} (hx : x ∈ M) :
    ⟨booleanVal B j m c z o M eqV memV e ε (∀¹ φ),
     booleanVal B j m c z o M eqV memV (x :> e) ε φ⟩ₖ ∈ booleanOrder B m c z :=
  (h.booleanVal_all_isFamilyMeet he hε φ).2.1 x hx

theorem booleanVal_inst_le_exs {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) {x : V} (hx : x ∈ M) :
    ⟨booleanVal B j m c z o M eqV memV (x :> e) ε φ,
     booleanVal B j m c z o M eqV memV e ε (∃¹ φ)⟩ₖ ∈ booleanOrder B m c z :=
  (h.booleanVal_exs_isFamilyJoin he hε φ).2.1 x hx

end IsBooleanValuedStructureOn

end FFL.FirstOrder.SetTheory

/-! ## BooleanValuedLogic -/

namespace FFL.FirstOrder.SetTheory

/-! ### Boolean-Valued Propositional, Predicate, and Equality Logic Soundness

For any Boolean-valued structure `(B, j, m, c, z, o, M, eqV, memV)` over a complete Boolean
algebra in pure `Z`, we prove:
1. **Boolean-valued sequent soundness** (`derivation_sound`, `sound`, `sound!`): every sequent
   derivable in first-order classical logic from a theory `T` holding with value `o` evaluates to
   `o`; in particular `T ⊢ σ → ⟦σ⟧ = o`, `T ⊢ ∀¹* (φ 🡒 ψ) → ⟦φ⟧ ≤_B ⟦ψ⟧`, and
   `T ⊢ ∀¹* (φ 🡘 ψ) → ⟦φ⟧ = ⟦ψ⟧`.
2. **Equality axioms (`𝗘𝗤`)** (`booleanModels_eqAxiom`, `sound_eqAxiom`): all first-order equality
   axioms evaluate to `o`, so every theorem of first-order logic with equality (`𝗘𝗤 ⊢ σ`) has
   Boolean value `o`.
3. **Direct substitutivity of equality** (`booleanVal_congr_update`, `booleanVal_congr_head`,
   `booleanVal_eq_of_eqVal_eq_one`, `eqVal_eq_one_equiv`): for any formula `φ`,
   `⟦x = y⟧ ⊓ ⟦φ(x, …)⟧ ≤_B ⟦φ(y, …)⟧`, and `⟦x = y⟧ = o` is an equivalence relation on `M`
   preserving the Boolean truth value (and validity `= o`) of every formula.
4. **Derived propositional and predicate rules**: modus ponens, transitivity of implication and
   biconditional, conjunction/disjunction/negation rules, and quantifier
   introduction/elimination. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-! ### Boolean Residuation Helpers -/

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

/-- Boolean residuation (Heyting adjunction): `a ⊓ b ≤_B d ↔ b ≤_B c ‘ a ⊔ d`. -/
theorem meet_le_iff_le_compl_join {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) :
    ⟨m ‘ ⟨a, b⟩ₖ, d⟩ₖ ∈ booleanOrder B m c z ↔
      ⟨b, j ‘ ⟨c ‘ a, d⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  simp only [mem_booleanOrder, hb, hd, h.meet_mem ha hb, h.join_mem (h.compl_mem ha) hd,
    true_and, booleanDifference]
  rw [h.deMorgan_join (h.compl_mem ha) hd, h.compl_involutive ha,
    h.meet_assoc ha hb (h.compl_mem hd), h.meet_comm ha (h.meet_mem hb (h.compl_mem hd)),
    h.meet_assoc hb (h.compl_mem hd) ha, h.meet_comm (h.compl_mem hd) ha]

/-- Contrapositive form of congruence: if `e ⊓ a ≤_B b` and `e ⊓ b ≤_B a`, then
`e ⊓ c ‘ a ≤_B c ‘ b`. -/
theorem meet_le_compl_of_meet_le {e a b : V} (he : e ∈ B) (ha : a ∈ B) (hb : b ∈ B)
    (hba : ⟨m ‘ ⟨e, b⟩ₖ, a⟩ₖ ∈ booleanOrder B m c z) :
    ⟨m ‘ ⟨e, c ‘ a⟩ₖ, c ‘ b⟩ₖ ∈ booleanOrder B m c z := by
  have h1 := (h.meet_le_iff_le_compl_join he hb ha).mp hba
  have h2 := (h.compl_le_compl_iff hb (h.join_mem (h.compl_mem he) ha)).mpr h1
  rw [h.deMorgan_join (h.compl_mem he) ha, h.compl_involutive he] at h2
  exact h2

/-- Currying for Boolean order: `(a ⊓ b) ≤_B d ↔ a ≤_B c ‘ b ⊔ d`. -/
theorem meet_le_iff_le_compl_join_right {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) :
    ⟨m ‘ ⟨a, b⟩ₖ, d⟩ₖ ∈ booleanOrder B m c z ↔
      ⟨a, j ‘ ⟨c ‘ b, d⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  rw [h.meet_comm ha hb]
  exact h.meet_le_iff_le_compl_join hb ha hd

end IsBooleanAlgebraOn

/-! ### Sequent Valuation and First-Order Soundness -/

/-- Set of values `{f a | a ∈ Γ}` for a finite multiset `Γ`. -/
noncomputable def multisetImageSet {α : Type*} (f : α → V) (Γ : Multiset α) : V :=
  Quot.liftOn Γ (fun l ↦ l.foldr (fun a s ↦ insert (f a) s) ∅) (by
    intro l₁ l₂ h
    induction h with
    | nil => rfl
    | cons x _ ih => simp only [List.foldr_cons, ih]
    | swap x y l =>
      apply mem_ext_iff.mpr; intro z
      simp only [List.foldr_cons, mem_insert]
      exact ⟨by rintro (rfl | rfl | hz) <;> simp [*],
             by rintro (rfl | rfl | hz) <;> simp [*]⟩
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

private theorem multisetImageSet_zero {α : Type*} (f : α → V) :
    multisetImageSet f 0 = ∅ := rfl

private theorem multisetImageSet_cons {α : Type*} (f : α → V) (a : α) (Γ : Multiset α) :
    multisetImageSet f (a ::ₘ Γ) = insert (f a) (multisetImageSet f Γ) :=
  Quot.inductionOn Γ fun _ ↦ rfl

private theorem mem_multisetImageSet {α : Type*} {f : α → V} {Γ : Multiset α} {x : V} :
    x ∈ multisetImageSet f Γ ↔ ∃ a ∈ Γ, x = f a := by
  induction Γ using Multiset.induction_on with
  | empty => simp [multisetImageSet_zero]
  | cons a Γ ih =>
    simp only [multisetImageSet_cons, mem_insert, Multiset.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨b, hb, rfl⟩)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr hb, rfl⟩
    · rintro ⟨b, rfl | hb, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨b, hb, rfl⟩

private theorem multisetImageSet_add {α : Type*} (f : α → V) (Γ Δ : Multiset α) :
    multisetImageSet f (Γ + Δ) = multisetImageSet f Γ ∪ multisetImageSet f Δ := by
  apply mem_ext_iff.mpr; intro x
  simp only [mem_multisetImageSet, mem_union_iff, Multiset.mem_add]
  constructor
  · rintro ⟨a, ha | ha, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, Or.inl ha, rfl⟩
    · exact ⟨a, Or.inr ha, rfl⟩

private theorem multisetImageSet_singleton {α : Type*} (f : α → V) (a : α) :
    multisetImageSet f ⦃a⦄ = {f a} := by
  change multisetImageSet f (a ::ₘ 0) = {f a}
  rw [multisetImageSet_cons, multisetImageSet_zero]
  apply mem_ext_iff.mpr; intro x
  simp only [mem_insert, mem_singleton_iff, not_mem_empty, or_false]

private theorem multisetImageSet_map {α β : Type*} (g : α → β) (f : β → V) (Γ : Multiset α) :
    multisetImageSet f (Γ.map g) = multisetImageSet (f ∘ g) Γ := by
  apply mem_ext_iff.mpr; intro x
  simp only [mem_multisetImageSet, Multiset.mem_map, Function.comp_apply]
  constructor
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨g a, ⟨a, ha, rfl⟩, rfl⟩

/-- Boolean truth value of a one-sided `LK` sequent `Γ` (join of its formulas, with `0 ↦ z`). -/
noncomputable def booleanValSequent (B j m c z o M eqV memV : V)
    (ε : ℕ → V) (Γ : LK.Sequent ℒₛₑₜ) : V :=
  Classical.epsilon (IsBooleanJoin B m c z
    (multisetImageSet (fun φ ↦ booleanVal B j m c z o M eqV memV ![] ε φ) Γ))

theorem booleanValSequent_shifts {B j m c z o M eqV memV : V}
    (ε : ℕ → V) (a : V) (Γ : LK.Sequent ℒₛₑₜ) :
    booleanValSequent B j m c z o M eqV memV (a :>ₙ ε) (Γ⁺) =
      booleanValSequent B j m c z o M eqV memV ε Γ := by
  unfold booleanValSequent
  change Classical.epsilon (IsBooleanJoin B m c z
    (multisetImageSet _ (Γ.map Rewriting.shift))) = _
  rw [multisetImageSet_map]
  have hFun :
      (fun φ ↦ booleanVal B j m c z o M eqV memV ![] (a :>ₙ ε) φ) ∘ Rewriting.shift =
      fun φ ↦ booleanVal B j m c z o M eqV memV ![] ε φ := by
    funext φ
    exact booleanVal_shift ![] ε a φ
  rw [hFun]

namespace IsBooleanValuedStructureOn
variable {B j m c z o M eqV memV : V} (h : IsBooleanValuedStructureOn B j m c z o M eqV memV)
include h

private theorem booleanValSequent_set_subset {ε : ℕ → V} (hε : ∀ k, ε k ∈ M)
    (Γ : LK.Sequent ℒₛₑₜ) :
    multisetImageSet (fun φ ↦ booleanVal B j m c z o M eqV memV ![] ε φ) Γ ⊆ B := by
  intro b hb
  obtain ⟨φ, _, rfl⟩ := mem_multisetImageSet.mp hb
  exact h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε φ

theorem booleanValSequent_isJoin {ε : ℕ → V} (hε : ∀ k, ε k ∈ M) (Γ : LK.Sequent ℒₛₑₜ) :
    IsBooleanJoin B m c z
      (multisetImageSet (fun φ ↦ booleanVal B j m c z o M eqV memV ![] ε φ) Γ)
      (booleanValSequent B j m c z o M eqV memV ε Γ) :=
  Classical.epsilon_spec (h.isComplete.2 _ (h.booleanValSequent_set_subset hε Γ)).1

theorem booleanValSequent_mem {ε : ℕ → V} (hε : ∀ k, ε k ∈ M) (Γ : LK.Sequent ℒₛₑₜ) :
    booleanValSequent B j m c z o M eqV memV ε Γ ∈ B :=
  (h.booleanValSequent_isJoin hε Γ).1.1

theorem booleanValSequent_zero {ε : ℕ → V} (hε : ∀ k, ε k ∈ M) :
    booleanValSequent B j m c z o M eqV memV ε 0 = z := by
  have hB := h.isBoolean
  have hJ := h.booleanValSequent_isJoin hε 0
  rw [multisetImageSet_zero] at hJ
  exact hB.order_antisymm hJ.1.1 hB.zero_mem
    (hJ.2 z ⟨hB.zero_mem, fun _ hx ↦ False.elim (not_mem_empty hx)⟩)
    (hB.zero_le hJ.1.1)

theorem booleanValSequent_singleton {ε : ℕ → V} (hε : ∀ k, ε k ∈ M) (φ : Proposition ℒₛₑₜ) :
    booleanValSequent B j m c z o M eqV memV ε ⦃φ⦄ =
      booleanVal B j m c z o M eqV memV ![] ε φ := by
  have hB := h.isBoolean
  have hφB := h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
  have hJ := h.booleanValSequent_isJoin hε ⦃φ⦄
  rw [multisetImageSet_singleton] at hJ
  exact hB.order_antisymm hJ.1.1 hφB
    (hJ.2 _ ⟨hφB, fun y hy ↦ by rw [mem_singleton_iff.mp hy]; exact hB.order_refl hφB⟩)
    (hJ.1.2 _ (mem_singleton_iff.mpr rfl))

theorem booleanValSequent_add {ε : ℕ → V} (hε : ∀ k, ε k ∈ M)
    (Γ Δ : LK.Sequent ℒₛₑₜ) :
    booleanValSequent B j m c z o M eqV memV ε (Γ + Δ) =
      j ‘ ⟨booleanValSequent B j m c z o M eqV memV ε Γ,
           booleanValSequent B j m c z o M eqV memV ε Δ⟩ₖ := by
  have hB := h.isBoolean
  have hJΓ := h.booleanValSequent_isJoin hε Γ
  have hJΔ := h.booleanValSequent_isJoin hε Δ
  have hJ := h.booleanValSequent_isJoin hε (Γ + Δ)
  rw [multisetImageSet_add] at hJ
  have hJMem := hB.join_mem hJΓ.1.1 hJΔ.1.1
  apply hB.order_antisymm hJ.1.1 hJMem
  · apply hJ.2 _ ⟨hJMem, fun y hy ↦ ?_⟩
    rcases mem_union_iff.mp hy with h1 | h2
    · exact hB.order_trans (h.booleanValSequent_set_subset hε Γ y h1) hJΓ.1.1 hJMem
        (hJΓ.1.2 y h1) (hB.le_join_left hJΓ.1.1 hJΔ.1.1)
    · exact hB.order_trans (h.booleanValSequent_set_subset hε Δ y h2) hJΔ.1.1 hJMem
        (hJΔ.1.2 y h2) (hB.le_join_right hJΓ.1.1 hJΔ.1.1)
  · exact hB.join_le hJΓ.1.1 hJΔ.1.1 hJ.1.1
      (hJΓ.2 _ ⟨hJ.1.1, fun y hy ↦ hJ.1.2 y (mem_union_iff.mpr (Or.inl hy))⟩)
      (hJΔ.2 _ ⟨hJ.1.1, fun y hy ↦ hJ.1.2 y (mem_union_iff.mpr (Or.inr hy))⟩)

theorem booleanValSequent_contraction {ε : ℕ → V} (hε : ∀ k, ε k ∈ M)
    (Γ : LK.Sequent ℒₛₑₜ) (φ : Proposition ℒₛₑₜ) :
    booleanValSequent B j m c z o M eqV memV ε (Γ + ⦃φ, φ⦄) =
      booleanValSequent B j m c z o M eqV memV ε (Γ + ⦃φ⦄) := by
  have hB := h.isBoolean
  have hφB := h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
  have hPair : (⦃φ, φ⦄ : LK.Sequent ℒₛₑₜ) = ⦃φ⦄ + ⦃φ⦄ := rfl
  rw [hPair, h.booleanValSequent_add hε Γ (⦃φ⦄ + ⦃φ⦄),
    h.booleanValSequent_add hε ⦃φ⦄ ⦃φ⦄, h.booleanValSequent_add hε Γ ⦃φ⦄,
    h.booleanValSequent_singleton hε φ, hB.join_self hφB]

/-- **Boolean-Valued LK Soundness**: every sequent derivable in `LK` evaluates to `o` under every
assignment `ε : ℕ → M`. -/
theorem derivation_sound {Γ : LK.Sequent ℒₛₑₜ} :
    (⊢ᴸᴷ¹ Γ) →
      ∀ (ε : ℕ → V), (∀ k, ε k ∈ M) →
        booleanValSequent B j m c z o M eqV memV ε Γ = o
  | .identity r v => fun ε hε ↦ by
    have hB := h.isBoolean
    have hRelB := h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε (.rel r v)
    have hPair : (⦃.rel r v, .nrel r v⦄ : LK.Sequent ℒₛₑₜ) = ⦃.rel r v⦄ + ⦃.nrel r v⦄ := rfl
    rw [hPair, h.booleanValSequent_add hε, h.booleanValSequent_singleton hε,
      h.booleanValSequent_singleton hε]
    have hNeg : booleanVal B j m c z o M eqV memV ![] ε (.nrel r v) =
        c ‘ (booleanVal B j m c z o M eqV memV ![] ε (.rel r v)) :=
      h.booleanVal_neg (e := ![]) (fun i ↦ Fin.elim0 i) hε (.rel r v)
    rw [hNeg, hB.join_compl hRelB]
  | .verum => fun ε hε ↦ by
    rw [h.booleanValSequent_singleton hε, booleanVal_verum]
  | .contraction (Γ := Γ) (φ := φ) d => fun ε hε ↦ by
    rw [← h.booleanValSequent_contraction hε Γ φ]
    exact derivation_sound d ε hε
  | .weakening (Γ := Γ) (φ := φ) d => fun ε hε ↦ by
    have hB := h.isBoolean
    have hφB := h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    rw [h.booleanValSequent_add hε, h.booleanValSequent_singleton hε,
      derivation_sound d ε hε, hB.join_comm hB.one_mem hφB, hB.join_one hφB]
  | .or (Γ := Γ) (φ := φ) (ψ := ψ) d => fun ε hε ↦ by
    have hd := derivation_sound d ε hε
    have hPair : (⦃φ, ψ⦄ : LK.Sequent ℒₛₑₜ) = ⦃φ⦄ + ⦃ψ⦄ := rfl
    rw [hPair, h.booleanValSequent_add hε Γ (⦃φ⦄ + ⦃ψ⦄),
      h.booleanValSequent_add hε ⦃φ⦄ ⦃ψ⦄, h.booleanValSequent_singleton hε φ,
      h.booleanValSequent_singleton hε ψ] at hd
    rw [h.booleanValSequent_add hε, h.booleanValSequent_singleton hε, booleanVal_or]
    exact hd
  | .and (Γ := Γ) (φ := φ) (ψ := ψ) dp dq => fun ε hε ↦ by
    have hB := h.isBoolean
    have hφB := h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hψB := h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε ψ
    have hΓB := h.booleanValSequent_mem hε Γ
    have hdp := derivation_sound dp ε hε
    have hdq := derivation_sound dq ε hε
    rw [h.booleanValSequent_add hε, h.booleanValSequent_singleton hε] at hdp hdq ⊢
    rw [booleanVal_and, hB.join_distrib hΓB hφB hψB, hdp, hdq, hB.meet_self hB.one_mem]
  | .all (Γ := Γ) (φ := φ) d => fun ε hε ↦ by
    have hB := h.isBoolean
    have hΓB := h.booleanValSequent_mem hε Γ
    have hMeet := h.booleanVal_all_isFamilyMeet (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hLow : ∀ a ∈ M, ⟨c ‘ (booleanValSequent B j m c z o M eqV memV ε Γ),
        booleanVal B j m c z o M eqV memV ![a] ε φ⟩ₖ ∈ booleanOrder B m c z := by
      intro a ha
      have hε' : ∀ k : ℕ, ((a :>ₙ ε) : ℕ → V) k ∈ M :=
        fun k ↦ match k with | 0 => ha | k + 1 => hε k
      have hInst := derivation_sound d (a :>ₙ ε) hε'
      rw [h.booleanValSequent_add hε', h.booleanValSequent_singleton hε',
        booleanVal_free_zero, booleanValSequent_shifts] at hInst
      have hφaB := h.booleanVal_mem (e := ![a]) (fun i ↦ by
        have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact ha) hε φ
      exact (hB.compl_le_iff_join_eq_one hΓB hφaB).mpr hInst
    have hLe : ⟨c ‘ (booleanValSequent B j m c z o M eqV memV ε Γ),
        booleanVal B j m c z o M eqV memV ![] ε (∀¹ φ)⟩ₖ ∈ booleanOrder B m c z := by
      apply hMeet.2.2 _ (hB.compl_mem hΓB)
      intro a ha
      have hCons : (a :> (![] : Fin 0 → V)) = ![a] := by
        funext i; have hi : i = 0 := Subsingleton.elim _ _; subst hi; rfl
      dsimp only
      rw [hCons]
      exact hLow a ha
    rw [h.booleanValSequent_add hε, h.booleanValSequent_singleton hε]
    exact (hB.compl_le_iff_join_eq_one hΓB hMeet.1).mp hLe
  | .exs (Γ := Γ) (φ := φ) (t := t) d => fun ε hε ↦ by
    have hB := h.isBoolean
    have htM : t.val (M := V) ![] ε ∈ M := by
      cases t with
      | bvar i => exact Fin.elim0 i
      | fvar k => exact hε k
      | func f _ => exact Empty.elim f
    have hΓB := h.booleanValSequent_mem hε Γ
    have hJoin := h.booleanVal_exs_isFamilyJoin (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have htLe : ⟨booleanVal B j m c z o M eqV memV ![] ε (φ/[t]),
        booleanVal B j m c z o M eqV memV ![] ε (∃¹ φ)⟩ₖ ∈ booleanOrder B m c z := by
      rw [booleanVal_subst_single]
      have hCons : (t.val (M := V) ![] ε :> (![] : Fin 0 → V)) = ![t.val (M := V) ![] ε] := by
        funext i; have hi : i = 0 := Subsingleton.elim _ _; subst hi; rfl
      rw [← hCons]
      exact hJoin.2.1 _ htM
    have hInst := derivation_sound d ε hε
    rw [h.booleanValSequent_add hε, h.booleanValSequent_singleton hε] at hInst ⊢
    have hLe := hB.join_mono hΓB hΓB
      (h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε (φ/[t])) hJoin.1
      (hB.order_refl hΓB) htLe
    rw [hInst] at hLe
    exact hB.eq_one_of_one_le (hB.join_mem hΓB hJoin.1) hLe
  | .cut (Γ := Γ) (Δ := Δ) (φ := φ) dp dn => fun ε hε ↦ by
    have hB := h.isBoolean
    have hφB := h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hΓB := h.booleanValSequent_mem hε Γ
    have hΔB := h.booleanValSequent_mem hε Δ
    have hp := derivation_sound dp ε hε
    have hn := derivation_sound dn ε hε
    rw [h.booleanValSequent_add hε, h.booleanValSequent_singleton hε] at hp hn
    rw [h.booleanVal_neg (e := ![]) (fun i ↦ Fin.elim0 i) hε φ] at hn
    have h1 : ⟨c ‘ (booleanValSequent B j m c z o M eqV memV ε Γ),
        booleanVal B j m c z o M eqV memV ![] ε φ⟩ₖ ∈ booleanOrder B m c z :=
      (hB.compl_le_iff_join_eq_one hΓB hφB).mpr hp
    rw [hB.join_comm hΔB (hB.compl_mem hφB)] at hn
    have h2 : ⟨booleanVal B j m c z o M eqV memV ![] ε φ,
        booleanValSequent B j m c z o M eqV memV ε Δ⟩ₖ ∈ booleanOrder B m c z := by
      have h2' := (hB.compl_le_iff_join_eq_one (hB.compl_mem hφB) hΔB).mpr hn
      rwa [hB.compl_involutive hφB] at h2'
    rw [h.booleanValSequent_add hε]
    exact (hB.compl_le_iff_join_eq_one hΓB hΔB).mp
      (hB.order_trans (hB.compl_mem hΓB) hφB hΔB h1 h2)

/-- **Boolean-Valued Sentence Soundness**: if `M` is nonempty and `T` holds in the Boolean-valued
structure, then every sentence provable from `T` evaluates to `o`. -/
theorem sound {T : Theory ℒₛₑₜ} (hNe : IsNonempty M)
    (hT : BooleanModelsTheory B j m c z o M eqV memV T)
    {σ : Sentence ℒₛₑₜ} (hd : T ⊢ σ) :
    BooleanModelsSentence B j m c z o M eqV memV σ := by
  have hB := h.isBoolean
  obtain ⟨x₀, hx₀⟩ := hNe
  rcases Theory.Proof.provable_iff.mp hd with ⟨Γ, hΓ, ⟨d⟩⟩
  let ε : ℕ → V := fun _ ↦ x₀
  have hε : ∀ k, ε k ∈ M := fun _ ↦ hx₀
  have hSeq := h.derivation_sound d ε hε
  rw [h.booleanValSequent_add hε, h.booleanValSequent_singleton hε, booleanVal_emb] at hSeq
  have hΓZero : booleanValSequent B j m c z o M eqV memV ε (∼LK.Sequent.embed Γ) = z := by
    have hJ := h.booleanValSequent_isJoin hε (∼LK.Sequent.embed Γ)
    apply hB.order_antisymm hJ.1.1 hB.zero_mem
    · apply hJ.2 z ⟨hB.zero_mem, fun y hy ↦ ?_⟩
      obtain ⟨ψ, hψ, rfl⟩ := mem_multisetImageSet.mp hy
      have hψ' : ψ ∈ (Γ.map (fun τ : Sentence ℒₛₑₜ ↦ ∼Rewriting.emb τ)) := by
        simpa [LK.Sequent.embed, Multiset.tilde_def] using hψ
      obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.mp hψ'
      have hτOne : booleanVal B j m c z o M eqV memV ![] Empty.elim τ = o :=
        hT τ (hΓ τ hτ)
      rw [h.booleanVal_neg (e := ![]) (fun i ↦ Fin.elim0 i) hε (Rewriting.emb τ),
        booleanVal_emb, hτOne, hB.compl_one]
      exact hB.order_refl hB.zero_mem
    · exact hB.zero_le hJ.1.1
  rw [hΓZero, hB.join_zero (h.booleanVal_mem (e := ![]) (fun i ↦ Fin.elim0 i)
    (fun a ↦ Empty.elim a) σ)] at hSeq
  exact hSeq

theorem sound! {T : Theory ℒₛₑₜ} (hNe : IsNonempty M)
    (hT : BooleanModelsTheory B j m c z o M eqV memV T)
    {σ : Sentence ℒₛₑₜ} (hd : T ⊢ σ) :
    BooleanModelsSentence B j m c z o M eqV memV σ :=
  h.sound hNe hT hd

/-- Universal closure `∀¹* φ` evaluates to `o` iff every `M`-tuple makes `φ` evaluate to `o`. -/
theorem booleanVal_allClosure_eq_one_iff {ξ : Type*} {k : ℕ}
    {e : Fin 0 → V} {ε : ξ → V} (hε : ∀ a, ε a ∈ M) (φ : Semiformula ℒₛₑₜ ξ k) :
    booleanVal B j m c z o M eqV memV e ε (∀¹* φ) = o ↔
      ∀ e' : Fin k → V, (∀ i, e' i ∈ M) → booleanVal B j m c z o M eqV memV e' ε φ = o := by
  induction k with
  | zero =>
    have he : e = ![] := Matrix.empty_eq e
    subst he
    constructor
    · intro h0 e' _
      have he' : e' = ![] := Matrix.empty_eq e'
      rwa [he']
    · intro hAll
      exact hAll ![] (fun i ↦ Fin.elim0 i)
  | succ k ih =>
    rw [allClosure_succ, ih (∀¹ φ)]
    constructor
    · intro hAll e' he'
      have hStep := (h.booleanVal_all_eq_one_iff (fun i ↦ he' i.succ) hε φ).mp
        (hAll (fun i ↦ e' i.succ) (fun i ↦ he' i.succ)) (e' 0) (he' 0)
      have hCons : (e' 0 :> fun i ↦ e' i.succ) = e' := by
        funext i
        cases i using Fin.cases <;> rfl
      rwa [hCons] at hStep
    · intro hAll e' he'
      refine (h.booleanVal_all_eq_one_iff he' hε φ).mpr fun x hx ↦ ?_
      exact hAll (x :> e') (fun i ↦ Fin.cases hx he' i)

/-- If `T ⊢ ∀¹* (φ 🡒 ψ)`, then `⟦φ⟧_e ≤_B ⟦ψ⟧_e` for every `M`-tuple `e`. -/
theorem le_of_provable_allClosure_imp {T : Theory ℒₛₑₜ} (hNe : IsNonempty M)
    (hT : BooleanModelsTheory B j m c z o M eqV memV T)
    {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k} (hd : T ⊢ ∀¹* (φ 🡒 ψ))
    {e : Fin k → V} (he : ∀ i, e i ∈ M) :
    ⟨booleanVal B j m c z o M eqV memV e Empty.elim φ,
     booleanVal B j m c z o M eqV memV e Empty.elim ψ⟩ₖ ∈ booleanOrder B m c z := by
  have hOne := h.sound! hNe hT hd
  have hInst := (h.booleanVal_allClosure_eq_one_iff (fun a ↦ Empty.elim a) (φ 🡒 ψ)).mp hOne e he
  exact (h.booleanVal_imp_eq_one_iff he (fun a ↦ Empty.elim a) φ ψ).mp hInst

/-- If `T ⊢ ∀¹* (φ 🡘 ψ)`, then `⟦φ⟧_e = ⟦ψ⟧_e` for every `M`-tuple `e`. -/
theorem eq_of_provable_allClosure_iff {T : Theory ℒₛₑₜ} (hNe : IsNonempty M)
    (hT : BooleanModelsTheory B j m c z o M eqV memV T)
    {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k} (hd : T ⊢ ∀¹* (φ 🡘 ψ))
    {e : Fin k → V} (he : ∀ i, e i ∈ M) :
    booleanVal B j m c z o M eqV memV e Empty.elim φ =
      booleanVal B j m c z o M eqV memV e Empty.elim ψ := by
  have hOne := h.sound! hNe hT hd
  have hInst := (h.booleanVal_allClosure_eq_one_iff (fun a ↦ Empty.elim a) (φ 🡘 ψ)).mp hOne e he
  exact (h.booleanVal_iff_eq_one_iff he (fun a ↦ Empty.elim a) φ ψ).mp hInst

/-! ### Equality Axioms (`𝗘𝗤`) Evaluate to `o` -/

/-- All first-order equality axioms (`𝗘𝗤`) evaluate to `o` in every Boolean-valued structure. -/
theorem booleanModels_eqAxiom :
    BooleanModelsTheory B j m c z o M eqV memV (𝗘𝗤 ℒₛₑₜ) := by
  have hB := h.isBoolean
  intro σ hσ
  cases hσ with
  | refl =>
    unfold BooleanModelsSentence Theory.Eq.refl
    rw [h.booleanVal_all_eq_one_iff (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
    intro x hx
    exact h.eqVal_refl hx
  | symm =>
    unfold BooleanModelsSentence Theory.Eq.symm
    rw [h.booleanVal_all_eq_one_iff (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
    intro x hx
    rw [h.booleanVal_all_eq_one_iff (fun i ↦ by
      have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx) (fun a ↦ Empty.elim a)]
    intro y hy
    have he : ∀ i : Fin 2, (y :> ![x]) i ∈ M := fun i ↦ by
      cases i using Fin.cases with
      | zero => exact hy
      | succ i => have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx
    rw [h.booleanVal_imp_eq_one_iff he (fun a ↦ Empty.elim a)]
    change ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨y, x⟩ₖ⟩ₖ ∈ booleanOrder B m c z
    rw [h.eqVal_symm hx hy]
    exact hB.order_refl (h.eqVal_mem hy hx)
  | trans =>
    unfold BooleanModelsSentence Theory.Eq.trans
    rw [h.booleanVal_all_eq_one_iff (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
    intro x hx
    rw [h.booleanVal_all_eq_one_iff (fun i ↦ by
      have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx) (fun a ↦ Empty.elim a)]
    intro y hy
    have he2 : ∀ i : Fin 2, (y :> ![x]) i ∈ M := fun i ↦ by
      cases i using Fin.cases with
      | zero => exact hy
      | succ i => have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx
    rw [h.booleanVal_all_eq_one_iff he2 (fun a ↦ Empty.elim a)]
    intro w hw
    have he3 : ∀ i : Fin 3, (w :> y :> ![x]) i ∈ M := fun i ↦ Fin.cases hw he2 i
    rw [h.booleanVal_imp_eq_one_iff he3 (fun a ↦ Empty.elim a)]
    rw [h.booleanVal_imp he3 (fun a ↦ Empty.elim a)]
    change ⟨eqV ‘ ⟨x, y⟩ₖ, j ‘ ⟨c ‘ (eqV ‘ ⟨y, w⟩ₖ), eqV ‘ ⟨x, w⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z
    exact (hB.meet_le_iff_le_compl_join_right (h.eqVal_mem hx hy) (h.eqVal_mem hy hw)
      (h.eqVal_mem hx hw)).mp (h.eqVal_trans hx hy hw)
  | funcExt f => exact Empty.elim f
  | relExt r =>
    unfold BooleanModelsSentence Theory.Eq.relExt
    rw [h.booleanVal_allClosure_eq_one_iff (fun a ↦ Empty.elim a)]
    intro e he
    cases r with
    | eq =>
      have h0 : e 0 ∈ M := he 0
      have h1 : e 1 ∈ M := he 1
      have h2 : e 2 ∈ M := he 2
      have h3 : e 3 ∈ M := he 3
      rw [h.booleanVal_imp_eq_one_iff he (fun a ↦ Empty.elim a)]
      rw [h.booleanVal_imp he (fun a ↦ Empty.elim a)]
      have hConj : booleanVal B j m c z o M eqV memV e Empty.elim
          (Matrix.conj fun i : Fin 2 ↦ “#(i.addCast 2) = #(i.addNat 2)”) =
          m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, eqV ‘ ⟨e 1, e 3⟩ₖ⟩ₖ := by
        change m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, m ‘ ⟨eqV ‘ ⟨e 1, e 3⟩ₖ, o⟩ₖ⟩ₖ = _
        rw [hB.meet_one (h.eqVal_mem h1 h3)]
      rw [hConj]
      change ⟨m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, eqV ‘ ⟨e 1, e 3⟩ₖ⟩ₖ,
        j ‘ ⟨c ‘ (eqV ‘ ⟨e 0, e 1⟩ₖ), eqV ‘ ⟨e 2, e 3⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z
      apply (hB.meet_le_iff_le_compl_join_right
        (hB.meet_mem (h.eqVal_mem h0 h2) (h.eqVal_mem h1 h3))
        (h.eqVal_mem h0 h1) (h.eqVal_mem h2 h3)).mp
      have hRearr : m ‘ ⟨m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, eqV ‘ ⟨e 1, e 3⟩ₖ⟩ₖ, eqV ‘ ⟨e 0, e 1⟩ₖ⟩ₖ =
          m ‘ ⟨m ‘ ⟨eqV ‘ ⟨e 0, e 1⟩ₖ, eqV ‘ ⟨e 2, e 0⟩ₖ⟩ₖ, eqV ‘ ⟨e 3, e 1⟩ₖ⟩ₖ := by
        rw [h.eqVal_symm h2 h0, h.eqVal_symm h3 h1,
          hB.meet_comm (hB.meet_mem (h.eqVal_mem h0 h2) (h.eqVal_mem h1 h3)) (h.eqVal_mem h0 h1),
          ← hB.meet_assoc (h.eqVal_mem h0 h1) (h.eqVal_mem h0 h2) (h.eqVal_mem h1 h3)]
      rw [hRearr]
      exact h.eqVal_congr h0 h1 h2 h3
    | mem =>
      have h0 : e 0 ∈ M := he 0
      have h1 : e 1 ∈ M := he 1
      have h2 : e 2 ∈ M := he 2
      have h3 : e 3 ∈ M := he 3
      rw [h.booleanVal_imp_eq_one_iff he (fun a ↦ Empty.elim a)]
      rw [h.booleanVal_imp he (fun a ↦ Empty.elim a)]
      have hConj : booleanVal B j m c z o M eqV memV e Empty.elim
          (Matrix.conj fun i : Fin 2 ↦ “#(i.addCast 2) = #(i.addNat 2)”) =
          m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, eqV ‘ ⟨e 1, e 3⟩ₖ⟩ₖ := by
        change m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, m ‘ ⟨eqV ‘ ⟨e 1, e 3⟩ₖ, o⟩ₖ⟩ₖ = _
        rw [hB.meet_one (h.eqVal_mem h1 h3)]
      rw [hConj]
      change ⟨m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, eqV ‘ ⟨e 1, e 3⟩ₖ⟩ₖ,
        j ‘ ⟨c ‘ (memV ‘ ⟨e 0, e 1⟩ₖ), memV ‘ ⟨e 2, e 3⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z
      apply (hB.meet_le_iff_le_compl_join_right
        (hB.meet_mem (h.eqVal_mem h0 h2) (h.eqVal_mem h1 h3))
        (h.memVal_mem h0 h1) (h.memVal_mem h2 h3)).mp
      have hRearr : m ‘ ⟨m ‘ ⟨eqV ‘ ⟨e 0, e 2⟩ₖ, eqV ‘ ⟨e 1, e 3⟩ₖ⟩ₖ, memV ‘ ⟨e 0, e 1⟩ₖ⟩ₖ =
          m ‘ ⟨m ‘ ⟨memV ‘ ⟨e 0, e 1⟩ₖ, eqV ‘ ⟨e 2, e 0⟩ₖ⟩ₖ, eqV ‘ ⟨e 3, e 1⟩ₖ⟩ₖ := by
        rw [h.eqVal_symm h2 h0, h.eqVal_symm h3 h1,
          hB.meet_comm (hB.meet_mem (h.eqVal_mem h0 h2) (h.eqVal_mem h1 h3)) (h.memVal_mem h0 h1),
          ← hB.meet_assoc (h.memVal_mem h0 h1) (h.eqVal_mem h0 h2) (h.eqVal_mem h1 h3)]
      rw [hRearr]
      exact h.memVal_congr h0 h1 h2 h3

/-- Every sentence provable in first-order logic with equality (`𝗘𝗤 ⊢ σ`) evaluates to `o`. -/
theorem sound_eqAxiom (hNe : IsNonempty M) {σ : Sentence ℒₛₑₜ} (hd : (𝗘𝗤 ℒₛₑₜ) ⊢ σ) :
    BooleanModelsSentence B j m c z o M eqV memV σ :=
  h.sound! hNe h.booleanModels_eqAxiom hd

theorem le_of_eq_provable_imp (hNe : IsNonempty M) {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k}
    (hd : (𝗘𝗤 ℒₛₑₜ) ⊢ ∀¹* (φ 🡒 ψ)) {e : Fin k → V} (he : ∀ i, e i ∈ M) :
    ⟨booleanVal B j m c z o M eqV memV e Empty.elim φ,
     booleanVal B j m c z o M eqV memV e Empty.elim ψ⟩ₖ ∈ booleanOrder B m c z :=
  h.le_of_provable_allClosure_imp hNe h.booleanModels_eqAxiom hd he

theorem eq_of_eq_provable_iff (hNe : IsNonempty M) {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k}
    (hd : (𝗘𝗤 ℒₛₑₜ) ⊢ ∀¹* (φ 🡘 ψ)) {e : Fin k → V} (he : ∀ i, e i ∈ M) :
    booleanVal B j m c z o M eqV memV e Empty.elim φ =
      booleanVal B j m c z o M eqV memV e Empty.elim ψ :=
  h.eq_of_provable_allClosure_iff hNe h.booleanModels_eqAxiom hd he

/-! ### Direct Substitutivity of Equality for Arbitrary Formulas -/

private theorem eqVal_le_term_update {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (k : Fin n) {x y : V} (hx : x ∈ M) (hy : y ∈ M) (t : Semiterm ℒₛₑₜ ξ n) :
    ⟨eqV ‘ ⟨x, y⟩ₖ,
     eqV ‘ ⟨t.val (M := V) (Function.update e k x) ε,
            t.val (M := V) (Function.update e k y) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := h.isBoolean
  cases t with
  | bvar i =>
    by_cases hik : i = k
    · subst hik
      simp only [Semiterm.val_bvar, Function.update_self]
      exact hB.order_refl (h.eqVal_mem hx hy)
    · simp only [Semiterm.val_bvar, Function.update_of_ne hik]
      rw [h.eqVal_refl (he i)]
      exact hB.le_one (h.eqVal_mem hx hy)
  | fvar a =>
    simp only [Semiterm.val_fvar]
    rw [h.eqVal_refl (hε a)]
    exact hB.le_one (h.eqVal_mem hx hy)
  | func f _ => exact Empty.elim f

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] h in
private theorem update_mem {n : ℕ} {e : Fin n → V} (he : ∀ i, e i ∈ M)
    (k : Fin n) {x : V} (hx : x ∈ M) : ∀ i, Function.update e k x i ∈ M := by
  intro i
  by_cases hik : i = k
  · subst hik; simpa using hx
  · simpa [Function.update_of_ne hik] using he i

/-- **Boolean Substitutivity of Equality** for arbitrary formulas `φ : Semiformula ℒₛₑₜ ξ n` at
any variable position `k : Fin n`: `⟦x = y⟧ ⊓ ⟦φ(x)⟧ ≤_B ⟦φ(y)⟧`. -/
theorem booleanVal_congr_update {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (k : Fin n) {x y : V} (hx : x ∈ M) (hy : y ∈ M) (φ : Semiformula ℒₛₑₜ ξ n) :
    ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, booleanVal B j m c z o M eqV memV (Function.update e k x) ε φ⟩ₖ,
     booleanVal B j m c z o M eqV memV (Function.update e k y) ε φ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := h.isBoolean
  induction φ with
  | verum =>
    exact hB.le_one (hB.meet_mem (h.eqVal_mem hx hy) hB.one_mem)
  | falsum =>
    change ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, z⟩ₖ, z⟩ₖ ∈ booleanOrder B m c z
    rw [hB.meet_zero (h.eqVal_mem hx hy)]
    exact hB.order_refl hB.zero_mem
  | rel r v =>
    have hUpdateX := update_mem he k hx
    have hUpdateY := update_mem he k hy
    have htM {m' : ℕ} {t : Semiterm ℒₛₑₜ ξ m'} {e' : Fin m' → V} (he' : ∀ i, e' i ∈ M) :
        t.val (M := V) e' ε ∈ M := by
      cases t with
      | bvar i => exact he' i
      | fvar a => exact hε a
      | func f _ => exact Empty.elim f
    have hEqXY := h.eqVal_mem hx hy
    cases r with
    | eq =>
      have ht0x := htM (t := v 0) hUpdateX
      have ht1x := htM (t := v 1) hUpdateX
      have ht0y := htM (t := v 0) hUpdateY
      have ht1y := htM (t := v 1) hUpdateY
      have hLe0 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 0).val (M := V) (Function.update e k y) ε,
                 (v 0).val (M := V) (Function.update e k x) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        rw [h.eqVal_symm ht0y ht0x]
        exact h.eqVal_le_term_update he hε k hx hy (v 0)
      have hLe1 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 1).val (M := V) (Function.update e k y) ε,
                 (v 1).val (M := V) (Function.update e k x) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        rw [h.eqVal_symm ht1y ht1x]
        exact h.eqVal_le_term_update he hε k hx hy (v 1)
      have hE0 := h.eqVal_mem ht0y ht0x
      have hE1 := h.eqVal_mem ht1y ht1x
      have hAx := h.eqVal_mem ht0x ht1x
      have hStep1 : ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨(v 0).val (M := V) (Function.update e k x) ε,
            (v 1).val (M := V) (Function.update e k x) ε⟩ₖ⟩ₖ,
          m ‘ ⟨m ‘ ⟨eqV ‘ ⟨(v 0).val (M := V) (Function.update e k x) ε,
              (v 1).val (M := V) (Function.update e k x) ε⟩ₖ,
            eqV ‘ ⟨(v 0).val (M := V) (Function.update e k y) ε,
              (v 0).val (M := V) (Function.update e k x) ε⟩ₖ⟩ₖ,
          eqV ‘ ⟨(v 1).val (M := V) (Function.update e k y) ε,
            (v 1).val (M := V) (Function.update e k x) ε⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        apply hB.le_meet (hB.meet_mem hAx hE0) hE1 (hB.meet_mem hEqXY hAx)
        · exact hB.le_meet hAx hE0 (hB.meet_mem hEqXY hAx) (hB.meet_le_right hEqXY hAx)
            (hB.order_trans (hB.meet_mem hEqXY hAx) hEqXY hE0 (hB.meet_le_left hEqXY hAx) hLe0)
        · exact hB.order_trans (hB.meet_mem hEqXY hAx) hEqXY hE1 (hB.meet_le_left hEqXY hAx) hLe1
      exact hB.order_trans (hB.meet_mem hEqXY hAx) (hB.meet_mem (hB.meet_mem hAx hE0) hE1)
        (h.eqVal_mem ht0y ht1y) hStep1 (h.eqVal_congr ht0x ht1x ht0y ht1y)
    | mem =>
      have ht0x := htM (t := v 0) hUpdateX
      have ht1x := htM (t := v 1) hUpdateX
      have ht0y := htM (t := v 0) hUpdateY
      have ht1y := htM (t := v 1) hUpdateY
      have hLe0 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 0).val (M := V) (Function.update e k y) ε,
                 (v 0).val (M := V) (Function.update e k x) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        rw [h.eqVal_symm ht0y ht0x]
        exact h.eqVal_le_term_update he hε k hx hy (v 0)
      have hLe1 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 1).val (M := V) (Function.update e k y) ε,
                 (v 1).val (M := V) (Function.update e k x) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        rw [h.eqVal_symm ht1y ht1x]
        exact h.eqVal_le_term_update he hε k hx hy (v 1)
      have hE0 := h.eqVal_mem ht0y ht0x
      have hE1 := h.eqVal_mem ht1y ht1x
      have hAx := h.memVal_mem ht0x ht1x
      have hStep1 : ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, memV ‘ ⟨(v 0).val (M := V) (Function.update e k x) ε,
            (v 1).val (M := V) (Function.update e k x) ε⟩ₖ⟩ₖ,
          m ‘ ⟨m ‘ ⟨memV ‘ ⟨(v 0).val (M := V) (Function.update e k x) ε,
              (v 1).val (M := V) (Function.update e k x) ε⟩ₖ,
            eqV ‘ ⟨(v 0).val (M := V) (Function.update e k y) ε,
              (v 0).val (M := V) (Function.update e k x) ε⟩ₖ⟩ₖ,
          eqV ‘ ⟨(v 1).val (M := V) (Function.update e k y) ε,
            (v 1).val (M := V) (Function.update e k x) ε⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        apply hB.le_meet (hB.meet_mem hAx hE0) hE1 (hB.meet_mem hEqXY hAx)
        · exact hB.le_meet hAx hE0 (hB.meet_mem hEqXY hAx) (hB.meet_le_right hEqXY hAx)
            (hB.order_trans (hB.meet_mem hEqXY hAx) hEqXY hE0 (hB.meet_le_left hEqXY hAx) hLe0)
        · exact hB.order_trans (hB.meet_mem hEqXY hAx) hEqXY hE1 (hB.meet_le_left hEqXY hAx) hLe1
      exact hB.order_trans (hB.meet_mem hEqXY hAx) (hB.meet_mem (hB.meet_mem hAx hE0) hE1)
        (h.memVal_mem ht0y ht1y) hStep1 (h.memVal_congr ht0x ht1x ht0y ht1y)
  | nrel r v =>
    have hUpdateX := update_mem he k hx
    have hUpdateY := update_mem he k hy
    have htM {m' : ℕ} {t : Semiterm ℒₛₑₜ ξ m'} {e' : Fin m' → V} (he' : ∀ i, e' i ∈ M) :
        t.val (M := V) e' ε ∈ M := by
      cases t with
      | bvar i => exact he' i
      | fvar a => exact hε a
      | func f _ => exact Empty.elim f
    have hEqXY := h.eqVal_mem hx hy
    cases r with
    | eq =>
      have ht0x := htM (t := v 0) hUpdateX
      have ht1x := htM (t := v 1) hUpdateX
      have ht0y := htM (t := v 0) hUpdateY
      have ht1y := htM (t := v 1) hUpdateY
      have hLe0 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 0).val (M := V) (Function.update e k x) ε,
                 (v 0).val (M := V) (Function.update e k y) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
        h.eqVal_le_term_update he hε k hx hy (v 0)
      have hLe1 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 1).val (M := V) (Function.update e k x) ε,
                 (v 1).val (M := V) (Function.update e k y) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
        h.eqVal_le_term_update he hε k hx hy (v 1)
      have hE0 := h.eqVal_mem ht0x ht0y
      have hE1 := h.eqVal_mem ht1x ht1y
      have hAy := h.eqVal_mem ht0y ht1y
      have hAx := h.eqVal_mem ht0x ht1x
      have hRev : ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, eqV ‘ ⟨(v 0).val (M := V) (Function.update e k y) ε,
            (v 1).val (M := V) (Function.update e k y) ε⟩ₖ⟩ₖ,
          eqV ‘ ⟨(v 0).val (M := V) (Function.update e k x) ε,
            (v 1).val (M := V) (Function.update e k x) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        apply hB.order_trans (hB.meet_mem hEqXY hAy) (hB.meet_mem (hB.meet_mem hAy hE0) hE1) hAx _
          (h.eqVal_congr ht0y ht1y ht0x ht1x)
        apply hB.le_meet (hB.meet_mem hAy hE0) hE1 (hB.meet_mem hEqXY hAy)
        · exact hB.le_meet hAy hE0 (hB.meet_mem hEqXY hAy) (hB.meet_le_right hEqXY hAy)
            (hB.order_trans (hB.meet_mem hEqXY hAy) hEqXY hE0 (hB.meet_le_left hEqXY hAy) hLe0)
        · exact hB.order_trans (hB.meet_mem hEqXY hAy) hEqXY hE1 (hB.meet_le_left hEqXY hAy) hLe1
      exact hB.meet_le_compl_of_meet_le hEqXY hAx hAy hRev
    | mem =>
      have ht0x := htM (t := v 0) hUpdateX
      have ht1x := htM (t := v 1) hUpdateX
      have ht0y := htM (t := v 0) hUpdateY
      have ht1y := htM (t := v 1) hUpdateY
      have hLe0 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 0).val (M := V) (Function.update e k x) ε,
                 (v 0).val (M := V) (Function.update e k y) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
        h.eqVal_le_term_update he hε k hx hy (v 0)
      have hLe1 : ⟨eqV ‘ ⟨x, y⟩ₖ,
          eqV ‘ ⟨(v 1).val (M := V) (Function.update e k x) ε,
                 (v 1).val (M := V) (Function.update e k y) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
        h.eqVal_le_term_update he hε k hx hy (v 1)
      have hE0 := h.eqVal_mem ht0x ht0y
      have hE1 := h.eqVal_mem ht1x ht1y
      have hAy := h.memVal_mem ht0y ht1y
      have hAx := h.memVal_mem ht0x ht1x
      have hRev : ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, memV ‘ ⟨(v 0).val (M := V) (Function.update e k y) ε,
            (v 1).val (M := V) (Function.update e k y) ε⟩ₖ⟩ₖ,
          memV ‘ ⟨(v 0).val (M := V) (Function.update e k x) ε,
            (v 1).val (M := V) (Function.update e k x) ε⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        apply hB.order_trans (hB.meet_mem hEqXY hAy) (hB.meet_mem (hB.meet_mem hAy hE0) hE1) hAx _
          (h.memVal_congr ht0y ht1y ht0x ht1x)
        apply hB.le_meet (hB.meet_mem hAy hE0) hE1 (hB.meet_mem hEqXY hAy)
        · exact hB.le_meet hAy hE0 (hB.meet_mem hEqXY hAy) (hB.meet_le_right hEqXY hAy)
            (hB.order_trans (hB.meet_mem hEqXY hAy) hEqXY hE0 (hB.meet_le_left hEqXY hAy) hLe0)
        · exact hB.order_trans (hB.meet_mem hEqXY hAy) hEqXY hE1 (hB.meet_le_left hEqXY hAy) hLe1
      exact hB.meet_le_compl_of_meet_le hEqXY hAx hAy hRev
  | and φ ψ ihφ ihψ =>
    have hUpdateX := update_mem he k hx
    have hUpdateY := update_mem he k hy
    have hEqXY := h.eqVal_mem hx hy
    have hφx := h.booleanVal_mem hUpdateX hε φ
    have hψx := h.booleanVal_mem hUpdateX hε ψ
    have hφy := h.booleanVal_mem hUpdateY hε φ
    have hψy := h.booleanVal_mem hUpdateY hε ψ
    have hM := hB.meet_mem hEqXY (hB.meet_mem hφx hψx)
    apply hB.le_meet hφy hψy hM
    · exact hB.order_trans hM (hB.meet_mem hEqXY hφx) hφy
        (hB.meet_mono hEqXY hEqXY (hB.meet_mem hφx hψx) hφx (hB.order_refl hEqXY)
          (hB.meet_le_left hφx hψx))
        (ihφ he k)
    · exact hB.order_trans hM (hB.meet_mem hEqXY hψx) hψy
        (hB.meet_mono hEqXY hEqXY (hB.meet_mem hφx hψx) hψx (hB.order_refl hEqXY)
          (hB.meet_le_right hφx hψx))
        (ihψ he k)
  | or φ ψ ihφ ihψ =>
    have hUpdateX := update_mem he k hx
    have hUpdateY := update_mem he k hy
    have hEqXY := h.eqVal_mem hx hy
    have hφx := h.booleanVal_mem hUpdateX hε φ
    have hψx := h.booleanVal_mem hUpdateX hε ψ
    have hφy := h.booleanVal_mem hUpdateY hε φ
    have hψy := h.booleanVal_mem hUpdateY hε ψ
    apply (hB.meet_le_iff_le_compl_join hEqXY (hB.join_mem hφx hψx) (hB.join_mem hφy hψy)).mpr
    apply hB.join_le hφx hψx (hB.join_mem (hB.compl_mem hEqXY) (hB.join_mem hφy hψy))
    · apply (hB.meet_le_iff_le_compl_join hEqXY hφx (hB.join_mem hφy hψy)).mp
      exact hB.order_trans (hB.meet_mem hEqXY hφx) hφy (hB.join_mem hφy hψy)
        (ihφ he k) (hB.le_join_left hφy hψy)
    · apply (hB.meet_le_iff_le_compl_join hEqXY hψx (hB.join_mem hφy hψy)).mp
      exact hB.order_trans (hB.meet_mem hEqXY hψx) hψy (hB.join_mem hφy hψy)
        (ihψ he k) (hB.le_join_right hφy hψy)
  | all φ ih =>
    have hUpdateX := update_mem he k hx
    have hUpdateY := update_mem he k hy
    have hEqXY := h.eqVal_mem hx hy
    have hMeetX := h.booleanVal_all_isFamilyMeet hUpdateX hε φ
    have hMeetY := h.booleanVal_all_isFamilyMeet hUpdateY hε φ
    apply hMeetY.2.2 _ (hB.meet_mem hEqXY hMeetX.1)
    intro w hw
    have hUpdConsX : (w :> Function.update e k x) = Function.update (w :> e) k.succ x := by
      funext i; cases i using Fin.cases with
      | zero => simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
      | succ i =>
        by_cases hik : i = k
        · subst hik; simp
        · simp [Function.update_of_ne hik, Function.update_of_ne (Fin.succ_injective _ |>.ne hik)]
    have hUpdConsY : (w :> Function.update e k y) = Function.update (w :> e) k.succ y := by
      funext i; cases i using Fin.cases with
      | zero => simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
      | succ i =>
        by_cases hik : i = k
        · subst hik; simp
        · simp [Function.update_of_ne hik, Function.update_of_ne (Fin.succ_injective _ |>.ne hik)]
    have hφwx := h.booleanVal_mem (e := w :> Function.update e k x)
      (fun i ↦ Fin.cases hw hUpdateX i) hε φ
    have hφwy := h.booleanVal_mem (e := w :> Function.update e k y)
      (fun i ↦ Fin.cases hw hUpdateY i) hε φ
    have hStep := ih (e := w :> e) (fun i ↦ Fin.cases hw he i) k.succ
    rw [← hUpdConsX, ← hUpdConsY] at hStep
    exact hB.order_trans (hB.meet_mem hEqXY hMeetX.1) (hB.meet_mem hEqXY hφwx) hφwy
      (hB.meet_mono hEqXY hEqXY hMeetX.1 hφwx (hB.order_refl hEqXY) (hMeetX.2.1 w hw)) hStep
  | exs φ ih =>
    have hUpdateX := update_mem he k hx
    have hUpdateY := update_mem he k hy
    have hEqXY := h.eqVal_mem hx hy
    have hJoinX := h.booleanVal_exs_isFamilyJoin hUpdateX hε φ
    have hJoinY := h.booleanVal_exs_isFamilyJoin hUpdateY hε φ
    apply (hB.meet_le_iff_le_compl_join hEqXY hJoinX.1 hJoinY.1).mpr
    apply hJoinX.2.2 _ (hB.join_mem (hB.compl_mem hEqXY) hJoinY.1)
    intro w hw
    have hUpdConsX : (w :> Function.update e k x) = Function.update (w :> e) k.succ x := by
      funext i; cases i using Fin.cases with
      | zero => simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
      | succ i =>
        by_cases hik : i = k
        · subst hik; simp
        · simp [Function.update_of_ne hik, Function.update_of_ne (Fin.succ_injective _ |>.ne hik)]
    have hUpdConsY : (w :> Function.update e k y) = Function.update (w :> e) k.succ y := by
      funext i; cases i using Fin.cases with
      | zero => simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
      | succ i =>
        by_cases hik : i = k
        · subst hik; simp
        · simp [Function.update_of_ne hik, Function.update_of_ne (Fin.succ_injective _ |>.ne hik)]
    have hφwx := h.booleanVal_mem (e := w :> Function.update e k x)
      (fun i ↦ Fin.cases hw hUpdateX i) hε φ
    have hφwy := h.booleanVal_mem (e := w :> Function.update e k y)
      (fun i ↦ Fin.cases hw hUpdateY i) hε φ
    have hStep := ih (e := w :> e) (fun i ↦ Fin.cases hw he i) k.succ
    rw [← hUpdConsX, ← hUpdConsY] at hStep
    dsimp only
    apply (hB.meet_le_iff_le_compl_join hEqXY hφwx hJoinY.1).mp
    exact hB.order_trans (hB.meet_mem hEqXY hφwx) hφwy hJoinY.1 hStep (hJoinY.2.1 w hw)

/-- Substitutivity of equality at the head bound variable: `⟦x = y⟧ ⊓ ⟦φ(x, e)⟧ ≤_B ⟦φ(y, e)⟧`. -/
theorem booleanVal_congr_head {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    {x y : V} (hx : x ∈ M) (hy : y ∈ M) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ⟨m ‘ ⟨eqV ‘ ⟨x, y⟩ₖ, booleanVal B j m c z o M eqV memV (x :> e) ε φ⟩ₖ,
     booleanVal B j m c z o M eqV memV (y :> e) ε φ⟩ₖ ∈ booleanOrder B m c z := by
  have h1 := h.booleanVal_congr_update (e := x :> e) (fun i ↦ Fin.cases hx he i) hε 0 hx hy φ
  have hUpdX : Function.update (x :> e) 0 x = (x :> e) := by
    funext i; cases i using Fin.cases <;> simp
  have hUpdY : Function.update (x :> e) 0 y = (y :> e) := by
    funext i; cases i using Fin.cases <;> simp
  rwa [hUpdX, hUpdY] at h1

/-- If `eqV ‘ ⟨x, y⟩ₖ = o`, then substituting `y` for `x` at any coordinate preserves the exact
Boolean truth value of every formula `φ`. -/
theorem booleanVal_eq_of_eqVal_eq_one {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (k : Fin n) {x y : V} (hx : x ∈ M) (hy : y ∈ M) (hEq : eqV ‘ ⟨x, y⟩ₖ = o)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV (Function.update e k x) ε φ =
      booleanVal B j m c z o M eqV memV (Function.update e k y) ε φ := by
  have hB := h.isBoolean
  have hφx := h.booleanVal_mem (update_mem he k hx) hε φ
  have hφy := h.booleanVal_mem (update_mem he k hy) hε φ
  have hLeXY := h.booleanVal_congr_update he hε k hx hy φ
  rw [hEq, hB.meet_comm hB.one_mem hφx, hB.meet_one hφx] at hLeXY
  have hLeYX := h.booleanVal_congr_update he hε k hy hx φ
  rw [h.eqVal_symm hy hx, hEq, hB.meet_comm hB.one_mem hφy, hB.meet_one hφy] at hLeYX
  exact hB.order_antisymm hφx hφy hLeXY hLeYX

theorem booleanVal_head_eq_of_eqVal_eq_one {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    {x y : V} (hx : x ∈ M) (hy : y ∈ M) (hEq : eqV ‘ ⟨x, y⟩ₖ = o)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    booleanVal B j m c z o M eqV memV (x :> e) ε φ =
      booleanVal B j m c z o M eqV memV (y :> e) ε φ := by
  have h1 := h.booleanVal_eq_of_eqVal_eq_one (e := x :> e) (fun i ↦ Fin.cases hx he i) hε
    0 hx hy hEq φ
  have hUpdX : Function.update (x :> e) 0 x = (x :> e) := by
    funext i; cases i using Fin.cases <;> simp
  have hUpdY : Function.update (x :> e) 0 y = (y :> e) := by
    funext i; cases i using Fin.cases <;> simp
  rwa [hUpdX, hUpdY] at h1

/-- `eqV ‘ ⟨x, y⟩ₖ = o` behaves as an equivalence relation on `M` with respect to which `memV`
and every formula's Boolean value (and validity `= o`) are invariant. -/
theorem eqVal_eq_one_symm {x y : V} (hx : x ∈ M) (hy : y ∈ M) (hxy : eqV ‘ ⟨x, y⟩ₖ = o) :
    eqV ‘ ⟨y, x⟩ₖ = o := by
  rw [h.eqVal_symm hy hx]; exact hxy

theorem eqVal_eq_one_trans {x y w : V} (hx : x ∈ M) (hy : y ∈ M) (hw : w ∈ M)
    (hxy : eqV ‘ ⟨x, y⟩ₖ = o) (hyw : eqV ‘ ⟨y, w⟩ₖ = o) :
    eqV ‘ ⟨x, w⟩ₖ = o := by
  have hB := h.isBoolean
  have hLe := h.eqVal_trans hx hy hw
  rw [hxy, hyw, hB.meet_self hB.one_mem] at hLe
  exact hB.eq_one_of_one_le (h.eqVal_mem hx hw) hLe

theorem memVal_eq_of_eqVal_eq_one {x y x' y' : V}
    (hx : x ∈ M) (hy : y ∈ M) (hx' : x' ∈ M) (hy' : y' ∈ M)
    (hxx' : eqV ‘ ⟨x, x'⟩ₖ = o) (hyy' : eqV ‘ ⟨y, y'⟩ₖ = o) :
    memV ‘ ⟨x, y⟩ₖ = memV ‘ ⟨x', y'⟩ₖ := by
  have hB := h.isBoolean
  have h1 := h.memVal_congr hx hy hx' hy'
  rw [h.eqVal_symm hx' hx, h.eqVal_symm hy' hy, hxx', hyy',
    hB.meet_one (h.memVal_mem hx hy), hB.meet_one (h.memVal_mem hx hy)] at h1
  have h2 := h.memVal_congr hx' hy' hx hy
  rw [hxx', hyy', hB.meet_one (h.memVal_mem hx' hy'), hB.meet_one (h.memVal_mem hx' hy')] at h2
  exact hB.order_antisymm (h.memVal_mem hx hy) (h.memVal_mem hx' hy') h1 h2

/-! ### Derived Propositional and Predicate Rules -/

theorem booleanVal_modus_ponens {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    {φ ψ : Semiformula ℒₛₑₜ ξ n}
    (hφ : booleanVal B j m c z o M eqV memV e ε φ = o)
    (hImp : booleanVal B j m c z o M eqV memV e ε (φ 🡒 ψ) = o) :
    booleanVal B j m c z o M eqV memV e ε ψ = o := by
  have hLe := (h.booleanVal_imp_eq_one_iff he hε φ ψ).mp hImp
  rw [hφ] at hLe
  exact h.isBoolean.eq_one_of_one_le (h.booleanVal_mem he hε ψ) hLe

theorem booleanVal_imp_trans {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    {φ ψ χ : Semiformula ℒₛₑₜ ξ n}
    (h1 : booleanVal B j m c z o M eqV memV e ε (φ 🡒 ψ) = o)
    (h2 : booleanVal B j m c z o M eqV memV e ε (ψ 🡒 χ) = o) :
    booleanVal B j m c z o M eqV memV e ε (φ 🡒 χ) = o := by
  rw [h.booleanVal_imp_eq_one_iff he hε φ χ]
  exact h.isBoolean.order_trans (h.booleanVal_mem he hε φ) (h.booleanVal_mem he hε ψ)
    (h.booleanVal_mem he hε χ)
    ((h.booleanVal_imp_eq_one_iff he hε φ ψ).mp h1)
    ((h.booleanVal_imp_eq_one_iff he hε ψ χ).mp h2)

theorem booleanVal_exs_eq_one_of_inst {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    {φ : Semiformula ℒₛₑₜ ξ (n + 1)} {x : V} (hx : x ∈ M)
    (hInst : booleanVal B j m c z o M eqV memV (x :> e) ε φ = o) :
    booleanVal B j m c z o M eqV memV e ε (∃¹ φ) = o := by
  have hLe := h.booleanVal_inst_le_exs he hε φ hx
  rw [hInst] at hLe
  exact h.isBoolean.eq_one_of_one_le (h.booleanVal_mem he hε (∃¹ φ)) hLe

theorem booleanVal_all_elim {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (hAll : booleanVal B j m c z o M eqV memV e ε (∀¹ φ) = o) {x : V} (hx : x ∈ M) :
    booleanVal B j m c z o M eqV memV (x :> e) ε φ = o :=
  (h.booleanVal_all_eq_one_iff he hε φ).mp hAll x hx

theorem booleanVal_not_not {ξ : Type*} {n : ℕ}
    {e : Fin n → V} {ε : ξ → V} (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    booleanVal B j m c z o M eqV memV e ε (∼∼φ) =
      booleanVal B j m c z o M eqV memV e ε φ := by
  rw [h.booleanVal_neg he hε (∼φ), h.booleanVal_neg he hε φ,
    h.isBoolean.compl_involutive (h.booleanVal_mem he hε φ)]

end IsBooleanValuedStructureOn

end FFL.FirstOrder.SetTheory
