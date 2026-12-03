module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Completion
public import Foundation.FirstOrder.SetTheory.Cardinal.Power
import Foundation.FirstOrder.SetTheory.Recursion

/-!
# Boolean antichains, partitions, saturation, and the Erdős–Tarski theorem

This file develops antichains, partitions, regular subalgebras, chain conditions, saturation,
and the Erdős–Tarski theorem for internal Boolean algebras over `Z` / `ZF`:
- Antichains (`IsBooleanAntichainOn`), maximal antichains (`IsMaximalBooleanAntichainOn`),
  partitions (`IsBooleanPartitionOf`), and their equivalences (`maximalAntichain_iff_no_disjoint`,
  `maximalAntichain_iff_join_one`),
- Regular subalgebras (`IsRegularBooleanSubalgebraOn`), proving that complete subalgebras and
  dense subalgebras are regular (`IsCompleteBooleanSubalgebraOn.isRegular`,
  `IsDenseBooleanSubalgebraOn.isRegular`),
- Saturation (`IsCardinalSaturatedBooleanAlgebraOn`, `booleanSaturation`), strictly descending
  sequences (`IsStrictlyDescendingBooleanSequence`), and chain conditions
  (`HasBooleanCardinalChainCondition`, `HasBooleanCountableChainCondition`), showing that for
  complete Boolean algebras the chain condition coincides with saturation
  (`chainCondition_iff_saturated`),
- Interval saturation (`booleanIntervalSaturation`), saturation-stable elements
  (`IsSaturationStableBooleanElement`), density of stable elements in `ZF` (`exists_stable_below`),
  and Zorn partition extraction (`exists_partition_subset_dense`, `exists_partition_stable`),
- Infinite descending sequences and countably infinite antichains in infinite Boolean algebras
  (`exists_countably_infinite_antichain`, `omega_mem_saturation`),
- Antichain refinement (`exists_antichain_refinement`), partition bounds
  (`antichain_cardLE_of_partition_bound`), regularity of saturation at stable elements
  (`stable_saturation_regular`), and the **Erdős–Tarski theorem**
  (`IsCompleteBooleanAlgebraOn.saturation_isRegular`, `saturation_regular_and_uncountable`):
  the saturation of every infinite complete Boolean algebra is a regular uncountable cardinal.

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

/-! ### Antichains, partitions, and regular subalgebras -/

section AntichainZ

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Pairwise disjoint family of nonzero elements in `B`. -/
def IsBooleanAntichainOn (H B m z : V) : Prop :=
  H ⊆ B ∧ z ∉ H ∧ ∀ a ∈ H, ∀ b ∈ H, a ≠ b → m ‘ ⟨a, b⟩ₖ = z

/-- Inclusion-maximal antichain in `B`. -/
def IsMaximalBooleanAntichainOn (H B m z : V) : Prop :=
  IsBooleanAntichainOn H B m z ∧
    ∀ K : V, IsBooleanAntichainOn K B m z → H ⊆ K → K = H

/-- Partition of `s`: an antichain whose join is `s`. -/
def IsBooleanPartitionOf (H B m c z s : V) : Prop :=
  IsBooleanAntichainOn H B m z ∧ IsBooleanJoin B m c z H s

instance IsBooleanAntichainOn.definable : ℒₛₑₜ-relation₄[V] IsBooleanAntichainOn := by
  unfold IsBooleanAntichainOn; zdef

instance IsMaximalBooleanAntichainOn.definable :
    ℒₛₑₜ-relation₄[V] IsMaximalBooleanAntichainOn := by
  unfold IsMaximalBooleanAntichainOn; zdef

instance IsBooleanPartitionOf.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsBooleanPartitionOf (V := V)) := by
  unfold IsBooleanPartitionOf
  exact Language.Definable.and (by zdef) (IsBooleanJoin.definable.retraction ![1, 2, 3, 4, 0, 5])

/-- A subalgebra `A ⊆ B` is regular if every maximal antichain of `A` remains maximal in `B`. -/
def IsRegularBooleanSubalgebraOn (A B j m c z o : V) : Prop :=
  IsBooleanSubalgebraOn A B j m c z o ∧ ∀ H : V,
    IsMaximalBooleanAntichainOn H A (m ↾ (A ×ˢ A)) z → IsMaximalBooleanAntichainOn H B m z

instance IsRegularBooleanSubalgebraOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsRegularBooleanSubalgebraOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsRegularBooleanSubalgebraOn
  refine Language.Definable.and IsBooleanSubalgebraOn.definable
    (Language.Definable.all (Language.Definable.imp ?_ ?_))
  · exact Language.DefinableRel₄.comp (P := IsMaximalBooleanAntichainOn)
      (by zdef) (by zdef) (by zdef) (by zdef)
  · exact Language.DefinableRel₄.comp (P := IsMaximalBooleanAntichainOn)
      (by zdef) (by zdef) (by zdef) (by zdef)

/-- All antichains of `B` contained in `E`. -/
noncomputable def booleanAntichainsWithin (E B m z : V) : V :=
  sep (℘ E) (fun H ↦ IsBooleanAntichainOn H B m z) (by zdef)

@[simp] theorem mem_booleanAntichainsWithin {E B m z H : V} :
    H ∈ booleanAntichainsWithin E B m z ↔ H ⊆ E ∧ IsBooleanAntichainOn H B m z := by
  simp only [booleanAntichainsWithin, mem_sep_iff, mem_power_iff]

theorem IsBooleanAntichainOn.sUnion_of_chain {K B m z : V}
    (hK : ∀ H ∈ K, IsBooleanAntichainOn H B m z)
    (hChain : ∀ H ∈ K, ∀ G ∈ K, H ⊆ G ∨ G ⊆ H) :
    IsBooleanAntichainOn (⋃ˢ K) B m z :=
  ⟨fun a ha ↦ by obtain ⟨H, hH, haH⟩ := mem_sUnion_iff.mp ha; exact (hK H hH).1 a haH,
   fun hz ↦ by obtain ⟨H, hH, hzH⟩ := mem_sUnion_iff.mp hz; exact (hK H hH).2.1 hzH,
   fun a ha b hb hab ↦ by
     obtain ⟨H, hH, haH⟩ := mem_sUnion_iff.mp ha
     obtain ⟨G, hG, hbG⟩ := mem_sUnion_iff.mp hb
     rcases hChain H hH G hG with hHG | hGH
     · exact (hK G hG).2.2 a (hHG a haH) b hbG hab
     · exact (hK H hH).2.2 a haH b (hGH b hbG) hab⟩

/-- Elements of an antichain `A` that are not disjoint from `p`. -/
noncomputable def booleanAntichainHits (A m z p : V) : V :=
  sep A (fun a ↦ m ‘ ⟨a, p⟩ₖ ≠ z) (by zdef)

@[simp] theorem mem_booleanAntichainHits {A m z p a : V} :
    a ∈ booleanAntichainHits A m z p ↔ a ∈ A ∧ m ‘ ⟨a, p⟩ₖ ≠ z := mem_sep_iff

instance booleanAntichainHits.definable : ℒₛₑₜ-function₄[V] booleanAntichainHits := by
  have hd : ℒₛₑₜ-relation₅[V] (fun H A m z p : V ↦
      ∀ a, a ∈ H ↔ a ∈ A ∧ m ‘ ⟨a, p⟩ₖ ≠ z) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanAntichainHits (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_booleanAntichainHits]

/-- `κ`-saturation: `κ` is an infinite cardinal and `B` has no partition of size `κ`. -/
def IsCardinalSaturatedBooleanAlgebraOn (B m c z o κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ⊆ κ ∧ ∀ H : V, IsBooleanPartitionOf H B m c z o → ¬ H ≋ κ

instance IsCardinalSaturatedBooleanAlgebraOn.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsCardinalSaturatedBooleanAlgebraOn (V := V)) := by
  unfold IsCardinalSaturatedBooleanAlgebraOn
  refine Language.Definable.and (by zdef) (Language.Definable.and (by zdef)
    (Language.Definable.all (Language.Definable.imp ?_ (by zdef))))
  exact IsBooleanPartitionOf.definable.retraction ![0, 1, 2, 3, 4, 5]

/-- `κ` is the saturation cardinal of `B`: the least infinite cardinal at which `B` is saturated. -/
def IsBooleanSaturation (B m c z o κ : V) : Prop :=
  IsCardinalSaturatedBooleanAlgebraOn B m c z o κ ∧
    ∀ μ : V, IsCardinalSaturatedBooleanAlgebraOn B m c z o μ → κ ⊆ μ

instance IsBooleanSaturation.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsBooleanSaturation (V := V)) := by
  unfold IsBooleanSaturation
  refine Language.Definable.and IsCardinalSaturatedBooleanAlgebraOn.definable
    (Language.Definable.all (Language.Definable.imp ?_ (by zdef)))
  exact IsCardinalSaturatedBooleanAlgebraOn.definable.retraction ![1, 2, 3, 4, 5, 0]

theorem IsBooleanSaturation.unique {B m c z o κ μ : V}
    (hκ : IsBooleanSaturation B m c z o κ) (hμ : IsBooleanSaturation B m c z o μ) : κ = μ :=
  subset_antisymm (hκ.2 μ hμ.1) (hμ.2 κ hκ.1)

/-- Strictly descending `κ`-sequence in `B`. -/
def IsStrictlyDescendingBooleanSequence (f κ B m c z : V) : Prop :=
  f ∈ B ^ κ ∧ ∀ α ∈ κ, ∀ β ∈ κ, α ∈ β →
    ⟨f ‘ β, f ‘ α⟩ₖ ∈ booleanOrder B m c z ∧ f ‘ β ≠ f ‘ α

instance IsStrictlyDescendingBooleanSequence.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsStrictlyDescendingBooleanSequence (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun f κ B m c z : V ↦
      f ∈ B ^ κ ∧ ∀ α ∈ κ, ∀ β ∈ κ, α ∈ β →
        (f ‘ β ∈ B ∧ f ‘ α ∈ B ∧ m ‘ ⟨f ‘ β, c ‘ (f ‘ α)⟩ₖ = z) ∧ f ‘ β ≠ f ‘ α) := by zdef
  exact hd.of_iff fun v ↦ by
    simp only [IsStrictlyDescendingBooleanSequence, mem_booleanOrder, booleanDifference]

/-- The `κ`-chain condition: no strictly descending `κ`-sequence in `B`. -/
def HasBooleanCardinalChainCondition (B m c z κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ⊆ κ ∧ ¬ ∃ f : V, IsStrictlyDescendingBooleanSequence f κ B m c z

instance HasBooleanCardinalChainCondition.definable :
    ℒₛₑₜ-relation₅[V] HasBooleanCardinalChainCondition := by
  unfold HasBooleanCardinalChainCondition
  refine Language.Definable.and (by zdef) (Language.Definable.and (by zdef)
    (Language.Definable.not (Language.Definable.exs ?_)))
  exact IsStrictlyDescendingBooleanSequence.definable.retraction ![0, 5, 1, 2, 3, 4]

namespace IsBooleanAlgebraOn

variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem antichain_insert {H b : V} (hH : IsBooleanAntichainOn H B m z) (hb : b ∈ B) (hbz : b ≠ z)
    (hDis : ∀ a ∈ H, m ‘ ⟨a, b⟩ₖ = z) : IsBooleanAntichainOn (insert b H) B m z := by
  refine ⟨fun x hx ↦ (mem_insert.mp hx).elim (fun he ↦ he ▸ hb) (hH.1 x),
    fun hz ↦ (mem_insert.mp hz).elim (fun he ↦ hbz he.symm) hH.2.1, fun x hx y hy hxy ↦ ?_⟩
  rcases mem_insert.mp hx with rfl | hxH
  · rcases mem_insert.mp hy with rfl | hyH
    · exact (hxy rfl).elim
    · rw [h.meet_comm hb (hH.1 y hyH)]; exact hDis y hyH
  · rcases mem_insert.mp hy with rfl | hyH
    · exact hDis x hxH
    · exact hH.2.2 x hxH y hyH hxy

theorem maximalAntichain_iff_no_disjoint {H : V} (hH : IsBooleanAntichainOn H B m z) :
    IsMaximalBooleanAntichainOn H B m z ↔ ∀ b ∈ B, (∀ a ∈ H, m ‘ ⟨a, b⟩ₖ = z) → b = z := by
  constructor
  · intro hMax b hb hDis
    by_cases hbz : b = z
    · exact hbz
    · have he := hMax.2 (insert b H) (h.antichain_insert hH hb hbz hDis)
        fun _ ha ↦ mem_insert.mpr (Or.inr ha)
      have hbH : b ∈ H := he ▸ mem_insert.mpr (Or.inl rfl)
      exact (h.meet_self hb).symm.trans (hDis b hbH)
  · intro hTest
    refine ⟨hH, fun K hK hHK ↦ subset_antisymm (fun b hb ↦ ?_) hHK⟩
    by_contra hbH
    have he := hTest b (hK.1 b hb) fun a ha ↦
      hK.2.2 a (hHK a ha) b hb fun hab ↦ hbH (hab ▸ ha)
    exact hK.2.1 (he ▸ hb)

theorem maximalAntichain_iff_join_one {H : V} (hH : IsBooleanAntichainOn H B m z) :
    IsMaximalBooleanAntichainOn H B m z ↔ IsBooleanJoin B m c z H o := by
  rw [h.maximalAntichain_iff_no_disjoint hH]
  constructor
  · intro hTest
    refine ⟨⟨h.one_mem, fun a ha ↦ h.le_one (hH.1 a ha)⟩, fun d hd ↦ ?_⟩
    have hc := hTest (c ‘ d) (h.compl_mem hd.1) fun a ha ↦ (mem_booleanOrder.mp (hd.2 a ha)).2.2
    have he := h.join_compl hd.1
    rw [hc, h.join_zero hd.1] at he
    simpa only [he] using h.order_refl h.one_mem
  · intro hs b hb hDis
    have hUpper : BooleanUpperBound B m c z H (c ‘ b) := ⟨h.compl_mem hb, fun a ha ↦
      mem_booleanOrder.mpr ⟨hH.1 a ha, h.compl_mem hb, by
        unfold booleanDifference; rw [h.compl_involutive hb]; exact hDis a ha⟩⟩
    have he := h.order_antisymm (h.compl_mem hb) h.one_mem
      (h.le_one (h.compl_mem hb)) (hs.2 _ hUpper)
    have hm := h.meet_compl hb
    rwa [he, h.meet_one hb] at hm

theorem maximalAntichain_iff_partition_one {H : V} :
    IsMaximalBooleanAntichainOn H B m z ↔ IsBooleanPartitionOf H B m c z o :=
  ⟨fun hh ↦ ⟨hh.1, (h.maximalAntichain_iff_join_one hh.1).mp hh⟩,
   fun hh ↦ (h.maximalAntichain_iff_join_one hh.1).mpr hh.2⟩

theorem maximalAntichain_iff_join_eq_one {H s : V} (hH : IsBooleanAntichainOn H B m z)
    (hs : IsBooleanJoin B m c z H s) : IsMaximalBooleanAntichainOn H B m z ↔ s = o :=
  ⟨fun hm ↦ h.booleanJoin_unique hs ((h.maximalAntichain_iff_join_one hH).mp hm),
   fun he ↦ (h.maximalAntichain_iff_join_one hH).mpr (he ▸ hs)⟩

theorem antichain_extend_iff_join_ne_one {H s : V} (hH : IsBooleanAntichainOn H B m z)
    (hs : IsBooleanJoin B m c z H s) :
    (∃ b ∈ B, b ∉ H ∧ IsBooleanAntichainOn (insert b H) B m z) ↔ s ≠ o := by
  constructor
  · rintro ⟨b, _, hbH, hIns⟩ he
    have hm := (h.maximalAntichain_iff_join_eq_one hH hs).mpr he
    have hEq := hm.2 (insert b H) hIns fun _ ha ↦ mem_insert.mpr (Or.inr ha)
    exact hbH (hEq ▸ mem_insert.mpr (Or.inl rfl))
  · intro hsNe
    have hcNe : c ‘ s ≠ z := fun he ↦ by
      have hh := h.join_compl hs.1.1
      rw [he, h.join_zero hs.1.1] at hh; exact hsNe hh
    have hDis : ∀ a ∈ H, m ‘ ⟨a, c ‘ s⟩ₖ = z := fun a ha ↦ (mem_booleanOrder.mp (hs.1.2 a ha)).2.2
    refine ⟨c ‘ s, h.compl_mem hs.1.1, fun hcH ↦
      hcNe ((h.meet_self (h.compl_mem hs.1.1)).symm.trans (hDis _ hcH)),
      h.antichain_insert hH (h.compl_mem hs.1.1) hcNe hDis⟩

theorem interval_antichain_iff {p H : V} (hp : p ∈ B) (hH : H ⊆ booleanInterval B m p) :
    IsBooleanAntichainOn H (booleanInterval B m p)
      (m ↾ (booleanInterval B m p ×ˢ booleanInterval B m p)) z ↔
      IsBooleanAntichainOn H B m z :=
  ⟨fun hA ↦ ⟨fun a ha ↦ (mem_booleanInterval.mp (hH a ha)).1, hA.2.1, fun a ha b hb hab ↦ by
      simpa only [h.interval_meet_value hp (hH a ha) (hH b hb)] using hA.2.2 a ha b hb hab⟩,
   fun hA ↦ ⟨hH, hA.2.1, fun a ha b hb hab ↦ by
      rw [h.interval_meet_value hp (hH a ha) (hH b hb)]; exact hA.2.2 a ha b hb hab⟩⟩

theorem disjoint_of_le_disjoint {a b p q : V} (ha : a ∈ B) (hb : b ∈ B) (hp : p ∈ B) (hq : q ∈ B)
    (hap : ⟨a, p⟩ₖ ∈ booleanOrder B m c z) (hbq : ⟨b, q⟩ₖ ∈ booleanOrder B m c z)
    (hpq : m ‘ ⟨p, q⟩ₖ = z) : m ‘ ⟨a, b⟩ₖ = z := by
  let _ := h.carrierAlgebra
  let aa : {x : V // x ∈ B} := ⟨a, ha⟩
  let bb : {x : V // x ∈ B} := ⟨b, hb⟩
  let pp : {x : V // x ∈ B} := ⟨p, hp⟩
  let qq : {x : V // x ∈ B} := ⟨q, hq⟩
  have he : pp ⊓ qq = ⊥ := Subtype.ext hpq
  have hab : aa ⊓ bb = ⊥ :=
    le_antisymm (he ▸ inf_le_inf (show aa ≤ pp from hap) (show bb ≤ qq from hbq)) bot_le
  exact congrArg Subtype.val hab

theorem antichain_refinement_union {I f g : V}
    (hf : f ∈ B ^ I) (hi : Injective f) (hP : IsBooleanAntichainOn (range f) B m z)
    (hg : g ∈ (℘ B) ^ I)
    (hEach : ∀ i ∈ I, IsBooleanAntichainOn (g ‘ i) B m z ∧
      g ‘ i ⊆ booleanInterval B m (f ‘ i)) :
    IsBooleanAntichainOn (⋃ˢ range g) B m z := by
  have hOrigin : ∀ a ∈ ⋃ˢ range g, ∃ i ∈ I, a ∈ g ‘ i := fun a ha ↦ by
    obtain ⟨A, hA, haA⟩ := mem_sUnion_iff.mp ha
    obtain ⟨i, hiI, he⟩ := function_range_preimage hg hA
    exact ⟨i, hiI, he ▸ haA⟩
  have hv : ∀ i ∈ I, f ‘ i ∈ B := fun _ hiI ↦
    range_subset_of_mem_function hf _ (value_mem_range hf hiI)
  refine ⟨fun a ha ↦ by obtain ⟨i, hiI, hai⟩ := hOrigin a ha; exact (hEach i hiI).1.1 a hai,
    fun hz ↦ by obtain ⟨i, hiI, hzi⟩ := hOrigin z hz; exact (hEach i hiI).1.2.1 hzi,
    fun a ha b hb hab ↦ ?_⟩
  obtain ⟨i, hiI, hai⟩ := hOrigin a ha
  obtain ⟨k, hkI, hbk⟩ := hOrigin b hb
  by_cases hik : i = k
  · subst k; exact (hEach i hiI).1.2.2 a hai b hbk hab
  · have hne : f ‘ i ≠ f ‘ k := fun he ↦ hik (function_injective_value hf hi hiI hkI he)
    exact h.disjoint_of_le_disjoint ((hEach i hiI).1.1 a hai) ((hEach k hkI).1.1 b hbk)
      (hv i hiI) (hv k hkI)
      ((h.mem_interval_iff_le (hv i hiI)).mp ((hEach i hiI).2 a hai)).2
      ((h.mem_interval_iff_le (hv k hkI)).mp ((hEach k hkI).2 b hbk)).2
      (hP.2.2 _ (value_mem_range hf hiI) _ (value_mem_range hf hkI) hne)

theorem partition_meets_nonzero {H b : V} (hH : IsBooleanPartitionOf H B m c z o)
    (hb : b ∈ B) (hbz : b ≠ z) : ∃ a ∈ H, m ‘ ⟨a, b⟩ₖ ≠ z := by
  by_contra hn
  refine hbz ((h.maximalAntichain_iff_no_disjoint hH.1).mp
    (h.maximalAntichain_iff_partition_one.mpr hH) b hb fun a ha ↦ ?_)
  by_contra hne; exact hn ⟨a, ha, hne⟩

theorem booleanJoin_disjoint_iff {H s b : V} (hH : H ⊆ B) (hs : IsBooleanJoin B m c z H s)
    (hb : b ∈ B) : m ‘ ⟨s, b⟩ₖ = z ↔ ∀ a ∈ H, m ‘ ⟨a, b⟩ₖ = z := by
  have hTest : ∀ x ∈ B, m ‘ ⟨x, b⟩ₖ = z ↔ ⟨x, c ‘ b⟩ₖ ∈ booleanOrder B m c z := fun x hx ↦ by
    rw [mem_booleanOrder]
    simp only [hx, h.compl_mem hb, booleanDifference, h.compl_involutive hb, true_and]
  exact ⟨fun hsb a ha ↦ (hTest a (hH a ha)).mpr
      (h.order_trans (hH a ha) hs.1.1 (h.compl_mem hb) (hs.1.2 a ha) ((hTest s hs.1.1).mp hsb)),
    fun hDis ↦ (hTest s hs.1.1).mpr
      (hs.2 _ ⟨h.compl_mem hb, fun a ha ↦ (hTest a (hH a ha)).mp (hDis a ha)⟩)⟩

theorem differences_disjoint_of_le {a b d e : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) (he : e ∈ B)
    (hdb : ⟨d, b⟩ₖ ∈ booleanOrder B m c z) :
    m ‘ ⟨booleanDifference m c a b, booleanDifference m c d e⟩ₖ = z := by
  let _ := h.carrierAlgebra
  let aa : {x : V // x ∈ B} := ⟨a, ha⟩
  let bb : {x : V // x ∈ B} := ⟨b, hb⟩
  let dd : {x : V // x ∈ B} := ⟨d, hd⟩
  let ee : {x : V // x ∈ B} := ⟨e, he⟩
  have hh : (aa ⊓ bbᶜ) ⊓ (dd ⊓ eeᶜ) = ⊥ := le_antisymm
    ((inf_le_inf inf_le_right (le_trans inf_le_left (show dd ≤ bb from hdb))).trans (by simp))
    bot_le
  exact congrArg Subtype.val hh

theorem descending_sequence_antichain {κ f : V} (hκ : IsLimitOrdinal κ)
    (hf : IsStrictlyDescendingBooleanSequence f κ B m c z) :
    ∃ H : V, IsBooleanAntichainOn H B m z ∧ H ≋ κ := by
  have hv : ∀ α ∈ κ, f ‘ α ∈ B := fun _ hα ↦
    range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hα)
  let D : V → V := fun α ↦ booleanDifference m c (f ‘ α) (f ‘ (succ α))
  have hDB : ∀ α ∈ κ, D α ∈ B := fun α hα ↦
    h.difference_mem (hv α hα) (hv (succ α) (hκ.succ_mem hα))
  have hDz : ∀ α ∈ κ, D α ≠ z := fun α hα hz ↦ by
    have hDec := hf.2 α hα (succ α) (hκ.succ_mem hα) (by simp)
    exact hDec.2 (h.order_antisymm (hv _ (hκ.succ_mem hα)) (hv α hα) hDec.1
      (mem_booleanOrder.mpr ⟨hv α hα, hv _ (hκ.succ_mem hα), hz⟩))
  have hDisLT : ∀ α ∈ κ, ∀ β ∈ κ, α ∈ β → m ‘ ⟨D α, D β⟩ₖ = z := fun α hα β hβ hαβ ↦ by
    have : IsOrdinal α := hκ.1.of_mem hα
    have hβOrd : IsOrdinal β := hκ.1.of_mem hβ
    have hSucc : succ α ⊆ β := fun x hx ↦
      (mem_succ_iff.mp hx).elim (fun he ↦ he ▸ hαβ) (hβOrd.transitive α hαβ x)
    have hLe : ⟨f ‘ β, f ‘ (succ α)⟩ₖ ∈ booleanOrder B m c z := by
      rcases IsOrdinal.subset_iff.mp hSucc with he | hm
      · simpa only [he] using h.order_refl (hv β hβ)
      · exact (hf.2 (succ α) (hκ.succ_mem hα) β hβ hm).1
    exact h.differences_disjoint_of_le (hv α hα) (hv _ (hκ.succ_mem hα))
      (hv β hβ) (hv _ (hκ.succ_mem hβ)) hLe
  have hDis : ∀ α ∈ κ, ∀ β ∈ κ, α ≠ β → m ‘ ⟨D α, D β⟩ₖ = z := fun α hα β hβ hne ↦ by
    have : IsOrdinal α := hκ.1.of_mem hα
    have : IsOrdinal β := hκ.1.of_mem hβ
    rcases IsOrdinal.mem_trichotomy α β with hm | he | hm
    · exact hDisLT α hα β hβ hm
    · exact (hne he).elim
    · rw [h.meet_comm (hDB α hα) (hDB β hβ)]; exact hDisLT β hβ α hα hm
  have hDdef : ℒₛₑₜ-function₁[V] D := by dsimp [D, booleanDifference]; zdef
  let g := graphOfDefinable κ B D hDdef
  have hg : g ∈ B ^ κ := graphOfDefinable_mem_function hDdef hDB
  have hgv : ∀ α ∈ κ, g ‘ α = D α := fun α hα ↦
    value_eq_of_kpair_mem hg (kpair_mem_graphOfDefinable_iff.mpr ⟨hα, hDB α hα, rfl⟩)
  have hi : Injective g := fun α β _ hαa hβa ↦ by
    have hα := (mem_of_mem_functions hg hαa).1
    have hβ := (mem_of_mem_functions hg hβa).1
    have he : D α = D β :=
      (kpair_mem_graphOfDefinable_iff.mp hαa).2.2.symm.trans
        (kpair_mem_graphOfDefinable_iff.mp hβa).2.2
    by_contra hne
    have hm := hDis α hα β hβ hne
    rw [he, h.meet_self (hDB β hβ)] at hm
    exact hDz β hβ hm
  refine ⟨range g, ⟨range_subset_of_mem_function hg, fun hz ↦ ?_, fun a ha b hb hab ↦ ?_⟩,
    (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hg, hi, rfl⟩).symm⟩
  · obtain ⟨α, hα, hαz⟩ := function_range_preimage hg hz
    exact hDz α hα ((hgv α hα).symm.trans hαz)
  · obtain ⟨α, hα, hαa⟩ := function_range_preimage hg ha
    obtain ⟨β, hβ, hβb⟩ := function_range_preimage hg hb
    have haD : a = D α := hαa.symm.trans (hgv α hα)
    have hbD : b = D β := hβb.symm.trans (hgv β hβ)
    rw [haD, hbD]
    exact hDis α hα β hβ fun he ↦ hab (haD.trans (he ▸ hbD.symm))

theorem antichain_hits_projection {A p : V} (hA : IsBooleanAntichainOn A B m z) (hp : p ∈ B) :
    ∃ K : V, IsBooleanAntichainOn K B m z ∧ K ⊆ booleanInterval B m p ∧
      booleanAntichainHits A m z p ≋ K := by
  let H := booleanAntichainHits A m z p
  have hx : ∀ a ∈ H, a ∈ B := fun a ha ↦ hA.1 a (mem_booleanAntichainHits.mp ha).1
  let F : V → V := fun a ↦ m ‘ ⟨a, p⟩ₖ
  have hF : ∀ a ∈ H, F a ∈ booleanInterval B m p := fun a ha ↦
    (h.mem_interval_iff_le hp).mpr ⟨h.meet_mem (hx a ha) hp, h.meet_le_right (hx a ha) hp⟩
  have hNz : ∀ a ∈ H, F a ≠ z := fun _ ha ↦ (mem_booleanAntichainHits.mp ha).2
  have hDis : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → m ‘ ⟨F a, F b⟩ₖ = z := fun a ha b hb hab ↦
    h.disjoint_of_le_disjoint (h.meet_mem (hx a ha) hp) (h.meet_mem (hx b hb) hp)
      (hx a ha) (hx b hb) (h.meet_le_left (hx a ha) hp) (h.meet_le_left (hx b hb) hp)
      (hA.2.2 a (mem_booleanAntichainHits.mp ha).1 b (mem_booleanAntichainHits.mp hb).1 hab)
  have hFdef : ℒₛₑₜ-function₁[V] F := by dsimp [F]; zdef
  let f := graphOfDefinable H (booleanInterval B m p) F hFdef
  have hf : f ∈ (booleanInterval B m p) ^ H := graphOfDefinable_mem_function hFdef hF
  have hv : ∀ a ∈ H, f ‘ a = F a := fun a ha ↦
    value_eq_of_kpair_mem hf (kpair_mem_graphOfDefinable_iff.mpr ⟨ha, hF a ha, rfl⟩)
  have hi : Injective f := fun a b _ hat hbt ↦ by
    have ha := (mem_of_mem_functions hf hat).1
    have hb := (mem_of_mem_functions hf hbt).1
    have he : F a = F b :=
      (kpair_mem_graphOfDefinable_iff.mp hat).2.2.symm.trans
        (kpair_mem_graphOfDefinable_iff.mp hbt).2.2
    by_contra hab
    have hh := hDis a ha b hb hab
    rw [he, h.meet_self (h.meet_mem (hx b hb) hp)] at hh
    exact hNz b hb hh
  have hSub := range_subset_of_mem_function hf
  refine ⟨range f, ⟨fun t ht ↦ (mem_booleanInterval.mp (hSub t ht)).1, fun hz ↦ ?_,
    fun s hs t ht hst ↦ ?_⟩, hSub,
    CardEQ.of_bijective ⟨mem_function_range_of_mem_function hf, hi, rfl⟩⟩
  · obtain ⟨a, ha, haz⟩ := function_range_preimage hf hz
    exact hNz a ha ((hv a ha).symm.trans haz)
  · obtain ⟨a, ha, has⟩ := function_range_preimage hf hs
    obtain ⟨b, hb, hbt⟩ := function_range_preimage hf ht
    have hsF : s = F a := has.symm.trans (hv a ha)
    have htF : t = F b := hbt.symm.trans (hv b hb)
    rw [hsF, htF]
    exact hDis a ha b hb fun he ↦ hst (hsF.trans (he ▸ htF.symm))

end IsBooleanAlgebraOn

theorem IsBooleanSubalgebraOn.antichain_restrict_iff {A B j m c z o H : V}
    (hA : IsBooleanSubalgebraOn A B j m c z o) (hB : IsBooleanAlgebraOn B j m c z o) (hH : H ⊆ A) :
    IsBooleanAntichainOn H A (m ↾ (A ×ˢ A)) z ↔ IsBooleanAntichainOn H B m z := by
  have hS := hA.isBooleanAlgebra_restrict hB
  refine ⟨fun hh ↦ ⟨subset_trans hH hA.1, hh.2.1, fun a ha b hb hab ↦ by
      have he := hh.2.2 a ha b hb hab
      rwa [restrict_value_eq_on_domain hB.meet_function hS.meet_function
        (kpair_mem_iff.mpr ⟨hH a ha, hH b hb⟩)] at he⟩,
    fun hh ↦ ⟨hH, hh.2.1, fun a ha b hb hab ↦ by
      rw [restrict_value_eq_on_domain hB.meet_function hS.meet_function
        (kpair_mem_iff.mpr ⟨hH a ha, hH b hb⟩)]
      exact hh.2.2 a ha b hb hab⟩⟩

/-- Every complete subalgebra of a complete Boolean algebra is regular. -/
theorem IsCompleteBooleanSubalgebraOn.isRegular {A B j m c z o : V}
    (h : IsCompleteBooleanSubalgebraOn A B j m c z o) :
    IsRegularBooleanSubalgebraOn A B j m c z o := by
  refine ⟨h.2.1, fun H hH ↦ ?_⟩
  have hS := h.2.1.isBooleanAlgebra_restrict h.1.1
  have hAnti := (h.2.1.antichain_restrict_iff h.1.1 hH.1.1).mp hH.1
  exact (h.1.1.maximalAntichain_iff_join_one hAnti).mpr
    (h.join_in_ambient hH.1.1 ((hS.maximalAntichain_iff_join_one hH.1).mp hH))

/-- Every order-dense subalgebra is regular (choice-free, without completeness). -/
theorem IsDenseBooleanSubalgebraOn.isRegular {A B j m c z o : V}
    (hA : IsDenseBooleanSubalgebraOn A B j m c z o) (hB : IsBooleanAlgebraOn B j m c z o) :
    IsRegularBooleanSubalgebraOn A B j m c z o := by
  refine ⟨hA.1, fun H hH ↦ ?_⟩
  have hS := hA.1.isBooleanAlgebra_restrict hB
  have hAnti := (hA.1.antichain_restrict_iff hB hH.1.1).mp hH.1
  refine (hB.maximalAntichain_iff_no_disjoint hAnti).mpr fun b hb hDis ↦ ?_
  by_contra hbNe
  obtain ⟨a, ha, haNe, hab⟩ := hA.2 b hb hbNe
  have haB := hA.1.1 a ha
  refine haNe ((hS.maximalAntichain_iff_no_disjoint hH.1).mp hH a ha fun x hx ↦ ?_)
  have hxA := hH.1.1 x hx
  have hxB := hA.1.1 x hxA
  rw [restrict_value_eq_on_domain hB.meet_function hS.meet_function (kpair_mem_iff.mpr ⟨hxA, ha⟩)]
  have hLe : ⟨m ‘ ⟨x, a⟩ₖ, m ‘ ⟨x, b⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
    let _ := hB.carrierAlgebra
    change (⟨x, hxB⟩ : {t : V // t ∈ B}) ⊓ ⟨a, haB⟩ ≤ (⟨x, hxB⟩ : {t : V // t ∈ B}) ⊓ ⟨b, hb⟩
    exact inf_le_inf_left _ (show (⟨a, haB⟩ : {t : V // t ∈ B}) ≤ ⟨b, hb⟩ from hab)
  rw [hDis x hx] at hLe
  exact hB.order_antisymm (hB.meet_mem hxB haB) hB.zero_mem hLe (hB.zero_le (hB.meet_mem hxB haB))

end AntichainZ

/-! ### Saturation, chain conditions, stability, and Erdős–Tarski theorem -/

section SaturationZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Build the internal function graph on `X` of a definable relation that is functional on `X`. -/
theorem exists_function_of_unique_definableRelation {X Y : V} (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) (hUniq : ∀ x ∈ X, ∃! y, R x y)
    (hRange : ∀ x ∈ X, ∀ y, R x y → y ∈ Y) :
    ∃ f ∈ Y ^ X, ∀ x ∈ X, R x (f ‘ x) := by
  obtain ⟨f, hf⟩ := replacement_rel_exists_of_mem_existsUnique X
    (fun x p ↦ ∃ y, p = ⟨x, y⟩ₖ ∧ R x y)
    (fun x hx ↦ by
      obtain ⟨y, hy, hu⟩ := hUniq x hx
      exact ⟨⟨x, y⟩ₖ, ⟨y, rfl, hy⟩, fun _ ⟨w, hw, hRw⟩ ↦ hw ▸ congrArg (kpair x) (hu w hRw)⟩)
    (by zdef)
  have hMem : f ∈ Y ^ X := mem_function.intro
    (fun p hp ↦ by
      obtain ⟨x, hx, y, rfl, hRxy⟩ := (hf p).mp hp
      exact kpair_mem_iff.mpr ⟨hx, hRange x hx y hRxy⟩)
    (fun x hx ↦ by
      obtain ⟨y, hy, hu⟩ := hUniq x hx
      refine ⟨y, (hf _).mpr ⟨x, hx, y, rfl, hy⟩, fun _ hw ↦ ?_⟩
      obtain ⟨_, _, _, hEq, hR'⟩ := (hf _).mp hw
      obtain ⟨rfl, rfl⟩ := kpair_inj hEq
      exact hu _ hR')
  refine ⟨f, hMem, fun x hx ↦ ?_⟩
  obtain ⟨_, hxy, _⟩ := exists_unique_of_mem_function hMem x hx
  rw [value_eq_of_kpair_mem hMem hxy]
  obtain ⟨_, _, _, hEq, hR'⟩ := (hf _).mp hxy
  obtain ⟨rfl, rfl⟩ := kpair_inj hEq
  exact hR'

theorem booleanSaturated_hartogs (B m c z o : V) :
    IsCardinalSaturatedBooleanAlgebraOn B m c z o (hartogs (B ∪ ω)) := by
  have hω : (ω : V) ⊆ B ∪ ω := fun _ hx ↦ mem_union_iff.mpr (Or.inr hx)
  have : IsOrdinal (hartogs (B ∪ ω)) := hartogs_isOrdinal _
  refine ⟨hartogs_isCardinal _, ?_, fun H hH he ↦
    hartogs_not_cardLE (B ∪ ω) (he.ge.trans (cardLE_of_subset fun x hx ↦
      mem_union_iff.mpr (Or.inl (hH.1.1 x hx))))⟩
  rcases IsOrdinal.subset_or_supset (ω : V) (hartogs (B ∪ ω)) with h | h
  · exact h
  · exact (hartogs_not_cardLE (B ∪ ω) (cardLE_of_subset (subset_trans h hω))).elim

theorem existsUnique_booleanSaturation (B m c z o : V) :
    ∃! κ : V, IsBooleanSaturation B m c z o κ := by
  have hDef : ℒₛₑₜ-predicate[V] (fun κ ↦ IsCardinalSaturatedBooleanAlgebraOn B m c z o κ) :=
    Language.Definable.substitution
      (f := ![(fun _ : Fin 1 → V ↦ B), (fun _ ↦ m), (fun _ ↦ c),
        (fun _ ↦ z), (fun _ ↦ o), (fun v ↦ v 0)])
      IsCardinalSaturatedBooleanAlgebraOn.definable (by intro i; fin_cases i <;> dsimp <;> zdef)
  obtain ⟨κ, hκ, hLeast⟩ := exists_minimal _ hDef
    ⟨⟨hartogs (B ∪ ω), hartogs_isOrdinal _⟩, booleanSaturated_hartogs B m c z o⟩
  have hSat : IsBooleanSaturation B m c z o κ.val :=
    ⟨hκ, fun μ hμ ↦ Ordinal.le_def.mp (hLeast ⟨μ, hμ.1.1⟩ hμ)⟩
  exact ⟨κ.val, hSat, fun _ hμ ↦ hμ.unique hSat⟩

/-- The saturation cardinal `sat(B)` of a Boolean algebra. -/
noncomputable def booleanSaturation (B m c z o : V) : V :=
  Classical.choose! (existsUnique_booleanSaturation B m c z o)

theorem booleanSaturation_spec (B m c z o : V) :
    IsBooleanSaturation B m c z o (booleanSaturation B m c z o) :=
  Classical.choose!_spec (existsUnique_booleanSaturation B m c z o)

theorem booleanSaturation_isCardinal (B m c z o : V) :
    IsCardinal (booleanSaturation B m c z o) :=
  (booleanSaturation_spec B m c z o).1.1

theorem omega_subset_booleanSaturation (B m c z o : V) :
    (ω : V) ⊆ booleanSaturation B m c z o :=
  (booleanSaturation_spec B m c z o).1.2.1

theorem booleanSaturation_subset_hartogs (B m c z o : V) :
    booleanSaturation B m c z o ⊆ hartogs (B ∪ ω) :=
  (booleanSaturation_spec B m c z o).2 _ (booleanSaturated_hartogs B m c z o)

theorem booleanSaturation_eq_iff (B m c z o κ : V) :
    κ = booleanSaturation B m c z o ↔ IsBooleanSaturation B m c z o κ :=
  ⟨fun he ↦ he ▸ booleanSaturation_spec B m c z o,
   fun hκ ↦ hκ.unique (booleanSaturation_spec B m c z o)⟩

instance booleanSaturation.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (booleanSaturation (V := V)) := by
  refine (IsBooleanSaturation.definable.retraction ![1, 2, 3, 4, 5, 0]).of_iff fun v ↦ ?_
  exact booleanSaturation_eq_iff (v 1) (v 2) (v 3) (v 4) (v 5) (v 0)

theorem partition_exists_below_booleanSaturation {B m c z o κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hκs : κ ∈ booleanSaturation B m c z o) :
    ∃ H : V, IsBooleanPartitionOf H B m c z o ∧ H ≋ κ := by
  by_contra hNo
  have hSat : IsCardinalSaturatedBooleanAlgebraOn B m c z o κ :=
    ⟨hκ, hωκ, fun H hH he ↦ hNo ⟨H, hH, he⟩⟩
  exact mem_irrefl κ ((booleanSaturation_spec B m c z o).2 κ hSat κ hκs)

/-- The countable chain condition (c.c.c., i.e. the `ℵ₁`-chain condition). -/
def HasBooleanCountableChainCondition (B m c z : V) : Prop :=
  HasBooleanCardinalChainCondition B m c z (hartogs (ω : V))

theorem IsCompleteBooleanAlgebraOn.antichain_tail_sequence {B j m c z o κ H f : V}
    (h : IsCompleteBooleanAlgebraOn B j m c z o) (hκ : IsOrdinal κ)
    (hH : IsBooleanAntichainOn H B m z) (hf : f ∈ H ^ κ) (hi : Injective f) :
    ∃ g : V, IsStrictlyDescendingBooleanSequence g κ B m c z ∧
      ∀ α ∈ κ, IsBooleanJoin B m c z (f “ (κ \ α)) (g ‘ α) := by
  let T : V → V := fun α ↦ f “ (κ \ α)
  have hTB : ∀ α : V, T α ⊆ B := fun _ ↦ subset_trans (image_subset_of_mem_function hf) hH.1
  let R : V → V → Prop := fun α s ↦ IsBooleanJoin B m c z (T α) s
  have hR : ℒₛₑₜ-relation[V] R :=
    Language.Definable.substitution
      (f := ![(fun _ : Fin 2 → V ↦ B), (fun _ ↦ m), (fun _ ↦ c), (fun _ ↦ z),
        (fun v ↦ image f (κ \ v 0)), (fun v ↦ v 1)])
      IsBooleanJoin.definable (by intro i; fin_cases i <;> dsimp <;> zdef)
  obtain ⟨g, hgFun, hJoin⟩ := exists_function_of_unique_definableRelation (X := κ) (Y := B) R hR
    (fun α _ ↦ by
      obtain ⟨s, hs⟩ := (h.2 (T α) (hTB α)).1
      exact ⟨s, hs, fun _ ht ↦ h.1.booleanJoin_unique ht hs⟩)
    (fun _ _ _ hs ↦ hs.1.1)
  have hfH : ∀ α ∈ κ, f ‘ α ∈ H := fun _ hα ↦
    range_subset_of_mem_function hf _ (value_mem_range hf hα)
  refine ⟨g, ⟨hgFun, fun α hα β hβ hαβ ↦ ?_⟩, hJoin⟩
  have hβα : T β ⊆ T α := image_mono fun γ hγ ↦ by
    obtain ⟨hγκ, hγβ⟩ := mem_sdiff_iff.mp hγ
    exact mem_sdiff_iff.mpr ⟨hγκ, fun hγα ↦ hγβ ((hκ.of_mem hβ).transitive _ hαβ _ hγα)⟩
  have hLe : ⟨g ‘ β, g ‘ α⟩ₖ ∈ booleanOrder B m c z :=
    (hJoin β hβ).2 _ ⟨(hJoin α hα).1.1, fun a ha ↦ (hJoin α hα).1.2 a (hβα a ha)⟩
  refine ⟨hLe, fun he ↦ ?_⟩
  have hDis : m ‘ ⟨g ‘ β, f ‘ α⟩ₖ = z :=
    (h.1.booleanJoin_disjoint_iff (hTB β) (hJoin β hβ) (hH.1 _ (hfH α hα))).mpr fun a ha ↦ by
      obtain ⟨γ, hγ, hγa⟩ := mem_image_iff.mp ha
      obtain ⟨hγκ, hγβ⟩ := mem_sdiff_iff.mp hγ
      have hva : f ‘ γ = a := value_eq_of_kpair_mem hf hγa
      exact hH.2.2 a (hva ▸ hfH γ hγκ) (f ‘ α) (hfH α hα) fun hae ↦
        hγβ (function_injective_value hf hi hγκ hα (hva.trans hae) ▸ hαβ)
  have hSelfTail : f ‘ α ∈ T α :=
    function_value_mem_image hf hα (mem_sdiff_iff.mpr ⟨hα, mem_irrefl α⟩)
  have hm := (h.1.order_iff_meet_eq (hH.1 _ (hfH α hα)) (hJoin α hα).1.1).mp
    ((hJoin α hα).1.2 _ hSelfTail)
  rw [he, h.1.meet_comm (hJoin α hα).1.1 (hH.1 _ (hfH α hα)), hm] at hDis
  exact hH.2.1 (hDis ▸ hfH α hα)

theorem insert_cardEQ_of_infinite_cardEQ {H κ : V} (b : V)
    (hκ : IsOrdinal κ) (hωκ : (ω : V) ⊆ κ) (hH : H ≋ κ) : insert b H ≋ κ := by
  classical
  obtain ⟨f, hf, hi⟩ := hH.le
  let G : V → V := fun x ↦ if x = b then κ else f ‘ x
  have hOld : ∀ x ∈ insert b H, x ≠ b → x ∈ H := fun _ hx hne ↦ (mem_insert.mp hx).resolve_left hne
  have hv : ∀ x ∈ H, f ‘ x ∈ κ := fun _ hx ↦
    range_subset_of_mem_function hf _ (value_mem_range hf hx)
  have hG : ℒₛₑₜ-function₁[V] G := by
    have hd : Language.Definable (L := ℒₛₑₜ) (fun v : Fin 2 → V ↦
        (v 1 = b ∧ v 0 = κ) ∨ (v 1 ≠ b ∧ v 0 = f ‘ (v 1))) := by zdef
    refine hd.of_iff fun v ↦ ?_
    by_cases he : v 1 = b <;> simp [G, he]
  let g := graphOfDefinable (insert b H) (succ κ) G hG
  have hg : g ∈ (succ κ) ^ (insert b H) := graphOfDefinable_mem_function hG fun x hx ↦ by
    by_cases he : x = b
    · simp [G, he]
    · exact mem_succ_iff.mpr (Or.inr (by simpa [G, he] using hv x (hOld x hx he)))
  have hgi : Injective g := fun x y _ hxa hya ↦ by
    have hx := (mem_of_mem_functions hg hxa).1
    have hy := (mem_of_mem_functions hg hya).1
    have he : G x = G y :=
      (kpair_mem_graphOfDefinable_iff.mp hxa).2.2.symm.trans
        (kpair_mem_graphOfDefinable_iff.mp hya).2.2
    by_cases hxb : x = b
    · by_cases hyb : y = b
      · exact hxb.trans hyb.symm
      · have hh : κ = f ‘ y := by simpa [G, hxb, hyb] using he
        exact (mem_irrefl κ (hh ▸ hv y (hOld y hy hyb))).elim
    · by_cases hyb : y = b
      · have hh : f ‘ x = κ := by simpa [G, hxb, hyb] using he
        exact (mem_irrefl κ (hh ▸ hv x (hOld x hx hxb))).elim
      · exact function_injective_value hf hi (hOld x hx hxb) (hOld y hy hyb)
          (by simpa [G, hxb, hyb] using he)
  have : IsOrdinal κ := hκ
  exact ⟨(show insert b H ≤# succ κ from ⟨g, hg, hgi⟩).trans (succ_cardEQ_self_of_ω_subset hωκ).le,
    hH.ge.trans (cardLE_of_subset fun _ hx ↦ mem_insert.mpr (Or.inr hx))⟩

namespace IsCompleteBooleanAlgebraOn

variable {B j m c z o : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
include h

theorem partition_of_infinite_antichain {H κ : V} (hκ : IsOrdinal κ) (hωκ : (ω : V) ⊆ κ)
    (hH : IsBooleanAntichainOn H B m z) (he : H ≋ κ) :
    ∃ K : V, IsBooleanPartitionOf K B m c z o ∧ K ≋ κ := by
  obtain ⟨s, hs⟩ := (h.2 H hH.1).1
  by_cases hso : s = o
  · exact ⟨H, ⟨hH, hso ▸ hs⟩, he⟩
  have hb : c ‘ s ∈ B := h.1.compl_mem hs.1.1
  have hbz : c ‘ s ≠ z := fun hbz ↦ by
    have hh := h.1.join_compl hs.1.1; rw [hbz, h.1.join_zero hs.1.1] at hh; exact hso hh
  have hDis : ∀ a ∈ H, m ‘ ⟨a, c ‘ s⟩ₖ = z := fun a ha ↦ (mem_booleanOrder.mp (hs.1.2 a ha)).2.2
  have hAnti := h.1.antichain_insert hH hb hbz hDis
  refine ⟨insert (c ‘ s) H, ⟨hAnti, ⟨h.1.one_mem, fun a ha ↦ h.1.le_one (hAnti.1 a ha)⟩,
    fun d hd ↦ ?_⟩, insert_cardEQ_of_infinite_cardEQ _ hκ hωκ he⟩
  have hsd := hs.2 d ⟨hd.1, fun a ha ↦ hd.2 a (mem_insert.mpr (Or.inr ha))⟩
  have hbd := hd.2 (c ‘ s) (mem_insert.mpr (Or.inl rfl))
  simpa only [h.1.join_compl hs.1.1] using h.1.join_le hs.1.1 hb hd.1 hsd hbd

theorem saturated_iff_no_antichain {κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    IsCardinalSaturatedBooleanAlgebraOn B m c z o κ ↔
      ¬ ∃ H : V, IsBooleanAntichainOn H B m z ∧ H ≋ κ :=
  ⟨fun hSat ⟨H, hH, he⟩ ↦ by
      obtain ⟨K, hK, hKe⟩ := h.partition_of_infinite_antichain hκ.1 hωκ hH he
      exact hSat.2.2 K hK hKe,
   fun hNo ↦ ⟨hκ, hωκ, fun H hH he ↦ hNo ⟨H, hH.1, he⟩⟩⟩

/-- In a complete Boolean algebra, the `κ`-chain condition and `κ`-saturation coincide (in `ZF`). -/
theorem chainCondition_iff_saturated {κ : V} :
    HasBooleanCardinalChainCondition B m c z κ ↔
      IsCardinalSaturatedBooleanAlgebraOn B m c z o κ := by
  constructor
  · rintro ⟨hκ, hωκ, hNo⟩
    refine ⟨hκ, hωκ, fun H hH he ↦ ?_⟩
    obtain ⟨f, hf⟩ := he.symm.exists_bijective
    obtain ⟨g, hg, _⟩ := h.antichain_tail_sequence hκ.1 hH.1 hf.1 hf.2.1
    exact hNo ⟨g, hg⟩
  · intro hSat
    refine ⟨hSat.1, hSat.2.1, fun ⟨f, hf⟩ ↦ ?_⟩
    obtain ⟨H, hH, he⟩ := h.1.descending_sequence_antichain
      (isLimitOrdinal_of_isCardinal_of_ω_subset hSat.1 hSat.2.1) hf
    exact (h.saturated_iff_no_antichain hSat.1 hSat.2.1).mp hSat ⟨H, hH, he⟩

theorem saturated_mono {κ μ : V} (hSat : IsCardinalSaturatedBooleanAlgebraOn B m c z o κ)
    (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) (hκμ : κ ≤# μ) :
    IsCardinalSaturatedBooleanAlgebraOn B m c z o μ := by
  refine (h.saturated_iff_no_antichain hμ hωμ).mpr fun ⟨H, hH, he⟩ ↦ ?_
  obtain ⟨f, hf, hi⟩ := hκμ.trans he.ge
  have hSub := range_subset_of_mem_function hf
  have hAnti : IsBooleanAntichainOn (range f) B m z :=
    ⟨subset_trans hSub hH.1, fun hz ↦ hH.2.1 (hSub z hz),
     fun a ha b hb hab ↦ hH.2.2 a (hSub a ha) b (hSub b hb) hab⟩
  exact (h.saturated_iff_no_antichain hSat.1 hSat.2.1).mp hSat
    ⟨range f, hAnti, (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hf, hi, rfl⟩).symm⟩

theorem saturated_iff_saturation_subset {κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    IsCardinalSaturatedBooleanAlgebraOn B m c z o κ ↔ booleanSaturation B m c z o ⊆ κ :=
  ⟨fun hSat ↦ (booleanSaturation_spec B m c z o).2 κ hSat,
   fun hs ↦ h.saturated_mono (booleanSaturation_spec B m c z o).1 hκ hωκ (cardLE_of_subset hs)⟩

theorem countableChainCondition_iff_saturated :
    HasBooleanCountableChainCondition B m c z ↔
      IsCardinalSaturatedBooleanAlgebraOn B m c z o (hartogs (ω : V)) :=
  h.chainCondition_iff_saturated

end IsCompleteBooleanAlgebraOn

/-- Saturation of the principal interval algebra `B ↾ p`. -/
noncomputable def booleanIntervalSaturation (B m c z p : V) : V :=
  booleanSaturation (booleanInterval B m p)
    (m ↾ (booleanInterval B m p ×ˢ booleanInterval B m p))
    (booleanIntervalComplement B m c p) z p

instance booleanIntervalSaturation.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (booleanIntervalSaturation (V := V)) := by
  unfold booleanIntervalSaturation
  exact Language.DefinableFunction₅.comp (F := booleanSaturation) (by zdef) (by zdef)
    (Language.DefinableFunction₄.comp (F := booleanIntervalComplement)
      (by zdef) (by zdef) (by zdef) (by zdef))
    (by zdef) (by zdef)

instance booleanIntervalSaturation.definable_right (B m c z : V) :
    ℒₛₑₜ-function₁[V] (booleanIntervalSaturation B m c z) :=
  Language.DefinableFunction₅.comp (F := booleanIntervalSaturation)
    (by zdef) (by zdef) (by zdef) (by zdef) (by zdef)

theorem booleanIntervalSaturation_isCardinal (B m c z p : V) :
    IsCardinal (booleanIntervalSaturation B m c z p) := booleanSaturation_isCardinal ..

theorem omega_subset_booleanIntervalSaturation (B m c z p : V) :
    (ω : V) ⊆ booleanIntervalSaturation B m c z p :=
  omega_subset_booleanSaturation _ _ _ _ _

/-- A nonzero element `p ∈ B` whose local saturation is constant on all nonzero `q ≤ p`. -/
def IsSaturationStableBooleanElement (B m c z p : V) : Prop :=
  p ∈ B ∧ p ≠ z ∧ ∀ q ∈ booleanInterval B m p, q ≠ z →
    booleanIntervalSaturation B m c z q = booleanIntervalSaturation B m c z p

instance IsSaturationStableBooleanElement.definable :
    ℒₛₑₜ-relation₅[V] IsSaturationStableBooleanElement := by
  unfold IsSaturationStableBooleanElement
  refine Language.Definable.and (by zdef) (Language.Definable.and (by zdef)
    (Language.Definable.all (Language.Definable.imp (by zdef)
      (Language.Definable.imp (by zdef) (Language.DefinableRel.comp (P := Eq) ?_ ?_)))))
  · exact Language.DefinableFunction₅.comp (F := booleanIntervalSaturation)
      (by zdef) (by zdef) (by zdef) (by zdef) (by zdef)
  · exact Language.DefinableFunction₅.comp (F := booleanIntervalSaturation)
      (by zdef) (by zdef) (by zdef) (by zdef) (by zdef)

theorem IsBooleanAtom.isSaturationStable {B m c z p : V} (hp : IsBooleanAtom B m z p) :
    IsSaturationStableBooleanElement B m c z p :=
  ⟨hp.1, hp.2.1, fun q hq hqz ↦ (hp.2.2 q hq).elim (fun he ↦ (hqz he).elim) (fun he ↦ by rw [he])⟩

theorem booleanSaturation_subset_of_antichain_transfer {A j m c z o D J M C Z O : V}
    (hA : IsCompleteBooleanAlgebraOn A j m c z o) (hD : IsCompleteBooleanAlgebraOn D J M C Z O)
    (hTransfer : ∀ H : V, IsBooleanAntichainOn H A m z → IsBooleanAntichainOn H D M Z) :
    booleanSaturation A m c z o ⊆ booleanSaturation D M C Z O := by
  refine (booleanSaturation_spec A m c z o).2 _
    ((hA.saturated_iff_no_antichain (booleanSaturation_isCardinal D M C Z O)
      (omega_subset_booleanSaturation D M C Z O)).mpr fun ⟨H, hH, he⟩ ↦ ?_)
  exact (hD.saturated_iff_no_antichain (booleanSaturation_isCardinal D M C Z O)
    (omega_subset_booleanSaturation D M C Z O)).mp
    (booleanSaturation_spec D M C Z O).1 ⟨H, hTransfer H hH, he⟩

noncomputable def booleanStableElements (B m c z : V) : V :=
  sep B (fun p ↦ IsSaturationStableBooleanElement B m c z p)
    (Language.DefinableRel₅.comp (P := IsSaturationStableBooleanElement)
      (by zdef) (by zdef) (by zdef) (by zdef) (by zdef))

@[simp] theorem mem_booleanStableElements {B m c z p : V} :
    p ∈ booleanStableElements B m c z ↔ IsSaturationStableBooleanElement B m c z p := by
  simp only [booleanStableElements, mem_sep_iff]
  exact ⟨And.right, fun h ↦ ⟨h.1, h⟩⟩

namespace IsBooleanAlgebraOn

variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

/-- Zorn's lemma yields a partition inside any dense subset of nonzero elements. -/
theorem exists_partition_subset_dense (hAC : HasChoice V) {E : V} (hE : E ⊆ B) (hzE : z ∉ E)
    (hDense : ∀ b ∈ B, b ≠ z → ∃ a ∈ E, ⟨a, b⟩ₖ ∈ booleanOrder B m c z) :
    ∃ H : V, IsBooleanPartitionOf H B m c z o ∧ H ⊆ E := by
  let P := booleanAntichainsWithin E B m z
  obtain ⟨H, hHP, hMax⟩ := hAC.hasZorn P (inclusionOrder P) (inclusionOrder_isPartialOrderOn P)
    fun K hK ↦ by
      have hEach : ∀ A ∈ K, IsBooleanAntichainOn A B m z := fun A hA ↦
        (mem_booleanAntichainsWithin.mp (hK.1 A hA)).2
      have hChain : ∀ A ∈ K, ∀ D ∈ K, A ⊆ D ∨ D ⊆ A := fun A hA D hD ↦
        (hK.2 A hA D hD).imp (fun hh ↦ (mem_inclusionOrder.mp hh).2.2)
          (fun hh ↦ (mem_inclusionOrder.mp hh).2.2)
      have hUE : ⋃ˢ K ⊆ E := fun a ha ↦ by
        obtain ⟨A, hA, haA⟩ := mem_sUnion_iff.mp ha
        exact (mem_booleanAntichainsWithin.mp (hK.1 A hA)).1 a haA
      have hUP : ⋃ˢ K ∈ P :=
        mem_booleanAntichainsWithin.mpr ⟨hUE, IsBooleanAntichainOn.sUnion_of_chain hEach hChain⟩
      exact ⟨⋃ˢ K, hUP, fun A hA ↦
        mem_inclusionOrder.mpr ⟨hK.1 A hA, hUP, subset_sUnion_of_mem hA⟩⟩
  obtain ⟨hHE, hH⟩ := mem_booleanAntichainsWithin.mp hHP
  refine ⟨H, h.maximalAntichain_iff_partition_one.mp
    ((h.maximalAntichain_iff_no_disjoint hH).mpr fun b hb hDis ↦ ?_), hHE⟩
  by_contra hbz
  obtain ⟨a, haE, hab⟩ := hDense b hb hbz
  have ha := hE a haE
  have haz : a ≠ z := fun he ↦ hzE (he ▸ haE)
  have hDisA : ∀ x ∈ H, m ‘ ⟨x, a⟩ₖ = z := fun x hx ↦ by
    let _ := h.carrierAlgebra
    let xx : {v : V // v ∈ B} := ⟨x, hH.1 x hx⟩
    let aa : {v : V // v ∈ B} := ⟨a, ha⟩
    let bb : {v : V // v ∈ B} := ⟨b, hb⟩
    have he : xx ⊓ bb = ⊥ := Subtype.ext (hDis x hx)
    have hm : xx ⊓ aa = ⊥ :=
      le_antisymm (he ▸ inf_le_inf_left xx (show aa ≤ bb from hab)) bot_le
    exact congrArg Subtype.val hm
  have hIns : insert a H ∈ P := mem_booleanAntichainsWithin.mpr
    ⟨fun x hx ↦ (mem_insert.mp hx).elim (fun he ↦ he ▸ haE) (hHE x),
     h.antichain_insert hH ha haz hDisA⟩
  have he := hMax (insert a H) hIns (mem_inclusionOrder.mpr
    ⟨hHP, hIns, fun _ hx ↦ mem_insert.mpr (Or.inr hx)⟩)
  exact haz ((h.meet_self ha).symm.trans (hDisA a (he ▸ mem_insert.mpr (Or.inl rfl))))

/-- Simultaneously refine members of an antichain by antichains of prescribed cardinal lower
bounds (under `HasChoice`). -/
theorem exists_antichain_refinement (hAC : HasChoice V) {I f F : V}
    (hf : f ∈ B ^ I) (hi : Injective f) (hP : IsBooleanAntichainOn (range f) B m z)
    (hEx : ∀ i ∈ I, ∃ A : V, IsBooleanAntichainOn A B m z ∧
      A ⊆ booleanInterval B m (f ‘ i) ∧ F ‘ i ≤# A) :
    ∃ A : V, IsBooleanAntichainOn A B m z ∧ (∀ i ∈ I, F ‘ i ≤# A) ∧
      ∀ a ∈ A, ∃ i ∈ I, a ∈ booleanInterval B m (f ‘ i) := by
  let C : V → V := fun i ↦ sep (℘ B) (fun A ↦ IsBooleanAntichainOn A B m z ∧
    A ⊆ booleanInterval B m (f ‘ i) ∧ F ‘ i ≤# A) (by zdef)
  have hC : ℒₛₑₜ-function₁[V] C := by
    have hd : ℒₛₑₜ-relation[V] (fun S i : V ↦ ∀ A,
        A ∈ S ↔ A ∈ ℘ B ∧ IsBooleanAntichainOn A B m z ∧
          A ⊆ booleanInterval B m (f ‘ i) ∧ F ‘ i ≤# A) := by zdef
    refine hd.of_iff fun v ↦ ?_
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  obtain ⟨s, _, hSelect⟩ := hAC.exists_power_choiceFunction (℘ B)
  let G : V → V := fun i ↦ s ‘ (C i)
  have hGood : ∀ i ∈ I, G i ∈ ℘ B ∧ IsBooleanAntichainOn (G i) B m z ∧
      G i ⊆ booleanInterval B m (f ‘ i) ∧ F ‘ i ≤# G i := fun i hiI ↦ by
    obtain ⟨A, hA, hSub, hLE⟩ := hEx i hiI
    exact mem_sep_iff.mp (hSelect (C i) sep_subset
      ⟨A, mem_sep_iff.mpr ⟨mem_power_iff.mpr hA.1, hA, hSub, hLE⟩⟩)
  have hGdef : ℒₛₑₜ-function₁[V] G := by dsimp [G]; zdef
  let g := graphOfDefinable I (℘ B) G hGdef
  have hg : g ∈ (℘ B) ^ I := graphOfDefinable_mem_function hGdef fun i hiI ↦ (hGood i hiI).1
  have hv : ∀ i ∈ I, g ‘ i = G i := fun i hiI ↦
    value_eq_of_kpair_mem hg (kpair_mem_graphOfDefinable_iff.mpr ⟨hiI, (hGood i hiI).1, rfl⟩)
  have hEach : ∀ i ∈ I, IsBooleanAntichainOn (g ‘ i) B m z ∧
      g ‘ i ⊆ booleanInterval B m (f ‘ i) := fun i hiI ↦ by
    rw [hv i hiI]; exact ⟨(hGood i hiI).2.1, (hGood i hiI).2.2.1⟩
  refine ⟨⋃ˢ range g, h.antichain_refinement_union hf hi hP hg hEach, fun i hiI ↦ ?_, fun a ha ↦ ?_⟩
  · have hLE : F ‘ i ≤# g ‘ i := by simpa only [hv i hiI] using (hGood i hiI).2.2.2
    exact hLE.trans (cardLE_of_subset (subset_sUnion_of_mem (value_mem_range hg hiI)))
  · obtain ⟨D, hD, haD⟩ := mem_sUnion_iff.mp ha
    obtain ⟨i, hiI, he⟩ := function_range_preimage hg hD
    exact ⟨i, hiI, (hEach i hiI).2 a (he ▸ haD)⟩

theorem interval_cardLE_split {p q : V} (hp : p ∈ B) (hq : q ∈ B) :
    booleanInterval B m p ≤#
      booleanInterval B m q ×ˢ booleanInterval B m (booleanDifference m c p q) := by
  let F : V → V := fun x ↦ ⟨m ‘ ⟨x, q⟩ₖ, booleanDifference m c x q⟩ₖ
  have hv : ∀ x ∈ B, j ‘ ⟨m ‘ ⟨x, q⟩ₖ, booleanDifference m c x q⟩ₖ = x := fun x hx ↦ by
    unfold booleanDifference
    rw [← h.meet_distrib hx hq (h.compl_mem hq), h.join_compl hq, h.meet_one hx]
  have hMap : ∀ x ∈ booleanInterval B m p,
      F x ∈ booleanInterval B m q ×ˢ booleanInterval B m (booleanDifference m c p q) := by
    intro x hx
    obtain ⟨hxB, hxp⟩ := (h.mem_interval_iff_le hp).mp hx
    refine kpair_mem_iff.mpr ⟨(h.mem_interval_iff_le hq).mpr
      ⟨h.meet_mem hxB hq, h.meet_le_right hxB hq⟩,
      (h.mem_interval_iff_le (h.difference_mem hp hq)).mpr ⟨h.difference_mem hxB hq, ?_⟩⟩
    let _ := h.carrierAlgebra
    change (⟨x, hxB⟩ : {a : V // a ∈ B}) ⊓ (⟨q, hq⟩ : {a : V // a ∈ B})ᶜ ≤
      (⟨p, hp⟩ : {a : V // a ∈ B}) ⊓ (⟨q, hq⟩ : {a : V // a ∈ B})ᶜ
    exact inf_le_inf_right _ (show (⟨x, hxB⟩ : {a : V // a ∈ B}) ≤ ⟨p, hp⟩ from hxp)
  have hFdef : ℒₛₑₜ-function₁[V] F := by dsimp [F, booleanDifference]; zdef
  let f := graphOfDefinable (booleanInterval B m p)
    (booleanInterval B m q ×ˢ booleanInterval B m (booleanDifference m c p q)) F hFdef
  have hf := graphOfDefinable_mem_function hFdef hMap
  refine ⟨f, hf, fun x y _ hxa hya ↦ ?_⟩
  have hx := (mem_of_mem_functions hf hxa).1
  have hy := (mem_of_mem_functions hf hya).1
  have he : F x = F y :=
    (kpair_mem_graphOfDefinable_iff.mp hxa).2.2.symm.trans
      (kpair_mem_graphOfDefinable_iff.mp hya).2.2
  obtain ⟨hL, hR⟩ := kpair_inj he
  calc x = j ‘ ⟨m ‘ ⟨x, q⟩ₖ, booleanDifference m c x q⟩ₖ :=
        (hv x (mem_booleanInterval.mp hx).1).symm
    _ = j ‘ ⟨m ‘ ⟨y, q⟩ₖ, booleanDifference m c y q⟩ₖ := by rw [hL, hR]
    _ = y := hv y (mem_booleanInterval.mp hy).1

theorem infinite_interval_nonzero {p : V} (_hp : p ∈ B)
    (hInf : ¬ IsFinite (booleanInterval B m p)) : p ≠ z := fun he ↦
  hInf (by rw [he, h.interval_zero]; exact IsFinite.singleton z)

theorem infinite_interval_has_smaller {p : V} (hp : p ∈ B)
    (hInf : ¬ IsFinite (booleanInterval B m p)) :
    ∃ q ∈ booleanInterval B m p, q ≠ p ∧ ¬ IsFinite (booleanInterval B m q) := by
  have hpz := h.infinite_interval_nonzero hp hInf
  have hNotAtom : ¬ IsBooleanAtom B m z p := fun ha ↦ by
    apply hInf
    rw [(h.atom_iff_interval_eq_pair hp hpz).mp ha]
    simpa using (IsFinite.singleton z).union (IsFinite.singleton p)
  have hSplit : ∃ q ∈ booleanInterval B m p, q ≠ z ∧ q ≠ p := by
    by_contra hn
    refine hNotAtom ⟨hp, hpz, fun q hq ↦ ?_⟩
    by_cases hqz : q = z
    · exact Or.inl hqz
    · exact Or.inr (by by_contra hqp; exact hn ⟨q, hq, hqz, hqp⟩)
  obtain ⟨q, hq, hqz, hqp⟩ := hSplit
  by_cases hqFin : IsFinite (booleanInterval B m q)
  · have hqB := (mem_booleanInterval.mp hq).1
    let d := booleanDifference m c p q
    have hdI : d ∈ booleanInterval B m p := h.interval_relativeComplement_mem hp hq
    have hdNe : d ≠ p := fun he ↦ by
      have hdp : m ‘ ⟨d, q⟩ₖ = z := by
        unfold d booleanDifference
        rw [h.meet_assoc hp (h.compl_mem hqB) hqB,
          h.meet_comm (h.compl_mem hqB) hqB, h.meet_compl hqB, h.meet_zero hp]
      rw [he, h.meet_comm hp hqB, (mem_booleanInterval.mp hq).2] at hdp
      exact hqz hdp
    exact ⟨d, hdI, hdNe, fun hdFin ↦
      hInf ((hqFin.prod hdFin).of_cardLE (h.interval_cardLE_split hp hqB))⟩
  · exact ⟨q, hq, hqp, hqFin⟩

end IsBooleanAlgebraOn

/-- Proper infinite subintervals below `p`. -/
noncomputable def infiniteBooleanSubintervals (B m p : V) : V :=
  sep (booleanInterval B m p) (fun q ↦ q ≠ p ∧ ¬ IsFinite (booleanInterval B m q)) (by zdef)

@[simp] theorem mem_infiniteBooleanSubintervals {B m p q : V} :
    q ∈ infiniteBooleanSubintervals B m p ↔
      q ∈ booleanInterval B m p ∧ q ≠ p ∧ ¬ IsFinite (booleanInterval B m q) := mem_sep_iff

instance infiniteBooleanSubintervals.definable :
    ℒₛₑₜ-function₃[V] infiniteBooleanSubintervals := by
  have hd : ℒₛₑₜ-relation₄[V] (fun S B m p : V ↦ ∀ q,
      q ∈ S ↔ q ∈ booleanInterval B m p ∧ q ≠ p ∧ ¬ IsFinite (booleanInterval B m q)) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = infiniteBooleanSubintervals (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_infiniteBooleanSubintervals]

/-- Every infinite Boolean algebra has a strictly descending `ω`-sequence (under `HasChoice`). -/
theorem IsBooleanAlgebraOn.exists_infinite_descending_sequence
    {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hInf : ¬ IsFinite B) :
    ∃ f : V, IsStrictlyDescendingBooleanSequence f (ω : V) B m c z := by
  classical
  obtain ⟨s, _, hSelect⟩ := hAC.exists_power_choiceFunction B
  let F : V → V := fun p ↦ s ‘ (infiniteBooleanSubintervals B m p)
  have hF : ℒₛₑₜ-function₁[V] F := by dsimp [F]; zdef
  have hStep : ∀ p ∈ B, ¬ IsFinite (booleanInterval B m p) →
      F p ∈ booleanInterval B m p ∧ F p ≠ p ∧ ¬ IsFinite (booleanInterval B m (F p)) :=
    fun p hp hIp ↦ by
      obtain ⟨q, hq, hqp, hIq⟩ := h.infinite_interval_has_smaller hp hIp
      exact mem_infiniteBooleanSubintervals.mp <| hSelect _
        (fun _ hq' ↦ (mem_booleanInterval.mp (mem_infiniteBooleanSubintervals.mp hq').1).1)
        ⟨q, mem_infiniteBooleanSubintervals.mpr ⟨hq, hqp, hIq⟩⟩
  let step : V → V := fun r ↦ if domain r = ∅ then o else F (r ‘ (⋃ˢ domain r))
  have hStepDef : ℒₛₑₜ-function₁[V] step := by
    have hd : ℒₛₑₜ-relation[V] (fun y r ↦
        (domain r = ∅ ∧ y = o) ∨ (domain r ≠ ∅ ∧ y = F (r ‘ (⋃ˢ domain r)))) := by zdef
    refine hd.of_iff fun v ↦ ?_
    change v 0 = step (v 1) ↔ _
    by_cases h0 : domain (v 1) = ∅ <;> simp [step, h0]
  let T : V → V := Replacement.transfiniteRec step hStepDef
  have hT : ℒₛₑₜ-function₁[V] T := Replacement.transfiniteRec_definable hStepDef
  have hPairDef : ℒₛₑₜ-function₁[V] (fun β ↦ ⟨β, T β⟩ₖ) := by zdef
  have hDomRepl : ∀ α : V, domain (repl (fun β ↦ ⟨β, T β⟩ₖ) hPairDef α) = α := fun α ↦ by
    ext x
    simp only [mem_domain_iff, repl_spec]
    exact ⟨fun ⟨_, _, hβα, hEq⟩ ↦ (kpair_inj hEq).1 ▸ hβα, fun hx ↦ ⟨T x, x, hx, rfl⟩⟩
  have hZero : T 0 = o := by
    have hspec := Replacement.transfiniteRec_spec step hStepDef ⟨(0 : V), IsOrdinal.zero⟩
    change T 0 = step (repl (fun β ↦ ⟨β, T β⟩ₖ) hPairDef (0 : V)) at hspec
    rw [hspec]
    have h0 : domain (repl (fun β ↦ ⟨β, T β⟩ₖ) hPairDef (0 : V)) = ∅ := by
      rw [hDomRepl, zero_def]
    simp [step, h0]
  have hSucc : ∀ n ∈ (ω : V), T (succ n) = F (T n) := fun n hn ↦ by
    have hOrd : IsOrdinal n := IsOrdinal.of_mem hn
    have hspec := Replacement.transfiniteRec_spec step hStepDef ⟨succ n, IsOrdinal.succ⟩
    change T (succ n) = step (repl (fun β ↦ ⟨β, T β⟩ₖ) hPairDef (succ n)) at hspec
    rw [hspec]
    let r := repl (fun β ↦ ⟨β, T β⟩ₖ) hPairDef (succ n)
    have hDom : domain r = succ n := hDomRepl (succ n)
    have hNe : domain r ≠ ∅ := by
      rw [hDom]; exact ne_empty_iff_isNonempty.mpr ⟨n, mem_succ_self n⟩
    have hSUnion : ⋃ˢ domain r = n := by
      rw [hDom]; ext x; simp only [mem_sUnion_iff, mem_succ_iff]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ hy.elim (fun he ↦ he ▸ hxy) (fun hyn ↦ hOrd.transitive y hyn x hxy),
        fun hx ↦ ⟨n, Or.inl rfl, hx⟩⟩
    have hrMem : r ∈ (range r) ^ (succ n) := mem_function.intro
      (fun p hp ↦ by
        obtain ⟨β, hβ, rfl⟩ := (repl_spec hPairDef).mp hp
        exact kpair_mem_iff.mpr ⟨hβ, mem_range_iff.mpr ⟨β, hp⟩⟩)
      (fun β hβ ↦ ⟨T β, (repl_spec hPairDef).mpr ⟨β, hβ, rfl⟩, fun _ hw ↦ by
        obtain ⟨_, _, hEq⟩ := (repl_spec hPairDef).mp hw
        obtain ⟨rfl, rfl⟩ := kpair_inj hEq; rfl⟩)
    have hVal : r ‘ n = T n :=
      value_eq_of_kpair_mem hrMem ((repl_spec hPairDef).mpr ⟨n, mem_succ_self n, rfl⟩)
    simp [step, r, hNe, hSUnion, hVal]
  let P : V → Prop := fun n ↦ T n ∈ B ∧ ¬ IsFinite (booleanInterval B m (T n)) ∧
    ∀ i ∈ n, ⟨T n, T i⟩ₖ ∈ booleanOrder B m c z ∧ T n ≠ T i
  have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; zdef
  have hAll : ∀ n ∈ (ω : V), P n := naturalNumber_induction P hP
    ⟨hZero ▸ h.one_mem, by simpa only [hZero, h.interval_one] using hInf,
      fun _ hi ↦ (not_mem_empty (by simpa only [zero_def] using hi)).elim⟩
    fun n hn ih ↦ by
      have hs := hStep (T n) ih.1 ih.2.1
      have hNewB := (mem_booleanInterval.mp hs.1).1
      have hLe := ((h.mem_interval_iff_le ih.1).mp hs.1).2
      refine ⟨(hSucc n hn) ▸ hNewB, by simpa only [hSucc n hn] using hs.2.2, fun i hi ↦ ?_⟩
      rw [hSucc n hn]
      rcases mem_succ_iff.mp hi with rfl | hin
      · exact ⟨hLe, hs.2.1⟩
      · obtain ⟨hOld, _⟩ := ih.2.2 i hin
        have hiB := (mem_booleanOrder.mp hOld).2.1
        refine ⟨h.order_trans hNewB ih.1 hiB hLe hOld, fun he ↦ ?_⟩
        exact hs.2.1 (h.order_antisymm hNewB ih.1 hLe (by simpa only [he] using hOld))
  let f := graphOfDefinable (ω : V) B T hT
  have hf : f ∈ B ^ (ω : V) := graphOfDefinable_mem_function hT fun n hn ↦ (hAll n hn).1
  have hv : ∀ n ∈ (ω : V), f ‘ n = T n := fun n hn ↦
    value_eq_of_kpair_mem hf (kpair_mem_graphOfDefinable_iff.mpr ⟨hn, (hAll n hn).1, rfl⟩)
  refine ⟨f, hf, fun i hi n hn hin ↦ ?_⟩
  rw [hv i hi, hv n hn]; exact (hAll n hn).2.2 i hin

theorem IsBooleanAlgebraOn.exists_countably_infinite_antichain
    {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hInf : ¬ IsFinite B) : ∃ H : V, IsBooleanAntichainOn H B m z ∧ H ≋ (ω : V) := by
  obtain ⟨f, hf⟩ := h.exists_infinite_descending_sequence hAC hInf
  exact h.descending_sequence_antichain
    (isLimitOrdinal_of_isCardinal_of_ω_subset isCardinal_ω (subset_refl (ω : V))) hf

theorem HasChoice.cardinalFamilySup_cardLE (hAC : HasChoice V) {F I A : V}
    (hF : IsCardinalFamilyOn F I) (hBound : ∀ i ∈ I, F ‘ i ≤# A) :
    indexedCardinalSup F ≤# A := by
  have hA := hAC.card_spec A
  have hSub := hF.sup_subset fun i hi ↦
    (cardLE_iff_subset_of_isCardinal (hF.2.2 i hi) hA.1).mp ((hBound i hi).trans hA.2.ge)
  exact (cardLE_of_subset hSub).trans hA.2.le

private theorem ordinal_subset_mem_trans {a b d : V} (ha : IsOrdinal a) (hb : IsOrdinal b)
    (hd : IsOrdinal d) (hab : a ⊆ b) (hbd : b ∈ d) : a ∈ d := by
  rcases IsOrdinal.subset_iff.mp hab with rfl | hm
  · exact hbd
  · exact hd.transitive _ hbd _ hm

private theorem cofinal_successor_shift {S κ : V} (hκ : IsOrdinal κ) (hS : IsCofinal S κ) :
    ∃ n : V, n ∈ S ^ S ∧ Injective n ∧ ∀ s ∈ S, s ∈ n ‘ s := by
  let R : V → V → Prop := fun s t ↦ t ∈ S ∧ s ∈ t ∧ ∀ u ∈ S, s ∈ u → t ⊆ u
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; zdef
  obtain ⟨n, hnFun, hv⟩ := exists_function_of_unique_definableRelation (X := S) (Y := S) R hR
    (fun s hs ↦ by
      obtain ⟨t, ht, hst⟩ := mem_sUnion_iff.mp (hS.2 ▸ hS.1 s hs)
      obtain ⟨v, hv, hLeast⟩ := exists_minimal (fun v ↦ v ∈ S ∧ s ∈ v) (by zdef)
        ⟨⟨t, hκ.of_mem (hS.1 t ht)⟩, ht, hst⟩
      refine ⟨v.val, ⟨hv.1, hv.2, fun u hu hsu ↦
        Ordinal.le_def.mp (hLeast ⟨u, hκ.of_mem (hS.1 u hu)⟩ ⟨hu, hsu⟩)⟩, fun w hw ↦
        subset_antisymm (hw.2.2 v.val hv.1 hv.2)
          (Ordinal.le_def.mp (hLeast ⟨w, hκ.of_mem (hS.1 w hw.1)⟩ ⟨hw.1, hw.2.1⟩))⟩)
    (fun _ _ _ hw ↦ hw.1)
  refine ⟨n, hnFun, fun s t _ hsu htu ↦ ?_, fun s hs ↦ (hv s hs).2.1⟩
  have hs := (mem_of_mem_functions hnFun hsu).1
  have ht := (mem_of_mem_functions hnFun htu).1
  have he : n ‘ s = n ‘ t :=
    (value_eq_of_kpair_mem hnFun hsu).trans (value_eq_of_kpair_mem hnFun htu).symm
  have hRs := hv s hs
  have hRt := he ▸ hv t ht
  have : IsOrdinal s := hκ.of_mem (hS.1 s hs)
  have : IsOrdinal t := hκ.of_mem (hS.1 t ht)
  rcases IsOrdinal.mem_trichotomy s t with hst | rfl | hts
  · exact (mem_irrefl t (hRs.2.2 t ht hst t hRt.2.1)).elim
  · rfl
  · exact (mem_irrefl s (hRt.2.2 s hs hts s hRs.2.1)).elim

namespace IsCompleteBooleanAlgebraOn

variable {B j m c z o : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
include h

theorem saturation_not_cardLE_antichain {H : V} (hH : IsBooleanAntichainOn H B m z) :
    ¬ booleanSaturation B m c z o ≤# H := by
  rintro ⟨f, hf, hi⟩
  have hSub := range_subset_of_mem_function hf
  have hAnti : IsBooleanAntichainOn (range f) B m z :=
    ⟨subset_trans hSub hH.1, fun hz ↦ hH.2.1 (hSub z hz),
     fun a ha b hb hab ↦ hH.2.2 a (hSub a ha) b (hSub b hb) hab⟩
  exact (h.saturated_iff_no_antichain (booleanSaturation_isCardinal B m c z o)
    (omega_subset_booleanSaturation B m c z o)).mp (booleanSaturation_spec B m c z o).1
    ⟨range f, hAnti, (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hf, hi, rfl⟩).symm⟩

theorem antichain_cardLT_saturation (hAC : HasChoice V) {H : V}
    (hH : IsBooleanAntichainOn H B m z) : H <# booleanSaturation B m c z o := by
  have hNo := h.saturation_not_cardLE_antichain hH
  have hCard := hAC.card_spec H
  have : IsOrdinal (card H) := hCard.1.1
  have : IsOrdinal (booleanSaturation B m c z o) := (booleanSaturation_isCardinal B m c z o).1
  refine ⟨?_, hNo⟩
  rcases IsOrdinal.subset_or_supset (card H) (booleanSaturation B m c z o) with hSub | hSub
  · exact hCard.2.ge.trans (cardLE_of_subset hSub)
  · exact (hNo ((cardLE_of_subset hSub).trans hCard.2.le)).elim

theorem intervalSaturation_subset {p : V} (hp : p ∈ B) (hpz : p ≠ z) :
    booleanIntervalSaturation B m c z p ⊆ booleanSaturation B m c z o :=
  booleanSaturation_subset_of_antichain_transfer (h.interval_isComplete hp hpz) h fun _ hH ↦
    (h.1.interval_antichain_iff hp hH.1).mp hH

theorem intervalSaturation_mono {p q : V} (hp : p ∈ B) (hpz : p ≠ z) (hq : q ∈ B) (hqz : q ≠ z)
    (hpq : ⟨p, q⟩ₖ ∈ booleanOrder B m c z) :
    booleanIntervalSaturation B m c z p ⊆ booleanIntervalSaturation B m c z q :=
  booleanSaturation_subset_of_antichain_transfer
    (h.interval_isComplete hp hpz) (h.interval_isComplete hq hqz) fun _ hH ↦
    (h.1.interval_antichain_iff hq (subset_trans hH.1 (h.1.interval_subset_of_le hp hq hpq))).mpr
      ((h.1.interval_antichain_iff hp hH.1).mp hH)

theorem intervalSaturation_one :
    booleanIntervalSaturation B m c z o = booleanSaturation B m c z o :=
  subset_antisymm (h.intervalSaturation_subset h.1.one_mem h.1.zero_ne_one.symm)
    (booleanSaturation_subset_of_antichain_transfer h
      (h.interval_isComplete h.1.one_mem h.1.zero_ne_one.symm) fun _ hH ↦
      (h.1.interval_antichain_iff h.1.one_mem (by simpa only [h.1.interval_one] using hH.1)).mpr hH)

/-- Saturation-stable elements are dense in `B \ {z}` already in `ZF`. -/
theorem exists_stable_below {p : V} (hp : p ∈ B) (hpz : p ≠ z) :
    ∃ a ∈ booleanInterval B m p, IsSaturationStableBooleanElement B m c z a := by
  let P : V → Prop := fun κ ↦
    ∃ a ∈ booleanInterval B m p, a ≠ z ∧ κ = booleanIntervalSaturation B m c z a
  have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; zdef
  obtain ⟨κ, hκ, hLeast⟩ := exists_minimal P hP
    ⟨⟨booleanIntervalSaturation B m c z p, (booleanIntervalSaturation_isCardinal B m c z p).1⟩,
      p, h.1.interval_top_mem hp, hpz, rfl⟩
  obtain ⟨a, ha, haz, he⟩ := hκ
  have haB := (mem_booleanInterval.mp ha).1
  have hap := ((h.1.mem_interval_iff_le hp).mp ha).2
  refine ⟨a, ha, haB, haz, fun q hq hqz ↦ ?_⟩
  have hqB := (mem_booleanInterval.mp hq).1
  have hqa := ((h.1.mem_interval_iff_le haB).mp hq).2
  refine subset_antisymm (h.intervalSaturation_mono hqB hqz haB haz hqa) ?_
  have hqp := h.1.interval_subset_of_le haB hp hap q hq
  simpa only [he] using Ordinal.le_def.mp
    (hLeast ⟨booleanIntervalSaturation B m c z q,
      (booleanIntervalSaturation_isCardinal B m c z q).1⟩ ⟨q, hqp, hqz, rfl⟩)

theorem exists_partition_stable (hAC : HasChoice V) :
    ∃ H : V, IsBooleanPartitionOf H B m c z o ∧
      ∀ p ∈ H, IsSaturationStableBooleanElement B m c z p := by
  obtain ⟨H, hH, hHE⟩ := h.1.exists_partition_subset_dense hAC
    (E := booleanStableElements B m c z)
    (fun _ hp ↦ (mem_booleanStableElements.mp hp).1)
    (fun hz ↦ (mem_booleanStableElements.mp hz).2.1 rfl) fun b hb hbz ↦ by
      obtain ⟨a, ha, hStable⟩ := h.exists_stable_below hb hbz
      exact ⟨a, mem_booleanStableElements.mpr hStable, ((h.1.mem_interval_iff_le hb).mp ha).2⟩
  exact ⟨H, hH, fun p hp ↦ mem_booleanStableElements.mp (hHE p hp)⟩

theorem omega_mem_saturation (hAC : HasChoice V) (hInf : ¬ IsFinite B) :
    (ω : V) ∈ booleanSaturation B m c z o := by
  obtain ⟨H, hH, he⟩ := h.1.exists_countably_infinite_antichain hAC hInf
  have : IsOrdinal (booleanSaturation B m c z o) := (booleanSaturation_isCardinal B m c z o).1
  rcases IsOrdinal.subset_iff.mp (omega_subset_booleanSaturation B m c z o) with hEq | hMem
  · exact (h.saturation_not_cardLE_antichain hH (hEq ▸ he.ge)).elim
  · exact hMem

theorem antichain_hits_cardLT (hAC : HasChoice V) {A p : V}
    (hA : IsBooleanAntichainOn A B m z) (hp : p ∈ B) (hpz : p ≠ z) :
    booleanAntichainHits A m z p <# booleanIntervalSaturation B m c z p := by
  obtain ⟨K, hK, hSub, he⟩ := h.1.antichain_hits_projection hA hp
  have hLT := (h.interval_isComplete hp hpz).antichain_cardLT_saturation hAC
    ((h.1.interval_antichain_iff hp hSub).mpr hK)
  exact ⟨he.le.trans hLT.1, fun hLE ↦ hLT.2 (hLE.trans he.le)⟩

theorem antichain_cardLE_of_partition_bound (hAC : HasChoice V) {A P ν : V}
    (hA : IsBooleanAntichainOn A B m z) (hP : IsBooleanPartitionOf P B m c z o)
    (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hPν : P ≤# ν)
    (hLocal : ∀ p ∈ P, booleanIntervalSaturation B m c z p ⊆ ν) : A ≤# ν := by
  let F : V → V := booleanAntichainHits A m z
  have hF : ℒₛₑₜ-function₁[V] F := Language.DefinableFunction₄.comp (F := booleanAntichainHits)
    (by zdef) (by zdef) (by zdef) (by zdef)
  let g := graphOfDefinable P (℘ A) F hF
  have hg : g ∈ (℘ A) ^ P := graphOfDefinable_mem_function hF fun _ _ ↦ mem_power_iff.mpr sep_subset
  have hv : ∀ p ∈ P, g ‘ p = F p := fun p hp ↦
    value_eq_of_kpair_mem hg
      (kpair_mem_graphOfDefinable_iff.mpr ⟨hp, mem_power_iff.mpr sep_subset, rfl⟩)
  have hUnion : ⋃ˢ range g = A := subset_antisymm
    (fun a ha ↦ by
      obtain ⟨D, hD, haD⟩ := mem_sUnion_iff.mp ha
      obtain ⟨p, hp, he⟩ := function_range_preimage hg hD
      exact (mem_booleanAntichainHits.mp ((he.symm.trans (hv p hp)) ▸ haD)).1)
    (fun a ha ↦ by
      obtain ⟨p, hp, hpa⟩ := h.1.partition_meets_nonzero hP (hA.1 a ha) fun he ↦ hA.2.1 (he ▸ ha)
      have haF : a ∈ F p := mem_booleanAntichainHits.mpr
        ⟨ha, by simpa only [h.1.meet_comm (hA.1 a ha) (hP.1.1 p hp)] using hpa⟩
      exact mem_sUnion_iff.mpr ⟨g ‘ p, value_mem_range hg hp, (hv p hp) ▸ haF⟩)
  rw [← hUnion]
  refine hAC.sUnion_cardLE_of_bound hν hων ((hAC.range_cardLE hg).trans hPν) fun D hD ↦ ?_
  obtain ⟨p, hp, he⟩ := function_range_preimage hg hD
  have hpz : p ≠ z := fun he' ↦ hP.1.2.1 (he' ▸ hp)
  have hLE := (h.antichain_hits_cardLT hAC hA (hP.1.1 p hp) hpz).1.trans
    (cardLE_of_subset (hLocal p hp))
  simpa only [← he, hv p hp, F] using hLE

theorem saturation_subset_hartogs_of_partition_bound (hAC : HasChoice V) {P ν : V}
    (hP : IsBooleanPartitionOf P B m c z o) (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν)
    (hPν : P ≤# ν) (hLocal : ∀ p ∈ P, booleanIntervalSaturation B m c z p ⊆ ν) :
    booleanSaturation B m c z o ⊆ hartogs ν := by
  have hHCard : IsCardinal (hartogs ν) := hartogs_isCardinal ν
  have hMem : ν ∈ hartogs ν := self_mem_hartogs_of_isOrdinal hν.1
  refine (booleanSaturation_spec B m c z o).2 _
    ((h.saturated_iff_no_antichain hHCard (subset_trans hων (hHCard.1.transitive _ hMem))).mpr
      fun ⟨A, hA, he⟩ ↦ hartogs_not_cardLE ν
        (he.ge.trans (h.antichain_cardLE_of_partition_bound hAC hA hP hν hων hPν hLocal)))

theorem interval_antichain_at_least {p μ : V} (hp : p ∈ B) (_hpz : p ≠ z)
    (hμ : IsCardinal μ) (hμs : μ ∈ booleanIntervalSaturation B m c z p)
    (hωs : (ω : V) ∈ booleanIntervalSaturation B m c z p) :
    ∃ A : V, IsBooleanAntichainOn A B m z ∧ A ⊆ booleanInterval B m p ∧ μ ≤# A := by
  have hInf : ∀ ν : V, IsCardinal ν → (ω : V) ⊆ ν →
      ν ∈ booleanIntervalSaturation B m c z p →
      ∃ A : V, IsBooleanAntichainOn A B m z ∧ A ⊆ booleanInterval B m p ∧ ν ≤# A :=
    fun _ hν hων hνs ↦ by
      obtain ⟨A, hA, he⟩ := partition_exists_below_booleanSaturation hν hων hνs
      exact ⟨A, (h.1.interval_antichain_iff hp hA.1.1).mp hA.1, hA.1.1, he.ge⟩
  have : IsOrdinal μ := hμ.1
  rcases IsOrdinal.subset_or_supset μ (ω : V) with hμω | hωμ
  · obtain ⟨A, hA, hSub, hLE⟩ := hInf ω isCardinal_ω (subset_refl _) hωs
    exact ⟨A, hA, hSub, (cardLE_of_subset hμω).trans hLE⟩
  · exact hInf μ hμ hωμ hμs

theorem stable_saturation_not_singular_limit (hAC : HasChoice V) {p : V}
    (hp : IsSaturationStableBooleanElement B m c z p)
    (hκ : IsLimitCardinal (booleanIntervalSaturation B m c z p)) :
    cofinality (booleanIntervalSaturation B m c z p) ∉ booleanIntervalSaturation B m c z p := by
  let κ := booleanIntervalSaturation B m c z p
  let δ := cofinality κ
  have hκLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  have hδ := cofinality_isCardinal hκLim
  have hωδ := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal hκLim)
  have : IsOrdinal κ := hκ.1.1
  have : IsOrdinal δ := hδ.1
  intro hδκ
  have hωκ : (ω : V) ∈ κ := by
    rcases IsOrdinal.subset_iff.mp hωδ with he | hm
    · rw [he]; exact hδκ
    · exact hκ.1.1.transitive _ hδκ _ hm
  obtain ⟨P, hP, hPe⟩ := partition_exists_below_booleanSaturation hδ hωδ hδκ
  have hPAnti : IsBooleanAntichainOn P B m z := (h.1.interval_antichain_iff hp.1 hP.1.1).mp hP.1
  obtain ⟨f, hf⟩ := hPe.symm.exists_bijective
  have hfB : f ∈ B ^ δ := mem_function_of_mem_function_of_subset hf.1 hPAnti.1
  have hRange : IsBooleanAntichainOn (range f) B m z := by simpa only [hf.2.2] using hPAnti
  have hfp : ∀ i ∈ δ, f ‘ i ∈ booleanInterval B m p := fun _ hi ↦
    hP.1.1 _ (hf.2.2 ▸ value_mem_range hf.1 hi)
  have hfNz : ∀ i ∈ δ, f ‘ i ≠ z := fun _ hi he ↦
    hPAnti.2.1 (he ▸ (hf.2.2 ▸ value_mem_range hf.1 hi))
  obtain ⟨F, hF, _, hFκ, _, hSup⟩ := hκ.exists_cofinal_cardinal_family
  obtain ⟨A, hA, hBound, hOrigin⟩ := h.1.exists_antichain_refinement hAC hfB hf.2.1 hRange
    (F := F) fun i hi ↦ by
      have he := hp.2.2 _ (hfp i hi) (hfNz i hi)
      exact h.interval_antichain_at_least (mem_booleanInterval.mp (hfp i hi)).1 (hfNz i hi)
        (hF.2.2 i hi) (he ▸ hFκ i hi) (he ▸ hωκ)
  have hAI : A ⊆ booleanInterval B m p := fun a ha ↦ by
    obtain ⟨i, hi, hai⟩ := hOrigin a ha
    have hParent := (h.1.mem_interval_iff_le hp.1).mp (hfp i hi)
    exact h.1.interval_subset_of_le hParent.1 hp.1 hParent.2 a hai
  have hLE : κ ≤# A := by simpa only [hSup] using hAC.cardinalFamilySup_cardLE hF hBound
  exact (h.interval_isComplete hp.1 hp.2.1).saturation_not_cardLE_antichain
    ((h.1.interval_antichain_iff hp.1 hAI).mpr hA) hLE

theorem stable_saturation_regular (hAC : HasChoice V) {p : V}
    (hp : IsSaturationStableBooleanElement B m c z p) :
    IsRegular (booleanIntervalSaturation B m c z p) := by
  let κ := booleanIntervalSaturation B m c z p
  have hκ := booleanIntervalSaturation_isCardinal B m c z p
  have hωκ := omega_subset_booleanIntervalSaturation B m c z p
  by_cases hLimit : IsLimitCardinal κ
  · have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
    have : IsOrdinal κ := hκ.1
    have : IsOrdinal (cofinality κ) := (cofinality_isCardinal hLim).1
    rcases IsOrdinal.subset_iff.mp (cofinality_subset hLim) with he | hm
    · exact he
    · exact (h.stable_saturation_not_singular_limit hAC hp hLimit hm).elim
  · exact hAC.regular_of_not_limitCardinal hκ hωκ hLimit

theorem local_saturations_not_cofinal (hAC : HasChoice V) {P L : V}
    (hP : IsBooleanAntichainOn P B m z)
    (hL : L ∈ (booleanSaturation B m c z o) ^ P)
    (hLv : ∀ p ∈ P, L ‘ p = booleanIntervalSaturation B m c z p) :
    ¬ IsCofinal (range L) (booleanSaturation B m c z o) := by
  let κ := booleanSaturation B m c z o
  let S := range L
  have hκ := booleanSaturation_isCardinal B m c z o
  intro hCof
  obtain ⟨n, hn, hni, hNext⟩ := cofinal_successor_shift hκ.1 hCof
  have hSCard : ∀ s ∈ S, IsCardinal s := fun _ hs ↦ by
    obtain ⟨p, hp, he⟩ := function_range_preimage hL hs
    rw [← he, hLv p hp]; exact booleanIntervalSaturation_isCardinal B m c z p
  have hSOmega : ∀ s ∈ S, (ω : V) ⊆ s := fun _ hs ↦ by
    obtain ⟨p, hp, he⟩ := function_range_preimage hL hs
    rw [← he, hLv p hp]; exact omega_subset_booleanIntervalSaturation B m c z p
  let C : V → V := fun s ↦ sep P (fun p ↦ L ‘ p = n ‘ s) (by zdef)
  have hC : ℒₛₑₜ-function₁[V] C := by
    have hd : ℒₛₑₜ-relation[V] (fun A s : V ↦ ∀ p, p ∈ A ↔ p ∈ P ∧ L ‘ p = n ‘ s) := by zdef
    refine hd.of_iff fun v ↦ ?_
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  obtain ⟨c₀, _, hc₀⟩ := hAC.exists_power_choiceFunction P
  let G : V → V := fun s ↦ c₀ ‘ (C s)
  have hGood : ∀ s ∈ S, G s ∈ P ∧ L ‘ (G s) = n ‘ s := fun s hs ↦ by
    have hns : n ‘ s ∈ S := range_subset_of_mem_function hn _ (value_mem_range hn hs)
    obtain ⟨p, hp, he⟩ := function_range_preimage hL hns
    exact mem_sep_iff.mp (hc₀ (C s) sep_subset ⟨p, mem_sep_iff.mpr ⟨hp, he⟩⟩)
  have hGdef : ℒₛₑₜ-function₁[V] G := by dsimp [G]; zdef
  let g := graphOfDefinable S P G hGdef
  have hg : g ∈ P ^ S := graphOfDefinable_mem_function hGdef fun s hs ↦ (hGood s hs).1
  have hgv : ∀ s ∈ S, g ‘ s = G s := fun s hs ↦
    value_eq_of_kpair_mem hg (kpair_mem_graphOfDefinable_iff.mpr ⟨hs, (hGood s hs).1, rfl⟩)
  have hgn : ∀ s ∈ S, booleanIntervalSaturation B m c z (g ‘ s) = n ‘ s := fun s hs ↦ by
    rw [hgv s hs, ← hLv _ (hGood s hs).1]; exact (hGood s hs).2
  have hgi : Injective g := fun s t _ hsp htp ↦ by
    have hs := (mem_of_mem_functions hg hsp).1
    have ht := (mem_of_mem_functions hg htp).1
    refine function_injective_value hn hni hs ht ?_
    rw [← hgn s hs, ← hgn t ht, value_eq_of_kpair_mem hg hsp, value_eq_of_kpair_mem hg htp]
  have hgP := range_subset_of_mem_function hg
  have hAnti : IsBooleanAntichainOn (range g) B m z :=
    ⟨subset_trans hgP hP.1, fun hz ↦ hP.2.1 (hgP z hz),
     fun a ha b hb hab ↦ hP.2.2 a (hgP a ha) b (hgP b hb) hab⟩
  obtain ⟨A, hA, hBound, _⟩ := h.1.exists_antichain_refinement hAC
    (mem_function_of_mem_function_of_subset hg hP.1) hgi hAnti (F := identity S) fun s hs ↦ by
      have hp := hgP _ (value_mem_range hg hs)
      have hpz : g ‘ s ≠ z := fun he ↦ hP.2.1 (he ▸ hp)
      have hωNext : (ω : V) ∈ n ‘ s := ordinal_subset_mem_trans IsOrdinal.ω (hSCard s hs).1
        (hSCard _ (range_subset_of_mem_function hn _ (value_mem_range hn hs))).1
        (hSOmega s hs) (hNext s hs)
      have hId : (identity S) ‘ s = s :=
        value_eq_of_kpair_mem (identity_mem_function S) (kpair_mem_identity_iff.mpr ⟨hs, rfl⟩)
      rw [hId]
      exact h.interval_antichain_at_least (hP.1 _ hp) hpz (hSCard s hs)
        ((hgn s hs) ▸ hNext s hs) ((hgn s hs) ▸ hωNext)
  have hCardA := hAC.card_spec A
  have hSub : κ ⊆ card A := by
    change booleanSaturation B m c z o ⊆ card A
    rw [← hCof.2]
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_sUnion_iff.mp hx
    have hId : (identity S) ‘ s = s :=
      value_eq_of_kpair_mem (identity_mem_function S) (kpair_mem_identity_iff.mpr ⟨hs, rfl⟩)
    have hLE : s ≤# A := by simpa only [hId] using hBound s hs
    exact (cardLE_iff_subset_of_isCardinal (hSCard s hs) hCardA.1).mp (hLE.trans hCardA.2.ge) x hxs
  exact h.saturation_not_cardLE_antichain hA ((cardLE_of_subset hSub).trans hCardA.2.le)

/-- **Erdős–Tarski theorem**: the saturation of every infinite complete Boolean algebra is a
regular cardinal (under `HasChoice`). -/
theorem saturation_isRegular (hAC : HasChoice V) (hInf : ¬ IsFinite B) :
    IsRegular (booleanSaturation B m c z o) := by
  let κ := booleanSaturation B m c z o
  have hκ := booleanSaturation_isCardinal B m c z o
  have hωκ := omega_subset_booleanSaturation B m c z o
  have hωMem := h.omega_mem_saturation hAC hInf
  have : IsOrdinal κ := hκ.1
  by_contra hNot
  have hLimit : IsLimitCardinal κ := by
    by_contra hn; exact hNot (hAC.regular_of_not_limitCardinal hκ hωκ hn)
  obtain ⟨P, hP, hStable⟩ := h.exists_partition_stable hAC
  have hPCard := hAC.card_spec P
  have hPBound := h.antichain_cardLT_saturation hAC hP.1
  have hPκ : card P ∈ κ := (cardLT_iff_mem_of_isCardinal hPCard.1 hκ).mp
    ⟨hPCard.2.le.trans hPBound.1, fun he ↦ hPBound.2 (he.trans hPCard.2.le)⟩
  have hLocal : ∀ p ∈ P, booleanIntervalSaturation B m c z p ∈ κ := fun p hp ↦ by
    have hs := hStable p hp
    have : IsOrdinal (booleanIntervalSaturation B m c z p) :=
      (booleanIntervalSaturation_isCardinal B m c z p).1
    rcases IsOrdinal.subset_iff.mp (h.intervalSaturation_subset hs.1 hs.2.1) with he | hm
    · exact (hNot (he ▸ h.stable_saturation_regular hAC hs)).elim
    · exact hm
  let L := graphOfDefinable P κ (booleanIntervalSaturation B m c z) inferInstance
  have hL : L ∈ κ ^ P := graphOfDefinable_mem_function inferInstance hLocal
  have hLv : ∀ p ∈ P, L ‘ p = booleanIntervalSaturation B m c z p := fun p hp ↦
    value_eq_of_kpair_mem hL (kpair_mem_graphOfDefinable_iff.mpr ⟨hp, hLocal p hp, rfl⟩)
  refine h.local_saturations_not_cofinal hAC hP.1 hL hLv ⟨range_subset_of_mem_function hL,
    subset_antisymm (fun a ha ↦ ?_) (fun a ha ↦ ?_)⟩
  · obtain ⟨s, hs, has⟩ := mem_sUnion_iff.mp ha
    exact hκ.1.transitive _ (range_subset_of_mem_function hL s hs) _ has
  · have hUpper : ∀ x ∈ κ, ∀ y ∈ κ, ∃ d ∈ κ, x ⊆ d ∧ y ⊆ d := fun x hx y hy ↦ by
      have : IsOrdinal x := hκ.1.of_mem hx
      have : IsOrdinal y := hκ.1.of_mem hy
      rcases IsOrdinal.subset_or_supset x y with hxy | hyx
      · exact ⟨y, hy, hxy, subset_refl y⟩
      · exact ⟨x, hx, subset_refl x, hyx⟩
    obtain ⟨d, hd, had, hPd⟩ := hUpper a ha (card P) hPκ
    obtain ⟨e, he, hde, hωe⟩ := hUpper d hd ω hωMem
    let ν := hartogs e
    have hνκ : ν ∈ κ := hLimit.hartogs_mem he
    have hν : IsCardinal ν := hartogs_isCardinal e
    have heν : e ∈ ν := self_mem_hartogs_of_isOrdinal (hκ.1.of_mem he)
    have heSub : e ⊆ ν := hν.1.transitive _ heν
    have hων : (ω : V) ⊆ ν := subset_trans hωe heSub
    have hPν : P ≤# ν :=
      hPCard.2.ge.trans (cardLE_of_subset (subset_trans hPd (subset_trans hde heSub)))
    have hUnbounded : ∃ p ∈ P, ν ∈ booleanIntervalSaturation B m c z p := by
      by_contra hn
      have hBounds : ∀ p ∈ P, booleanIntervalSaturation B m c z p ⊆ ν := fun p hp ↦ by
        have : IsOrdinal (booleanIntervalSaturation B m c z p) :=
          (booleanIntervalSaturation_isCardinal B m c z p).1
        have : IsOrdinal ν := hν.1
        rcases IsOrdinal.mem_trichotomy (booleanIntervalSaturation B m c z p) ν with hm | heq | hm
        · exact hν.1.transitive _ hm
        · rw [heq]
        · exact (hn ⟨p, hp, hm⟩).elim
      have hSatBound := h.saturation_subset_hartogs_of_partition_bound hAC hP hν hων hPν hBounds
      exact mem_irrefl (hartogs ν) (hSatBound _ (hLimit.hartogs_mem hνκ))
    obtain ⟨p, hp, hνp⟩ := hUnbounded
    have hap : a ∈ booleanIntervalSaturation B m c z p := ordinal_subset_mem_trans
      (hκ.1.of_mem ha) hν.1 (booleanIntervalSaturation_isCardinal B m c z p).1
      (subset_trans had (subset_trans hde heSub)) hνp
    exact mem_sUnion_iff.mpr ⟨L ‘ p, value_mem_range hL hp, (hLv p hp) ▸ hap⟩

theorem saturation_regular_and_uncountable (hAC : HasChoice V) (hInf : ¬ IsFinite B) :
    IsRegular (booleanSaturation B m c z o) ∧ (ω : V) ∈ booleanSaturation B m c z o :=
  ⟨h.saturation_isRegular hAC hInf, h.omega_mem_saturation hAC hInf⟩

end IsCompleteBooleanAlgebraOn

end SaturationZF

end FFL.FirstOrder.SetTheory
