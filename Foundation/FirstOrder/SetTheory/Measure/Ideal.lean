module

public import Foundation.FirstOrder.SetTheory.Measure.Measurable
public import Foundation.FirstOrder.SetTheory.Cardinal.Choice

/-!
# Countably Saturated Ideals and Ulam's Matrix

This file develops the ideal-theoretic counterpart of real-valued measurable
cardinals: pushforwards of ideals, the countable chain condition
(`HasCountableDisjointPositiveSets`), least cardinals carrying a singleton-null
$\sigma$-complete ccc ideal, regularity of carriers of $\kappa$-complete
ideals, ideal atoms and conull ultrafilters (yielding measurability when an
atom exists), and Ulam's matrix obstruction showing that no successor cardinal
$\kappa^+$ carries a $\kappa^+$-complete ccc ideal containing all singletons.

## References

- [Jec03] Thomas Jech, *Set Theory*, Chapter 10 (Measurable Cardinals and
  Real-Valued Measurable Cardinals).
-/

@[expose] public section
namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

attribute [local aesop 5 (rule_sets := [Definability]) safe] Language.DefinableFunction₄.comp
attribute [local aesop 6 (rule_sets := [Definability]) safe] Language.DefinableRel₅.comp

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Ideal pushforward and the countable chain condition -/

/-- The countable chain condition for literally disjoint positive subsets of `X`. -/
def HasCountableDisjointPositiveSets (I X : V) : Prop :=
  ∀ H, H ⊆ ℘ X → (∀ A ∈ H, A ∉ I) →
    (∀ A ∈ H, ∀ B ∈ H, A ≠ B → A ∩ B = ∅) → H ≤# (ω : V)

instance HasCountableDisjointPositiveSets.definable :
    ℒₛₑₜ-relation[V] HasCountableDisjointPositiveSets := by
  unfold HasCountableDisjointPositiveSets
  zdef

/-- Inverse-image transport of an ideal, restricted to a possibly smaller source `A`. -/
noncomputable def idealPushforward (I f A Y : V) : V := filterPushforward I f A Y

@[simp] theorem mem_idealPushforward {I f A Y C : V} :
    C ∈ idealPushforward I f A Y ↔ C ⊆ Y ∧ filterPreimage f A C ∈ I := mem_filterPushforward

instance idealPushforward.definable : ℒₛₑₜ-function₄[V] idealPushforward :=
  filterPushforward.definable

theorem IsIdealOn.pushforward {I X A Y f : V} (hI : IsIdealOn I X)
    (_hA : A ⊆ X) (hpos : A ∉ I) (hf : f ∈ Y ^ A) :
    IsIdealOn (idealPushforward I f A Y) Y := by
  have hempty : filterPreimage f A (∅ : V) = ∅ := by ext x; simp
  have htop : filterPreimage f A Y = A := by
    ext x
    simp only [mem_filterPreimage]
    exact ⟨And.left, fun hx ↦ ⟨hx, range_subset_of_mem_function hf _ (value_mem_range hf hx)⟩⟩
  constructor
  · intro C hC; exact (mem_idealPushforward.mp hC).1
  · exact mem_idealPushforward.mpr ⟨empty_subset _, hempty.symm ▸ hI.empty_mem⟩
  · intro hh; exact hpos (htop ▸ (mem_idealPushforward.mp hh).2)
  · intro C hC D hD
    obtain ⟨hCY, hCI⟩ := mem_idealPushforward.mp hC
    obtain ⟨hDY, hDI⟩ := mem_idealPushforward.mp hD
    have he : filterPreimage f A (C ∪ D) = filterPreimage f A C ∪ filterPreimage f A D := by
      ext x; simp only [mem_filterPreimage, mem_union_iff]; tauto
    exact mem_idealPushforward.mpr ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hCY x) (hDY x),
      he.symm ▸ hI.union_mem _ hCI _ hDI⟩
  · intro C hC D hDC
    obtain ⟨hCY, hCI⟩ := mem_idealPushforward.mp hC
    refine mem_idealPushforward.mpr ⟨subset_trans hDC hCY, hI.downward _ hCI _ ?_⟩
    intro x hx
    obtain ⟨hxA, hxf⟩ := mem_filterPreimage.mp hx
    exact mem_filterPreimage.mpr ⟨hxA, hDC _ hxf⟩

theorem IsSigmaCompleteIdealOn.pushforward {I X A Y f : V}
    (hI : IsSigmaCompleteIdealOn I X) (hA : A ⊆ X) (hpos : A ∉ I) (hf : f ∈ Y ^ A) :
    IsSigmaCompleteIdealOn (idealPushforward I f A Y) Y := by
  refine ⟨hI.1.pushforward hA hpos hf, ?_⟩
  intro H hH hsmall
  have hgDef : ℒₛₑₜ-function₁[V] (fun C ↦ filterPreimage f A C) := by zdef
  have hgMap : ∀ C ∈ H, filterPreimage f A C ∈ I := fun C hC ↦
    (mem_idealPushforward.mp (hH C hC)).2
  let g := graphOfDefinable H I (fun C ↦ filterPreimage f A C) hgDef
  have hg : g ∈ I ^ H := graphOfDefinable_mem_function hgDef hgMap
  have hv (C : V) (hC : C ∈ H) : g ‘ C = filterPreimage f A C :=
    value_graphOfDefinable hgDef hgMap hC
  have he : filterPreimage f A (⋃ˢ H) = ⋃ˢ (range g) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxA, hxu⟩ := mem_filterPreimage.mp hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxu
      refine mem_sUnion_iff.mpr ⟨g ‘ C, value_mem_range hg hC, ?_⟩
      rw [hv C hC]
      exact mem_filterPreimage.mpr ⟨hxA, hxC⟩
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
      have hC := (mem_of_mem_functions hg hCD).1
      rw [← value_eq_of_kpair_mem hg hCD, hv C hC] at hxD
      obtain ⟨hxA, hxC⟩ := mem_filterPreimage.mp hxD
      exact mem_filterPreimage.mpr ⟨hxA, mem_sUnion_iff.mpr ⟨C, hC, hxC⟩⟩
  refine mem_idealPushforward.mpr ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨C, hC, hyC⟩ := mem_sUnion_iff.mp hy
    exact (mem_idealPushforward.mp (hH C hC)).1 y hyC
  · rw [he]
    exact hI.2 (range g) (range_subset_of_mem_function hg)
      (range_cardLE_omega_of_mem_function_of_cardLE_omega hg hsmall)

theorem HasCountableDisjointPositiveSets.pushforward {I X A Y f : V}
    (hcc : HasCountableDisjointPositiveSets I X) (hI : IsIdealOn I X)
    (hA : A ⊆ X) : HasCountableDisjointPositiveSets (idealPushforward I f A Y) Y := by
  intro H hHY hpos hdisj
  have hpre (C : V) : filterPreimage f A C ⊆ X :=
    fun x hx ↦ hA x (mem_filterPreimage.mp hx).1
  have hgDef : ℒₛₑₜ-function₁[V] (fun C ↦ filterPreimage f A C) := by zdef
  have hgMap : ∀ C ∈ H, filterPreimage f A C ∈ ℘ X := fun C _ ↦ mem_power_iff.mpr (hpre C)
  let g := graphOfDefinable H (℘ X) (fun C ↦ filterPreimage f A C) hgDef
  have hg : g ∈ (℘ X) ^ H := graphOfDefinable_mem_function hgDef hgMap
  have hgraph (C E : V) (hC : C ∈ H) : ⟨C, E⟩ₖ ∈ g ↔ E = filterPreimage f A C := by
    simp only [g, kpair_mem_graphOfDefinable_iff, hC, true_and]
    exact ⟨And.right, fun h ↦ ⟨h ▸ hgMap C hC, h⟩⟩
  have hnull (C : V) (hC : C ∈ H) : filterPreimage f A C ∉ I :=
    fun hh ↦ hpos C hC (mem_idealPushforward.mpr ⟨mem_power_iff.mp (hHY C hC), hh⟩)
  have hdp {C D : V} (hC : C ∈ H) (hD : D ∈ H) (hne : C ≠ D) :
      filterPreimage f A C ∩ filterPreimage f A D = ∅ := by
    ext x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨hxC, hxD⟩ := mem_inter_iff.mp hx
    have hh := mem_inter_iff.mpr ⟨(mem_filterPreimage.mp hxC).2, (mem_filterPreimage.mp hxD).2⟩
    exact not_mem_empty ((hdisj C hC D hD hne) ▸ hh)
  have hinj : Injective g := by
    intro C D E hCE hDE
    have hC := (mem_of_mem_functions hg hCE).1
    have hD := (mem_of_mem_functions hg hDE).1
    by_contra hne
    have he := ((hgraph C E hC).mp hCE).symm.trans ((hgraph D E hD).mp hDE)
    have hem : filterPreimage f A C = ∅ := by
      have hh := hdp hC hD hne
      rw [← he] at hh
      simpa using hh
    exact hnull C hC (hem.symm ▸ hI.empty_mem)
  have hr := hcc (range g) (range_subset_of_mem_function hg) (by
      intro E hE
      obtain ⟨C, hCE⟩ := mem_range_iff.mp hE
      have hC := (mem_of_mem_functions hg hCE).1
      rw [(hgraph C E hC).mp hCE]
      exact hnull C hC) (by
      intro E hE F hF hEF
      obtain ⟨C, hCE⟩ := mem_range_iff.mp hE
      obtain ⟨D, hDF⟩ := mem_range_iff.mp hF
      have hC := (mem_of_mem_functions hg hCE).1
      have hD := (mem_of_mem_functions hg hDF).1
      have hCEq := (hgraph C E hC).mp hCE
      have hDEq := (hgraph D F hD).mp hDF
      rw [hCEq, hDEq]
      exact hdp hC hD fun he ↦
        hEF (hCEq.trans ((congrArg (filterPreimage f A) he).trans hDEq.symm)))
  exact (show H ≤# range g from ⟨g, mem_function_range_of_mem_function hg, hinj⟩).trans hr

/-! ### Least cardinal carrying a ccc `σ`-complete ideal -/

def HasSingletonCountableChainSigmaIdeal (X : V) : Prop :=
  ∃ I, IsSigmaCompleteIdealOn I X ∧ (∀ x ∈ X, ({x} : V) ∈ I) ∧
    HasCountableDisjointPositiveSets I X

def IsLeastCountableChainIdealCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ HasSingletonCountableChainSigmaIdeal κ ∧
    ∀ ν ∈ κ, IsCardinal ν → ¬ HasSingletonCountableChainSigmaIdeal ν

instance HasSingletonCountableChainSigmaIdeal.definable :
    ℒₛₑₜ-predicate[V] HasSingletonCountableChainSigmaIdeal := by
  unfold HasSingletonCountableChainSigmaIdeal
  zdef

instance IsLeastCountableChainIdealCardinal.definable :
    ℒₛₑₜ-predicate[V] IsLeastCountableChainIdealCardinal := by
  unfold IsLeastCountableChainIdealCardinal
  zdef

/-- Failure of `κ`-completeness transports a ccc `σ`-complete ideal to a smaller cardinal. -/
theorem IsSigmaCompleteIdealOn.smaller_countableChain_of_failure {I κ H : V}
    (hI : IsSigmaCompleteIdealOn I κ) (hκ : IsCardinal κ)
    (hcc : HasCountableDisjointPositiveSets I κ)
    (hH : H ⊆ I) (hsmall : H <# κ) (hpos : ⋃ˢ H ∉ I) :
    ∃ ν ∈ κ, IsCardinal ν ∧ HasSingletonCountableChainSigmaIdeal ν := by
  obtain ⟨ν, hνκ, hν, e, he⟩ := exists_smaller_cardinal_enumeration hκ hsmall
  obtain ⟨f, hf, hfib⟩ := exists_first_cover_index hν.1 he.mem_function
  rw [he.range_eq] at hf hfib
  have hA : ⋃ˢ H ⊆ κ := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact hI.1.subset_space C (hH C hC) x hxC
  refine ⟨ν, hνκ, hν, idealPushforward I f (⋃ˢ H) ν,
    hI.pushforward hA hpos hf, ?_, hcc.pushforward hI.1 hA⟩
  intro i hi
  have hei : e ‘ i ∈ H :=
    range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)
  exact mem_idealPushforward.mpr ⟨fun j hj ↦ (mem_singleton_iff.mp hj) ▸ hi,
    hI.1.downward _ (hH _ hei) _ (hfib i hi)⟩

theorem IsLeastCountableChainIdealCardinal.cardinalComplete {κ I : V}
    (h : IsLeastCountableChainIdealCardinal κ) (hI : IsSigmaCompleteIdealOn I κ)
    (hcc : HasCountableDisjointPositiveSets I κ) : IsCardinalCompleteIdealOn I κ κ := by
  refine ⟨hI.1, ?_⟩
  intro H hH hsmall
  by_contra hpos
  obtain ⟨ν, hνκ, hν, hJ⟩ := hI.smaller_countableChain_of_failure h.1 hcc hH hsmall hpos
  exact h.2.2 ν hνκ hν hJ

/-! ### Descending chains, small sets, and regularity of carriers -/

/-- Positive disjoint values are distinct, so the chain condition bounds the index set. -/
theorem HasCountableDisjointPositiveSets.countable_indices {I X g D : V}
    (hcc : HasCountableDisjointPositiveSets I X) (hI : IsIdealOn I X)
    (hg : g ∈ (℘ X) ^ D) (hp : ∀ i ∈ D, g ‘ i ∉ I)
    (hd : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅) : D ≤# (ω : V) := by
  have hc : range g ≤# (ω : V) := by
    apply hcc (range g) (range_subset_of_mem_function hg)
    · intro A hA
      obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
      exact (value_eq_of_kpair_mem hg hiA) ▸ hp i (mem_of_mem_functions hg hiA).1
    · intro A hA B hB hne
      obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
      obtain ⟨j, hjB⟩ := mem_range_iff.mp hB
      have hi := (mem_of_mem_functions hg hiA).1
      have hj := (mem_of_mem_functions hg hjB).1
      have hi' := value_eq_of_kpair_mem hg hiA
      have hj' := value_eq_of_kpair_mem hg hjB
      have hij : i ≠ j := fun he ↦ hne (hi'.symm.trans (he ▸ hj'))
      simpa only [hi', hj'] using hd i hi j hj hij
  apply (show D ≤# range g from ⟨g, mem_function_range_of_mem_function hg, ?_⟩).trans hc
  intro i j A hiA hjA
  have hi := (mem_of_mem_functions hg hiA).1
  have hj := (mem_of_mem_functions hg hjA).1
  by_contra hij
  have hEq := (value_eq_of_kpair_mem hg hiA).trans (value_eq_of_kpair_mem hg hjA).symm
  have hem := hd i hi j hj hij
  rw [← hEq] at hem
  have hz : g ‘ i = ∅ := by simpa using hem
  exact hp i hi (hz.symm ▸ hI.empty_mem)

/-- A decreasing limit-length sequence losing positive mass at every successor step has countable
length (without choice). -/
theorem HasCountableDisjointPositiveSets.decreasing_length_countable {I X f θ : V}
    (hcc : HasCountableDisjointPositiveSets I X) (hI : IsIdealOn I X)
    (hθ : IsLimitOrdinal θ) (hf : f ∈ (℘ X) ^ θ)
    (hdec : ∀ i ∈ θ, ∀ j ∈ θ, i ⊆ j → f ‘ j ⊆ f ‘ i)
    (hpos : ∀ i ∈ θ, (f ‘ i) \ (f ‘ (succ i)) ∉ I) : θ ≤# (ω : V) := by
  have hgDef : ℒₛₑₜ-function₁[V] (fun i ↦ (f ‘ i) \ (f ‘ (succ i))) := by zdef
  have hgMap : ∀ i ∈ θ, (f ‘ i) \ (f ‘ (succ i)) ∈ ℘ X := fun i hi ↦
    mem_power_iff.mpr fun x hx ↦ mem_power_iff.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hi)) x (mem_sdiff_iff.mp hx).1
  let g := graphOfDefinable θ (℘ X) (fun i ↦ (f ‘ i) \ (f ‘ (succ i))) hgDef
  have hg : g ∈ (℘ X) ^ θ := graphOfDefinable_mem_function hgDef hgMap
  have hv (i : V) (hi : i ∈ θ) : g ‘ i = (f ‘ i) \ (f ‘ (succ i)) :=
    value_graphOfDefinable hgDef hgMap hi
  apply hcc.countable_indices hI hg (fun i hi ↦ (hv i hi).symm ▸ hpos i hi)
  intro i hi j hj hij
  have hsep (a : V) (ha : a ∈ θ) (b : V) (hb : b ∈ θ) (hab : a ∈ b) :
      ∀ x, x ∈ g ‘ a → x ∈ g ‘ b → False := by
    intro x hxa hxb
    rw [hv a ha] at hxa
    rw [hv b hb] at hxb
    have hsub : succ a ⊆ b := fun z hz ↦ by
      rcases mem_succ_iff.mp hz with rfl | hz
      · exact hab
      · exact (hθ.1.of_mem hb).transitive _ hab _ hz
    exact (mem_sdiff_iff.mp hxa).2
      (hdec (succ a) (hθ.succ_mem ha) b hb hsub x (mem_sdiff_iff.mp hxb).1)
  ext x
  simp only [not_mem_empty, iff_false]
  intro hx
  obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
  have : IsOrdinal i := hθ.1.of_mem hi
  have : IsOrdinal j := hθ.1.of_mem hj
  rcases IsOrdinal.mem_trichotomy i j with hlt | heq | hgt
  · exact hsep i hi j hj hlt x hxi hxj
  · exact hij heq
  · exact hsep j hj i hi hgt x hxj hxi

theorem IsCardinalCompleteIdealOn.union_range_mem {I X κ D f : V}
    (h : IsCardinalCompleteIdealOn I X κ) (hAC : HasChoice V)
    (hf : f ∈ I ^ D) (hD : D <# κ) : ⋃ˢ (range f) ∈ I := by
  have hr := hAC.range_cardLE hf
  exact h.2 _ (range_subset_of_mem_function hf)
    ⟨hr.trans hD.1, fun hh ↦ hD.2 (hh.trans hr)⟩

theorem IsCardinalCompleteIdealOn.small_set_mem {I X κ A : V}
    (h : IsCardinalCompleteIdealOn I X κ) (hAC : HasChoice V)
    (hs : ∀ x ∈ X, ({x} : V) ∈ I) (hA : A ⊆ X) (hsmall : A <# κ) : A ∈ I := by
  have hfDef : ℒₛₑₜ-function₁[V] (fun x : V ↦ ({x} : V)) := by zdef
  have hfMap : ∀ x ∈ A, ({x} : V) ∈ I := fun x hx ↦ hs x (hA x hx)
  let f := graphOfDefinable A I (fun x : V ↦ ({x} : V)) hfDef
  have hf : f ∈ I ^ A := graphOfDefinable_mem_function hfDef hfMap
  have hu : ⋃ˢ (range f) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
      obtain ⟨y, hyB⟩ := mem_range_iff.mp hB
      have hy := (mem_of_mem_functions hf hyB).1
      have he : B = {y} := (value_eq_of_kpair_mem hf hyB).symm.trans
        (value_graphOfDefinable hfDef hfMap hy)
      exact (mem_singleton_iff.mp (he ▸ hxB)).symm ▸ hy
    · intro hx
      have hp : ⟨x, {x}⟩ₖ ∈ f := kpair_mem_graphOfDefinable_iff.mpr ⟨hx, hfMap x hx, rfl⟩
      exact mem_sUnion_iff.mpr ⟨{x}, mem_range_of_kpair_mem hp, mem_singleton_iff.mpr rfl⟩
  exact hu ▸ h.union_range_mem hAC hf hsmall

/-- A proper `κ`-complete ideal containing all singletons forces an infinite cardinal carrier `κ`
to be regular. -/
theorem IsCardinalCompleteIdealOn.carrier_isRegular {I κ : V}
    (h : IsCardinalCompleteIdealOn I κ κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ⊆ κ) (hs : ∀ x ∈ κ, ({x} : V) ∈ I)
    (hAC : HasChoice V) : IsRegular κ := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  have hc := cofinality_isCardinal hl
  by_contra hn
  have hcκ : cofinality κ ∈ κ := by
    have : IsOrdinal κ := hκ.1
    have : IsOrdinal (cofinality κ) := hc.1
    rcases IsOrdinal.subset_iff.mp (cofinality_subset hl) with he | hm
    · exact (hn he).elim
    · exact hm
  have hcle := cardLE_of_subset (hκ.1.transitive _ hcκ)
  have hsmall : cofinality κ <# κ := ⟨hcle, fun hh ↦ hκ.2 _ hcκ ⟨hcle, hh⟩⟩
  have hinit : κ ⊆ I := by
    intro α hα
    have hsub := hκ.1.transitive _ hα
    have hle := cardLE_of_subset hsub
    exact h.small_set_mem hAC hs hsub ⟨hle, fun hh ↦ hκ.2 α hα ⟨hle, hh⟩⟩
  obtain ⟨c, hcf⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal hl)
  have hf : c ∈ I ^ (cofinality κ) :=
    mem_function_of_mem_function_of_subset hcf.1.1 hinit
  have hu := h.union_range_mem hAC hf hsmall
  exact h.1.space_not_mem (hcf.2.2 ▸ hu)

/-! ### Ideal atoms, atomless ideals, and conull ultrafilters -/

/-- Restriction keeps exactly the old null sets contained in the new carrier. -/
noncomputable def idealRestriction (I A : V) : V := I ∩ ℘ A

@[simp] theorem mem_idealRestriction {I A B : V} :
    B ∈ idealRestriction I A ↔ B ∈ I ∧ B ⊆ A := by
  simp only [idealRestriction, mem_inter_iff, mem_power_iff]

instance idealRestriction.definable : ℒₛₑₜ-function₂[V] idealRestriction := by
  unfold idealRestriction; zdef

def IsPrimeIdealOn (I X : V) : Prop :=
  IsIdealOn I X ∧ ∀ B, B ⊆ X → B ∈ I ∨ X \ B ∈ I

/-- An ideal atom is positive and cannot split into two positive pieces. -/
def IsIdealAtom (I X A : V) : Prop :=
  A ⊆ X ∧ A ∉ I ∧ ∀ B, B ⊆ A → B ∈ I ∨ A \ B ∈ I

def IsAtomlessIdealOn (I X : V) : Prop :=
  IsIdealOn I X ∧ ∀ A, A ⊆ X → ¬ IsIdealAtom I X A

instance IsPrimeIdealOn.definable : ℒₛₑₜ-relation[V] IsPrimeIdealOn := by
  unfold IsPrimeIdealOn; zdef

instance IsIdealAtom.definable : ℒₛₑₜ-relation₃[V] IsIdealAtom := by
  unfold IsIdealAtom; zdef

instance IsAtomlessIdealOn.definable : ℒₛₑₜ-relation[V] IsAtomlessIdealOn := by
  unfold IsAtomlessIdealOn; zdef

theorem IsIdealOn.restriction {I X A : V} (h : IsIdealOn I X)
    (hpos : A ∉ I) : IsIdealOn (idealRestriction I A) A := by
  constructor
  · intro B hB; exact (mem_idealRestriction.mp hB).2
  · exact mem_idealRestriction.mpr ⟨h.empty_mem, empty_subset _⟩
  · intro hh; exact hpos (mem_idealRestriction.mp hh).1
  · intro B hB C hC
    obtain ⟨hBI, hBA⟩ := mem_idealRestriction.mp hB
    obtain ⟨hCI, hCA⟩ := mem_idealRestriction.mp hC
    exact mem_idealRestriction.mpr ⟨h.union_mem _ hBI _ hCI,
      fun x hx ↦ (mem_union_iff.mp hx).elim (hBA x) (hCA x)⟩
  · intro B hB C hCB
    obtain ⟨hBI, hBA⟩ := mem_idealRestriction.mp hB
    exact mem_idealRestriction.mpr ⟨h.downward _ hBI _ hCB, subset_trans hCB hBA⟩

theorem IsSigmaCompleteIdealOn.restriction {I X A : V}
    (h : IsSigmaCompleteIdealOn I X) (hpos : A ∉ I) :
    IsSigmaCompleteIdealOn (idealRestriction I A) A := by
  refine ⟨h.1.restriction hpos, ?_⟩
  intro H hH hsmall
  refine mem_idealRestriction.mpr
    ⟨h.2 H (fun B hB ↦ (mem_idealRestriction.mp (hH B hB)).1) hsmall, ?_⟩
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
  exact (mem_idealRestriction.mp (hH B hB)).2 x hxB

theorem IsCardinalCompleteIdealOn.restriction {I X A κ : V}
    (h : IsCardinalCompleteIdealOn I X κ) (hpos : A ∉ I) :
    IsCardinalCompleteIdealOn (idealRestriction I A) A κ := by
  refine ⟨h.1.restriction hpos, ?_⟩
  intro H hH hsmall
  refine mem_idealRestriction.mpr
    ⟨h.2 H (fun B hB ↦ (mem_idealRestriction.mp (hH B hB)).1) hsmall, ?_⟩
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
  exact (mem_idealRestriction.mp (hH B hB)).2 x hxB

theorem HasCountableDisjointPositiveSets.restriction {I X A : V}
    (h : HasCountableDisjointPositiveSets I X) (hA : A ⊆ X) :
    HasCountableDisjointPositiveSets (idealRestriction I A) A := by
  intro H hH hp hd
  apply h H
  · intro B hB; exact mem_power_iff.mpr (subset_trans (mem_power_iff.mp (hH B hB)) hA)
  · intro B hB hBI
    exact hp B hB (mem_idealRestriction.mpr ⟨hBI, mem_power_iff.mp (hH B hB)⟩)
  · exact hd

theorem IsIdealOn.atom_iff_prime_restriction {I X A : V}
    (h : IsIdealOn I X) (hA : A ⊆ X) :
    IsIdealAtom I X A ↔ IsPrimeIdealOn (idealRestriction I A) A := by
  constructor
  · intro ha
    refine ⟨h.restriction ha.2.1, ?_⟩
    intro B hB
    rcases ha.2.2 B hB with hb | hb
    · exact Or.inl (mem_idealRestriction.mpr ⟨hb, hB⟩)
    · exact Or.inr (mem_idealRestriction.mpr ⟨hb, fun x hx ↦ (mem_sdiff_iff.mp hx).1⟩)
  · intro hp
    refine ⟨hA, ?_, ?_⟩
    · intro ha; exact hp.1.space_not_mem (mem_idealRestriction.mpr ⟨ha, subset_refl A⟩)
    · intro B hB
      exact (hp.2 B hB).imp (fun hh ↦ (mem_idealRestriction.mp hh).1)
        (fun hh ↦ (mem_idealRestriction.mp hh).1)

theorem IsIdealOn.split_of_not_atom {I X A : V}
    (_h : IsIdealOn I X) (hA : A ⊆ X) (hpos : A ∉ I) (hna : ¬ IsIdealAtom I X A) :
    ∃ B, B ⊆ A ∧ B ∉ I ∧ A \ B ∉ I := by
  by_contra hn
  apply hna
  refine ⟨hA, hpos, ?_⟩
  intro B hB
  by_cases hb : B ∈ I
  · exact Or.inl hb
  · exact Or.inr (by by_contra hc; exact hn ⟨B, hB, hb, hc⟩)

theorem IsIdealOn.prime_restriction_or_atomless {I X : V} (h : IsIdealOn I X) :
    (∃ A, A ⊆ X ∧ IsPrimeIdealOn (idealRestriction I A) A) ∨ IsAtomlessIdealOn I X := by
  by_cases ha : ∃ A, IsIdealAtom I X A
  · obtain ⟨A, hA⟩ := ha
    exact Or.inl ⟨A, hA.1, (h.atom_iff_prime_restriction hA.1).mp hA⟩
  · exact Or.inr ⟨h, fun A _ hA ↦ ha ⟨A, hA⟩⟩

noncomputable def idealConullFilter (I X A : V) : V :=
  sep (℘ X) (fun B ↦ A \ B ∈ I) (by zdef)

@[simp] theorem mem_idealConullFilter {I X A B : V} :
    B ∈ idealConullFilter I X A ↔ B ⊆ X ∧ A \ B ∈ I := by
  simp only [idealConullFilter, mem_sep_iff, mem_power_iff]

instance idealConullFilter.definable : ℒₛₑₜ-function₃[V] idealConullFilter := by
  have hh : ℒₛₑₜ-relation₄[V] (fun F I X A ↦ ∀ B, B ∈ F ↔ B ⊆ X ∧ A \ B ∈ I) := by zdef
  apply hh.of_iff
  intro v
  change v 0 = idealConullFilter (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_idealConullFilter]

theorem IsIdealOn.conullFilter {I X A : V} (h : IsIdealOn I X)
    (hA : A ⊆ X) (hp : A ∉ I) : IsFilterOn (idealConullFilter I X A) X := by
  constructor
  · intro B hB; exact (mem_idealConullFilter.mp hB).1
  · apply mem_idealConullFilter.mpr
    have he : A \ X = ∅ := by
      ext x
      have hh := hA x
      simp only [mem_sdiff_iff, not_mem_empty]
      tauto
    exact ⟨subset_refl X, he.symm ▸ h.empty_mem⟩
  · intro hh
    have he : A \ (∅ : V) = A := by ext x; simp
    exact hp (he ▸ (mem_idealConullFilter.mp hh).2)
  · intro B hB C hC
    obtain ⟨hBX, hBI⟩ := mem_idealConullFilter.mp hB
    obtain ⟨hCX, hCI⟩ := mem_idealConullFilter.mp hC
    have he : A \ (B ∩ C) = (A \ B) ∪ (A \ C) := by
      ext x; simp only [mem_sdiff_iff, mem_inter_iff, mem_union_iff]; tauto
    exact mem_idealConullFilter.mpr ⟨fun x hx ↦ hBX x (mem_inter_iff.mp hx).1,
      he.symm ▸ h.union_mem _ hBI _ hCI⟩
  · intro B hB C hBC hCX
    refine mem_idealConullFilter.mpr ⟨hCX, h.downward _ (mem_idealConullFilter.mp hB).2 _ ?_⟩
    intro x hx
    obtain ⟨hxA, hxC⟩ := mem_sdiff_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hxA, fun hxB ↦ hxC (hBC x hxB)⟩

theorem IsIdealAtom.conull_ultrafilter {I X A : V} (ha : IsIdealAtom I X A)
    (h : IsIdealOn I X) : IsUltrafilterOn (idealConullFilter I X A) X := by
  refine ⟨h.conullFilter ha.1 ha.2.1, ?_⟩
  intro B hBX
  have hiA : A ∩ B ⊆ A := fun x hx ↦ (mem_inter_iff.mp hx).1
  rcases ha.2.2 (A ∩ B) hiA with hi | hi
  · right
    have he : A \ (X \ B) = A ∩ B := by
      ext x
      have hxX := ha.1 x
      simp only [mem_sdiff_iff, mem_inter_iff]; tauto
    exact mem_idealConullFilter.mpr ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, he.symm ▸ hi⟩
  · left
    have he : A \ (A ∩ B) = A \ B := by
      ext x; simp only [mem_sdiff_iff, mem_inter_iff]; tauto
    exact mem_idealConullFilter.mpr ⟨hBX, he ▸ hi⟩

theorem IsCardinalCompleteIdealOn.conullFilter_cardinalComplete {I X A κ : V}
    (h : IsCardinalCompleteIdealOn I X κ) (hκ : IsCardinal κ)
    (hA : A ⊆ X) (hpos : A ∉ I) : IsCardinalCompleteFilterOn (idealConullFilter I X A) X κ := by
  refine ⟨h.1.conullFilter hA hpos, ?_⟩
  intro H hH hsmall
  obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal hκ.1 hsmall.1
  have hfDef : ℒₛₑₜ-function₁[V] (fun C ↦ A \ C) := by zdef
  have hfMap : ∀ C ∈ H, A \ C ∈ I := fun C hC ↦ (mem_idealConullFilter.mp (hH C hC)).2
  let f := graphOfDefinable H I (fun C ↦ A \ C) hfDef
  have hf : f ∈ I ^ H := graphOfDefinable_mem_function hfDef hfMap
  have hv (C : V) (hC : C ∈ H) : f ‘ C = A \ C := value_graphOfDefinable hfDef hfMap hC
  have hrle := hR.cardLE_of_surjective (mem_function_range_of_mem_function hf) rfl
  have hrsmall : range f <# κ := ⟨hrle.trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans hrle)⟩
  have hu : ⋃ˢ (range f) = A \ intersectionWithin X H := by
    ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
      have hC := (mem_of_mem_functions hf hCD).1
      rw [← value_eq_of_kpair_mem hf hCD, hv C hC] at hxD
      obtain ⟨hxA, hxC⟩ := mem_sdiff_iff.mp hxD
      exact mem_sdiff_iff.mpr ⟨hxA, fun hh ↦ hxC ((mem_intersectionWithin.mp hh).2 C hC)⟩
    · intro hx
      obtain ⟨hxA, hxI⟩ := mem_sdiff_iff.mp hx
      have hn : ¬ ∀ C ∈ H, x ∈ C := fun hh ↦ hxI (mem_intersectionWithin.mpr ⟨hA x hxA, hh⟩)
      push Not at hn
      obtain ⟨C, hC, hxC⟩ := hn
      refine mem_sUnion_iff.mpr ⟨f ‘ C, value_mem_range hf hC, ?_⟩
      rw [hv C hC]
      exact mem_sdiff_iff.mpr ⟨hxA, hxC⟩
  exact mem_idealConullFilter.mpr ⟨fun x hx ↦ (mem_intersectionWithin.mp hx).1,
    hu ▸ h.2 _ (range_subset_of_mem_function hf) hrsmall⟩

theorem IsCardinalCompleteIdealOn.measurable_of_atom {I κ A : V}
    (h : IsCardinalCompleteIdealOn I κ κ) (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ)
    (hs : ∀ x ∈ κ, ({x} : V) ∈ I) (ha : IsIdealAtom I κ A) : IsMeasurableCardinal κ := by
  have hU := ha.conull_ultrafilter h.1
  refine ⟨hκ, hω, idealConullFilter I κ A, hU, ?_, h.conullFilter_cardinalComplete hκ ha.1 ha.2.1⟩
  intro hpr
  obtain ⟨x, hx, hsing⟩ := hU.isPrincipal_iff_singleton_mem.mp hpr
  have hdiff := (mem_idealConullFilter.mp hsing).2
  apply ha.2.1
  apply h.1.downward _ (h.1.union_mem _ hdiff _ (hs x hx)) A
  intro y hy
  by_cases hyx : y ∈ ({x} : V)
  · exact mem_union_iff.mpr (Or.inr hyx)
  · exact mem_union_iff.mpr (Or.inl (mem_sdiff_iff.mpr ⟨hy, hyx⟩))

theorem IsCardinalCompleteIdealOn.measurable_or_atomless {I κ : V}
    (h : IsCardinalCompleteIdealOn I κ κ) (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ)
    (hs : ∀ x ∈ κ, ({x} : V) ∈ I) : IsMeasurableCardinal κ ∨ IsAtomlessIdealOn I κ := by
  by_cases ha : ∃ A, IsIdealAtom I κ A
  · obtain ⟨A, hA⟩ := ha
    exact Or.inl (h.measurable_of_atom hκ hω hs hA)
  · exact Or.inr ⟨h.1, fun A _ hA ↦ ha ⟨A, hA⟩⟩

/-! ### Ulam's matrix and successor ideal obstruction -/

/-- Inverting uniformly chosen injections of initial segments gives Ulam's matrix. -/
noncomputable def ulamCell (c κ α ξ : V) : V :=
  sep (hartogs κ) (fun β ↦ α ∈ β ∧ (c ‘ (injectionCandidates κ β)) ‘ α = ξ) (by zdef)

@[simp] theorem mem_ulamCell {c κ α ξ β : V} :
    β ∈ ulamCell c κ α ξ ↔ β ∈ hartogs κ ∧ α ∈ β ∧
      (c ‘ (injectionCandidates κ β)) ‘ α = ξ := by
  simp only [ulamCell, mem_sep_iff]

instance ulamCell.definable : ℒₛₑₜ-function₄[V] ulamCell := by
  have hd : ℒₛₑₜ-relation₅[V] (fun A c κ α ξ ↦ ∀ β, β ∈ A ↔
      β ∈ hartogs κ ∧ α ∈ β ∧ (c ‘ (injectionCandidates κ β)) ‘ α = ξ) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = ulamCell (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_ulamCell]

def IsUlamSelector (c κ : V) : Prop :=
  ∀ β ∈ hartogs κ, c ‘ (injectionCandidates κ β) ∈ κ ^ β ∧
    Injective (c ‘ (injectionCandidates κ β))

theorem HasChoice.exists_ulamSelector (hAC : HasChoice V) (κ : V) :
    ∃ c, IsUlamSelector c κ :=
  hAC.exists_uniform_injections (fun _ hβ ↦ cardLE_of_mem_hartogs hβ)

theorem IsUlamSelector.column_disjoint {c κ α γ ξ : V}
    (h : IsUlamSelector c κ) (hne : α ≠ γ) :
    ulamCell c κ α ξ ∩ ulamCell c κ γ ξ = ∅ := by
  ext β
  simp only [not_mem_empty, iff_false]
  intro hβ
  obtain ⟨ha, hg⟩ := mem_inter_iff.mp hβ
  obtain ⟨hb, haβ, hvα⟩ := mem_ulamCell.mp ha
  obtain ⟨_, hgβ, hvγ⟩ := mem_ulamCell.mp hg
  have he := h β hb
  obtain ⟨u, _, hau⟩ := exists_of_mem_function he.1 α haβ
  obtain ⟨v, _, hgv⟩ := exists_of_mem_function he.1 γ hgβ
  have hu := (value_eq_of_kpair_mem he.1 hau).symm.trans hvα
  have hv := (value_eq_of_kpair_mem he.1 hgv).symm.trans hvγ
  exact hne (he.2 α γ ξ (hu ▸ hau) (hv ▸ hgv))

theorem IsUlamSelector.row_covers_tail {c κ α β : V}
    (h : IsUlamSelector c κ) (hβ : β ∈ hartogs κ) (hαβ : α ∈ β) :
    ∃ ξ ∈ κ, β ∈ ulamCell c κ α ξ := by
  have he := (h β hβ).1
  exact ⟨(c ‘ (injectionCandidates κ β)) ‘ α,
    range_subset_of_mem_function he _ (value_mem_range he hαβ),
    mem_ulamCell.mpr ⟨hβ, hαβ, rfl⟩⟩

/-- Ulam's matrix realized as an internal set function on `(hartogs κ) ×ˢ κ`. -/
theorem IsUlamSelector.exists_matrix {c κ : V} (_h : IsUlamSelector c κ) :
    ∃ M ∈ (℘ (hartogs κ)) ^ ((hartogs κ) ×ˢ κ),
      ∀ α ∈ hartogs κ, ∀ ξ ∈ κ, M ‘ ⟨α, ξ⟩ₖ = ulamCell c κ α ξ := by
  have hMDef : ℒₛₑₜ-function₁[V] (fun p ↦ ulamCell c κ (kpair.π₁ p) (kpair.π₂ p)) := by zdef
  have hMMap : ∀ p ∈ (hartogs κ) ×ˢ κ, ulamCell c κ (kpair.π₁ p) (kpair.π₂ p) ∈ ℘ (hartogs κ) :=
    fun _ _ ↦ mem_power_iff.mpr fun _ hx ↦ (mem_ulamCell.mp hx).1
  let M := graphOfDefinable ((hartogs κ) ×ˢ κ) (℘ (hartogs κ))
    (fun p ↦ ulamCell c κ (kpair.π₁ p) (kpair.π₂ p)) hMDef
  have hM : M ∈ (℘ (hartogs κ)) ^ ((hartogs κ) ×ˢ κ) := graphOfDefinable_mem_function hMDef hMMap
  refine ⟨M, hM, fun α hα ξ hξ ↦ ?_⟩
  have hv := value_graphOfDefinable hMDef hMMap (kpair_mem_iff.mpr ⟨hα, hξ⟩)
  simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hv

noncomputable def ulamRowUnion (c κ α : V) : V :=
  sep (hartogs κ) (fun β ↦ ∃ ξ ∈ κ, β ∈ ulamCell c κ α ξ) (by zdef)

@[simp] theorem mem_ulamRowUnion {c κ α β : V} :
    β ∈ ulamRowUnion c κ α ↔ β ∈ hartogs κ ∧ ∃ ξ ∈ κ, β ∈ ulamCell c κ α ξ := by
  simp only [ulamRowUnion, mem_sep_iff]

theorem IsUlamSelector.row_complement_cardLE {c κ α : V}
    (h : IsUlamSelector c κ) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hα : α ∈ hartogs κ) : (hartogs κ) \ ulamRowUnion c κ α ≤# κ := by
  have hκH := self_mem_hartogs_of_isOrdinal hκ.1
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset (hartogs_isCardinal κ)
    (subset_trans hω ((hartogs_isOrdinal κ).transitive _ hκH))
  apply (cardLE_of_subset (show (hartogs κ) \ ulamRowUnion c κ α ⊆ succ α from ?_)).trans
    (cardLE_of_mem_hartogs (hlim.succ_mem hα))
  intro β hβ
  obtain ⟨hβH, hnot⟩ := mem_sdiff_iff.mp hβ
  have : IsOrdinal α := (hartogs_isOrdinal κ).of_mem hα
  have : IsOrdinal β := (hartogs_isOrdinal κ).of_mem hβH
  rcases IsOrdinal.mem_trichotomy β α with hlt | he | hgt
  · exact mem_succ_iff.mpr (Or.inr hlt)
  · exact mem_succ_iff.mpr (Or.inl he)
  · exact (hnot (mem_ulamRowUnion.mpr ⟨hβH, h.row_covers_tail hβH hgt⟩)).elim

theorem IsUlamSelector.exists_positive_in_row {c κ I α : V}
    (h : IsUlamSelector c κ) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hI : IsCardinalCompleteIdealOn I (hartogs κ) (hartogs κ))
    (hs : ∀ x ∈ hartogs κ, ({x} : V) ∈ I) (hAC : HasChoice V)
    (hα : α ∈ hartogs κ) : ∃ ξ ∈ κ, ulamCell c κ α ξ ∉ I := by
  have hκH := self_mem_hartogs_of_isOrdinal hκ.1
  have hκsmall : κ <# hartogs κ :=
    ⟨cardLE_of_subset ((hartogs_isOrdinal κ).transitive _ hκH), hartogs_not_cardLE κ⟩
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset (hartogs_isCardinal κ)
    (subset_trans hω ((hartogs_isOrdinal κ).transitive _ hκH))
  have hsa := hlim.succ_mem hα
  have hsmall : succ α <# hartogs κ :=
    ⟨(cardLE_of_mem_hartogs hsa).trans hκsmall.1,
      fun hh ↦ hartogs_not_cardLE κ (hh.trans (cardLE_of_mem_hartogs hsa))⟩
  have hinit := hI.small_set_mem hAC hs ((hartogs_isOrdinal κ).transitive _ hsa) hsmall
  by_contra hn
  push Not at hn
  have hfDef : ℒₛₑₜ-function₁[V] (ulamCell c κ α) := by zdef
  let f := graphOfDefinable κ I (ulamCell c κ α) hfDef
  have hf : f ∈ I ^ κ := graphOfDefinable_mem_function hfDef hn
  have hu := hI.union_range_mem hAC hf hκsmall
  apply hI.1.space_not_mem
  apply hI.1.downward _ (hI.1.union_mem _ hinit _ hu) (hartogs κ)
  intro β hβ
  have : IsOrdinal α := (hartogs_isOrdinal κ).of_mem hα
  have : IsOrdinal β := (hartogs_isOrdinal κ).of_mem hβ
  rcases IsOrdinal.mem_trichotomy β α with hlt | he | hgt
  · exact mem_union_iff.mpr (Or.inl (mem_succ_iff.mpr (Or.inr hlt)))
  · exact mem_union_iff.mpr (Or.inl (mem_succ_iff.mpr (Or.inl he)))
  · obtain ⟨ξ, hξ, hβcell⟩ := h.row_covers_tail hβ hgt
    have hp : ⟨ξ, ulamCell c κ α ξ⟩ₖ ∈ f :=
      kpair_mem_graphOfDefinable_iff.mpr ⟨hξ, hn ξ hξ, rfl⟩
    exact mem_union_iff.mpr (Or.inr (mem_sUnion_iff.mpr
      ⟨_, mem_range_of_kpair_mem hp, hβcell⟩))

noncomputable def ulamPositiveRows (c κ I ξ : V) : V :=
  sep (hartogs κ) (fun α ↦ ulamCell c κ α ξ ∉ I) (by zdef)

@[simp] theorem mem_ulamPositiveRows {c κ I ξ α : V} :
    α ∈ ulamPositiveRows c κ I ξ ↔ α ∈ hartogs κ ∧ ulamCell c κ α ξ ∉ I := by
  simp only [ulamPositiveRows, mem_sep_iff]

instance ulamPositiveRows.definable : ℒₛₑₜ-function₄[V] ulamPositiveRows := by
  have hd : ℒₛₑₜ-relation₅[V] (fun H c κ I ξ ↦ ∀ α, α ∈ H ↔
      α ∈ hartogs κ ∧ ulamCell c κ α ξ ∉ I) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = ulamPositiveRows (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_ulamPositiveRows]

theorem IsUlamSelector.positive_rows_countable {c κ I ξ : V}
    (h : IsUlamSelector c κ) (hI : IsIdealOn I (hartogs κ))
    (hcc : HasCountableDisjointPositiveSets I (hartogs κ)) :
    ulamPositiveRows c κ I ξ ≤# (ω : V) := by
  have hfDef : ℒₛₑₜ-function₁[V] (fun α ↦ ulamCell c κ α ξ) := by zdef
  have hfMap : ∀ α ∈ ulamPositiveRows c κ I ξ, ulamCell c κ α ξ ∈ ℘ (hartogs κ) :=
    fun _ _ ↦ mem_power_iff.mpr fun _ hx ↦ (mem_ulamCell.mp hx).1
  let f := graphOfDefinable (ulamPositiveRows c κ I ξ) (℘ (hartogs κ))
    (fun α ↦ ulamCell c κ α ξ) hfDef
  have hf : f ∈ (℘ (hartogs κ)) ^ ulamPositiveRows c κ I ξ :=
    graphOfDefinable_mem_function hfDef hfMap
  have hv (α : V) (hα : α ∈ ulamPositiveRows c κ I ξ) : f ‘ α = ulamCell c κ α ξ :=
    value_graphOfDefinable hfDef hfMap hα
  apply hcc.countable_indices hI hf
  · intro α hα
    rw [hv α hα]
    exact (mem_ulamPositiveRows.mp hα).2
  · intro α hα β hβ hne
    rw [hv α hα, hv β hβ]
    exact h.column_disjoint hne

/-- Ulam's theorem for ideals: no infinite successor cardinal carries a `κ⁺`-complete ccc ideal
containing all singletons. -/
theorem no_countableChain_complete_ideal_on_successor {κ I : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hAC : HasChoice V)
    (hI : IsCardinalCompleteIdealOn I (hartogs κ) (hartogs κ))
    (hs : ∀ x ∈ hartogs κ, ({x} : V) ∈ I)
    (hcc : HasCountableDisjointPositiveSets I (hartogs κ)) : False := by
  obtain ⟨c, hc⟩ := hAC.exists_ulamSelector κ
  have hfDef : ℒₛₑₜ-function₁[V] (ulamPositiveRows c κ I) := by zdef
  have hfMap : ∀ ξ ∈ κ, ulamPositiveRows c κ I ξ ∈ ℘ (hartogs κ) :=
    fun _ _ ↦ mem_power_iff.mpr fun _ hx ↦ (mem_ulamPositiveRows.mp hx).1
  let f := graphOfDefinable κ (℘ (hartogs κ)) (ulamPositiveRows c κ I) hfDef
  have hf : f ∈ (℘ (hartogs κ)) ^ κ := graphOfDefinable_mem_function hfDef hfMap
  have hv (ξ : V) (hξ : ξ ∈ κ) : f ‘ ξ = ulamPositiveRows c κ I ξ :=
    value_graphOfDefinable hfDef hfMap hξ
  have hbound : ⋃ˢ (range f) ≤# κ := by
    apply hAC.sUnion_cardLE_of_bound hκ hω (hAC.range_cardLE hf)
    intro A hA
    obtain ⟨ξ, hξA⟩ := mem_range_iff.mp hA
    have hξ := (mem_of_mem_functions hf hξA).1
    have hAe : A = ulamPositiveRows c κ I ξ :=
      (value_eq_of_kpair_mem hf hξA).symm.trans (hv ξ hξ)
    rw [hAe]
    exact (hc.positive_rows_countable hI.1 hcc).trans (cardLE_of_subset hω)
  apply hartogs_not_cardLE κ
  apply (cardLE_of_subset ?_).trans hbound
  intro α hα
  obtain ⟨ξ, hξ, hp⟩ := hc.exists_positive_in_row hκ hω hI hs hAC hα
  exact mem_sUnion_iff.mpr ⟨f ‘ ξ, value_mem_range hf hξ,
    (hv ξ hξ).symm ▸ mem_ulamPositiveRows.mpr ⟨hα, hp⟩⟩

end FFL.FirstOrder.SetTheory
