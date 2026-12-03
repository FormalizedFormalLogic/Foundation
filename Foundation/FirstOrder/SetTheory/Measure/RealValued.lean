module

public import Foundation.FirstOrder.SetTheory.Measure.Series
public import Foundation.FirstOrder.SetTheory.Measure.Basic
public import Foundation.FirstOrder.SetTheory.Measure.Measurable
public import Foundation.FirstOrder.SetTheory.Measure.Additivity
public import Foundation.FirstOrder.SetTheory.Measure.Ideal
public import Foundation.FirstOrder.SetTheory.Measure.IdealTree
public import Foundation.FirstOrder.SetTheory.Filter.Ramsey

/-!
# Real-Valued Measurable Cardinals, Ulam's Dichotomy, and Dominating Scales

This file combines the measure-theoretic, ideal-theoretic, and splitting-tree
machinery into the main classical theorems on real-valued measurable cardinals
under `HasChoice`:

- equivalence between measure atoms and null-ideal atoms
  (`IsMeasureOn.atom_iff_nullIdeal_atom`), ccc for finite measures
  (`IsMeasureOn.nullIdeal_countableDisjointPositive`), and the atomic-vs-atomless
  dichotomy (`IsRealValuedMeasurableCardinal.measurable_or_atomless`);
- Ulam's successor obstruction (`not_realValuedMeasurable_successor`), proving
  every real-valued measurable cardinal is weakly inaccessible
  (`IsRealValuedMeasurableCardinal.isWeaklyInaccessible`);
- Ulam's continuum dichotomy: every real-valued measurable cardinal is either
  measurable or $\le 2^\omega$
  (`IsRealValuedMeasurableCardinal.measurable_or_cardLE_continuum`), and a
  nontrivial probability measure on $2^\omega$ refutes $\mathrm{CH}$
  (`HasNontrivialProbabilityMeasure.continuum_gt_omegaOne`);
- dominating scales on $\omega^\omega$ obstruct real-valued measurability
  (`IsNatDominatingScale.not_realValuedMeasurable`), and $\mathrm{CH}$ produces
  a dominating scale of length $\omega_1$
  (`exists_natDominatingScale_of_CH`).

## References

- [Jec03] Thomas Jech, *Set Theory*, Chapter 10 (Theorem 10.1 and Corollary
  10.2, Real-Valued Measurable Cardinals).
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

/-! ### Measure atoms, ccc, and the atomic-vs-atomless dichotomy -/

def IsAtomlessMeasureOn (μ B X : V) : Prop :=
  IsMeasureOn μ B X ∧ ∀ A ∈ B, ¬ IsMeasureAtom μ B A

instance IsAtomlessMeasureOn.definable : ℒₛₑₜ-relation₃[V] IsAtomlessMeasureOn := by
  unfold IsAtomlessMeasureOn; zdef

/-- Atoms of a finite measure are precisely the atoms of its null ideal. -/
theorem IsMeasureOn.atom_iff_nullIdeal_atom {μ X A : V}
    (h : IsMeasureOn μ (℘ X) X) :
    IsMeasureAtom μ (℘ X) A ↔ IsIdealAtom (measureNullIdeal μ X) X A := by
  constructor
  · intro ha
    have hA := mem_power_iff.mp ha.1
    refine ⟨hA, fun hh ↦ ha.2.1 (mem_measureNullIdeal.mp hh).2, fun B hBA ↦ ?_⟩
    have hB := mem_power_iff.mpr (subset_trans hBA hA)
    rcases ha.2.2 B hB hBA with hz | he
    · exact Or.inl (mem_measureNullIdeal.mpr ⟨subset_trans hBA hA, hz⟩)
    · refine Or.inr (mem_measureNullIdeal.mpr ⟨fun x hx ↦ hA x (mem_sdiff_iff.mp hx).1, ?_⟩)
      apply (h.conull_iff_full_inter hA).mpr
      have hi : B ∩ A = B := by
        ext x
        exact ⟨fun hx ↦ (mem_inter_iff.mp hx).1, fun hx ↦ mem_inter_iff.mpr ⟨hx, hBA x hx⟩⟩
      simpa only [hi] using he
  · intro ha
    refine ⟨mem_power_iff.mpr ha.1, fun hz ↦ ha.2.1 (mem_measureNullIdeal.mpr ⟨ha.1, hz⟩),
      fun B _ hBA ↦ ?_⟩
    rcases ha.2.2 B hBA with hb | hb
    · exact Or.inl (mem_measureNullIdeal.mp hb).2
    · apply Or.inr
      have hh := (h.conull_iff_full_inter ha.1).mp (mem_measureNullIdeal.mp hb).2
      have hi : B ∩ A = B := by
        ext x
        exact ⟨fun hx ↦ (mem_inter_iff.mp hx).1, fun hx ↦ mem_inter_iff.mpr ⟨hx, hBA x hx⟩⟩
      simpa only [hi] using hh

theorem IsAtomlessMeasureOn.nullIdeal_atomless {μ X : V}
    (h : IsAtomlessMeasureOn μ (℘ X) X) (hpos : μ ‘ X ≠ realZero) :
    IsAtomlessIdealOn (measureNullIdeal μ X) X :=
  ⟨(h.1.nullIdeal_sigmaComplete hpos).1,
    fun A hA ha ↦ h.2 A (mem_power_iff.mpr hA) (h.1.atom_iff_nullIdeal_atom.mpr ha)⟩

theorem IsAtomlessMeasureOn.split_positive {μ B X A : V}
    (h : IsAtomlessMeasureOn μ B X) (hA : A ∈ B) (hpos : μ ‘ A ≠ realZero) :
    ∃ C ∈ B, ∃ D ∈ B, C ∪ D = A ∧ C ∩ D = ∅ ∧
      realLT realZero (μ ‘ C) ∧ realLT realZero (μ ‘ D) :=
  h.1.split_of_not_atom hA hpos (h.2 A hA)

/-- Finite measures have the countable disjoint-positive-set property. -/
theorem IsMeasureOn.nullIdeal_countableDisjointPositive (hAC : HasChoice V) {μ X : V}
    (h : IsMeasureOn μ (℘ X) X) : HasCountableDisjointPositiveSets (measureNullIdeal μ X) X := by
  intro H hH hpos hd
  have hf : identity H ∈ (℘ X) ^ H :=
    mem_function_of_mem_function_of_subset (identity_mem_function H) hH
  have hv (A : V) (hA : A ∈ H) : (identity H) ‘ A = A :=
    value_eq_of_kpair_mem hf (kpair_mem_identity_iff.mpr ⟨hA, rfl⟩)
  have hdis : ∀ A ∈ H, ∀ B ∈ H, A ≠ B →
      ((identity H) ‘ A) ∩ ((identity H) ‘ B) = ∅ := fun A hA B hB hne ↦ by
    simpa only [hv A hA, hv B hB] using hd A hA B hB hne
  have hcard := hAC.card_spec H
  have hc := h.positiveSupport_countable hf hdis hcard.1.1 hcard.2.ge
  have he : measurePositiveSupport μ (identity H) H = H := by
    ext A
    constructor
    · intro hA; exact (mem_measurePositiveSupport.mp hA).1
    · intro hA
      refine mem_measurePositiveSupport.mpr ⟨hA, fun hz ↦ ?_⟩
      rw [hv A hA] at hz
      exact hpos A hA (mem_measureNullIdeal.mpr ⟨mem_power_iff.mp (hH A hA), hz⟩)
  exact he ▸ hc

theorem IsMeasureOn.conullFilter_cardinalComplete {μ X A κ : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) (hpos : μ ‘ A ≠ realZero)
    (hκ : IsCardinal κ) (hc : IsCardinalCompleteIdealOn (measureNullIdeal μ X) X κ) :
    IsCardinalCompleteFilterOn (measureConullFilter μ X A) X κ := by
  refine ⟨(h.conullFilter_sigmaComplete hA hpos).1, fun H hH hsmall ↦ ?_⟩
  obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal hκ.1 hsmall.1
  have hfDef : ℒₛₑₜ-function₁[V] (fun C ↦ A \ C) := by zdef
  have hfMap : ∀ C ∈ H, A \ C ∈ measureNullIdeal μ X := fun C hC ↦
    mem_measureNullIdeal.mpr ⟨fun x hx ↦ hA x (mem_sdiff_iff.mp hx).1,
      (mem_measureConullFilter.mp (hH C hC)).2⟩
  let f := graphOfDefinable H (measureNullIdeal μ X) (fun C ↦ A \ C) hfDef
  have hf : f ∈ (measureNullIdeal μ X) ^ H := graphOfDefinable_mem_function hfDef hfMap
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
  refine mem_measureConullFilter.mpr ⟨fun _ hx ↦ (mem_intersectionWithin.mp hx).1, ?_⟩
  rw [← hu]
  exact (mem_measureNullIdeal.mp (hc.2 _ (range_subset_of_mem_function hf) hrsmall)).2

/-- A measure atom in a singleton-null `κ`-additive probability space on `κ` gives a nonprincipal
`κ`-complete ultrafilter on `κ`. -/
theorem IsCardinalAdditiveMeasureOn.measurable_of_atom {μ κ A : V}
    (h : IsCardinalAdditiveMeasureOn μ (℘ κ) κ κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ∈ κ) (hn : IsNontrivialMeasureOn μ (℘ κ) κ)
    (ha : IsMeasureAtom μ (℘ κ) A) : IsMeasurableCardinal κ := by
  have hA := mem_power_iff.mp ha.1
  obtain ⟨hU, _⟩ := h.1.atom_conull_ultrafilter ha
  have htop : μ ‘ κ ≠ realZero := fun hz ↦ ha.2.1 (h.1.eq_zero_of_total_eq_zero hz ha.1)
  refine ⟨hκ, hω, measureConullFilter μ κ A, hU, fun hpr ↦ ?_,
    h.1.conullFilter_cardinalComplete hA ha.2.1 hκ (h.nullIdeal_cardinalComplete hκ htop)⟩
  obtain ⟨x, hx, hsing⟩ := hU.isPrincipal_iff_singleton_mem.mp hpr
  have hfull := (h.1.conull_iff_full_inter hA).mp (mem_measureConullFilter.mp hsing).2
  have hzero := h.1.null_of_subset (hn.2 x hx).1
    (mem_power_iff.mpr fun y hy ↦ hA y (mem_inter_iff.mp hy).2)
    (fun _ hy ↦ (mem_inter_iff.mp hy).1) (hn.2 x hx).2
  exact ha.2.1 (hfull.symm.trans hzero)

/-- Every real-valued measurable cardinal is either measurable or carries an atomless witness. -/
theorem IsRealValuedMeasurableCardinal.measurable_or_atomless {κ : V}
    (hκ : IsRealValuedMeasurableCardinal κ) :
    IsMeasurableCardinal κ ∨ ∃ μ,
      IsProbabilityMeasureOn μ (℘ κ) κ ∧ IsNontrivialMeasureOn μ (℘ κ) κ ∧
      IsCardinalAdditiveMeasureOn μ (℘ κ) κ κ ∧ IsAtomlessMeasureOn μ (℘ κ) κ := by
  obtain ⟨μ, hp, hn, hc⟩ := hκ.2.2
  by_cases ha : ∃ A, IsMeasureAtom μ (℘ κ) A
  · obtain ⟨A, hA⟩ := ha
    exact Or.inl (hc.measurable_of_atom hκ.1 hκ.2.1 hn hA)
  · exact Or.inr ⟨μ, hp, hn, hc, hp.1, fun A _ hA ↦ ha ⟨A, hA⟩⟩

/-! ### Null-fiber obstructions, Ulam's successor theorem, and weak inaccessibility -/

/-- A positive set cannot map into fewer than `κ` values with every fiber null for a
`κ`-complete ideal (in `ZF`). -/
theorem IsCardinalCompleteIdealOn.not_small_null_fiber_target {I X A Y f κ : V}
    (h : IsCardinalCompleteIdealOn I X κ) (hκ : IsCardinal κ)
    (hpos : A ∉ I) (hf : f ∈ Y ^ A)
    (hfib : ∀ y ∈ Y, filterPreimage f A {y} ∈ I) : ¬ Y <# κ := by
  intro hsmall
  obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal hκ.1 hsmall.1
  have hgDef : ℒₛₑₜ-function₁[V] (fun y ↦ filterPreimage f A {y}) := by zdef
  let g := graphOfDefinable Y I (fun y ↦ filterPreimage f A {y}) hgDef
  have hg : g ∈ I ^ Y := graphOfDefinable_mem_function hgDef hfib
  have hv (y : V) (hy : y ∈ Y) : g ‘ y = filterPreimage f A {y} :=
    value_graphOfDefinable hgDef hfib hy
  have hrle := hR.cardLE_of_surjective (mem_function_range_of_mem_function hg) rfl
  have hrsmall : range g <# κ := ⟨hrle.trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans hrle)⟩
  have hu : ⋃ˢ (range g) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
      obtain ⟨y, hyC⟩ := mem_range_iff.mp hC
      have hy := (mem_of_mem_functions hg hyC).1
      rw [← value_eq_of_kpair_mem hg hyC, hv y hy] at hxC
      exact (mem_filterPreimage.mp hxC).1
    · intro hx
      have hy := range_subset_of_mem_function hf _ (value_mem_range hf hx)
      refine mem_sUnion_iff.mpr ⟨g ‘ (f ‘ x), value_mem_range hg hy, ?_⟩
      rw [hv _ hy]
      exact mem_filterPreimage.mpr ⟨hx, mem_singleton_iff.mpr rfl⟩
  exact hpos (hu ▸ h.2 (range g) (range_subset_of_mem_function hg) hrsmall)

theorem IsCardinalAdditiveMeasureOn.not_small_null_fiber_target {μ X A Y f κ : V}
    (h : IsCardinalAdditiveMeasureOn μ (℘ X) X κ) (hκ : IsCardinal κ)
    (hA : A ⊆ X) (hpos : μ ‘ A ≠ realZero) (hf : f ∈ Y ^ A)
    (hfib : ∀ y ∈ Y, μ ‘ (filterPreimage f A {y}) = realZero) : ¬ Y <# κ := by
  have htop : μ ‘ X ≠ realZero := fun hz ↦
    hpos (h.1.eq_zero_of_total_eq_zero hz (mem_power_iff.mpr hA))
  apply (h.nullIdeal_cardinalComplete hκ htop).not_small_null_fiber_target hκ
    (fun hh ↦ hpos (mem_measureNullIdeal.mp hh).2) hf
  intro y hy
  exact mem_measureNullIdeal.mpr ⟨fun x hx ↦ hA x (mem_filterPreimage.mp hx).1, hfib y hy⟩

theorem IsCardinalCompleteIdealOn.cardLE_null_fiber_target (hAC : HasChoice V)
    {I X A Y f κ : V} (h : IsCardinalCompleteIdealOn I X κ) (hκ : IsCardinal κ)
    (hpos : A ∉ I) (hf : f ∈ Y ^ A)
    (hfib : ∀ y ∈ Y, filterPreimage f A {y} ∈ I) : κ ≤# Y := by
  have hno := h.not_small_null_fiber_target hκ hpos hf hfib
  have hy := hAC.card_spec Y
  have : IsOrdinal κ := hκ.1
  have : IsOrdinal (card Y) := hy.1.1
  rcases IsOrdinal.subset_or_supset (card Y) κ with hsub | hsub
  · by_contra hn
    exact hno ⟨hy.2.ge.trans (cardLE_of_subset hsub), hn⟩
  · exact (cardLE_of_subset hsub).trans hy.2.le

theorem IsCardinalAdditiveMeasureOn.cardLE_null_fiber_target (hAC : HasChoice V)
    {μ X A Y f κ : V} (h : IsCardinalAdditiveMeasureOn μ (℘ X) X κ)
    (hκ : IsCardinal κ) (hA : A ⊆ X) (hpos : μ ‘ A ≠ realZero) (hf : f ∈ Y ^ A)
    (hfib : ∀ y ∈ Y, μ ‘ (filterPreimage f A {y}) = realZero) : κ ≤# Y := by
  have htop : μ ‘ X ≠ realZero := fun hz ↦
    hpos (h.1.eq_zero_of_total_eq_zero hz (mem_power_iff.mpr hA))
  apply (h.nullIdeal_cardinalComplete hκ htop).cardLE_null_fiber_target hAC hκ
    (fun hh ↦ hpos (mem_measureNullIdeal.mp hh).2) hf
  intro y hy
  exact mem_measureNullIdeal.mpr ⟨fun x hx ↦ hA x (mem_filterPreimage.mp hx).1, hfib y hy⟩

theorem no_singleton_null_successor_additive_probability {κ μ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hAC : HasChoice V)
    (hp : IsProbabilityMeasureOn μ (℘ (hartogs κ)) (hartogs κ))
    (hn : IsNontrivialMeasureOn μ (℘ (hartogs κ)) (hartogs κ))
    (hc : IsCardinalAdditiveMeasureOn μ (℘ (hartogs κ)) (hartogs κ) (hartogs κ)) : False := by
  have hpos : μ ‘ (hartogs κ) ≠ realZero := by rw [hp.2]; exact realOne_ne_realZero
  exact no_countableChain_complete_ideal_on_successor hκ hω hAC
    (hc.nullIdeal_cardinalComplete (hartogs_isCardinal κ) hpos)
    (fun x hx ↦ mem_measureNullIdeal.mpr
      ⟨fun _ hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx, (hn.2 x hx).2⟩)
    (hp.1.nullIdeal_countableDisjointPositive hAC)

/-- Ulam's successor obstruction: no infinite successor cardinal is real-valued measurable. -/
theorem not_realValuedMeasurable_successor {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hAC : HasChoice V) :
    ¬ IsRealValuedMeasurableCardinal (hartogs κ) := by
  intro h
  obtain ⟨μ, hp, hn, hc⟩ := h.2.2
  exact no_singleton_null_successor_additive_probability hκ hω hAC hp hn hc

theorem IsRealValuedMeasurableCardinal.isRegular {κ : V}
    (h : IsRealValuedMeasurableCardinal κ) (hAC : HasChoice V) : IsRegular κ := by
  obtain ⟨μ, hp, hn, hc⟩ := h.2.2
  have hpos : μ ‘ κ ≠ realZero := by rw [hp.2]; exact realOne_ne_realZero
  exact (hc.nullIdeal_cardinalComplete h.1 hpos).carrier_isRegular h.1
    (h.1.1.transitive _ h.2.1)
    (fun x hx ↦ mem_measureNullIdeal.mpr
      ⟨fun _ hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx, (hn.2 x hx).2⟩) hAC

theorem IsRealValuedMeasurableCardinal.isLimitCardinal {κ : V}
    (h : IsRealValuedMeasurableCardinal κ) (hAC : HasChoice V) : IsLimitCardinal κ := by
  have hω := h.1.1.transitive _ h.2.1
  refine ⟨h.1, hω, ?_⟩
  rintro ⟨X, he⟩
  have hC := hAC.card_spec X
  have hHartogs : hartogs X = hartogs (card X) := subset_antisymm
    (hartogs_least X _ (hartogs_isOrdinal _) fun hh ↦
      hartogs_not_cardLE (card X) (hh.trans hC.2.ge))
    (hartogs_least (card X) _ (hartogs_isOrdinal _) fun hh ↦
      hartogs_not_cardLE X (hh.trans hC.2.le))
  have he' : κ = hartogs (card X) := he.trans hHartogs
  have hωH : (ω : V) ⊆ hartogs (card X) := he' ▸ hω
  have hωC : (ω : V) ⊆ card X := by
    have : IsOrdinal (card X) := hC.1.1
    rcases IsOrdinal.mem_trichotomy (card X) (ω : V) with hf | heq | hi
    · have hsucc := ω_succ_closed hf
      have hbound : hartogs (card X) ⊆ succ (card X) :=
        hartogs_least_cardinal_above hC.1 (isCardinal_of_mem_ω hsucc) (mem_succ_self _)
      exact (mem_irrefl (succ (card X)) (hbound _ (hωH _ hsucc))).elim
    · rw [heq]
    · exact hC.1.1.transitive _ hi
  exact not_realValuedMeasurable_successor hC.1 hωC hAC (he' ▸ h)

/-- Every real-valued measurable cardinal is weakly inaccessible. -/
theorem IsRealValuedMeasurableCardinal.isWeaklyInaccessible {κ : V}
    (h : IsRealValuedMeasurableCardinal κ) (hAC : HasChoice V) : IsWeaklyInaccessible κ :=
  ⟨h.isLimitCardinal hAC, h.isRegular hAC, fun he ↦ mem_irrefl (ω : V) (he ▸ h.2.1)⟩

/-! ### Atomless continuum reduction and refutation of CH -/

theorem IsAtomlessMeasureOn.exists_continuum_null_fiber_map {μ X : V}
    (ha : IsAtomlessMeasureOn μ (℘ X) X) (hp : μ ‘ X ≠ realZero)
    (hAC : HasChoice V) :
    ∃ f ∈ ((2 : V) ^ (ω : V)) ^ X,
      ∀ y ∈ (2 : V) ^ (ω : V), μ ‘ (filterPreimage f X {y}) = realZero := by
  obtain ⟨f, hf, hnull⟩ := (ha.nullIdeal_atomless hp).exists_continuum_null_fiber_map
    (ha.1.nullIdeal_countableDisjointPositive hAC) hAC
  exact ⟨f, hf, fun y hy ↦ (mem_measureNullIdeal.mp (hnull y hy)).2⟩

theorem IsAtomlessMeasureOn.continuum_has_nontrivial_probability_measure {μ X : V}
    (ha : IsAtomlessMeasureOn μ (℘ X) X) (hp : μ ‘ X ≠ realZero)
    (hAC : HasChoice V) : HasNontrivialProbabilityMeasure ((2 : V) ^ (ω : V)) := by
  obtain ⟨f, hf, hnull⟩ := ha.exists_continuum_null_fiber_map hp hAC
  exact ha.1.nontrivial_probability_pushforward (subset_refl X) hp hf hnull

theorem IsCardinalCompleteIdealOn.measurable_or_cardLE_continuum {I κ : V}
    (h : IsCardinalCompleteIdealOn I κ κ) (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ)
    (hs : ∀ x ∈ κ, ({x} : V) ∈ I) (hcc : HasCountableDisjointPositiveSets I κ)
    (hAC : HasChoice V) : IsMeasurableCardinal κ ∨ κ ≤# (2 : V) ^ (ω : V) := by
  rcases h.measurable_or_atomless hκ hω hs with hm | ha
  · exact Or.inl hm
  · obtain ⟨f, hf, hnull⟩ := ha.exists_continuum_null_fiber_map hcc hAC
    exact Or.inr (h.cardLE_null_fiber_target hAC hκ h.1.space_not_mem hf hnull)

/-- Ulam's dichotomy: every real-valued measurable cardinal is either measurable or at most
the continuum. -/
theorem IsRealValuedMeasurableCardinal.measurable_or_cardLE_continuum {κ : V}
    (h : IsRealValuedMeasurableCardinal κ) (hAC : HasChoice V) :
    IsMeasurableCardinal κ ∨ κ ≤# (2 : V) ^ (ω : V) := by
  rcases h.measurable_or_atomless with hm | ⟨μ, hp, _, hc, ha⟩
  · exact Or.inl hm
  · have hpos : μ ‘ κ ≠ realZero := by rw [hp.2]; exact realOne_ne_realZero
    obtain ⟨f, hf, hnull⟩ := ha.exists_continuum_null_fiber_map hpos hAC
    exact Or.inr (hc.cardLE_null_fiber_target hAC h.1 (subset_refl κ) hpos hf hnull)

theorem IsSigmaCompleteIdealOn.prime_restriction_or_continuum_ideal {I X : V}
    (h : IsSigmaCompleteIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hAC : HasChoice V) :
    (∃ A, A ⊆ X ∧ IsPrimeIdealOn (idealRestriction I A) A) ∨
    ∃ J, IsSigmaCompleteIdealOn J ((2 : V) ^ (ω : V)) ∧
      (∀ y ∈ (2 : V) ^ (ω : V), ({y} : V) ∈ J) ∧
      HasCountableDisjointPositiveSets J ((2 : V) ^ (ω : V)) := by
  rcases h.1.prime_restriction_or_atomless with hp | ha
  · exact Or.inl hp
  · obtain ⟨f, hf, hnull⟩ := ha.exists_continuum_null_fiber_map hcc hAC
    refine Or.inr ⟨idealPushforward I f X ((2 : V) ^ (ω : V)),
      h.pushforward (subset_refl X) h.1.space_not_mem hf, fun y hy ↦ ?_,
      hcc.pushforward h.1 (subset_refl X)⟩
    exact mem_idealPushforward.mpr ⟨fun _ hz ↦ (mem_singleton_iff.mp hz).symm ▸ hy, hnull y hy⟩

theorem IsCardinalAdditiveMeasureOn.cardLE_continuum_of_atomless {μ X κ : V}
    (h : IsCardinalAdditiveMeasureOn μ (℘ X) X κ) (hκ : IsCardinal κ)
    (ha : IsAtomlessMeasureOn μ (℘ X) X) (hp : μ ‘ X ≠ realZero)
    (hAC : HasChoice V) : κ ≤# (2 : V) ^ (ω : V) := by
  obtain ⟨f, hf, hnull⟩ := ha.exists_continuum_null_fiber_map hp hAC
  exact h.cardLE_null_fiber_target hAC hκ (subset_refl X) hp hf hnull

theorem IsAtomlessMeasureOn.not_successor_continuum_additive {μ X : V}
    (ha : IsAtomlessMeasureOn μ (℘ X) X) (hp : μ ‘ X ≠ realZero)
    (hAC : HasChoice V) :
    ¬ IsCardinalAdditiveMeasureOn μ (℘ X) X (hartogs ((2 : V) ^ (ω : V))) := fun hc ↦
  hartogs_not_cardLE _ (hc.cardLE_continuum_of_atomless (hartogs_isCardinal _) ha hp hAC)

theorem HasNontrivialProbabilityMeasure.of_cardLE {X Y : V}
    (h : HasNontrivialProbabilityMeasure X) (hXY : X ≤# Y) :
    HasNontrivialProbabilityMeasure Y := by
  obtain ⟨μ, hp, hn⟩ := h
  obtain ⟨f, hf, hinj⟩ := hXY
  have hpos : μ ‘ X ≠ realZero := by rw [hp.2]; exact realOne_ne_realZero
  apply hp.1.nontrivial_probability_pushforward (subset_refl X) hpos hf
  intro y _
  by_cases hex : ∃ x, x ∈ filterPreimage f X {y}
  · obtain ⟨x, hx⟩ := hex
    obtain ⟨hxX, hxy⟩ := mem_filterPreimage.mp hx
    have hsub : filterPreimage f X {y} ⊆ ({x} : V) := by
      intro z hz
      obtain ⟨hzX, hzy⟩ := mem_filterPreimage.mp hz
      exact mem_singleton_iff.mpr (function_injective_value hf hinj hzX hxX
        ((mem_singleton_iff.mp hzy).trans (mem_singleton_iff.mp hxy).symm))
    exact hp.1.null_of_subset (hn.2 x hxX).1
      (mem_power_iff.mpr fun _ hz ↦ (mem_filterPreimage.mp hz).1) hsub (hn.2 x hxX).2
  · have he : filterPreimage f X {y} = ∅ := by
      ext x
      simp only [not_mem_empty, iff_false]
      exact fun hx ↦ hex ⟨x, hx⟩
    rw [he]
    exact hp.1.2.2.1

theorem no_nontrivial_probability_omegaOne (hAC : HasChoice V) :
    ¬ HasNontrivialProbabilityMeasure (hartogs (ω : V)) := by
  intro h
  have hleast : IsLeastProbabilityMeasureCardinal (hartogs (ω : V)) :=
    ⟨hartogs_isCardinal _, h, fun _ hν _ hm ↦ hm.not_countable (cardLE_of_mem_hartogs hν)⟩
  exact not_realValuedMeasurable_successor isCardinal_ω (subset_refl _) hAC
    hleast.isRealValuedMeasurable

/-- A singleton-null probability measure on `℘ (2 ^ ω)` refutes the Continuum Hypothesis. -/
theorem HasNontrivialProbabilityMeasure.continuum_gt_omegaOne
    (h : HasNontrivialProbabilityMeasure ((2 : V) ^ (ω : V))) (hAC : HasChoice V) :
    hartogs (ω : V) <# (2 : V) ^ (ω : V) :=
  ⟨hAC.omegaOne_cardLE_continuum, fun he ↦ no_nontrivial_probability_omegaOne hAC (h.of_cardLE he)⟩

/-! ### Dominating scales in `ω ^ ω` and real-valued measurability obstruction -/

def NatEventuallyLE (f g : V) : Prop :=
  ∃ m ∈ (ω : V), ∀ n ∈ (ω : V), m ⊆ n → f ‘ n ⊆ g ‘ n

def NatEventuallyLT (f g : V) : Prop :=
  ∃ m ∈ (ω : V), ∀ n ∈ (ω : V), m ⊆ n → f ‘ n ∈ g ‘ n

instance NatEventuallyLE.definable : ℒₛₑₜ-relation[V] NatEventuallyLE := by
  unfold NatEventuallyLE; zdef

instance NatEventuallyLT.definable : ℒₛₑₜ-relation[V] NatEventuallyLT := by
  unfold NatEventuallyLT; zdef

/-- Nondecreasing modulo finite error, and strictly eventually dominating every sequence in
`ω ^ ω`. -/
def IsNatDominatingScale (F κ : V) : Prop :=
  F ∈ ((ω : V) ^ (ω : V)) ^ κ ∧
  (∀ α ∈ κ, ∀ β ∈ κ, α ∈ β → NatEventuallyLE (F ‘ α) (F ‘ β)) ∧
  ∀ g ∈ (ω : V) ^ (ω : V), ∃ α ∈ κ, NatEventuallyLT g (F ‘ α)

instance IsNatDominatingScale.definable : ℒₛₑₜ-relation[V] IsNatDominatingScale := by
  unfold IsNatDominatingScale; zdef

noncomputable def scaleBoundedIndices (F κ g : V) : V :=
  sep κ (fun α ↦ ∀ n ∈ (ω : V), (F ‘ α) ‘ n ⊆ g ‘ n) (by zdef)

@[simp] theorem mem_scaleBoundedIndices {F κ g α : V} :
    α ∈ scaleBoundedIndices F κ g ↔ α ∈ κ ∧ ∀ n ∈ (ω : V), (F ‘ α) ‘ n ⊆ g ‘ n := by
  simp only [scaleBoundedIndices, mem_sep_iff]

theorem IsNatDominatingScale.bounded_indices_subset_initial {F κ g : V}
    (h : IsNatDominatingScale F κ) (hκ : IsOrdinal κ) (hg : g ∈ (ω : V) ^ (ω : V)) :
    ∃ α ∈ κ, scaleBoundedIndices F κ g ⊆ succ α := by
  obtain ⟨α, hα, m, hm, hdom⟩ := h.2.2 g hg
  refine ⟨α, hα, fun β hβ ↦ ?_⟩
  obtain ⟨hβκ, hbound⟩ := mem_scaleBoundedIndices.mp hβ
  have : IsOrdinal α := hκ.of_mem hα
  have : IsOrdinal β := hκ.of_mem hβκ
  rcases IsOrdinal.mem_trichotomy β α with hlt | he | hgt
  · exact mem_succ_iff.mpr (Or.inr hlt)
  · exact mem_succ_iff.mpr (Or.inl he)
  · obtain ⟨k, hk, hinc⟩ := h.2.1 α hα β hβκ hgt
    have hbad (n : V) (hn : n ∈ (ω : V)) (hmn : m ⊆ n) (hkn : k ⊆ n) : False :=
      mem_irrefl (g ‘ n) (hbound n hn _ (hinc n hn hkn _ (hdom n hn hmn)))
    have : IsOrdinal m := IsOrdinal.ω.of_mem hm
    have : IsOrdinal k := IsOrdinal.ω.of_mem hk
    rcases IsOrdinal.subset_or_supset m k with hmk | hkm
    · exact (hbad k hk hmk (subset_refl k)).elim
    · exact (hbad m hm (subset_refl m) hkm).elim

theorem IsNatDominatingScale.bounded_indices_null {F κ g I : V}
    (h : IsNatDominatingScale F κ) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hg : g ∈ (ω : V) ^ (ω : V)) (hI : IsCardinalCompleteIdealOn I κ κ)
    (hs : ∀ x ∈ κ, ({x} : V) ∈ I) (hAC : HasChoice V) :
    scaleBoundedIndices F κ g ∈ I := by
  obtain ⟨α, hα, hsub⟩ := h.bounded_indices_subset_initial hκ.1 hg
  have hsa := (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω).succ_mem hα
  have hle := cardLE_of_subset (hκ.1.transitive _ hsa)
  have hsmall : succ α <# κ := ⟨hle, fun hh ↦ hκ.2 _ hsa ⟨hle, hh⟩⟩
  exact hI.1.downward _ (hI.small_set_mem hAC hs (hκ.1.transitive _ hsa) hsmall) _ hsub

/-- Every pointwise-bounded subfamily of a dominating scale has measure zero. -/
theorem IsNatDominatingScale.bounded_indices_measure_zero {F κ μ g : V}
    (h : IsNatDominatingScale F κ) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hp : IsProbabilityMeasureOn μ (℘ κ) κ) (hn : IsNontrivialMeasureOn μ (℘ κ) κ)
    (hc : IsCardinalAdditiveMeasureOn μ (℘ κ) κ κ)
    (hg : g ∈ (ω : V) ^ (ω : V)) (hAC : HasChoice V) :
    μ ‘ (scaleBoundedIndices F κ g) = realZero := by
  have hpos : μ ‘ κ ≠ realZero := by rw [hp.2]; exact realOne_ne_realZero
  exact (mem_measureNullIdeal.mp (h.bounded_indices_null hκ hω hg
    (hc.nullIdeal_cardinalComplete hκ hpos)
    (fun x hx ↦ mem_measureNullIdeal.mpr
      ⟨fun _ hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx, (hn.2 x hx).2⟩) hAC)).2

/-- A positive finite measure gives positive mass to a pointwise-bounded subfamily of any
internally indexed family of sequences in `ω ^ ω`. -/
theorem IsMeasureOn.exists_positive_bounded_subfamily {μ X F : V}
    (h : IsMeasureOn μ (℘ X) X) (hpos : μ ‘ X ≠ realZero)
    (hF : F ∈ ((ω : V) ^ (ω : V)) ^ X) (hAC : HasChoice V) :
    ∃ g ∈ (ω : V) ^ (ω : V), μ ‘ (scaleBoundedIndices F X g) ≠ realZero := by
  have htotal := (h.positive_iff_ne_zero (mem_power_iff.mpr (subset_refl X))).mpr hpos
  obtain ⟨a, _, s, hsum, hlt, ha⟩ := hAC.exists_positive_summable_budget htotal
  obtain ⟨g, hg, hcuts⟩ := h.exists_coordinate_cutoffs hF ha hAC
  have heDef : ℒₛₑₜ-function₁[V] (fun n ↦ natCoordinateTail F X n (g ‘ n)) := by zdef
  have heMap : ∀ n ∈ (ω : V), natCoordinateTail F X n (g ‘ n) ∈ ℘ X := fun _ _ ↦
    mem_power_iff.mpr fun _ hx ↦ (mem_natCoordinateTail.mp hx).1
  let e := graphOfDefinable ω (℘ X) (fun n ↦ natCoordinateTail F X n (g ‘ n)) heDef
  have he : e ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function heDef heMap
  have hev (n : V) (hn : n ∈ (ω : V)) : e ‘ n = natCoordinateTail F X n (g ‘ n) :=
    value_graphOfDefinable heDef heMap hn
  have hpositive : μ ‘ (X \ ⋃ˢ (range e)) ≠ realZero :=
    h.positive_outside_summable_union he hsum (fun n hn ↦ by
      rw [hev n hn]
      exact realLE_of_realLT (hcuts n hn)) hlt
  refine ⟨g, hg, fun hzero ↦ hpositive ?_⟩
  apply h.null_of_subset
    (mem_power_iff.mpr (show scaleBoundedIndices F X g ⊆ X from
      fun _ hx ↦ (mem_scaleBoundedIndices.mp hx).1))
    (mem_power_iff.mpr (show X \ ⋃ˢ (range e) ⊆ X from fun _ hx ↦ (mem_sdiff_iff.mp hx).1))
    ?_ hzero
  intro x hx
  obtain ⟨hxX, hxout⟩ := mem_sdiff_iff.mp hx
  refine mem_scaleBoundedIndices.mpr ⟨hxX, fun n hn ↦ ?_⟩
  have hmem : (F ‘ x) ‘ n ∈ g ‘ n := by
    by_contra hh
    have htail := mem_natCoordinateTail.mpr ⟨hxX, hh⟩
    exact hxout (mem_sUnion_iff.mpr ⟨e ‘ n, value_mem_range he hn, (hev n hn).symm ▸ htail⟩)
  have hgn := range_subset_of_mem_function hg _ (value_mem_range hg hn)
  exact (IsOrdinal.ω.of_mem hgn).transitive _ hmem

/-- A cardinal carrying a dominating scale in `ω ^ ω` is not real-valued measurable. -/
theorem IsNatDominatingScale.not_realValuedMeasurable {F κ : V}
    (h : IsNatDominatingScale F κ) (hAC : HasChoice V) :
    ¬ IsRealValuedMeasurableCardinal κ := by
  intro hm
  obtain ⟨μ, hp, hn, hc⟩ := hm.2.2
  have hpos : μ ‘ κ ≠ realZero := by rw [hp.2]; exact realOne_ne_realZero
  obtain ⟨g, hg, hpositive⟩ := hp.1.exists_positive_bounded_subfamily hpos h.1 hAC
  exact hpositive (h.bounded_indices_measure_zero hm.1 (hm.1.1.transitive _ hm.2.1) hp hn hc hg hAC)

/-- Diagonal strict eventual domination of an at-most-countable family in `ω ^ ω`. -/
theorem exists_nat_eventual_strict_bound (hAC : HasChoice V) {H : V}
    (hH : H ⊆ (ω : V) ^ (ω : V)) (hc : H ≤# (ω : V)) :
    ∃ g ∈ (ω : V) ^ (ω : V), ∀ f ∈ H, NatEventuallyLT f g := by
  obtain ⟨e, he, hi⟩ := hc
  have hBound : ∀ n ∈ (ω : V), ∃ k ∈ (ω : V),
      ∀ f ∈ H, e ‘ f ∈ n → f ‘ n ∈ k := by
    intro n hn
    have hvDef : ℒₛₑₜ-function₁[V] (fun f ↦ f ‘ n) := by zdef
    have hvMap : ∀ f ∈ H, f ‘ n ∈ (ω : V) := fun f hf ↦
      range_subset_of_mem_function (hH f hf) _ (value_mem_range (hH f hf) hn)
    let v := graphOfDefinable H ω (fun f ↦ f ‘ n) hvDef
    have hv : v ∈ (ω : V) ^ H := graphOfDefinable_mem_function hvDef hvMap
    have hFin := (codedInitialFamily_finite he hi hn).image_of_mem_function hv
      (show codedInitialFamily e H n ⊆ H from sep_subset)
    obtain ⟨k, hk, hVk⟩ := hFin.bounded_in_omega (image_subset_of_mem_function hv)
    refine ⟨k, hk, fun f hf hef ↦ hVk _ ?_⟩
    exact mem_image_iff.mpr ⟨f, mem_codedInitialFamily.mpr ⟨hf, hef⟩,
      kpair_mem_graphOfDefinable_iff.mpr ⟨hf, hvMap f hf, rfl⟩⟩
  obtain ⟨g, hg, hgs⟩ := hAC.select_definable_relation ω ω
    (fun n k ↦ ∀ f ∈ H, e ‘ f ∈ n → f ‘ n ∈ k) (by zdef) hBound
  refine ⟨g, hg, fun f hf ↦ ?_⟩
  have hef := range_subset_of_mem_function he _ (value_mem_range he hf)
  exact ⟨succ (e ‘ f), ω_succ_closed hef, fun n hn hmn ↦
    hgs n hn f hf (hmn _ (mem_succ_self _))⟩

/-- An `ω₁`-enumeration of Baire space yields a dominating scale of length `ω₁`. -/
theorem exists_natDominatingScale_of_enumeration (hAC : HasChoice V) {e : V}
    (he : e ∈ ((ω : V) ^ (ω : V)) ^ hartogs (ω : V))
    (honto : range e = (ω : V) ^ (ω : V)) :
    ∃ F, IsNatDominatingScale F (hartogs (ω : V)) := by
  let M : V := (ω : V) ^ (ω : V)
  let θ : V := hartogs (ω : V)
  let D : V := sep (℘ M) (fun H ↦ H ≤# (ω : V)) (by zdef)
  obtain ⟨q, hq, hqs⟩ := hAC.select_definable_relation D M
    (fun H g ↦ ∀ f ∈ H, NatEventuallyLT f g) (by zdef) fun H hH ↦ by
      obtain ⟨hsub, hc⟩ := mem_sep_iff.mp hH
      exact exists_nat_eventual_strict_bound hAC (mem_power_iff.mp hsub) hc
  let H : V → V := fun r ↦ insert (e ‘ (domain r)) (range r)
  let Step : V → V := fun r ↦ q ‘ (H r)
  have hSmall (i : V) (hi : i ∈ θ) (r : V) (hr : r ∈ M ^ i) : H r ∈ D := by
    have hev : e ‘ i ∈ M := range_subset_of_mem_function he _ (value_mem_range he hi)
    have hdom := domain_eq_of_mem_function hr
    refine mem_sep_iff.mpr ⟨mem_power_iff.mpr fun f hf ↦ ?_, ?_⟩
    · rcases mem_insert.mp hf with hf | hf
      · rw [hf, hdom]
        exact hev
      · exact range_subset_of_mem_function hr f hf
    · exact hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
        ((IsFinite.singleton _).cardLE_of_omega_subset (subset_refl _))
        ((hAC.range_cardLE hr).trans (cardLE_of_mem_hartogs hi))
  obtain ⟨F, hF, hStep⟩ := exists_exact_bounded_ordinal_recursion Step
    (by dsimp [Step, H]; zdef) (hartogs_isOrdinal (ω : V)) fun i hi r hr ↦
      range_subset_of_mem_function hq _ (value_mem_range hq (hSmall i hi r hr))
  have hStage (i : V) (hi : i ∈ θ) :
      ∀ f ∈ H (F ↾ i), NatEventuallyLT f (F ‘ i) := by
    rw [hStep i hi]
    exact hqs _ (hSmall i hi _ (restrict_mem_function_of_subset hF
      ((hartogs_isOrdinal (ω : V)).transitive _ hi)))
  refine ⟨F, hF, fun i hi j hj hij ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨y, _, hiy⟩ := exists_of_mem_function hF i hi
    have hm : F ‘ i ∈ range (F ↾ j) :=
      (value_eq_of_kpair_mem hF hiy).symm ▸
        mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨hiy, hij⟩)
    obtain ⟨n, hn, hlt⟩ := hStage j hj _ (mem_insert.mpr (Or.inr hm))
    refine ⟨n, hn, fun k hk hnk ↦ ?_⟩
    have hjM := range_subset_of_mem_function hF _ (value_mem_range hF hj)
    exact (IsOrdinal.nat (range_subset_of_mem_function hjM _ (value_mem_range hjM hk))).transitive
      _ (hlt k hk hnk)
  · obtain ⟨i, hig⟩ := mem_range_iff.mp (honto.symm ▸ hg)
    have hi := (mem_of_mem_functions he hig).1
    have hr := restrict_mem_function_of_subset hF ((hartogs_isOrdinal (ω : V)).transitive _ hi)
    refine ⟨i, hi, hStage i hi g (mem_insert.mpr (Or.inl ?_))⟩
    rw [domain_eq_of_mem_function hr]
    exact (value_eq_of_kpair_mem he hig).symm

/-- CH in its bijective form implies an `ω₁`-dominating scale in `ω ^ ω`. -/
theorem exists_natDominatingScale_of_CH (hAC : HasChoice V)
    (hCH : (2 : V) ^ (ω : V) ≋ hartogs (ω : V)) :
    ∃ F, IsNatDominatingScale F (hartogs (ω : V)) := by
  have hB : (ω : V) ^ (ω : V) ≋ hartogs (ω : V) :=
    (function_cardEQ_two_pow_of_subset isCardinal_ω (subset_refl _)
      (IsOrdinal.ω.transitive _ two_mem_ω) (subset_refl _)).trans hCH
  obtain ⟨e, he⟩ := hB.symm.exists_bijective
  exact exists_natDominatingScale_of_enumeration hAC he.mem_function he.range_eq

end FFL.FirstOrder.SetTheory
