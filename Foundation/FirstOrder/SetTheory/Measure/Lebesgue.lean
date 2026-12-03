module

public import Foundation.FirstOrder.SetTheory.Descriptive.Analytic
public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Descriptive.PerfectSet
public import Foundation.FirstOrder.SetTheory.Measure.Caratheodory
public import Foundation.FirstOrder.SetTheory.Measure.Outer
public import Foundation.FirstOrder.SetTheory.Measure.RealBox
public import Foundation.FirstOrder.SetTheory.Measure.RealBoxGrid
public import Foundation.FirstOrder.SetTheory.Measure.RealIntervals
public import Foundation.FirstOrder.SetTheory.Measure.Semiring

/-!
# Lebesgue Measure on `ℝⁿ` and `ℝ`, Completion, and Measurability of Analytic Sets

This file constructs finite-dimensional and one-dimensional Lebesgue outer measures and
complete measures inside `𝗭𝗙` + `HasCountableChoice`, proves that the Carathéodory
σ-algebra is the outer-null completion of the Borel σ-algebra, and proves that every
continuous image of Baire space (every analytic set) in `ℝ` is Lebesgue measurable:

- measurability of Suslin operations with outer-null dropouts and of continuous Baire-space
  images under measurable envelopes
  (`IsContinuousMap.exists_measurable_prefix_envelope_scheme`,
  `IsOuterMeasureOn.baireSchemeDropout_measurable`,
  `IsOuterMeasureOn.measurable_suslin_of_null_dropouts`,
  `IsContinuousMap.measurable_range_of_measurable_envelopes`),
- finite-partition additivity, monotonicity, compact inner / open outer approximations, and
  countable cover subadditivity for box volume (`realBox_finite_partition_volume_sum`,
  `realBox_volume_isExtendedFinitePartitionAdditiveOn`, `realBox_volume_mono`,
  `exists_finitelyAdditive_realHalfOpenBoxVolumeFunction`,
  `realBox_volume_hasCompactInnerApproximations`, `realBox_volume_hasOpenOuterApproximations`,
  `realBox_compact_cover_volume_le`, `realBox_finite_cover_volume_le`,
  `realBox_volume_isExtendedCoverSubadditiveOn`),
- Lebesgue outer measure, induced complete measure, and σ-finite Borel measure on `ℝⁿ`
  (`exists_realBox_coverOuterMeasure_and_inducedMeasure`,
  `exists_sigmaFinite_realBox_generatedMeasure`, `exists_sigmaFinite_realBox_borelMeasure`,
  `exists_realBox_coverOuterMeasure_withCompletion`,
  `IsOuterMeasureOn.measurable_iff_realBox_borelNullSandwich`,
  `IsOuterMeasureOn.realBox_borelNullCompletion_eq_measurableSets`,
  `exists_realBox_LebesgueOuterMeasure_withBorelEnvelopes`),
- one-dimensional Lebesgue outer measure and complete measure on `ℝ` via pullback along
  `realLineEmbedding` (`exists_realLine_LebesgueOuterMeasure`, `exists_realLine_LebesgueMeasure`,
  `exists_realLine_LebesgueOuterMeasure_withMeasurableEnvelopes`),
- Lebesgue measurability of all continuous Baire-space images (analytic sets) in `ℝ`
  (`exists_realLine_LebesgueOuterMeasure_measurable_baireImages`,
  `exists_realLine_LebesgueMeasure_measurable_baireImages`).

## References

- [Jec03] T. Jech, *Set Theory*, Springer Monographs in Mathematics, 2003.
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

/-! ### Measurability of continuous Baire-space images via measurable envelopes -/

/-- A prefix image has a measurable envelope inside its canonical closed prefix image. -/
theorem IsContinuousMap.exists_measurable_prefix_envelope_scheme {f T ν : V}
    (hf : IsContinuousMap f (baireSpace : V) T) (hT : IsTopologicalSpace T)
    (hν : IsOuterMeasureOn ν (Topology.space T)) (hCC : HasCountableChoice V)
    (hClosedMeas : ∀ C, IsClosed T C → IsOuterMeasureMeasurable ν (Topology.space T) C)
    (hEnvelope : ∀ A ⊆ Topology.space T, ∃ U, A ⊆ U ∧
      IsOuterMeasureMeasurable ν (Topology.space T) U ∧
      ∀ D, IsOuterMeasureMeasurable ν (Topology.space T) D → D ⊆ U \ A → ν ‘ D = realZero) :
    ∃ G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V),
      (∀ p ∈ (denseSequencePrefixParameters : V),
        IsOuterMeasureMeasurable ν (Topology.space T) (G ‘ p)) ∧
      (∀ p ∈ (denseSequencePrefixParameters : V), bairePrefixImage f p ⊆ G ‘ p) ∧
      (∀ p ∈ (denseSequencePrefixParameters : V),
        G ‘ p ⊆ closure T (bairePrefixImage f p)) ∧
      ∀ p ∈ (denseSequencePrefixParameters : V), ∀ D,
        IsOuterMeasureMeasurable ν (Topology.space T) D →
        D ⊆ (G ‘ p) \ bairePrefixImage f p → ν ‘ D = realZero := by
  let R : V → V → Prop := fun p U ↦ bairePrefixImage f p ⊆ U ∧
    U ⊆ closure T (bairePrefixImage f p) ∧
    ∀ D, IsOuterMeasureMeasurable ν (Topology.space T) D →
      D ⊆ U \ bairePrefixImage f p → ν ‘ D = realZero
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; zdef
  have hImageSpace p : bairePrefixImage f p ⊆ Topology.space T :=
    image_subset_of_mem_function hf.1
  obtain ⟨G, hGMeas, hChosen⟩ := hCC.select_definable_relation
    (Y := outerMeasureMeasurableSets ν (Topology.space T))
    denseSequencePrefixParameters_cardLE_omega R hR (by
      intro p _hp
      obtain ⟨U, hAU, hU, hMinimal⟩ := hEnvelope _ (hImageSpace p)
      refine ⟨U ∩ closure T (bairePrefixImage f p),
        mem_outerMeasureMeasurableSets.mpr
          (hU.inter hν (hClosedMeas _ (closure_isClosed hT))), ?_, ?_, ?_⟩
      · intro x hx
        exact mem_inter_iff.mpr ⟨hAU x hx, subset_closure hT (hImageSpace p) x hx⟩
      · exact fun _x hx ↦ (mem_inter_iff.mp hx).2
      · intro D hD hSub
        apply hMinimal D hD
        intro x hx
        obtain ⟨hxU, hxNot⟩ := mem_sdiff_iff.mp (hSub x hx)
        exact mem_sdiff_iff.mpr ⟨(mem_inter_iff.mp hxU).1, hxNot⟩)
  have hG : G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V) :=
    mem_function_of_mem_function_of_subset hGMeas (fun U hU ↦
      mem_power_iff.mpr (mem_outerMeasureMeasurableSets.mp hU).1)
  exact ⟨G, hG,
    fun p hp ↦ mem_outerMeasureMeasurableSets.mp
      (range_subset_of_mem_function hGMeas _ (value_mem_range hGMeas hp)),
    fun p hp ↦ (hChosen p hp).1,
    fun p hp ↦ (hChosen p hp).2.1,
    fun p hp ↦ (hChosen p hp).2.2⟩

/-- A measurable scheme has measurable child unions and dropouts. -/
theorem IsOuterMeasureOn.baireSchemeDropout_measurable {ν X G p : V}
    (hν : IsOuterMeasureOn ν X)
    (hG : G ∈ (℘ X) ^ (denseSequencePrefixParameters : V))
    (hMeas : ∀ q ∈ (denseSequencePrefixParameters : V), IsOuterMeasureMeasurable ν X (G ‘ q))
    (hp : p ∈ (denseSequencePrefixParameters : V)) :
    IsOuterMeasureMeasurable ν X (baireSchemeDropout X G p) := by
  obtain ⟨c, hc, hValue, hUnion⟩ := exists_baireSchemeChild_family hG hp
  have hUnionMeas : IsOuterMeasureMeasurable ν X (⋃ˢ range c) := by
    apply mem_outerMeasureMeasurableSets.mp
    apply hν.measurableSets_isSigmaAlgebra.2 (range c) ?_
      (range_cardLE_omega_of_mem_function_of_cardLE_omega hc (CardLE.refl (ω : V)))
    intro C hC
    obtain ⟨k, hkC⟩ := mem_range_iff.mp hC
    have hk := (mem_of_mem_functions hc hkC).1
    rw [← value_eq_of_kpair_mem hc hkC, hValue k hk]
    exact mem_outerMeasureMeasurableSets.mpr (hMeas _ (baireSchemeChild_mem hp hk))
  rw [hUnion] at hUnionMeas
  exact mem_outerMeasureMeasurableSets.mp (hν.measurableSets_isAlgebra.diff_mem
    (mem_outerMeasureMeasurableSets.mpr (hMeas p hp))
    (mem_outerMeasureMeasurableSets.mpr hUnionMeas))

/-- A measurable countable-prefix scheme with outer-null dropouts has a measurable
Suslin operation. -/
theorem IsOuterMeasureOn.measurable_suslin_of_null_dropouts {ν X G : V}
    (hν : IsOuterMeasureOn ν X)
    (hG : G ∈ (℘ X) ^ (denseSequencePrefixParameters : V))
    (hMeas : ∀ p ∈ (denseSequencePrefixParameters : V), IsOuterMeasureMeasurable ν X (G ‘ p))
    (hNull : ∀ p ∈ (denseSequencePrefixParameters : V),
      ν ‘ (baireSchemeDropout X G p) = realZero) :
    IsOuterMeasureMeasurable ν X (suslinOperation X G) := by
  classical
  obtain ⟨D, hD, hValue, hUnion⟩ := exists_baireSchemeDropout_family hG
  have hUnionNull : ν ‘ (⋃ˢ range D) = realZero := by
    apply hν.null_countable_sUnion (range_subset_of_mem_function hD)
      (range_cardLE_omega_of_mem_function_of_cardLE_omega hD
        denseSequencePrefixParameters_cardLE_omega)
    intro C hC
    obtain ⟨p, hpC⟩ := mem_range_iff.mp hC
    have hp := (mem_of_mem_functions hD hpC).1
    rw [← value_eq_of_kpair_mem hD hpC, hValue p hp]
    exact hNull p hp
  have hNNull : ν ‘ (baireSchemeDropoutUnion X G) = realZero := by
    rwa [hUnion] at hUnionNull
  have hNX : baireSchemeDropoutUnion X G ⊆ X := sep_subset
  have hRoot := hMeas _ baireSchemeRoot_mem
  have hNMeas := hν.measurable_of_value_zero hNX hNNull
  have hLowerMeas : IsOuterMeasureMeasurable ν X
      ((G ‘ (baireSchemeRoot : V)) \ baireSchemeDropoutUnion X G) :=
    mem_outerMeasureMeasurableSets.mp (hν.measurableSets_isAlgebra.diff_mem
      (mem_outerMeasureMeasurableSets.mpr hRoot)
      (mem_outerMeasureMeasurableSets.mpr hNMeas))
  have hBelow :
      (G ‘ (baireSchemeRoot : V)) \ baireSchemeDropoutUnion X G ⊆ suslinOperation X G := by
    intro x hx
    obtain ⟨hxRoot, hxNot⟩ := mem_sdiff_iff.mp hx
    by_contra hxNotSuslin
    exact hxNot (baireScheme_root_sdiff_suslin_subset_dropouts hG x
      (mem_sdiff_iff.mpr ⟨hxRoot, hxNotSuslin⟩))
  have hAbove : suslinOperation X G ⊆ G ‘ (baireSchemeRoot : V) := by
    intro x hx
    obtain ⟨_, c, _, hAlong⟩ := mem_sep_iff.mp hx
    have hZero : c ↾ (0 : V) = ∅ := by
      ext z
      simp only [mem_restrict_iff, zero_def, not_mem_empty, false_and, exists_false, and_false]
    simpa only [baireSchemeRoot, hZero] using hAlong 0 zero_mem_ω
  apply hν.measurable_of_null_sandwich hLowerMeas hRoot.1 hBelow hAbove
  apply hν.value_zero_of_subset_null hNX ?_ hNNull
  intro x hx
  obtain ⟨hxRoot, hxNotLower⟩ := mem_sdiff_iff.mp hx
  by_contra hxNotN
  exact hxNotLower (mem_sdiff_iff.mpr ⟨hxRoot, hxNotN⟩)

/-- Continuous Baire-space images are measurable for any outer measure whose closed sets are
measurable and whose subsets admit measurable envelopes. -/
theorem IsContinuousMap.measurable_range_of_measurable_envelopes {f T ν : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hν : IsOuterMeasureOn ν (Topology.space T)) (hCC : HasCountableChoice V)
    (hClosedMeas : ∀ C, IsClosed T C → IsOuterMeasureMeasurable ν (Topology.space T) C)
    (hEnvelope : ∀ A ⊆ Topology.space T, ∃ U, A ⊆ U ∧
      IsOuterMeasureMeasurable ν (Topology.space T) U ∧
      ∀ D, IsOuterMeasureMeasurable ν (Topology.space T) D → D ⊆ U \ A → ν ‘ D = realZero) :
    IsOuterMeasureMeasurable ν (Topology.space T) (range f) := by
  obtain ⟨G, hG, hMeas, hLower, hUpper, hMinimal⟩ :=
    hf.exists_measurable_prefix_envelope_scheme hT hν hCC hClosedMeas hEnvelope
  have hFun : f ∈ (Topology.space T) ^ ((ω : V) ^ (ω : V)) := by
    simpa only [baireSpace_carrier_eq] using hf.1
  have hNull : ∀ p ∈ (denseSequencePrefixParameters : V),
      ν ‘ (baireSchemeDropout (Topology.space T) G p) = realZero := by
    intro p hp
    apply hMinimal p hp _ (hν.baireSchemeDropout_measurable hG hMeas hp)
    intro x hx
    obtain ⟨hxG, hxNotChild⟩ := mem_sdiff_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hxG, fun hxImage ↦
      hxNotChild (bairePrefixImage_subset_childUnion hFun hp hLower x hxImage)⟩
  have hMeasSuslin := hν.measurable_suslin_of_null_dropouts hG hMeas hNull
  have hEq := hf.suslinOperation_eq_range_of_prefix_images hT hHaus hG hLower hUpper
  exact hEq ▸ hMeasSuslin

/-! ### Finite additivity, regularity approximations, and cover subadditivity for box volume -/

/-- Half-open box volume is additive on arbitrary finite disjoint partitions. -/
theorem realBox_finite_partition_volume_sum {n C H μ : V}
    (hn : n ∈ (ω : V)) (hC : C ∈ realHalfOpenBoxes n)
    (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    HasIndexedExtendedSum (μ ↾ H) H (μ ‘ C) := by
  have hRestriction := restrict_mem_function_of_mapsTo hμ hH.1 (fun D hD ↦
    range_subset_of_mem_function hμ _ (value_mem_range hμ (hH.1 D hD)))
  obtain ⟨s, hs⟩ := exists_indexedExtendedSum hRestriction
  have hAll : insert C H ⊆ realHalfOpenBoxes n := by
    intro A hA
    rcases mem_insert.mp hA with rfl | hA
    · exact hC
    · exact hH.1 A hA
  obtain ⟨K, hKF, hCuts, hEndpoints⟩ := exists_realBox_partition_endpoint_cuts hn
    (by change IsFinite (({C} : V) ∪ H); exact (IsFinite.singleton C).union hH.2.1) hAll
  have hCS : HasRealBoxEndpointSupport n K C :=
    hEndpoints C (mem_insert.mpr (Or.inl rfl))
  have hHS : ∀ A ∈ H, HasRealBoxEndpointSupport n K A :=
    fun A hA ↦ hEndpoints A (mem_insert.mpr (Or.inr hA))
  obtain ⟨G, hG, hGSep, hGSum, hGS⟩ :=
    exists_realBox_supported_volume_grid_partition hn hC hKF hCuts hCS hμ hEmpty hMass
  obtain ⟨F, hF, hFSep, hFSum, hFS⟩ :=
    exists_realBox_supported_volume_grid_refinement hn hH hKF hCuts hHS hμ hEmpty hMass hs
  have hEq := realBox_supported_grids_sum_eq hG hF hGS hFS hGSep hFSep
    hμ hEmpty hGSum hFSum
  exact hEq.symm ▸ hs

/-- The volume assignment is finitely partition-additive on the box semiring. -/
theorem realBox_volume_isExtendedFinitePartitionAdditiveOn {n μ : V}
    (hn : n ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    IsExtendedFinitePartitionAdditiveOn μ (realHalfOpenBoxes n) := by
  refine ⟨hEmpty, ?_⟩
  intro C hC H hHB hHF hHU hHD
  exact realBox_finite_partition_volume_sum hn hC ⟨hHB, hHF, hHU, hHD⟩ hμ hEmpty hMass

/-- Volume is monotone between half-open boxes. -/
theorem realBox_volume_mono {n μ C A : V}
    (hn : n ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b)
    (hC : C ∈ realHalfOpenBoxes n) (hA : A ∈ realHalfOpenBoxes n)
    (hCA : C ⊆ A) : extendedNonnegativeRealLE (μ ‘ C) (μ ‘ A) :=
  (realBox_volume_isExtendedFinitePartitionAdditiveOn hn hμ hEmpty hMass).source_mono
    (realHalfOpenBoxes_isSemiring hn) hμ hC hA hCA

/-- There is an internal, finite-valued, nonnegative volume function on the box semiring
satisfying arbitrary finite-partition additivity. -/
theorem exists_finitelyAdditive_realHalfOpenBoxVolumeFunction {n : V}
    (hn : n ∈ (ω : V)) :
    ∃ μ, μ ∈ (reals : V) ^ realHalfOpenBoxes n ∧
      μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n ∧
      (∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
        μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) ∧
      IsExtendedFinitePartitionAdditiveOn μ (realHalfOpenBoxes n) := by
  obtain ⟨μ, hμ, hEmpty, hMass, hNonneg⟩ := exists_realHalfOpenBoxVolumeFunction hn
  have hExtended : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n := by
    apply mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function hμ)
    intro r hr
    obtain ⟨C, hC, hValue⟩ := function_range_preimage hμ hr
    exact mem_extendedNonnegativeReals.mpr (Or.inr (hValue ▸ hNonneg C hC))
  exact ⟨μ, hμ, hExtended, hMass,
    realBox_volume_isExtendedFinitePartitionAdditiveOn hn hExtended hEmpty hMass⟩

private theorem finite_mass_le_add_error {x y ε : V}
    (hx : x ∈ (extendedNonnegativeReals : V))
    (hy : y ∈ (extendedNonnegativeReals : V)) (hyR : y ∈ (reals : V))
    (hε : realLT realZero ε) (hBound : realLT x (realAdd y ε)) :
    extendedNonnegativeRealLE x (extendedNonnegativeRealAdd y ε) := by
  have hεE : ε ∈ (extendedNonnegativeReals : V) :=
    mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT hε))
  refine ⟨hx, extendedNonnegativeRealAdd_mem hy hεE, ?_⟩
  rw [extendedNonnegativeRealAdd_eq_realAdd hyR hε.2.1]
  exact (realLE_of_realLT hBound).2.2

/-- Any extended-valued source agreeing with real box volume has compact inner approximations. -/
theorem realBox_volume_hasCompactInnerApproximations {μ n : V}
    (hn : n ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    HasCompactInnerApproximations μ (realHalfOpenBoxes n)
      (topologicalPower (realMetricTopologicalSpace : V) n) := by
  classical
  intro C hC ε hε
  by_cases hCe : C = ∅
  · subst C
    refine ⟨∅, realHalfOpenBoxes_empty_mem n, ∅, IsCompactSubset.empty _,
      empty_subset _, empty_subset _, ?_⟩
    have hZero := range_subset_of_mem_function hμ _
      (value_mem_range hμ (realHalfOpenBoxes_empty_mem n))
    have hZeroR : μ ‘ (∅ : V) ∈ (reals : V) := by
      rw [hEmpty]
      exact realZero_mem_reals
    apply finite_mass_le_add_error hZero hZero hZeroR hε
    rw [hEmpty, realAdd_zero_left hε.2.1]
    exact hε
  · rcases mem_realHalfOpenBoxes.mp hC with hEmptyC | ⟨a, ha, b, hb, rfl⟩
    · exact False.elim (hCe hEmptyC)
    obtain ⟨u, hu, hInner, hInside, hVolume⟩ :=
      exists_realHalfOpenBox_inner_volume_approximation hn ha hb hCe hε
    have hE : realHalfOpenBox n a u ∈ realHalfOpenBoxes n :=
      mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, u, hu, rfl⟩)
    refine ⟨realHalfOpenBox n a u, hE, realClosedBox n a u,
      realClosedBox_isCompactSubset hn ha hu, hInner, hInside, ?_⟩
    have hOld := range_subset_of_mem_function hμ _ (value_mem_range hμ hC)
    have hNew := range_subset_of_mem_function hμ _ (value_mem_range hμ hE)
    have hNewR : μ ‘ (realHalfOpenBox n a u) ∈ (reals : V) := by
      rw [hMass a ha u hu]
      exact realBoxVolume_mem_reals hn ha hu
    apply finite_mass_le_add_error hOld hNew hNewR hε
    rw [hMass a ha b hb, hMass a ha u hu]
    exact hVolume

/-- Any source agreeing with real box volume has open outer approximations. -/
theorem realBox_volume_hasOpenOuterApproximations {μ n : V}
    (hn : n ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    HasOpenOuterApproximations μ (realHalfOpenBoxes n)
      (topologicalPower (realMetricTopologicalSpace : V) n) := by
  classical
  intro C hC ε hε
  by_cases hCe : C = ∅
  · subst C
    refine ⟨∅, realHalfOpenBoxes_empty_mem n, ∅,
      (topologicalPower_isTopologicalSpace (realMetricTopologicalSpace : V) n).empty_mem_topology,
      empty_subset _, empty_subset _, ?_⟩
    have hZero := range_subset_of_mem_function hμ _
      (value_mem_range hμ (realHalfOpenBoxes_empty_mem n))
    have hZeroR : μ ‘ (∅ : V) ∈ (reals : V) := by
      rw [hEmpty]
      exact realZero_mem_reals
    apply finite_mass_le_add_error hZero hZero hZeroR hε
    rw [hEmpty, realAdd_zero_left hε.2.1]
    exact hε
  · rcases mem_realHalfOpenBoxes.mp hC with hEmptyC | ⟨a, ha, b, hb, rfl⟩
    · exact False.elim (hCe hEmptyC)
    obtain ⟨l, hl, hInside, hOuter, hVolume⟩ :=
      exists_realHalfOpenBox_outer_volume_approximation hn ha hb hCe hε
    have hF : realHalfOpenBox n l b ∈ realHalfOpenBoxes n :=
      mem_realHalfOpenBoxes.mpr (Or.inr ⟨l, hl, b, hb, rfl⟩)
    refine ⟨realHalfOpenBox n l b, hF, realOpenBox n l b,
      realOpenBox_mem_topology hn, hInside, hOuter, ?_⟩
    have hOld := range_subset_of_mem_function hμ _ (value_mem_range hμ hC)
    have hNew := range_subset_of_mem_function hμ _ (value_mem_range hμ hF)
    have hOldR : μ ‘ (realHalfOpenBox n a b) ∈ (reals : V) := by
      rw [hMass a ha b hb]
      exact realBoxVolume_mem_reals hn ha hb
    apply finite_mass_le_add_error hNew hOld hOldR hε
    rw [hMass l hl b hb, hMass a ha b hb]
    exact hVolume

/-- Compactness bound for box volume against open subsets of a countable box cover. -/
theorem realBox_compact_cover_volume_le {n μ a b E f g c s : V}
    (hn : n ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ l ∈ realCoordinateSpace n, ∀ u ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n l u) = realBoxVolume n l u)
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hE : E ∈ realHalfOpenBoxes n) (hInside : E ⊆ realClosedBox n a b)
    (hf : f ∈ (realHalfOpenBoxes n) ^ (ω : V))
    (hg : g ∈ (Topology.topology
      (topologicalPower (realMetricTopologicalSpace : V) n)) ^ (ω : V))
    (hContain : ∀ i ∈ (ω : V), g ‘ i ⊆ f ‘ i)
    (hCover : realClosedBox n a b ⊆ ⋃ˢ range g)
    (hs : HasExtendedNonnegativeSum c s)
    (hTerms : ∀ i ∈ (ω : V), c ‘ i = μ ‘ (f ‘ i)) :
    extendedNonnegativeRealLE (μ ‘ E) s :=
  (realBox_volume_isExtendedFinitePartitionAdditiveOn hn hμ hEmpty hMass).compact_cover_le
    (realHalfOpenBoxes_isSemiring hn) hμ hE
    (realClosedBox_isCompactSubset hn ha hb) hInside hf hg hContain hCover hs hTerms

/-- A finite, possibly overlapping box cover bounds the volume of a box. -/
theorem realBox_finite_cover_volume_le {n μ C H t : V}
    (hn : n ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b)
    (hC : C ∈ realHalfOpenBoxes n) (hH : IsFinite H)
    (hHB : H ⊆ realHalfOpenBoxes n) (hCover : C ⊆ ⋃ˢ H)
    (ht : HasIndexedExtendedSum (μ ↾ H) H t) :
    extendedNonnegativeRealLE (μ ‘ C) t :=
  (realBox_volume_isExtendedFinitePartitionAdditiveOn hn hμ hEmpty hMass).finite_cover_le
    (realHalfOpenBoxes_isSemiring hn) hμ hC hH hHB hCover ht

/-- Finite-prefix version of the box-cover volume inequality. -/
theorem realBox_finite_cover_volume_le_partialSum {n μ C f a p N : V}
    (hn : n ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ l ∈ realCoordinateSpace n, ∀ u ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n l u) = realBoxVolume n l u)
    (hC : C ∈ realHalfOpenBoxes n) (hf : f ∈ realHalfOpenBoxes n ^ (ω : V))
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, a ‘ i = μ ‘ (f ‘ i)) (hCover : C ⊆ ⋃ˢ (f “ N)) :
    extendedNonnegativeRealLE (μ ‘ C) (p ‘ N) :=
  (realBox_volume_isExtendedFinitePartitionAdditiveOn hn hμ hEmpty hMass).finite_cover_le_partialSum
    (realHalfOpenBoxes_isSemiring hn) hμ hC hf hp hN hTerms hCover

/-- Half-open box volume is countably cover-subadditive under countable choice. -/
theorem realBox_volume_isExtendedCoverSubadditiveOn (hCC : HasCountableChoice V)
    {n μ : V} (hn : n ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    IsExtendedCoverSubadditiveOn μ (realHalfOpenBoxes n) :=
  (realBox_volume_isExtendedFinitePartitionAdditiveOn
      hn hμ hEmpty hMass).cover_subadditive_of_compact_approximations
    hCC (realHalfOpenBoxes_isSemiring hn) hμ
    (realBox_volume_hasCompactInnerApproximations hn hμ hEmpty hMass)
    (realBox_volume_hasOpenOuterApproximations hn hμ hEmpty hMass)

/-! ### Lebesgue outer measure, Borel restriction, completion, and envelopes on `ℝⁿ` -/

/-- Finite-dimensional Lebesgue outer measure and its induced σ-finite complete measure on `ℝⁿ`. -/
theorem exists_realBox_coverOuterMeasure_and_inducedMeasure
    (hCC : HasCountableChoice V) {n : V} (hn : n ∈ (ω : V)) :
    ∃ μ ν η,
      μ ∈ (reals : V) ^ realHalfOpenBoxes n ∧
      μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n ∧
      (∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
        μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) ∧
      IsOuterMeasureOn ν (realCoordinateSpace n) ∧
      (∀ A ⊆ realCoordinateSpace n,
        ν ‘ A = coverOuterMeasureValue μ (realHalfOpenBoxes n) A) ∧
      (∀ A ∈ realHalfOpenBoxes n, IsOuterMeasureMeasurable ν (realCoordinateSpace n) A) ∧
      IsExtendedMeasureOn η (outerMeasureMeasurableSets ν (realCoordinateSpace n))
        (realCoordinateSpace n) ∧
      IsSigmaFiniteOn η (outerMeasureMeasurableSets ν (realCoordinateSpace n))
        (realCoordinateSpace n) ∧
      (∀ A ∈ outerMeasureMeasurableSets ν (realCoordinateSpace n), η ‘ A = ν ‘ A) ∧
      ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
        ν ‘ (realHalfOpenBox n a b) = realBoxVolume n a b ∧
        η ‘ (realHalfOpenBox n a b) = realBoxVolume n a b := by
  obtain ⟨μ, hμReal, hμ, hMass, hAdd⟩ := exists_finitelyAdditive_realHalfOpenBoxVolumeFunction hn
  have hB := realHalfOpenBoxes_isSemiring hn
  have hSub := realBox_volume_isExtendedCoverSubadditiveOn hCC hn hμ hAdd.1 hMass
  obtain ⟨ν, hν, hVal, hAgree, hMeas⟩ :=
    exists_coverOuterMeasure_sourceMeasurable hCC hB hμ hAdd hSub
  obtain ⟨η, hη, _, hηVal⟩ := hν.exists_inducedExtendedMeasure
  have hSource : realHalfOpenBoxes n ⊆ outerMeasureMeasurableSets ν (realCoordinateSpace n) :=
    fun A hA ↦ mem_outerMeasureMeasurableSets.mpr (hMeas A hA)
  have hηAgree : ∀ A ∈ realHalfOpenBoxes n, η ‘ A = μ ‘ A :=
    fun A hA ↦ (hηVal A (hSource A hA)).trans (hAgree A hA)
  have hSigma := (realHalfOpenBoxes_sigmaFinite hn hμReal).mono_of_agreement hSource hηAgree
  refine ⟨μ, ν, η, hμReal, hμ, hMass, hν, hVal, hMeas, hη, hSigma, hηVal, ?_⟩
  intro a ha b hb
  have hBox : realHalfOpenBox n a b ∈ realHalfOpenBoxes n :=
    mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)
  exact ⟨(hAgree _ hBox).trans (hMass a ha b hb),
    (hηAgree _ hBox).trans (hMass a ha b hb)⟩

/-- σ-finite measure on the σ-algebra generated by bounded half-open boxes in `ℝⁿ`. -/
theorem exists_sigmaFinite_realBox_generatedMeasure
    (hCC : HasCountableChoice V) {n : V} (hn : n ∈ (ω : V)) :
    ∃ μ ρ,
      μ ∈ (reals : V) ^ realHalfOpenBoxes n ∧
      μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n ∧
      IsExtendedMeasureOn ρ
        (generatedSigmaAlgebra (realHalfOpenBoxes n) (realCoordinateSpace n))
        (realCoordinateSpace n) ∧
      IsSigmaFiniteOn ρ
        (generatedSigmaAlgebra (realHalfOpenBoxes n) (realCoordinateSpace n))
        (realCoordinateSpace n) ∧
      (∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
        ρ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) ∧
      ∀ A ∈ generatedSigmaAlgebra (realHalfOpenBoxes n) (realCoordinateSpace n),
        ρ ‘ A = coverOuterMeasureValue μ (realHalfOpenBoxes n) A := by
  obtain ⟨μ, hμReal, hμ, hMass, hAdd⟩ := exists_finitelyAdditive_realHalfOpenBoxVolumeFunction hn
  have hSub := realBox_volume_isExtendedCoverSubadditiveOn hCC hn hμ hAdd.1 hMass
  obtain ⟨ρ, hρ, hSigma, hAgree, hVal⟩ := exists_sigmaFiniteSemiringGeneratedMeasureExtension
    hCC (realHalfOpenBoxes_isSemiring hn) hμ hAdd hSub (realHalfOpenBoxes_sigmaFinite hn hμReal)
  refine ⟨μ, ρ, hμReal, hμ, hρ, hSigma, ?_, hVal⟩
  intro a ha b hb
  exact (hAgree _ (mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩))).trans (hMass a ha b hb)

/-- Every Borel set in `ℝⁿ` is Carathéodory measurable once all bounded half-open boxes are. -/
theorem IsOuterMeasureOn.realBox_borelSets_subset_measurable {n ν : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n)) (hn : n ∈ (ω : V))
    (hMeas : ∀ A ∈ realHalfOpenBoxes n,
      IsOuterMeasureMeasurable ν (realCoordinateSpace n) A) :
    borelSets (topologicalPower realMetricTopologicalSpace n) ⊆
      outerMeasureMeasurableSets ν (realCoordinateSpace n) := by
  rw [← realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn]
  exact hν.generatedSigmaAlgebra_subset_measurable hMeas

theorem IsOuterMeasureOn.realBox_borelSets_measurable {n ν A : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n)) (hn : n ∈ (ω : V))
    (hMeas : ∀ D ∈ realHalfOpenBoxes n,
      IsOuterMeasureMeasurable ν (realCoordinateSpace n) D)
    (hA : A ∈ borelSets (topologicalPower realMetricTopologicalSpace n)) :
    IsOuterMeasureMeasurable ν (realCoordinateSpace n) A :=
  mem_outerMeasureMeasurableSets.mp
    (hν.realBox_borelSets_subset_measurable hn hMeas A hA)

theorem IsOuterMeasureOn.exists_realBox_borelRestriction {n ν : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n)) (hn : n ∈ (ω : V))
    (hMeas : ∀ A ∈ realHalfOpenBoxes n,
      IsOuterMeasureMeasurable ν (realCoordinateSpace n) A) :
    ∃ ρ, IsExtendedMeasureOn ρ
      (borelSets (topologicalPower realMetricTopologicalSpace n)) (realCoordinateSpace n) ∧
      ∀ A ∈ borelSets (topologicalPower realMetricTopologicalSpace n), ρ ‘ A = ν ‘ A := by
  have hBorel : IsSigmaAlgebraOfSubsetsOn
      (borelSets (topologicalPower realMetricTopologicalSpace n)) (realCoordinateSpace n) := by
    rw [← realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn]
    exact generatedSigmaAlgebra_isSigmaAlgebra _ _
  have hInside := hν.realBox_borelSets_subset_measurable hn hMeas
  obtain ⟨η, hη, _, hηVal⟩ := hν.exists_inducedExtendedMeasure
  obtain ⟨ρ, hρ, hρVal⟩ := hη.exists_restriction hBorel hInside
  exact ⟨ρ, hρ, fun A hA ↦ (hρVal A hA).trans (hηVal A (hInside A hA))⟩

/-- Every finite real coordinate power carries a σ-finite Borel measure with exact box volumes. -/
theorem exists_sigmaFinite_realBox_borelMeasure
    (hCC : HasCountableChoice V) {n : V} (hn : n ∈ (ω : V)) :
    ∃ μ ρ,
      μ ∈ (reals : V) ^ realHalfOpenBoxes n ∧
      μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n ∧
      IsExtendedMeasureOn ρ
        (borelSets (topologicalPower realMetricTopologicalSpace n)) (realCoordinateSpace n) ∧
      IsSigmaFiniteOn ρ
        (borelSets (topologicalPower realMetricTopologicalSpace n)) (realCoordinateSpace n) ∧
      (∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
        ρ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) ∧
      ∀ A ∈ borelSets (topologicalPower realMetricTopologicalSpace n),
        ρ ‘ A = coverOuterMeasureValue μ (realHalfOpenBoxes n) A := by
  simpa only [realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn] using
    exists_sigmaFinite_realBox_generatedMeasure hCC hn

theorem realBox_outerMeasure_sigmaFinite_of_source_agreement {n μ ν : V}
    (hn : n ∈ (ω : V)) (hμ : μ ∈ (reals : V) ^ realHalfOpenBoxes n)
    (hAgree : ∀ C ∈ realHalfOpenBoxes n, ν ‘ C = μ ‘ C) :
    IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n) :=
  (realHalfOpenBoxes_sigmaFinite hn hμ).mono_of_agreement (subset_refl _) hAgree

theorem IsOuterMeasureOn.exists_realBox_countable_cover_excess_le {n μ ν A ε : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n))
    (hCC : HasCountableChoice V) (hn : n ∈ (ω : V))
    (hVal : ∀ C ⊆ realCoordinateSpace n,
      ν ‘ C = coverOuterMeasureValue μ (realHalfOpenBoxes n) C)
    (hMeas : ∀ C ∈ realHalfOpenBoxes n, IsOuterMeasureMeasurable ν (realCoordinateSpace n) C)
    (hSigma : IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n))
    (hA : IsOuterMeasureMeasurable ν (realCoordinateSpace n) A)
    (hε : realLT realZero ε) :
    ∃ H, H ⊆ realHalfOpenBoxes n ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H ∧
      ⋃ˢ H ∈ borelSets (topologicalPower realMetricTopologicalSpace n) ∧
      IsOuterMeasureMeasurable ν (realCoordinateSpace n) (⋃ˢ H) ∧
      extendedNonnegativeRealLE (ν ‘ (⋃ˢ H \ A)) ε := by
  simpa only [realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn] using
    hν.exists_sigmaFinite_semiring_cover_excess_le hCC hVal
      (realHalfOpenBoxes_isSemiring hn) hMeas hSigma hA hε

theorem IsOuterMeasureOn.exists_realBox_disjoint_cover_excess_le {n μ ν A ε : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n))
    (hCC : HasCountableChoice V) (hn : n ∈ (ω : V))
    (hVal : ∀ C ⊆ realCoordinateSpace n,
      ν ‘ C = coverOuterMeasureValue μ (realHalfOpenBoxes n) C)
    (hMeas : ∀ C ∈ realHalfOpenBoxes n, IsOuterMeasureMeasurable ν (realCoordinateSpace n) C)
    (hSigma : IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n))
    (hA : IsOuterMeasureMeasurable ν (realCoordinateSpace n) A)
    (hε : realLT realZero ε) :
    ∃ D, D ⊆ realHalfOpenBoxes n ∧ D ≤# (ω : V) ∧ A ⊆ ⋃ˢ D ∧
      (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
      ⋃ˢ D ∈ borelSets (topologicalPower realMetricTopologicalSpace n) ∧
      IsOuterMeasureMeasurable ν (realCoordinateSpace n) (⋃ˢ D) ∧
      extendedNonnegativeRealLE (ν ‘ (⋃ˢ D \ A)) ε := by
  simpa only [realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn] using
    hν.exists_sigmaFinite_semiring_disjoint_cover_excess_le hCC hVal
      (realHalfOpenBoxes_isSemiring hn) hMeas hSigma hA hε

/-- Every Carathéodory-measurable set lies between two Borel sets with outer-null gap. -/
theorem IsOuterMeasureOn.exists_realBox_borelNullSandwich {n μ ν A : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n))
    (hCC : HasCountableChoice V) (hn : n ∈ (ω : V))
    (hVal : ∀ C ⊆ realCoordinateSpace n,
      ν ‘ C = coverOuterMeasureValue μ (realHalfOpenBoxes n) C)
    (hMeas : ∀ C ∈ realHalfOpenBoxes n, IsOuterMeasureMeasurable ν (realCoordinateSpace n) C)
    (hSigma : IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n))
    (hA : IsOuterMeasureMeasurable ν (realCoordinateSpace n) A) :
    ∃ L ∈ borelSets (topologicalPower realMetricTopologicalSpace n),
      ∃ U ∈ borelSets (topologicalPower realMetricTopologicalSpace n),
        L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero := by
  simpa only [realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn] using
    hν.exists_semiringGeneratedSigmaNullSandwich hCC hVal
      (realHalfOpenBoxes_isSemiring hn) hMeas hSigma hA

/-- Exact-volume box-cover outer measure on `ℝⁿ` with Borel null sandwiches and disjoint covers. -/
theorem exists_realBox_coverOuterMeasure_withCompletion
    (hCC : HasCountableChoice V) {n : V} (hn : n ∈ (ω : V)) :
    ∃ μ ν,
      μ ∈ (reals : V) ^ realHalfOpenBoxes n ∧
      μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n ∧
      (∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
        μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) ∧
      IsOuterMeasureOn ν (realCoordinateSpace n) ∧
      (∀ C ⊆ realCoordinateSpace n,
        ν ‘ C = coverOuterMeasureValue μ (realHalfOpenBoxes n) C) ∧
      (∀ C ∈ realHalfOpenBoxes n, IsOuterMeasureMeasurable ν (realCoordinateSpace n) C) ∧
      IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n) ∧
      (∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
        ν ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) ∧
      ∀ A, IsOuterMeasureMeasurable ν (realCoordinateSpace n) A →
        (∃ L ∈ borelSets (topologicalPower realMetricTopologicalSpace n),
          ∃ U ∈ borelSets (topologicalPower realMetricTopologicalSpace n),
            L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero) ∧
        ∀ ε, realLT realZero ε →
          ∃ D, D ⊆ realHalfOpenBoxes n ∧ D ≤# (ω : V) ∧ A ⊆ ⋃ˢ D ∧
            (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
            ⋃ˢ D ∈ borelSets (topologicalPower realMetricTopologicalSpace n) ∧
            IsOuterMeasureMeasurable ν (realCoordinateSpace n) (⋃ˢ D) ∧
            extendedNonnegativeRealLE (ν ‘ (⋃ˢ D \ A)) ε := by
  obtain ⟨μ, hμReal, hμ, hMass, hAdd⟩ := exists_finitelyAdditive_realHalfOpenBoxVolumeFunction hn
  have hB := realHalfOpenBoxes_isSemiring hn
  have hSub := realBox_volume_isExtendedCoverSubadditiveOn hCC hn hμ hAdd.1 hMass
  obtain ⟨ν, hν, hVal, hAgree, hMeas⟩ :=
    exists_coverOuterMeasure_sourceMeasurable hCC hB hμ hAdd hSub
  have hSigma := realBox_outerMeasure_sigmaFinite_of_source_agreement hn hμReal hAgree
  refine ⟨μ, ν, hμReal, hμ, hMass, hν, hVal, hMeas, hSigma, ?_, ?_⟩
  · intro a ha b hb
    exact (hAgree _ (mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩))).trans
      (hMass a ha b hb)
  · intro A hA
    exact ⟨hν.exists_realBox_borelNullSandwich hCC hn hVal hMeas hSigma hA,
      fun ε hε ↦ hν.exists_realBox_disjoint_cover_excess_le hCC hn hVal hMeas hSigma hA hε⟩

/-- Carathéodory measurability is equivalent to admitting a Borel null sandwich. -/
theorem IsOuterMeasureOn.measurable_iff_realBox_borelNullSandwich {n μ ν A : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n))
    (hCC : HasCountableChoice V) (hn : n ∈ (ω : V))
    (hVal : ∀ C ⊆ realCoordinateSpace n,
      ν ‘ C = coverOuterMeasureValue μ (realHalfOpenBoxes n) C)
    (hMeas : ∀ C ∈ realHalfOpenBoxes n, IsOuterMeasureMeasurable ν (realCoordinateSpace n) C)
    (hSigma : IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n)) :
    IsOuterMeasureMeasurable ν (realCoordinateSpace n) A ↔
      ∃ L ∈ borelSets (topologicalPower realMetricTopologicalSpace n),
        ∃ U ∈ borelSets (topologicalPower realMetricTopologicalSpace n),
          L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero := by
  have hBorel : IsSigmaAlgebraOfSubsetsOn
      (borelSets (topologicalPower realMetricTopologicalSpace n)) (realCoordinateSpace n) := by
    rw [← realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn]
    exact generatedSigmaAlgebra_isSigmaAlgebra _ _
  exact hν.measurable_iff_sigma_null_sandwich hBorel
    (hν.realBox_borelSets_subset_measurable hn hMeas)
    (fun D hD ↦ hν.exists_realBox_borelNullSandwich hCC hn hVal hMeas hSigma hD)

/-- The Carathéodory σ-algebra of the box-cover outer measure is the outer-null completion of
the Borel σ-algebra on `ℝⁿ`. -/
theorem IsOuterMeasureOn.realBox_borelNullCompletion_eq_measurableSets {n μ ν : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n))
    (hCC : HasCountableChoice V) (hn : n ∈ (ω : V))
    (hVal : ∀ C ⊆ realCoordinateSpace n,
      ν ‘ C = coverOuterMeasureValue μ (realHalfOpenBoxes n) C)
    (hMeas : ∀ C ∈ realHalfOpenBoxes n, IsOuterMeasureMeasurable ν (realCoordinateSpace n) C)
    (hSigma : IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n)) :
    sigmaNullCompletion ν (borelSets (topologicalPower realMetricTopologicalSpace n))
      (realCoordinateSpace n) = outerMeasureMeasurableSets ν (realCoordinateSpace n) := by
  have hBorel : IsSigmaAlgebraOfSubsetsOn
      (borelSets (topologicalPower realMetricTopologicalSpace n)) (realCoordinateSpace n) := by
    rw [← realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn]
    exact generatedSigmaAlgebra_isSigmaAlgebra _ _
  exact hν.sigmaNullCompletion_eq_measurableSets hBorel
    (hν.realBox_borelSets_subset_measurable hn hMeas)
    (fun A hA ↦ hν.exists_realBox_borelNullSandwich hCC hn hVal hMeas hSigma hA)

/-- Every subset of `ℝⁿ` admits a Borel measurable envelope for the σ-finite box-cover
outer measure. -/
theorem IsOuterMeasureOn.exists_realBox_borel_measurable_envelope {n μ ν A : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace n))
    (hCC : HasCountableChoice V) (hn : n ∈ (ω : V))
    (hVal : ∀ E ⊆ realCoordinateSpace n,
      ν ‘ E = coverOuterMeasureValue μ (realHalfOpenBoxes n) E)
    (hMeas : ∀ D ∈ realHalfOpenBoxes n,
      IsOuterMeasureMeasurable ν (realCoordinateSpace n) D)
    (hSigma : IsSigmaFiniteOn ν (realHalfOpenBoxes n) (realCoordinateSpace n))
    (hA : A ⊆ realCoordinateSpace n) :
    ∃ U ∈ borelSets (topologicalPower (realMetricTopologicalSpace : V) n),
      A ⊆ U ∧ IsOuterMeasureMeasurable ν (realCoordinateSpace n) U ∧
        ∀ D, IsOuterMeasureMeasurable ν (realCoordinateSpace n) D →
          D ⊆ U \ A → ν ‘ D = realZero := by
  simpa only [realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hn] using
    hν.exists_sigmaFinite_source_measurable_envelope hCC hVal
      (realHalfOpenBoxes_isSemiring hn).1 hMeas hSigma hA

/-- Calibrated Lebesgue outer measure on `ℝⁿ` together with Borel measurable envelopes. -/
theorem exists_realBox_LebesgueOuterMeasure_withBorelEnvelopes
    (hCC : HasCountableChoice V) {n : V} (hn : n ∈ (ω : V)) :
    ∃ ν, IsOuterMeasureOn ν (realCoordinateSpace n) ∧
      (∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
        ν ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) ∧
      borelSets (topologicalPower (realMetricTopologicalSpace : V) n) ⊆
        outerMeasureMeasurableSets ν (realCoordinateSpace n) ∧
      ∀ A ⊆ realCoordinateSpace n,
        ∃ U ∈ borelSets (topologicalPower (realMetricTopologicalSpace : V) n),
          A ⊆ U ∧ IsOuterMeasureMeasurable ν (realCoordinateSpace n) U ∧
            ∀ D, IsOuterMeasureMeasurable ν (realCoordinateSpace n) D →
              D ⊆ U \ A → ν ‘ D = realZero := by
  obtain ⟨μ, ν, _, _, _, hν, hVal, hMeas, hSigma, hVolume, _⟩ :=
    exists_realBox_coverOuterMeasure_withCompletion hCC hn
  exact ⟨ν, hν, hVolume, hν.realBox_borelSets_subset_measurable hn hMeas,
    fun A hA ↦ hν.exists_realBox_borel_measurable_envelope hCC hn hVal hMeas hSigma hA⟩

/-! ### Scalar Lebesgue measure on `ℝ` and measurability of analytic sets -/

/-- On `ℝ`, measurability of all bounded half-open intervals implies Borel measurability. -/
theorem IsOuterMeasureOn.realBorel_subset_measurable_of_halfOpenIntervals {ρ : V}
    (hρ : IsOuterMeasureOn ρ (reals : V))
    (hIntervals : ∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
      IsOuterMeasureMeasurable ρ reals (realHalfOpenInterval a b)) :
    borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals := by
  apply borelSets_least
  · simpa only [space_realMetricTopologicalSpace] using hρ.measurableSets_isSigmaAlgebra
  · intro U hU
    let H := {J ∈ (rationalRealHalfOpenIntervals : V) ; J ⊆ U}
    have hH : H ⊆ (rationalRealHalfOpenIntervals : V) := sep_subset
    have hCount : H ≤# (ω : V) :=
      CardLE.trans (cardLE_of_subset hH) rationalRealHalfOpenIntervals_cardLE_omega
    have hUnion : ⋃ˢ H = U := by
      ext x
      constructor
      · intro hx
        obtain ⟨J, hJ, hxJ⟩ := mem_sUnion_iff.mp hx
        exact (mem_sep_iff.mp hJ).2 x hxJ
      · intro hx
        obtain ⟨J, hJ, hxJ, hJU⟩ :=
          realMetricTopology_refines_rationalRealHalfOpenIntervals hU hx
        exact mem_sUnion_iff.mpr ⟨J, mem_sep_iff.mpr ⟨hJ, hJU⟩, hxJ⟩
    have hHM : H ⊆ outerMeasureMeasurableSets ρ reals := by
      intro J hJ
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_rationalRealHalfOpenIntervals.mp (hH J hJ)
      exact mem_outerMeasureMeasurableSets.mpr
        (hIntervals _ (realOfRational_mem_reals hp) _ (realOfRational_mem_reals hq))
    exact hUnion ▸ hρ.measurableSets_isSigmaAlgebra.2 H hHM hCount

/-- Transport any exact-length `ℝ¹` outer measure to the scalar real line `ℝ`. -/
theorem IsOuterMeasureOn.exists_realLinePullback {ν : V}
    (hν : IsOuterMeasureOn ν (realCoordinateSpace (1 : V)))
    (hMeas : ∀ C ∈ realHalfOpenBoxes (1 : V),
      IsOuterMeasureMeasurable ν (realCoordinateSpace (1 : V)) C)
    (hMass : ∀ a ∈ realCoordinateSpace (1 : V), ∀ b ∈ realCoordinateSpace (1 : V),
      ν ‘ (realHalfOpenBox (1 : V) a b) = realBoxVolume (1 : V) a b) :
    ∃ ρ, IsOuterMeasureOn ρ (reals : V) ∧
      (∀ A ⊆ (reals : V), ρ ‘ A = ν ‘ ((realLineEmbedding : V) “ A)) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        ρ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        IsOuterMeasureMeasurable ρ reals (realHalfOpenInterval a b)) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals := by
  obtain ⟨ρ, hρ, hVal⟩ := hν.exists_imagePullback realLineEmbedding_mem
  have hIntervals : ∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
      IsOuterMeasureMeasurable ρ reals (realHalfOpenInterval a b) := by
    intro a ha b hb
    apply hρ.measurable_of_injective_image realLineEmbedding_mem realLineEmbedding_injective
      hVal (fun x hx ↦ (mem_realHalfOpenInterval.mp hx).1)
    rw [realLineEmbedding_image_halfOpenInterval ha hb]
    exact hMeas _ (mem_realHalfOpenBoxes.mpr (Or.inr
      ⟨realLinePoint a, realLinePoint_mem ha, realLinePoint b, realLinePoint_mem hb, rfl⟩))
  refine ⟨ρ, hρ, hVal, ?_, hIntervals,
    hρ.realBorel_subset_measurable_of_halfOpenIntervals hIntervals⟩
  intro a ha b hb
  rw [hVal _ (fun x hx ↦ (mem_realHalfOpenInterval.mp hx).1),
    realLineEmbedding_image_halfOpenInterval ha hb,
    hMass _ (realLinePoint_mem ha) _ (realLinePoint_mem hb), realLineBoxVolume ha hb]

/-- Scalar Lebesgue outer measure exists on `ℝ`, with exact bounded interval lengths and all
Borel sets measurable. -/
theorem exists_realLine_LebesgueOuterMeasure (hCC : HasCountableChoice V) :
    ∃ ρ, IsOuterMeasureOn ρ (reals : V) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        ρ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        IsOuterMeasureMeasurable ρ reals (realHalfOpenInterval a b)) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals := by
  obtain ⟨_, ν, _, _, _, hν, _, hMeas, _, hMass, _⟩ :=
    exists_realBox_coverOuterMeasure_withCompletion hCC (ω_succ_closed zero_mem_ω)
  obtain ⟨ρ, hρ, _, hLength, hIntervals, hBorel⟩ := hν.exists_realLinePullback hMeas hMass
  exact ⟨ρ, hρ, hLength, hIntervals, hBorel⟩

/-- Complete extended-valued Lebesgue measure on `ℝ`. -/
theorem exists_realLine_LebesgueMeasure (hCC : HasCountableChoice V) :
    ∃ ρ μ, IsOuterMeasureOn ρ (reals : V) ∧
      IsExtendedMeasureOn μ (outerMeasureMeasurableSets ρ reals) reals ∧
      (∀ A ∈ outerMeasureMeasurableSets ρ reals, μ ‘ A = ρ ‘ A) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        μ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals := by
  obtain ⟨ρ, hρ, hLength, hIntervals, hBorel⟩ := exists_realLine_LebesgueOuterMeasure hCC
  obtain ⟨μ, hμ, _, hVal⟩ := hρ.exists_inducedExtendedMeasure
  refine ⟨ρ, μ, hρ, hμ, hVal, ?_, hBorel⟩
  intro a ha b hb
  exact (hVal _ (mem_outerMeasureMeasurableSets.mpr (hIntervals a ha b hb))).trans
    (hLength a ha b hb)

/-- Scalar Lebesgue outer measure on `ℝ` admits measurable envelopes for arbitrary subsets. -/
theorem exists_realLine_LebesgueOuterMeasure_withMeasurableEnvelopes
    (hCC : HasCountableChoice V) :
    ∃ ρ, IsOuterMeasureOn ρ (reals : V) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        ρ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        IsOuterMeasureMeasurable ρ reals (realHalfOpenInterval a b)) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals ∧
      ∀ A ⊆ (reals : V), ∃ U, A ⊆ U ∧ IsOuterMeasureMeasurable ρ reals U ∧
        ∀ D, IsOuterMeasureMeasurable ρ reals D → D ⊆ U \ A → ρ ‘ D = realZero := by
  have hOne : (1 : V) ∈ (ω : V) := ω_succ_closed zero_mem_ω
  obtain ⟨_, ν, _, _, _, hν, hValBox, hMeas, hSigma, hMass, _⟩ :=
    exists_realBox_coverOuterMeasure_withCompletion hCC hOne
  obtain ⟨ρ, hρ, hVal, hLength, hIntervals, hBorel⟩ := hν.exists_realLinePullback hMeas hMass
  refine ⟨ρ, hρ, hLength, hIntervals, hBorel, ?_⟩
  intro A hA
  apply hρ.exists_measurableEnvelope_of_bijective_image realLineEmbedding_bijective hVal ?_ hA
  intro C hC
  obtain ⟨U, _, hCU, hUMeas, hGap⟩ :=
    hν.exists_realBox_borel_measurable_envelope hCC hOne hValBox hMeas hSigma hC
  exact ⟨U, hCU, hUMeas, hGap⟩

/-- A continuous Baire-space image in `ℝ` is measurable for any outer measure with measurable
Borel sets and measurable envelopes. -/
theorem IsContinuousMap.realLine_measurable_range_of_envelopes {f ρ : V}
    (hf : IsContinuousMap f (baireSpace : V) (realMetricTopologicalSpace : V))
    (hρ : IsOuterMeasureOn ρ (reals : V)) (hCC : HasCountableChoice V)
    (hBorel : borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals)
    (hEnvelope : ∀ A ⊆ (reals : V), ∃ U, A ⊆ U ∧ IsOuterMeasureMeasurable ρ reals U ∧
      ∀ D, IsOuterMeasureMeasurable ρ reals D → D ⊆ U \ A → ρ ‘ D = realZero) :
    IsOuterMeasureMeasurable ρ reals (range f) := by
  have hT := realMetricTopologicalSpace_isTopologicalSpace (V := V)
  have hHaus : IsHausdorff (realMetricTopologicalSpace : V) :=
    Metric.topologicalSpace_isHausdorff realMetricSpace_isMetricSpace
  have hMeasure : IsOuterMeasureOn ρ (Topology.space (realMetricTopologicalSpace : V)) := by
    simpa only [space_realMetricTopologicalSpace] using hρ
  have hClosed : ∀ C, IsClosed (realMetricTopologicalSpace : V) C →
      IsOuterMeasureMeasurable ρ (Topology.space (realMetricTopologicalSpace : V)) C := by
    intro C hC
    simpa only [space_realMetricTopologicalSpace] using
      mem_outerMeasureMeasurableSets.mp (hBorel C (hT.closed_mem_borelSets hC))
  have hEnvelopes : ∀ A ⊆ Topology.space (realMetricTopologicalSpace : V),
      ∃ U, A ⊆ U ∧
        IsOuterMeasureMeasurable ρ (Topology.space (realMetricTopologicalSpace : V)) U ∧
        ∀ D, IsOuterMeasureMeasurable ρ (Topology.space (realMetricTopologicalSpace : V)) D →
          D ⊆ U \ A → ρ ‘ D = realZero := by
    simpa only [space_realMetricTopologicalSpace] using hEnvelope
  simpa only [space_realMetricTopologicalSpace] using
    hf.measurable_range_of_measurable_envelopes hT hHaus hMeasure hCC hClosed hEnvelopes

/-- **Lebesgue measurability of analytic sets** (outer-measure form): every continuous image
of Baire space in `ℝ` is Carathéodory measurable for scalar Lebesgue outer measure. -/
theorem exists_realLine_LebesgueOuterMeasure_measurable_baireImages
    (hCC : HasCountableChoice V) :
    ∃ ρ, IsOuterMeasureOn ρ (reals : V) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        ρ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        IsOuterMeasureMeasurable ρ reals (realHalfOpenInterval a b)) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals ∧
      ∀ A, (∃ f, IsContinuousMap f (baireSpace : V) (realMetricTopologicalSpace : V) ∧
        range f = A) → IsOuterMeasureMeasurable ρ reals A := by
  obtain ⟨ρ, hρ, hLength, hIntervals, hBorel, hEnvelope⟩ :=
    exists_realLine_LebesgueOuterMeasure_withMeasurableEnvelopes hCC
  refine ⟨ρ, hρ, hLength, hIntervals, hBorel, ?_⟩
  rintro A ⟨f, hf, rfl⟩
  exact hf.realLine_measurable_range_of_envelopes hρ hCC hBorel hEnvelope

/-- **Lebesgue measurability of analytic sets**: complete Lebesgue measure on `ℝ` measures
every continuous image of Baire space (every analytic subset of `ℝ`). -/
theorem exists_realLine_LebesgueMeasure_measurable_baireImages
    (hCC : HasCountableChoice V) :
    ∃ ρ μ, IsOuterMeasureOn ρ (reals : V) ∧
      IsExtendedMeasureOn μ (outerMeasureMeasurableSets ρ reals) reals ∧
      (∀ A ∈ outerMeasureMeasurableSets ρ reals, μ ‘ A = ρ ‘ A) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        μ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals ∧
      ∀ A, (∃ f, IsContinuousMap f (baireSpace : V) (realMetricTopologicalSpace : V) ∧
        range f = A) → A ∈ outerMeasureMeasurableSets ρ reals := by
  obtain ⟨ρ, hρ, hLength, hIntervals, hBorel, hImages⟩ :=
    exists_realLine_LebesgueOuterMeasure_measurable_baireImages hCC
  obtain ⟨μ, hμ, _, hValue⟩ := hρ.exists_inducedExtendedMeasure
  refine ⟨ρ, μ, hρ, hμ, hValue, ?_, hBorel,
    fun A hA ↦ mem_outerMeasureMeasurableSets.mpr (hImages A hA)⟩
  intro a ha b hb
  exact (hValue _ (mem_outerMeasureMeasurableSets.mpr (hIntervals a ha b hb))).trans
    (hLength a ha b hb)

end FFL.FirstOrder.SetTheory
