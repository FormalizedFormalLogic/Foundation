module

public import Foundation.FirstOrder.SetTheory.Club.Basic
public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Measure.Caratheodory
public import Foundation.FirstOrder.SetTheory.Measure.Extended
public import Foundation.FirstOrder.SetTheory.Measure.ExtendedSums
public import Foundation.FirstOrder.SetTheory.Measure.Outer
public import Foundation.FirstOrder.SetTheory.Measure.OuterCover
public import Foundation.FirstOrder.SetTheory.Measure.RealIntervals
public import Foundation.FirstOrder.SetTheory.Topology.Compact

/-!
# Semiring Measure Extension, Disjointization, Null Levels, and Compact Approximation

This file develops the abstract semiring-to-measure Carathéodory extension pipeline,
`σ`-finite approximation, null completion, measurable envelopes, and outer-null level-set
characterizations in `ZF` and `ZF + CC`:

- countable null unions and outer-null level-set characterizations
  (`IsOuterMeasureOn.null_sequence_union`, `IsOuterMeasureOn.null_countable_sUnion`,
  `extendedPositiveValueSet`, `extendedValueLevelSet`,
  `IsOuterMeasureOn.positiveValueSet_null_iff_levels_null`,
  `extendedNonnegativeReal_eq_zero_of_le_all_positive`,
  `IsOuterMeasureOn.value_zero_of_le_all_positive`,
  `extendedNonnegativeReal_eq_zero_of_two_parameter_bound`);
- semiring split partitions, separating refinements, finite differences, and countable
  disjointization (`IsSemiringOfSubsetsOn.exists_split_partition`,
  `IsSemiringOfSubsetsOn.exists_separating_partition_refinement`,
  `IsSemiringOfSubsetsOn.exists_finite_separating_partition`,
  `IsSemiringOfSubsetsOn.exists_partition_extending_disjoint_family`,
  `IsSemiringOfSubsetsOn.exists_finite_difference_sUnion_partition`,
  `IsSemiringOfSubsetsOn.exists_countable_disjoint_partition_sequence`,
  `IsSemiringOfSubsetsOn.exists_countable_disjoint_refinement_sequence`,
  `IsSemiringOfSubsetsOn.exists_countable_disjoint_refinement`);
- finite-partition additivity on a semiring (`IsExtendedFinitePartitionAdditiveOn`), source
  splitting, monotonicity, finite cover bounds, and compact cover bounds
  (`IsOuterMeasureOn.split_le_finitePartitionSum`,
  `exists_coverOuterMeasure_sourceMeasurable`,
  `exists_semiringGeneratedMeasureExtension`,
  `exists_sigmaFiniteSemiringGeneratedMeasureExtension`,
  `IsExtendedFinitePartitionAdditiveOn.source_mono`,
  `IsExtendedFinitePartitionAdditiveOn.disjoint_family_sum_le`,
  `IsExtendedFinitePartitionAdditiveOn.finite_cover_le`,
  `IsExtendedFinitePartitionAdditiveOn.finite_cover_le_partialSum`,
  `IsExtendedFinitePartitionAdditiveOn.compact_cover_le`);
- `σ`-finite measurable envelopes, small-excess disjoint covers, null sandwiches, and completion
  (`IsOuterMeasureOn.exists_sigmaFinite_source_measurable_envelope`,
  `IsOuterMeasureOn.exists_sigmaFinite_semiring_measurable_envelope`,
  `IsOuterMeasureOn.exists_sigmaFinite_source_cover_excess_le`,
  `IsOuterMeasureOn.exists_sigmaFinite_semiring_disjoint_cover_excess_le`,
  `IsOuterMeasureOn.exists_semiringGeneratedSigmaNullSandwich`,
  `IsOuterMeasureOn.semiringGeneratedSigmaNullCompletion_eq_measurableSets`,
  `exists_semiringCoverOuterMeasure_withCompletion`);
- compact inner and open outer approximation criteria for countable-cover subadditivity
  (`HasCompactInnerApproximations`, `HasOpenOuterApproximations`,
  `IsExtendedFinitePartitionAdditiveOn.cover_subadditive_of_compact_approximations`).

## References

- [Jec03] Thomas Jech, *Set Theory*, Chapter 11 (Borel and Analytic Sets).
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

/-! ### Countable null unions, level sets, and positive null bounds -/

/-- Countable unions of outer-null sets are outer-null. -/
theorem IsOuterMeasureOn.null_sequence_union {ν X f : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hNull : ∀ n ∈ (ω : V), ν ‘ (f ‘ n) = realZero) :
    ν ‘ (⋃ˢ range f) = realZero := by
  obtain ⟨a, ha, _, _, hMass⟩ := hν.exists_massSeries hf
  have hZero : ∀ n ∈ (ω : V), a ‘ n = realZero :=
    fun n hn ↦ (hMass n hn).trans (hNull n hn)
  have hSum := hasExtendedNonnegativeSum_of_one_term ha zero_mem_extendedNonnegativeReals
    (hZero 0 zero_mem_ω) (fun n hn _ ↦ hZero n hn)
  have hSub := hν.2.2.2.2 f hf a realZero ha hMass hSum
  have hUnionX : ⋃ˢ range f ⊆ X := fun x hx ↦ by
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf D hD) x hxD
  exact extendedNonnegativeRealLE_antisymm hSub
    (zero_extendedNonnegativeRealLE (hν.value_mem hUnionX))

/-- Family-indexed null-union closure without countable choice. -/
theorem IsOuterMeasureOn.null_countable_sUnion {ν X H : V}
    (hν : IsOuterMeasureOn ν X) (hH : H ⊆ ℘ X) (hCount : H ≤# (ω : V))
    (hNull : ∀ D ∈ H, ν ‘ D = realZero) : ν ‘ (⋃ˢ H) = realZero := by
  classical
  by_cases hNe : IsNonempty H
  · obtain ⟨f, hf, hRange⟩ := exists_surjection_of_cardLE hNe hCount
    have hfX := mem_function_of_mem_function_of_subset hf hH
    have hZero := hν.null_sequence_union hfX (fun n hn ↦
      hNull _ (range_subset_of_mem_function hf _ (value_mem_range hf hn)))
    simpa only [hRange] using hZero
  · have hEmpty : ⋃ˢ H = ∅ := by
      ext x
      exact ⟨fun hx ↦ by obtain ⟨D, hD, _⟩ := mem_sUnion_iff.mp hx; exact (hNe ⟨D, hD⟩).elim,
        fun hx ↦ (not_mem_empty hx).elim⟩
    rw [hEmpty]; exact hν.2.1

/-- Every nonzero extended nonnegative value dominates a strictly positive rational real. -/
theorem exists_positive_rational_le_extended_of_ne_zero {z : V}
    (hz : z ∈ (extendedNonnegativeReals : V)) (hne : z ≠ realZero) :
    ∃ q ∈ (rationals : V), realLT realZero (realOfRational q) ∧
      extendedNonnegativeRealLE (realOfRational q) z := by
  rcases mem_extendedNonnegativeReals.mp hz with rfl | hFinite
  · obtain ⟨q, hq, hPos, _⟩ := exists_rational_between_reals (realZero_lt_realOne (V := V))
    exact ⟨q, hq, hPos, extendedNonnegativeRealLE_infinity
      (mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT hPos)))⟩
  · have hPos := realLT_of_realLE_of_ne hFinite (fun he ↦ hne he.symm)
    obtain ⟨q, hq, hqPos, hqz⟩ := exists_rational_between_reals hPos
    exact ⟨q, hq, hqPos,
      mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT hqPos)), hz,
      (realLE_of_realLT hqz).2.2⟩

/-- The nonzero-value set of an extended nonnegative function. -/
noncomputable def extendedPositiveValueSet (f X : V) : V :=
  {x ∈ X ; f ‘ x ≠ realZero}

noncomputable def extendedValueLevelSet (f X r : V) : V :=
  {x ∈ X ; extendedNonnegativeRealLE r (f ‘ x)}

@[simp] theorem mem_extendedPositiveValueSet {f X x : V} :
    x ∈ extendedPositiveValueSet f X ↔ x ∈ X ∧ f ‘ x ≠ realZero := mem_sep_iff

@[simp] theorem mem_extendedValueLevelSet {f X r x : V} :
    x ∈ extendedValueLevelSet f X r ↔ x ∈ X ∧ extendedNonnegativeRealLE r (f ‘ x) := mem_sep_iff

instance extendedPositiveValueSet.definable : ℒₛₑₜ-function₂[V] extendedPositiveValueSet := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H f X ↦ ∀ x,
    x ∈ H ↔ x ∈ X ∧ f ‘ x ≠ realZero) := by unfold realZero; zdef
  apply hd.of_iff
  intro v
  change v 0 = extendedPositiveValueSet (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_extendedPositiveValueSet]

instance extendedValueLevelSet.definable : ℒₛₑₜ-function₃[V] extendedValueLevelSet := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H f X r ↦ ∀ x,
    x ∈ H ↔ x ∈ X ∧ extendedNonnegativeRealLE r (f ‘ x)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = extendedValueLevelSet (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_extendedValueLevelSet]

/-- Positive rational level sets exhaust the nonzero-value set. -/
theorem extendedPositiveValueSet_eq_rational_level_union {f X : V}
    (hf : f ∈ (extendedNonnegativeReals : V) ^ X) :
    ∃ g ∈ (℘ X) ^ {q ∈ (rationals : V) ; realLT realZero (realOfRational q)},
      (∀ q ∈ {q ∈ (rationals : V) ; realLT realZero (realOfRational q)},
        g ‘ q = extendedValueLevelSet f X (realOfRational q)) ∧
      extendedPositiveValueSet f X = ⋃ˢ range g := by
  let P : V := {q ∈ (rationals : V) ; realLT realZero (realOfRational q)}
  have hgDef : ℒₛₑₜ-function₁[V] (fun q ↦ extendedValueLevelSet f X (realOfRational q)) := by zdef
  have hgMap : ∀ q ∈ P, extendedValueLevelSet f X (realOfRational q) ∈ ℘ X :=
    fun _ _ ↦ mem_power_iff.mpr sep_subset
  let g := graphOfDefinable P (℘ X) (fun q ↦ extendedValueLevelSet f X (realOfRational q)) hgDef
  have hg : g ∈ (℘ X) ^ P := graphOfDefinable_mem_function hgDef hgMap
  have hVal : ∀ q ∈ P, g ‘ q = extendedValueLevelSet f X (realOfRational q) :=
    fun _ hq ↦ value_graphOfDefinable hgDef hgMap hq
  refine ⟨g, hg, hVal, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxX, hxNe⟩ := mem_extendedPositiveValueSet.mp hx
    obtain ⟨q, hq, hPos, hLE⟩ := exists_positive_rational_le_extended_of_ne_zero
      (range_subset_of_mem_function hf _ (value_mem_range hf hxX)) hxNe
    have hqP : q ∈ P := mem_sep_iff.mpr ⟨hq, hPos⟩
    refine mem_sUnion_iff.mpr ⟨g ‘ q, value_mem_range hg hqP, ?_⟩
    rw [hVal q hqP]
    exact mem_extendedValueLevelSet.mpr ⟨hxX, hLE⟩
  · intro hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨q, hqD⟩ := mem_range_iff.mp hD
    have hq := (mem_of_mem_functions hg hqD).1
    rw [← value_eq_of_kpair_mem hg hqD, hVal q hq] at hxD
    obtain ⟨hxX, hLE⟩ := mem_extendedValueLevelSet.mp hxD
    refine mem_extendedPositiveValueSet.mpr ⟨hxX, fun he ↦ ?_⟩
    rw [he] at hLE
    exact realLT_not_reverse_realLE (mem_sep_iff.mp hq).2 (hLE.to_realLE realZero_mem_reals)

/-- A nonnegative function vanishes outside an outer-null set iff all its strictly positive real
threshold sets are outer-null. -/
theorem IsOuterMeasureOn.positiveValueSet_null_iff_levels_null {ν f X : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (extendedNonnegativeReals : V) ^ X) :
    ν ‘ (extendedPositiveValueSet f X) = realZero ↔
      ∀ r, realLT realZero r → ν ‘ (extendedValueLevelSet f X r) = realZero := by
  constructor
  · intro hNull r hr
    apply hν.value_zero_of_subset_null (show extendedPositiveValueSet f X ⊆ X from sep_subset)
      ?_ hNull
    intro x hx
    obtain ⟨hxX, hLE⟩ := mem_extendedValueLevelSet.mp hx
    refine mem_extendedPositiveValueSet.mpr ⟨hxX, fun he ↦ ?_⟩
    rw [he] at hLE
    exact realLT_not_reverse_realLE hr (hLE.to_realLE realZero_mem_reals)
  · intro hLevels
    obtain ⟨g, hg, hVal, hUnion⟩ := extendedPositiveValueSet_eq_rational_level_union hf
    rw [hUnion]
    apply hν.null_countable_sUnion (range_subset_of_mem_function hg)
      (range_cardLE_omega_of_mem_function_of_cardLE_omega hg
        ((cardLE_of_subset (show {q ∈ (rationals : V) ; realLT realZero (realOfRational q)} ⊆
          (rationals : V) from sep_subset)).trans rationals_cardEQ_omega.le))
    intro D hD
    obtain ⟨q, hqD⟩ := mem_range_iff.mp hD
    have hq := (mem_of_mem_functions hg hqD).1
    rw [← value_eq_of_kpair_mem hg hqD, hVal q hq]
    exact hLevels _ (mem_sep_iff.mp hq).2

/-- An extended nonnegative value bounded by every positive real is zero. -/
theorem extendedNonnegativeReal_eq_zero_of_le_all_positive {z : V}
    (hz : z ∈ (extendedNonnegativeReals : V))
    (hBound : ∀ ε, realLT realZero ε → extendedNonnegativeRealLE z ε) : z = realZero := by
  classical
  by_contra hNe
  obtain ⟨q, _, hq, hqz⟩ := exists_positive_rational_le_extended_of_ne_zero hz hNe
  obtain ⟨p, _, hp, hpq⟩ := exists_rational_between_reals hq
  have hzSmall := hBound (realOfRational p) hp
  exact realLT_not_reverse_realLE hpq
    ((extendedNonnegativeRealLE_trans hqz hzSmall).to_realLE hp.2.1)

/-- Arbitrarily small outer-measure bounds force a set to be outer-null. -/
theorem IsOuterMeasureOn.value_zero_of_le_all_positive {μ X A : V}
    (hμ : IsOuterMeasureOn μ X) (hA : A ⊆ X)
    (hBound : ∀ ε, realLT realZero ε → extendedNonnegativeRealLE (μ ‘ A) ε) :
    μ ‘ A = realZero :=
  extendedNonnegativeReal_eq_zero_of_le_all_positive (hμ.value_mem hA) hBound

private theorem exists_real_positive_scale_le {L ε : V}
    (hL : realLE realZero L) (hε : realLT realZero ε) :
    ∃ r, realLT realZero r ∧ realLE (realMul r L) ε := by
  let D := realAdd L realOne
  have hDPos : realLT realZero D := by
    apply realLT_of_realLT_of_realLE realZero_lt_realOne
    simpa only [D, realAdd_zero_left realOne_mem_reals] using
      realLE_add_right hL realOne_mem_reals
  have hLD : realLE L D := by
    simpa only [D, realAdd_zero_right hL.2.1] using
      realLE_add_left hL.2.1 realZero_le_realOne
  let r := realMul ε (realInv D)
  have hr : realLT realZero r := realMul_pos hε (realInv_pos hDPos)
  have hCancel : realMul r D = ε := by
    dsimp [r]
    rw [realMul_assoc hε.2.1 (realInv_pos hDPos).2.1 hDPos.2.1,
      realMul_inv_left hDPos.2.1 (real_ne_zero_of_pos hDPos),
      realMul_one_right hε.2.1]
  have hScaled := realLE_mul_left_of_pos hr hLD
  rw [hCancel] at hScaled
  exact ⟨r, hr, hScaled⟩

/-- An extended nonnegative value bounded by two independently shrinkable finite nonnegative
coefficient budgets is zero. -/
theorem extendedNonnegativeReal_eq_zero_of_two_parameter_bound {z L M : V}
    (hz : z ∈ (extendedNonnegativeReals : V))
    (hL : realLE realZero L) (hM : realLE realZero M)
    (hBound : ∀ r, realLT realZero r → ∀ t, realLT realZero t →
      extendedNonnegativeRealLE z
        (realAdd (realMul r L) (realMul M t))) : z = realZero := by
  apply extendedNonnegativeReal_eq_zero_of_le_all_positive hz
  intro η hη
  let b := realMul η realHalf
  have hb : realLT realZero b := realMul_pos hη realHalf_pos
  obtain ⟨r, hr, hRB⟩ := exists_real_positive_scale_le hL hb
  obtain ⟨t, ht, hTM⟩ := exists_real_positive_scale_le hM hb
  have hMT : realLE (realMul M t) b := by
    simpa only [realMul_comm ht.2.1 hM.2.1] using hTM
  have hFinal : realLE (realAdd (realMul r L) (realMul M t)) η := by
    have hFirst := realLE_add_right hRB (realMul_mem_reals hM.2.1 ht.2.1)
    have hSecond := realLE_add_left hb.2.1 hMT
    simpa only [b, realMul_half_add_self hη.2.1] using realLE_trans hFirst hSecond
  have hProfile := hBound r hr t ht
  exact extendedNonnegativeRealLE_trans hProfile
    ⟨hProfile.2.1, mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT hη)), hFinal.2.2⟩

/-! ### Semiring partitions, finite separation, and countable disjointization -/

/-- Splitting one source set along another gives a finite disjoint partition entirely inside the
semiring. -/
theorem IsSemiringOfSubsetsOn.exists_split_partition {B X C A : V}
    (hB : IsSemiringOfSubsetsOn B X) (hC : C ∈ B) (hA : A ∈ B) :
    ∃ H, H ⊆ B ∧ IsFinite H ∧ ⋃ˢ H = C ∧ C ∩ A ∈ H ∧
      (∀ D ∈ H, D ⊆ C ∩ A ∨ D ⊆ C \ A) ∧
      ∀ D ∈ H, ∀ E ∈ H, D ≠ E → D ∩ E = ∅ := by
  classical
  obtain ⟨K, hKB, hKF, hKU, hDis⟩ := hB.2.2.2 C hC A hA
  have hKD : ∀ D ∈ K, D ⊆ C \ A := fun D hD x hx ↦
    hKU ▸ mem_sUnion_iff.mpr ⟨D, hD, hx⟩
  have hCross : ∀ D ∈ K, (C ∩ A) ∩ D = ∅ := by
    intro D hD
    ext x
    exact ⟨fun hx ↦ ((mem_sdiff_iff.mp (hKD D hD x (mem_inter_iff.mp hx).2)).2
      (mem_inter_iff.mp (mem_inter_iff.mp hx).1).2).elim,
      fun hx ↦ (not_mem_empty hx).elim⟩
  refine ⟨insert (C ∩ A) K, ?_, ?_, ?_, mem_insert.mpr (Or.inl rfl), ?_, ?_⟩
  · intro D hD
    rcases mem_insert.mp hD with rfl | hD
    · exact hB.2.2.1 C hC A hA
    · exact hKB D hD
  · have he : insert (C ∩ A) K = {C ∩ A} ∪ K := by ext x; simp
    rw [he]; exact (IsFinite.singleton _).union hKF
  · ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      rcases mem_insert.mp hD with rfl | hD
      · exact (mem_inter_iff.mp hxD).1
      · exact (mem_sdiff_iff.mp (hKD D hD x hxD)).1
    · intro hx
      by_cases hxA : x ∈ A
      · exact mem_sUnion_iff.mpr ⟨C ∩ A, mem_insert.mpr (Or.inl rfl),
          mem_inter_iff.mpr ⟨hx, hxA⟩⟩
      · obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (hKU.symm ▸ mem_sdiff_iff.mpr ⟨hx, hxA⟩)
        exact mem_sUnion_iff.mpr ⟨D, mem_insert.mpr (Or.inr hD), hxD⟩
  · intro D hD
    rcases mem_insert.mp hD with rfl | hD
    · exact Or.inl (subset_refl _)
    · exact Or.inr (hKD D hD)
  · intro D hD E hE hne
    rcases mem_insert.mp hD with rfl | hD <;>
      rcases mem_insert.mp hE with rfl | hE
    · exact (hne rfl).elim
    · exact hCross E hE
    · rw [inter_comm]; exact hCross D hD
    · exact hDis D hD E hE hne

/-- A finite semiring partition can be refined along one source set. -/
theorem IsSemiringOfSubsetsOn.exists_separating_partition_refinement
    {B X C A G : V} (hB : IsSemiringOfSubsetsOn B X)
    (hG : IsFinitePartitionIn B C G) (hA : A ∈ B) :
    ∃ F, IsFinitePartitionIn B C F ∧
      (∀ D ∈ F, D ⊆ A ∨ ∀ x ∈ D, x ∉ A) ∧
      ∀ D ∈ F, ∃ E ∈ G, D ⊆ E := by
  have hP : ℒₛₑₜ-relation[V] (fun E J ↦ ∀ D ∈ J, D ⊆ E ∩ A ∨ D ⊆ E \ A) := by zdef
  obtain ⟨R, hR, hRows, hF, _⟩ :=
    exists_finite_partition_assembly_of_definableRelation hG hP (by
      intro E hE
      obtain ⟨J, hJB, hJF, hJU, _, hSide, hJD⟩ := hB.exists_split_partition (hG.1 E hE) hA
      exact ⟨J, ⟨hJB, hJF, hJU, hJD⟩, hSide⟩)
  have hTag : ∀ D ∈ ⋃ˢ (R “ G), ∃ E ∈ G, D ∈ R ‘ E := by
    intro D hD
    obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
    obtain ⟨E, hE, hEJ⟩ := mem_image_iff.mp hJ
    exact ⟨E, hE, (value_eq_of_kpair_mem hR hEJ).symm ▸ hDJ⟩
  refine ⟨⋃ˢ (R “ G), hF, fun D hD ↦ ?_, fun D hD ↦ ?_⟩
  · obtain ⟨E, hE, hDE⟩ := hTag D hD
    rcases (hRows E hE).2 D hDE with hIn | hOut
    · exact Or.inl (fun x hx ↦ (mem_inter_iff.mp (hIn x hx)).2)
    · exact Or.inr (fun x hx ↦ (mem_sdiff_iff.mp (hOut x hx)).2)
  · obtain ⟨E, hE, hDE⟩ := hTag D hD
    exact ⟨E, hE, fun x hx ↦ (hRows E hE).1.2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hDE, hx⟩⟩

/-- A source member admits a finite disjoint semiring partition lying on one side of every set in
an arbitrary finite source family. -/
theorem IsSemiringOfSubsetsOn.exists_finite_separating_partition
    {B X C H : V} (hB : IsSemiringOfSubsetsOn B X)
    (hC : C ∈ B) (hH : IsFinite H) (hHB : H ⊆ B) :
    ∃ G, IsFinitePartitionIn B C G ∧
      ∀ A ∈ H, ∀ D ∈ G, D ⊆ A ∨ ∀ x ∈ D, x ∉ A := by
  have h := finiteSet_induction (P := fun H : V ↦ H ⊆ B →
      ∃ G, IsFinitePartitionIn B C G ∧
        ∀ A ∈ H, ∀ D ∈ G, D ⊆ A ∨ ∀ x ∈ D, x ∉ A)
    (by zdef) (by
      intro _
      refine ⟨{C}, ⟨fun D hD ↦ mem_singleton_iff.mp hD ▸ hC, IsFinite.singleton C,
        by ext x; simp, fun D hD E hE hne ↦
          (hne ((mem_singleton_iff.mp hD).trans (mem_singleton_iff.mp hE).symm)).elim⟩,
        fun _ hA ↦ (not_mem_empty hA).elim⟩) (by
      intro A H ih hInsert
      obtain ⟨G, hG, hSep⟩ := ih (fun E hE ↦ hInsert E (mem_insert.mpr (Or.inr hE)))
      obtain ⟨F, hF, hSide, hParents⟩ := hB.exists_separating_partition_refinement hG
        (hInsert A (mem_insert.mpr (Or.inl rfl)))
      refine ⟨F, hF, fun E hE D hD ↦ ?_⟩
      rcases mem_insert.mp hE with rfl | hE
      · exact hSide D hD
      · obtain ⟨P, hP, hDP⟩ := hParents D hD
        rcases hSep E hE P hP with hIn | hOut
        · exact Or.inl (fun x hx ↦ hIn x (hDP x hx))
        · exact Or.inr (fun x hx ↦ hOut x (hDP x hx))) hH
  exact h hHB

/-- A finite disjoint source family contained in a source member can be completed to a finite
partition without changing any original member. -/
theorem IsSemiringOfSubsetsOn.exists_partition_extending_disjoint_family
    {B X C J : V} (hB : IsSemiringOfSubsetsOn B X) (hC : C ∈ B)
    (hJ : IsFinite J) (hJB : J ⊆ B) (hJC : ⋃ˢ J ⊆ C)
    (hDis : ∀ D ∈ J, ∀ E ∈ J, D ≠ E → D ∩ E = ∅) :
    ∃ F, IsFinitePartitionIn B C F ∧ J ⊆ F := by
  classical
  obtain ⟨G, hG, hSep⟩ := hB.exists_finite_separating_partition hC hJ hJB
  let K : V := {D ∈ G ; ∀ A ∈ J, ∀ x ∈ D, x ∉ A}
  have hKG : K ⊆ G := sep_subset
  have hOut : ∀ D ∈ K, ∀ A ∈ J, ∀ x ∈ D, x ∉ A := fun _ hD ↦ (mem_sep_iff.mp hD).2
  have hCross : ∀ D ∈ K, ∀ A ∈ J, D ∩ A = ∅ := by
    intro D hD A hA
    ext x
    exact ⟨fun hx ↦ (hOut D hD A hA x (mem_inter_iff.mp hx).1 (mem_inter_iff.mp hx).2).elim,
      fun hx ↦ (not_mem_empty hx).elim⟩
  refine ⟨J ∪ K, ⟨?_, hJ.union (hG.2.1.of_subset hKG), ?_, ?_⟩,
    fun _ hD ↦ mem_union_iff.mpr (Or.inl hD)⟩
  · intro D hD
    rcases mem_union_iff.mp hD with hD | hD
    · exact hJB D hD
    · exact hG.1 D (hKG D hD)
  · ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      rcases mem_union_iff.mp hD with hD | hD
      · exact hJC x (mem_sUnion_iff.mpr ⟨D, hD, hxD⟩)
      · exact hG.2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hKG D hD, hxD⟩
    · intro hx
      by_cases hxJ : x ∈ ⋃ˢ J
      · obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hxJ
        exact mem_sUnion_iff.mpr ⟨D, mem_union_iff.mpr (Or.inl hD), hxD⟩
      · obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (hG.2.2.1.symm ▸ hx)
        have hDK : D ∈ K := mem_sep_iff.mpr ⟨hD, fun A hA ↦ by
          rcases hSep A hA D hD with hIn | hOutside
          · exact (hxJ (mem_sUnion_iff.mpr ⟨A, hA, hIn x hxD⟩)).elim
          · exact hOutside⟩
        exact mem_sUnion_iff.mpr ⟨D, mem_union_iff.mpr (Or.inr hDK), hxD⟩
  · intro D hD E hE hne
    rcases mem_union_iff.mp hD with hD | hD <;>
      rcases mem_union_iff.mp hE with hE | hE
    · exact hDis D hD E hE hne
    · rw [inter_comm]; exact hCross E hE D hD
    · exact hCross D hD E hE
    · exact hG.2.2.2 D (hKG D hD) E (hKG E hE) hne

/-- Removing a finite union of source sets from a source set leaves a finite disjoint union of
source sets. -/
theorem IsSemiringOfSubsetsOn.exists_finite_difference_sUnion_partition
    {B X C H : V} (hB : IsSemiringOfSubsetsOn B X) (hC : C ∈ B)
    (hH : IsFinite H) (hHB : H ⊆ B) :
    ∃ D, IsFinitePartitionIn B (C \ ⋃ˢ H) D := by
  obtain ⟨G, hG, hSep⟩ := hB.exists_finite_separating_partition hC hH hHB
  let D : V := {P ∈ G ; ∀ A ∈ H, ∀ x ∈ P, x ∉ A}
  have hDG : D ⊆ G := sep_subset
  refine ⟨D, ⟨fun P hP ↦ hG.1 P (hDG P hP), hG.2.1.of_subset hDG, ?_,
    fun P hP Q hQ hne ↦ hG.2.2.2 P (hDG P hP) Q (hDG Q hQ) hne⟩⟩
  ext x
  constructor
  · intro hx
    obtain ⟨P, hP, hxP⟩ := mem_sUnion_iff.mp hx
    refine mem_sdiff_iff.mpr ⟨hG.2.2.1 ▸ mem_sUnion_iff.mpr ⟨P, hDG P hP, hxP⟩, fun hxH ↦ ?_⟩
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxH
    exact (mem_sep_iff.mp hP).2 A hA x hxP hxA
  · intro hx
    obtain ⟨hxC, hxH⟩ := mem_sdiff_iff.mp hx
    obtain ⟨P, hP, hxP⟩ := mem_sUnion_iff.mp (hG.2.2.1.symm ▸ hxC)
    refine mem_sUnion_iff.mpr ⟨P, mem_sep_iff.mpr ⟨hP, fun A hA ↦ ?_⟩, hxP⟩
    rcases hSep A hA P hP with hIn | hOut
    · exact (hxH (mem_sUnion_iff.mpr ⟨A, hA, hIn x hxP⟩)).elim
    · exact hOut

/-- Countable choice selects finite semiring partitions of the parts not covered by earlier terms.
Their combined family is countable and disjoint. -/
theorem IsSemiringOfSubsetsOn.exists_countable_disjoint_partition_sequence
    {B X f : V} (hB : IsSemiringOfSubsetsOn B X)
    (hCC : HasCountableChoice V) (hf : f ∈ B ^ (ω : V)) :
    ∃ R ∈ (℘ B) ^ (ω : V),
      (∀ n ∈ (ω : V),
        IsFinitePartitionIn B ((f ‘ n) \ ⋃ˢ (f “ n)) (R ‘ n)) ∧
      (⋃ˢ range R) ⊆ B ∧ (⋃ˢ range R) ≤# (ω : V) ∧
      ⋃ˢ (⋃ˢ range R) = ⋃ˢ range f ∧
      ∀ A ∈ ⋃ˢ range R, ∀ C ∈ ⋃ˢ range R, A ≠ C → A ∩ C = ∅ := by
  have hfB (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ B :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  obtain ⟨R, hR, hRows⟩ := hCC.select_definable_relation
    (Y := ℘ B) (CardLE.refl (ω : V))
    (fun n J ↦ IsFinitePartitionIn B ((f ‘ n) \ ⋃ˢ (f “ n)) J)
    (by zdef) (by
      intro n hn
      obtain ⟨J, hJ⟩ := hB.exists_finite_difference_sUnion_partition
        (hfB n hn)
        ((IsFinite.of_mem_ω hn).image_of_mem_function hf (IsOrdinal.ω.transitive _ hn))
        (image_subset_of_mem_function hf)
      exact ⟨J, mem_power_iff.mpr hJ.1, hJ⟩)
  have hTag (A : V) (hA : A ∈ ⋃ˢ range R) : ∃ n ∈ (ω : V), A ∈ R ‘ n := by
    obtain ⟨J, hJ, hAJ⟩ := mem_sUnion_iff.mp hA
    obtain ⟨n, hnJ⟩ := mem_range_iff.mp hJ
    exact ⟨n, (mem_of_mem_functions hR hnJ).1, (value_eq_of_kpair_mem hR hnJ).symm ▸ hAJ⟩
  have hChild (n : V) (hn : n ∈ (ω : V)) (A : V) (hA : A ∈ R ‘ n) :
      A ⊆ (f ‘ n) \ ⋃ˢ (f “ n) :=
    fun x hx ↦ (hRows n hn).2.2.1 ▸ mem_sUnion_iff.mpr ⟨A, hA, hx⟩
  have hPrior {i j x : V} (hi : i ∈ (ω : V)) (hij : i ∈ j)
      (hx : x ∈ f ‘ i) : x ∈ ⋃ˢ (f “ j) := by
    obtain ⟨A, _, hiA⟩ := exists_of_mem_function hf i hi
    exact mem_sUnion_iff.mpr ⟨A, mem_image_iff.mpr ⟨i, hij, hiA⟩,
      value_eq_of_kpair_mem hf hiA ▸ hx⟩
  have hCross {i j A C : V} (hi : i ∈ (ω : V)) (hj : j ∈ (ω : V))
      (hij : i ∈ j) (hA : A ∈ R ‘ i) (hC : C ∈ R ‘ j) : A ∩ C = ∅ := by
    ext x
    exact ⟨fun hx ↦ by
      obtain ⟨hxA, hxC⟩ := mem_inter_iff.mp hx
      have hxi := mem_sdiff_iff.mp (hChild i hi A hA x hxA)
      have hxj := mem_sdiff_iff.mp (hChild j hj C hC x hxC)
      exact (hxj.2 (hPrior hi hij hxi.1)).elim,
      fun hx ↦ (not_mem_empty hx).elim⟩
  refine ⟨R, hR, hRows, ?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨n, hn, hAn⟩ := hTag A hA
    exact (hRows n hn).1 A hAn
  · apply hCC.sUnion_range_countable hR
    intro n hn
    obtain ⟨m, hm, hEq⟩ := (hRows n hn).2.1
    exact hEq.le.trans (cardLE_of_subset (IsOrdinal.ω.transitive _ hm))
  · apply subset_antisymm
    · intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hn, hAn⟩ := hTag A hA
      exact mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn,
        (mem_sdiff_iff.mp (hChild n hn A hAn x hxA)).1⟩
    · intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
      have hn := (mem_of_mem_functions hf hnA).1
      obtain ⟨α, ⟨hi, hxi⟩, hLeast⟩ := exists_minimal
        (fun i ↦ i ∈ (ω : V) ∧ x ∈ f ‘ i) (by zdef)
        ⟨⟨n, IsOrdinal.nat hn⟩, hn, (value_eq_of_kpair_mem hf hnA).symm ▸ hxA⟩
      have hxRem : x ∈ (f ‘ α.val) \ ⋃ˢ (f “ α.val) := by
        refine mem_sdiff_iff.mpr ⟨hxi, fun hxPrev ↦ ?_⟩
        obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxPrev
        obtain ⟨j, hji, hjC⟩ := mem_image_iff.mp hC
        have hj := (mem_of_mem_functions hf hjC).1
        have hjx : x ∈ f ‘ j := (value_eq_of_kpair_mem hf hjC).symm ▸ hxC
        have hle := hLeast ⟨j, IsOrdinal.nat hj⟩ ⟨hj, hjx⟩
        exact not_lt_of_ge hle hji
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp ((hRows α.val hi).2.2.1.symm ▸ hxRem)
      exact mem_sUnion_iff.mpr ⟨C, mem_sUnion_iff.mpr ⟨R ‘ α.val, value_mem_range hR hi, hC⟩, hxC⟩
  · intro A hA C hC hne
    obtain ⟨i, hi, hAi⟩ := hTag A hA
    obtain ⟨j, hj, hCj⟩ := hTag C hC
    rcases IsOrdinal.ω.trichotomy i hi j hj with hij | rfl | hji
    · exact hCross hi hj hij hAi hCj
    · exact (hRows i hi).2.2.2 A hAi C hCj hne
    · rw [inter_comm]; exact hCross hj hi hji hCj hAi

/-- A sequence of semiring members has a countable disjoint semiring refinement with the same
union. -/
theorem IsSemiringOfSubsetsOn.exists_countable_disjoint_refinement_sequence
    {B X f : V} (hB : IsSemiringOfSubsetsOn B X)
    (hCC : HasCountableChoice V) (hf : f ∈ B ^ (ω : V)) :
    ∃ D, D ⊆ B ∧ D ≤# (ω : V) ∧ ⋃ˢ D = ⋃ˢ range f ∧
      ∀ A ∈ D, ∀ C ∈ D, A ≠ C → A ∩ C = ∅ := by
  obtain ⟨R, _, _, hDB, hCount, hUnion, hDisjoint⟩ :=
    hB.exists_countable_disjoint_partition_sequence hCC hf
  exact ⟨⋃ˢ range R, hDB, hCount, hUnion, hDisjoint⟩

/-- Every countable semiring family can be replaced by a countable disjoint semiring family without
changing its union. -/
theorem IsSemiringOfSubsetsOn.exists_countable_disjoint_refinement
    {B X H : V} (hB : IsSemiringOfSubsetsOn B X)
    (hCC : HasCountableChoice V) (hHB : H ⊆ B) (hCount : H ≤# (ω : V)) :
    ∃ D, D ⊆ B ∧ D ≤# (ω : V) ∧ ⋃ˢ D = ⋃ˢ H ∧
      ∀ A ∈ D, ∀ C ∈ D, A ≠ C → A ∩ C = ∅ := by
  classical
  by_cases hNonempty : IsNonempty H
  · obtain ⟨f, hf, hRange⟩ := exists_surjection_of_cardLE hNonempty hCount
    obtain ⟨D, hDB, hDCount, hUnion, hDisjoint⟩ :=
      hB.exists_countable_disjoint_refinement_sequence hCC
        (mem_function_of_mem_function_of_subset hf hHB)
    exact ⟨D, hDB, hDCount, hRange ▸ hUnion, hDisjoint⟩
  · have hEmpty : H = ∅ := by
      ext x
      exact ⟨fun hx ↦ (hNonempty ⟨x, hx⟩).elim, fun hx ↦ (not_mem_empty hx).elim⟩
    exact ⟨∅, empty_subset B, cardLE_empty _, by rw [hEmpty],
      fun _ hA ↦ (not_mem_empty hA).elim⟩

/-! ### Finite-partition additivity, source splitting, and measure extension -/

/-- Finite-partition additivity on a semiring evaluates only a source member and its finite
disjoint partition. -/
def IsExtendedFinitePartitionAdditiveOn (μ B : V) : Prop :=
  μ ‘ (∅ : V) = realZero ∧ ∀ C ∈ B, ∀ H, H ⊆ B → IsFinite H →
    ⋃ˢ H = C → (∀ D ∈ H, ∀ E ∈ H, D ≠ E → D ∩ E = ∅) →
      HasIndexedExtendedSum (μ ↾ H) H (μ ‘ C)

instance IsExtendedFinitePartitionAdditiveOn.definable :
    ℒₛₑₜ-relation[V] IsExtendedFinitePartitionAdditiveOn := by
  unfold IsExtendedFinitePartitionAdditiveOn realZero; zdef

/-- A finite partition lying wholly on either side of a set bounds the two localized masses by its
indexed sum. -/
theorem IsOuterMeasureOn.split_le_finitePartitionSum {ν X A H C m s : V}
    (hν : IsOuterMeasureOn ν X) (hHX : ∀ D ∈ H, D ⊆ X)
    (hFinite : IsFinite H) (hUnion : ⋃ˢ H = C)
    (hSide : ∀ D ∈ H, D ⊆ A ∨ ∀ x ∈ D, x ∉ A)
    (hSum : HasIndexedExtendedSum m H s)
    (hMass : ∀ D ∈ H, m ‘ D = ν ‘ D) :
    extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ (C ∩ A)) (ν ‘ (C \ A))) s := by
  classical
  obtain ⟨N, hN, hCard⟩ := hFinite
  obtain ⟨e, he⟩ := hCard.symm.exists_bijective
  let F : V → V := fun i ↦ if i ∈ N then e ‘ i else ∅
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun y i ↦ (i ∈ N ∧ y = e ‘ i) ∨ (i ∉ N ∧ y = ∅)) := by zdef
    apply hd.of_iff
    intro v; change v 0 = F (v 1) ↔ _; dsimp [F]; split_ifs <;> simp_all
  have hfMap : ∀ i ∈ (ω : V), F i ∈ ℘ X := by
    intro i _; apply mem_power_iff.mpr; dsimp [F]; split_ifs with hi
    · exact hHX _ (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi))
    · exact empty_subset X
  let f := graphOfDefinable (ω : V) (℘ X) F hFd
  have hf : f ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hFd hfMap
  have hfv i hi : f ‘ i = F i := value_graphOfDefinable hFd hfMap hi
  have hPrefix i (hi : i ∈ N) : f ‘ i = e ‘ i := by
    simpa only [F, hi, ite_true] using hfv i (IsOrdinal.ω.transitive _ hN _ hi)
  have hU : subsetSequencePartialUnion X f N = C := by
    rw [← hUnion]
    ext x
    constructor
    · intro hx
      obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hx
      rw [hPrefix i hi] at hxi
      exact mem_sUnion_iff.mpr
        ⟨e ‘ i, range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi), hxi⟩
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiD⟩ := mem_range_iff.mp (he.2.2.symm ▸ hD)
      have hi := (mem_of_mem_functions he.1 hiD).1
      have hv := value_eq_of_kpair_mem he.1 hiD
      refine mem_subsetSequencePartialUnion.mpr ⟨hHX D hD x hxD, i, hi, ?_⟩
      rw [hPrefix i hi, hv]; exact hxD
  obtain ⟨a, _, _, hSu, hVa⟩ := hν.exists_massSeries hf
  obtain ⟨p, hp, _⟩ := hSu
  have hLocal : ∀ i ∈ (ω : V), extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ ((f ‘ i) ∩ A)) (ν ‘ ((f ‘ i) \ A))) (a ‘ i) := by
    intro i hi
    rw [hVa i hi]
    have hfX : f ‘ i ⊆ X :=
      mem_power_iff.mp (range_subset_of_mem_function hf _ (value_mem_range hf hi))
    rw [hν.split_mass_eq_of_one_side hfX (by
      rw [hfv i hi]
      dsimp [F]; split_ifs with hiN
      · exact hSide _ (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hiN))
      · exact Or.inl (empty_subset A))]
    exact extendedNonnegativeRealLE_refl (hν.value_mem hfX)
  have hFiniteSub : IsFiniteIndexedExtendedSubsum m H (p ‘ N) := by
    refine ⟨H, subset_refl H, N, hN, e, he, a, p, hp, fun i hi ↦ ?_, rfl⟩
    rw [hVa i (IsOrdinal.ω.transitive _ hN _ hi), hPrefix i hi,
      hMass _ (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi))]
  have hUpper := hSum.2.1.2 _ (mem_finiteExtendedSubsums.mpr
    ⟨range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hN), hFiniteSub⟩)
  have hBound := hν.partialUnion_split_le_partialSum hf hp hLocal N hN
  rw [hU] at hBound
  exact extendedNonnegativeRealLE_trans hBound hUpper

/-- Finite-partition additivity supplies the individual source split bound for every source set. -/
theorem IsOuterMeasureOn.source_split_of_finitePartitionAdditive {μ B ν X A : V}
    (hν : IsOuterMeasureOn ν X) (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hAgree : ∀ D ∈ B, ν ‘ D = μ ‘ D) (hA : A ∈ B) :
    ∀ C ∈ B, extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ (C ∩ A)) (ν ‘ (C \ A))) (μ ‘ C) := by
  intro C hC
  obtain ⟨H, hHB, hHF, hHU, _, hSides, hDis⟩ := hB.exists_split_partition hC hA
  have hSum := hAdd.2 C hC H hHB hHF hHU hDis
  apply hν.split_le_finitePartitionSum (fun D hD ↦ hB.1 D (hHB D hD)) hHF hHU
    (m := μ ↾ H) (hSum := hSum)
  · intro D hD
    rcases hSides D hD with hIn | hOut
    · exact Or.inl (fun x hx ↦ (mem_inter_iff.mp (hIn x hx)).2)
    · exact Or.inr (fun x hx ↦ (mem_sdiff_iff.mp (hOut x hx)).2)
  · intro D hD
    exact (restrict_value_eq_on_domain hμ hSum.1 hD).trans (hAgree D (hHB D hD)).symm

theorem IsOuterMeasureOn.source_measurable_of_finitePartitionAdditive {μ B ν X A : V}
    (hν : IsOuterMeasureOn ν X)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hAgree : ∀ D ∈ B, ν ‘ D = μ ‘ D) (hA : A ∈ B) :
    IsOuterMeasureMeasurable ν X A :=
  hν.measurable_of_source_split hVal hB.1 (hB.1 A hA)
    (hν.source_split_of_finitePartitionAdditive hB hμ hAdd hAgree hA)

/-- The cover construction extends the source and makes every source member measurable under
countable choice, finite-partition additivity, and countable-cover subadditivity. -/
theorem exists_coverOuterMeasure_sourceMeasurable (hCC : HasCountableChoice V)
    {μ B X : V} (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hSub : IsExtendedCoverSubadditiveOn μ B) :
    ∃ ν, IsOuterMeasureOn ν X ∧
      (∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E) ∧
      (∀ A ∈ B, ν ‘ A = μ ‘ A) ∧
      ∀ A ∈ B, IsOuterMeasureMeasurable ν X A := by
  obtain ⟨ν, hν, hVal, hAgree⟩ := exists_coverOuterMeasure_agreeing hCC
    hB.1 hμ hB.2.1 hAdd.1 hSub
  exact ⟨ν, hν, hVal, hAgree, fun _ hA ↦
    hν.source_measurable_of_finitePartitionAdditive hVal hB hμ hAdd hAgree hA⟩

/-- Measurable source members generate only measurable sets. -/
theorem IsOuterMeasureOn.generatedSigmaAlgebra_subset_measurable {ν X B : V}
    (hν : IsOuterMeasureOn ν X)
    (hB : ∀ A ∈ B, IsOuterMeasureMeasurable ν X A) :
    generatedSigmaAlgebra B X ⊆ outerMeasureMeasurableSets ν X :=
  generatedSigmaAlgebra_least hν.measurableSets_isSigmaAlgebra
    (fun A hA ↦ mem_outerMeasureMeasurableSets.mpr (hB A hA))

/-- The semiring source extends to a countably additive measure on its generated `σ`-algebra under
countable choice. -/
theorem exists_semiringGeneratedMeasureExtension (hCC : HasCountableChoice V)
    {μ B X : V} (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hSub : IsExtendedCoverSubadditiveOn μ B) :
    ∃ ρ, IsExtendedMeasureOn ρ (generatedSigmaAlgebra B X) X ∧
      (∀ A ∈ B, ρ ‘ A = μ ‘ A) ∧
      ∀ A ∈ generatedSigmaAlgebra B X, ρ ‘ A = coverOuterMeasureValue μ B A := by
  obtain ⟨ν, hν, hVal, hAgree, hMeas⟩ :=
    exists_coverOuterMeasure_sourceMeasurable hCC hB hμ hAdd hSub
  have hGen := generatedSigmaAlgebra_isSigmaAlgebra B X
  have hInside := hν.generatedSigmaAlgebra_subset_measurable hMeas
  have hSource : B ⊆ generatedSigmaAlgebra B X :=
    subset_generatedSigmaAlgebra (fun A hA ↦ mem_power_iff.mpr (hB.1 A hA))
  obtain ⟨η, hη, _, hηVal⟩ := hν.exists_inducedExtendedMeasure
  obtain ⟨ρ, hρ, hρVal⟩ := hη.exists_restriction hGen hInside
  refine ⟨ρ, hρ, fun A hA ↦ ?_, fun A hA ↦ ?_⟩
  · exact (hρVal A (hSource A hA)).trans
      ((hηVal A (hInside A (hSource A hA))).trans (hAgree A hA))
  · exact (hρVal A hA).trans
      ((hηVal A (hInside A hA)).trans (hVal A (hGen.1.subset_space A hA)))

/-- `σ`-finite source data give a `σ`-finite extension on the generated `σ`-algebra. -/
theorem exists_sigmaFiniteSemiringGeneratedMeasureExtension (hCC : HasCountableChoice V)
    {μ B X : V} (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hSub : IsExtendedCoverSubadditiveOn μ B) (hSigma : IsSigmaFiniteOn μ B X) :
    ∃ ρ, IsExtendedMeasureOn ρ (generatedSigmaAlgebra B X) X ∧
      IsSigmaFiniteOn ρ (generatedSigmaAlgebra B X) X ∧
      (∀ A ∈ B, ρ ‘ A = μ ‘ A) ∧
      ∀ A ∈ generatedSigmaAlgebra B X, ρ ‘ A = coverOuterMeasureValue μ B A := by
  obtain ⟨ρ, hρ, hAgree, hVal⟩ := exists_semiringGeneratedMeasureExtension hCC hB hμ hAdd hSub
  have hSource : B ⊆ generatedSigmaAlgebra B X :=
    subset_generatedSigmaAlgebra (fun A hA ↦ mem_power_iff.mpr (hB.1 A hA))
  exact ⟨ρ, hρ, hSigma.mono_of_agreement hSource hAgree, hAgree, hVal⟩

/-! ### Source monotonicity, finite cover bounds, and compact cover bounds -/

/-- Every term is bounded by its indexed nonnegative sum. -/
theorem HasIndexedExtendedSum.term_le {a H s i : V}
    (hs : HasIndexedExtendedSum a H s) (hi : i ∈ H) :
    extendedNonnegativeRealLE (a ‘ i) s := by
  have hSingleton : HasIndexedExtendedSum (a ↾ ({i} : V)) {i} (a ‘ i) :=
    hasIndexedExtendedSum_restrict_singleton (μ := a) (B := H) (C := i) hs.1 hi
  have hSub : ({i} : V) ⊆ H := fun j hj ↦ (mem_singleton_iff.mp hj).symm ▸ hi
  have he : identity ({i} : V) ∈ H ^ ({i} : V) :=
    mem_function_of_mem_function_of_subset (identity_mem_function ({i} : V)) hSub
  have hTerms : ∀ j ∈ ({i} : V), (a ↾ ({i} : V)) ‘ j = a ‘ ((identity ({i} : V)) ‘ j) := by
    intro j hj
    have hIdentity : (identity ({i} : V)) ‘ j = j := value_eq_of_kpair_mem
      (identity_mem_function ({i} : V)) (kpair_mem_identity_iff.mpr ⟨hj, rfl⟩)
    exact (restrict_value_eq_on_domain hs.1 hSingleton.1 hj).trans
      (congrArg (fun z ↦ a ‘ z) hIdentity).symm
  exact hSingleton.le_of_injective_relabelling
    (a := a ↾ ({i} : V)) (b := a) (I := ({i} : V)) (Y := H)
    (e := identity ({i} : V)) (s := a ‘ i) (t := s)
    hs he (identity_injective ({i} : V)) hTerms

/-- Finite-partition additivity on a semiring implies monotonicity between source members. -/
theorem IsExtendedFinitePartitionAdditiveOn.source_mono {μ B X C A : V}
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hC : C ∈ B) (hA : A ∈ B) (hCA : C ⊆ A) :
    extendedNonnegativeRealLE (μ ‘ C) (μ ‘ A) := by
  obtain ⟨H, hHB, hHF, hUnion, hIntersection, _, hDisjoint⟩ := hB.exists_split_partition hA hC
  have hInter : A ∩ C = C := by
    ext x; exact ⟨fun hx ↦ (mem_inter_iff.mp hx).2, fun hx ↦ mem_inter_iff.mpr ⟨hCA x hx, hx⟩⟩
  have hCH : C ∈ H := hInter ▸ hIntersection
  have hSum : HasIndexedExtendedSum (μ ↾ H) H (μ ‘ A) :=
    hAdd.2 A hA H hHB hHF hUnion hDisjoint
  have hBound := hSum.term_le hCH
  rwa [restrict_value_eq_on_domain hμ hSum.1 hCH] at hBound

/-- A finite disjoint subfamily lying inside a source member has total mass bounded by that source
member. -/
theorem IsExtendedFinitePartitionAdditiveOn.disjoint_family_sum_le {μ B X C J s : V}
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hC : C ∈ B)
    (hJ : IsFinite J) (hJB : J ⊆ B) (hJC : ⋃ˢ J ⊆ C)
    (hDis : ∀ D ∈ J, ∀ E ∈ J, D ≠ E → D ∩ E = ∅)
    (hs : HasIndexedExtendedSum (μ ↾ J) J s) :
    extendedNonnegativeRealLE s (μ ‘ C) := by
  obtain ⟨F, hF, hJF⟩ := hB.exists_partition_extending_disjoint_family hC hJ hJB hJC hDis
  have hFull : HasIndexedExtendedSum (μ ↾ F) F (μ ‘ C) :=
    hAdd.2 C hC F hF.1 hF.2.1 hF.2.2.1 hF.2.2.2
  apply hs.le_of_subset hFull hJF
  intro D hD
  rw [restrict_value_eq_on_domain hμ hs.1 hD,
    restrict_value_eq_on_domain hμ hFull.1 (hJF D hD)]

/-- A finite semiring cover bounds the mass of a source member by the sum of the covering masses. -/
theorem IsExtendedFinitePartitionAdditiveOn.finite_cover_le {μ B X C H t : V}
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hC : C ∈ B)
    (hH : IsFinite H) (hHB : H ⊆ B) (hCover : C ⊆ ⋃ˢ H)
    (ht : HasIndexedExtendedSum (μ ↾ H) H t) :
    extendedNonnegativeRealLE (μ ‘ C) t := by
  classical
  obtain ⟨G, hG, hSep⟩ := hB.exists_finite_separating_partition hC hH hHB
  let L := {D ∈ G ; D ≠ (∅ : V)}
  have hLG : L ⊆ G := sep_subset
  have hLB : L ⊆ B := fun D hD ↦ hG.1 D (hLG D hD)
  have hLF : IsFinite L := hG.2.1.of_subset hLG
  have hParent : ∀ D ∈ L, ∃ A ∈ H, D ⊆ A := by
    intro D hD
    obtain ⟨x, hxD⟩ := ne_empty_iff_isNonempty.mp (mem_sep_iff.mp hD).2
    have hxC : x ∈ C := hG.2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hLG D hD, hxD⟩
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp (hCover x hxC)
    rcases hSep A hA D (hLG D hD) with hDA | hDis
    · exact ⟨A, hA, hDA⟩
    · exact (hDis x hxD hxA).elim
  obtain ⟨f, hf, hOwner⟩ := exists_function_on_finite_of_definableRelation hLF
    (show ℒₛₑₜ-relation[V] (fun D A ↦ D ⊆ A) from by zdef) hParent
  let Row := fun A : V ↦ {D ∈ L ; f ‘ D = A}
  have hRowDef : ℒₛₑₜ-function₁[V] Row := by
    have hd : ℒₛₑₜ-relation[V] (fun J A ↦ ∀ D, D ∈ J ↔ D ∈ L ∧ f ‘ D = A) := by zdef
    apply hd.of_iff
    intro v; change v 0 = Row (v 1) ↔ _; simp only [mem_ext_iff, Row, mem_sep_iff]
  have hRowLB : ∀ A, Row A ⊆ B := fun _ D hD ↦ hLB D (mem_sep_iff.mp hD).1
  have hRMap : ∀ A ∈ H, Row A ∈ ℘ B := fun A _ ↦ mem_power_iff.mpr (hRowLB A)
  let R := graphOfDefinable H (℘ B) Row hRowDef
  have hR : R ∈ (℘ B) ^ H := graphOfDefinable_mem_function hRowDef hRMap
  have hRv : ∀ A ∈ H, R ‘ A = Row A := fun _ hA ↦ value_graphOfDefinable hRowDef hRMap hA
  have hRowL : ∀ A ∈ H, R ‘ A ⊆ L := fun A hA D hD ↦ (mem_sep_iff.mp (hRv A hA ▸ hD)).1
  have hRowB : ∀ A ∈ H, R ‘ A ⊆ B := fun A hA D hD ↦ hLB D (hRowL A hA D hD)
  have hRowFinite : ∀ A ∈ H, IsFinite (R ‘ A) := fun A hA ↦ hLF.of_subset (hRowL A hA)
  have hRowDis : ∀ A ∈ H, ∀ D ∈ R ‘ A, ∀ E ∈ R ‘ A, D ≠ E → D ∩ E = ∅ :=
    fun A hA D hD E hE hDE ↦ hG.2.2.2 D (hLG D (hRowL A hA D hD)) E (hLG E (hRowL A hA E hE)) hDE
  have hRowInside : ∀ A ∈ H, ⋃ˢ (R ‘ A) ⊆ A := by
    intro A hA x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    rw [hRv A hA] at hD
    obtain ⟨hDL, hDA⟩ := mem_sep_iff.mp hD
    exact hDA ▸ hOwner D hDL x hxD
  obtain ⟨ν, hν, hRowSum⟩ := exists_indexedExtendedRowCosts hR hμ
  obtain ⟨s, hs⟩ := exists_indexedExtendedSum hν
  have hOverlap : ∀ A ∈ H, ∀ E ∈ H, A ≠ E → ∀ D ∈ R ‘ A, D ∈ R ‘ E → μ ‘ D = realZero := by
    intro A hA E hE hAE D hDA hDE
    rw [hRv A hA] at hDA; rw [hRv E hE] at hDE
    exact (hAE ((mem_sep_iff.mp hDA).2.symm.trans (mem_sep_iff.mp hDE).2)).elim
  have hFlat : ⋃ˢ (R “ H) = L := by
    ext D
    constructor
    · intro hD
      obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
      obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
      exact hRowL A hA D ((value_eq_of_kpair_mem hR hAJ).symm ▸ hDJ)
    · intro hD
      have hA : f ‘ D ∈ H := range_subset_of_mem_function hf _ (value_mem_range hf hD)
      have hDR : D ∈ R ‘ (f ‘ D) := by rw [hRv _ hA]; exact mem_sep_iff.mpr ⟨hD, rfl⟩
      obtain ⟨J, _, hAJ⟩ := exists_of_mem_function hR (f ‘ D) hA
      exact mem_sUnion_iff.mpr ⟨J, mem_image_iff.mpr ⟨f ‘ D, hA, hAJ⟩,
        (value_eq_of_kpair_mem hR hAJ) ▸ hDR⟩
  have hFlatten := finite_indexed_rows_sum hH hR hμ hs hRowFinite hRowSum hOverlap
  rw [hFlat] at hFlatten
  have hGSum : HasIndexedExtendedSum (μ ↾ G) G (μ ‘ C) :=
    hAdd.2 C hC G hG.1 hG.2.1 hG.2.2.1 hG.2.2.2
  have hEq : μ ‘ C = s := by
    apply hGSum.eq_of_finite_support_congr hFlatten hG.2.1 hLF
    · intro D hDG hDL
      rw [restrict_value_eq_on_domain hμ hGSum.1 hDG,
        restrict_value_eq_on_domain hμ hFlatten.1 hDL]
    · intro D hDG hDL
      have hEmpty : D = ∅ := by by_contra hne; exact hDL (mem_sep_iff.mpr ⟨hDG, hne⟩)
      rw [restrict_value_eq_on_domain hμ hGSum.1 hDG, hEmpty, hAdd.1]
    · intro D hDL hDG; exact (hDG (hLG D hDL)).elim
  have hBound : extendedNonnegativeRealLE s t := by
    apply hs.finite_mono ht hH
    intro A hA
    rw [restrict_value_eq_on_domain hμ ht.1 hA]
    exact hAdd.disjoint_family_sum_le hB hμ (hHB A hA) (hRowFinite A hA)
      (hRowB A hA) (hRowInside A hA) (hRowDis A hA) (hRowSum A hA)
  exact hEq.symm ▸ hBound

/-- The finite-cover bound in an enumeration, counting repeated covering sets with their full
multiplicity. -/
theorem IsExtendedFinitePartitionAdditiveOn.finite_cover_le_partialSum
    {μ B X C f a p N : V} (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hC : C ∈ B)
    (hf : f ∈ B ^ (ω : V)) (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hN : N ∈ (ω : V)) (hTerms : ∀ i ∈ N, a ‘ i = μ ‘ (f ‘ i))
    (hCover : C ⊆ ⋃ˢ (f “ N)) :
    extendedNonnegativeRealLE (μ ‘ C) (p ‘ N) := by
  have hNω : N ⊆ (ω : V) := IsOrdinal.ω.transitive _ hN
  have hImageFinite : IsFinite (f “ N) :=
    (IsFinite.of_mem_ω hN).image_of_mem_function hf hNω
  have hImageB : (f “ N) ⊆ B := fun _ hD ↦ by
    obtain ⟨_, _, hiD⟩ := mem_image_iff.mp hD
    exact (mem_of_mem_functions hf hiD).2
  have hRestr := restrict_mem_function_of_mapsTo hμ hImageB (fun D hD ↦
    range_subset_of_mem_function hμ _ (value_mem_range hμ (hImageB D hD)))
  obtain ⟨s, hs⟩ := exists_indexedExtendedSum hRestr
  exact extendedNonnegativeRealLE_trans
    (hAdd.finite_cover_le hB hμ hC hImageFinite hImageB hCover hs)
    (finite_image_indexed_sum_le_partialSum hf hμ hp hN hTerms hs)

/-- A source set lying inside a compact set is bounded by a countable cover's cost, provided open
sets inside the source cover members cover the compact set. -/
theorem IsExtendedFinitePartitionAdditiveOn.compact_cover_le
    {μ B X E T K f g a s : V} (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hE : E ∈ B)
    (hK : IsCompactSubset T K) (hInside : E ⊆ K)
    (hf : f ∈ B ^ (ω : V)) (hg : g ∈ (Topology.topology T) ^ (ω : V))
    (hContain : ∀ i ∈ (ω : V), g ‘ i ⊆ f ‘ i)
    (hCover : K ⊆ ⋃ˢ (range g)) (hs : HasExtendedNonnegativeSum a s)
    (hTerms : ∀ i ∈ (ω : V), a ‘ i = μ ‘ (f ‘ i)) :
    extendedNonnegativeRealLE (μ ‘ E) s := by
  obtain ⟨N, hN, hKN⟩ := hK.exists_finite_prefix_subcover hg hCover
  have hNω : N ⊆ (ω : V) := IsOrdinal.ω.transitive _ hN
  have hEN : E ⊆ ⋃ˢ (f “ N) := by
    intro x hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp (hKN x (hInside x hx))
    obtain ⟨i, hi, hiU⟩ := mem_image_iff.mp hU
    have hxgi : x ∈ g ‘ i := (value_eq_of_kpair_mem hg hiU).symm ▸ hxU
    have hxfi := hContain i (hNω i hi) x hxgi
    obtain ⟨F, _, hiF⟩ := exists_of_mem_function hf i (hNω i hi)
    exact mem_sUnion_iff.mpr ⟨F, mem_image_iff.mpr ⟨i, hi, hiF⟩,
      (value_eq_of_kpair_mem hf hiF) ▸ hxfi⟩
  obtain ⟨p, hp, hSup⟩ := hs
  exact extendedNonnegativeRealLE_trans
    (hAdd.finite_cover_le_partialSum hB hμ hE hf hp hN
      (fun i hi ↦ hTerms i (hNω i hi)) hEN)
    (hSup.1.2 _ (value_mem_range hp.2.1 hN))

/-! ### `σ`-finite envelopes, small-excess disjoint covers, and completion -/

/-- Every carrier-contained set has a measurable envelope in the generated `σ`-algebra of a
`σ`-finite measurable cover source. -/
theorem IsOuterMeasureOn.exists_sigmaFinite_source_measurable_envelope
    {ν μ B X A : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hBX : ∀ D ∈ B, D ⊆ X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) (hAX : A ⊆ X) :
    ∃ U ∈ generatedSigmaAlgebra B X, A ⊆ U ∧ IsOuterMeasureMeasurable ν X U ∧
      ∀ D, IsOuterMeasureMeasurable ν X D → D ⊆ U \ A → ν ‘ D = realZero := by
  obtain ⟨f, hf, hCoverX, hFinite⟩ := hSigma
  have hGen := generatedSigmaAlgebra_isSigmaAlgebra B X
  have hGenMeas := hν.generatedSigmaAlgebra_subset_measurable hMeas
  let R : V → V → Prop := fun n U ↦ A ∩ (f ‘ n) ⊆ U ∧
    ∀ D, IsOuterMeasureMeasurable ν X D → D ⊆ U \ (A ∩ (f ‘ n)) → ν ‘ D = realZero
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; unfold realZero; zdef
  obtain ⟨g, hg, hChosen⟩ := hCC.select_definable_relation
    (Y := generatedSigmaAlgebra B X) (CardLE.refl (ω : V)) R hR (by
      intro n hn
      have hfB : f ‘ n ∈ B := range_subset_of_mem_function hf _ (value_mem_range hf hn)
      have hLocalX : A ∩ (f ‘ n) ⊆ X := fun x hx ↦ hAX x (mem_inter_iff.mp hx).1
      have hLocalFinite : ν ‘ (A ∩ (f ‘ n)) ∈ (reals : V) :=
        hν.value_real_of_subset_finite (hBX _ hfB)
          (fun x hx ↦ (mem_inter_iff.mp hx).2) (hFinite n hn)
      obtain ⟨U, hUGen, hLocalU, _, hEnvelope⟩ :=
        hν.exists_sigmaEnvelope_of_mass_approximation hCC hGen hLocalX hLocalFinite (by
          intro ε hε
          obtain ⟨H, _, _, hCover, hGenerated, hUnionMeas, hUnionSmall⟩ :=
            hν.exists_countable_source_cover_mass_lt_add hVal hBX hMeas hLocalX hLocalFinite hε
          refine ⟨⋃ˢ H, hGenerated, hCover, ?_⟩
          rw [extendedNonnegativeRealAdd_eq_realAdd hLocalFinite hε.2.1]
          exact (realLE_of_realLT hUnionSmall).to_extendedNonnegativeRealLE
            ((zero_extendedNonnegativeRealLE (hν.value_mem hUnionMeas.1)).to_realLE hUnionSmall.1))
      exact ⟨U, hUGen, hLocalU, hEnvelope⟩)
  have hHullMeas (n : V) (hn : n ∈ (ω : V)) : IsOuterMeasureMeasurable ν X (g ‘ n) :=
    mem_outerMeasureMeasurableSets.mp
      (hGenMeas _ (range_subset_of_mem_function hg _ (value_mem_range hg hn)))
  let U : V := ⋃ˢ range g
  have hUGen : U ∈ generatedSigmaAlgebra B X :=
    hGen.2 _ (range_subset_of_mem_function hg)
      (range_cardLE_omega_of_mem_function_of_cardLE_omega hg (CardLE.refl (ω : V)))
  have hAU : A ⊆ U := by
    intro x hx
    have hxX := hAX x hx
    rw [hCoverX] at hxX
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxX
    obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
    have hn := (mem_of_mem_functions hf hnC).1
    have hxLocal : x ∈ A ∩ (f ‘ n) :=
      mem_inter_iff.mpr ⟨hx, (value_eq_of_kpair_mem hf hnC).symm ▸ hxC⟩
    exact mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn, (hChosen n hn).1 x hxLocal⟩
  refine ⟨U, hUGen, hAU, mem_outerMeasureMeasurableSets.mp (hGenMeas U hUGen), ?_⟩
  intro D hD hGap
  have hdDef : ℒₛₑₜ-function₁[V] (fun n ↦ D ∩ (g ‘ n)) := by zdef
  have hdMap : ∀ n ∈ (ω : V), D ∩ (g ‘ n) ∈ ℘ X :=
    fun _ _ ↦ mem_power_iff.mpr (fun x hx ↦ hD.1 x (mem_inter_iff.mp hx).1)
  let d := graphOfDefinable (ω : V) (℘ X) (fun n ↦ D ∩ (g ‘ n)) hdDef
  have hd : d ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hdDef hdMap
  have hDVal (n : V) (hn : n ∈ (ω : V)) : d ‘ n = D ∩ (g ‘ n) :=
    value_graphOfDefinable hdDef hdMap hn
  have hNull : ∀ n ∈ (ω : V), ν ‘ (d ‘ n) = realZero := by
    intro n hn
    rw [hDVal n hn]
    apply (hChosen n hn).2 _ (hD.inter hν (hHullMeas n hn))
    intro x hx
    obtain ⟨hxD, hxG⟩ := mem_inter_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hxG,
      fun hxLocal ↦ (mem_sdiff_iff.mp (hGap x hxD)).2 (mem_inter_iff.mp hxLocal).1⟩
  have hUnion : ⋃ˢ range d = D := by
    ext x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
      have hn := (mem_of_mem_functions hd hnC).1
      have hxDN : x ∈ d ‘ n := (value_eq_of_kpair_mem hd hnC).symm ▸ hxC
      rw [hDVal n hn] at hxDN
      exact (mem_inter_iff.mp hxDN).1
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp (mem_sdiff_iff.mp (hGap x hx)).1
      obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
      have hn := (mem_of_mem_functions hg hnC).1
      refine mem_sUnion_iff.mpr ⟨d ‘ n, value_mem_range hd hn, ?_⟩
      rw [hDVal n hn]
      exact mem_inter_iff.mpr ⟨hx, (value_eq_of_kpair_mem hg hnC).symm ▸ hxC⟩
  simpa only [hUnion] using hν.null_sequence_union hd hNull

theorem IsOuterMeasureOn.exists_sigmaFinite_semiring_measurable_envelope
    {ν μ B X A : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) (hAX : A ⊆ X) :
    ∃ U ∈ generatedSigmaAlgebra B X, A ⊆ U ∧ IsOuterMeasureMeasurable ν X U ∧
      ∀ D, IsOuterMeasureMeasurable ν X D → D ⊆ U \ A → ν ‘ D = realZero :=
  hν.exists_sigmaFinite_source_measurable_envelope hCC hVal hB.1 hMeas hSigma hAX

/-- `σ`-finite measurable source sets admit countable source covers with arbitrarily small excess
for every measurable set, including sets of infinite mass. -/
theorem IsOuterMeasureOn.exists_sigmaFinite_source_cover_excess_le
    {ν μ B X A ε : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hBX : ∀ D ∈ B, D ⊆ X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) (hA : IsOuterMeasureMeasurable ν X A)
    (hε : realLT realZero ε) :
    ∃ H, H ⊆ B ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H ∧
      ⋃ˢ H ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ H) ∧
      extendedNonnegativeRealLE (ν ‘ ((⋃ˢ H) \ A)) ε := by
  obtain ⟨f, hf, hCoverX, hFinite⟩ := hSigma
  have hfB (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ B :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  obtain ⟨a, ha, s, hs, hsε, hPos⟩ := exists_positive_extendedSummable_budget_zf hε
  let R : V → V → Prop := fun n J ↦ J ≤# (ω : V) ∧
    A ∩ (f ‘ n) ⊆ ⋃ˢ J ∧
    extendedNonnegativeRealLE (ν ‘ ((⋃ˢ J) \ (A ∩ (f ‘ n)))) (a ‘ n)
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; zdef
  obtain ⟨g, hg, hChosen⟩ := hCC.select_definable_relation
    (Y := ℘ B) (CardLE.refl (ω : V)) R hR (by
      intro n hn
      have hLocal : IsOuterMeasureMeasurable ν X (A ∩ (f ‘ n)) :=
        hA.inter hν (hMeas _ (hfB n hn))
      have hLocalFinite : ν ‘ (A ∩ (f ‘ n)) ∈ (reals : V) :=
        hν.value_real_of_subset_finite (hBX _ (hfB n hn))
          (fun x hx ↦ (mem_inter_iff.mp hx).2) (hFinite n hn)
      obtain ⟨J, hJB, hCount, hCover, _, _, hSmall⟩ :=
        hν.exists_countable_source_cover_excess_lt hVal hBX hMeas hLocal hLocalFinite (hPos n hn)
      exact ⟨J, mem_power_iff.mpr hJB, hCount, hCover,
        hν.value_mem (fun x hx ↦ by
          obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (mem_sdiff_iff.mp hx).1
          exact hBX D (hJB D hD) x hxD),
        range_subset_of_mem_function ha _ (value_mem_range ha hn),
        (realLE_of_realLT hSmall).2.2⟩)
  have hgB (n : V) (hn : n ∈ (ω : V)) : g ‘ n ⊆ B :=
    mem_power_iff.mp (range_subset_of_mem_function hg _ (value_mem_range hg hn))
  have hUnionX (n : V) (hn : n ∈ (ω : V)) : ⋃ˢ (g ‘ n) ⊆ X := fun x hx ↦ by
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact hBX D (hgB n hn D hD) x hxD
  let H : V := ⋃ˢ range g
  have hHB : H ⊆ B := fun D hD ↦ by
    obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
    obtain ⟨n, hnJ⟩ := mem_range_iff.mp hJ
    have hn := (mem_of_mem_functions hg hnJ).1
    exact hgB n hn D ((value_eq_of_kpair_mem hg hnJ).symm ▸ hDJ)
  have hCount : H ≤# (ω : V) := hCC.sUnion_range_countable hg (fun n hn ↦ (hChosen n hn).1)
  have hCX : ⋃ˢ H ⊆ X := fun x hx ↦ by
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact hBX D (hHB D hD) x hxD
  have hCover : A ⊆ ⋃ˢ H := by
    intro x hx
    have hxX := hA.1 x hx
    rw [hCoverX] at hxX
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hxX
    obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
    have hn := (mem_of_mem_functions hf hnD).1
    have hxLocal : x ∈ A ∩ (f ‘ n) := mem_inter_iff.mpr
      ⟨hx, (value_eq_of_kpair_mem hf hnD).symm ▸ hxD⟩
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp ((hChosen n hn).2.1 x hxLocal)
    exact mem_sUnion_iff.mpr ⟨C, mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn, hC⟩, hxC⟩
  have hdDef : ℒₛₑₜ-function₁[V] (fun n ↦ (⋃ˢ (g ‘ n)) \ A) := by zdef
  have hdMap : ∀ n ∈ (ω : V), (⋃ˢ (g ‘ n)) \ A ∈ ℘ X :=
    fun n hn ↦ mem_power_iff.mpr (fun x hx ↦ hUnionX n hn x (mem_sdiff_iff.mp hx).1)
  let d := graphOfDefinable (ω : V) (℘ X) (fun n ↦ (⋃ˢ (g ‘ n)) \ A) hdDef
  have hd : d ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hdDef hdMap
  have hdVal (n : V) (hn : n ∈ (ω : V)) : d ‘ n = (⋃ˢ (g ‘ n)) \ A :=
    value_graphOfDefinable hdDef hdMap hn
  have hDiffCover : (⋃ˢ H) \ A ⊆ ⋃ˢ range d := by
    intro x hx
    obtain ⟨hxH, hxNot⟩ := mem_sdiff_iff.mp hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hxH
    obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
    obtain ⟨n, hnJ⟩ := mem_range_iff.mp hJ
    have hn := (mem_of_mem_functions hg hnJ).1
    refine mem_sUnion_iff.mpr ⟨d ‘ n, value_mem_range hd hn, ?_⟩
    rw [hdVal n hn]
    exact mem_sdiff_iff.mpr
      ⟨mem_sUnion_iff.mpr ⟨D, (value_eq_of_kpair_mem hg hnJ).symm ▸ hDJ, hxD⟩, hxNot⟩
  obtain ⟨b, hb, t, ht, hMass⟩ := hν.exists_massSeries hd
  have hTerms : ∀ n ∈ (ω : V), extendedNonnegativeRealLE (b ‘ n) (a ‘ n) := by
    intro n hn
    rw [hMass n hn, hdVal n hn]
    have hLocalDiff : (⋃ˢ (g ‘ n)) \ (A ∩ (f ‘ n)) ⊆ X :=
      fun x hx ↦ hUnionX n hn x (mem_sdiff_iff.mp hx).1
    apply extendedNonnegativeRealLE_trans
      (hν.2.2.1 _ (fun x hx ↦ hUnionX n hn x (mem_sdiff_iff.mp hx).1) _ hLocalDiff ?_)
      (hChosen n hn).2.2
    intro x hx
    obtain ⟨hxU, hxA⟩ := mem_sdiff_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hxU, fun hh ↦ hxA (mem_inter_iff.mp hh).1⟩
  have hBudget : extendedNonnegativeRealLE s ε :=
    ⟨(hs.term_le zero_mem_ω).2.1,
      mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT hε)),
      (realLE_of_realLT hsε).2.2⟩
  have hSmall := extendedNonnegativeRealLE_trans
    (hν.countable_cover_le_sum hd hb hMass ht
      (fun x hx ↦ hCX x (mem_sdiff_iff.mp hx).1) hDiffCover)
    (extendedNonnegativeRealLE_trans (ht.mono hs hTerms) hBudget)
  have hSourceGen : B ⊆ generatedSigmaAlgebra B X :=
    subset_generatedSigmaAlgebra (fun D hD ↦ mem_power_iff.mpr (hBX D hD))
  have hGen : ⋃ˢ H ∈ generatedSigmaAlgebra B X :=
    (generatedSigmaAlgebra_isSigmaAlgebra B X).2 H (subset_trans hHB hSourceGen) hCount
  have hMeasU : IsOuterMeasureMeasurable ν X (⋃ˢ H) :=
    mem_outerMeasureMeasurableSets.mp (hν.measurableSets_isSigmaAlgebra.2 H
      (fun D hD ↦ mem_outerMeasureMeasurableSets.mpr (hMeas D (hHB D hD))) hCount)
  exact ⟨H, hHB, hCount, hCover, hGen, hMeasU, hSmall⟩

theorem IsOuterMeasureOn.exists_sigmaFinite_semiring_cover_excess_le
    {ν μ B X A ε : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) (hA : IsOuterMeasureMeasurable ν X A)
    (hε : realLT realZero ε) :
    ∃ H, H ⊆ B ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H ∧
      ⋃ˢ H ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ H) ∧
      extendedNonnegativeRealLE (ν ‘ ((⋃ˢ H) \ A)) ε :=
  hν.exists_sigmaFinite_source_cover_excess_le hCC hVal hB.1 hMeas hSigma hA hε

/-- A disjoint source cover with small excess exists for arbitrary Carathéodory-measurable sets. -/
theorem IsOuterMeasureOn.exists_sigmaFinite_semiring_disjoint_cover_excess_le
    {ν μ B X A ε : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) (hA : IsOuterMeasureMeasurable ν X A)
    (hε : realLT realZero ε) :
    ∃ D, D ⊆ B ∧ D ≤# (ω : V) ∧ A ⊆ ⋃ˢ D ∧
      (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
      ⋃ˢ D ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ D) ∧
      extendedNonnegativeRealLE (ν ‘ ((⋃ˢ D) \ A)) ε := by
  obtain ⟨H, hHB, hCount, hCover, hGen, hMeasU, hSmall⟩ :=
    hν.exists_sigmaFinite_semiring_cover_excess_le hCC hVal hB hMeas hSigma hA hε
  obtain ⟨D, hDB, hDCount, hUnion, hDisjoint⟩ :=
    hB.exists_countable_disjoint_refinement hCC hHB hCount
  exact ⟨D, hDB, hDCount, hUnion.symm ▸ hCover, hDisjoint,
    hUnion.symm ▸ hGen, hUnion.symm ▸ hMeasU, hUnion.symm ▸ hSmall⟩

/-- Generated-`σ`-algebra form of disjoint approximation. -/
theorem IsOuterMeasureOn.exists_generatedSigma_disjoint_cover_excess_le
    {ν μ B X A ε : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) (hA : A ∈ generatedSigmaAlgebra B X)
    (hε : realLT realZero ε) :
    ∃ D, D ⊆ B ∧ D ≤# (ω : V) ∧ A ⊆ ⋃ˢ D ∧
      (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
      ⋃ˢ D ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ D) ∧
      extendedNonnegativeRealLE (ν ‘ ((⋃ˢ D) \ A)) ε :=
  hν.exists_sigmaFinite_semiring_disjoint_cover_excess_le hCC hVal hB hMeas hSigma
    (mem_outerMeasureMeasurableSets.mp (hν.generatedSigmaAlgebra_subset_measurable hMeas A hA)) hε

/-- Every measurable set is between generated-`σ`-algebra sets with a null gap. -/
theorem IsOuterMeasureOn.exists_semiringGeneratedSigmaNullSandwich
    {ν μ B X A : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) (hA : IsOuterMeasureMeasurable ν X A) :
    ∃ L ∈ generatedSigmaAlgebra B X, ∃ U ∈ generatedSigmaAlgebra B X,
      L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero := by
  apply hν.exists_sigmaNullSandwich_of_excess_approximation hCC
    (generatedSigmaAlgebra_isSigmaAlgebra B X) ?_ hA
  intro E hE ε hε
  obtain ⟨H, _, _, hCover, hGen, _, hSmall⟩ :=
    hν.exists_sigmaFinite_semiring_cover_excess_le hCC hVal hB hMeas hSigma hE hε
  exact ⟨⋃ˢ H, hGen, hCover, hSmall⟩

/-- Null sandwiches characterize the full Carathéodory `σ`-algebra. -/
theorem IsOuterMeasureOn.measurable_iff_semiringGeneratedSigmaNullSandwich
    {ν μ B X A : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) :
    IsOuterMeasureMeasurable ν X A ↔
      ∃ L ∈ generatedSigmaAlgebra B X, ∃ U ∈ generatedSigmaAlgebra B X,
        L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero :=
  hν.measurable_iff_sigma_null_sandwich (generatedSigmaAlgebra_isSigmaAlgebra B X)
    (hν.generatedSigmaAlgebra_subset_measurable hMeas)
    (fun _ hD ↦ hν.exists_semiringGeneratedSigmaNullSandwich hCC hVal hB hMeas hSigma hD)

/-- The measurable sets of a `σ`-finite semiring cover outer measure are the null completion of
the source-generated `σ`-algebra. -/
theorem IsOuterMeasureOn.semiringGeneratedSigmaNullCompletion_eq_measurableSets
    {ν μ B X : V} (hν : IsOuterMeasureOn ν X)
    (hCC : HasCountableChoice V)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X)
    (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hSigma : IsSigmaFiniteOn ν B X) :
    sigmaNullCompletion ν (generatedSigmaAlgebra B X) X = outerMeasureMeasurableSets ν X :=
  hν.sigmaNullCompletion_eq_measurableSets (generatedSigmaAlgebra_isSigmaAlgebra B X)
    (hν.generatedSigmaAlgebra_subset_measurable hMeas)
    (fun _ hD ↦ hν.exists_semiringGeneratedSigmaNullSandwich hCC hVal hB hMeas hSigma hD)

/-- `σ`-finite semiring source data give a cover-infimum outer measure whose measurable sets
admit disjoint source covers with arbitrarily small excess and generated-`σ`-algebra null
sandwiches. -/
theorem exists_semiringCoverOuterMeasure_withCompletion
    (hCC : HasCountableChoice V) {μ B X : V}
    (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hSub : IsExtendedCoverSubadditiveOn μ B)
    (hSigmaμ : IsSigmaFiniteOn μ B X) :
    ∃ ν, IsOuterMeasureOn ν X ∧
      (∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E) ∧
      (∀ E ∈ B, ν ‘ E = μ ‘ E) ∧
      (∀ E ∈ B, IsOuterMeasureMeasurable ν X E) ∧
      IsSigmaFiniteOn ν B X ∧
      (∀ A, IsOuterMeasureMeasurable ν X A →
        ∀ ε, realLT realZero ε →
          ∃ D, D ⊆ B ∧ D ≤# (ω : V) ∧ A ⊆ ⋃ˢ D ∧
            (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
            ⋃ˢ D ∈ generatedSigmaAlgebra B X ∧
            IsOuterMeasureMeasurable ν X (⋃ˢ D) ∧
            extendedNonnegativeRealLE (ν ‘ ((⋃ˢ D) \ A)) ε) ∧
      ∀ A, IsOuterMeasureMeasurable ν X A →
        ∃ L ∈ generatedSigmaAlgebra B X, ∃ U ∈ generatedSigmaAlgebra B X,
          L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero := by
  obtain ⟨ν, hν, hVal, hAgree, hMeas⟩ :=
    exists_coverOuterMeasure_sourceMeasurable hCC hB hμ hAdd hSub
  have hSigma : IsSigmaFiniteOn ν B X :=
    hSigmaμ.mono_of_agreement (subset_refl _) hAgree
  exact ⟨ν, hν, hVal, hAgree, hMeas, hSigma,
    fun _ hA _ hε ↦ hν.exists_sigmaFinite_semiring_disjoint_cover_excess_le
      hCC hVal hB hMeas hSigma hA hε,
    fun _ hA ↦ hν.exists_semiringGeneratedSigmaNullSandwich hCC hVal hB hMeas hSigma hA⟩

/-! ### Compact inner and open outer approximation subadditivity criterion -/

/-- Source mass can be approximated from inside by a source set contained in a compact subset. -/
def HasCompactInnerApproximations (μ B T : V) : Prop :=
  ∀ A ∈ B, ∀ ε, realLT realZero ε → ∃ E ∈ B, ∃ K,
    IsCompactSubset T K ∧ E ⊆ K ∧ K ⊆ A ∧
      extendedNonnegativeRealLE (μ ‘ A) (extendedNonnegativeRealAdd (μ ‘ E) ε)

instance HasCompactInnerApproximations.definable :
    ℒₛₑₜ-relation₃[V] HasCompactInnerApproximations := by
  unfold HasCompactInnerApproximations realZero; zdef

/-- Every source member has an open enlargement contained in a source member of arbitrarily close
mass. -/
def HasOpenOuterApproximations (μ B T : V) : Prop :=
  ∀ A ∈ B, ∀ ε, realLT realZero ε →
    ∃ F ∈ B, ∃ U ∈ Topology.topology T, A ⊆ U ∧ U ⊆ F ∧
      extendedNonnegativeRealLE (μ ‘ F) (extendedNonnegativeRealAdd (μ ‘ A) ε)

instance HasOpenOuterApproximations.definable :
    ℒₛₑₜ-relation₃[V] HasOpenOuterApproximations := by
  unfold HasOpenOuterApproximations realZero; zdef

/-- Countable choice selects outer approximations together with their open intermediaries. -/
theorem HasOpenOuterApproximations.exists_summable_open_cover_perturbation
    {μ B T f a s ε δ : V} (hOuter : HasOpenOuterApproximations μ B T)
    (hCC : HasCountableChoice V) (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hf : f ∈ B ^ (ω : V)) (hs : HasExtendedNonnegativeSum a s)
    (hTerms : ∀ i ∈ (ω : V), a ‘ i = μ ‘ (f ‘ i))
    (hError : HasExtendedNonnegativeSum ε δ)
    (hPositive : ∀ i ∈ (ω : V), realLT realZero (ε ‘ i)) :
    ∃ F ∈ B ^ (ω : V), ∃ g ∈ (Topology.topology T) ^ (ω : V), ∃ c t,
      HasExtendedNonnegativeSum c t ∧
      (∀ i ∈ (ω : V), f ‘ i ⊆ g ‘ i ∧ g ‘ i ⊆ F ‘ i) ∧
      (∀ i ∈ (ω : V), c ‘ i = μ ‘ (F ‘ i)) ∧
      extendedNonnegativeRealLE t (extendedNonnegativeRealAdd s δ) := by
  let R : V → V → Prop := fun i p ↦
    f ‘ i ⊆ kpair.π₂ p ∧ kpair.π₂ p ⊆ kpair.π₁ p ∧
      extendedNonnegativeRealLE (μ ‘ (kpair.π₁ p))
        (extendedNonnegativeRealAdd (a ‘ i) (ε ‘ i))
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; zdef
  obtain ⟨d, hd, hSelected⟩ := hCC.select_definable_relation
    (CardLE.refl (ω : V)) R hR (Y := B ×ˢ Topology.topology T) (by
      intro i hi
      have hfi := range_subset_of_mem_function hf _ (value_mem_range hf hi)
      obtain ⟨F, hFB, U, hUT, hIn, hOut, hMass⟩ := hOuter (f ‘ i) hfi (ε ‘ i) (hPositive i hi)
      refine ⟨⟨F, U⟩ₖ, kpair_mem_iff.mpr ⟨hFB, hUT⟩, ?_⟩
      dsimp [R]; simp only [kpair.π₁_kpair, kpair.π₂_kpair]
      exact ⟨hIn, hOut, (hTerms i hi).symm ▸ hMass⟩)
  have hFirst : ∀ i ∈ (ω : V), kpair.π₁ (d ‘ i) ∈ B := by
    intro i hi
    obtain ⟨F, hF, _, _, hPair⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function hd _ (value_mem_range hd hi))
    simpa only [hPair, kpair.π₁_kpair] using hF
  have hSecond : ∀ i ∈ (ω : V), kpair.π₂ (d ‘ i) ∈ Topology.topology T := by
    intro i hi
    obtain ⟨_, _, U, hU, hPair⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function hd _ (value_mem_range hd hi))
    simpa only [hPair, kpair.π₂_kpair] using hU
  have hFDef : ℒₛₑₜ-function₁[V] (fun i ↦ kpair.π₁ (d ‘ i)) := by zdef
  have hgDef : ℒₛₑₜ-function₁[V] (fun i ↦ kpair.π₂ (d ‘ i)) := by zdef
  let F := graphOfDefinable (ω : V) B (fun i ↦ kpair.π₁ (d ‘ i)) hFDef
  let g := graphOfDefinable (ω : V) (Topology.topology T) (fun i ↦ kpair.π₂ (d ‘ i)) hgDef
  have hF : F ∈ B ^ (ω : V) := graphOfDefinable_mem_function hFDef hFirst
  have hg : g ∈ (Topology.topology T) ^ (ω : V) := graphOfDefinable_mem_function hgDef hSecond
  have hFv : ∀ i ∈ (ω : V), F ‘ i = kpair.π₁ (d ‘ i) :=
    fun _ hi ↦ value_graphOfDefinable hFDef hFirst hi
  have hgv : ∀ i ∈ (ω : V), g ‘ i = kpair.π₂ (d ‘ i) :=
    fun _ hi ↦ value_graphOfDefinable hgDef hSecond hi
  have hcDef : ℒₛₑₜ-function₁[V] (fun i ↦ μ ‘ (F ‘ i)) := by zdef
  have hcMap : ∀ i ∈ (ω : V), μ ‘ (F ‘ i) ∈ (extendedNonnegativeReals : V) := fun i hi ↦
    range_subset_of_mem_function hμ _ (value_mem_range hμ
      (range_subset_of_mem_function hF _ (value_mem_range hF hi)))
  let c := graphOfDefinable (ω : V) extendedNonnegativeReals (fun i ↦ μ ‘ (F ‘ i)) hcDef
  have hc : c ∈ (extendedNonnegativeReals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function hcDef hcMap
  have hcv : ∀ i ∈ (ω : V), c ‘ i = μ ‘ (F ‘ i) := fun _ hi ↦ value_graphOfDefinable hcDef hcMap hi
  obtain ⟨t, ht⟩ := exists_extendedNonnegativeSum hc
  refine ⟨F, hF, g, hg, c, t, ht, fun i hi ↦ ?_, hcv, ?_⟩
  · rw [hFv i hi, hgv i hi]; exact ⟨(hSelected i hi).1, (hSelected i hi).2.1⟩
  · apply hs.le_add_of_terms_le hError ht
    intro i hi
    rw [hcv i hi, hFv i hi]
    exact (hSelected i hi).2.2

/-- Finite-partition additivity, compact inner approximation, and open outer approximation imply
source countable-cover subadditivity under countable choice. -/
theorem IsExtendedFinitePartitionAdditiveOn.cover_subadditive_of_compact_approximations
    {μ B X T : V} (hAdd : IsExtendedFinitePartitionAdditiveOn μ B)
    (hCC : HasCountableChoice V) (hB : IsSemiringOfSubsetsOn B X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hInner : HasCompactInnerApproximations μ B T)
    (hOuter : HasOpenOuterApproximations μ B T) :
    IsExtendedCoverSubadditiveOn μ B := by
  intro A hA s hCost
  obtain ⟨f, hf, hCover, a, _, hTerms, hSum⟩ := hCost
  have hMassA := range_subset_of_mem_function hμ _ (value_mem_range hμ hA)
  rcases mem_extendedNonnegativeReals.mp hSum.mem_extendedNonnegativeReals with hInf | hs
  · rw [hInf]
    exact extendedNonnegativeRealLE_infinity hMassA
  · apply extendedNonnegativeRealLE_of_arbitrarily_small_errors hs.2.1
    intro b hb
    let η : V := realMul b (realHalf : V)
    have hη : realLT realZero η := realMul_pos hb realHalf_pos
    have hηE := mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT hη))
    obtain ⟨E, hE, K, hK, hEK, hKA, hInnerMass⟩ := hInner A hA η hη
    obtain ⟨ε, _, δ, hError, hδ, hPositive⟩ := exists_positive_extendedSummable_budget_zf hη
    obtain ⟨F, hF, g, hg, c, t, ht, hSides, hMass, hBound⟩ :=
      hOuter.exists_summable_open_cover_perturbation hCC hμ hf hSum hTerms hError hPositive
    have hKCover : K ⊆ ⋃ˢ (range g) := by
      intro x hx
      obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp (hCover x (hKA x hx))
      obtain ⟨i, hiU⟩ := mem_range_iff.mp hU
      have hi := (mem_of_mem_functions hf hiU).1
      have hxi : x ∈ f ‘ i := (value_eq_of_kpair_mem hf hiU).symm ▸ hxU
      exact mem_sUnion_iff.mpr ⟨g ‘ i, value_mem_range hg hi, (hSides i hi).1 x hxi⟩
    have hCompact := hAdd.compact_cover_le hB hμ hE hK hEK hF hg
      (fun i hi ↦ (hSides i hi).2) hKCover ht hMass
    have hEUpper := extendedNonnegativeRealLE_trans hCompact hBound
    have hAUpper := extendedNonnegativeRealLE_trans hInnerMass
      (extendedNonnegativeRealLE_add_right hEUpper hηE)
    have hDouble : realAdd η η = b := realMul_half_add_self hb.2.1
    have hSmall := realLT_add_right hδ hη.2.1
    rw [hDouble] at hSmall
    refine ⟨realAdd δ η, hSmall, ?_⟩
    simpa only [extendedNonnegativeRealAdd_assoc hSum.mem_extendedNonnegativeReals
      hError.mem_extendedNonnegativeReals hηE,
      extendedNonnegativeRealAdd_eq_realAdd hδ.1 hη.2.1] using hAUpper

end FFL.FirstOrder.SetTheory
