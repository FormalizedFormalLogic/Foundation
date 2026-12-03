module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Measure.Extended
public import Foundation.FirstOrder.SetTheory.Measure.ExtendedSums
public import Foundation.FirstOrder.SetTheory.Measure.Lebesgue
public import Foundation.FirstOrder.SetTheory.Measure.Markov
public import Foundation.FirstOrder.SetTheory.Measure.Outer
public import Foundation.FirstOrder.SetTheory.Measure.OuterCover
public import Foundation.FirstOrder.SetTheory.Measure.PlaneSections
public import Foundation.FirstOrder.SetTheory.Measure.RealBox
public import Foundation.FirstOrder.SetTheory.Measure.Semiring

/-!
# Fubini Null-Section Equivalence in `ℝ²`

This file proves the full two-dimensional Fubini null-section equivalence and almost-everywhere
measurability of vertical sections for Lebesgue measure on `ℝ²` inside `𝗭𝗙` +
`HasCountableChoice`:

- bounded base grids inside a prescribed interval
  (`exists_realPlaneFiniteRectangle_base_partition_in`,
  `exists_realPlaneFiniteRectangle_indexed_base_grid_in`),
- countable box-sequence prefixes and Markov-style section-level bounds for countable covers
  (`exists_realPlane_boxSequence_prefixes`,
  `IsOuterMeasureOn.realPlane_finiteRectangle_sections_measurable`,
  `IsOuterMeasureOn.realPlane_boxSequence_section_level_le_of_prefix_bounds`,
  `IsOuterMeasureOn.realPlane_boxSequence_section_level_bound`,
  `IsOuterMeasureOn.realPlane_countableCoverCost_section_level_bound`,
  `IsOuterMeasureOn.realPlane_section_level_bound_of_outerMass_lt`),
- disjoint rectangle columns and exact mass-to-profile upper bounds for finite and countable
  disjoint box unions (`realPlaneFiniteRectangle_activeVerticals_disjoint`,
  `IsOuterMeasureOn.realPlaneFiniteRectangle_column_eq_height_partialSum`,
  `IsOuterMeasureOn.realPlane_finiteRectangle_union_value_eq_volume_partialSum`,
  `IsOuterMeasureOn.realPlane_finiteRectangle_volume_le_section_profile`,
  `IsOuterMeasureOn.realPlane_finiteRectangle_mass_le_section_profile`,
  `IsOuterMeasureOn.realPlane_boxSequence_mass_le_section_profile`),
- forward null-section theorem for arbitrary outer-null plane sets and almost-everywhere
  section measurability for completed-measurable plane sets
  (`IsOuterMeasureOn.realPlane_section_levels_null_of_cover_value_zero`,
  `IsOuterMeasureOn.realPlane_positiveSections_null_of_cover_value_zero`,
  `exists_realPlane_sourceUnion_nullSection_measures`,
  `exists_realPlane_outerNullSection_measures`),
- reverse null-section theorem for measurable plane sets and the full Fubini null-section
  equivalence (`IsOuterMeasureOn.realPlane_value_zero_of_bounded_disjoint_approximation`,
  `IsOuterMeasureOn.realPlane_value_zero_of_measurable_positiveSections_null`,
  `exists_realPlane_nullSection_equivalence_measures`).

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

/-! ### Bounded base grids and countable box-sequence prefixes -/

/-- A prescribed scalar interval containing every rectangle base admits a finite
separating grid. -/
theorem exists_realPlaneFiniteRectangle_base_partition_in {a b N C : V}
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hC : C ∈ (realHalfOpenIntervals : V))
    (hBases : ∀ i ∈ N,
      realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆ C) :
    ∃ G, IsFinitePartitionIn realHalfOpenIntervals C G ∧
      (∀ i ∈ N, ∀ D ∈ G,
        D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ∨
        ∀ x ∈ D, x ∉ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))) ∧
      (∀ D ∈ G, ∀ x ∈ D,
        realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x =
          realPlaneFiniteRectangleColumn a b N D) ∧
      (∀ x, x ∉ C → realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x = ∅) := by
  let Base : V → V := fun i ↦
    realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))
  have hBaseDef : ℒₛₑₜ-function₁[V] Base := by dsimp [Base]; zdef
  have hBase : ∀ i ∈ N, Base i ∈ (realHalfOpenIntervals : V) := by
    intro i hi
    have hai := range_subset_of_mem_function ha _ (value_mem_range ha hi)
    have hbi := range_subset_of_mem_function hb _ (value_mem_range hb hi)
    exact mem_realHalfOpenIntervals.mpr ⟨_, range_subset_of_mem_function hai _
      (value_mem_range hai ((mem_two_iff _).mpr (Or.inl rfl))), _,
      range_subset_of_mem_function hbi _
        (value_mem_range hbi ((mem_two_iff _).mpr (Or.inl rfl))), rfl⟩
  let g := graphOfDefinable N (realHalfOpenIntervals : V) Base hBaseDef
  have hg : g ∈ (realHalfOpenIntervals : V) ^ N := graphOfDefinable_mem_function hBaseDef hBase
  have hVal : ∀ i ∈ N, g ‘ i = Base i := fun _ hi ↦ value_graphOfDefinable hBaseDef hBase hi
  have hImage : image g N = range g := by
    ext y
    simp only [mem_image_iff, mem_range_iff]
    exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, (mem_of_mem_functions hg hi).1, hi⟩⟩
  have hFinite : IsFinite (range g) := hImage ▸
    (IsFinite.of_mem_ω hN).image_of_mem_function hg (subset_refl N)
  obtain ⟨G, hG, hSep⟩ := realHalfOpenIntervals_isSemiring.exists_finite_separating_partition
    hC hFinite (range_subset_of_mem_function hg)
  have hSeparated : ∀ i ∈ N, ∀ D ∈ G, D ⊆ Base i ∨ ∀ x ∈ D, x ∉ Base i := by
    intro i hi D hD
    simpa only [hVal i hi] using hSep _ (value_mem_range hg hi) D hD
  refine ⟨G, hG, hSeparated, ?_, ?_⟩
  · intro D hD x hx
    ext y
    rw [mem_realPlaneVerticalSection_finiteRectangleUnion, mem_realPlaneFiniteRectangleColumn]
    constructor
    · rintro ⟨i, hi, hxBase, hy⟩
      refine ⟨i, hi, ?_, hy⟩
      rcases hSeparated i hi D hD with hIn | hOut
      · exact hIn
      · exact False.elim (hOut x hx hxBase)
    · rintro ⟨i, hi, hIn, hy⟩
      exact ⟨i, hi, hIn x hx, hy⟩
  · intro x hxNot
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, hxBase, _⟩ := mem_realPlaneVerticalSection_finiteRectangleUnion.mp hy
      exact False.elim (hxNot (hBases i hi x hxBase))
    · intro hy
      exact False.elim (not_mem_empty hy)

theorem exists_realPlaneFiniteRectangle_indexed_base_grid_in {a b N C : V}
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hC : C ∈ (realHalfOpenIntervals : V))
    (hBases : ∀ i ∈ N,
      realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆ C) :
    ∃ K ∈ (ω : V), ∃ f ∈ (℘ (reals : V)) ^ (ω : V),
      (∀ i ∈ K, f ‘ i ∈ (realHalfOpenIntervals : V)) ∧
      (∀ i ∈ K, f ‘ i ⊆ C) ∧
      (∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) ∧
      (∀ j ∈ N, realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) =
        ⋃ˢ (image f {i ∈ K ;
          f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))})) ∧
      (∀ i ∈ K, ∀ x ∈ f ‘ i,
        realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x =
          realPlaneFiniteRectangleColumn a b N (f ‘ i)) ∧
      (∀ x, x ∉ C → realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x = ∅) := by
  obtain ⟨G, hG, hSep, hConstant, hOutside⟩ :=
    exists_realPlaneFiniteRectangle_base_partition_in hN ha hb hC hBases
  obtain ⟨K, hK, f, hf, hCells, hCover, hInjective⟩ := exists_finite_subset_padded_sequence hG.2.1
    (fun D hD ↦ mem_power_iff.mpr (realHalfOpenIntervals_isSemiring.1 D (hG.1 D hD)))
  have hCellSub : ∀ i ∈ K, f ‘ i ⊆ C := by
    intro i hi x hx
    exact hG.2.2.1 ▸ mem_sUnion_iff.mpr ⟨f ‘ i, hCells i hi, hx⟩
  refine ⟨K, hK, f, hf, fun i hi ↦ hG.1 _ (hCells i hi), hCellSub, ?_, ?_, ?_, hOutside⟩
  · intro i hi j hj hij
    exact hG.2.2.2 _ (hCells i hi) _ (hCells j hj)
      (fun hh ↦ hij (hInjective i hi j hj hh))
  · intro j hj
    ext x
    constructor
    · intro hx
      have hxC := hBases j hj x hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (hG.2.2.1.symm ▸ hxC)
      obtain ⟨i, hi, hVal⟩ := hCover D hD
      have hIn : D ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) := by
        rcases hSep j hj D hD with hIn | hOut
        · exact hIn
        · exact False.elim (hOut x hxD hx)
      obtain ⟨E, _, hiE⟩ := exists_of_mem_function hf i (IsOrdinal.ω.transitive _ hK _ hi)
      have hED : E = D := (value_eq_of_kpair_mem hf hiE).symm.trans hVal
      refine mem_sUnion_iff.mpr ⟨E, mem_image_iff.mpr ⟨i, ?_, hiE⟩, hED.symm ▸ hxD⟩
      exact mem_sep_iff.mpr ⟨hi, hVal.symm ▸ hIn⟩
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
      have hIn := (mem_sep_iff.mp hi).2
      exact hIn x ((value_eq_of_kpair_mem hf hiD).symm ▸ hxD)
  · intro i hi
    exact hConstant _ (hCells i hi)

theorem realPlane_endpointSequence_restrict_mem {a n : V}
    (ha : a ∈ realCoordinateSpace (2 : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
    a ↾ n ∈ realCoordinateSpace (2 : V) ^ n :=
  restrict_mem_function_of_mapsTo ha (IsOrdinal.ω.transitive _ hn)
    (fun _ hi ↦ range_subset_of_mem_function ha _
      (value_mem_range ha (IsOrdinal.ω.transitive _ hn _ hi)))

theorem realPlaneFiniteRectangleUnion_restrict_eq {a b n : V}
    (ha : a ∈ realCoordinateSpace (2 : V) ^ (ω : V))
    (hb : b ∈ realCoordinateSpace (2 : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
    realPlaneFiniteRectangleUnion (a ↾ n) (b ↾ n) n = realPlaneFiniteRectangleUnion a b n := by
  ext z
  simp only [mem_realPlaneFiniteRectangleUnion]
  constructor <;> rintro ⟨i, hi, hz⟩ <;> refine ⟨i, hi, ?_⟩
  · simpa only [restrict_value_eq_on_domain ha (realPlane_endpointSequence_restrict_mem ha hn) hi,
      restrict_value_eq_on_domain hb (realPlane_endpointSequence_restrict_mem hb hn) hi] using hz
  · simpa only [restrict_value_eq_on_domain ha (realPlane_endpointSequence_restrict_mem ha hn) hi,
      restrict_value_eq_on_domain hb (realPlane_endpointSequence_restrict_mem hb hn) hi] using hz

theorem exists_realPlane_boxSequence_prefixes {f : V}
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ (ω : V)) :
    ∃ a ∈ realCoordinateSpace (2 : V) ^ (ω : V),
      ∃ b ∈ realCoordinateSpace (2 : V) ^ (ω : V),
        ∃ g ∈ (℘ (realCoordinateSpace (2 : V))) ^ (ω : V),
          (∀ i ∈ (ω : V), f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)) ∧
          (∀ n ∈ (ω : V), g ‘ n = realPlaneFiniteRectangleUnion a b n) ∧
          (∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → g ‘ n ⊆ g ‘ m) ∧
          ⋃ˢ range g = ⋃ˢ range f := by
  obtain ⟨a, ha, b, hb, hEndpoints⟩ := exists_realPlaneBoxEndpointSequences hf
  have hgDef : ℒₛₑₜ-function₁[V] (fun n ↦ realPlaneFiniteRectangleUnion a b n) := by zdef
  have hgMap : ∀ n ∈ (ω : V),
      realPlaneFiniteRectangleUnion a b n ∈ ℘ (realCoordinateSpace (2 : V)) :=
    fun _ _ ↦ mem_power_iff.mpr sep_subset
  let g := graphOfDefinable (ω : V) (℘ (realCoordinateSpace (2 : V)))
    (fun n ↦ realPlaneFiniteRectangleUnion a b n) hgDef
  have hg : g ∈ (℘ (realCoordinateSpace (2 : V))) ^ (ω : V) :=
    graphOfDefinable_mem_function hgDef hgMap
  have hValue : ∀ n ∈ (ω : V), g ‘ n = realPlaneFiniteRectangleUnion a b n :=
    fun _ hn ↦ value_graphOfDefinable hgDef hgMap hn
  refine ⟨a, ha, b, hb, g, hg, hEndpoints, hValue, ?_, ?_⟩
  · intro n hn m hm hnm z hz
    rw [hValue n hn] at hz
    rw [hValue m hm]
    obtain ⟨i, hi, hzi⟩ := mem_realPlaneFiniteRectangleUnion.mp hz
    exact mem_realPlaneFiniteRectangleUnion.mpr
      ⟨i, (IsOrdinal.nat hm).transitive _ hnm _ hi, hzi⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨D, hD, hzD⟩ := mem_sUnion_iff.mp hz
      obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
      have hn := (mem_of_mem_functions hg hnD).1
      have hDValue : D = realPlaneFiniteRectangleUnion a b n :=
        (value_eq_of_kpair_mem hg hnD).symm.trans (hValue n hn)
      obtain ⟨i, hi, hzi⟩ := mem_realPlaneFiniteRectangleUnion.mp (hDValue ▸ hzD)
      have hiω := IsOrdinal.ω.transitive _ hn _ hi
      exact mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf hiω, (hEndpoints i hiω).symm ▸ hzi⟩
    · intro hz
      obtain ⟨D, hD, hzD⟩ := mem_sUnion_iff.mp hz
      obtain ⟨i, hiD⟩ := mem_range_iff.mp hD
      have hi := (mem_of_mem_functions hf hiD).1
      have hDValue : D = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) :=
        (value_eq_of_kpair_mem hf hiD).symm.trans (hEndpoints i hi)
      have hiSucc : succ i ∈ (ω : V) := ω_succ_closed hi
      refine mem_sUnion_iff.mpr ⟨g ‘ (succ i), value_mem_range hg hiSucc, ?_⟩
      rw [hValue (succ i) hiSucc]
      exact mem_realPlaneFiniteRectangleUnion.mpr ⟨i, mem_succ_self i, hDValue ▸ hzD⟩

theorem IsOuterMeasureOn.realPlane_finiteRectangle_sections_measurable
    {μ a b n : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (ha : a ∈ realCoordinateSpace (2 : V) ^ (ω : V))
    (hb : b ∈ realCoordinateSpace (2 : V) ^ (ω : V)) (hn : n ∈ (ω : V)) (x : V) :
    IsOuterMeasureMeasurable μ reals
      (realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b n) x) := by
  have h : ∀ k ∈ (ω : V), IsOuterMeasureMeasurable μ reals
      (realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b k) x) := by
    apply naturalNumber_induction (fun k ↦ IsOuterMeasureMeasurable μ reals
        (realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b k) x)) (by zdef)
    · have hEmpty : realPlaneFiniteRectangleUnion a b (0 : V) = ∅ := by
        ext z
        simp only [mem_realPlaneFiniteRectangleUnion, zero_def, not_mem_empty, false_and,
          exists_false]
      simpa only [hEmpty, realPlaneVerticalSection_empty] using hμ.empty_measurable
    · intro k hk ih
      have hUnion : realPlaneFiniteRectangleUnion a b (succ k) =
          realPlaneFiniteRectangleUnion a b k ∪ realHalfOpenBox (2 : V) (a ‘ k) (b ‘ k) := by
        ext z
        simp only [mem_realPlaneFiniteRectangleUnion, mem_succ_iff, mem_union_iff]
        constructor
        · rintro ⟨i, rfl | hi, hz⟩
          · exact Or.inr hz
          · exact Or.inl ⟨i, hi, hz⟩
        · rintro (⟨i, hi, hz⟩ | hz)
          · exact ⟨i, Or.inr hi, hz⟩
          · exact ⟨k, Or.inl rfl, hz⟩
      rw [hUnion, realPlaneVerticalSection_union]
      apply ih.union hμ
      apply hIntervals
      apply realPlaneVerticalSection_mem_realHalfOpenIntervals
      exact mem_realHalfOpenBoxes.mpr (Or.inr ⟨_, range_subset_of_mem_function ha _
        (value_mem_range ha hk), _, range_subset_of_mem_function hb _ (value_mem_range hb hk), rfl⟩)
  exact h n hn

theorem IsOuterMeasureOn.realPlane_boxSequence_section_level_le_of_prefix_bounds
    {μ f q r u : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ (ω : V))
    (hq : realLT realZero q) (hqr : realLT q r)
    (hu : u ∈ (extendedNonnegativeReals : V))
    (hBound : ∀ a ∈ realCoordinateSpace (2 : V) ^ (ω : V),
      ∀ b ∈ realCoordinateSpace (2 : V) ^ (ω : V),
        (∀ i ∈ (ω : V), f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)) →
        ∀ n ∈ (ω : V),
          extendedNonnegativeRealLE
            (μ ‘ (realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b n) q)) u) :
    extendedNonnegativeRealLE (μ ‘ (realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r)) u := by
  obtain ⟨a, ha, b, hb, g, hg, hEndpoints, hValue, hIncreasing, hUnion⟩ :=
    exists_realPlane_boxSequence_prefixes hf
  rw [← hUnion]
  apply realPlane_increasing_union_section_level_le_of_stage_bounds hμ hμ hg
    (by
      intro n hn x _
      rw [hValue n hn]
      exact hμ.realPlane_finiteRectangle_sections_measurable hIntervals ha hb hn x)
    hIncreasing (realLE_of_realLT hq) hqr
    (by
      intro n hn
      rw [hValue n hn, ← realPlaneFiniteRectangleUnion_restrict_eq ha hb hn]
      exact hμ.realPlane_finiteRectangle_section_level_measurable hIntervals hn
        (realPlane_endpointSequence_restrict_mem ha hn)
        (realPlane_endpointSequence_restrict_mem hb hn) hq)
    hu
  intro n hn
  simpa only [hValue n hn] using hBound a ha b hb hEndpoints n hn

/-! ### Disjoint rectangle columns and exact finite rectangle mass -/

theorem realPlaneFiniteRectangle_activeVerticals_disjoint {a b N D : V}
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩
        realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) = ∅)
    (hD : IsNonempty D) :
    ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) →
      D ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) →
      realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) ∩
        realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)) = ∅ := by
  obtain ⟨x, hx⟩ := hD
  intro i hi j hj hij hInI hInJ
  ext y
  constructor
  · intro hy
    obtain ⟨hyI, hyJ⟩ := mem_inter_iff.mp hy
    have hPoint : realPlanePoint x y ∈
        realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩ realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) :=
      mem_inter_iff.mpr ⟨mem_realPlanePoint_realHalfOpenBox.mpr ⟨hInI x hx, hyI⟩,
        mem_realPlanePoint_realHalfOpenBox.mpr ⟨hInJ x hx, hyJ⟩⟩
    rw [hDisjoint i hi j hj hij] at hPoint
    exact False.elim (not_mem_empty hPoint)
  · intro hy
    exact False.elim (not_mem_empty hy)

private theorem selected_vertical_definable (a b N D : V) :
    ℒₛₑₜ-function₁[V] (fun i ↦ @ite _ (i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)))
      (Classical.propDecidable _)
      (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))) ∅) := by
  have hd : ℒₛₑₜ-relation[V] (fun z i ↦
    ((i ∈ N ∧ D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))) ∧
      z = realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))) ∨
    (¬ (i ∈ N ∧ D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))) ∧
      z = ∅)) := by zdef
  apply hd.of_iff
  intro v
  dsimp
  split_ifs <;> simp_all

private theorem selected_vertical_sequence {a b N D : V} :
    ∃ f ∈ (℘ (reals : V)) ^ (ω : V), ∀ i ∈ (ω : V), f ‘ i = @ite _ (i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)))
      (Classical.propDecidable _)
      (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))) ∅ := by
  have hDef := selected_vertical_definable a b N D
  have hMap : ∀ i ∈ (ω : V), @ite _ (i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)))
      (Classical.propDecidable _)
      (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))) ∅ ∈ ℘ (reals : V) := by
    intro i _
    split_ifs
    · exact mem_power_iff.mpr (fun _ hy ↦ (mem_realHalfOpenInterval.mp hy).1)
    · exact empty_mem_power reals
  exact ⟨graphOfDefinable (ω : V) (℘ (reals : V)) _ hDef,
    graphOfDefinable_mem_function hDef hMap, fun _ hi ↦ value_graphOfDefinable hDef hMap hi⟩

theorem realPlaneFiniteRectangle_column_eq_selected_partialUnion {a b N D f : V}
    (hN : N ∈ (ω : V))
    (hVal : ∀ i ∈ (ω : V), f ‘ i = @ite _ (i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)))
      (Classical.propDecidable _)
      (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))) ∅) :
    realPlaneFiniteRectangleColumn a b N D = subsetSequencePartialUnion reals f N := by
  ext y
  constructor
  · intro hy
    obtain ⟨i, hi, hIn, hy⟩ := mem_realPlaneFiniteRectangleColumn.mp hy
    refine mem_subsetSequencePartialUnion.mpr ⟨(mem_realHalfOpenInterval.mp hy).1, i, hi, ?_⟩
    rw [hVal i (IsOrdinal.ω.transitive _ hN _ hi)]
    have hAct : i ∈ N ∧ D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) :=
      ⟨hi, hIn⟩
    simpa only [hAct, and_self, ↓reduceIte] using hy
  · intro hy
    obtain ⟨_, i, hi, hy⟩ := mem_subsetSequencePartialUnion.mp hy
    rw [hVal i (IsOrdinal.ω.transitive _ hN _ hi)] at hy
    split_ifs at hy with hActive
    · exact mem_realPlaneFiniteRectangleColumn.mpr ⟨i, hi, hActive.2, hy⟩
    · exact False.elim (not_mem_empty hy)

private theorem selected_vertical_measurable {μ a b N D f : V}
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hVal : ∀ i ∈ (ω : V), f ‘ i = @ite _ (i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)))
      (Classical.propDecidable _)
      (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))) ∅) :
    ∀ i ∈ (ω : V), IsOuterMeasureMeasurable μ reals (f ‘ i) := by
  intro i hi
  rw [hVal i hi]
  split_ifs with hActive
  · have hai := range_subset_of_mem_function ha _ (value_mem_range ha hActive.1)
    have hbi := range_subset_of_mem_function hb _ (value_mem_range hb hActive.1)
    exact hIntervals _ (mem_realHalfOpenIntervals.mpr ⟨_,
      range_subset_of_mem_function hai _ (value_mem_range hai ((mem_two_iff _).mpr (Or.inr rfl))),
      _, range_subset_of_mem_function hbi _
        (value_mem_range hbi ((mem_two_iff _).mpr (Or.inr rfl))), rfl⟩)
  · exact hμ.empty_measurable

private theorem selected_vertical_disjoint {a b N D f : V}
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩
        realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) = ∅)
    (hD : IsNonempty D)
    (hVal : ∀ i ∈ (ω : V), f ‘ i = @ite _ (i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)))
      (Classical.propDecidable _)
      (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))) ∅) :
    ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅ := by
  intro i hi j hj hij
  rw [hVal i hi, hVal j hj]
  split_ifs with hI hJ
  · exact realPlaneFiniteRectangle_activeVerticals_disjoint hDisjoint hD
      i hI.1 j hJ.1 hij hI.2 hJ.2
  · exact inter_empty _
  · exact empty_inter _
  · exact inter_empty _

theorem IsOuterMeasureOn.realPlaneFiniteRectangle_column_eq_height_partialSum
    {μ a b N D s p : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩
        realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) = ∅)
    (hD : IsNonempty D) (hp : IsRealPartialSumSequence s p)
    (hTerms : ∀ i ∈ (ω : V), s ‘ i = @ite _ (i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)))
      (Classical.propDecidable _)
      (μ ‘ (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)))) realZero) :
    μ ‘ (realPlaneFiniteRectangleColumn a b N D) = p ‘ N := by
  obtain ⟨f, _, hVal⟩ := selected_vertical_sequence (a := a) (b := b) (N := N) (D := D)
  have hMeas := selected_vertical_measurable hμ hIntervals ha hb hVal
  have hDisj := selected_vertical_disjoint hDisjoint hD hVal
  have hMass : ∀ i ∈ (ω : V), s ‘ i = μ ‘ (f ‘ i) := by
    intro i hi
    rw [hTerms i hi, hVal i hi]
    split_ifs
    · rfl
    · exact hμ.2.1.symm
  have hNonneg : ∀ i ∈ (ω : V), realLE realZero (s ‘ i) := by
    intro i hi
    have hZero := zero_extendedNonnegativeRealLE (hμ.value_mem (hMeas i hi).1)
    rw [← hMass i hi] at hZero
    exact hZero.to_realLE (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hi))
  have hExact :=
    hμ.partialSum_eq_partialUnion hMeas hDisj (hp.to_extended_partial hNonneg) hMass N hN
  rw [← realPlaneFiniteRectangle_column_eq_selected_partialUnion hN hVal] at hExact
  exact hExact.symm

theorem realPlaneFiniteRectangle_column_subset_vertical_of_box_containment {a b N D c d : V}
    (hD : IsNonempty D)
    (hContained : ∀ i ∈ N, realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ⊆ realHalfOpenBox (2 : V) c d) :
    realPlaneFiniteRectangleColumn a b N D ⊆ realHalfOpenInterval (c ‘ (1 : V)) (d ‘ (1 : V)) := by
  obtain ⟨x, hx⟩ := hD
  intro y hy
  obtain ⟨i, hi, hIn, hy⟩ := mem_realPlaneFiniteRectangleColumn.mp hy
  have hPoint := hContained i hi _ (mem_realPlanePoint_realHalfOpenBox.mpr ⟨hIn x hx, hy⟩)
  exact (mem_realPlanePoint_realHalfOpenBox.mp hPoint).2

theorem IsOuterMeasureOn.realPlaneFiniteRectangle_height_total_le_interval_mass
    {μ a b N D p I : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hI : I ∈ (realHalfOpenIntervals : V))
    (hExact : μ ‘ (realPlaneFiniteRectangleColumn a b N D) = p ‘ N)
    (hWithin : realPlaneFiniteRectangleColumn a b N D ⊆ I) : realLE (p ‘ N) (μ ‘ I) := by
  have hIR : μ ‘ I ∈ (reals : V) := by
    obtain ⟨l, hl, u, hu, rfl⟩ := mem_realHalfOpenIntervals.mp hI
    rw [hMass l hl u hu]
    exact realHalfOpenSideLength_mem_reals hl hu
  have hBound := hμ.2.2.1 _
    (show realPlaneFiniteRectangleColumn a b N D ⊆ (reals : V) from sep_subset)
    I (realHalfOpenIntervals_isSemiring.1 I hI) hWithin
  rw [hExact] at hBound
  exact hBound.to_realLE hIR

theorem IsOuterMeasureOn.realPlaneFiniteRectangle_height_total_le_enclosing_height
    {μ a b N D s p c d : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hc : c ∈ realCoordinateSpace (2 : V)) (hd : d ∈ realCoordinateSpace (2 : V))
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩
        realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) = ∅)
    (hD : IsNonempty D) (hp : IsRealPartialSumSequence s p)
    (hTerms : ∀ i ∈ (ω : V), s ‘ i = @ite _ (i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)))
      (Classical.propDecidable _)
      (μ ‘ (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)))) realZero)
    (hContained : ∀ i ∈ N, realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ⊆ realHalfOpenBox (2 : V) c d) :
    realLE (p ‘ N) (realHalfOpenSideLength (c ‘ (1 : V)) (d ‘ (1 : V))) := by
  have hc1 := range_subset_of_mem_function hc _
    (value_mem_range hc ((mem_two_iff _).mpr (Or.inr rfl)))
  have hd1 := range_subset_of_mem_function hd _
    (value_mem_range hd ((mem_two_iff _).mpr (Or.inr rfl)))
  have hI : realHalfOpenInterval (c ‘ (1 : V)) (d ‘ (1 : V)) ∈ (realHalfOpenIntervals : V) :=
    mem_realHalfOpenIntervals.mpr ⟨_, hc1, _, hd1, rfl⟩
  have hExact := hμ.realPlaneFiniteRectangle_column_eq_height_partialSum
    hIntervals hN ha hb hDisjoint hD hp hTerms
  have hBound := hμ.realPlaneFiniteRectangle_height_total_le_interval_mass hMass hI hExact
    (realPlaneFiniteRectangle_column_subset_vertical_of_box_containment hD hContained)
  rwa [hMass _ hc1 _ hd1] at hBound

theorem IsOuterMeasureOn.realPlane_finiteRectangle_union_value_eq_volume_partialSum
    {ν a b N c p : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hBoxes : ∀ A ∈ realHalfOpenBoxes (2 : V),
      IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A)
    (hVolume : ∀ l ∈ realCoordinateSpace (2 : V), ∀ u ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) l u) = realBoxVolume (2 : V) l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩
        realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) = ∅)
    (hp : IsRealPartialSumSequence c p)
    (hCosts : ∀ i ∈ N, c ‘ i = realBoxVolume (2 : V) (a ‘ i) (b ‘ i)) :
    ν ‘ (realPlaneFiniteRectangleUnion a b N) = p ‘ N := by
  classical
  let F : V → V := fun i ↦ if i ∈ N then realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) else ∅
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ N ∧ z = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)) ∨
      (i ∉ N ∧ z = ∅)) := by zdef
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split_ifs <;> simp_all
  have hFMap : ∀ i ∈ (ω : V), F i ∈ ℘ (realCoordinateSpace (2 : V)) := fun i _ ↦ by
    dsimp [F]
    split_ifs
    · exact mem_power_iff.mpr (realHalfOpenBox_subset_space _ _ _)
    · exact empty_mem_power _
  let f := graphOfDefinable (ω : V) (℘ (realCoordinateSpace (2 : V))) F hFd
  have hf : f ∈ (℘ (realCoordinateSpace (2 : V))) ^ (ω : V) :=
    graphOfDefinable_mem_function hFd hFMap
  have hVal i hi : f ‘ i = F i := value_graphOfDefinable hFd hFMap hi
  have hPrefix : ∀ i ∈ N, f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) := fun i hi ↦ by
    rw [hVal i (IsOrdinal.ω.transitive _ hN _ hi)]
    simp only [F, hi, ↓reduceIte]
  have hA i hi : a ‘ i ∈ realCoordinateSpace (2 : V) :=
    range_subset_of_mem_function ha _ (value_mem_range ha hi)
  have hB i hi : b ‘ i ∈ realCoordinateSpace (2 : V) :=
    range_subset_of_mem_function hb _ (value_mem_range hb hi)
  have hMeas : ∀ i ∈ N, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) (f ‘ i) := by
    intro i hi
    rw [hPrefix i hi]
    exact hBoxes _ (mem_realHalfOpenBoxes.mpr (Or.inr ⟨_, hA i hi, _, hB i hi, rfl⟩))
  have hFinite : ∀ i ∈ N, ν ‘ (f ‘ i) ∈ (reals : V) := by
    intro i hi
    rw [hPrefix i hi, hVolume _ (hA i hi) _ (hB i hi)]
    exact realBoxVolume_mem_reals (ω_succ_closed one_mem_ω) (hA i hi) (hB i hi)
  have hDisj : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅ := by
    intro i hi j hj hij
    rw [hPrefix i hi, hPrefix j hj]
    exact hDisjoint i hi j hj hij
  obtain ⟨d, q, hq, hTerms, hMass⟩ :=
    hν.exists_partialSum_of_finite_disjoint_subfamily hf hN hMeas hDisj hFinite (subset_refl N)
  have hUnion : ⋃ˢ (f “ N) = realPlaneFiniteRectangleUnion a b N := by
    ext z
    constructor
    · intro hz
      obtain ⟨A, hAImage, hzA⟩ := mem_sUnion_iff.mp hz
      obtain ⟨i, hi, hiA⟩ := mem_image_iff.mp hAImage
      have hzF : z ∈ f ‘ i := (value_eq_of_kpair_mem hf hiA).symm ▸ hzA
      rw [hPrefix i hi] at hzF
      exact mem_realPlaneFiniteRectangleUnion.mpr ⟨i, hi, hzF⟩
    · intro hz
      obtain ⟨i, hi, hzBox⟩ := mem_realPlaneFiniteRectangleUnion.mp hz
      obtain ⟨A, _, hiA⟩ := exists_of_mem_function hf i (IsOrdinal.ω.transitive _ hN _ hi)
      have hzF : z ∈ f ‘ i := (hPrefix i hi).symm ▸ hzBox
      exact mem_sUnion_iff.mpr ⟨A, mem_image_iff.mpr ⟨i, hi, hiA⟩,
        value_eq_of_kpair_mem hf hiA ▸ hzF⟩
  have hPrefixCosts : ∀ i ∈ N, d ‘ i = c ‘ i := by
    intro i hi
    rw [hTerms i (IsOrdinal.ω.transitive _ hN _ hi)]
    simp only [hi, ↓reduceIte, hPrefix i hi, hVolume _ (hA i hi) _ (hB i hi), hCosts i hi]
  have hSum : q ‘ N = p ‘ N := by
    apply realLE_antisymm
    · apply hq.prefix_mono hp hN
      intro i hi
      rw [hPrefixCosts i hi]
      exact realLE_refl
        (range_subset_of_mem_function hp.1 _
          (value_mem_range hp.1 (IsOrdinal.ω.transitive _ hN _ hi)))
    · apply hp.prefix_mono hq hN
      intro i hi
      rw [hPrefixCosts i hi]
      exact realLE_refl
        (range_subset_of_mem_function hp.1 _
          (value_mem_range hp.1 (IsOrdinal.ω.transitive _ hN _ hi)))
  exact (hUnion ▸ hMass).symm.trans hSum

/-! ### Countable-cover Markov bounds and forward null-section theorem -/

theorem exists_realPlane_sourceUnion_nullSection_measures
    (hCC : HasCountableChoice V) :
    ∃ ρ ν,
      IsOuterMeasureOn ρ (reals : V) ∧
      IsOuterMeasureOn ν (realCoordinateSpace (2 : V)) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        ρ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      (∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
        ν ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals ∧
      borelSets (topologicalPower (realMetricTopologicalSpace : V) (2 : V)) ⊆
        outerMeasureMeasurableSets ν (realCoordinateSpace (2 : V)) ∧
      (∀ A, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A →
        ∃ L ∈ borelSets (topologicalPower (realMetricTopologicalSpace : V) (2 : V)),
          ∃ U ∈ borelSets (topologicalPower (realMetricTopologicalSpace : V) (2 : V)),
            L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero) ∧
      (∀ A ∈ realHalfOpenBoxes (2 : V),
        ν ‘ A = realZero ↔ ρ ‘ (realPlanePositiveSectionCoordinates ρ A) = realZero) ∧
      ∀ H, H ⊆ realHalfOpenBoxes (2 : V) → H ≤# (ω : V) →
        (ν ‘ (⋃ˢ H) = realZero ↔
          ρ ‘ (realPlanePositiveSectionCoordinates ρ (⋃ˢ H)) = realZero) := by
  have hTwo : (2 : V) ∈ (ω : V) := ω_succ_closed one_mem_ω
  obtain ⟨ρ, hρ, hInterval, _, hRealBorel⟩ := exists_realLine_LebesgueOuterMeasure hCC
  obtain ⟨_, ν, _, _, _, hν, _, hMeas, _, hBoxMass, hCompletion⟩ :=
    exists_realBox_coverOuterMeasure_withCompletion hCC hTwo
  refine ⟨ρ, ν, hρ, hν, hInterval, hBoxMass, hRealBorel,
    hν.realBox_borelSets_subset_measurable hTwo hMeas,
    (fun A hA ↦ (hCompletion A hA).1), ?_, ?_⟩
  · intro A hA
    exact hν.realHalfOpenBoxes_null_iff_positiveSectionCoordinates_null hρ hInterval hBoxMass hA
  · intro H hHB hCount
    exact hν.realHalfOpenBoxes_countable_union_null_iff_positiveSectionCoordinates_null
      hρ hInterval hBoxMass hHB hCount

theorem IsOuterMeasureOn.realPlane_boxSequence_section_level_bound
    {μ v f c s t q r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hv : v ∈ (reals : V) ^ realHalfOpenBoxes (2 : V))
    (hVolume : ∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
      v ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ (ω : V))
    (hCosts : ∀ i ∈ (ω : V), c ‘ i = v ‘ (f ‘ i))
    (hs : HasExtendedNonnegativeSum c s) (ht : t ∈ (reals : V))
    (hBound : extendedNonnegativeRealLE s t)
    (hq : realLT realZero q) (hqr : realLT q r) :
    extendedNonnegativeRealLE
      (μ ‘ (realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r))
      (realMul t (realInv q)) := by
  obtain ⟨e, he, hSup⟩ := hs
  have hcR : c ∈ (reals : V) ^ (ω : V) := by
    apply mem_function.intro
    · intro z hz
      obtain ⟨i, hi, y, _, rfl⟩ :=
        mem_prod_iff.mp (subset_prod_of_mem_function he.1 z hz)
      have hVal := value_eq_of_kpair_mem he.1 hz
      have hReal : c ‘ i ∈ (reals : V) := by
        rw [hCosts i hi]
        exact range_subset_of_mem_function hv _ (value_mem_range hv
          (range_subset_of_mem_function hf _ (value_mem_range hf hi)))
      exact kpair_mem_iff.mpr ⟨hi, hVal ▸ hReal⟩
    · exact exists_unique_of_mem_function he.1
  have hcNonneg : ∀ i ∈ (ω : V), realLE realZero (c ‘ i) := by
    intro i hi
    exact (zero_extendedNonnegativeRealLE
      (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi))).to_realLE
      (range_subset_of_mem_function hcR _ (value_mem_range hcR hi))
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hcR
  have hpBound := hp.le_of_extended_sum_bound hcNonneg ⟨e, he, hSup⟩ ht hBound
  have ht0 : realLE realZero t :=
    (zero_extendedNonnegativeRealLE hBound.2.1).to_realLE ht
  have hInv := realInv_pos hq
  have hBudget0 := realZero_le_realMul_of_nonneg ht0 (realLE_of_realLT hInv)
  apply hμ.realPlane_boxSequence_section_level_le_of_prefix_bounds hIntervals hf hq hqr
    (mem_extendedNonnegativeReals.mpr (Or.inr hBudget0))
  intro a ha b hb hEndpoints n hn
  have han := realPlane_endpointSequence_restrict_mem ha hn
  have hbn := realPlane_endpointSequence_restrict_mem hb hn
  have hFiniteCosts : ∀ j ∈ n,
      c ‘ j = realBoxVolume (2 : V) ((a ↾ n) ‘ j) ((b ↾ n) ‘ j) := by
    intro j hj
    have hjω := IsOrdinal.ω.transitive _ hn _ hj
    rw [restrict_value_eq_on_domain ha han hj, restrict_value_eq_on_domain hb hbn hj,
      hCosts j hjω, hEndpoints j hjω]
    exact hVolume _ (range_subset_of_mem_function ha _ (value_mem_range ha hjω))
      _ (range_subset_of_mem_function hb _ (value_mem_range hb hjω))
  obtain ⟨_, hFinite, hRaw⟩ := hμ.realPlane_finiteRectangle_section_level_estimate
    hIntervals hMass hn han hbn hp hFiniteCosts hq
  rw [realPlaneFiniteRectangleUnion_restrict_eq ha hb hn] at hFinite hRaw
  have hDiv := realLE_mul_left_of_pos hInv (realLE_trans hRaw (hpBound n hn))
  rw [← realMul_assoc hInv.2.1 hq.2.1 hFinite,
    realMul_inv_left hq.2.1 (real_ne_zero_of_pos hq),
    realMul_one_left hFinite, realMul_comm hInv.2.1 ht] at hDiv
  exact hDiv.to_extendedNonnegativeRealLE
    ((zero_extendedNonnegativeRealLE (hμ.value_mem
      (show realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b n) q ⊆
        (reals : V) from sep_subset))).to_realLE hFinite)

theorem IsOuterMeasureOn.realPlane_countableCoverCost_section_level_bound
    {μ v A s t q r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hv : v ∈ (reals : V) ^ realHalfOpenBoxes (2 : V))
    (hVolume : ∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
      v ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hCost : IsCountableCoverCost v (realHalfOpenBoxes (2 : V)) A s)
    (ht : t ∈ (reals : V)) (hBound : extendedNonnegativeRealLE s t)
    (hq : realLT realZero q) (hqr : realLT q r) :
    extendedNonnegativeRealLE (μ ‘ (realPlaneSectionLevelCoordinates μ A r))
      (realMul t (realInv q)) := by
  obtain ⟨f, hf, hCover, c, _, hCosts, hs⟩ := hCost
  exact extendedNonnegativeRealLE_trans (hμ.2.2.1 _ sep_subset _ sep_subset
    (realPlaneSectionLevelCoordinates_mono hμ hCover))
    (hμ.realPlane_boxSequence_section_level_bound hIntervals hMass hv hVolume
      hf hCosts hs ht hBound hq hqr)

/-! ### Finite and countable section-profile area bounds -/

private theorem coefficient_definable (P N : V) :
    ℒₛₑₜ-function₁[V] (fun i ↦ (P ‘ i) ‘ N) :=
  Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := value) (.const P) (.projection 0)) (.const N)

private theorem incidence_definable (R j : V) :
    ℒₛₑₜ-predicate[V] (fun i ↦ ⟨i, j⟩ₖ ∈ R) :=
  Language.DefinableRel.comp (P := Membership.mem) (.const R)
    (Language.DefinableFunction₂.comp (F := kpair) (.projection 0) (.const j))

private theorem threshold_definable (α r : V) :
    ℒₛₑₜ-predicate[V] (fun i ↦ realLE r (α ‘ i)) :=
  Language.DefinableRel.comp (P := realLE) (.const r)
    (Language.DefinableFunction₂.comp (F := value) (.const α) (.projection 0))

theorem IsOuterMeasureOn.realPlane_finiteRectangle_volume_le_section_profile
    {μ a b N c p C J r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hC : C ∈ (realHalfOpenIntervals : V)) (hJ : J ∈ (realHalfOpenIntervals : V))
    (hBases : ∀ j ∈ N, realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) ⊆ C)
    (hVerticals : ∀ j ∈ N, realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)) ⊆ J)
    (hSourceDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩ realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) = ∅)
    (hp : IsRealPartialSumSequence c p)
    (hCosts : ∀ j ∈ N, c ‘ j = realBoxVolume (2 : V) (a ‘ j) (b ‘ j))
    (hr : realLT realZero r) :
    realLE (p ‘ N) (realAdd (realMul r (μ ‘ C))
      (realMul (μ ‘ J) (μ ‘ (realPlaneSectionLevelCoordinates μ
        (realPlaneFiniteRectangleUnion a b N) r)))) := by
  classical
  obtain ⟨K, hK, f, hf, hCells, hCellSub, hDisjoint, hBaseSupports, hConstant, _⟩ :=
    exists_realPlaneFiniteRectangle_indexed_base_grid_in hN ha hb hC hBases
  obtain ⟨g, _, w, _, hBaseVal, hWeightVal, hWeightNonneg⟩ :=
    exists_realPlane_rectangle_base_height_data hμ hMass ha hb
  obtain ⟨T, _, P, _, hHeightRows⟩ :=
    hμ.exists_realPlaneFiniteRectangle_height_rows hMass hN ha hb (IsFinite.of_mem_ω hK) f
  have hαDef := coefficient_definable P N
  have hαMap : ∀ i ∈ K, (P ‘ i) ‘ N ∈ (reals : V) := fun i hi ↦
    range_subset_of_mem_function (hHeightRows i hi).1.2.1 _
      (value_mem_range (hHeightRows i hi).1.2.1 hN)
  let α := graphOfDefinable K (reals : V) (fun i ↦ (P ‘ i) ‘ N) hαDef
  have hTotals : ∀ i ∈ K, α ‘ i = (P ‘ i) ‘ N := fun _ hi ↦ value_graphOfDefinable hαDef hαMap hi
  let R : V := realPlaneFiniteRectangleIncidence a b N K f
  have hEntries : ∀ i ∈ K, ∀ j ∈ N,
      (T ‘ i) ‘ j = @ite _ (⟨i, j⟩ₖ ∈ R) (Classical.propDecidable _) (w ‘ j) realZero := by
    intro i hi j hj
    rw [(hHeightRows i hi).2.1 j (IsOrdinal.ω.transitive _ hN _ hj)]
    by_cases hIn : f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))
    · have hR : ⟨i, j⟩ₖ ∈ R := mem_realPlaneFiniteRectangleIncidence.mpr ⟨hi, hj, hIn⟩
      have hAct : j ∈ N ∧ f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) :=
        ⟨hj, hIn⟩
      simp only [hAct, and_self, hR, ↓reduceIte, hWeightVal j hj]
    · have hR : ⟨i, j⟩ₖ ∉ R := fun hh ↦ hIn (mem_realPlaneFiniteRectangleIncidence.mp hh).2.2
      have hNotAct :
          ¬ (j ∈ N ∧ f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))) :=
        fun hh ↦ hIn hh.2
      simp only [hNotAct, hR, ↓reduceIte]
  have hSupports : ∀ j ∈ N, g ‘ j =
      ⋃ˢ (f “ (sep K (fun i ↦ ⟨i, j⟩ₖ ∈ R) (incidence_definable R j))) := by
    intro j hj
    rw [hBaseVal j hj, hBaseSupports j hj]
    congr 2
    ext i
    simp only [mem_sep_iff]
    exact ⟨fun hi ↦ ⟨hi.1, mem_realPlaneFiniteRectangleIncidence.mpr ⟨hi.1, hj, hi.2⟩⟩,
      fun hi ↦ ⟨hi.1, (mem_realPlaneFiniteRectangleIncidence.mp hi.2).2.2⟩⟩
  have hWeightedCosts : ∀ j ∈ N, c ‘ j = realMul (w ‘ j) (μ ‘ (g ‘ j)) := by
    intro j hj
    rw [hCosts j hj, hWeightVal j hj, hBaseVal j hj]
    exact realPlaneRectangle_volume_eq_height_mul_base_mass hMass
      (range_subset_of_mem_function ha _ (value_mem_range ha hj))
      (range_subset_of_mem_function hb _ (value_mem_range hb hj))
  have hCellMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ reals (f ‘ i) :=
    fun i hi ↦ hIntervals _ (hCells i hi)
  have hCellReal : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V) :=
    fun i hi ↦ realHalfOpenInterval_mass_mem_reals hMass (hCells i hi)
  obtain ⟨_, q, hq, hCellCosts, hTotal⟩ := hμ.exists_finite_grid_cost_accounting
    hf hp hK hN hCellMeas hDisjoint hCellReal hWeightNonneg
    (fun i hi ↦ (hHeightRows i hi).1) hEntries hTotals hSupports hWeightedCosts
  have hCoeffNonneg : ∀ i ∈ K, realLE realZero (α ‘ i) := by
    intro i hi
    rw [hTotals i hi]
    apply (hHeightRows i hi).1.prefix_nonnegative_sum hN
    intro j hj
    rw [hEntries i hi j hj]
    split_ifs
    · exact hWeightNonneg j hj
    · exact realLE_refl realZero_mem_reals
  have hColumnExact : ∀ i ∈ K, IsNonempty (f ‘ i) →
      μ ‘ (realPlaneFiniteRectangleColumn a b N (f ‘ i)) = α ‘ i := by
    intro i hi hNe
    rw [hTotals i hi]
    exact hμ.realPlaneFiniteRectangle_column_eq_height_partialSum hIntervals hN ha hb
      hSourceDisjoint hNe (hHeightRows i hi).1 (hHeightRows i hi).2.1
  have hCap : ∀ i ∈ K, IsNonempty (f ‘ i) → realLE (α ‘ i) (μ ‘ J) := by
    intro i hi hNe
    rw [hTotals i hi]
    exact hμ.realPlaneFiniteRectangle_height_total_le_interval_mass hMass hJ
      ((hColumnExact i hi hNe).trans (hTotals i hi)) (by
        intro y hy
        obtain ⟨j, hj, _, hy⟩ := mem_realPlaneFiniteRectangleColumn.mp hy
        exact hVerticals j hj y hy)
  have hCR := realHalfOpenInterval_mass_mem_reals hMass hC
  have hJR := realHalfOpenInterval_mass_mem_reals hMass hJ
  have hJ0 := (zero_extendedNonnegativeRealLE (hμ.value_mem
    (realHalfOpenIntervals_isSemiring.1 J hJ))).to_realLE hJR
  have hProfile := hμ.finite_weighted_profile_upperBound hf hq hK hCellMeas hDisjoint hCellReal
    hCoeffNonneg hCellCosts hr hJ0 hCap
  rw [hTotal] at hProfile
  let S : V := ⋃ˢ (f “ (sep K (fun i ↦ realLE r (α ‘ i)) (threshold_definable α r)))
  have hAllSub : ⋃ˢ (f “ K) ⊆ C := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
    exact hCellSub i hi x ((value_eq_of_kpair_mem hf hiD).symm ▸ hxD)
  have hSelectedSub :
      S ⊆ realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
    obtain ⟨hiK, hThreshold⟩ := mem_sep_iff.mp hi
    have hxCell : x ∈ f ‘ i := (value_eq_of_kpair_mem hf hiD).symm ▸ hxD
    apply mem_realPlaneSectionLevelCoordinates.mpr
    refine ⟨(hCellMeas i hiK).1 x hxCell, ?_⟩
    rw [hConstant i hiK x hxCell, hColumnExact i hiK ⟨x, hxCell⟩]
    exact realLE.to_extendedNonnegativeRealLE hThreshold (realLE_of_realLT hr)
  have hCX := realHalfOpenIntervals_isSemiring.1 C hC
  have hAllReal := hμ.value_real_of_subset_finite hCX hAllSub hCR
  have hLevelReal := hμ.realPlane_finiteRectangle_section_level_value_real hMass hN ha hb hr
  have hSX : S ⊆ (reals : V) := fun x hx ↦ sep_subset x (hSelectedSub x hx)
  have hSReal := hμ.value_real_of_subset_finite
    (show realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r ⊆
      (reals : V) from sep_subset) hSelectedSub hLevelReal
  have hAllBound := (hμ.2.2.1 _ (subset_trans hAllSub hCX) C hCX hAllSub).to_realLE hCR
  have hSelectedBound : realLE (μ ‘ S)
      (μ ‘ (realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r)) :=
    (hμ.2.2.1 S hSX _ sep_subset hSelectedSub).to_realLE hLevelReal
  have hAllScaled := realLE_mul_right_of_nonneg hAllBound (realLE_of_realLT hr)
  rw [realMul_comm hAllReal hr.2.1, realMul_comm hCR hr.2.1] at hAllScaled
  have hSelectedScaled := realLE_mul_right_of_nonneg hSelectedBound hJ0
  rw [realMul_comm hSReal hJR, realMul_comm hLevelReal hJR] at hSelectedScaled
  exact realLE_trans hProfile (realLE_trans
    (realLE_add_right hAllScaled (realMul_mem_reals hJR hSReal))
    (realLE_add_left (realMul_mem_reals hr.2.1 hCR) hSelectedScaled))

theorem IsOuterMeasureOn.realPlane_finiteRectangle_mass_le_section_profile
    {ν μ a b N c p C J r : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hBoxes : ∀ A ∈ realHalfOpenBoxes (2 : V),
      IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A)
    (hVolume : ∀ l ∈ realCoordinateSpace (2 : V), ∀ u ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) l u) = realBoxVolume (2 : V) l u)
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V)) (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hC : C ∈ (realHalfOpenIntervals : V)) (hJ : J ∈ (realHalfOpenIntervals : V))
    (hBases : ∀ j ∈ N, realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) ⊆ C)
    (hVerticals : ∀ j ∈ N, realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)) ⊆ J)
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) ∩ realHalfOpenBox (2 : V) (a ‘ j) (b ‘ j) = ∅)
    (hp : IsRealPartialSumSequence c p)
    (hCosts : ∀ j ∈ N, c ‘ j = realBoxVolume (2 : V) (a ‘ j) (b ‘ j))
    (hr : realLT realZero r) :
    realLE (ν ‘ (realPlaneFiniteRectangleUnion a b N))
      (realAdd (realMul r (μ ‘ C)) (realMul (μ ‘ J)
        (μ ‘ (realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r)))) := by
  rw [hν.realPlane_finiteRectangle_union_value_eq_volume_partialSum
    hBoxes hVolume hN ha hb hDisjoint hp hCosts]
  exact hμ.realPlane_finiteRectangle_volume_le_section_profile
    hIntervals hMass hN ha hb hC hJ hBases hVerticals hDisjoint hp hCosts hr

theorem IsOuterMeasureOn.realPlane_section_levels_null_of_cover_value_zero
    {μ ν v A : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V),
      IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hv : v ∈ (reals : V) ^ realHalfOpenBoxes (2 : V))
    (hVolume : ∀ a ∈ realCoordinateSpace (2 : V),
      ∀ b ∈ realCoordinateSpace (2 : V),
      v ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hVal : ∀ C, C ⊆ realCoordinateSpace (2 : V) →
      ν ‘ C = coverOuterMeasureValue v (realHalfOpenBoxes (2 : V)) C)
    (hA : A ⊆ realCoordinateSpace (2 : V)) (hNull : ν ‘ A = realZero) :
    ∀ r, realLT realZero r →
      μ ‘ (realPlaneSectionLevelCoordinates μ A r) = realZero := by
  have hCandidate : coverOuterMeasureValue v (realHalfOpenBoxes (2 : V)) A = realZero :=
    (hVal A hA).symm.trans hNull
  intro r hr
  obtain ⟨p, _, hq, hqr⟩ := exists_rational_between_reals hr
  apply hμ.value_zero_of_le_all_positive
    (show realPlaneSectionLevelCoordinates μ A r ⊆ (reals : V) from sep_subset)
  intro ε hε
  have hBudget : realLT realZero (realMul ε (realOfRational p)) := realMul_pos hε hq
  obtain ⟨s, hCost, hs⟩ := exists_countableCoverCost_lt
    (μ := v) (B := realHalfOpenBoxes (2 : V)) (A := A)
    (by rw [hCandidate]; exact hBudget)
  have hsE : s ∈ (extendedNonnegativeReals : V) := by
    obtain ⟨_, _, _, _, _, _, hSum⟩ := hCost
    exact hSum.mem_extendedNonnegativeReals
  have hs0 : realLE realZero s := (zero_extendedNonnegativeRealLE hsE).to_realLE hs.1
  have hBound := hμ.realPlane_countableCoverCost_section_level_bound
    hIntervals hMass hv hVolume hCost hBudget.2.1
    ((realLE_of_realLT hs).to_extendedNonnegativeRealLE hs0) hq hqr
  simpa only [realMul_assoc hε.2.1 hq.2.1 (realInv_pos hq).2.1,
    realMul_inv_right hq.2.1 (real_ne_zero_of_pos hq),
    realMul_one_right hε.2.1] using hBound

theorem IsOuterMeasureOn.realPlane_positiveSections_null_of_cover_value_zero
    {μ ν v A : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V),
      IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hv : v ∈ (reals : V) ^ realHalfOpenBoxes (2 : V))
    (hVolume : ∀ a ∈ realCoordinateSpace (2 : V),
      ∀ b ∈ realCoordinateSpace (2 : V),
      v ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hVal : ∀ C, C ⊆ realCoordinateSpace (2 : V) →
      ν ‘ C = coverOuterMeasureValue v (realHalfOpenBoxes (2 : V)) C)
    (hA : A ⊆ realCoordinateSpace (2 : V)) (hNull : ν ‘ A = realZero) :
    μ ‘ (realPlanePositiveSectionCoordinates μ A) = realZero :=
  (realPlane_positiveSections_null_iff_levels_null hμ hμ).mpr
    (hμ.realPlane_section_levels_null_of_cover_value_zero
      hIntervals hMass hv hVolume hVal hA hNull)

theorem IsOuterMeasureOn.realPlane_boxSequence_section_level_subset_base_interval
    {μ f a b C r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ (ω : V))
    (hEndpoints : ∀ i ∈ (ω : V), f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i))
    (hBases : ∀ i ∈ (ω : V),
      realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆ C)
    (hr : realLT realZero r) :
    realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r ⊆ C := by
  classical
  intro x hx
  obtain ⟨_, hLevel⟩ := mem_realPlaneSectionLevelCoordinates.mp hx
  by_contra hxNot
  have hEmpty : realPlaneVerticalSection (⋃ˢ range f) x = ∅ := by
    ext y
    constructor
    · intro hy
      obtain ⟨_, hPoint⟩ := mem_realPlaneVerticalSection.mp hy
      obtain ⟨A, hA, hPointA⟩ := mem_sUnion_iff.mp hPoint
      obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
      have hi := (mem_of_mem_functions hf hiA).1
      have hPointF : realPlanePoint x y ∈ f ‘ i :=
        (value_eq_of_kpair_mem hf hiA).symm ▸ hPointA
      rw [hEndpoints i hi] at hPointF
      exact False.elim (hxNot (hBases i hi x (mem_realPlanePoint_realHalfOpenBox.mp hPointF).1))
    · intro hy
      exact False.elim (not_mem_empty hy)
  rw [hEmpty, hμ.2.1] at hLevel
  exact realLT_not_reverse_realLE hr (hLevel.to_realLE realZero_mem_reals)

theorem IsOuterMeasureOn.realPlane_boxSequence_section_level_value_real_of_bounded_base
    {μ f a b C r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ (ω : V))
    (hEndpoints : ∀ i ∈ (ω : V), f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i))
    (hC : C ∈ (realHalfOpenIntervals : V))
    (hBases : ∀ i ∈ (ω : V),
      realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆ C)
    (hr : realLT realZero r) :
    μ ‘ (realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r) ∈ (reals : V) :=
  hμ.value_real_of_subset_finite (realHalfOpenIntervals_isSemiring.1 C hC)
    (hμ.realPlane_boxSequence_section_level_subset_base_interval hf hEndpoints hBases hr)
    (realHalfOpenInterval_mass_mem_reals hMass hC)

theorem IsOuterMeasureOn.realPlane_boxSequence_mass_le_section_profile
    {ν μ f a b C J r : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hBoxes : ∀ A ∈ realHalfOpenBoxes (2 : V),
      IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A)
    (hVolume : ∀ l ∈ realCoordinateSpace (2 : V), ∀ u ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) l u) = realBoxVolume (2 : V) l u)
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ (ω : V))
    (hb : b ∈ realCoordinateSpace (2 : V) ^ (ω : V))
    (hEndpoints : ∀ i ∈ (ω : V), f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i))
    (hC : C ∈ (realHalfOpenIntervals : V)) (hJ : J ∈ (realHalfOpenIntervals : V))
    (hBases : ∀ i ∈ (ω : V),
      realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆ C)
    (hVerticals : ∀ i ∈ (ω : V),
      realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) ⊆ J)
    (hDisjoint : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hr : realLT realZero r) :
    extendedNonnegativeRealLE (ν ‘ (⋃ˢ range f))
      (realAdd (realMul r (μ ‘ C)) (realMul (μ ‘ J)
        (μ ‘ (realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r)))) := by
  have hCR := realHalfOpenInterval_mass_mem_reals hMass hC
  have hJR := realHalfOpenInterval_mass_mem_reals hMass hJ
  have hLevelReal := hμ.realPlane_boxSequence_section_level_value_real_of_bounded_base
    hMass hf hEndpoints hC hBases hr
  have hC0 := (zero_extendedNonnegativeRealLE
    (hμ.value_mem (realHalfOpenIntervals_isSemiring.1 C hC))).to_realLE hCR
  have hJ0 := (zero_extendedNonnegativeRealLE
    (hμ.value_mem (realHalfOpenIntervals_isSemiring.1 J hJ))).to_realLE hJR
  have hLevel0 := (zero_extendedNonnegativeRealLE (hμ.value_mem
    (show realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r ⊆ (reals : V)
      from sep_subset))).to_realLE hLevelReal
  have hRight0 := realZero_le_realAdd
    (realZero_le_realMul_of_nonneg (realLE_of_realLT hr) hC0)
    (realZero_le_realMul_of_nonneg hJ0 hLevel0)
  have hCostDef : ℒₛₑₜ-function₁[V] (fun i ↦ realBoxVolume (2 : V) (a ‘ i) (b ‘ i)) :=
    Language.DefinableFunction₃.comp (F := realBoxVolume) (.const (2 : V))
      (Language.DefinableFunction₂.comp (F := value) (.const a) (.projection 0))
      (Language.DefinableFunction₂.comp (F := value) (.const b) (.projection 0))
  have hCostMap : ∀ i ∈ (ω : V), realBoxVolume (2 : V) (a ‘ i) (b ‘ i) ∈ (reals : V) :=
    fun i hi ↦ realBoxVolume_mem_reals (ω_succ_closed one_mem_ω)
      (range_subset_of_mem_function ha _ (value_mem_range ha hi))
      (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  let c := graphOfDefinable (ω : V) (reals : V)
    (fun i ↦ realBoxVolume (2 : V) (a ‘ i) (b ‘ i)) hCostDef
  have hc : c ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hCostDef hCostMap
  have hCosts i hi : c ‘ i = realBoxVolume (2 : V) (a ‘ i) (b ‘ i) :=
    value_graphOfDefinable hCostDef hCostMap hi
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hc
  obtain ⟨a₀, _, b₀, _, g, hg, hOriginalEndpoints, hValue, hIncreasing, hUnion⟩ :=
    exists_realPlane_boxSequence_prefixes hf
  have hSourceMeas : ∀ i ∈ (ω : V),
      IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) (f ‘ i) :=
    fun i hi ↦ hBoxes _ (range_subset_of_mem_function hf _ (value_mem_range hf hi))
  have hPartial : ∀ n ∈ (ω : V),
      g ‘ n = subsetSequencePartialUnion (realCoordinateSpace (2 : V)) f n := by
    intro n hn
    rw [hValue n hn]
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi, hzBox⟩ := mem_realPlaneFiniteRectangleUnion.mp hz
      have hiω := IsOrdinal.ω.transitive _ hn _ hi
      exact mem_subsetSequencePartialUnion.mpr
        ⟨realHalfOpenBox_subset_space _ _ _ z hzBox, i, hi, (hOriginalEndpoints i hiω).symm ▸ hzBox⟩
    · intro hz
      obtain ⟨_, i, hi, hzF⟩ := mem_subsetSequencePartialUnion.mp hz
      exact mem_realPlaneFiniteRectangleUnion.mpr
        ⟨i, hi, hOriginalEndpoints i (IsOrdinal.ω.transitive _ hn _ hi) ▸ hzF⟩
  have hGivenValue : ∀ n ∈ (ω : V), g ‘ n = realPlaneFiniteRectangleUnion a b n := by
    intro n hn
    rw [hPartial n hn]
    ext z
    constructor
    · intro hz
      obtain ⟨_, i, hi, hzF⟩ := mem_subsetSequencePartialUnion.mp hz
      exact mem_realPlaneFiniteRectangleUnion.mpr
        ⟨i, hi, hEndpoints i (IsOrdinal.ω.transitive _ hn _ hi) ▸ hzF⟩
    · intro hz
      obtain ⟨i, hi, hzBox⟩ := mem_realPlaneFiniteRectangleUnion.mp hz
      exact mem_subsetSequencePartialUnion.mpr
        ⟨realHalfOpenBox_subset_space _ _ _ z hzBox, i, hi,
          (hEndpoints i (IsOrdinal.ω.transitive _ hn _ hi)).symm ▸ hzBox⟩
  have hPrefixMeas : ∀ n ∈ (ω : V),
      IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) (g ‘ n) := by
    intro n hn
    rw [hPartial n hn]
    exact hν.partialUnion_measurable hSourceMeas n hn
  have hUnionBound := hν.increasingUnion_le_of_upper_bound hg hPrefixMeas hIncreasing
    (mem_extendedNonnegativeReals.mpr (Or.inr hRight0)) (by
      intro n hn
      have han := realPlane_endpointSequence_restrict_mem ha hn
      have hbn := realPlane_endpointSequence_restrict_mem hb hn
      have hFiniteCosts : ∀ i ∈ n,
          c ‘ i = realBoxVolume (2 : V) ((a ↾ n) ‘ i) ((b ↾ n) ‘ i) := by
        intro i hi
        rw [restrict_value_eq_on_domain ha han hi, restrict_value_eq_on_domain hb hbn hi]
        exact hCosts i (IsOrdinal.ω.transitive _ hn _ hi)
      have hFiniteBases : ∀ i ∈ n,
          realHalfOpenInterval (((a ↾ n) ‘ i) ‘ (0 : V)) (((b ↾ n) ‘ i) ‘ (0 : V)) ⊆ C := by
        intro i hi
        rw [restrict_value_eq_on_domain ha han hi, restrict_value_eq_on_domain hb hbn hi]
        exact hBases i (IsOrdinal.ω.transitive _ hn _ hi)
      have hFiniteVerticals : ∀ i ∈ n,
          realHalfOpenInterval (((a ↾ n) ‘ i) ‘ (1 : V)) (((b ↾ n) ‘ i) ‘ (1 : V)) ⊆ J := by
        intro i hi
        rw [restrict_value_eq_on_domain ha han hi, restrict_value_eq_on_domain hb hbn hi]
        exact hVerticals i (IsOrdinal.ω.transitive _ hn _ hi)
      have hFiniteDisjoint : ∀ i ∈ n, ∀ j ∈ n, i ≠ j →
          realHalfOpenBox (2 : V) ((a ↾ n) ‘ i) ((b ↾ n) ‘ i) ∩
            realHalfOpenBox (2 : V) ((a ↾ n) ‘ j) ((b ↾ n) ‘ j) = ∅ := by
        intro i hi j hj hij
        have hiω := IsOrdinal.ω.transitive _ hn _ hi
        have hjω := IsOrdinal.ω.transitive _ hn _ hj
        rw [restrict_value_eq_on_domain ha han hi, restrict_value_eq_on_domain hb hbn hi,
          restrict_value_eq_on_domain ha han hj, restrict_value_eq_on_domain hb hbn hj,
          ← hEndpoints i hiω, ← hEndpoints j hjω]
        exact hDisjoint i hiω j hjω hij
      have hStage := hν.realPlane_finiteRectangle_mass_le_section_profile hμ hBoxes hVolume
        hIntervals hMass hn han hbn hC hJ hFiniteBases hFiniteVerticals hFiniteDisjoint hp
        hFiniteCosts hr
      rw [realPlaneFiniteRectangleUnion_restrict_eq ha hb hn, ← hGivenValue n hn] at hStage
      have hStageSub : g ‘ n ⊆ ⋃ˢ range f := by
        rw [← hUnion]
        exact fun z hz ↦ mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn, hz⟩
      have hStageLevelSub := realPlaneSectionLevelCoordinates_mono hμ hStageSub (r := r)
      have hStageLevelReal := hμ.value_real_of_subset_finite
        (show realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r ⊆ (reals : V) from sep_subset)
        hStageLevelSub hLevelReal
      have hLevelBound : realLE (μ ‘ (realPlaneSectionLevelCoordinates μ (g ‘ n) r))
          (μ ‘ (realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r)) :=
        (hμ.2.2.1 _ (show realPlaneSectionLevelCoordinates μ (g ‘ n) r ⊆
          (reals : V) from sep_subset) _ sep_subset hStageLevelSub).to_realLE hLevelReal
      have hScaled := realLE_mul_right_of_nonneg hLevelBound hJ0
      rw [realMul_comm hStageLevelReal hJR, realMul_comm hLevelReal hJR] at hScaled
      have hTotal := realLE_trans hStage
        (realLE_add_left (realMul_mem_reals hr.2.1 hCR) hScaled)
      exact hTotal.to_extendedNonnegativeRealLE
        ((zero_extendedNonnegativeRealLE (hν.value_mem (hPrefixMeas n hn).1)).to_realLE hTotal.1))
  simpa only [hUnion] using hUnionBound

theorem IsOuterMeasureOn.realPlane_section_level_bound_of_outerMass_lt
    {μ ν v A t q r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V),
      IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hv : v ∈ (reals : V) ^ realHalfOpenBoxes (2 : V))
    (hVolume : ∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
      v ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hVal : ∀ C ⊆ realCoordinateSpace (2 : V),
      ν ‘ C = coverOuterMeasureValue v (realHalfOpenBoxes (2 : V)) C)
    (hA : A ⊆ realCoordinateSpace (2 : V)) (hBudget : realLT (ν ‘ A) t)
    (hq : realLT realZero q) (hqr : realLT q r) :
    extendedNonnegativeRealLE (μ ‘ (realPlaneSectionLevelCoordinates μ A r))
      (realMul t (realInv q)) := by
  obtain ⟨s, hCost, hs⟩ := exists_countableCoverCost_lt
    (μ := v) (B := realHalfOpenBoxes (2 : V)) (A := A)
    (by rw [← hVal A hA]; exact hBudget)
  have hsE : s ∈ (extendedNonnegativeReals : V) := by
    obtain ⟨_, _, _, _, _, _, hSum⟩ := hCost
    exact hSum.mem_extendedNonnegativeReals
  have hs0 : realLE realZero s := (zero_extendedNonnegativeRealLE hsE).to_realLE hs.1
  exact hμ.realPlane_countableCoverCost_section_level_bound
    hIntervals hMass hv hVolume hCost hs.2.1
    (realLE.to_extendedNonnegativeRealLE (realLE_of_realLT hs) hs0) hq hqr

theorem exists_realPlane_outerNullSection_measures (hCC : HasCountableChoice V) :
    ∃ ρ ν,
      IsOuterMeasureOn ρ (reals : V) ∧
      IsOuterMeasureOn ν (realCoordinateSpace (2 : V)) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        ρ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      (∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
        ν ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals ∧
      borelSets (topologicalPower (realMetricTopologicalSpace : V) (2 : V)) ⊆
        outerMeasureMeasurableSets ν (realCoordinateSpace (2 : V)) ∧
      (∀ A ⊆ realCoordinateSpace (2 : V), ν ‘ A = realZero →
        ρ ‘ (realPlanePositiveSectionCoordinates ρ A) = realZero) ∧
      ∀ A, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A →
        ∃ N ⊆ (reals : V), ρ ‘ N = realZero ∧
          IsOuterMeasureMeasurable ρ reals N ∧
          ∀ x ∈ (reals : V), x ∉ N →
            IsOuterMeasureMeasurable ρ reals (realPlaneVerticalSection A x) := by
  obtain ⟨ρ, hρ, hInterval, hIntervalMeas, hRealBorel⟩ :=
    exists_realLine_LebesgueOuterMeasure hCC
  have hIntervals : ∀ I ∈ (realHalfOpenIntervals : V),
      IsOuterMeasureMeasurable ρ reals I := by
    intro I hI
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_realHalfOpenIntervals.mp hI
    exact hIntervalMeas a ha b hb
  have hTwo : (2 : V) ∈ (ω : V) := ω_succ_closed one_mem_ω
  obtain ⟨v, ν, hv, _, hVolume, hν, hVal, hBoxMeas, _, hBoxMass, hCompletion⟩ :=
    exists_realBox_coverOuterMeasure_withCompletion hCC hTwo
  have hForward : ∀ A ⊆ realCoordinateSpace (2 : V), ν ‘ A = realZero →
      ρ ‘ (realPlanePositiveSectionCoordinates ρ A) = realZero := by
    intro A hA hNull
    exact hρ.realPlane_positiveSections_null_of_cover_value_zero
      hIntervals hInterval hv hVolume hVal hA hNull
  have hS : IsSigmaAlgebraOfSubsetsOn
      (borelSets (topologicalPower (realMetricTopologicalSpace : V) (2 : V)))
      (realCoordinateSpace (2 : V)) := by
    rw [← realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hTwo]
    exact generatedSigmaAlgebra_isSigmaAlgebra _ _
  refine ⟨ρ, ν, hρ, hν, hInterval, hBoxMass, hRealBorel,
    hν.realBox_borelSets_subset_measurable hTwo hBoxMeas, hForward, ?_⟩
  intro A hA
  exact realPlane_sections_measurable_ae_of_source_null_sandwich hρ hS
    (fun B hB x hx ↦ hρ.realPlane_borelSection_measurable hIntervals hB hx)
    (fun B hB hNull ↦ hForward B (hS.1.subset_space B hB) hNull)
    (fun B hB ↦ (hCompletion B hB).1) hA

/-! ### Reverse null-section theorem and full Fubini null-section equivalence -/

theorem IsOuterMeasureOn.realPlane_value_zero_of_bounded_disjoint_approximation
    {ν μ v A l u : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hBoxes : ∀ B ∈ realHalfOpenBoxes (2 : V),
      IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) B)
    (hBoxMass : ∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
      μ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b)
    (hv : v ∈ (reals : V) ^ realHalfOpenBoxes (2 : V))
    (hVolume : ∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
      v ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hVal : ∀ B ⊆ realCoordinateSpace (2 : V),
      ν ‘ B = coverOuterMeasureValue v (realHalfOpenBoxes (2 : V)) B)
    (hl : l ∈ realCoordinateSpace (2 : V)) (hu : u ∈ realCoordinateSpace (2 : V))
    (hA : A ⊆ realHalfOpenBox (2 : V) l u)
    (hApprox : ∀ δ, realLT realZero δ →
      ∃ D, D ⊆ realHalfOpenBoxes (2 : V) ∧ D ≤# (ω : V) ∧ A ⊆ ⋃ˢ D ∧
        (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
        extendedNonnegativeRealLE (ν ‘ (⋃ˢ D \ A)) δ)
    (hNull : μ ‘ (realPlanePositiveSectionCoordinates μ A) = realZero) :
    ν ‘ A = realZero := by
  classical
  let C := realHalfOpenInterval (l ‘ (0 : V)) (u ‘ (0 : V))
  let J := realHalfOpenInterval (l ‘ (1 : V)) (u ‘ (1 : V))
  have hC : C ∈ (realHalfOpenIntervals : V) := mem_realHalfOpenIntervals.mpr
    ⟨_, range_subset_of_mem_function hl _ (value_mem_range hl ((mem_two_iff _).mpr (Or.inl rfl))),
      _, range_subset_of_mem_function hu _
        (value_mem_range hu ((mem_two_iff _).mpr (Or.inl rfl))), rfl⟩
  have hJ : J ∈ (realHalfOpenIntervals : V) := mem_realHalfOpenIntervals.mpr
    ⟨_, range_subset_of_mem_function hl _ (value_mem_range hl ((mem_two_iff _).mpr (Or.inr rfl))),
      _, range_subset_of_mem_function hu _
        (value_mem_range hu ((mem_two_iff _).mpr (Or.inr rfl))), rfl⟩
  have hCR := realHalfOpenInterval_mass_mem_reals hMass hC
  have hJR := realHalfOpenInterval_mass_mem_reals hMass hJ
  have hC0 := (zero_extendedNonnegativeRealLE (hμ.value_mem
    (realHalfOpenIntervals_isSemiring.1 C hC))).to_realLE hCR
  have hJ0 := (zero_extendedNonnegativeRealLE (hμ.value_mem
    (realHalfOpenIntervals_isSemiring.1 J hJ))).to_realLE hJR
  have hAX : A ⊆ realCoordinateSpace (2 : V) :=
    subset_trans hA (realHalfOpenBox_subset_space _ _ _)
  apply extendedNonnegativeReal_eq_zero_of_two_parameter_bound (hν.value_mem hAX) hC0 hJ0
  intro r hr t ht
  obtain ⟨q, _, hq, hqr⟩ := exists_rational_between_reals hr
  have htq : realLT realZero (realMul t (realOfRational q)) := realMul_pos ht hq
  have hδ : realLT realZero (realMul (realMul t (realOfRational q)) realHalf) :=
    realMul_pos htq realHalf_pos
  obtain ⟨D, hD, hCount, hCover, hDisjoint, hExcess⟩ := hApprox _ hδ
  obtain ⟨f, hfD, hEnum, hFDisjoint⟩ :=
    exists_countable_disjoint_empty_padded_enumeration hCount hDisjoint
  have hf : f ∈ realHalfOpenBoxes (2 : V) ^ (ω : V) :=
    mem_function_of_mem_function_of_subset hfD (by
      intro B hB
      rcases mem_insert.mp hB with rfl | hB
      · exact mem_realHalfOpenBoxes.mpr (Or.inl rfl)
      · exact hD B hB)
  obtain ⟨g, hg, a, ha, b, hb, _, hUnion, _, hEndpoints, hBases, hVerticals, hGDisjoint⟩ :=
    exists_realPlaneBoundedBoxSequences hf hl hu hFDisjoint
  have hGX : ⋃ˢ range g ⊆ realCoordinateSpace (2 : V) := by
    intro z hz
    obtain ⟨B, hB, hzB⟩ := mem_sUnion_iff.mp hz
    exact (realHalfOpenBoxes_isSemiring (ω_succ_closed one_mem_ω)).1
      B (range_subset_of_mem_function hg B hB) z hzB
  have hAG : A ⊆ ⋃ˢ range g := by
    intro z hz
    rw [hUnion, hEnum]
    exact mem_inter_iff.mpr ⟨hCover z hz, hA z hz⟩
  have hGapX : (⋃ˢ range g) \ A ⊆ realCoordinateSpace (2 : V) :=
    fun z hz ↦ hGX z (mem_sdiff_iff.mp hz).1
  have hFullGapX : (⋃ˢ D) \ A ⊆ realCoordinateSpace (2 : V) := by
    intro z hz
    obtain ⟨B, hB, hzB⟩ := mem_sUnion_iff.mp (mem_sdiff_iff.mp hz).1
    exact (realHalfOpenBoxes_isSemiring (ω_succ_closed one_mem_ω)).1 B (hD B hB) z hzB
  have hGapSub : (⋃ˢ range g) \ A ⊆ (⋃ˢ D) \ A := by
    intro z hz
    obtain ⟨hzG, hzNot⟩ := mem_sdiff_iff.mp hz
    rw [hUnion, hEnum] at hzG
    exact mem_sdiff_iff.mpr ⟨(mem_inter_iff.mp hzG).1, hzNot⟩
  have hGapSmall := extendedNonnegativeRealLE_trans
    (hν.2.2.1 _ hGapX _ hFullGapX hGapSub) hExcess
  have hGapBudget : realLT (ν ‘ ((⋃ˢ range g) \ A)) (realMul t (realOfRational q)) :=
    realLT_of_realLE_of_realLT (hGapSmall.to_realLE hδ.2.1) (realMul_half_lt_self htq)
  have hGapLevel := hμ.realPlane_section_level_bound_of_outerMass_lt
    hIntervals hMass hv hVolume hVal hGapX hGapBudget hq hqr
  have hGUnion : ⋃ˢ range g ⊆ A ∪ ((⋃ˢ range g) \ A) := by
    intro z hz
    by_cases hzA : z ∈ A
    · exact mem_union_iff.mpr (Or.inl hzA)
    · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hz, hzA⟩))
  have hLevelBudget : extendedNonnegativeRealLE
      (μ ‘ (realPlaneSectionLevelCoordinates μ (⋃ˢ range g) r)) t := by
    have hBound := extendedNonnegativeRealLE_trans
      (hμ.realPlane_section_level_outerMass_le_of_null_positive hGUnion hNull) hGapLevel
    simpa only [realMul_assoc ht.2.1 hq.2.1 (realInv_pos hq).2.1,
      realMul_inv_right hq.2.1 (real_ne_zero_of_pos hq), realMul_one_right ht.2.1] using hBound
  have hProfile := hν.realPlane_boxSequence_mass_le_section_profile hμ
    hBoxes hBoxMass hIntervals hMass hg ha hb hEndpoints hC hJ hBases hVerticals hGDisjoint hr
  have hLevelReal := hLevelBudget.finite_of_right_real ht.2.1
  have hHeightScaled := realLE_mul_right_of_nonneg (hLevelBudget.to_realLE ht.2.1) hJ0
  rw [realMul_comm hLevelReal hJR, realMul_comm ht.2.1 hJR] at hHeightScaled
  have hRight := realLE_add_left (realMul_mem_reals hr.2.1 hCR) hHeightScaled
  exact extendedNonnegativeRealLE_trans (hν.2.2.1 A hAX _ hGX hAG)
    (extendedNonnegativeRealLE_trans hProfile
      (realLE.to_extendedNonnegativeRealLE hRight
        ((zero_extendedNonnegativeRealLE hProfile.2.1).to_realLE hRight.1)))

theorem IsOuterMeasureOn.realPlane_value_zero_of_measurable_positiveSections_null
    {ν μ v A : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hBoxes : ∀ B ∈ realHalfOpenBoxes (2 : V),
      IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) B)
    (hBoxMass : ∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
      μ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b)
    (hv : v ∈ (reals : V) ^ realHalfOpenBoxes (2 : V))
    (hVolume : ∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
      v ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b)
    (hVal : ∀ B ⊆ realCoordinateSpace (2 : V),
      ν ‘ B = coverOuterMeasureValue v (realHalfOpenBoxes (2 : V)) B)
    (hApprox : ∀ B, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) B →
      ∀ δ, realLT realZero δ →
        ∃ D, D ⊆ realHalfOpenBoxes (2 : V) ∧ D ≤# (ω : V) ∧ B ⊆ ⋃ˢ D ∧
          (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
          extendedNonnegativeRealLE (ν ‘ (⋃ˢ D \ B)) δ)
    (hA : IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A)
    (hNull : μ ‘ (realPlanePositiveSectionCoordinates μ A) = realZero) :
    ν ‘ A = realZero := by
  have hTwo : (2 : V) ∈ (ω : V) := ω_succ_closed one_mem_ω
  obtain ⟨f, hf, hCover⟩ := exists_countable_realHalfOpenBox_cover hTwo
  obtain ⟨l, hl, u, hu, hEndpoints⟩ := exists_realPlaneBoxEndpointSequences hf
  have hFn : ∀ n ∈ (ω : V), f ‘ n ∈ realHalfOpenBoxes (2 : V) :=
    fun n hn ↦ range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hInterDef : ℒₛₑₜ-function₁[V] (fun n ↦ A ∩ (f ‘ n)) := by zdef
  have hInterMap : ∀ n ∈ (ω : V), A ∩ (f ‘ n) ∈ ℘ (realCoordinateSpace (2 : V)) :=
    fun _ _ ↦ mem_power_iff.mpr (fun x hx ↦ hA.1 x (mem_inter_iff.mp hx).1)
  let g := graphOfDefinable (ω : V) (℘ (realCoordinateSpace (2 : V)))
    (fun n ↦ A ∩ (f ‘ n)) hInterDef
  have hg : g ∈ (℘ (realCoordinateSpace (2 : V))) ^ (ω : V) :=
    graphOfDefinable_mem_function hInterDef hInterMap
  have hValue n hn : g ‘ n = A ∩ (f ‘ n) := value_graphOfDefinable hInterDef hInterMap hn
  have hNullTerms : ∀ n ∈ (ω : V), ν ‘ (g ‘ n) = realZero := by
    intro n hn
    have hMeas : IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) (g ‘ n) := by
      rw [hValue n hn]
      exact hA.inter hν (hBoxes _ (hFn n hn))
    have hSubA : g ‘ n ⊆ A := by
      rw [hValue n hn]
      exact fun x hx ↦ (mem_inter_iff.mp hx).1
    have hBounded : g ‘ n ⊆ realHalfOpenBox (2 : V) (l ‘ n) (u ‘ n) := by
      rw [hValue n hn, ← hEndpoints n hn]
      exact fun x hx ↦ (mem_inter_iff.mp hx).2
    have hSupportNull := hμ.value_zero_of_subset_null
      (show realPlanePositiveSectionCoordinates μ A ⊆ (reals : V) from sep_subset)
      (realPlanePositiveSectionCoordinates_mono hμ hSubA) hNull
    exact hν.realPlane_value_zero_of_bounded_disjoint_approximation hμ
      hBoxes hBoxMass hIntervals hMass hv hVolume hVal
      (range_subset_of_mem_function hl _ (value_mem_range hl hn))
      (range_subset_of_mem_function hu _ (value_mem_range hu hn))
      hBounded (hApprox _ hMeas) hSupportNull
  have hUnion : ⋃ˢ range g = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnB⟩ := mem_range_iff.mp hB
      have hn := (mem_of_mem_functions hg hnB).1
      have hxG : x ∈ g ‘ n := (value_eq_of_kpair_mem hg hnB).symm ▸ hxB
      rw [hValue n hn] at hxG
      exact (mem_inter_iff.mp hxG).1
    · intro hx
      have hxCover : x ∈ ⋃ˢ range f := hCover ▸ hA.1 x hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hxCover
      obtain ⟨n, hnB⟩ := mem_range_iff.mp hB
      have hn := (mem_of_mem_functions hf hnB).1
      have hxF : x ∈ f ‘ n := (value_eq_of_kpair_mem hf hnB).symm ▸ hxB
      exact mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn,
        (hValue n hn).symm ▸ mem_inter_iff.mpr ⟨hx, hxF⟩⟩
  simpa only [hUnion] using hν.null_sequence_union hg hNullTerms

/-- **Fubini null-section equivalence on `ℝ²`**: calibrated scalar and plane Lebesgue outer
measures satisfy the full null-section equivalence for every Carathéodory-measurable plane set,
with almost-everywhere measurable vertical sections. -/
theorem exists_realPlane_nullSection_equivalence_measures (hCC : HasCountableChoice V) :
    ∃ ρ ν,
      IsOuterMeasureOn ρ (reals : V) ∧
      IsOuterMeasureOn ν (realCoordinateSpace (2 : V)) ∧
      (∀ a ∈ (reals : V), ∀ b ∈ (reals : V),
        ρ ‘ (realHalfOpenInterval a b) = realHalfOpenSideLength a b) ∧
      (∀ a ∈ realCoordinateSpace (2 : V), ∀ b ∈ realCoordinateSpace (2 : V),
        ν ‘ (realHalfOpenBox (2 : V) a b) = realBoxVolume (2 : V) a b) ∧
      borelSets (realMetricTopologicalSpace : V) ⊆ outerMeasureMeasurableSets ρ reals ∧
      borelSets (topologicalPower (realMetricTopologicalSpace : V) (2 : V)) ⊆
        outerMeasureMeasurableSets ν (realCoordinateSpace (2 : V)) ∧
      (∀ A ⊆ realCoordinateSpace (2 : V), ν ‘ A = realZero →
        ρ ‘ (realPlanePositiveSectionCoordinates ρ A) = realZero) ∧
      ∀ A, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A →
        (ν ‘ A = realZero ↔ ρ ‘ (realPlanePositiveSectionCoordinates ρ A) = realZero) ∧
        (ν ‘ A = realZero ↔ ∀ r, realLT realZero r →
          ρ ‘ (realPlaneSectionLevelCoordinates ρ A r) = realZero) ∧
        ∃ N ⊆ (reals : V), ρ ‘ N = realZero ∧
          IsOuterMeasureMeasurable ρ reals N ∧
          ∀ x ∈ (reals : V), x ∉ N →
            IsOuterMeasureMeasurable ρ reals (realPlaneVerticalSection A x) := by
  obtain ⟨ρ, hρ, hInterval, hIntervalMeas, hRealBorel⟩ :=
    exists_realLine_LebesgueOuterMeasure hCC
  have hIntervals : ∀ I ∈ (realHalfOpenIntervals : V),
      IsOuterMeasureMeasurable ρ reals I := by
    intro I hI
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_realHalfOpenIntervals.mp hI
    exact hIntervalMeas a ha b hb
  have hTwo : (2 : V) ∈ (ω : V) := ω_succ_closed one_mem_ω
  obtain ⟨v, ν, hv, _, hVolume, hν, hVal, hBoxMeas, _, hBoxMass, hCompletion⟩ :=
    exists_realBox_coverOuterMeasure_withCompletion hCC hTwo
  have hApprox : ∀ B, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) B →
      ∀ δ, realLT realZero δ →
        ∃ D, D ⊆ realHalfOpenBoxes (2 : V) ∧ D ≤# (ω : V) ∧ B ⊆ ⋃ˢ D ∧
          (∀ E ∈ D, ∀ F ∈ D, E ≠ F → E ∩ F = ∅) ∧
          extendedNonnegativeRealLE (ν ‘ (⋃ˢ D \ B)) δ := by
    intro B hB δ hδ
    obtain ⟨D, hD, hCount, hCover, hDisjoint, _, _, hExcess⟩ :=
      (hCompletion B hB).2 δ hδ
    exact ⟨D, hD, hCount, hCover, hDisjoint, hExcess⟩
  have hForward : ∀ A ⊆ realCoordinateSpace (2 : V), ν ‘ A = realZero →
      ρ ‘ (realPlanePositiveSectionCoordinates ρ A) = realZero := by
    intro A hA hNull
    exact hρ.realPlane_positiveSections_null_of_cover_value_zero
      hIntervals hInterval hv hVolume hVal hA hNull
  have hS : IsSigmaAlgebraOfSubsetsOn
      (borelSets (topologicalPower (realMetricTopologicalSpace : V) (2 : V)))
      (realCoordinateSpace (2 : V)) := by
    rw [← realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hTwo]
    exact generatedSigmaAlgebra_isSigmaAlgebra _ _
  refine ⟨ρ, ν, hρ, hν, hInterval, hBoxMass, hRealBorel,
    hν.realBox_borelSets_subset_measurable hTwo hBoxMeas, hForward, ?_⟩
  intro A hA
  have hIff : ν ‘ A = realZero ↔ ρ ‘ (realPlanePositiveSectionCoordinates ρ A) = realZero :=
    ⟨hForward A hA.1,
      hν.realPlane_value_zero_of_measurable_positiveSections_null hρ
        hBoxMeas hBoxMass hIntervals hInterval hv hVolume hVal hApprox hA⟩
  refine ⟨hIff, hIff.trans (realPlane_positiveSections_null_iff_levels_null hρ hρ), ?_⟩
  exact realPlane_sections_measurable_ae_of_source_null_sandwich hρ hS
    (fun B hB x hx ↦ hρ.realPlane_borelSection_measurable hIntervals hB hx)
    (fun B hB hNull ↦ hForward B (hS.1.subset_space B hB) hNull)
    (fun B hB ↦ (hCompletion B hB).1) hA

end FFL.FirstOrder.SetTheory
