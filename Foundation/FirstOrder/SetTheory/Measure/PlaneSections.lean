module

public import Foundation.FirstOrder.SetTheory.Measure.Extended
public import Foundation.FirstOrder.SetTheory.Measure.Markov
public import Foundation.FirstOrder.SetTheory.Measure.Outer
public import Foundation.FirstOrder.SetTheory.Measure.RealBox
public import Foundation.FirstOrder.SetTheory.Measure.RealIntervals
public import Foundation.FirstOrder.SetTheory.Measure.RealProducts
public import Foundation.FirstOrder.SetTheory.Measure.Semiring

/-!
# Vertical Sections and Finite-Rectangle Level Estimates in `ℝ²`

This file develops the section geometry and quantitative finite-cover level estimates for
subsets of the plane `ℝ²` (`realCoordinateSpace 2`) inside `𝗭𝗙`:

- native plane points and vertical sections (`realPlanePoint`, `realPlaneVerticalSection`,
  `realPlaneSectionFamily`, `exists_realPlaneVerticalSection_sequence`),
- Borel measurability of vertical sections of Borel plane sets
  (`realHalfOpenInterval_mem_borelSets`, `realPlane_sectionSigmaAlgebra`,
  `realPlaneVerticalSection_mem_borelSets`, `IsOuterMeasureOn.realPlane_borelSection_measurable`),
- canonical endpoint-pair extraction for plane box families without choice
  (`IsRealPlaneBoxEndpointPair`, `exists_realPlaneBoxCanonicalEndpointSequences`,
  `exists_realPlaneBoxEndpointSequences`, `exists_realPlaneBoundedBoxSequences`),
- outer-length section mass functions, positive-section coordinates, and superlevel sets
  (`realPlaneSectionMassFunction`, `realPlanePositiveSectionCoordinates`,
  `realPlaneSectionLevelCoordinates`, `realPlane_positiveSections_null_iff_levels_null`,
  `realPlane_countable_union_null_sections`),
- increasing-union superlevel bounds (`exists_realPlane_increasing_section_levels`,
  `realPlane_increasing_union_section_level_le_of_stage_bounds`),
- conditional completion transfer of null-section criteria and almost-everywhere section
  measurability (`IsOuterMeasureOn.realPlane_section_measurable_off_null_sandwich_gap`,
  `IsOuterMeasureOn.realPlane_null_iff_positiveSectionCoordinates_null_of_source_null_sandwich`,
  `realPlane_sections_measurable_ae_of_source_null_sandwich`),
- two-dimensional box factorization and rectangle / countable-box-union null criteria
  (`realBoxVolume_two_dimension`, `realPlaneRectangle_mass_eq_product`,
  `IsOuterMeasureOn.realHalfOpenBoxes_countable_union_null_iff_positiveSectionCoordinates_null`),
- section-level outer-mass comparison
  (`IsOuterMeasureOn.realPlane_section_level_outerMass_le_of_null_positive`),
- finite-rectangle union weak-type Markov estimate on common base grids
  (`realPlaneFiniteRectangleUnion`, `realPlaneFiniteRectangleColumn`,
  `exists_realPlaneFiniteRectangle_base_partition`,
  `IsOuterMeasureOn.realPlane_finiteRectangle_section_level_volume_bound`,
  `IsOuterMeasureOn.realPlane_finiteRectangle_section_level_estimate`).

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

/-! ### Plane points and vertical sections -/

/-- The native two-coordinate function `(0 ↦ x, 1 ↦ y)` in `ℝ²`. -/
noncomputable def realPlanePoint (x y : V) : V :=
  functionAppend (realLinePoint x) (1 : V) y

instance realPlanePoint.definable : ℒₛₑₜ-function₂[V] realPlanePoint := by
  unfold realPlanePoint; zdef

theorem realPlanePoint_mem_function {Y x y : V} (hx : x ∈ Y) (hy : y ∈ Y) :
    realPlanePoint x y ∈ Y ^ (2 : V) := by
  have hEmpty : (∅ : V) ∈ Y ^ (0 : V) := by
    apply mem_function.intro (empty_subset _)
    intro i hi
    exact False.elim (not_mem_empty hi)
  have hFirst : functionAppend (∅ : V) (0 : V) x ∈ Y ^ (1 : V) :=
    functionAppend_mem_function hEmpty hx
  exact functionAppend_mem_function hFirst hy

@[simp] theorem realPlanePoint_value_zero (x y : V) :
    (realPlanePoint x y) ‘ (0 : V) = x := by
  have hEmpty : (∅ : V) ∈ ({x, y} : V) ^ (0 : V) := by
    apply mem_function.intro (empty_subset _)
    intro i hi
    exact False.elim (not_mem_empty hi)
  have hx : x ∈ ({x, y} : V) := by simp
  have hy : y ∈ ({x, y} : V) := by simp
  have hFirst : functionAppend (∅ : V) (0 : V) x ∈ ({x, y} : V) ^ (1 : V) :=
    functionAppend_mem_function hEmpty hx
  exact (functionAppend_value_old hFirst hy zero_mem_one).trans
    (functionAppend_value_last hEmpty hx)

@[simp] theorem realPlanePoint_value_one (x y : V) :
    (realPlanePoint x y) ‘ (1 : V) = y := by
  have hEmpty : (∅ : V) ∈ ({x, y} : V) ^ (0 : V) := by
    apply mem_function.intro (empty_subset _)
    intro i hi
    exact False.elim (not_mem_empty hi)
  have hFirst : functionAppend (∅ : V) (0 : V) x ∈ ({x, y} : V) ^ (1 : V) :=
    functionAppend_mem_function hEmpty (by simp)
  exact functionAppend_value_last hFirst (by simp)

theorem realPlanePoint_mem {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realPlanePoint x y ∈ realCoordinateSpace (2 : V) := realPlanePoint_mem_function hx hy

@[simp] theorem realPlanePoint_mem_iff {x y : V} :
    realPlanePoint x y ∈ realCoordinateSpace (2 : V) ↔
      x ∈ (reals : V) ∧ y ∈ (reals : V) := by
  constructor
  · intro h
    exact ⟨by simpa only [realPlanePoint_value_zero] using
      range_subset_of_mem_function h _ (value_mem_range h ((mem_two_iff _).mpr (Or.inl rfl))),
      by simpa only [realPlanePoint_value_one] using
        range_subset_of_mem_function h _ (value_mem_range h ((mem_two_iff _).mpr (Or.inr rfl)))⟩
  · exact fun h ↦ realPlanePoint_mem h.1 h.2

@[simp] theorem realPlanePoint_inj {x y u v : V} :
    realPlanePoint x y = realPlanePoint u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    exact ⟨by simpa only [realPlanePoint_value_zero] using congrArg (fun p ↦ p ‘ (0 : V)) h,
      by simpa only [realPlanePoint_value_one] using congrArg (fun p ↦ p ‘ (1 : V)) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every native real plane point is reconstructed from its two coordinates. -/
theorem realPlanePoint_reconstruct {p : V} (hp : p ∈ realCoordinateSpace (2 : V)) :
    realPlanePoint (p ‘ (0 : V)) (p ‘ (1 : V)) = p := by
  have h0 : p ‘ (0 : V) ∈ (reals : V) :=
    range_subset_of_mem_function hp _ (value_mem_range hp ((mem_two_iff _).mpr (Or.inl rfl)))
  have h1 : p ‘ (1 : V) ∈ (reals : V) :=
    range_subset_of_mem_function hp _ (value_mem_range hp ((mem_two_iff _).mpr (Or.inr rfl)))
  have hPoint := realPlanePoint_mem h0 h1
  apply function_ext hPoint hp
  intro i hi z _ hiz
  have hValues : (realPlanePoint (p ‘ (0 : V)) (p ‘ (1 : V))) ‘ i = p ‘ i := by
    rcases (mem_two_iff i).mp hi with rfl | rfl <;>
      simp only [realPlanePoint_value_zero, realPlanePoint_value_one]
  obtain ⟨w, _, hiw⟩ := exists_of_mem_function hp i hi
  have hwz : w = z := (value_eq_of_kpair_mem hp hiw).symm.trans
    (hValues.symm.trans (value_eq_of_kpair_mem hPoint hiz))
  exact hwz ▸ hiw

/-- Vertical section `{y ∈ ℝ | (x, y) ∈ A}` of a plane set `A` at coordinate `x`. -/
noncomputable def realPlaneVerticalSection (A x : V) : V :=
  {y ∈ (reals : V) ; realPlanePoint x y ∈ A}

@[simp] theorem mem_realPlaneVerticalSection {A x y : V} :
    y ∈ realPlaneVerticalSection A x ↔ y ∈ (reals : V) ∧ realPlanePoint x y ∈ A := mem_sep_iff

instance realPlaneVerticalSection.definable : ℒₛₑₜ-function₂[V] realPlaneVerticalSection := by
  have hd : ℒₛₑₜ-relation₃[V] (fun D A x ↦ ∀ y,
    y ∈ D ↔ y ∈ (reals : V) ∧ realPlanePoint x y ∈ A) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = realPlaneVerticalSection (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_realPlaneVerticalSection]

theorem realPlaneVerticalSection_subset_reals (A x : V) :
    realPlaneVerticalSection A x ⊆ (reals : V) := sep_subset

theorem mem_realPlaneVerticalSection_of_subset {A x y : V}
    (hA : A ⊆ realCoordinateSpace (2 : V)) :
    y ∈ realPlaneVerticalSection A x ↔ realPlanePoint x y ∈ A :=
  ⟨fun h ↦ (mem_realPlaneVerticalSection.mp h).2,
    fun h ↦ mem_realPlaneVerticalSection.mpr ⟨(realPlanePoint_mem_iff.mp (hA _ h)).2, h⟩⟩

@[simp] theorem realPlaneVerticalSection_empty (x : V) :
    realPlaneVerticalSection (∅ : V) x = ∅ := by
  ext y
  simp only [mem_realPlaneVerticalSection, not_mem_empty, and_false]

theorem realPlaneVerticalSection_union (A B x : V) :
    realPlaneVerticalSection (A ∪ B) x =
      realPlaneVerticalSection A x ∪ realPlaneVerticalSection B x := by
  ext y
  simp only [mem_realPlaneVerticalSection, mem_union_iff]
  tauto

theorem realPlaneVerticalSection_inter (A B x : V) :
    realPlaneVerticalSection (A ∩ B) x =
      realPlaneVerticalSection A x ∩ realPlaneVerticalSection B x := by
  ext y
  simp only [mem_realPlaneVerticalSection, mem_inter_iff]
  tauto

theorem realPlaneVerticalSection_diff (A B x : V) :
    realPlaneVerticalSection (A \ B) x =
      realPlaneVerticalSection A x \ realPlaneVerticalSection B x := by
  ext y
  simp only [mem_realPlaneVerticalSection, mem_sdiff_iff]
  tauto

theorem realPlaneVerticalSection_disjoint {A B x : V} (hAB : A ∩ B = ∅) :
    realPlaneVerticalSection A x ∩ realPlaneVerticalSection B x = ∅ := by
  rw [← realPlaneVerticalSection_inter, hAB, realPlaneVerticalSection_empty]

theorem realPlaneVerticalSection_mono {A B x : V} (hAB : A ⊆ B) :
    realPlaneVerticalSection A x ⊆ realPlaneVerticalSection B x :=
  fun _ hy ↦ mem_realPlaneVerticalSection.mpr
    ⟨(mem_realPlaneVerticalSection.mp hy).1, hAB _ (mem_realPlaneVerticalSection.mp hy).2⟩

theorem realPlaneVerticalSection_space {x : V} (hx : x ∈ (reals : V)) :
    realPlaneVerticalSection (realCoordinateSpace (2 : V)) x = reals := by
  ext y
  simp only [mem_realPlaneVerticalSection, realPlanePoint_mem_iff]
  tauto

theorem realPlaneVerticalSection_complement {x : V} (hx : x ∈ (reals : V)) (A : V) :
    realPlaneVerticalSection (realCoordinateSpace (2 : V) \ A) x =
      (reals : V) \ realPlaneVerticalSection A x := by
  rw [realPlaneVerticalSection_diff, realPlaneVerticalSection_space hx]

/-- The family of vertical sections of members of `H` at `x`. -/
noncomputable def realPlaneSectionFamily (H x : V) : V :=
  {D ∈ ℘ (reals : V) ; ∃ A ∈ H, D = realPlaneVerticalSection A x}

@[simp] theorem mem_realPlaneSectionFamily {H x D : V} :
    D ∈ realPlaneSectionFamily H x ↔ ∃ A ∈ H, D = realPlaneVerticalSection A x := by
  constructor
  · exact fun h ↦ (mem_sep_iff.mp h).2
  · rintro ⟨A, hA, rfl⟩
    exact mem_sep_iff.mpr
      ⟨mem_power_iff.mpr (realPlaneVerticalSection_subset_reals A x), A, hA, rfl⟩

instance realPlaneSectionFamily.definable : ℒₛₑₜ-function₂[V] realPlaneSectionFamily := by
  have hd : ℒₛₑₜ-relation₃[V] (fun K H x ↦ ∀ D,
    D ∈ K ↔ ∃ A ∈ H, D = realPlaneVerticalSection A x) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = realPlaneSectionFamily (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_realPlaneSectionFamily]

theorem realPlaneVerticalSection_sUnion (H x : V) :
    realPlaneVerticalSection (⋃ˢ H) x = ⋃ˢ (realPlaneSectionFamily H x) := by
  ext y
  constructor
  · intro hy
    obtain ⟨hyR, hyUnion⟩ := mem_realPlaneVerticalSection.mp hy
    obtain ⟨A, hA, hyA⟩ := mem_sUnion_iff.mp hyUnion
    exact mem_sUnion_iff.mpr ⟨realPlaneVerticalSection A x,
      mem_realPlaneSectionFamily.mpr ⟨A, hA, rfl⟩, mem_realPlaneVerticalSection.mpr ⟨hyR, hyA⟩⟩
  · intro hy
    obtain ⟨D, hD, hyD⟩ := mem_sUnion_iff.mp hy
    obtain ⟨A, hA, rfl⟩ := mem_realPlaneSectionFamily.mp hD
    obtain ⟨hyR, hyA⟩ := mem_realPlaneVerticalSection.mp hyD
    exact mem_realPlaneVerticalSection.mpr ⟨hyR, mem_sUnion_iff.mpr ⟨A, hA, hyA⟩⟩

theorem exists_realPlaneVerticalSection_familyGraph (H x : V) :
    ∃ g ∈ (℘ (reals : V)) ^ H,
      (∀ A ∈ H, g ‘ A = realPlaneVerticalSection A x) ∧
      range g = realPlaneSectionFamily H x := by
  have hDef : ℒₛₑₜ-function₁[V] (fun A ↦ realPlaneVerticalSection A x) := by zdef
  have hMap : ∀ A ∈ H, realPlaneVerticalSection A x ∈ ℘ (reals : V) :=
    fun A _ ↦ mem_power_iff.mpr (realPlaneVerticalSection_subset_reals A x)
  let g := graphOfDefinable H (℘ (reals : V)) (fun A ↦ realPlaneVerticalSection A x) hDef
  have hg : g ∈ (℘ (reals : V)) ^ H := graphOfDefinable_mem_function hDef hMap
  have hVal : ∀ A ∈ H, g ‘ A = realPlaneVerticalSection A x :=
    fun _ hA ↦ value_graphOfDefinable hDef hMap hA
  refine ⟨g, hg, hVal, ?_⟩
  ext D
  constructor
  · intro hD
    obtain ⟨A, hAD⟩ := mem_range_iff.mp hD
    have hA := (mem_of_mem_functions hg hAD).1
    exact mem_realPlaneSectionFamily.mpr
      ⟨A, hA, (value_eq_of_kpair_mem hg hAD).symm.trans (hVal A hA)⟩
  · intro hD
    obtain ⟨A, hA, rfl⟩ := mem_realPlaneSectionFamily.mp hD
    exact hVal A hA ▸ value_mem_range hg hA

theorem realPlaneSectionFamily_cardLE_omega {H : V} (hH : H ≤# (ω : V)) (x : V) :
    realPlaneSectionFamily H x ≤# (ω : V) := by
  obtain ⟨g, hg, _, hRange⟩ := exists_realPlaneVerticalSection_familyGraph H x
  exact hRange ▸ range_cardLE_omega_of_mem_function_of_cardLE_omega hg hH

theorem exists_realPlaneVerticalSection_sequence {f I Y : V} (hf : f ∈ Y ^ I) (x : V) :
    ∃ g ∈ (℘ (reals : V)) ^ I,
      (∀ i ∈ I, g ‘ i = realPlaneVerticalSection (f ‘ i) x) ∧
      realPlaneVerticalSection (⋃ˢ (range f)) x = ⋃ˢ (range g) := by
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ realPlaneVerticalSection (f ‘ i) x) := by zdef
  have hMap : ∀ i ∈ I, realPlaneVerticalSection (f ‘ i) x ∈ ℘ (reals : V) :=
    fun i _ ↦ mem_power_iff.mpr (realPlaneVerticalSection_subset_reals (f ‘ i) x)
  let g := graphOfDefinable I (℘ (reals : V)) (fun i ↦ realPlaneVerticalSection (f ‘ i) x) hDef
  have hg : g ∈ (℘ (reals : V)) ^ I := graphOfDefinable_mem_function hDef hMap
  have hVal : ∀ i ∈ I, g ‘ i = realPlaneVerticalSection (f ‘ i) x :=
    fun _ hi ↦ value_graphOfDefinable hDef hMap hi
  refine ⟨g, hg, hVal, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨hyR, hyUnion⟩ := mem_realPlaneVerticalSection.mp hy
    obtain ⟨A, hA, hyA⟩ := mem_sUnion_iff.mp hyUnion
    obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
    have hi := (mem_of_mem_functions hf hiA).1
    refine mem_sUnion_iff.mpr ⟨g ‘ i, value_mem_range hg hi, ?_⟩
    rw [hVal i hi]
    exact mem_realPlaneVerticalSection.mpr
      ⟨hyR, (value_eq_of_kpair_mem hf hiA).symm ▸ hyA⟩
  · intro hy
    obtain ⟨D, hD, hyD⟩ := mem_sUnion_iff.mp hy
    obtain ⟨i, hiD⟩ := mem_range_iff.mp hD
    have hi := (mem_of_mem_functions hg hiD).1
    have hDVal : D = realPlaneVerticalSection (f ‘ i) x :=
      (value_eq_of_kpair_mem hg hiD).symm.trans (hVal i hi)
    obtain ⟨hyR, hyA⟩ := mem_realPlaneVerticalSection.mp (hDVal ▸ hyD)
    exact mem_realPlaneVerticalSection.mpr
      ⟨hyR, mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf hi, hyA⟩⟩

@[simp] theorem mem_realPlanePoint_realHalfOpenBox {a b x y : V} :
    realPlanePoint x y ∈ realHalfOpenBox (2 : V) a b ↔
      x ∈ realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V)) ∧
      y ∈ realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V)) := by
  constructor
  · intro h
    have hValues := (mem_realHalfOpenBox.mp h).2
    exact ⟨by simpa only [realPlanePoint_value_zero] using
        hValues (0 : V) ((mem_two_iff _).mpr (Or.inl rfl)),
      by simpa only [realPlanePoint_value_one] using
        hValues (1 : V) ((mem_two_iff _).mpr (Or.inr rfl))⟩
  · intro h
    refine mem_realHalfOpenBox.mpr
      ⟨realPlanePoint_mem (mem_realHalfOpenInterval.mp h.1).1
        (mem_realHalfOpenInterval.mp h.2).1, ?_⟩
    intro i hi
    rcases (mem_two_iff i).mp hi with rfl | rfl
    · simpa only [realPlanePoint_value_zero] using h.1
    · simpa only [realPlanePoint_value_one] using h.2

theorem realPlaneVerticalSection_realHalfOpenBox_of_mem {a b x : V}
    (hx : x ∈ realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V))) :
    realPlaneVerticalSection (realHalfOpenBox (2 : V) a b) x =
      realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V)) := by
  ext y
  simp only [mem_realPlaneVerticalSection, mem_realPlanePoint_realHalfOpenBox]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨(mem_realHalfOpenInterval.mp h).1, hx, h⟩⟩

theorem realPlaneVerticalSection_realHalfOpenBox_of_not_mem {a b x : V}
    (hx : x ∉ realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V))) :
    realPlaneVerticalSection (realHalfOpenBox (2 : V) a b) x = ∅ := by
  ext y
  simp only [mem_realPlaneVerticalSection, mem_realPlanePoint_realHalfOpenBox]
  simp [hx]

theorem realPlaneVerticalSection_mem_realHalfOpenIntervals {A : V}
    (hA : A ∈ realHalfOpenBoxes (2 : V)) (x : V) :
    realPlaneVerticalSection A x ∈ (realHalfOpenIntervals : V) := by
  classical
  rcases mem_realHalfOpenBoxes.mp hA with rfl | ⟨a, ha, b, hb, rfl⟩
  · rw [realPlaneVerticalSection_empty]
    exact realHalfOpenIntervals_empty_mem
  · by_cases hx : x ∈ realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V))
    · rw [realPlaneVerticalSection_realHalfOpenBox_of_mem hx]
      exact mem_realHalfOpenIntervals.mpr ⟨a ‘ (1 : V),
        range_subset_of_mem_function ha _ (value_mem_range ha ((mem_two_iff _).mpr (Or.inr rfl))),
        b ‘ (1 : V),
        range_subset_of_mem_function hb _ (value_mem_range hb ((mem_two_iff _).mpr (Or.inr rfl))),
        rfl⟩
    · rw [realPlaneVerticalSection_realHalfOpenBox_of_not_mem hx]
      exact realHalfOpenIntervals_empty_mem

/-! ### Borel measurability of vertical sections -/

/-- Scalar half-open intervals are differences of open lower rays. -/
theorem realHalfOpenInterval_mem_borelSets {a b : V} (ha : a ∈ (reals : V)) :
    realHalfOpenInterval a b ∈ borelSets (realMetricTopologicalSpace : V) := by
  have hS : IsSigmaAlgebraOfSubsetsOn (borelSets (realMetricTopologicalSpace : V)) reals := by
    simpa only [space_realMetricTopologicalSpace] using
      borelSets_isSigmaAlgebra (realMetricTopologicalSpace : V)
  have hLo := realMetricTopologicalSpace_isTopologicalSpace.open_mem_borelSets
    (realLowerOpenRay_mem_topology (V := V) b)
  have hHi := realMetricTopologicalSpace_isTopologicalSpace.open_mem_borelSets
    (realLowerOpenRay_mem_topology (V := V) a)
  have he : realHalfOpenInterval a b =
      realLowerOpenRay b ∩ ((reals : V) \ realLowerOpenRay a) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxR, hax, hxb⟩ := mem_realHalfOpenInterval.mp hx
      exact mem_inter_iff.mpr ⟨mem_realLowerOpenRay.mpr ⟨hxR, hxb⟩,
        mem_sdiff_iff.mpr ⟨hxR, fun hh ↦
          realLT_not_reverse_realLE (mem_realLowerOpenRay.mp hh).2 hax⟩⟩
    · intro hx
      obtain ⟨hxB, hxNot⟩ := mem_inter_iff.mp hx
      obtain ⟨hxR, hxb⟩ := mem_realLowerOpenRay.mp hxB
      have hNot : ¬ realLT x a := fun hxa ↦ (mem_sdiff_iff.mp hxNot).2
        (mem_realLowerOpenRay.mpr ⟨hxR, hxa⟩)
      exact mem_realHalfOpenInterval.mpr ⟨hxR, realLE_of_not_reverse_realLT ha hxR hNot, hxb⟩
  rw [he]
  exact hS.1.inter_mem _ hLo _ (hS.1.compl_mem _ hHi)

theorem realHalfOpenIntervals_subset_borelSets :
    (realHalfOpenIntervals : V) ⊆ borelSets (realMetricTopologicalSpace : V) := by
  intro I hI
  obtain ⟨a, ha, b, _, rfl⟩ := mem_realHalfOpenIntervals.mp hI
  exact realHalfOpenInterval_mem_borelSets ha

/-- Plane sets whose section at a fixed coordinate belongs to a scalar σ-algebra form
a σ-algebra. -/
theorem realPlane_sectionSigmaAlgebra {S x : V}
    (hS : IsSigmaAlgebraOfSubsetsOn S (reals : V)) (hx : x ∈ (reals : V)) :
    IsSigmaAlgebraOfSubsetsOn
      {A ∈ ℘ (realCoordinateSpace (2 : V)) ; realPlaneVerticalSection A x ∈ S}
      (realCoordinateSpace (2 : V)) := by
  let D : V := {A ∈ ℘ (realCoordinateSpace (2 : V)) ; realPlaneVerticalSection A x ∈ S}
  have hD (A : V) : A ∈ D ↔ A ⊆ realCoordinateSpace (2 : V) ∧
      realPlaneVerticalSection A x ∈ S := by simp only [D, mem_sep_iff, mem_power_iff]
  change IsSigmaAlgebraOfSubsetsOn D (realCoordinateSpace (2 : V))
  refine ⟨⟨fun A hA ↦ ((hD A).mp hA).1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply (hD ∅).mpr
    exact ⟨empty_subset _, (realPlaneVerticalSection_empty x).symm ▸ hS.1.empty_mem⟩
  · apply (hD _).mpr
    exact ⟨subset_refl _, (realPlaneVerticalSection_space hx).symm ▸ hS.1.space_mem⟩
  · intro A hA B hB
    obtain ⟨hAX, hAS⟩ := (hD A).mp hA
    obtain ⟨hBX, hBS⟩ := (hD B).mp hB
    apply (hD _).mpr
    refine ⟨fun y hy ↦ (mem_union_iff.mp hy).elim (hAX y) (hBX y), ?_⟩
    rw [realPlaneVerticalSection_union]
    exact hS.1.union_mem _ hAS _ hBS
  · intro A hA B hB
    obtain ⟨hAX, hAS⟩ := (hD A).mp hA
    obtain ⟨_, hBS⟩ := (hD B).mp hB
    apply (hD _).mpr
    refine ⟨fun y hy ↦ hAX y (mem_inter_iff.mp hy).1, ?_⟩
    rw [realPlaneVerticalSection_inter]
    exact hS.1.inter_mem _ hAS _ hBS
  · intro A hA
    obtain ⟨_, hAS⟩ := (hD A).mp hA
    apply (hD _).mpr
    refine ⟨fun y hy ↦ (mem_sdiff_iff.mp hy).1, ?_⟩
    rw [realPlaneVerticalSection_complement hx]
    exact hS.1.compl_mem _ hAS
  · intro H hHD hCount
    apply (hD _).mpr
    refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨A, hA, hyA⟩ := mem_sUnion_iff.mp hy
      exact ((hD A).mp (hHD A hA)).1 y hyA
    · rw [realPlaneVerticalSection_sUnion]
      apply hS.2 _ ?_ (realPlaneSectionFamily_cardLE_omega hCount x)
      intro C hC
      obtain ⟨A, hA, rfl⟩ := mem_realPlaneSectionFamily.mp hC
      exact ((hD A).mp (hHD A hA)).2

theorem realPlaneVerticalSection_mem_of_generatedSigma {S A x : V}
    (hS : IsSigmaAlgebraOfSubsetsOn S (reals : V))
    (hIntervals : (realHalfOpenIntervals : V) ⊆ S) (hx : x ∈ (reals : V))
    (hA : A ∈ generatedSigmaAlgebra (realHalfOpenBoxes (2 : V)) (realCoordinateSpace (2 : V))) :
    realPlaneVerticalSection A x ∈ S := by
  have hInside := generatedSigmaAlgebra_least (realPlane_sectionSigmaAlgebra hS hx) (by
    intro C hC
    exact mem_sep_iff.mpr ⟨mem_power_iff.mpr ((realHalfOpenBoxes_isSemiring
      (ω_succ_closed one_mem_ω)).1 C hC),
      hIntervals _ (realPlaneVerticalSection_mem_realHalfOpenIntervals hC x)⟩)
  exact (mem_sep_iff.mp (hInside A hA)).2

/-- Every vertical section of a Borel plane set is a scalar Borel set. -/
theorem realPlaneVerticalSection_mem_borelSets {A x : V}
    (hA : A ∈ borelSets (topologicalPower (realMetricTopologicalSpace : V) (2 : V)))
    (hx : x ∈ (reals : V)) :
    realPlaneVerticalSection A x ∈ borelSets (realMetricTopologicalSpace : V) := by
  have hS : IsSigmaAlgebraOfSubsetsOn (borelSets (realMetricTopologicalSpace : V)) reals := by
    simpa only [space_realMetricTopologicalSpace] using
      borelSets_isSigmaAlgebra (realMetricTopologicalSpace : V)
  apply realPlaneVerticalSection_mem_of_generatedSigma hS realHalfOpenIntervals_subset_borelSets hx
  have hTwo : (2 : V) ∈ (ω : V) := ω_succ_closed one_mem_ω
  simpa only [realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hTwo] using hA

theorem IsOuterMeasureOn.realPlane_borelSection_measurable {ν A x : V}
    (hν : IsOuterMeasureOn ν (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable ν reals I)
    (hA : A ∈ borelSets (topologicalPower (realMetricTopologicalSpace : V) (2 : V)))
    (hx : x ∈ (reals : V)) :
    IsOuterMeasureMeasurable ν reals (realPlaneVerticalSection A x) := by
  apply mem_outerMeasureMeasurableSets.mp
  apply realPlaneVerticalSection_mem_of_generatedSigma hν.measurableSets_isSigmaAlgebra
    (fun I hI ↦ mem_outerMeasureMeasurableSets.mpr (hIntervals I hI)) hx
  have hTwo : (2 : V) ∈ (ω : V) := ω_succ_closed one_mem_ω
  simpa only [realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets hTwo] using hA

/-! ### Canonical endpoint extraction and bounded box sequences -/

/-- Canonical endpoint-pair relation for plane boxes, using `(0, 0)` for the empty box. -/
def IsRealPlaneBoxEndpointPair (C v : V) : Prop :=
  (C = ∅ ∧ v = ⟨realPlanePoint realZero realZero, realPlanePoint realZero realZero⟩ₖ) ∨
    ∃ a ∈ realCoordinateSpace (2 : V), ∃ b ∈ realCoordinateSpace (2 : V),
      C ≠ ∅ ∧ C = realHalfOpenBox (2 : V) a b ∧ v = ⟨a, b⟩ₖ

instance IsRealPlaneBoxEndpointPair.definable :
    ℒₛₑₜ-relation[V] IsRealPlaneBoxEndpointPair := by
  unfold IsRealPlaneBoxEndpointPair realZero; zdef

theorem IsRealPlaneBoxEndpointPair.mem_product {C v : V}
    (h : IsRealPlaneBoxEndpointPair C v) :
    v ∈ realCoordinateSpace (2 : V) ×ˢ realCoordinateSpace (2 : V) := by
  rcases h with ⟨_, rfl⟩ | ⟨a, ha, b, hb, _, _, rfl⟩
  · exact kpair_mem_iff.mpr ⟨realPlanePoint_mem realZero_mem_reals realZero_mem_reals,
      realPlanePoint_mem realZero_mem_reals realZero_mem_reals⟩
  · exact kpair_mem_iff.mpr ⟨ha, hb⟩

theorem IsRealPlaneBoxEndpointPair.box_eq {C v : V}
    (h : IsRealPlaneBoxEndpointPair C v) :
    C = realHalfOpenBox (2 : V) (kpair.π₁ v) (kpair.π₂ v) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨a, _, b, _, _, hBox, rfl⟩
  · simp only [kpair.π₁_kpair, kpair.π₂_kpair]
    symm
    apply realHalfOpenBox_eq_empty_of_bad_coordinate (i := (0 : V))
      ((mem_two_iff _).mpr (Or.inl rfl))
    intro hlt
    exact realLT_not_reverse_realLE hlt (realLE_refl hlt.1)
  · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hBox

theorem exists_unique_realPlaneBoxEndpointPair {C : V}
    (hC : C ∈ realHalfOpenBoxes (2 : V)) :
    ∃! v, IsRealPlaneBoxEndpointPair C v := by
  classical
  by_cases hEmpty : C = ∅
  · refine ⟨⟨realPlanePoint realZero realZero, realPlanePoint realZero realZero⟩ₖ,
      Or.inl ⟨hEmpty, rfl⟩, ?_⟩
    intro v hv
    rcases hv with ⟨_, hv⟩ | ⟨_, _, _, _, hNe, _, _⟩
    · exact hv
    · exact False.elim (hNe hEmpty)
  · obtain ⟨a, ha, b, hb, hBox⟩ := (mem_realHalfOpenBoxes.mp hC).resolve_left hEmpty
    refine ⟨⟨a, b⟩ₖ, Or.inr ⟨a, ha, b, hb, hEmpty, hBox, rfl⟩, ?_⟩
    intro v hv
    rcases hv with ⟨hE, _⟩ | ⟨c, hc, d, hd, _, hOther, hv⟩
    · exact False.elim (hEmpty hE)
    · have hNeBox : realHalfOpenBox (2 : V) a b ≠ ∅ :=
        fun he ↦ hEmpty (hBox.trans he)
      obtain ⟨hac, hbd⟩ := realHalfOpenBox_endpoints_unique ha hb hc hd hNeBox
        (hBox.symm.trans hOther)
      simpa only [← hac, ← hbd] using hv

/-- Every internal family of plane boxes admits canonical endpoint families without choice. -/
theorem exists_realPlaneBoxCanonicalEndpointSequences {I f : V}
    (hf : f ∈ (realHalfOpenBoxes (2 : V)) ^ I) :
    ∃ a ∈ (realCoordinateSpace (2 : V)) ^ I,
      ∃ b ∈ (realCoordinateSpace (2 : V)) ^ I,
        (∀ i ∈ I, f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)) ∧
        (∀ i ∈ I, IsRealPlaneBoxEndpointPair (f ‘ i) ⟨a ‘ i, b ‘ i⟩ₖ) := by
  let Y := realCoordinateSpace (2 : V) ×ˢ realCoordinateSpace (2 : V)
  let e := {q ∈ I ×ˢ Y ;
    IsRealPlaneBoxEndpointPair (f ‘ (kpair.π₁ q)) (kpair.π₂ q)}
  have he : e ∈ Y ^ I := by
    apply mem_function.intro sep_subset
    intro i hi
    obtain ⟨v, hv, hUnique⟩ := exists_unique_realPlaneBoxEndpointPair
      (range_subset_of_mem_function hf _ (value_mem_range hf hi))
    refine ⟨v, ?_, ?_⟩
    · exact mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hi, hv.mem_product⟩,
        by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hv⟩
    · intro w hw
      apply hUnique w
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hw).2
  have hPairs : ∀ i ∈ I, IsRealPlaneBoxEndpointPair (f ‘ i) (e ‘ i) := by
    intro i hi
    obtain ⟨v, _, hiv⟩ := exists_of_mem_function he i hi
    have hv : IsRealPlaneBoxEndpointPair (f ‘ i) v := by
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hiv).2
    simpa only [value_eq_of_kpair_mem he hiv] using hv
  have hLower : ∀ i ∈ I, kpair.π₁ (e ‘ i) ∈ realCoordinateSpace (2 : V) := by
    intro i hi
    obtain ⟨a, ha, _, _, hPair⟩ := mem_prod_iff.mp (hPairs i hi).mem_product
    simpa only [hPair, kpair.π₁_kpair] using ha
  have hUpper : ∀ i ∈ I, kpair.π₂ (e ‘ i) ∈ realCoordinateSpace (2 : V) := by
    intro i hi
    obtain ⟨_, _, b, hb, hPair⟩ := mem_prod_iff.mp (hPairs i hi).mem_product
    simpa only [hPair, kpair.π₂_kpair] using hb
  have hADef : ℒₛₑₜ-function₁[V] (fun i ↦ kpair.π₁ (e ‘ i)) := by zdef
  have hBDef : ℒₛₑₜ-function₁[V] (fun i ↦ kpair.π₂ (e ‘ i)) := by zdef
  let a := graphOfDefinable I (realCoordinateSpace (2 : V)) (fun i ↦ kpair.π₁ (e ‘ i)) hADef
  let b := graphOfDefinable I (realCoordinateSpace (2 : V)) (fun i ↦ kpair.π₂ (e ‘ i)) hBDef
  have ha : a ∈ realCoordinateSpace (2 : V) ^ I := graphOfDefinable_mem_function hADef hLower
  have hb : b ∈ realCoordinateSpace (2 : V) ^ I := graphOfDefinable_mem_function hBDef hUpper
  have hAVal i hi : a ‘ i = kpair.π₁ (e ‘ i) := value_graphOfDefinable hADef hLower hi
  have hBVal i hi : b ‘ i = kpair.π₂ (e ‘ i) := value_graphOfDefinable hBDef hUpper hi
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · intro i hi
    rw [hAVal i hi, hBVal i hi]
    exact (hPairs i hi).box_eq
  · intro i hi
    rw [hAVal i hi, hBVal i hi]
    obtain ⟨_, _, _, _, hPair⟩ := mem_prod_iff.mp (hPairs i hi).mem_product
    simpa only [hPair, kpair.π₁_kpair, kpair.π₂_kpair] using hPairs i hi

theorem exists_realPlaneBoxEndpointSequences {I f : V}
    (hf : f ∈ (realHalfOpenBoxes (2 : V)) ^ I) :
    ∃ a ∈ (realCoordinateSpace (2 : V)) ^ I,
      ∃ b ∈ (realCoordinateSpace (2 : V)) ^ I,
        ∀ i ∈ I, f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) := by
  obtain ⟨a, ha, b, hb, hBoxes, _⟩ := exists_realPlaneBoxCanonicalEndpointSequences hf
  exact ⟨a, ha, b, hb, hBoxes⟩

theorem realPlaneBox_scalar_intervals_subset_of_nonempty {a b l u : V}
    (hNonempty : IsNonempty (realHalfOpenBox (2 : V) a b))
    (hSubset : realHalfOpenBox (2 : V) a b ⊆ realHalfOpenBox (2 : V) l u) :
    realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V)) ⊆
      realHalfOpenInterval (l ‘ (0 : V)) (u ‘ (0 : V)) ∧
    realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V)) ⊆
      realHalfOpenInterval (l ‘ (1 : V)) (u ‘ (1 : V)) := by
  obtain ⟨z, hz⟩ := hNonempty
  have hZero : z ‘ (0 : V) ∈ realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V)) :=
    (mem_realHalfOpenBox.mp hz).2 (0 : V) ((mem_two_iff _).mpr (Or.inl rfl))
  have hOne : z ‘ (1 : V) ∈ realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V)) :=
    (mem_realHalfOpenBox.mp hz).2 (1 : V) ((mem_two_iff _).mpr (Or.inr rfl))
  constructor
  · intro x hx
    exact (mem_realPlanePoint_realHalfOpenBox.mp
      (hSubset _ (mem_realPlanePoint_realHalfOpenBox.mpr ⟨hx, hOne⟩))).1
  · intro y hy
    exact (mem_realPlanePoint_realHalfOpenBox.mp
      (hSubset _ (mem_realPlanePoint_realHalfOpenBox.mpr ⟨hZero, hy⟩))).2

theorem IsRealPlaneBoxEndpointPair.scalar_intervals_subset {C v l u : V}
    (hPair : IsRealPlaneBoxEndpointPair C v)
    (hSubset : C ⊆ realHalfOpenBox (2 : V) l u) :
    realHalfOpenInterval ((kpair.π₁ v) ‘ (0 : V)) ((kpair.π₂ v) ‘ (0 : V)) ⊆
      realHalfOpenInterval (l ‘ (0 : V)) (u ‘ (0 : V)) ∧
    realHalfOpenInterval ((kpair.π₁ v) ‘ (1 : V)) ((kpair.π₂ v) ‘ (1 : V)) ⊆
      realHalfOpenInterval (l ‘ (1 : V)) (u ‘ (1 : V)) := by
  rcases hPair with ⟨_, rfl⟩ | ⟨a, _, b, _, hNe, hBox, rfl⟩
  · simp only [kpair.π₁_kpair, kpair.π₂_kpair,
      realPlanePoint_value_zero, realPlanePoint_value_one]
    have hEmpty : realHalfOpenInterval (realZero : V) realZero = ∅ :=
      realHalfOpenInterval_eq_empty_of_not_lt
        (fun hlt ↦ realLT_not_reverse_realLE hlt (realLE_refl realZero_mem_reals))
    rw [hEmpty]
    exact ⟨empty_subset _, empty_subset _⟩
  · simp only [kpair.π₁_kpair, kpair.π₂_kpair]
    exact realPlaneBox_scalar_intervals_subset_of_nonempty
      (hBox ▸ ne_empty_iff_isNonempty.mp hNe) (by rwa [← hBox])

theorem exists_realPlaneBoxEndpointSequences_bounded {I f l u : V}
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ I)
    (hSubset : ∀ i ∈ I, f ‘ i ⊆ realHalfOpenBox (2 : V) l u) :
    ∃ a ∈ realCoordinateSpace (2 : V) ^ I,
      ∃ b ∈ realCoordinateSpace (2 : V) ^ I,
        (∀ i ∈ I, f ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)) ∧
        (∀ i ∈ I, realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆
          realHalfOpenInterval (l ‘ (0 : V)) (u ‘ (0 : V))) ∧
        (∀ i ∈ I, realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) ⊆
          realHalfOpenInterval (l ‘ (1 : V)) (u ‘ (1 : V))) := by
  obtain ⟨a, ha, b, hb, hBoxes, hPairs⟩ := exists_realPlaneBoxCanonicalEndpointSequences hf
  refine ⟨a, ha, b, hb, hBoxes, ?_, ?_⟩
  · intro i hi
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
      ((hPairs i hi).scalar_intervals_subset (hSubset i hi)).1
  · intro i hi
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
      ((hPairs i hi).scalar_intervals_subset (hSubset i hi)).2

theorem exists_realPlaneBoxSequence_intersection {I f Q : V}
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ I)
    (hQ : Q ∈ realHalfOpenBoxes (2 : V)) :
    ∃ g ∈ realHalfOpenBoxes (2 : V) ^ I,
      (∀ i ∈ I, g ‘ i = (f ‘ i) ∩ Q) ∧
      ⋃ˢ range g = (⋃ˢ range f) ∩ Q ∧ (∀ i ∈ I, g ‘ i ⊆ Q) := by
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ (f ‘ i) ∩ Q) := by zdef
  have hMap : ∀ i ∈ I, (f ‘ i) ∩ Q ∈ realHalfOpenBoxes (2 : V) := fun i hi ↦
    realHalfOpenBoxes_inter_mem (range_subset_of_mem_function hf _ (value_mem_range hf hi)) hQ
  let g := graphOfDefinable I (realHalfOpenBoxes (2 : V)) (fun i ↦ (f ‘ i) ∩ Q) hDef
  have hg : g ∈ realHalfOpenBoxes (2 : V) ^ I := graphOfDefinable_mem_function hDef hMap
  have hVal i hi : g ‘ i = (f ‘ i) ∩ Q := value_graphOfDefinable hDef hMap hi
  refine ⟨g, hg, hVal, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
      have hi := (mem_of_mem_functions hg hiA).1
      have hxG : x ∈ g ‘ i := (value_eq_of_kpair_mem hg hiA).symm ▸ hxA
      rw [hVal i hi] at hxG
      exact mem_inter_iff.mpr ⟨mem_sUnion_iff.mpr
        ⟨f ‘ i, value_mem_range hf hi, (mem_inter_iff.mp hxG).1⟩,
        (mem_inter_iff.mp hxG).2⟩
    · intro hx
      obtain ⟨hxF, hxQ⟩ := mem_inter_iff.mp hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxF
      obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
      have hi := (mem_of_mem_functions hf hiA).1
      have hxFi : x ∈ f ‘ i := (value_eq_of_kpair_mem hf hiA).symm ▸ hxA
      refine mem_sUnion_iff.mpr ⟨g ‘ i, value_mem_range hg hi, ?_⟩
      rw [hVal i hi]
      exact mem_inter_iff.mpr ⟨hxFi, hxQ⟩
  · intro i hi x hx
    rw [hVal i hi] at hx
    exact (mem_inter_iff.mp hx).2

theorem realPlaneBoxSequence_intersection_disjoint {I f g Q : V}
    (hVal : ∀ i ∈ I, g ‘ i = (f ‘ i) ∩ Q)
    (hDisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅ := by
  intro i hi j hj hij
  ext x
  constructor
  · intro hx
    obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
    rw [hVal i hi] at hxi
    rw [hVal j hj] at hxj
    have hxSource : x ∈ (f ‘ i) ∩ (f ‘ j) :=
      mem_inter_iff.mpr ⟨(mem_inter_iff.mp hxi).1, (mem_inter_iff.mp hxj).1⟩
    rw [hDisjoint i hi j hj hij] at hxSource
    exact False.elim (not_mem_empty hxSource)
  · intro hx
    exact False.elim (not_mem_empty hx)

theorem exists_realPlaneBoundedBoxSequences {I f l u : V}
    (hf : f ∈ realHalfOpenBoxes (2 : V) ^ I)
    (hl : l ∈ realCoordinateSpace (2 : V)) (hu : u ∈ realCoordinateSpace (2 : V))
    (hDisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    ∃ g ∈ realHalfOpenBoxes (2 : V) ^ I,
      ∃ a ∈ realCoordinateSpace (2 : V) ^ I,
        ∃ b ∈ realCoordinateSpace (2 : V) ^ I,
          (∀ i ∈ I, g ‘ i = (f ‘ i) ∩ realHalfOpenBox (2 : V) l u) ∧
          ⋃ˢ range g = (⋃ˢ range f) ∩ realHalfOpenBox (2 : V) l u ∧
          (∀ i ∈ I, g ‘ i ⊆ realHalfOpenBox (2 : V) l u) ∧
          (∀ i ∈ I, g ‘ i = realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)) ∧
          (∀ i ∈ I, realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆
            realHalfOpenInterval (l ‘ (0 : V)) (u ‘ (0 : V))) ∧
          (∀ i ∈ I, realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) ⊆
            realHalfOpenInterval (l ‘ (1 : V)) (u ‘ (1 : V))) ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅) := by
  obtain ⟨g, hg, hVal, hUnion, hWithin⟩ := exists_realPlaneBoxSequence_intersection hf
    (mem_realHalfOpenBoxes.mpr (Or.inr ⟨l, hl, u, hu, rfl⟩))
  obtain ⟨a, ha, b, hb, hBoxes, hBases, hVerticals⟩ :=
    exists_realPlaneBoxEndpointSequences_bounded hg hWithin
  exact ⟨g, hg, a, ha, b, hb, hVal, hUnion, hWithin, hBoxes, hBases, hVerticals,
    realPlaneBoxSequence_intersection_disjoint hVal hDisjoint⟩

/-! ### Section mass functions, superlevel coordinates, and null sections -/

/-- The internal function assigning outer length to each vertical section of `A`. -/
noncomputable def realPlaneSectionMassFunction (ν A : V) : V :=
  {p ∈ (reals : V) ×ˢ (extendedNonnegativeReals : V) ;
    kpair.π₂ p = ν ‘ (realPlaneVerticalSection A (kpair.π₁ p))}

instance realPlaneSectionMassFunction.definable :
    ℒₛₑₜ-function₂[V] realPlaneSectionMassFunction := by
  have hd : ℒₛₑₜ-relation₃[V] (fun f ν A ↦ ∀ p,
    p ∈ f ↔ p ∈ (reals : V) ×ˢ (extendedNonnegativeReals : V) ∧
      kpair.π₂ p = ν ‘ (realPlaneVerticalSection A (kpair.π₁ p))) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = realPlaneSectionMassFunction (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, realPlaneSectionMassFunction, mem_sep_iff]

theorem realPlaneSectionMassFunction_mem {ν : V}
    (hν : IsOuterMeasureOn ν (reals : V)) (A : V) :
    realPlaneSectionMassFunction ν A ∈ (extendedNonnegativeReals : V) ^ (reals : V) := by
  apply mem_function.intro sep_subset
  intro x hx
  refine ⟨ν ‘ (realPlaneVerticalSection A x), ?_, ?_⟩
  · exact mem_sep_iff.mpr ⟨kpair_mem_iff.mpr
      ⟨hx, hν.value_mem (realPlaneVerticalSection_subset_reals A x)⟩, by simp⟩
  · intro y hy
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hy).2

theorem realPlaneSectionMassFunction_value {ν A x : V}
    (hν : IsOuterMeasureOn ν (reals : V)) (hx : x ∈ (reals : V)) :
    (realPlaneSectionMassFunction ν A) ‘ x = ν ‘ (realPlaneVerticalSection A x) := by
  apply value_eq_of_kpair_mem (realPlaneSectionMassFunction_mem hν A)
  exact mem_sep_iff.mpr ⟨kpair_mem_iff.mpr
    ⟨hx, hν.value_mem (realPlaneVerticalSection_subset_reals A x)⟩, by simp⟩

/-- Coordinates `x ∈ ℝ` where the vertical section has nonzero outer length. -/
noncomputable def realPlanePositiveSectionCoordinates (ν A : V) : V :=
  {x ∈ (reals : V) ; ν ‘ (realPlaneVerticalSection A x) ≠ realZero}

/-- Coordinates `x ∈ ℝ` where the vertical section has outer length at least `r`. -/
noncomputable def realPlaneSectionLevelCoordinates (ν A r : V) : V :=
  {x ∈ (reals : V) ; extendedNonnegativeRealLE r (ν ‘ (realPlaneVerticalSection A x))}

@[simp] theorem mem_realPlanePositiveSectionCoordinates {ν A x : V} :
    x ∈ realPlanePositiveSectionCoordinates ν A ↔
      x ∈ (reals : V) ∧ ν ‘ (realPlaneVerticalSection A x) ≠ realZero := mem_sep_iff

@[simp] theorem mem_realPlaneSectionLevelCoordinates {ν A r x : V} :
    x ∈ realPlaneSectionLevelCoordinates ν A r ↔
      x ∈ (reals : V) ∧
      extendedNonnegativeRealLE r (ν ‘ (realPlaneVerticalSection A x)) := mem_sep_iff

instance realPlanePositiveSectionCoordinates.definable :
    ℒₛₑₜ-function₂[V] realPlanePositiveSectionCoordinates := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H ν A ↦ ∀ x,
    x ∈ H ↔ x ∈ (reals : V) ∧ ν ‘ (realPlaneVerticalSection A x) ≠ realZero) := by
    unfold realZero; zdef
  apply hd.of_iff
  intro v
  change v 0 = realPlanePositiveSectionCoordinates (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_realPlanePositiveSectionCoordinates]

instance realPlaneSectionLevelCoordinates.definable :
    ℒₛₑₜ-function₃[V] realPlaneSectionLevelCoordinates := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H ν A r ↦ ∀ x,
    x ∈ H ↔ x ∈ (reals : V) ∧
      extendedNonnegativeRealLE r (ν ‘ (realPlaneVerticalSection A x))) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = realPlaneSectionLevelCoordinates (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_realPlaneSectionLevelCoordinates]

theorem realPlanePositiveSectionCoordinates_eq_positiveValueSet {ν : V}
    (hν : IsOuterMeasureOn ν (reals : V)) (A : V) :
    realPlanePositiveSectionCoordinates ν A =
      extendedPositiveValueSet (realPlaneSectionMassFunction ν A) reals := by
  classical
  ext x
  by_cases hx : x ∈ (reals : V)
  · simp only [mem_realPlanePositiveSectionCoordinates, mem_extendedPositiveValueSet,
      hx, true_and, realPlaneSectionMassFunction_value hν hx]
  · simp only [mem_realPlanePositiveSectionCoordinates, mem_extendedPositiveValueSet, hx, false_and]

theorem realPlaneSectionLevelCoordinates_eq_valueLevelSet {ν : V}
    (hν : IsOuterMeasureOn ν (reals : V)) (A r : V) :
    realPlaneSectionLevelCoordinates ν A r =
      extendedValueLevelSet (realPlaneSectionMassFunction ν A) reals r := by
  classical
  ext x
  by_cases hx : x ∈ (reals : V)
  · simp only [mem_realPlaneSectionLevelCoordinates, mem_extendedValueLevelSet,
      hx, true_and, realPlaneSectionMassFunction_value hν hx]
  · simp only [mem_realPlaneSectionLevelCoordinates, mem_extendedValueLevelSet, hx, false_and]

/-- Almost-everywhere-null sections are equivalent to nullity of every positive level set. -/
theorem realPlane_positiveSections_null_iff_levels_null {μ ν A : V}
    (hμ : IsOuterMeasureOn μ (reals : V)) (hν : IsOuterMeasureOn ν (reals : V)) :
    μ ‘ (realPlanePositiveSectionCoordinates ν A) = realZero ↔
      ∀ r, realLT realZero r → μ ‘ (realPlaneSectionLevelCoordinates ν A r) = realZero := by
  simpa only [← realPlanePositiveSectionCoordinates_eq_positiveValueSet hν,
    ← realPlaneSectionLevelCoordinates_eq_valueLevelSet hν] using
      hμ.positiveValueSet_null_iff_levels_null (realPlaneSectionMassFunction_mem hν A)

theorem realPlanePositiveSectionCoordinates_mono {ν A B : V}
    (hν : IsOuterMeasureOn ν (reals : V)) (hAB : A ⊆ B) :
    realPlanePositiveSectionCoordinates ν A ⊆ realPlanePositiveSectionCoordinates ν B := by
  intro x hx
  obtain ⟨hxR, hxNe⟩ := mem_realPlanePositiveSectionCoordinates.mp hx
  refine mem_realPlanePositiveSectionCoordinates.mpr ⟨hxR, ?_⟩
  intro hNull
  exact hxNe (hν.value_zero_of_subset_null (realPlaneVerticalSection_subset_reals B x)
    (realPlaneVerticalSection_mono hAB) hNull)

theorem exists_realPlanePositiveSectionCoordinates_countable_union {ν H : V}
    (hν : IsOuterMeasureOn ν (reals : V)) (hCount : H ≤# (ω : V)) :
    ∃ g ∈ (℘ (reals : V)) ^ H,
      (∀ A ∈ H, g ‘ A = realPlanePositiveSectionCoordinates ν A) ∧
      realPlanePositiveSectionCoordinates ν (⋃ˢ H) = ⋃ˢ range g := by
  classical
  have hDef : ℒₛₑₜ-function₁[V] (realPlanePositiveSectionCoordinates ν) := by zdef
  have hMap : ∀ A ∈ H, realPlanePositiveSectionCoordinates ν A ∈ ℘ (reals : V) :=
    fun _ _ ↦ mem_power_iff.mpr sep_subset
  let g := graphOfDefinable H (℘ (reals : V)) (realPlanePositiveSectionCoordinates ν) hDef
  have hg : g ∈ (℘ (reals : V)) ^ H := graphOfDefinable_mem_function hDef hMap
  have hVal : ∀ A ∈ H, g ‘ A = realPlanePositiveSectionCoordinates ν A :=
    fun _ hA ↦ value_graphOfDefinable hDef hMap hA
  refine ⟨g, hg, hVal, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxR, hxNe⟩ := mem_realPlanePositiveSectionCoordinates.mp hx
    by_contra hxNot
    have hPieces : ∀ A ∈ H, ν ‘ (realPlaneVerticalSection A x) = realZero := by
      intro A hA
      by_contra hNe
      apply hxNot
      refine mem_sUnion_iff.mpr ⟨g ‘ A, value_mem_range hg hA, ?_⟩
      rw [hVal A hA]
      exact mem_realPlanePositiveSectionCoordinates.mpr ⟨hxR, hNe⟩
    apply hxNe
    rw [realPlaneVerticalSection_sUnion]
    apply hν.null_countable_sUnion
      (fun D hD ↦ by
        obtain ⟨A, _, rfl⟩ := mem_realPlaneSectionFamily.mp hD
        exact mem_power_iff.mpr (realPlaneVerticalSection_subset_reals A x))
      (realPlaneSectionFamily_cardLE_omega hCount x)
    intro D hD
    obtain ⟨A, hA, rfl⟩ := mem_realPlaneSectionFamily.mp hD
    exact hPieces A hA
  · intro hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨A, hAD⟩ := mem_range_iff.mp hD
    have hA := (mem_of_mem_functions hg hAD).1
    rw [← value_eq_of_kpair_mem hg hAD, hVal A hA] at hxD
    exact realPlanePositiveSectionCoordinates_mono hν (subset_sUnion_of_mem hA) x hxD

theorem realPlane_countable_union_null_sections {μ ν H : V}
    (hμ : IsOuterMeasureOn μ (reals : V)) (hν : IsOuterMeasureOn ν (reals : V))
    (hCount : H ≤# (ω : V))
    (hNull : ∀ A ∈ H, μ ‘ (realPlanePositiveSectionCoordinates ν A) = realZero) :
    μ ‘ (realPlanePositiveSectionCoordinates ν (⋃ˢ H)) = realZero := by
  obtain ⟨g, hg, hVal, hUnion⟩ :=
    exists_realPlanePositiveSectionCoordinates_countable_union hν hCount
  rw [hUnion]
  apply hμ.null_countable_sUnion (range_subset_of_mem_function hg)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hg hCount)
  intro D hD
  obtain ⟨A, hAD⟩ := mem_range_iff.mp hD
  have hA := (mem_of_mem_functions hg hAD).1
  rw [← value_eq_of_kpair_mem hg hAD, hVal A hA]
  exact hNull A hA

/-! ### Increasing-union level bounds and conditional completion transfer -/

theorem realPlaneSectionLevelCoordinates_mono {μ A B r : V}
    (hμ : IsOuterMeasureOn μ (reals : V)) (hAB : A ⊆ B) :
    realPlaneSectionLevelCoordinates μ A r ⊆ realPlaneSectionLevelCoordinates μ B r := by
  intro x hx
  obtain ⟨hxR, hxLevel⟩ := mem_realPlaneSectionLevelCoordinates.mp hx
  exact mem_realPlaneSectionLevelCoordinates.mpr ⟨hxR,
    extendedNonnegativeRealLE_trans hxLevel (hμ.2.2.1
      _ (realPlaneVerticalSection_subset_reals A x)
      _ (realPlaneVerticalSection_subset_reals B x) (realPlaneVerticalSection_mono hAB))⟩

theorem exists_realPlane_section_level_stage_of_lt {μ f q r x : V}
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hf : f ∈ (℘ (realCoordinateSpace (2 : V))) ^ (ω : V))
    (hSections : ∀ n ∈ (ω : V), ∀ y ∈ (reals : V),
      IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection (f ‘ n) y))
    (hIncreasing : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → f ‘ n ⊆ f ‘ m)
    (hq : realLE realZero q) (hqr : realLT q r)
    (hx : x ∈ realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r) :
    ∃ n ∈ (ω : V), x ∈ realPlaneSectionLevelCoordinates μ (f ‘ n) q := by
  classical
  obtain ⟨hxR, hxLevel⟩ := mem_realPlaneSectionLevelCoordinates.mp hx
  obtain ⟨g, hg, hValue, hUnion⟩ := exists_realPlaneVerticalSection_sequence hf x
  have hGM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable μ reals (g ‘ n) := by
    intro n hn
    rw [hValue n hn]
    exact hSections n hn x hxR
  have hGI : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → g ‘ n ⊆ g ‘ m := by
    intro n hn m hm hnm
    rw [hValue n hn, hValue m hm]
    exact realPlaneVerticalSection_mono (hIncreasing n hn m hm hnm)
  have hqE : q ∈ (extendedNonnegativeReals : V) :=
    mem_extendedNonnegativeReals.mpr (Or.inr hq)
  by_contra hNot
  have hUpper : ∀ n ∈ (ω : V), extendedNonnegativeRealLE (μ ‘ (g ‘ n)) q := by
    intro n hn
    apply extendedNonnegativeRealLE_of_not_reverse (hμ.value_mem (hGM n hn).1) hqE
    intro hLevel
    apply hNot
    refine ⟨n, hn, mem_realPlaneSectionLevelCoordinates.mpr ⟨hxR, ?_⟩⟩
    simpa only [hValue n hn] using hLevel
  have hUnionBound := hμ.increasingUnion_le_of_upper_bound hg hGM hGI hqE hUpper
  rw [← hUnion] at hUnionBound
  exact realLT_not_reverse_realLE hqr
    ((extendedNonnegativeRealLE_trans hxLevel hUnionBound).to_realLE hq.2.1)

theorem exists_realPlane_increasing_section_levels {μ f q r : V}
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hf : f ∈ (℘ (realCoordinateSpace (2 : V))) ^ (ω : V))
    (hSections : ∀ n ∈ (ω : V), ∀ x ∈ (reals : V),
      IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection (f ‘ n) x))
    (hIncreasing : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → f ‘ n ⊆ f ‘ m)
    (hq : realLE realZero q) (hqr : realLT q r) :
    ∃ g ∈ (℘ (reals : V)) ^ (ω : V),
      (∀ n ∈ (ω : V), g ‘ n = realPlaneSectionLevelCoordinates μ (f ‘ n) q) ∧
      (∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → g ‘ n ⊆ g ‘ m) ∧
      realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r ⊆ ⋃ˢ range g := by
  have hDef : ℒₛₑₜ-function₁[V] (fun n ↦ realPlaneSectionLevelCoordinates μ (f ‘ n) q) := by zdef
  have hMap : ∀ n ∈ (ω : V),
      realPlaneSectionLevelCoordinates μ (f ‘ n) q ∈ ℘ (reals : V) :=
    fun _ _ ↦ mem_power_iff.mpr sep_subset
  let g := graphOfDefinable (ω : V) (℘ (reals : V))
    (fun n ↦ realPlaneSectionLevelCoordinates μ (f ‘ n) q) hDef
  have hg : g ∈ (℘ (reals : V)) ^ (ω : V) := graphOfDefinable_mem_function hDef hMap
  have hValue : ∀ n ∈ (ω : V), g ‘ n = realPlaneSectionLevelCoordinates μ (f ‘ n) q :=
    fun _ hn ↦ value_graphOfDefinable hDef hMap hn
  refine ⟨g, hg, hValue, ?_, ?_⟩
  · intro n hn m hm hnm
    rw [hValue n hn, hValue m hm]
    exact realPlaneSectionLevelCoordinates_mono hμ (hIncreasing n hn m hm hnm)
  · intro x hx
    obtain ⟨n, hn, hLevel⟩ := exists_realPlane_section_level_stage_of_lt
      hμ hf hSections hIncreasing hq hqr hx
    exact mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn, (hValue n hn).symm ▸ hLevel⟩

theorem realPlane_increasing_union_section_level_le_of_stage_bounds {ρ μ f q r u : V}
    (hρ : IsOuterMeasureOn ρ (reals : V)) (hμ : IsOuterMeasureOn μ (reals : V))
    (hf : f ∈ (℘ (realCoordinateSpace (2 : V))) ^ (ω : V))
    (hSections : ∀ n ∈ (ω : V), ∀ x ∈ (reals : V),
      IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection (f ‘ n) x))
    (hIncreasing : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → f ‘ n ⊆ f ‘ m)
    (hq : realLE realZero q) (hqr : realLT q r)
    (hLevelMeas : ∀ n ∈ (ω : V),
      IsOuterMeasureMeasurable ρ reals (realPlaneSectionLevelCoordinates μ (f ‘ n) q))
    (hu : u ∈ (extendedNonnegativeReals : V))
    (hBound : ∀ n ∈ (ω : V),
      extendedNonnegativeRealLE (ρ ‘ (realPlaneSectionLevelCoordinates μ (f ‘ n) q)) u) :
    extendedNonnegativeRealLE (ρ ‘ (realPlaneSectionLevelCoordinates μ (⋃ˢ range f) r)) u := by
  obtain ⟨g, hg, hValue, hGI, hInside⟩ :=
    exists_realPlane_increasing_section_levels hμ hf hSections hIncreasing hq hqr
  have hGM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable ρ reals (g ‘ n) := by
    intro n hn
    rw [hValue n hn]
    exact hLevelMeas n hn
  have hUnionBound := hρ.increasingUnion_le_of_upper_bound hg hGM hGI hu (by
    intro n hn
    simpa only [hValue n hn] using hBound n hn)
  have hUnionSpace : ⋃ˢ range g ⊆ (reals : V) := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hg D hD) x hxD
  exact extendedNonnegativeRealLE_trans
    (hρ.2.2.1 _ sep_subset _ hUnionSpace hInside) hUnionBound

theorem IsOuterMeasureOn.null_union {ν X A B : V}
    (hν : IsOuterMeasureOn ν X) (hA : A ⊆ X) (hB : B ⊆ X)
    (hNullA : ν ‘ A = realZero) (hNullB : ν ‘ B = realZero) :
    ν ‘ (A ∪ B) = realZero := by
  have hUnion : A ∪ B ⊆ X := fun x hx ↦
    (mem_union_iff.mp hx).elim (hA x) (hB x)
  have hSub := hν.2.2.2.1 A hA B hB
  rw [hNullA, hNullB,
    extendedNonnegativeRealAdd_zero_right zero_mem_extendedNonnegativeReals] at hSub
  exact extendedNonnegativeRealLE_antisymm hSub
    (zero_extendedNonnegativeRealLE (hν.value_mem hUnion))

theorem IsOuterMeasureOn.realPlane_section_measurable_off_null_sandwich_gap
    {μ A L U x : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hL : IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection L x))
    (hLA : L ⊆ A) (hAU : A ⊆ U) (hx : x ∈ (reals : V))
    (hxNot : x ∉ realPlanePositiveSectionCoordinates μ (U \ L)) :
    IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection A x) := by
  classical
  have hNull : μ ‘ (realPlaneVerticalSection (U \ L) x) = realZero := by
    by_contra hNe
    exact hxNot (mem_realPlanePositiveSectionCoordinates.mpr ⟨hx, hNe⟩)
  apply hμ.measurable_of_null_sandwich hL
    (realPlaneVerticalSection_subset_reals U x)
    (realPlaneVerticalSection_mono hLA) (realPlaneVerticalSection_mono hAU)
  simpa only [realPlaneVerticalSection_diff] using hNull

theorem IsOuterMeasureOn.realPlane_null_iff_positiveSectionCoordinates_null_of_source_null_sandwich
    {ν μ S A : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hS : IsSigmaAlgebraOfSubsetsOn S (realCoordinateSpace (2 : V)))
    (hCriterion : ∀ B ∈ S,
      ν ‘ B = realZero ↔ μ ‘ (realPlanePositiveSectionCoordinates μ B) = realZero)
    (hSandwich : ∀ B, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) B →
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ B ∧ B ⊆ U ∧ ν ‘ (U \ L) = realZero)
    (hA : IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A) :
    ν ‘ A = realZero ↔ μ ‘ (realPlanePositiveSectionCoordinates μ A) = realZero := by
  classical
  obtain ⟨L, hL, U, hU, hLA, hAU, hGapNull⟩ := hSandwich A hA
  have hLX := hS.1.subset_space L hL
  have hUX := hS.1.subset_space U hU
  have hGapX : U \ L ⊆ realCoordinateSpace (2 : V) :=
    fun x hx ↦ hUX x (mem_sdiff_iff.mp hx).1
  have hDecomposition : L ∪ (U \ L) = U := by
    have hLU := subset_trans hLA hAU
    ext x
    simp only [mem_union_iff, mem_sdiff_iff]
    constructor
    · exact fun hx ↦ hx.elim (hLU x) (fun hh ↦ hh.1)
    · intro hx
      by_cases hxL : x ∈ L
      · exact Or.inl hxL
      · exact Or.inr ⟨hx, hxL⟩
  have hLift : ν ‘ L = realZero → ν ‘ U = realZero := by
    intro hNullL
    simpa only [hDecomposition] using hν.null_union hLX hGapX hNullL hGapNull
  constructor
  · intro hNullA
    have hNullU := hLift (hν.value_zero_of_subset_null hA.1 hLA hNullA)
    exact hμ.value_zero_of_subset_null
      (show realPlanePositiveSectionCoordinates μ U ⊆ (reals : V) from sep_subset)
      (realPlanePositiveSectionCoordinates_mono hμ hAU)
      ((hCriterion U hU).mp hNullU)
  · intro hNullSections
    have hNullLSections := hμ.value_zero_of_subset_null
      (show realPlanePositiveSectionCoordinates μ A ⊆ (reals : V) from sep_subset)
      (realPlanePositiveSectionCoordinates_mono hμ hLA) hNullSections
    exact hν.value_zero_of_subset_null hUX hAU (hLift ((hCriterion L hL).mpr hNullLSections))

theorem IsOuterMeasureOn.realPlane_null_iff_section_levels_null_of_source_null_sandwich
    {ν μ S A : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hS : IsSigmaAlgebraOfSubsetsOn S (realCoordinateSpace (2 : V)))
    (hCriterion : ∀ B ∈ S,
      ν ‘ B = realZero ↔ μ ‘ (realPlanePositiveSectionCoordinates μ B) = realZero)
    (hSandwich : ∀ B, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) B →
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ B ∧ B ⊆ U ∧ ν ‘ (U \ L) = realZero)
    (hA : IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A) :
    ν ‘ A = realZero ↔ ∀ r, realLT realZero r →
      μ ‘ (realPlaneSectionLevelCoordinates μ A r) = realZero :=
  (hν.realPlane_null_iff_positiveSectionCoordinates_null_of_source_null_sandwich
    hμ hS hCriterion hSandwich hA).trans (realPlane_positiveSections_null_iff_levels_null hμ hμ)

theorem realPlane_sections_measurable_ae_of_source_null_sandwich {ν μ S A : V}
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hS : IsSigmaAlgebraOfSubsetsOn S (realCoordinateSpace (2 : V)))
    (hSections : ∀ B ∈ S, ∀ x ∈ (reals : V),
      IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection B x))
    (hForward : ∀ B ∈ S, ν ‘ B = realZero →
      μ ‘ (realPlanePositiveSectionCoordinates μ B) = realZero)
    (hSandwich : ∀ B, IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) B →
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ B ∧ B ⊆ U ∧ ν ‘ (U \ L) = realZero)
    (hA : IsOuterMeasureMeasurable ν (realCoordinateSpace (2 : V)) A) :
    ∃ N ⊆ (reals : V), μ ‘ N = realZero ∧
      IsOuterMeasureMeasurable μ reals N ∧
      ∀ x ∈ (reals : V), x ∉ N →
        IsOuterMeasureMeasurable μ reals (realPlaneVerticalSection A x) := by
  obtain ⟨L, hL, U, hU, hLA, hAU, hGapNull⟩ := hSandwich A hA
  have hGap : U \ L ∈ S := hS.1.diff_mem hU hL
  have hNull := hForward _ hGap hGapNull
  refine ⟨realPlanePositiveSectionCoordinates μ (U \ L), sep_subset,
    hNull, hμ.measurable_of_value_zero sep_subset hNull, ?_⟩
  intro x hx hxNot
  exact hμ.realPlane_section_measurable_off_null_sandwich_gap
    (hSections L hL x hx) hLA hAU hx hxNot

/-! ### Rectangle product formula, null sections, and level comparison -/

/-- Two-dimensional native box volume factors into the two clipped scalar interval lengths. -/
theorem realBoxVolume_two_dimension {a b : V}
    (ha : a ∈ realCoordinateSpace (2 : V)) (hb : b ∈ realCoordinateSpace (2 : V)) :
    realBoxVolume (2 : V) a b =
      realMul (realHalfOpenSideLength (a ‘ (0 : V)) (b ‘ (0 : V)))
        (realHalfOpenSideLength (a ‘ (1 : V)) (b ‘ (1 : V))) := by
  have ha0 : a ‘ (0 : V) ∈ (reals : V) :=
    range_subset_of_mem_function ha _ (value_mem_range ha ((mem_two_iff _).mpr (Or.inl rfl)))
  have hb0 : b ‘ (0 : V) ∈ (reals : V) :=
    range_subset_of_mem_function hb _ (value_mem_range hb ((mem_two_iff _).mpr (Or.inl rfl)))
  have h := realBoxVolume_successor_of_prefix (n := (1 : V))
    (c := realLinePoint (a ‘ (0 : V))) (d := realLinePoint (b ‘ (0 : V)))
    one_mem_ω ha hb (realLinePoint_mem ha0) (by
      intro i hi
      have hi0 : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
      subst i
      exact realLinePoint_value ha0) (by
      intro i hi
      have hi0 : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
      subst i
      exact realLinePoint_value hb0)
  rw [realLineBoxVolume ha0 hb0] at h
  exact h

theorem realPlaneRectangle_mass_eq_product {μ ν a b : V}
    (hInterval : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hBoxMass : ∀ l ∈ realCoordinateSpace (2 : V), ∀ u ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) l u) = realBoxVolume (2 : V) l u)
    (ha : a ∈ realCoordinateSpace (2 : V)) (hb : b ∈ realCoordinateSpace (2 : V)) :
    ν ‘ (realHalfOpenBox (2 : V) a b) =
      realMul (μ ‘ (realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V))))
        (μ ‘ (realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V)))) := by
  rw [hBoxMass a ha b hb, realBoxVolume_two_dimension ha hb,
    hInterval _ (range_subset_of_mem_function ha _
        (value_mem_range ha ((mem_two_iff _).mpr (Or.inl rfl))))
      _ (range_subset_of_mem_function hb _
        (value_mem_range hb ((mem_two_iff _).mpr (Or.inl rfl)))),
    hInterval _ (range_subset_of_mem_function ha _
        (value_mem_range ha ((mem_two_iff _).mpr (Or.inr rfl))))
      _ (range_subset_of_mem_function hb _
        (value_mem_range hb ((mem_two_iff _).mpr (Or.inr rfl))))]

theorem IsOuterMeasureOn.realPlaneRectangle_positiveSectionCoordinates_of_vertical_mass_zero
    {μ a b : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hZero : μ ‘ (realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V))) = realZero) :
    realPlanePositiveSectionCoordinates μ (realHalfOpenBox (2 : V) a b) = ∅ := by
  classical
  ext x
  constructor
  · intro hx
    have hNe := (mem_realPlanePositiveSectionCoordinates.mp hx).2
    by_cases hxBase : x ∈ realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V))
    · rw [realPlaneVerticalSection_realHalfOpenBox_of_mem hxBase, hZero] at hNe
      exact (hNe rfl).elim
    · rw [realPlaneVerticalSection_realHalfOpenBox_of_not_mem hxBase, hμ.2.1] at hNe
      exact (hNe rfl).elim
  · intro hx; exact (not_mem_empty hx).elim

theorem IsOuterMeasureOn.realPlaneRectangle_positiveSectionCoordinates_of_vertical_mass_ne_zero
    {μ a b : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hNe : μ ‘ (realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V))) ≠ realZero) :
    realPlanePositiveSectionCoordinates μ (realHalfOpenBox (2 : V) a b) =
      realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V)) := by
  classical
  ext x
  constructor
  · intro hx
    by_contra hxBase
    have hMassNe := (mem_realPlanePositiveSectionCoordinates.mp hx).2
    rw [realPlaneVerticalSection_realHalfOpenBox_of_not_mem hxBase, hμ.2.1] at hMassNe
    exact hMassNe rfl
  · intro hx
    refine mem_realPlanePositiveSectionCoordinates.mpr ⟨(mem_realHalfOpenInterval.mp hx).1, ?_⟩
    rw [realPlaneVerticalSection_realHalfOpenBox_of_mem hx]
    exact hNe

theorem IsOuterMeasureOn.realPlaneRectangle_null_iff_positiveSectionCoordinates_null
    {μ ν a b : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hInterval : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hBoxMass : ∀ l ∈ realCoordinateSpace (2 : V), ∀ u ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) l u) = realBoxVolume (2 : V) l u)
    (ha : a ∈ realCoordinateSpace (2 : V)) (hb : b ∈ realCoordinateSpace (2 : V)) :
    ν ‘ (realHalfOpenBox (2 : V) a b) = realZero ↔
      μ ‘ (realPlanePositiveSectionCoordinates μ (realHalfOpenBox (2 : V) a b)) = realZero := by
  classical
  have ha0 := range_subset_of_mem_function ha _
    (value_mem_range ha ((mem_two_iff _).mpr (Or.inl rfl)))
  have hb0 := range_subset_of_mem_function hb _
    (value_mem_range hb ((mem_two_iff _).mpr (Or.inl rfl)))
  have ha1 := range_subset_of_mem_function ha _
    (value_mem_range ha ((mem_two_iff _).mpr (Or.inr rfl)))
  have hb1 := range_subset_of_mem_function hb _
    (value_mem_range hb ((mem_two_iff _).mpr (Or.inr rfl)))
  have hBaseReal : μ ‘ (realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V))) ∈ (reals : V) := by
    rw [hInterval _ ha0 _ hb0]
    exact realHalfOpenSideLength_mem_reals ha0 hb0
  have hVerticalReal : μ ‘ (realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V))) ∈ (reals : V) := by
    rw [hInterval _ ha1 _ hb1]
    exact realHalfOpenSideLength_mem_reals ha1 hb1
  rw [realPlaneRectangle_mass_eq_product hInterval hBoxMass ha hb]
  by_cases hZero : μ ‘ (realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V))) = realZero
  · rw [hμ.realPlaneRectangle_positiveSectionCoordinates_of_vertical_mass_zero hZero,
      hμ.2.1, hZero, realMul_zero_right hBaseReal]
  · rw [hμ.realPlaneRectangle_positiveSectionCoordinates_of_vertical_mass_ne_zero hZero]
    constructor
    · intro hProduct
      have hInv := realInv_mem_reals hVerticalReal
      have hCancel := congrArg
        (fun z ↦ realMul z (realInv (μ ‘ (realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V))))))
        hProduct
      rw [realMul_assoc hBaseReal hVerticalReal hInv,
        realMul_inv_right hVerticalReal hZero, realMul_one_right hBaseReal,
        realMul_zero_left hInv] at hCancel
      exact hCancel
    · intro hBaseZero
      rw [hBaseZero, realMul_zero_left hVerticalReal]

theorem IsOuterMeasureOn.realHalfOpenBoxes_null_iff_positiveSectionCoordinates_null
    {μ ν A : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hInterval : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hBoxMass : ∀ l ∈ realCoordinateSpace (2 : V), ∀ u ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) l u) = realBoxVolume (2 : V) l u)
    (hA : A ∈ realHalfOpenBoxes (2 : V)) :
    ν ‘ A = realZero ↔ μ ‘ (realPlanePositiveSectionCoordinates μ A) = realZero := by
  rcases mem_realHalfOpenBoxes.mp hA with rfl | ⟨a, ha, b, hb, rfl⟩
  · have hCoordinates : realPlanePositiveSectionCoordinates μ (∅ : V) = ∅ := by
      ext x
      simp only [mem_realPlanePositiveSectionCoordinates, realPlaneVerticalSection_empty,
        hμ.2.1, ne_self_iff_false, and_false, not_mem_empty]
    rw [hCoordinates, hν.2.1, hμ.2.1]
  · exact hμ.realPlaneRectangle_null_iff_positiveSectionCoordinates_null hInterval hBoxMass ha hb

theorem IsOuterMeasureOn.realHalfOpenBoxes_countable_union_null_iff_positiveSectionCoordinates_null
    {μ ν H : V} (hν : IsOuterMeasureOn ν (realCoordinateSpace (2 : V)))
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hInterval : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hBoxMass : ∀ l ∈ realCoordinateSpace (2 : V), ∀ u ∈ realCoordinateSpace (2 : V),
      ν ‘ (realHalfOpenBox (2 : V) l u) = realBoxVolume (2 : V) l u)
    (hHB : H ⊆ realHalfOpenBoxes (2 : V)) (hCount : H ≤# (ω : V)) :
    ν ‘ (⋃ˢ H) = realZero ↔
      μ ‘ (realPlanePositiveSectionCoordinates μ (⋃ˢ H)) = realZero := by
  have hFamilySpace : H ⊆ ℘ (realCoordinateSpace (2 : V)) := fun A hA ↦
    mem_power_iff.mpr ((realHalfOpenBoxes_isSemiring (ω_succ_closed one_mem_ω)).1 A (hHB A hA))
  have hUnionSpace : ⋃ˢ H ⊆ realCoordinateSpace (2 : V) := by
    intro p hp
    obtain ⟨A, hA, hpA⟩ := mem_sUnion_iff.mp hp
    exact mem_power_iff.mp (hFamilySpace A hA) p hpA
  constructor
  · intro hNull
    apply realPlane_countable_union_null_sections hμ hμ hCount
    intro A hA
    apply (hν.realHalfOpenBoxes_null_iff_positiveSectionCoordinates_null
      hμ hInterval hBoxMass (hHB A hA)).mp
    exact hν.value_zero_of_subset_null hUnionSpace (subset_sUnion_of_mem hA) hNull
  · intro hNull
    apply hν.null_countable_sUnion hFamilySpace hCount
    intro A hA
    apply (hν.realHalfOpenBoxes_null_iff_positiveSectionCoordinates_null
      hμ hInterval hBoxMass (hHB A hA)).mpr
    exact hμ.value_zero_of_subset_null
      (show realPlanePositiveSectionCoordinates μ (⋃ˢ H) ⊆ (reals : V) from sep_subset)
      (realPlanePositiveSectionCoordinates_mono hμ (subset_sUnion_of_mem hA)) hNull

theorem IsOuterMeasureOn.realPlane_section_level_subset_positive_union_level
    {μ D A B r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hDAB : D ⊆ A ∪ B) :
    realPlaneSectionLevelCoordinates μ D r ⊆
      realPlanePositiveSectionCoordinates μ A ∪ realPlaneSectionLevelCoordinates μ B r := by
  classical
  intro x hx
  obtain ⟨hxR, hLevel⟩ := mem_realPlaneSectionLevelCoordinates.mp hx
  apply mem_union_iff.mpr
  by_cases hxPositive : x ∈ realPlanePositiveSectionCoordinates μ A
  · exact Or.inl hxPositive
  · have hZero : μ ‘ (realPlaneVerticalSection A x) = realZero := by
      by_contra hNe
      exact hxPositive (mem_realPlanePositiveSectionCoordinates.mpr ⟨hxR, hNe⟩)
    have hSectionSub : realPlaneVerticalSection D x ⊆
        realPlaneVerticalSection A x ∪ realPlaneVerticalSection B x := by
      rw [← realPlaneVerticalSection_union]
      exact realPlaneVerticalSection_mono hDAB
    have hUnionSub : realPlaneVerticalSection A x ∪ realPlaneVerticalSection B x ⊆
        (reals : V) := fun y hy ↦ (mem_union_iff.mp hy).elim
      (realPlaneVerticalSection_subset_reals A x y) (realPlaneVerticalSection_subset_reals B x y)
    have hMono := hμ.2.2.1 _ (realPlaneVerticalSection_subset_reals D x) _ hUnionSub hSectionSub
    have hSub := hμ.2.2.2.1 _ (realPlaneVerticalSection_subset_reals A x)
      _ (realPlaneVerticalSection_subset_reals B x)
    have hBMass := hμ.value_mem (realPlaneVerticalSection_subset_reals B x)
    rw [hZero, extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals hBMass,
      extendedNonnegativeRealAdd_zero_right hBMass] at hSub
    exact Or.inr (mem_realPlaneSectionLevelCoordinates.mpr
      ⟨hxR, extendedNonnegativeRealLE_trans hLevel (extendedNonnegativeRealLE_trans hMono hSub)⟩)

theorem IsOuterMeasureOn.realPlane_section_level_outerMass_le_of_null_positive
    {μ D A B r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hDAB : D ⊆ A ∪ B)
    (hNull : μ ‘ (realPlanePositiveSectionCoordinates μ A) = realZero) :
    extendedNonnegativeRealLE (μ ‘ (realPlaneSectionLevelCoordinates μ D r))
      (μ ‘ (realPlaneSectionLevelCoordinates μ B r)) := by
  have hASub : realPlanePositiveSectionCoordinates μ A ⊆ (reals : V) := sep_subset
  have hBSub : realPlaneSectionLevelCoordinates μ B r ⊆ (reals : V) := sep_subset
  have hUnionSub : realPlanePositiveSectionCoordinates μ A ∪
      realPlaneSectionLevelCoordinates μ B r ⊆ (reals : V) :=
    fun x hx ↦ (mem_union_iff.mp hx).elim (hASub x) (hBSub x)
  have hMono := hμ.2.2.1 _
    (show realPlaneSectionLevelCoordinates μ D r ⊆ (reals : V) from sep_subset)
    _ hUnionSub (hμ.realPlane_section_level_subset_positive_union_level hDAB)
  have hSub := hμ.2.2.2.1 _ hASub _ hBSub
  have hBMass := hμ.value_mem hBSub
  rw [hNull, extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals hBMass,
    extendedNonnegativeRealAdd_zero_right hBMass] at hSub
  exact extendedNonnegativeRealLE_trans hMono hSub

/-! ### Finite rectangle unions, common base grids, and weak-type Markov estimate -/

/-- The union of finitely indexed native plane rectangles. -/
noncomputable def realPlaneFiniteRectangleUnion (a b N : V) : V :=
  {z ∈ realCoordinateSpace (2 : V) ; ∃ i ∈ N, z ∈ realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)}

@[simp] theorem mem_realPlaneFiniteRectangleUnion {a b N z : V} :
    z ∈ realPlaneFiniteRectangleUnion a b N ↔
      ∃ i ∈ N, z ∈ realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i) := by
  simp only [realPlaneFiniteRectangleUnion, mem_sep_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by
    obtain ⟨i, _, hz⟩ := h
    exact (mem_realHalfOpenBox.mp hz).1, h⟩⟩

instance realPlaneFiniteRectangleUnion.definable :
    ℒₛₑₜ-function₃[V] realPlaneFiniteRectangleUnion := by
  have hd : ℒₛₑₜ-relation₄[V] (fun U a b N ↦ ∀ z,
    z ∈ U ↔ ∃ i ∈ N, z ∈ realHalfOpenBox (2 : V) (a ‘ i) (b ‘ i)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = realPlaneFiniteRectangleUnion (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_realPlaneFiniteRectangleUnion]

/-- The vertical intervals active throughout a common base-grid cell `D`. -/
noncomputable def realPlaneFiniteRectangleColumn (a b N D : V) : V :=
  {y ∈ (reals : V) ; ∃ i ∈ N,
    D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ∧
    y ∈ realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))}

@[simp] theorem mem_realPlaneFiniteRectangleColumn {a b N D y : V} :
    y ∈ realPlaneFiniteRectangleColumn a b N D ↔ ∃ i ∈ N,
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ∧
      y ∈ realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) := by
  simp only [realPlaneFiniteRectangleColumn, mem_sep_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by
    obtain ⟨i, _, _, hy⟩ := h
    exact (mem_realHalfOpenInterval.mp hy).1, h⟩⟩

instance realPlaneFiniteRectangleColumn.definable :
    ℒₛₑₜ-function₄[V] realPlaneFiniteRectangleColumn := by
  have hd : ℒₛₑₜ-relation₅[V] (fun C a b N D ↦ ∀ y,
    y ∈ C ↔ ∃ i ∈ N,
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ∧
      y ∈ realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = realPlaneFiniteRectangleColumn (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_realPlaneFiniteRectangleColumn]

instance realPlaneFiniteRectangleColumn.levelPredicate_definable (μ a b N r : V) :
    ℒₛₑₜ-predicate[V] (fun D ↦
      extendedNonnegativeRealLE r (μ ‘ (realPlaneFiniteRectangleColumn a b N D))) := by
  have hColumn : ℒₛₑₜ-function₁[V] (realPlaneFiniteRectangleColumn a b N) :=
    Language.DefinableFunction₄.comp (F := realPlaneFiniteRectangleColumn)
      (.const a) (.const b) (.const N) (.projection 0)
  exact Language.DefinableRel.comp (P := extendedNonnegativeRealLE) (.const r)
    (Language.DefinableFunction₂.comp (F := value) (.const μ) hColumn)

/-- Cells selected by their actual column outer lengths. -/
noncomputable def realPlaneFiniteRectangleLevelCells (μ a b N r G : V) : V :=
  sep G (fun D ↦ extendedNonnegativeRealLE r (μ ‘ (realPlaneFiniteRectangleColumn a b N D)))
    (realPlaneFiniteRectangleColumn.levelPredicate_definable μ a b N r)

@[simp] theorem mem_realPlaneFiniteRectangleLevelCells {μ a b N r G D : V} :
    D ∈ realPlaneFiniteRectangleLevelCells μ a b N r G ↔ D ∈ G ∧
      extendedNonnegativeRealLE r (μ ‘ (realPlaneFiniteRectangleColumn a b N D)) := mem_sep_iff

@[simp] theorem mem_realPlaneVerticalSection_finiteRectangleUnion {a b N x y : V} :
    y ∈ realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x ↔
      ∃ i ∈ N,
        x ∈ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ∧
        y ∈ realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) := by
  simp only [mem_realPlaneVerticalSection, mem_realPlaneFiniteRectangleUnion,
    mem_realPlanePoint_realHalfOpenBox]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by
    obtain ⟨i, _, _, hy⟩ := h
    exact (mem_realHalfOpenInterval.mp hy).1, h⟩⟩

/-- Common scalar cells make every rectangle's base membership constant. -/
theorem exists_realPlaneFiniteRectangle_base_partition {a b N : V}
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) :
    ∃ C ∈ (realHalfOpenIntervals : V), ∃ G,
      IsFinitePartitionIn realHalfOpenIntervals C G ∧
      (∀ i ∈ N, realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)) ⊆ C) ∧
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
  let f := graphOfDefinable N (realHalfOpenIntervals : V) Base hBaseDef
  have hf : f ∈ (realHalfOpenIntervals : V) ^ N := graphOfDefinable_mem_function hBaseDef hBase
  have hVal : ∀ i ∈ N, f ‘ i = Base i := fun _ hi ↦ value_graphOfDefinable hBaseDef hBase hi
  have hImage : image f N = range f := by
    ext y
    simp only [mem_image_iff, mem_range_iff]
    exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, (mem_of_mem_functions hf hi).1, hi⟩⟩
  have hFinite : IsFinite (range f) := hImage ▸
    (IsFinite.of_mem_ω hN).image_of_mem_function hf (subset_refl N)
  obtain ⟨C, hC, hBound⟩ := exists_realHalfOpenInterval_containing_finite_family
    hFinite (range_subset_of_mem_function hf)
  obtain ⟨G, hG, hSep⟩ := realHalfOpenIntervals_isSemiring.exists_finite_separating_partition
    hC hFinite (range_subset_of_mem_function hf)
  have hBases : ∀ i ∈ N, Base i ⊆ C := by
    intro i hi x hx
    apply hBound
    exact mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf hi, (hVal i hi).symm ▸ hx⟩
  have hSeparated : ∀ i ∈ N, ∀ D ∈ G, D ⊆ Base i ∨ ∀ x ∈ D, x ∉ Base i := by
    intro i hi D hD
    simpa only [hVal i hi] using hSep _ (value_mem_range hf hi) D hD
  refine ⟨C, hC, G, hG, hBases, hSeparated, ?_, ?_⟩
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

theorem realPlaneFiniteRectangle_section_level_eq_grid {μ a b N C G r : V}
    (hμ : IsOuterMeasureOn μ (reals : V)) (hr : realLT realZero r)
    (hG : IsFinitePartitionIn realHalfOpenIntervals C G)
    (hConstant : ∀ D ∈ G, ∀ x ∈ D,
      realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x =
        realPlaneFiniteRectangleColumn a b N D)
    (hOutside : ∀ x, x ∉ C →
      realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x = ∅) :
    realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r =
      ⋃ˢ (realPlaneFiniteRectangleLevelCells μ a b N r G) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨_, hLevel⟩ := mem_realPlaneSectionLevelCoordinates.mp hx
    have hxC : x ∈ C := by
      by_contra hxNot
      rw [hOutside x hxNot, hμ.2.1] at hLevel
      exact realLT_not_reverse_realLE hr (hLevel.to_realLE realZero_mem_reals)
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (hG.2.2.1.symm ▸ hxC)
    refine mem_sUnion_iff.mpr ⟨D, mem_realPlaneFiniteRectangleLevelCells.mpr ⟨hD, ?_⟩, hxD⟩
    rwa [hConstant D hD x hxD] at hLevel
  · intro hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨hDG, hLevel⟩ := mem_realPlaneFiniteRectangleLevelCells.mp hD
    apply mem_realPlaneSectionLevelCoordinates.mpr
    refine ⟨realHalfOpenIntervals_isSemiring.1 D (hG.1 D hDG) x hxD, ?_⟩
    rwa [hConstant D hDG x hxD]

theorem IsOuterMeasureOn.realPlane_finiteRectangle_section_level_measurable
    {μ a b N r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) (hr : realLT realZero r) :
    IsOuterMeasureMeasurable μ reals
      (realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r) := by
  obtain ⟨C, _, G, hG, _, _, hConstant, hOutside⟩ :=
    exists_realPlaneFiniteRectangle_base_partition hN ha hb
  rw [realPlaneFiniteRectangle_section_level_eq_grid hμ hr hG hConstant hOutside]
  apply mem_outerMeasureMeasurableSets.mp
  apply hμ.measurableSets_isSigmaAlgebra.2 _ (by
    intro D hD
    exact mem_outerMeasureMeasurableSets.mpr
      (hIntervals D (hG.1 D (mem_realPlaneFiniteRectangleLevelCells.mp hD).1)))
  obtain ⟨k, hk, hCard⟩ := hG.2.1.of_subset
    (show realPlaneFiniteRectangleLevelCells μ a b N r G ⊆ G from sep_subset)
  exact CardLE.trans hCard.le (cardLE_of_subset (IsOrdinal.ω.transitive k hk))

theorem IsOuterMeasureOn.realPlane_finiteRectangle_section_level_value_real
    {μ a b N r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) (hr : realLT realZero r) :
    μ ‘ (realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r) ∈
      (reals : V) := by
  obtain ⟨C, hC, G, hG, _, _, hConstant, hOutside⟩ :=
    exists_realPlaneFiniteRectangle_base_partition hN ha hb
  have hSub : realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r ⊆ C := by
    rw [realPlaneFiniteRectangle_section_level_eq_grid hμ hr hG hConstant hOutside]
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact hG.2.2.1 ▸ mem_sUnion_iff.mpr
      ⟨D, (mem_realPlaneFiniteRectangleLevelCells.mp hD).1, hxD⟩
  have hCX := realHalfOpenIntervals_isSemiring.1 C hC
  apply hμ.value_real_of_subset_finite hCX hSub
  obtain ⟨l, hl, u, hu, rfl⟩ := mem_realHalfOpenIntervals.mp hC
  rw [hMass l hl u hu]
  exact realHalfOpenSideLength_mem_reals hl hu

private theorem finiteRectangle_heightTerm_definable (μ a b N D : V) :
    ℒₛₑₜ-function₁[V] (fun i ↦ @ite _ (i ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)))
      (Classical.propDecidable _)
      (μ ‘ (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)))) realZero) := by
  have hd : ℒₛₑₜ-relation[V] (fun z i ↦
    ((i ∈ N ∧ D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))) ∧
      z = μ ‘ (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)))) ∨
    (¬ (i ∈ N ∧ D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))) ∧
      z = realZero)) := by
    unfold realZero; zdef
  apply hd.of_iff
  intro v
  dsimp
  split_ifs <;> simp_all

theorem exists_finite_subset_padded_sequence {X G : V}
    (hG : IsFinite G) (hGX : G ⊆ ℘ X) :
    ∃ K ∈ (ω : V), ∃ f ∈ (℘ X) ^ (ω : V),
      (∀ i ∈ K, f ‘ i ∈ G) ∧
      (∀ D ∈ G, ∃ i ∈ K, f ‘ i = D) ∧
      (∀ i ∈ K, ∀ j ∈ K, f ‘ i = f ‘ j → i = j) := by
  classical
  obtain ⟨K, hK, hCard⟩ := hG
  obtain ⟨e, he⟩ := hCard.symm.exists_bijective
  let F : V → V := fun i ↦ if i ∈ K then e ‘ i else ∅
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ K ∧ z = e ‘ i) ∨ (i ∉ K ∧ z = ∅)) := by zdef
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split_ifs <;> simp_all
  have hFMap : ∀ i ∈ (ω : V), F i ∈ ℘ X := fun i _ ↦ by
    dsimp [F]
    split_ifs with hi
    · exact hGX _ (range_subset_of_mem_function he.mem_function _
        (value_mem_range he.mem_function hi))
    · exact empty_mem_power X
  let f := graphOfDefinable (ω : V) (℘ X) F hFd
  have hf : f ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hFd hFMap
  have hVal : ∀ i ∈ K, f ‘ i = e ‘ i := fun i hi ↦ by
    simpa only [F, hi, ↓reduceIte] using
      value_graphOfDefinable hFd hFMap (IsOrdinal.ω.transitive _ hK _ hi)
  refine ⟨K, hK, f, hf, ?_, ?_, ?_⟩
  · intro i hi
    rw [hVal i hi]
    exact range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)
  · intro D hD
    obtain ⟨i, hiD⟩ := mem_range_iff.mp (he.2.2.symm ▸ hD)
    have hi := (mem_of_mem_functions he.mem_function hiD).1
    exact ⟨i, hi, (hVal i hi).trans (value_eq_of_kpair_mem he.mem_function hiD)⟩
  · intro i hi j hj hEq
    rw [hVal i hi, hVal j hj] at hEq
    have hInv := congrArg (fun z ↦ (inverse e) ‘ z) hEq
    simpa only [he.inverse_value_value hi, he.inverse_value_value hj] using hInv

theorem exists_realPlaneFiniteRectangle_indexed_base_grid {a b N : V}
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) :
    ∃ C ∈ (realHalfOpenIntervals : V), ∃ K ∈ (ω : V), ∃ f ∈ (℘ (reals : V)) ^ (ω : V),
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
  obtain ⟨C, hC, G, hG, hBases, hSep, hConstant, hOutside⟩ :=
    exists_realPlaneFiniteRectangle_base_partition hN ha hb
  obtain ⟨K, hK, f, hf, hCells, hCover, hInjective⟩ := exists_finite_subset_padded_sequence hG.2.1
    (fun D hD ↦ mem_power_iff.mpr (realHalfOpenIntervals_isSemiring.1 D (hG.1 D hD)))
  have hCellSub : ∀ i ∈ K, f ‘ i ⊆ C := by
    intro i hi x hx
    exact hG.2.2.1 ▸ mem_sUnion_iff.mpr ⟨f ‘ i, hCells i hi, hx⟩
  refine ⟨C, hC, K, hK, f, hf, fun i hi ↦ hG.1 _ (hCells i hi), hCellSub, ?_, ?_, ?_, hOutside⟩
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

private theorem finiteRectangle_verticalTerm_definable (a b N D : V) :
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

theorem IsOuterMeasureOn.exists_realPlaneFiniteRectangle_column_majorant
    {μ a b N : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) (D : V) :
    ∃ s p, IsRealPartialSumSequence s p ∧
      (∀ i ∈ (ω : V), s ‘ i = @ite _ (i ∈ N ∧
        D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V)))
        (Classical.propDecidable _)
        (μ ‘ (realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)))) realZero) ∧
      extendedNonnegativeRealLE (μ ‘ (realPlaneFiniteRectangleColumn a b N D)) (p ‘ N) := by
  let Active : V → Prop := fun i ↦ i ∈ N ∧
    D ⊆ realHalfOpenInterval ((a ‘ i) ‘ (0 : V)) ((b ‘ i) ‘ (0 : V))
  let Vertical : V → V := fun i ↦
    realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V))
  let F : V → V := fun i ↦ @ite _ (Active i) (Classical.propDecidable _)
    (μ ‘ (Vertical i)) realZero
  have hFd : ℒₛₑₜ-function₁[V] F := finiteRectangle_heightTerm_definable μ a b N D
  have hVerticalX : ∀ i, Vertical i ⊆ (reals : V) :=
    fun i x hx ↦ (mem_realHalfOpenInterval.mp hx).1
  have hVerticalReal : ∀ i ∈ N, μ ‘ (Vertical i) ∈ (reals : V) := by
    intro i hi
    have hai := range_subset_of_mem_function ha _ (value_mem_range ha hi)
    have hbi := range_subset_of_mem_function hb _ (value_mem_range hb hi)
    have ha1 := range_subset_of_mem_function hai _
      (value_mem_range hai ((mem_two_iff _).mpr (Or.inr rfl)))
    have hb1 := range_subset_of_mem_function hbi _
      (value_mem_range hbi ((mem_two_iff _).mpr (Or.inr rfl)))
    rw [show Vertical i = realHalfOpenInterval ((a ‘ i) ‘ (1 : V)) ((b ‘ i) ‘ (1 : V)) from rfl,
      hMass _ ha1 _ hb1]
    exact realHalfOpenSideLength_mem_reals ha1 hb1
  have hFReal : ∀ i ∈ (ω : V), F i ∈ (reals : V) := fun i _ ↦ by
    dsimp [F]
    split_ifs with hi
    · exact hVerticalReal i hi.1
    · exact realZero_mem_reals
  let s := graphOfDefinable (ω : V) (reals : V) F hFd
  have hs : s ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hFd hFReal
  have hVal : ∀ i ∈ (ω : V), s ‘ i = F i := fun _ hi ↦ value_graphOfDefinable hFd hFReal hi
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hs
  have hNonneg : ∀ i ∈ (ω : V), realLE realZero (s ‘ i) := by
    intro i hi
    rw [hVal i hi]
    dsimp [F]
    split_ifs with hActive
    · exact (zero_extendedNonnegativeRealLE (hμ.value_mem (hVerticalX i))).to_realLE
        (hVerticalReal i hActive.1)
    · exact realLE_refl realZero_mem_reals
  let S : V → V := fun i ↦ @ite _ (Active i) (Classical.propDecidable _) (Vertical i) ∅
  have hSd : ℒₛₑₜ-function₁[V] S := finiteRectangle_verticalTerm_definable a b N D
  have hSMap : ∀ i ∈ (ω : V), S i ∈ ℘ (reals : V) := fun i _ ↦ by
    dsimp [S]
    split_ifs
    · exact mem_power_iff.mpr (hVerticalX i)
    · exact empty_mem_power reals
  let f := graphOfDefinable (ω : V) (℘ (reals : V)) S hSd
  have hf : f ∈ (℘ (reals : V)) ^ (ω : V) := graphOfDefinable_mem_function hSd hSMap
  have hSVal : ∀ i ∈ (ω : V), f ‘ i = S i := fun _ hi ↦ value_graphOfDefinable hSd hSMap hi
  have hTerms : ∀ i ∈ (ω : V), s ‘ i = μ ‘ (f ‘ i) := by
    intro i hi
    rw [hVal i hi, hSVal i hi]
    dsimp [F, S]
    split_ifs
    · rfl
    · exact hμ.2.1.symm
  have hCover : realPlaneFiniteRectangleColumn a b N D ⊆ subsetSequencePartialUnion reals f N := by
    intro y hy
    obtain ⟨i, hi, hIn, hy⟩ := mem_realPlaneFiniteRectangleColumn.mp hy
    have hiω := IsOrdinal.ω.transitive _ hN _ hi
    apply mem_subsetSequencePartialUnion.mpr
    refine ⟨(mem_realHalfOpenInterval.mp hy).1, i, hi, ?_⟩
    rw [hSVal i hiω]
    have hAct : Active i := ⟨hi, hIn⟩
    simpa only [S, hAct, ↓reduceIte] using hy
  refine ⟨s, p, hp, hVal, ?_⟩
  exact hμ.finite_cover_le_partialSum hf (hp.to_extended_partial hNonneg) hTerms hN hCover

theorem IsOuterMeasureOn.realPlaneFiniteRectangle_column_le_height_partialSum
    {μ a b N D s p : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hp : IsRealPartialSumSequence s p)
    (hTerms : ∀ j ∈ (ω : V), s ‘ j = @ite _ (j ∈ N ∧
      D ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)))
      (Classical.propDecidable _)
      (μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)))) realZero) :
    extendedNonnegativeRealLE (μ ‘ (realPlaneFiniteRectangleColumn a b N D)) (p ‘ N) := by
  obtain ⟨t, q, hq, ht, hBound⟩ :=
    hμ.exists_realPlaneFiniteRectangle_column_majorant hMass hN ha hb D
  have hEq : s = t := by
    apply function_ext hp.1 hq.1
    intro j hj y _ hjy
    have hty : t ‘ j = y := (ht j hj).trans ((hTerms j hj).symm.trans
      (value_eq_of_kpair_mem hp.1 hjy))
    obtain ⟨z, _, hjz⟩ := exists_of_mem_function hq.1 j hj
    exact ((value_eq_of_kpair_mem hq.1 hjz).symm.trans hty) ▸ hjz
  rw [← hEq] at hq
  rwa [hq.value_unique hp N hN] at hBound

private theorem finiteRectangle_heightRowRelation_definable (μ a b N f : V) :
    ℒₛₑₜ-relation[V] (fun i t ↦ ∀ j ∈ (ω : V),
      ((j ∈ N ∧ f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))) →
        t ‘ j = μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)))) ∧
      (¬ (j ∈ N ∧ f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))) →
        t ‘ j = realZero)) := by
  unfold realZero; zdef

theorem IsOuterMeasureOn.exists_realPlaneFiniteRectangle_height_rows
    {μ a b N I : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) (hI : IsFinite I) (f : V) :
    ∃ T ∈ ((reals : V) ^ (ω : V)) ^ I, ∃ P ∈ ((reals : V) ^ (ω : V)) ^ I,
      ∀ i ∈ I, IsRealPartialSumSequence (T ‘ i) (P ‘ i) ∧
        (∀ j ∈ (ω : V), (T ‘ i) ‘ j = @ite _ (j ∈ N ∧
          f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)))
          (Classical.propDecidable _)
          (μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)))) realZero) ∧
        extendedNonnegativeRealLE
          (μ ‘ (realPlaneFiniteRectangleColumn a b N (f ‘ i))) ((P ‘ i) ‘ N) := by
  classical
  let R : V → V → Prop := fun i t ↦ ∀ j ∈ (ω : V),
    ((j ∈ N ∧ f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))) →
      t ‘ j = μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)))) ∧
    (¬ (j ∈ N ∧ f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))) →
      t ‘ j = realZero)
  have hTotal : ∀ i ∈ I, ∃ t ∈ (reals : V) ^ (ω : V), R i t := by
    intro i _
    obtain ⟨t, _, hp, hTerms, _⟩ :=
      hμ.exists_realPlaneFiniteRectangle_column_majorant hMass hN ha hb (f ‘ i)
    refine ⟨t, hp.1, ?_⟩
    intro j hj
    constructor
    · intro hActive
      simpa only [hActive, and_self, ↓reduceIte] using hTerms j hj
    · intro hInactive
      simpa only [hInactive, ↓reduceIte] using hTerms j hj
  obtain ⟨T, hT, hEntries⟩ := exists_function_on_finite_of_definableRelation hI
    (finiteRectangle_heightRowRelation_definable μ a b N f) hTotal
  obtain ⟨P, hP, hRows⟩ := exists_realPartialSumRows_of_finite hI hT
  refine ⟨T, hT, P, hP, ?_⟩
  intro i hi
  have hTerms : ∀ j ∈ (ω : V), (T ‘ i) ‘ j = @ite _ (j ∈ N ∧
      f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)))
      (Classical.propDecidable _)
      (μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)))) realZero := by
    intro j hj
    by_cases hActive : j ∈ N ∧
        f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))
    · simp only [hActive, and_self, ↓reduceIte]
      exact (hEntries i hi j hj).1 hActive
    · simp only [hActive, ↓reduceIte]
      exact (hEntries i hi j hj).2 hActive
  exact ⟨hRows i hi, hTerms,
    hμ.realPlaneFiniteRectangle_column_le_height_partialSum hMass hN ha hb (hRows i hi) hTerms⟩

/-- Incidence of common scalar grid cells with the original rectangle bases. -/
noncomputable def realPlaneFiniteRectangleIncidence (a b N K f : V) : V :=
  {z ∈ K ×ˢ N ; f ‘ (kpair.π₁ z) ⊆
    realHalfOpenInterval ((a ‘ (kpair.π₂ z)) ‘ (0 : V)) ((b ‘ (kpair.π₂ z)) ‘ (0 : V))}

@[simp] theorem mem_realPlaneFiniteRectangleIncidence {a b N K f i j : V} :
    ⟨i, j⟩ₖ ∈ realPlaneFiniteRectangleIncidence a b N K f ↔ i ∈ K ∧ j ∈ N ∧
      f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) := by
  simp only [realPlaneFiniteRectangleIncidence, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem realHalfOpenInterval_mass_mem_reals {μ I : V}
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hI : I ∈ (realHalfOpenIntervals : V)) : μ ‘ I ∈ (reals : V) := by
  obtain ⟨l, hl, u, hu, rfl⟩ := mem_realHalfOpenIntervals.mp hI
  rw [hMass l hl u hu]
  exact realHalfOpenSideLength_mem_reals hl hu

private theorem endpoint_interval_mem {a b N j k : V}
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) (hj : j ∈ N) (hk : k ∈ (2 : V)) :
    realHalfOpenInterval ((a ‘ j) ‘ k) ((b ‘ j) ‘ k) ∈ (realHalfOpenIntervals : V) := by
  have haj := range_subset_of_mem_function ha _ (value_mem_range ha hj)
  have hbj := range_subset_of_mem_function hb _ (value_mem_range hb hj)
  exact mem_realHalfOpenIntervals.mpr ⟨_, range_subset_of_mem_function haj _
    (value_mem_range haj hk), _, range_subset_of_mem_function hbj _ (value_mem_range hbj hk), rfl⟩

theorem realPlaneRectangle_volume_eq_height_mul_base_mass {μ a b : V}
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (ha : a ∈ realCoordinateSpace (2 : V)) (hb : b ∈ realCoordinateSpace (2 : V)) :
    realBoxVolume (2 : V) a b =
      realMul (μ ‘ (realHalfOpenInterval (a ‘ (1 : V)) (b ‘ (1 : V))))
        (μ ‘ (realHalfOpenInterval (a ‘ (0 : V)) (b ‘ (0 : V)))) := by
  have ha0 := range_subset_of_mem_function ha _
    (value_mem_range ha ((mem_two_iff _).mpr (Or.inl rfl)))
  have hb0 := range_subset_of_mem_function hb _
    (value_mem_range hb ((mem_two_iff _).mpr (Or.inl rfl)))
  have ha1 := range_subset_of_mem_function ha _
    (value_mem_range ha ((mem_two_iff _).mpr (Or.inr rfl)))
  have hb1 := range_subset_of_mem_function hb _
    (value_mem_range hb ((mem_two_iff _).mpr (Or.inr rfl)))
  rw [realBoxVolume_two_dimension ha hb, hMass _ ha0 _ hb0, hMass _ ha1 _ hb1]
  exact realMul_comm (realHalfOpenSideLength_mem_reals ha0 hb0)
    (realHalfOpenSideLength_mem_reals ha1 hb1)

theorem exists_realPlane_rectangle_base_height_data {μ a b N : V}
    (hμ : IsOuterMeasureOn μ (reals : V))
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N) :
    ∃ g ∈ (℘ (reals : V)) ^ N, ∃ w ∈ (reals : V) ^ N,
      (∀ j ∈ N, g ‘ j = realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))) ∧
      (∀ j ∈ N, w ‘ j = μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)))) ∧
      (∀ j ∈ N, realLE realZero (w ‘ j)) := by
  have hgDef : ℒₛₑₜ-function₁[V]
      (fun j ↦ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))) := by zdef
  have hgMap : ∀ j ∈ N,
      realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V)) ∈ ℘ (reals : V) :=
    fun _ _ ↦ mem_power_iff.mpr (fun _ hx ↦ (mem_realHalfOpenInterval.mp hx).1)
  have hwDef : ℒₛₑₜ-function₁[V]
      (fun j ↦ μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)))) := by zdef
  have hwMap : ∀ j ∈ N,
      μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V))) ∈ (reals : V) :=
    fun j hj ↦ realHalfOpenInterval_mass_mem_reals hMass
      (endpoint_interval_mem ha hb hj ((mem_two_iff _).mpr (Or.inr rfl)))
  let g := graphOfDefinable N (℘ (reals : V))
    (fun j ↦ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))) hgDef
  let w := graphOfDefinable N (reals : V)
    (fun j ↦ μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V)))) hwDef
  have hg : g ∈ (℘ (reals : V)) ^ N := graphOfDefinable_mem_function hgDef hgMap
  have hw : w ∈ (reals : V) ^ N := graphOfDefinable_mem_function hwDef hwMap
  have hW : ∀ j ∈ N,
      w ‘ j = μ ‘ (realHalfOpenInterval ((a ‘ j) ‘ (1 : V)) ((b ‘ j) ‘ (1 : V))) :=
    fun _ hj ↦ value_graphOfDefinable hwDef hwMap hj
  refine ⟨g, hg, w, hw, fun _ hj ↦ value_graphOfDefinable hgDef hgMap hj, hW, ?_⟩
  intro j hj
  rw [hW j hj]
  exact (zero_extendedNonnegativeRealLE (hμ.value_mem
    (fun _ hx ↦ (mem_realHalfOpenInterval.mp hx).1))).to_realLE (hwMap j hj)

private noncomputable def incidenceColumn (R K j : V) : V :=
  {i ∈ K ; ⟨i, j⟩ₖ ∈ R}

private noncomputable def coefficientLevel (α K r : V) : V :=
  {i ∈ K ; realLE r (α ‘ i)}

private theorem coefficient_sequence_definable (P N : V) :
    ℒₛₑₜ-function₁[V] (fun i ↦ (P ‘ i) ‘ N) :=
  Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := value) (.const P) (.projection 0)) (.const N)

/-- Concrete finite rectangle-cover weak-type Markov bound. -/
theorem IsOuterMeasureOn.realPlane_finiteRectangle_section_level_volume_bound
    {μ a b N c p r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hp : IsRealPartialSumSequence c p)
    (hCosts : ∀ j ∈ N, c ‘ j = realBoxVolume (2 : V) (a ‘ j) (b ‘ j))
    (hr : realLT realZero r) :
    realLE (realMul r (μ ‘ (realPlaneSectionLevelCoordinates μ
      (realPlaneFiniteRectangleUnion a b N) r))) (p ‘ N) := by
  classical
  obtain ⟨C, hC, K, hK, f, hf, hCells, hCellSub, hDisjoint, hBaseSupports, hConstant, _⟩ :=
    exists_realPlaneFiniteRectangle_indexed_base_grid hN ha hb
  obtain ⟨g, _, w, _, hBaseVal, hWeightVal, hWeightNonneg⟩ :=
    exists_realPlane_rectangle_base_height_data hμ hMass ha hb
  obtain ⟨T, _, P, _, hHeightRows⟩ :=
    hμ.exists_realPlaneFiniteRectangle_height_rows hMass hN ha hb (IsFinite.of_mem_ω hK) f
  have hαDef := coefficient_sequence_definable P N
  have hαMap : ∀ i ∈ K, (P ‘ i) ‘ N ∈ (reals : V) := fun i hi ↦
    range_subset_of_mem_function (hHeightRows i hi).1.2.1 _
      (value_mem_range (hHeightRows i hi).1.2.1 hN)
  let α := graphOfDefinable K (reals : V) (fun i ↦ (P ‘ i) ‘ N) hαDef
  have hα : α ∈ (reals : V) ^ K := graphOfDefinable_mem_function hαDef hαMap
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
    · have hR : ⟨i, j⟩ₖ ∉ R :=
        fun hh ↦ hIn (mem_realPlaneFiniteRectangleIncidence.mp hh).2.2
      have hNotAct :
          ¬ (j ∈ N ∧ f ‘ i ⊆ realHalfOpenInterval ((a ‘ j) ‘ (0 : V)) ((b ‘ j) ‘ (0 : V))) :=
        fun hh ↦ hIn hh.2
      simp only [hNotAct, hR, ↓reduceIte]
  have hSupports : ∀ j ∈ N, g ‘ j = ⋃ˢ (image f (incidenceColumn R K j)) := by
    intro j hj
    rw [hBaseVal j hj, hBaseSupports j hj]
    congr 2
    ext i
    simp only [incidenceColumn, mem_sep_iff]
    exact ⟨fun hi ↦ ⟨hi.1, mem_realPlaneFiniteRectangleIncidence.mpr ⟨hi.1, hj, hi.2⟩⟩,
      fun hi ↦ ⟨hi.1, (mem_realPlaneFiniteRectangleIncidence.mp hi.2).2.2⟩⟩
  have hWeightedCosts : ∀ j ∈ N, c ‘ j = realMul (w ‘ j) (μ ‘ (g ‘ j)) := by
    intro j hj
    rw [hCosts j hj, hWeightVal j hj, hBaseVal j hj]
    exact realPlaneRectangle_volume_eq_height_mul_base_mass hMass
      (range_subset_of_mem_function ha _ (value_mem_range ha hj))
      (range_subset_of_mem_function hb _ (value_mem_range hb hj))
  have hMarkov := hμ.finite_grid_simple_markov hf hp hK hN
    (fun i hi ↦ hIntervals _ (hCells i hi)) hDisjoint
    (fun i hi ↦ realHalfOpenInterval_mass_mem_reals hMass (hCells i hi)) hWeightNonneg
    (fun i hi ↦ (hHeightRows i hi).1) hEntries hTotals hSupports hWeightedCosts hr
  let S : V := ⋃ˢ (image f (coefficientLevel α K r))
  have hSC : S ⊆ C := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
    exact hCellSub i (mem_sep_iff.mp hi).1 x ((value_eq_of_kpair_mem hf hiD).symm ▸ hxD)
  have hLevelSub :
      realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r ⊆ S := by
    intro x hx
    obtain ⟨_, hLevel⟩ := mem_realPlaneSectionLevelCoordinates.mp hx
    have hSectionNe : realPlaneVerticalSection (realPlaneFiniteRectangleUnion a b N) x ≠ ∅ := by
      intro hEmpty
      rw [hEmpty, hμ.2.1] at hLevel
      exact realLT_not_reverse_realLE hr (hLevel.to_realLE realZero_mem_reals)
    obtain ⟨y, hy⟩ := ne_empty_iff_isNonempty.mp hSectionNe
    obtain ⟨j, hj, hxBase, _⟩ := mem_realPlaneVerticalSection_finiteRectangleUnion.mp hy
    have hxg : x ∈ g ‘ j := (hBaseVal j hj).symm ▸ hxBase
    rw [hSupports j hj] at hxg
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hxg
    obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
    have hiK := (mem_sep_iff.mp hi).1
    have hxCell : x ∈ f ‘ i := (value_eq_of_kpair_mem hf hiD).symm ▸ hxD
    rw [hConstant i hiK x hxCell] at hLevel
    have hColumnBound := (hHeightRows i hiK).2.2
    rw [← hTotals i hiK] at hColumnBound
    have hThreshold := (extendedNonnegativeRealLE_trans hLevel hColumnBound).to_realLE
      (range_subset_of_mem_function hα _ (value_mem_range hα hiK))
    exact mem_sUnion_iff.mpr
      ⟨D, mem_image_iff.mpr ⟨i, mem_sep_iff.mpr ⟨hiK, hThreshold⟩, hiD⟩, hxD⟩
  have hCX := realHalfOpenIntervals_isSemiring.1 C hC
  exact (hμ.realMass_mul_le_of_subset
    (show realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r ⊆
      (reals : V) from sep_subset)
    (subset_trans hSC hCX) hLevelSub
    (hμ.value_real_of_subset_finite hCX hSC (realHalfOpenInterval_mass_mem_reals hMass hC))
    hr hMarkov).2

/-- Bundled finite rectangle-cover estimate with measurability and finiteness of stage levels. -/
theorem IsOuterMeasureOn.realPlane_finiteRectangle_section_level_estimate
    {μ a b N c p r : V} (hμ : IsOuterMeasureOn μ (reals : V))
    (hIntervals : ∀ I ∈ (realHalfOpenIntervals : V), IsOuterMeasureMeasurable μ reals I)
    (hMass : ∀ l ∈ (reals : V), ∀ u ∈ (reals : V),
      μ ‘ (realHalfOpenInterval l u) = realHalfOpenSideLength l u)
    (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (2 : V) ^ N)
    (hb : b ∈ realCoordinateSpace (2 : V) ^ N)
    (hp : IsRealPartialSumSequence c p)
    (hCosts : ∀ j ∈ N, c ‘ j = realBoxVolume (2 : V) (a ‘ j) (b ‘ j))
    (hr : realLT realZero r) :
    IsOuterMeasureMeasurable μ reals
      (realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r) ∧
    μ ‘ (realPlaneSectionLevelCoordinates μ (realPlaneFiniteRectangleUnion a b N) r) ∈
      (reals : V) ∧
    realLE (realMul r (μ ‘ (realPlaneSectionLevelCoordinates μ
      (realPlaneFiniteRectangleUnion a b N) r))) (p ‘ N) :=
  ⟨hμ.realPlane_finiteRectangle_section_level_measurable hIntervals hN ha hb hr,
    hμ.realPlane_finiteRectangle_section_level_value_real hMass hN ha hb hr,
    hμ.realPlane_finiteRectangle_section_level_volume_bound hIntervals hMass hN ha hb hp hCosts hr⟩

end FFL.FirstOrder.SetTheory
