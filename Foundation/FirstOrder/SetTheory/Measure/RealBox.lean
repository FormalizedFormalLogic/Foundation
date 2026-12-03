module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Measure.RealIntervals
public import Foundation.FirstOrder.SetTheory.Measure.RealProducts
public import Foundation.FirstOrder.SetTheory.Measure.Semiring

/-!
# Finite-Dimensional Half-Open Real Boxes and Box Volume

This file develops the finite-dimensional half-open box semiring in `ℝⁿ` and the
elementary box-volume assignment inside `𝗭𝗙`:

- first-failure difference decomposition (`realBoxFirstFailurePiece`,
  `mem_realBox_difference_iff_firstFailure`, `realBoxFirstFailurePiece_disjoint`),
- coordinate-restricted boxes (`realCoordinateConstraint`,
  `exists_realHalfOpenBox_coordinateRestriction`, `realHalfOpenBoxes_coordinateRestriction_mem`),
- lower and upper failure slabs (`realBoxLowerFailure`, `realBoxUpperFailure`), yielding
  that `realHalfOpenBoxes n` is a semiring on `realCoordinateSpace n`
  (`realHalfOpenBoxes_isSemiring`) with finite common refinements
  (`exists_realBox_common_refinement`),
- elementary box volume (`HasRealBoxVolume`, `realBoxVolume`), clipped side lengths
  (`realHalfOpenSideLength`), uniqueness of nonempty box endpoints
  (`realHalfOpenBox_endpoints_unique`, `realBoxVolume_eq_of_box_eq`),
- inner closed and outer open volume approximations
  (`exists_realHalfOpenBox_inner_volume_approximation`,
  `exists_realHalfOpenBox_outer_volume_approximation`),
- one-dimensional interval volume (`realLineEmbedding_image_halfOpenInterval`, `realLineBoxVolume`),
- the internal volume function on `realHalfOpenBoxes n` (`HasRealHalfOpenBoxSetVolume`,
  `exists_realHalfOpenBoxVolumeFunction`) and its σ-finiteness
  (`exists_countable_realHalfOpenBox_cover`, `realHalfOpenBoxes_sigmaFinite`),
- coordinate-cut partitions and volume additivity (`realBoxVolume_coordinate_split`,
  `realHalfOpenBox_coordinate_partition`, `realBoxVolume_coordinate_cut`,
  `exists_realHalfOpenBox_coordinate_cut`).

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

/-! ### First-failure difference pieces -/

/-- A difference slab assigned to the first coordinate where the second box fails.
Earlier coordinates satisfy the second box's bounds. -/
noncomputable def realBoxFirstFailurePiece (n a b c d i : V) : V :=
  {x ∈ realHalfOpenBox n a b ;
    x ‘ i ∉ realHalfOpenInterval (c ‘ i) (d ‘ i) ∧
    ∀ j ∈ i, x ‘ j ∈ realHalfOpenInterval (c ‘ j) (d ‘ j)}

@[simp] theorem mem_realBoxFirstFailurePiece {n a b c d i x : V} :
    x ∈ realBoxFirstFailurePiece n a b c d i ↔
      x ∈ realHalfOpenBox n a b ∧
      x ‘ i ∉ realHalfOpenInterval (c ‘ i) (d ‘ i) ∧
      ∀ j ∈ i, x ‘ j ∈ realHalfOpenInterval (c ‘ j) (d ‘ j) := mem_sep_iff

/-- Every difference point has a unique first-failure coordinate. -/
theorem mem_realBox_difference_iff_firstFailure {n a b c d x : V}
    (hn : n ∈ (ω : V)) :
    x ∈ realHalfOpenBox n a b \ realHalfOpenBox n c d ↔
      ∃ i ∈ n, x ∈ realBoxFirstFailurePiece n a b c d i := by
  classical
  constructor
  · intro hx
    obtain ⟨hxAB, hxCD⟩ := mem_sdiff_iff.mp hx
    have hxR := (mem_realHalfOpenBox.mp hxAB).1
    have hBad : ∃ i ∈ n, x ‘ i ∉ realHalfOpenInterval (c ‘ i) (d ‘ i) := by
      by_contra h
      apply hxCD
      exact mem_realHalfOpenBox.mpr ⟨hxR, fun i hi ↦ by
        by_contra hBad; exact h ⟨i, hi, hBad⟩⟩
    obtain ⟨k, hk, hkBad⟩ := hBad
    obtain ⟨i, ⟨hi, hiBad⟩, hLeast⟩ := exists_minimal
      (fun i ↦ i ∈ n ∧ x ‘ i ∉ realHalfOpenInterval (c ‘ i) (d ‘ i))
      (by zdef) ⟨⟨k, IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hk)⟩, hk, hkBad⟩
    refine ⟨i.val, hi, mem_realBoxFirstFailurePiece.mpr ⟨hxAB, hiBad, ?_⟩⟩
    intro j hj
    by_contra hjBad
    have hjn : j ∈ n := (IsOrdinal.nat hn).transitive _ hi _ hj
    have hij := hLeast ⟨j, IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hjn)⟩ ⟨hjn, hjBad⟩
    exact not_lt_of_ge hij hj
  · rintro ⟨i, hi, hx⟩
    obtain ⟨hxAB, hBad, _⟩ := mem_realBoxFirstFailurePiece.mp hx
    exact mem_sdiff_iff.mpr ⟨hxAB, fun hxCD ↦ hBad ((mem_realHalfOpenBox.mp hxCD).2 i hi)⟩

theorem realBoxFirstFailurePiece_disjoint {n a b c d i j : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) (hj : j ∈ n) (hne : i ≠ j) :
    realBoxFirstFailurePiece n a b c d i ∩ realBoxFirstFailurePiece n a b c d j = ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
    obtain ⟨_, hiBad, hiEarlier⟩ := mem_realBoxFirstFailurePiece.mp hxi
    obtain ⟨_, hjBad, hjEarlier⟩ := mem_realBoxFirstFailurePiece.mp hxj
    rcases IsOrdinal.ω.trichotomy i (IsOrdinal.ω.transitive _ hn _ hi)
      j (IsOrdinal.ω.transitive _ hn _ hj) with hij | he | hji
    · exact False.elim (hiBad (hjEarlier i hij))
    · exact False.elim (hne he)
    · exact False.elim (hjBad (hiEarlier j hji))
  · intro hx; exact False.elim (not_mem_empty hx)

/-! ### Coordinate constraints and failure splitting -/

/-- Impose interval bounds only on a specified subset of coordinates. -/
noncomputable def realCoordinateConstraint (I J a b : V) : V :=
  {x ∈ realCoordinateSpace I ; ∀ j ∈ J, x ‘ j ∈ realHalfOpenInterval (a ‘ j) (b ‘ j)}

@[simp] theorem mem_realCoordinateConstraint {I J a b x : V} :
    x ∈ realCoordinateConstraint I J a b ↔ x ∈ realCoordinateSpace I ∧
      ∀ j ∈ J, x ‘ j ∈ realHalfOpenInterval (a ‘ j) (b ‘ j) := mem_sep_iff

instance realCoordinateConstraint.definable : ℒₛₑₜ-function₄[V] realCoordinateConstraint := by
  have hd : ℒₛₑₜ-relation₅[V] (fun K I J a b ↦ ∀ x,
    x ∈ K ↔ x ∈ realCoordinateSpace I ∧
      ∀ j ∈ J, x ‘ j ∈ realHalfOpenInterval (a ‘ j) (b ‘ j)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = realCoordinateConstraint (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_realCoordinateConstraint]

/-- Coordinate restrictions preserve boxes: unchanged coordinates keep their old endpoints,
and restricted coordinates take max/min bounds. -/
theorem exists_realHalfOpenBox_coordinateRestriction {I J a b c d : V}
    (hJ : J ⊆ I) (ha : a ∈ realCoordinateSpace I) (hb : b ∈ realCoordinateSpace I)
    (hc : c ∈ realCoordinateSpace I) (hd : d ∈ realCoordinateSpace I) :
    ∃ l ∈ realCoordinateSpace I, ∃ u ∈ realCoordinateSpace I,
      realHalfOpenBox I a b ∩ realCoordinateConstraint I J c d = realHalfOpenBox I l u := by
  classical
  let F : V → V := fun i ↦ if i ∈ J then (a ‘ i) ∪ (c ‘ i) else a ‘ i
  let G : V → V := fun i ↦ if i ∈ J then (b ‘ i) ∩ (d ‘ i) else b ‘ i
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have h : ℒₛₑₜ-relation[V] (fun y i ↦ (i ∈ J ∧ y = (a ‘ i) ∪ (c ‘ i)) ∨
      (i ∉ J ∧ y = a ‘ i)) := by zdef
    apply h.of_iff; intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]; split_ifs <;> simp_all
  have hGd : ℒₛₑₜ-function₁[V] G := by
    have h : ℒₛₑₜ-relation[V] (fun y i ↦ (i ∈ J ∧ y = (b ‘ i) ∩ (d ‘ i)) ∨
      (i ∉ J ∧ y = b ‘ i)) := by zdef
    apply h.of_iff; intro v
    change v 0 = G (v 1) ↔ _
    dsimp [G]; split_ifs <;> simp_all
  have hR {f i : V} (hf : f ∈ realCoordinateSpace I) (hi : i ∈ I) : f ‘ i ∈ (reals : V) :=
    range_subset_of_mem_function hf _ (value_mem_range hf hi)
  have hFMap : ∀ i ∈ I, F i ∈ (reals : V) := fun i hi ↦ by
    dsimp [F]; split_ifs
    · exact real_union_mem_reals (hR ha hi) (hR hc hi)
    · exact hR ha hi
  have hGMap : ∀ i ∈ I, G i ∈ (reals : V) := fun i hi ↦ by
    dsimp [G]; split_ifs
    · exact real_inter_mem_reals (hR hb hi) (hR hd hi)
    · exact hR hb hi
  let l := graphOfDefinable I (reals : V) F hFd
  let u := graphOfDefinable I (reals : V) G hGd
  have hl : l ∈ realCoordinateSpace I := graphOfDefinable_mem_function hFd hFMap
  have hu : u ∈ realCoordinateSpace I := graphOfDefinable_mem_function hGd hGMap
  have hlv i hi : l ‘ i = F i := value_graphOfDefinable hFd hFMap hi
  have huv i hi : u ‘ i = G i := value_graphOfDefinable hGd hGMap hi
  have hCoord (x i : V) (hi : i ∈ I) :
      x ‘ i ∈ realHalfOpenInterval (l ‘ i) (u ‘ i) ↔
      x ‘ i ∈ realHalfOpenInterval (a ‘ i) (b ‘ i) ∧
        (i ∈ J → x ‘ i ∈ realHalfOpenInterval (c ‘ i) (d ‘ i)) := by
    rw [hlv i hi, huv i hi]
    by_cases hiJ : i ∈ J
    · simp only [F, G, hiJ, ↓reduceIte, ← realHalfOpenInterval_inter
        (hR ha hi) (hR hb hi) (hR hc hi) (hR hd hi), mem_inter_iff, true_implies]
    · simp only [F, G, hiJ, ↓reduceIte, false_implies, and_true]
  refine ⟨l, hl, u, hu, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxB, hxC⟩ := mem_inter_iff.mp hx
    obtain ⟨hxR, hxAB⟩ := mem_realHalfOpenBox.mp hxB
    have hxCD := (mem_realCoordinateConstraint.mp hxC).2
    exact mem_realHalfOpenBox.mpr ⟨hxR, fun i hi ↦
      (hCoord x i hi).mpr ⟨hxAB i hi, fun hiJ ↦ hxCD i hiJ⟩⟩
  · intro hx
    obtain ⟨hxR, hxLU⟩ := mem_realHalfOpenBox.mp hx
    exact mem_inter_iff.mpr ⟨mem_realHalfOpenBox.mpr ⟨hxR,
      fun i hi ↦ ((hCoord x i hi).mp (hxLU i hi)).1⟩,
      mem_realCoordinateConstraint.mpr ⟨hxR, fun i hi ↦
        ((hCoord x i (hJ i hi)).mp (hxLU i (hJ i hi))).2 hi⟩⟩

theorem realHalfOpenBoxes_coordinateRestriction_mem {I J K c d : V}
    (hJ : J ⊆ I) (hK : K ∈ realHalfOpenBoxes I)
    (hc : c ∈ realCoordinateSpace I) (hd : d ∈ realCoordinateSpace I) :
    K ∩ realCoordinateConstraint I J c d ∈ realHalfOpenBoxes I := by
  rcases mem_realHalfOpenBoxes.mp hK with rfl | ⟨a, ha, b, hb, rfl⟩
  · simpa only [empty_inter] using realHalfOpenBoxes_empty_mem I
  obtain ⟨l, hl, u, hu, hEq⟩ := exists_realHalfOpenBox_coordinateRestriction hJ ha hb hc hd
  exact mem_realHalfOpenBoxes.mpr (Or.inr ⟨l, hl, u, hu, hEq⟩)

/-- Lower part of the first-failure slab at coordinate `i`. -/
noncomputable def realBoxLowerFailure (n a b c d i : V) : V :=
  (realHalfOpenBox n a b ∩ realCoordinateConstraint n i c d) ∩
    realCoordinateConstraint n {i} a c

/-- Upper part of the first-failure slab at coordinate `i`. -/
noncomputable def realBoxUpperFailure (n a b c d i : V) : V :=
  (realHalfOpenBox n a b ∩ realCoordinateConstraint n i c d) ∩
    realCoordinateConstraint n {i} d b

theorem mem_realCoordinateConstraint_singleton {n a b i x : V} :
    x ∈ realCoordinateConstraint n {i} a b ↔ x ∈ realCoordinateSpace n ∧
      x ‘ i ∈ realHalfOpenInterval (a ‘ i) (b ‘ i) := by
  simp [mem_realCoordinateConstraint]

theorem mem_realBoxLowerFailure {n a b c d i x : V} (hi : i ∈ n) :
    x ∈ realBoxLowerFailure n a b c d i ↔
      x ∈ realHalfOpenBox n a b ∧
      (∀ j ∈ i, x ‘ j ∈ realHalfOpenInterval (c ‘ j) (d ‘ j)) ∧ realLT (x ‘ i) (c ‘ i) := by
  simp only [realBoxLowerFailure, mem_inter_iff]
  rw [mem_realCoordinateConstraint_singleton]
  simp only [mem_realCoordinateConstraint]
  constructor
  · rintro ⟨⟨hx, ⟨_, hEarlier⟩⟩, ⟨_, hAt⟩⟩
    exact ⟨hx, hEarlier, (mem_realHalfOpenInterval.mp hAt).2.2⟩
  · rintro ⟨hx, hEarlier, hAt⟩
    obtain ⟨hxR, hCoords⟩ := mem_realHalfOpenBox.mp hx
    exact ⟨⟨hx, hxR, hEarlier⟩, hxR, mem_realHalfOpenInterval.mpr
      ⟨(hCoords i hi |> mem_realHalfOpenInterval.mp).1,
        (hCoords i hi |> mem_realHalfOpenInterval.mp).2.1, hAt⟩⟩

theorem mem_realBoxUpperFailure {n a b c d i x : V} (hi : i ∈ n) :
    x ∈ realBoxUpperFailure n a b c d i ↔
      x ∈ realHalfOpenBox n a b ∧
      (∀ j ∈ i, x ‘ j ∈ realHalfOpenInterval (c ‘ j) (d ‘ j)) ∧ realLE (d ‘ i) (x ‘ i) := by
  simp only [realBoxUpperFailure, mem_inter_iff]
  rw [mem_realCoordinateConstraint_singleton]
  simp only [mem_realCoordinateConstraint]
  constructor
  · rintro ⟨⟨hx, ⟨_, hEarlier⟩⟩, ⟨_, hAt⟩⟩
    exact ⟨hx, hEarlier, (mem_realHalfOpenInterval.mp hAt).2.1⟩
  · rintro ⟨hx, hEarlier, hAt⟩
    obtain ⟨hxR, hCoords⟩ := mem_realHalfOpenBox.mp hx
    exact ⟨⟨hx, hxR, hEarlier⟩, hxR, mem_realHalfOpenInterval.mpr
      ⟨(hCoords i hi |> mem_realHalfOpenInterval.mp).1, hAt,
        (hCoords i hi |> mem_realHalfOpenInterval.mp).2.2⟩⟩

theorem realBoxFailure_sides_mem {n a b c d i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n)
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hc : c ∈ realCoordinateSpace n) (hd : d ∈ realCoordinateSpace n) :
    realBoxLowerFailure n a b c d i ∈ realHalfOpenBoxes n ∧
      realBoxUpperFailure n a b c d i ∈ realHalfOpenBoxes n := by
  have hiSub : i ⊆ n := (IsOrdinal.nat hn).transitive _ hi
  have hSingle : ({i} : V) ⊆ n := by
    intro j hj
    have he : j = i := by simpa using hj
    subst j
    exact hi
  have hBase : realHalfOpenBox n a b ∈ realHalfOpenBoxes n :=
    mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)
  have hPrefix := realHalfOpenBoxes_coordinateRestriction_mem hiSub hBase hc hd
  exact ⟨realHalfOpenBoxes_coordinateRestriction_mem hSingle hPrefix ha hc,
    realHalfOpenBoxes_coordinateRestriction_mem hSingle hPrefix hd hb⟩

theorem realBoxFirstFailurePiece_eq_sides {n a b c d i : V} (hi : i ∈ n)
    (hc : c ∈ realCoordinateSpace n) (hd : d ∈ realCoordinateSpace n) :
    realBoxFirstFailurePiece n a b c d i =
      realBoxLowerFailure n a b c d i ∪ realBoxUpperFailure n a b c d i := by
  ext x
  simp only [mem_realBoxFirstFailurePiece, mem_union_iff,
    mem_realBoxLowerFailure hi, mem_realBoxUpperFailure hi]
  constructor
  · rintro ⟨hx, hBad, hEarlier⟩
    have hxR := (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 i hi)).1
    have hcR := range_subset_of_mem_function hc _ (value_mem_range hc hi)
    have hdR := range_subset_of_mem_function hd _ (value_mem_range hd hi)
    by_cases hcx : realLE (c ‘ i) (x ‘ i)
    · exact Or.inr ⟨hx, hEarlier, realLE_of_not_reverse_realLT hdR hxR
        (fun hxd ↦ hBad (mem_realHalfOpenInterval.mpr ⟨hxR, hcx, hxd⟩))⟩
    · exact Or.inl ⟨hx, hEarlier, realLT_of_not_reverse_realLE hxR hcR hcx⟩
  · intro hx
    rcases hx with ⟨hx, hEarlier, hLower⟩ | ⟨hx, hEarlier, hUpper⟩
    · exact ⟨hx, fun h ↦ realLT_not_reverse_realLE hLower
        (mem_realHalfOpenInterval.mp h).2.1, hEarlier⟩
    · exact ⟨hx, fun h ↦ realLT_not_reverse_realLE
        (mem_realHalfOpenInterval.mp h).2.2 hUpper, hEarlier⟩

theorem realBoxFailure_sides_disjoint {n a b c d i : V} (hi : i ∈ n)
    (hcd : realLT (c ‘ i) (d ‘ i)) :
    realBoxLowerFailure n a b c d i ∩ realBoxUpperFailure n a b c d i = ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hL, hU⟩ := mem_inter_iff.mp hx
    have hLower := (mem_realBoxLowerFailure hi |>.mp hL).2.2
    have hUpper := (mem_realBoxUpperFailure hi |>.mp hU).2.2
    exact False.elim (realLT_not_reverse_realLE hLower
      (realLE_trans (realLE_of_realLT hcd) hUpper))
  · intro hx; exact False.elim (not_mem_empty hx)

/-! ### Semiring structure and common refinements -/

private theorem finite_function_range {I Y f : V} (hI : IsFinite I) (hf : f ∈ Y ^ I) :
    IsFinite (range f) := by
  have he : image f I = range f := by
    ext y
    simp only [mem_image_iff, mem_range_iff]
    exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, (mem_of_mem_functions hf hi).1, hi⟩⟩
  rw [← he]
  exact hI.image_of_mem_function hf (subset_refl I)

theorem realHalfOpenBox_difference_partition {n a b c d : V} (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hc : c ∈ realCoordinateSpace n) (hd : d ∈ realCoordinateSpace n) :
    ∃ H, H ⊆ realHalfOpenBoxes n ∧ IsFinite H ∧
      ⋃ˢ H = realHalfOpenBox n a b \ realHalfOpenBox n c d ∧
      ∀ D ∈ H, ∀ E ∈ H, D ≠ E → D ∩ E = ∅ := by
  classical
  by_cases hValid : ∀ i ∈ n, realLT (c ‘ i) (d ‘ i)
  · let L := fun i ↦ realBoxLowerFailure n a b c d i
    let U := fun i ↦ realBoxUpperFailure n a b c d i
    have hLd : ℒₛₑₜ-function₁[V] L := by
      change ℒₛₑₜ-function₁[V] (fun i ↦
        (realHalfOpenBox n a b ∩ realCoordinateConstraint n i c d) ∩
          realCoordinateConstraint n {i} a c)
      zdef
    have hUd : ℒₛₑₜ-function₁[V] U := by
      change ℒₛₑₜ-function₁[V] (fun i ↦
        (realHalfOpenBox n a b ∩ realCoordinateConstraint n i c d) ∩
          realCoordinateConstraint n {i} d b)
      zdef
    have hLMap : ∀ i ∈ n, L i ∈ realHalfOpenBoxes n :=
      fun i hi ↦ (realBoxFailure_sides_mem hn hi ha hb hc hd).1
    have hUMap : ∀ i ∈ n, U i ∈ realHalfOpenBoxes n :=
      fun i hi ↦ (realBoxFailure_sides_mem hn hi ha hb hc hd).2
    let g := graphOfDefinable n (realHalfOpenBoxes n) L hLd
    let h := graphOfDefinable n (realHalfOpenBoxes n) U hUd
    have hg : g ∈ realHalfOpenBoxes n ^ n := graphOfDefinable_mem_function hLd hLMap
    have hh : h ∈ realHalfOpenBoxes n ^ n := graphOfDefinable_mem_function hUd hUMap
    have hgv i hi : g ‘ i = L i := value_graphOfDefinable hLd hLMap hi
    have hhv i hi : h ‘ i = U i := value_graphOfDefinable hUd hUMap hi
    let H := range g ∪ range h
    have hIndex : ∀ D ∈ H, ∃ i ∈ n, D = L i ∨ D = U i := by
      intro D hD
      rcases mem_union_iff.mp hD with hD | hD
      · obtain ⟨i, hiD⟩ := mem_range_iff.mp hD
        have hi := (mem_of_mem_functions hg hiD).1
        exact ⟨i, hi, Or.inl ((value_eq_of_kpair_mem hg hiD).symm.trans (hgv i hi))⟩
      · obtain ⟨i, hiD⟩ := mem_range_iff.mp hD
        have hi := (mem_of_mem_functions hh hiD).1
        exact ⟨i, hi, Or.inr ((value_eq_of_kpair_mem hh hiD).symm.trans (hhv i hi))⟩
    have hInside {D i : V} (hi : i ∈ n) (hSide : D = L i ∨ D = U i) :
        D ⊆ realBoxFirstFailurePiece n a b c d i := by
      intro x hx
      rw [realBoxFirstFailurePiece_eq_sides hi hc hd]
      apply mem_union_iff.mpr
      rcases hSide with he | he
      · left; change x ∈ L i; rw [← he]; exact hx
      · right; change x ∈ U i; rw [← he]; exact hx
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · intro D hD
      exact (mem_union_iff.mp hD).elim
        (range_subset_of_mem_function hg D) (range_subset_of_mem_function hh D)
    · exact (finite_function_range (IsFinite.of_mem_ω hn) hg).union
        (finite_function_range (IsFinite.of_mem_ω hn) hh)
    · ext x
      constructor
      · intro hx
        obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
        obtain ⟨i, hi, hSide⟩ := hIndex D hD
        exact (mem_realBox_difference_iff_firstFailure hn).mpr
          ⟨i, hi, hInside hi hSide x hxD⟩
      · intro hx
        obtain ⟨i, hi, hxPiece⟩ := (mem_realBox_difference_iff_firstFailure hn).mp hx
        rw [realBoxFirstFailurePiece_eq_sides hi hc hd] at hxPiece
        rcases mem_union_iff.mp hxPiece with hxL | hxU
        · exact mem_sUnion_iff.mpr ⟨L i, mem_union_iff.mpr
            (Or.inl ((hgv i hi) ▸ value_mem_range hg hi)), hxL⟩
        · exact mem_sUnion_iff.mpr ⟨U i, mem_union_iff.mpr
            (Or.inr ((hhv i hi) ▸ value_mem_range hh hi)), hxU⟩
    · intro D hD E hE hne
      obtain ⟨i, hi, hDSide⟩ := hIndex D hD
      obtain ⟨j, hj, hESide⟩ := hIndex E hE
      by_cases hij : i = j
      · subst j
        rcases hDSide with rfl | rfl <;> rcases hESide with rfl | rfl
        · exact False.elim (hne rfl)
        · exact realBoxFailure_sides_disjoint hi (hValid i hi)
        · rw [inter_comm]; exact realBoxFailure_sides_disjoint hi (hValid i hi)
        · exact False.elim (hne rfl)
      · ext x
        constructor
        · intro hx
          obtain ⟨hxD, hxE⟩ := mem_inter_iff.mp hx
          have hz := mem_inter_iff.mpr ⟨hInside hi hDSide x hxD, hInside hj hESide x hxE⟩
          rw [realBoxFirstFailurePiece_disjoint hn hi hj hij] at hz
          exact False.elim (not_mem_empty hz)
        · intro hx; exact False.elim (not_mem_empty hx)
  · have hBad : ∃ i ∈ n, ¬ realLT (c ‘ i) (d ‘ i) := by
      by_contra h
      apply hValid
      intro i hi
      by_contra hBad
      exact h ⟨i, hi, hBad⟩
    obtain ⟨i, hi, hiBad⟩ := hBad
    rw [realHalfOpenBox_eq_empty_of_bad_coordinate hi hiBad, sdiff_empty]
    refine ⟨{realHalfOpenBox n a b}, ?_, IsFinite.singleton _, ?_, ?_⟩
    · intro D hD
      have he : D = realHalfOpenBox n a b := by simpa using hD
      rw [he]
      exact mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)
    · ext x; simp
    · intro D hD E hE hne
      have hD' : D = realHalfOpenBox n a b := by simpa using hD
      have hE' : E = realHalfOpenBox n a b := by simpa using hE
      exact False.elim (hne (hD'.trans hE'.symm))

/-- Bounded half-open boxes in every finite dimension form a semiring, including dimension zero. -/
theorem realHalfOpenBoxes_isSemiring {n : V} (hn : n ∈ (ω : V)) :
    IsSemiringOfSubsetsOn (realHalfOpenBoxes n) (realCoordinateSpace n) := by
  refine ⟨?_, realHalfOpenBoxes_empty_mem n, fun _ hK _ hL ↦
    realHalfOpenBoxes_inter_mem hK hL, ?_⟩
  · intro K hK
    rcases mem_realHalfOpenBoxes.mp hK with rfl | ⟨a, _, b, _, rfl⟩
    · exact empty_subset _
    · exact realHalfOpenBox_subset_space n a b
  · intro K hK M hM
    rcases mem_realHalfOpenBoxes.mp hK with rfl | ⟨a, ha, b, hb, rfl⟩
    · refine ⟨∅, empty_subset _, IsFinite.of_mem_ω zero_mem_ω, ?_, ?_⟩
      · ext x; simp
      · intro D hD; exact False.elim (not_mem_empty hD)
    rcases mem_realHalfOpenBoxes.mp hM with rfl | ⟨c, hc, d, hd, rfl⟩
    · refine ⟨{realHalfOpenBox n a b}, ?_, IsFinite.singleton _, ?_, ?_⟩
      · intro D hD
        have he : D = realHalfOpenBox n a b := by simpa using hD
        rw [he]; exact mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)
      · ext x; simp
      · intro D hD E hE hne
        have hD' : D = realHalfOpenBox n a b := by simpa using hD
        have hE' : E = realHalfOpenBox n a b := by simpa using hE
        exact False.elim (hne (hD'.trans hE'.symm))
    exact realHalfOpenBox_difference_partition hn ha hb hc hd

/-- Two finite box partitions of the same set admit a finite disjoint box refinement. -/
theorem exists_realBox_common_refinement {n C H K : V}
    (hH : H ⊆ realHalfOpenBoxes n) (hK : K ⊆ realHalfOpenBoxes n)
    (hHF : IsFinite H) (hKF : IsFinite K) (hHU : ⋃ˢ H = C) (hKU : ⋃ˢ K = C)
    (hHD : ∀ A ∈ H, ∀ E ∈ H, A ≠ E → A ∩ E = ∅)
    (hKD : ∀ A ∈ K, ∀ E ∈ K, A ≠ E → A ∩ E = ∅) :
    ∃ R, R ⊆ realHalfOpenBoxes n ∧ IsFinite R ∧ ⋃ˢ R = C ∧
      (∀ D ∈ R, ∀ F ∈ R, D ≠ F → D ∩ F = ∅) ∧
      (∀ A ∈ H, ⋃ˢ {D ∈ R ; D ⊆ A} = A) ∧
      (∀ A ∈ K, ⋃ˢ {D ∈ R ; D ⊆ A} = A) := by
  obtain ⟨R, hRB, hRF, hRU, _, hAll, hRD⟩ :=
    exists_finite_partition_common_refinement hH hK hHF hKF
      (fun _ hA _ hE ↦ realHalfOpenBoxes_inter_mem hA hE) hHD hKD
  have hRestriction : ∀ A J, A ⊆ C → ⋃ˢ J = C →
      (∀ E ∈ J, A ∩ E ∈ R) → ⋃ˢ {D ∈ R ; D ⊆ A} = A := by
    intro A J hAC hJU hInter
    ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      exact (mem_sep_iff.mp hD).2 x hxD
    · intro hx
      have hxJ : x ∈ ⋃ˢ J := hJU.symm ▸ hAC x hx
      obtain ⟨E, hE, hxE⟩ := mem_sUnion_iff.mp hxJ
      refine mem_sUnion_iff.mpr ⟨A ∩ E, mem_sep_iff.mpr ⟨hInter E hE, ?_⟩,
        mem_inter_iff.mpr ⟨hx, hxE⟩⟩
      intro y hy
      exact (mem_inter_iff.mp hy).1
  refine ⟨R, hRB, hRF, ?_, hRD, ?_, ?_⟩
  · simpa only [hHU, hKU, inter_self] using hRU
  · intro A hA
    apply hRestriction A K _ hKU (hAll A hA)
    intro x hx
    exact hHU ▸ mem_sUnion_iff.mpr ⟨A, hA, hx⟩
  · intro A hA
    refine hRestriction A H ?_ hHU ?_
    · intro x hx
      exact hKU ▸ mem_sUnion_iff.mpr ⟨A, hA, hx⟩
    · intro E hE
      rw [inter_comm]
      exact hAll E hE A hA

/-! ### Elementary box volume and side lengths -/

/-- Volume is zero for an empty box, otherwise the finite product of side lengths. -/
def HasRealBoxVolume (n a b r : V) : Prop :=
  (realHalfOpenBox n a b = ∅ ∧ r = realZero) ∨
  (realHalfOpenBox n a b ≠ ∅ ∧ ∃ f, f ∈ (reals : V) ^ (ω : V) ∧
    (∀ i ∈ n, f ‘ i = realAdd (b ‘ i) (realNeg (a ‘ i))) ∧ HasRealFiniteProduct f n r)

instance HasRealBoxVolume.definable : ℒₛₑₜ-relation₄[V] HasRealBoxVolume := by
  unfold HasRealBoxVolume realZero; zdef

theorem exists_realBoxVolume {n a b : V} (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n) :
    ∃ r ∈ (reals : V), HasRealBoxVolume n a b r := by
  classical
  by_cases he : realHalfOpenBox n a b = ∅
  · exact ⟨realZero, realZero_mem_reals, Or.inl ⟨he, rfl⟩⟩
  let F := fun i : V ↦ if i ∈ n then realAdd (b ‘ i) (realNeg (a ‘ i)) else realZero
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun r i ↦
        (i ∈ n ∧ r = realAdd (b ‘ i) (realNeg (a ‘ i))) ∨
        (i ∉ n ∧ r = realZero)) := by unfold realZero; zdef
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split_ifs <;> simp_all
  have hInto : ∀ i ∈ (ω : V), F i ∈ (reals : V) := fun i _ ↦ by
    dsimp [F]
    split_ifs with hi
    · exact realAdd_mem_reals
        (range_subset_of_mem_function hb _ (value_mem_range hb hi))
        (realNeg_mem_reals (range_subset_of_mem_function ha _ (value_mem_range ha hi)))
    · exact realZero_mem_reals
  let f := graphOfDefinable (ω : V) (reals : V) F hF
  have hf : f ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hF hInto
  have hfv : ∀ i ∈ n, f ‘ i = realAdd (b ‘ i) (realNeg (a ‘ i)) := by
    intro i hi
    have hiω := IsOrdinal.ω.transitive _ hn _ hi
    rw [value_graphOfDefinable hF hInto hiω]
    simp only [F, hi, ↓reduceIte]
  obtain ⟨r, hr, hprod⟩ := exists_realFiniteProduct hf hn
  exact ⟨r, hr, Or.inr ⟨he, f, hf, hfv, hprod⟩⟩

theorem HasRealBoxVolume.unique {n a b r s : V}
    (hr : HasRealBoxVolume n a b r) (hs : HasRealBoxVolume n a b s) : r = s := by
  rcases hr with ⟨he, rfl⟩ | ⟨hne, f, _, hfv, hn, p, hp, hpr⟩
  · rcases hs with ⟨_, rfl⟩ | ⟨hne, _⟩
    · rfl
    · exact False.elim (hne he)
  · rcases hs with ⟨he, _⟩ | ⟨_, g, _, hgv, _, q, hq, hqs⟩
    · exact False.elim (hne he)
    · exact hpr.symm.trans ((hp.prefix_congr hq hn
        (fun i hi ↦ (hfv i hi).trans (hgv i hi).symm)).trans hqs)

/-- The definable box volume of `realHalfOpenBox n a b`. -/
noncomputable def realBoxVolume (n a b : V) : V :=
  ⋃ˢ {r ∈ (reals : V) ; HasRealBoxVolume n a b r}

instance realBoxVolume.definable : ℒₛₑₜ-function₃[V] realBoxVolume := by
  have hd : ℒₛₑₜ-relation₄[V] (fun z n a b ↦ ∀ x,
      x ∈ z ↔ ∃ r ∈ (reals : V), HasRealBoxVolume n a b r ∧ x ∈ r) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = realBoxVolume (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, realBoxVolume, mem_sUnion_iff, mem_sep_iff]
  constructor
  · intro h x
    rw [h x]
    exact ⟨fun ⟨r, ⟨hr, hv⟩, hx⟩ ↦ ⟨r, hr, hv, hx⟩,
      fun ⟨r, hr, hv, hx⟩ ↦ ⟨r, ⟨hr, hv⟩, hx⟩⟩
  · intro h x
    rw [h x]
    exact ⟨fun ⟨r, hr, hv, hx⟩ ↦ ⟨r, ⟨hr, hv⟩, hx⟩,
      fun ⟨r, ⟨hr, hv⟩, hx⟩ ↦ ⟨r, hr, hv, hx⟩⟩

theorem HasRealBoxVolume.value_eq {n a b r : V} (hr : HasRealBoxVolume n a b r)
    (hrR : r ∈ (reals : V)) : realBoxVolume n a b = r := by
  have he : {s ∈ (reals : V) ; HasRealBoxVolume n a b s} = ({r} : V) := by
    ext s
    simp only [mem_sep_iff, mem_singleton_iff]
    exact ⟨fun h ↦ h.2.unique hr, fun h ↦ h ▸ ⟨hrR, hr⟩⟩
  simp only [realBoxVolume, he, sUnion_singleton_eq]

theorem realBoxVolume_mem_reals {n a b : V} (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n) :
    realBoxVolume n a b ∈ (reals : V) := by
  obtain ⟨r, hr, hv⟩ := exists_realBoxVolume hn ha hb
  rw [hv.value_eq hr]
  exact hr

theorem realBoxVolume_empty {n a b : V} (he : realHalfOpenBox n a b = ∅) :
    realBoxVolume n a b = realZero :=
  HasRealBoxVolume.value_eq (Or.inl ⟨he, rfl⟩) realZero_mem_reals

theorem realBoxVolume_spec {n a b : V} (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n) :
    HasRealBoxVolume n a b (realBoxVolume n a b) := by
  obtain ⟨r, hr, hv⟩ := exists_realBoxVolume hn ha hb
  rw [hv.value_eq hr]
  exact hv

theorem realBoxVolume_nonnegative {n a b : V} (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n) :
    realLE realZero (realBoxVolume n a b) := by
  classical
  rcases realBoxVolume_spec hn ha hb with ⟨_, hv⟩ | ⟨hne, f, _, hfv, _, p, hp, hv⟩
  · rw [hv]
    exact realLE_refl realZero_mem_reals
  · rw [← hv]
    apply hp.prefix_nonnegative hn
    intro i hi
    have hlt : realLT (a ‘ i) (b ‘ i) := by
      by_contra hbad
      exact hne (realHalfOpenBox_eq_empty_of_bad_coordinate hi hbad)
    rw [hfv i hi]
    exact realLE_of_realLT ((realLT_iff_realZero_LT_add_neg hlt.1 hlt.2.1).mp hlt)

/-- The zero-dimensional box is a singleton, so its volume is one. -/
theorem realBoxVolume_zero_dimension {a b : V}
    (ha : a ∈ realCoordinateSpace (0 : V)) (hb : b ∈ realCoordinateSpace (0 : V)) :
    realBoxVolume 0 a b = realOne := by
  have hne : realHalfOpenBox 0 a b ≠ ∅ := by
    have hnon := (realHalfOpenBox_nonempty_iff (b := b) ha).mpr
      (fun i hi ↦ False.elim (not_mem_empty hi))
    intro he
    obtain ⟨x, hx⟩ := hnon
    rw [he] at hx
    exact not_mem_empty hx
  rcases realBoxVolume_spec zero_mem_ω ha hb with ⟨he, _⟩ | ⟨_, f, hf, _, hprod⟩
  · exact False.elim (hne he)
  · exact (HasRealFiniteProduct.zero_iff hf).mp hprod

/-- A zero factor makes the whole finite product zero. -/
theorem IsRealPartialProductSequence.prefix_zero_factor {a p N k : V}
    (hp : IsRealPartialProductSequence a p) (hN : N ∈ (ω : V))
    (hk : k ∈ N) (hZero : a ‘ k = realZero) : p ‘ N = realZero := by
  have h : ∀ n ∈ (ω : V), k ∈ n → p ‘ n = realZero := by
    apply naturalNumber_induction (fun n ↦ k ∈ n → p ‘ n = realZero) (by zdef)
    · intro hk0
      exact False.elim (not_mem_empty hk0)
    · intro n hn ih hks
      rw [hp.2.2.2 n hn]
      rcases mem_succ_iff.mp hks with he | hkn
      · subst he
        rw [hZero, realMul_zero_right
          (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))]
      · rw [ih hkn, realMul_zero_left
          (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))]
  exact h N hN hk

theorem HasRealFiniteProduct.eq_zero_of_zero_factor {a N r k : V}
    (hr : HasRealFiniteProduct a N r) (hk : k ∈ N)
    (hZero : a ‘ k = realZero) : r = realZero := by
  obtain ⟨hN, p, hp, hpr⟩ := hr
  exact hpr.symm.trans (hp.prefix_zero_factor hN hk hZero)

/-- The clipped length of `[a, b)`, including empty intervals and reversed endpoints. -/
noncomputable def realHalfOpenSideLength (a b : V) : V :=
  @ite _ (realLT a b) (Classical.propDecidable _) (realAdd b (realNeg a)) realZero

instance realHalfOpenSideLength.definable : ℒₛₑₜ-function₂[V] realHalfOpenSideLength := by
  have hd : ℒₛₑₜ-relation₃[V] (fun z a b ↦
    (realLT a b ∧ z = realAdd b (realNeg a)) ∨ (¬ realLT a b ∧ z = realZero)) := by
    unfold realZero; zdef
  apply hd.of_iff
  intro v
  change v 0 = realHalfOpenSideLength (v 1) (v 2) ↔ _
  dsimp [realHalfOpenSideLength]
  split_ifs <;> simp_all

theorem realHalfOpenSideLength_mem_reals {a b : V}
    (ha : a ∈ (reals : V)) (hb : b ∈ (reals : V)) :
    realHalfOpenSideLength a b ∈ (reals : V) := by
  unfold realHalfOpenSideLength
  split_ifs
  · exact realAdd_mem_reals hb (realNeg_mem_reals ha)
  · exact realZero_mem_reals

/-- Uniform product formula for box volume using clipped side lengths. -/
theorem realBoxVolume_eq_of_sideLength_product {n a b f r : V}
    (hn : n ∈ (ω : V)) (ha : a ∈ realCoordinateSpace n)
    (hf : f ∈ (reals : V) ^ (ω : V))
    (hTerms : ∀ i ∈ n, f ‘ i = realHalfOpenSideLength (a ‘ i) (b ‘ i))
    (hProduct : HasRealFiniteProduct f n r) : realBoxVolume n a b = r := by
  classical
  have hr : r ∈ (reals : V) := by
    obtain ⟨_, p, hp, hpr⟩ := hProduct
    exact hpr ▸ range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
  by_cases hBounds : ∀ i ∈ n, realLT (a ‘ i) (b ‘ i)
  · have hne : realHalfOpenBox n a b ≠ ∅ := by
      obtain ⟨x, hx⟩ := (realHalfOpenBox_nonempty_iff ha).mpr hBounds
      intro he
      exact not_mem_empty (he ▸ hx)
    apply HasRealBoxVolume.value_eq (Or.inr ⟨hne, f, hf, ?_, hProduct⟩) hr
    intro i hi
    rw [hTerms i hi, realHalfOpenSideLength]
    simp only [hBounds i hi, ↓reduceIte]
  · push Not at hBounds
    obtain ⟨i, hin, hbad⟩ := hBounds
    have he := realHalfOpenBox_eq_empty_of_bad_coordinate hin hbad
    have hz : f ‘ i = realZero := by
      rw [hTerms i hin, realHalfOpenSideLength]
      simp only [hbad, ↓reduceIte]
    rw [realBoxVolume_empty he, hProduct.eq_zero_of_zero_factor hin hz]

/-- An internal sequence of clipped side lengths and its running products. -/
theorem exists_realBoxSideLengthSequence {n a b : V}
    (hn : n ∈ (ω : V)) (ha : a ∈ realCoordinateSpace n)
    (hb : b ∈ realCoordinateSpace n) :
    ∃ f p, IsRealPartialProductSequence f p ∧
      (∀ i ∈ n, f ‘ i = realHalfOpenSideLength (a ‘ i) (b ‘ i)) ∧
      p ‘ n = realBoxVolume n a b := by
  classical
  let F := fun i : V ↦ if i ∈ n then realHalfOpenSideLength (a ‘ i) (b ‘ i) else realZero
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ n ∧ z = realHalfOpenSideLength (a ‘ i) (b ‘ i)) ∨
      (i ∉ n ∧ z = realZero)) := by unfold realZero; zdef
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split_ifs <;> simp_all
  have hFMap : ∀ i ∈ (ω : V), F i ∈ (reals : V) := fun i _ ↦ by
    dsimp [F]
    split_ifs with hi
    · exact realHalfOpenSideLength_mem_reals
        (range_subset_of_mem_function ha _ (value_mem_range ha hi))
        (range_subset_of_mem_function hb _ (value_mem_range hb hi))
    · exact realZero_mem_reals
  let f := graphOfDefinable (ω : V) (reals : V) F hF
  have hf : f ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hF hFMap
  have hfv : ∀ i ∈ n, f ‘ i = realHalfOpenSideLength (a ‘ i) (b ‘ i) := fun i hi ↦ by
    simpa only [F, hi, ↓reduceIte] using
      value_graphOfDefinable hF hFMap (IsOrdinal.ω.transitive _ hn _ hi)
  obtain ⟨p, hp⟩ := exists_realPartialProductSequence hf
  exact ⟨f, p, hp, hfv,
    (realBoxVolume_eq_of_sideLength_product hn ha hf hfv ⟨hn, p, hp, rfl⟩).symm⟩

/-- Extending a box by one coordinate multiplies its volume by the clipped length
of that coordinate. -/
theorem realBoxVolume_successor_of_prefix {n a b c d : V}
    (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace (succ n)) (hb : b ∈ realCoordinateSpace (succ n))
    (hc : c ∈ realCoordinateSpace n)
    (hLower : ∀ i ∈ n, c ‘ i = a ‘ i) (hUpper : ∀ i ∈ n, d ‘ i = b ‘ i) :
    realBoxVolume (succ n) a b =
      realMul (realBoxVolume n c d) (realHalfOpenSideLength (a ‘ n) (b ‘ n)) := by
  obtain ⟨f, p, hp, hfv, hVolume⟩ := exists_realBoxSideLengthSequence (ω_succ_closed hn) ha hb
  have hPrefix : realBoxVolume n c d = p ‘ n :=
    realBoxVolume_eq_of_sideLength_product hn hc hp.1 (by
      intro i hi
      rw [hLower i hi, hUpper i hi]
      exact hfv i (mem_succ_iff.mpr (Or.inr hi))) ⟨hn, p, hp, rfl⟩
  rw [← hVolume, hp.2.2.2 n hn, hPrefix, hfv n (mem_succ_self n)]

/-! ### Uniqueness of endpoints and representation invariance -/

private theorem function_eq_of_values {I Y f g : V} (hf : f ∈ Y ^ I) (hg : g ∈ Y ^ I)
    (h : ∀ i ∈ I, f ‘ i = g ‘ i) : f = g := by
  apply function_ext hf hg
  intro i hi y _ hiy
  obtain ⟨z, _, hiz⟩ := exists_of_mem_function hg i hi
  have he : z = y := (value_eq_of_kpair_mem hg hiz).symm.trans
    ((h i hi).symm.trans (value_eq_of_kpair_mem hf hiy))
  exact he ▸ hiz

/-- Every value in a coordinate interval occurs as that coordinate of a box point. -/
theorem exists_realHalfOpenBox_coordinate {I a b i t : V}
    (ha : a ∈ realCoordinateSpace I) (hi : i ∈ I)
    (hBounds : ∀ j ∈ I, realLT (a ‘ j) (b ‘ j))
    (ht : t ∈ realHalfOpenInterval (a ‘ i) (b ‘ i)) :
    ∃ x ∈ realHalfOpenBox I a b, x ‘ i = t := by
  classical
  let F := fun j : V ↦ if j = i then t else a ‘ j
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun r j ↦
        (j = i ∧ r = t) ∨ (j ≠ i ∧ r = a ‘ j)) := by zdef
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split_ifs <;> simp_all
  have hInto : ∀ j ∈ I, F j ∈ (reals : V) := fun j hj ↦ by
    dsimp [F]
    split_ifs
    · exact (mem_realHalfOpenInterval.mp ht).1
    · exact range_subset_of_mem_function ha _ (value_mem_range ha hj)
  let x := graphOfDefinable I (reals : V) F hF
  have hx : x ∈ realCoordinateSpace I := graphOfDefinable_mem_function hF hInto
  have hxv : ∀ j ∈ I, x ‘ j = F j := fun j hj ↦ value_graphOfDefinable hF hInto hj
  refine ⟨x, mem_realHalfOpenBox.mpr ⟨hx, ?_⟩, ?_⟩
  · intro j hj
    rw [hxv j hj]
    dsimp [F]
    split_ifs with he
    · subst j; exact ht
    · exact mem_realHalfOpenInterval.mpr
        ⟨(hBounds j hj).1, realLE_refl (hBounds j hj).1, hBounds j hj⟩
  · rw [hxv i hi]
    simp only [F, ↓reduceIte]

/-- Nonempty half-open boxes uniquely determine both endpoint tuples. -/
theorem realHalfOpenBox_endpoints_unique {I a b c d : V}
    (ha : a ∈ realCoordinateSpace I) (hb : b ∈ realCoordinateSpace I)
    (hc : c ∈ realCoordinateSpace I) (hd : d ∈ realCoordinateSpace I)
    (hne : realHalfOpenBox I a b ≠ ∅)
    (he : realHalfOpenBox I a b = realHalfOpenBox I c d) : a = c ∧ b = d := by
  classical
  have hAB : ∀ i ∈ I, realLT (a ‘ i) (b ‘ i) := by
    intro i hi
    by_contra hbad
    exact hne (realHalfOpenBox_eq_empty_of_bad_coordinate hi hbad)
  have hCD : ∀ i ∈ I, realLT (c ‘ i) (d ‘ i) := by
    intro i hi
    by_contra hbad
    exact hne (he.trans (realHalfOpenBox_eq_empty_of_bad_coordinate hi hbad))
  have haBox : a ∈ realHalfOpenBox I a b := mem_realHalfOpenBox.mpr
    ⟨ha, fun i hi ↦ mem_realHalfOpenInterval.mpr
      ⟨(hAB i hi).1, realLE_refl (hAB i hi).1, hAB i hi⟩⟩
  have hcBox : c ∈ realHalfOpenBox I c d := mem_realHalfOpenBox.mpr
    ⟨hc, fun i hi ↦ mem_realHalfOpenInterval.mpr
      ⟨(hCD i hi).1, realLE_refl (hCD i hi).1, hCD i hi⟩⟩
  have hac : a = c := by
    apply function_eq_of_values ha hc
    intro i hi
    have hca := (mem_realHalfOpenInterval.mp
      ((mem_realHalfOpenBox.mp (he ▸ haBox)).2 i hi)).2.1
    have hac := (mem_realHalfOpenInterval.mp
      ((mem_realHalfOpenBox.mp (he.symm ▸ hcBox)).2 i hi)).2.1
    exact realLE_antisymm hac hca
  refine ⟨hac, ?_⟩
  subst c
  apply function_eq_of_values hb hd
  intro i hi
  rcases realLT_trichotomy (hAB i hi).2.1 (hCD i hi).2.1 with hbd | heq | hdb
  · have ht : b ‘ i ∈ realHalfOpenInterval (a ‘ i) (d ‘ i) :=
      mem_realHalfOpenInterval.mpr ⟨hbd.1, realLE_of_realLT (hAB i hi), hbd⟩
    obtain ⟨x, hx, hxi⟩ := exists_realHalfOpenBox_coordinate ha hi hCD ht
    have hlt := (mem_realHalfOpenInterval.mp
      ((mem_realHalfOpenBox.mp (he.symm ▸ hx)).2 i hi)).2.2
    rw [hxi] at hlt
    exact False.elim (realLT_not_reverse_realLE hlt (realLE_refl hbd.1))
  · exact heq
  · have ht : d ‘ i ∈ realHalfOpenInterval (a ‘ i) (b ‘ i) :=
      mem_realHalfOpenInterval.mpr ⟨hdb.1, realLE_of_realLT (hCD i hi), hdb⟩
    obtain ⟨x, hx, hxi⟩ := exists_realHalfOpenBox_coordinate ha hi hAB ht
    have hlt := (mem_realHalfOpenInterval.mp
      ((mem_realHalfOpenBox.mp (he ▸ hx)).2 i hi)).2.2
    rw [hxi] at hlt
    exact False.elim (realLT_not_reverse_realLE hlt (realLE_refl hdb.1))

/-- Volume depends only on the box set, including all degenerate representations. -/
theorem realBoxVolume_eq_of_box_eq {n a b c d : V}
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hc : c ∈ realCoordinateSpace n) (hd : d ∈ realCoordinateSpace n)
    (he : realHalfOpenBox n a b = realHalfOpenBox n c d) :
    realBoxVolume n a b = realBoxVolume n c d := by
  classical
  by_cases hEmpty : realHalfOpenBox n a b = ∅
  · rw [realBoxVolume_empty hEmpty, realBoxVolume_empty (he.symm.trans hEmpty)]
  · obtain ⟨rfl, rfl⟩ := realHalfOpenBox_endpoints_unique ha hb hc hd hEmpty he
    rfl

/-! ### Inner and outer box-volume approximations -/

/-- Coordinatewise addition is an internal tuple. -/
theorem exists_realCoordinate_add {I a g : V} (ha : a ∈ realCoordinateSpace I)
    (hg : ∀ i ∈ I, g ‘ i ∈ (reals : V)) :
    ∃ b ∈ realCoordinateSpace I, ∀ i ∈ I, b ‘ i = realAdd (a ‘ i) (g ‘ i) := by
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ realAdd (a ‘ i) (g ‘ i)) := by zdef
  have hMap : ∀ i ∈ I, realAdd (a ‘ i) (g ‘ i) ∈ (reals : V) := fun i hi ↦
    realAdd_mem_reals (range_subset_of_mem_function ha _ (value_mem_range ha hi)) (hg i hi)
  exact ⟨graphOfDefinable I (reals : V) (fun i ↦ realAdd (a ‘ i) (g ‘ i)) hDef,
    graphOfDefinable_mem_function hDef hMap, fun _ hi ↦ value_graphOfDefinable hDef hMap hi⟩

/-- Coordinatewise subtraction is an internal tuple. -/
theorem exists_realCoordinate_sub {I a g : V} (ha : a ∈ realCoordinateSpace I)
    (hg : ∀ i ∈ I, g ‘ i ∈ (reals : V)) :
    ∃ b ∈ realCoordinateSpace I, ∀ i ∈ I, b ‘ i = realAdd (a ‘ i) (realNeg (g ‘ i)) := by
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ realAdd (a ‘ i) (realNeg (g ‘ i))) := by zdef
  have hMap : ∀ i ∈ I, realAdd (a ‘ i) (realNeg (g ‘ i)) ∈ (reals : V) := fun i hi ↦
    realAdd_mem_reals (range_subset_of_mem_function ha _ (value_mem_range ha hi))
      (realNeg_mem_reals (hg i hi))
  exact ⟨graphOfDefinable I (reals : V) (fun i ↦ realAdd (a ‘ i) (realNeg (g ‘ i))) hDef,
    graphOfDefinable_mem_function hDef hMap, fun _ hi ↦ value_graphOfDefinable hDef hMap hi⟩

theorem realHalfOpenSideLength_add_positive {a g : V}
    (ha : a ∈ (reals : V)) (hg : realLT realZero g) :
    realHalfOpenSideLength a (realAdd a g) = g := by
  have hlt : realLT a (realAdd a g) := by
    simpa only [realAdd_zero_right ha] using realLT_add_left ha hg
  rw [realHalfOpenSideLength]
  simp only [hlt, ↓reduceIte, realAdd_add_left_neg ha hg.2.1]

theorem realHalfOpenSideLength_sub_positive {b g : V}
    (hb : b ∈ (reals : V)) (hg : realLT realZero g) :
    realHalfOpenSideLength (realAdd b (realNeg g)) b = g := by
  have hn : realLT (realNeg g) realZero := by
    simpa only [realAdd_zero_left (realNeg_mem_reals hg.2.1),
      realAdd_right_neg hg.2.1] using realLT_add_right hg (realNeg_mem_reals hg.2.1)
  have hlt : realLT (realAdd b (realNeg g)) b := by
    simpa only [realAdd_zero_right hb] using realLT_add_left hb hn
  rw [realHalfOpenSideLength]
  simp only [hlt, ↓reduceIte]
  rw [realNeg_add hb (realNeg_mem_reals hg.2.1), realNeg_neg hg.2.1,
    ← realAdd_assoc hb (realNeg_mem_reals hb) hg.2.1,
    realAdd_right_neg hb, realAdd_zero_left hg.2.1]

/-- A nonempty half-open box has an inner half-open box whose closed envelope still lies inside
it and loses arbitrarily little volume. -/
theorem exists_realHalfOpenBox_inner_volume_approximation {n a b ε : V}
    (hn : n ∈ (ω : V)) (ha : a ∈ realCoordinateSpace n)
    (hb : b ∈ realCoordinateSpace n) (hne : realHalfOpenBox n a b ≠ ∅)
    (hε : realLT realZero ε) :
    ∃ u ∈ realCoordinateSpace n,
      realHalfOpenBox n a u ⊆ realClosedBox n a u ∧
      realClosedBox n a u ⊆ realHalfOpenBox n a b ∧
      realLT (realBoxVolume n a b) (realAdd (realBoxVolume n a u) ε) := by
  have hBounds : ∀ i ∈ n, realLT (a ‘ i) (b ‘ i) :=
    (realHalfOpenBox_nonempty_iff ha).mp (ne_empty_iff_isNonempty.mp hne)
  obtain ⟨f, p, hp, hTerms, hVolume⟩ := exists_realBoxSideLengthSequence hn ha hb
  have hProduct : HasRealFiniteProduct f n (realBoxVolume n a b) := ⟨hn, p, hp, hVolume⟩
  have hPositive : ∀ i ∈ n, realLT realZero (f ‘ i) := by
    intro i hi
    rw [hTerms i hi, realHalfOpenSideLength]
    simp only [hBounds i hi, ↓reduceIte]
    exact (realLT_iff_realZero_LT_add_neg (hBounds i hi).1 (hBounds i hi).2.1).mp (hBounds i hi)
  obtain ⟨g, hg, w, hw, hSmaller, hApprox⟩ :=
    hProduct.exists_lower_approximation hPositive hε
  have hgValues : ∀ i ∈ n, g ‘ i ∈ (reals : V) := fun i hi ↦
    range_subset_of_mem_function hg _ (value_mem_range hg (IsOrdinal.ω.transitive _ hn _ hi))
  obtain ⟨u, hu, hValues⟩ := exists_realCoordinate_add ha hgValues
  have hUpper : ∀ i ∈ n, realLT (u ‘ i) (b ‘ i) := by
    intro i hi
    have hai := (hBounds i hi).1
    have hbi := (hBounds i hi).2.1
    have hSmall := (hSmaller i hi).2
    rw [hTerms i hi, realHalfOpenSideLength] at hSmall
    simp only [hBounds i hi, ↓reduceIte] at hSmall
    have h := realLT_add_right hSmall hai
    rw [realAdd_neg_add_right hbi hai] at h
    simpa only [hValues i hi, realAdd_comm (hgValues i hi) hai] using h
  have hVol : realBoxVolume n a u = w :=
    realBoxVolume_eq_of_sideLength_product hn ha hg (by
      intro i hi
      rw [hValues i hi, realHalfOpenSideLength_add_positive (hBounds i hi).1 (hSmaller i hi).1]) hw
  refine ⟨u, hu, realHalfOpenBox_subset_realClosedBox n a u,
    realClosedBox_subset_realHalfOpenBox (fun i hi ↦ realLE_refl (hBounds i hi).1) hUpper, ?_⟩
  simpa only [hVol] using hApprox

/-- Moving only the lower faces outwards gives an open intermediate box containing the original
half-open box, with arbitrarily small volume cost. -/
theorem exists_realHalfOpenBox_outer_volume_approximation {n a b ε : V}
    (hn : n ∈ (ω : V)) (ha : a ∈ realCoordinateSpace n)
    (hb : b ∈ realCoordinateSpace n) (hne : realHalfOpenBox n a b ≠ ∅)
    (hε : realLT realZero ε) :
    ∃ l ∈ realCoordinateSpace n,
      realHalfOpenBox n a b ⊆ realOpenBox n l b ∧
      realOpenBox n l b ⊆ realHalfOpenBox n l b ∧
      realLT (realBoxVolume n l b) (realAdd (realBoxVolume n a b) ε) := by
  have hBounds : ∀ i ∈ n, realLT (a ‘ i) (b ‘ i) :=
    (realHalfOpenBox_nonempty_iff ha).mp (ne_empty_iff_isNonempty.mp hne)
  obtain ⟨f, p, hp, hTerms, hVolume⟩ := exists_realBoxSideLengthSequence hn ha hb
  have hProduct : HasRealFiniteProduct f n (realBoxVolume n a b) := ⟨hn, p, hp, hVolume⟩
  have hNonnegative : ∀ i ∈ n, realLE realZero (f ‘ i) := by
    intro i hi
    rw [hTerms i hi, realHalfOpenSideLength]
    simp only [hBounds i hi, ↓reduceIte]
    exact realLE_of_realLT
      ((realLT_iff_realZero_LT_add_neg (hBounds i hi).1 (hBounds i hi).2.1).mp (hBounds i hi))
  obtain ⟨g, hg, w, hw, hGreater, hApprox⟩ :=
    hProduct.exists_upper_approximation hNonnegative hε
  have hgValues : ∀ i ∈ n, g ‘ i ∈ (reals : V) := fun i hi ↦
    range_subset_of_mem_function hg _ (value_mem_range hg (IsOrdinal.ω.transitive _ hn _ hi))
  obtain ⟨l, hl, hValues⟩ := exists_realCoordinate_sub hb hgValues
  have hLower : ∀ i ∈ n, realLT (l ‘ i) (a ‘ i) := by
    intro i hi
    have hai := (hBounds i hi).1
    have hbi := (hBounds i hi).2.1
    have hLarge := (hGreater i hi).2
    rw [hTerms i hi, realHalfOpenSideLength] at hLarge
    simp only [hBounds i hi, ↓reduceIte] at hLarge
    have h := realLT_add_right hLarge hai
    rw [realAdd_neg_add_right hbi hai] at h
    have hh := realLT_add_right h (realNeg_mem_reals (hgValues i hi))
    rw [realAdd_add_left_neg (hgValues i hi) hai] at hh
    simpa only [hValues i hi] using hh
  have hVol : realBoxVolume n l b = w :=
    realBoxVolume_eq_of_sideLength_product hn hl hg (by
      intro i hi
      rw [hValues i hi,
        realHalfOpenSideLength_sub_positive (hBounds i hi).2.1 (hGreater i hi).1]) hw
  refine ⟨l, hl, realHalfOpenBox_subset_realOpenBox hLower
    (fun i hi ↦ realLE_refl (hBounds i hi).2.1),
    realOpenBox_subset_realHalfOpenBox n l b, ?_⟩
  simpa only [hVol] using hApprox

/-! ### One-dimensional intervals and box volume -/

/-- The scalar half-open interval is the image of the corresponding one-dimensional box. -/
theorem realLineEmbedding_image_halfOpenInterval {a b : V}
    (ha : a ∈ (reals : V)) (hb : b ∈ (reals : V)) :
    ((realLineEmbedding : V) “ (realHalfOpenInterval a b)) =
      realHalfOpenBox (1 : V) (realLinePoint a) (realLinePoint b) := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, hx, hxp⟩ := mem_image_iff.mp hp
    obtain ⟨_, hpSpace, rfl⟩ := kpair_mem_realLineEmbedding.mp hxp
    refine mem_realHalfOpenBox.mpr ⟨hpSpace, ?_⟩
    intro i hi
    have hi0 : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
    subst i
    rw [realLinePoint_value (mem_realHalfOpenInterval.mp hx).1,
      realLinePoint_value ha, realLinePoint_value hb]
    exact hx
  · intro hp
    obtain ⟨hpSpace, hpEach⟩ := mem_realHalfOpenBox.mp hp
    have hx : p ‘ (0 : V) ∈ (reals : V) :=
      range_subset_of_mem_function hpSpace _ (value_mem_range hpSpace zero_mem_one)
    have hxI := hpEach (0 : V) zero_mem_one
    rw [realLinePoint_value ha, realLinePoint_value hb] at hxI
    exact mem_image_iff.mpr ⟨p ‘ (0 : V), hxI,
      kpair_mem_realLineEmbedding.mpr ⟨hx, hpSpace, realLinePoint_representation hpSpace⟩⟩

/-- Native one-dimensional box volume equals the clipped scalar interval length. -/
theorem realLineBoxVolume {a b : V}
    (ha : a ∈ (reals : V)) (hb : b ∈ (reals : V)) :
    realBoxVolume (1 : V) (realLinePoint a) (realLinePoint b) =
      realHalfOpenSideLength a b := by
  have h := realBoxVolume_successor_of_prefix (n := (0 : V))
    (c := (∅ : V)) (d := (∅ : V)) zero_mem_ω
    (realLinePoint_mem ha) (realLinePoint_mem hb) realEmptyTuple_mem
    (fun i hi ↦ False.elim (not_mem_empty hi))
    (fun i hi ↦ False.elim (not_mem_empty hi))
  rw [realBoxVolume_zero_dimension realEmptyTuple_mem realEmptyTuple_mem,
    realLinePoint_value ha, realLinePoint_value hb,
    realMul_one_left (realHalfOpenSideLength_mem_reals ha hb)] at h
  exact h

/-! ### Internal volume function and σ-finiteness -/

/-- The set-based volume relation, including the explicitly adjoined empty box. -/
def HasRealHalfOpenBoxSetVolume (n K r : V) : Prop :=
  (K = ∅ ∧ r = realZero) ∨
    ∃ a ∈ realCoordinateSpace n, ∃ b ∈ realCoordinateSpace n,
      K = realHalfOpenBox n a b ∧ r = realBoxVolume n a b

instance HasRealHalfOpenBoxSetVolume.definable :
    ℒₛₑₜ-relation₃[V] HasRealHalfOpenBoxSetVolume := by
  unfold HasRealHalfOpenBoxSetVolume realZero
  apply Language.Definable.or
  · zdef
  apply Language.Definable.exs
  apply Language.Definable.and
  · zdef
  apply Language.Definable.exs
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  exact Language.Definable.substitution
    (f := ![(fun v : Fin 5 → V ↦ v 4),
      (fun v ↦ realBoxVolume (v 2) (v 1) (v 0))]) Language.Definable.eq (by
      intro i
      fin_cases i
      · exact .projection 4
      · exact Language.DefinableFunction₃.comp (F := realBoxVolume)
          (.projection 2) (.projection 1) (.projection 0))

theorem HasRealHalfOpenBoxSetVolume.unique {n K r s : V}
    (hr : HasRealHalfOpenBoxSetVolume n K r)
    (hs : HasRealHalfOpenBoxSetVolume n K s) : r = s := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨a, ha, b, hb, hK, rfl⟩
  · rcases hs with ⟨_, rfl⟩ | ⟨c, hc, d, hd, he, rfl⟩
    · rfl
    · exact (realBoxVolume_empty he.symm).symm
  · rcases hs with ⟨he, rfl⟩ | ⟨c, hc, d, hd, hL, rfl⟩
    · exact realBoxVolume_empty (hK.symm.trans he)
    · exact realBoxVolume_eq_of_box_eq ha hb hc hd (hK.symm.trans hL)

/-- The volume assignment is an internal function on the entire box semiring. -/
theorem exists_realHalfOpenBoxVolumeFunction {n : V} (hn : n ∈ (ω : V)) :
    ∃ μ, μ ∈ (reals : V) ^ realHalfOpenBoxes n ∧ μ ‘ (∅ : V) = realZero ∧
      (∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
        μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) ∧
      (∀ K ∈ realHalfOpenBoxes n, realLE realZero (μ ‘ K)) := by
  have hTotal : ∀ K ∈ realHalfOpenBoxes n,
      ∃ r ∈ (reals : V), HasRealHalfOpenBoxSetVolume n K r := by
    intro K hK
    rcases mem_realHalfOpenBoxes.mp hK with rfl | ⟨a, ha, b, hb, rfl⟩
    · exact ⟨realZero, realZero_mem_reals, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨realBoxVolume n a b, realBoxVolume_mem_reals hn ha hb,
        Or.inr ⟨a, ha, b, hb, rfl, rfl⟩⟩
  let μ : V := sep (realHalfOpenBoxes n ×ˢ (reals : V))
    (fun q ↦ HasRealHalfOpenBoxSetVolume n (kpair.π₁ q) (kpair.π₂ q)) (by zdef)
  have hμ : μ ∈ (reals : V) ^ realHalfOpenBoxes n := by
    refine mem_function.intro sep_subset fun K hK ↦ ?_
    obtain ⟨r, hr, hv⟩ := hTotal K hK
    refine ⟨r, mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hK, hr⟩, by simpa using hv⟩, fun s hs ↦ ?_⟩
    have hsv := (mem_sep_iff.mp hs).2
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hsv
    exact hsv.unique hv
  have hValue : ∀ K ∈ realHalfOpenBoxes n, ∀ r ∈ (reals : V),
      HasRealHalfOpenBoxSetVolume n K r → μ ‘ K = r := fun K hK r hr hv ↦
    value_eq_of_kpair_mem hμ (mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hK, hr⟩, by simpa using hv⟩)
  refine ⟨μ, hμ, ?_, ?_, ?_⟩
  · exact hValue ∅ (realHalfOpenBoxes_empty_mem n) realZero realZero_mem_reals
      (Or.inl ⟨rfl, rfl⟩)
  · intro a ha b hb
    exact hValue _ (mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)) _
      (realBoxVolume_mem_reals hn ha hb) (Or.inr ⟨a, ha, b, hb, rfl, rfl⟩)
  · intro K hK
    rcases mem_realHalfOpenBoxes.mp hK with rfl | ⟨a, ha, b, hb, rfl⟩
    · rw [hValue ∅ (realHalfOpenBoxes_empty_mem n) realZero realZero_mem_reals
        (Or.inl ⟨rfl, rfl⟩)]
      exact realLE_refl realZero_mem_reals
    · rw [hValue _ (mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)) _
        (realBoxVolume_mem_reals hn ha hb) (Or.inr ⟨a, ha, b, hb, rfl, rfl⟩)]
      exact realBoxVolume_nonnegative hn ha hb

private theorem exists_nat_real_gt {x : V} (hx : x ∈ (reals : V)) :
    ∃ m ∈ (ω : V), realLT x (realOfNat m) := by
  obtain ⟨m, hm⟩ := (⟨x, hx⟩ : RealSet V).exists_ofNat_gt
  exact ⟨m.val, m.mem, hm⟩

private theorem exists_omega_common_superset {m k : V} (hm : m ∈ (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ L ∈ (ω : V), m ⊆ L ∧ k ⊆ L := by
  rcases IsOrdinal.ω.trichotomy m hm k hk with hmk | rfl | hkm
  · exact ⟨k, hk, (IsOrdinal.nat hk).transitive _ hmk, subset_refl k⟩
  · exact ⟨m, hm, subset_refl m, subset_refl m⟩
  · exact ⟨m, hm, subset_refl m, (IsOrdinal.nat hm).transitive _ hkm⟩

private theorem constantSingletonFamily_mem_function (c I : V) :
    I ×ˢ ({c} : V) ∈ ({c} : V) ^ I :=
  mem_function.intro (subset_refl _) fun _ hi ↦
    ⟨c, kpair_mem_iff.mpr ⟨hi, mem_singleton_iff.mpr rfl⟩,
      fun _ h ↦ mem_singleton_iff.mp (kpair_mem_iff.mp h).2⟩

private theorem constantSingletonFamily_value (c I i : V) (hi : i ∈ I) :
    (I ×ˢ ({c} : V)) ‘ i = c :=
  value_eq_of_kpair_mem (constantSingletonFamily_mem_function c I)
    (kpair_mem_iff.mpr ⟨hi, mem_singleton_iff.mpr rfl⟩)

/-- Every internally finite family of reals has a single natural-number absolute bound. -/
theorem IsFinite.exists_natural_absolute_bound {H : V} (hH : IsFinite H)
    (hReal : H ⊆ (reals : V)) :
    ∃ m ∈ (ω : V), ∀ r ∈ H, realLT (realAbs r) (realOfNat m) := by
  have h := finiteSet_induction (P := fun H : V ↦ H ⊆ (reals : V) →
      ∃ m ∈ (ω : V), ∀ r ∈ H, realLT (realAbs r) (realOfNat m))
    (by zdef) (by
      intro _
      exact ⟨0, zero_mem_ω, fun _ hr ↦ False.elim (not_mem_empty hr)⟩) (by
      intro r H ih hReal
      have hr := hReal r (mem_insert.mpr (Or.inl rfl))
      obtain ⟨m, hm, hBound⟩ := ih (fun x hx ↦ hReal x (mem_insert.mpr (Or.inr hx)))
      obtain ⟨k, hk, hrk⟩ := exists_nat_real_gt (realAbs_mem_reals hr)
      obtain ⟨L, hL, hmL, hkL⟩ := exists_omega_common_superset hm hk
      refine ⟨L, hL, ?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact realLT_of_realLT_of_realLE hrk (realOfNat_le_of_subset hk hL hkL)
      · exact realLT_of_realLT_of_realLE (hBound x hx) (realOfNat_le_of_subset hm hL hmL)) hH
  exact h hReal

/-- An absolute-value bound places a real point inside the symmetric half-open interval. -/
theorem mem_realHalfOpenInterval_of_absolute_bound {x r : V}
    (hx : x ∈ (reals : V)) (hBound : realLT (realAbs x) r) :
    x ∈ realHalfOpenInterval (realNeg r) r := by
  have hNeg : realLT (realNeg x) r :=
    realLT_of_realLE_of_realLT (realLE_neg_abs hx) hBound
  have hLo0 := realLT_add_right hNeg hx
  rw [realAdd_left_neg hx] at hLo0
  have hLo := realLT_add_right hLo0 (realNeg_mem_reals hBound.2.1)
  rw [realAdd_zero_left (realNeg_mem_reals hBound.2.1),
    realAdd_add_left_neg hBound.2.1 hx] at hLo
  exact mem_realHalfOpenInterval.mpr ⟨hx, realLE_of_realLT hLo,
    realLT_of_realLE_of_realLT (realLE_self_abs hx) hBound⟩

/-- Symmetric boxes `[-m, m)ⁿ` with natural-number radius `m`. -/
noncomputable def realNaturalBoundBox (n m : V) : V :=
  realHalfOpenBox n (n ×ˢ {realNeg (realOfNat m)}) (n ×ˢ {realOfNat m})

instance realNaturalBoundBox.definable : ℒₛₑₜ-function₂[V] realNaturalBoundBox := by
  unfold realNaturalBoundBox; zdef

theorem realNaturalBoundBox_mem {n m : V} (hm : m ∈ (ω : V)) :
    realNaturalBoundBox n m ∈ realHalfOpenBoxes n := by
  have hLower : n ×ˢ {realNeg (realOfNat m)} ∈ realCoordinateSpace n :=
    mem_function_of_mem_function_of_subset
      (constantSingletonFamily_mem_function (realNeg (realOfNat m)) n) (by
        intro r hr
        exact (mem_singleton_iff.mp hr).symm ▸ realNeg_mem_reals (realOfNat_mem_reals hm))
  have hUpper : n ×ˢ {realOfNat m} ∈ realCoordinateSpace n :=
    mem_function_of_mem_function_of_subset
      (constantSingletonFamily_mem_function (realOfNat m) n) (by
        intro r hr
        exact (mem_singleton_iff.mp hr).symm ▸ realOfNat_mem_reals hm)
  exact mem_realHalfOpenBoxes.mpr (Or.inr ⟨_, hLower, _, hUpper, rfl⟩)

/-- Every finite-dimensional real tuple lies in a symmetric box of natural radius. -/
theorem exists_realNaturalBoundBox_containing {n x : V} (hn : n ∈ (ω : V))
    (hx : x ∈ realCoordinateSpace n) :
    ∃ m ∈ (ω : V), x ∈ realNaturalBoundBox n m := by
  have hFinite : IsFinite (x “ n) :=
    (IsFinite.of_mem_ω hn).image_of_mem_function hx (subset_refl n)
  obtain ⟨m, hm, hBound⟩ := hFinite.exists_natural_absolute_bound (image_subset_of_mem_function hx)
  refine ⟨m, hm, mem_realHalfOpenBox.mpr ⟨hx, ?_⟩⟩
  intro i hi
  have hValue : x ‘ i ∈ x “ n := by
    obtain ⟨r, _, hir⟩ := exists_of_mem_function hx i hi
    exact (value_eq_of_kpair_mem hx hir).symm ▸ mem_image_iff.mpr ⟨i, hi, hir⟩
  rw [constantSingletonFamily_value _ _ _ hi, constantSingletonFamily_value _ _ _ hi]
  exact mem_realHalfOpenInterval_of_absolute_bound
    (range_subset_of_mem_function hx _ (value_mem_range hx hi)) (hBound _ hValue)

/-- Bounded half-open boxes form an explicit countable cover of `ℝⁿ`. -/
theorem exists_countable_realHalfOpenBox_cover {n : V} (hn : n ∈ (ω : V)) :
    ∃ f ∈ realHalfOpenBoxes n ^ (ω : V), realCoordinateSpace n = ⋃ˢ (range f) := by
  have hDef : ℒₛₑₜ-function₁[V] (realNaturalBoundBox n) := by zdef
  have hMap : ∀ m ∈ (ω : V), realNaturalBoundBox n m ∈ realHalfOpenBoxes n :=
    fun _ hm ↦ realNaturalBoundBox_mem hm
  let f := graphOfDefinable (ω : V) (realHalfOpenBoxes n) (realNaturalBoundBox n) hDef
  have hf : f ∈ realHalfOpenBoxes n ^ (ω : V) := graphOfDefinable_mem_function hDef hMap
  have hfv : ∀ m ∈ (ω : V), f ‘ m = realNaturalBoundBox n m :=
    fun _ hm ↦ value_graphOfDefinable hDef hMap hm
  refine ⟨f, hf, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨m, hm, hxm⟩ := exists_realNaturalBoundBox_containing hn hx
    exact mem_sUnion_iff.mpr ⟨f ‘ m, value_mem_range hf hm, (hfv m hm).symm ▸ hxm⟩
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (realHalfOpenBoxes_isSemiring hn).1 A (range_subset_of_mem_function hf A hA) x hxA

/-- Any finite-valued assignment on the bounded-box semiring is σ-finite on `ℝⁿ`. -/
theorem realHalfOpenBoxes_sigmaFinite {n μ : V} (hn : n ∈ (ω : V))
    (hμ : μ ∈ (reals : V) ^ realHalfOpenBoxes n) :
    IsSigmaFiniteOn μ (realHalfOpenBoxes n) (realCoordinateSpace n) := by
  obtain ⟨f, hf, hCover⟩ := exists_countable_realHalfOpenBox_cover hn
  exact ⟨f, hf, hCover, fun m hm ↦ range_subset_of_mem_function hμ _
    (value_mem_range hμ (range_subset_of_mem_function hf _ (value_mem_range hf hm)))⟩

/-! ### Coordinate-cut partitions and volume additivity -/

private theorem side_length_split {a b t : V} (ha : a ∈ (reals : V))
    (hb : b ∈ (reals : V)) (ht : t ∈ (reals : V)) :
    realAdd b (realNeg a) = realAdd (realAdd t (realNeg a)) (realAdd b (realNeg t)) := by
  have hna := realNeg_mem_reals ha
  have hnt := realNeg_mem_reals ht
  symm
  calc
    realAdd (realAdd t (realNeg a)) (realAdd b (realNeg t)) =
        realAdd (realNeg a) (realAdd t (realAdd (realNeg t) b)) := by
      rw [realAdd_comm ht hna, realAdd_comm hb hnt,
        realAdd_assoc hna ht (realAdd_mem_reals hnt hb)]
    _ = realAdd (realNeg a) b := by
      rw [← realAdd_assoc ht hnt hb, realAdd_right_neg ht, realAdd_zero_left hb]
    _ = realAdd b (realNeg a) := realAdd_comm hna hb

/-- Volume is additive when a nonempty box is split at an interior coordinate. -/
theorem realBoxVolume_coordinate_split {n a b u l k : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n)
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hu : u ∈ realCoordinateSpace n) (hl : l ∈ realCoordinateSpace n)
    (hAB : realHalfOpenBox n a b ≠ ∅)
    (hAU : realHalfOpenBox n a u ≠ ∅)
    (hLB : realHalfOpenBox n l b ≠ ∅)
    (hAt : u ‘ k = l ‘ k)
    (hOff : ∀ i ∈ n, i ≠ k → u ‘ i = b ‘ i ∧ l ‘ i = a ‘ i) :
    realBoxVolume n a b = realAdd (realBoxVolume n a u) (realBoxVolume n l b) := by
  obtain ⟨f, hf, hfv, hfp⟩ : ∃ f, f ∈ (reals : V) ^ (ω : V) ∧
      (∀ i ∈ n, f ‘ i = realAdd (b ‘ i) (realNeg (a ‘ i))) ∧
      HasRealFiniteProduct f n (realBoxVolume n a b) := by
    rcases realBoxVolume_spec hn ha hb with ⟨he, _⟩ | ⟨_, f, hf, hfv, hfp⟩
    · exact False.elim (hAB he)
    · exact ⟨f, hf, hfv, hfp⟩
  obtain ⟨g, hg, hgv, hgp⟩ : ∃ g, g ∈ (reals : V) ^ (ω : V) ∧
      (∀ i ∈ n, g ‘ i = realAdd (u ‘ i) (realNeg (a ‘ i))) ∧
      HasRealFiniteProduct g n (realBoxVolume n a u) := by
    rcases realBoxVolume_spec hn ha hu with ⟨he, _⟩ | ⟨_, g, hg, hgv, hgp⟩
    · exact False.elim (hAU he)
    · exact ⟨g, hg, hgv, hgp⟩
  obtain ⟨h, hh, hhv, hhp⟩ : ∃ h, h ∈ (reals : V) ^ (ω : V) ∧
      (∀ i ∈ n, h ‘ i = realAdd (b ‘ i) (realNeg (l ‘ i))) ∧
      HasRealFiniteProduct h n (realBoxVolume n l b) := by
    rcases realBoxVolume_spec hn hl hb with ⟨he, _⟩ | ⟨_, h, hh, hhv, hhp⟩
    · exact False.elim (hLB he)
    · exact ⟨h, hh, hhv, hhp⟩
  apply hfp.split hgp hhp hk
  · rw [hfv k hk, hgv k hk, hhv k hk, ← hAt]
    exact side_length_split
      (range_subset_of_mem_function ha _ (value_mem_range ha hk))
      (range_subset_of_mem_function hb _ (value_mem_range hb hk))
      (range_subset_of_mem_function hu _ (value_mem_range hu hk))
  · intro i hi hik
    obtain ⟨hui, hli⟩ := hOff i hi hik
    rw [hfv i hi, hgv i hi, hhv i hi, hui, hli]
    exact ⟨rfl, rfl⟩

/-- A coordinate cut in the closed interval between its endpoints gives a disjoint partition. -/
theorem realHalfOpenBox_coordinate_partition {I a b u l k : V}
    (hk : k ∈ I) (hAt : u ‘ k = l ‘ k)
    (hLower : realLE (a ‘ k) (u ‘ k)) (hUpper : realLE (u ‘ k) (b ‘ k))
    (hOff : ∀ i ∈ I, i ≠ k → u ‘ i = b ‘ i ∧ l ‘ i = a ‘ i) :
    realHalfOpenBox I a u ∪ realHalfOpenBox I l b = realHalfOpenBox I a b ∧
    realHalfOpenBox I a u ∩ realHalfOpenBox I l b = ∅ := by
  classical
  have hLeft : ∀ x, x ∈ realHalfOpenBox I a u ↔
      x ∈ realHalfOpenBox I a b ∧ realLT (x ‘ k) (u ‘ k) := by
    intro x
    constructor
    · intro hx
      obtain ⟨hxI, hCoords⟩ := mem_realHalfOpenBox.mp hx
      have hxk := mem_realHalfOpenInterval.mp (hCoords k hk)
      refine ⟨mem_realHalfOpenBox.mpr ⟨hxI, ?_⟩, hxk.2.2⟩
      intro i hi
      by_cases he : i = k
      · subst i
        exact mem_realHalfOpenInterval.mpr
          ⟨hxk.1, hxk.2.1, realLT_of_realLT_of_realLE hxk.2.2 hUpper⟩
      · simpa only [(hOff i hi he).1] using hCoords i hi
    · rintro ⟨hx, hlt⟩
      obtain ⟨hxI, hCoords⟩ := mem_realHalfOpenBox.mp hx
      refine mem_realHalfOpenBox.mpr ⟨hxI, ?_⟩
      intro i hi
      by_cases he : i = k
      · subst i
        have hxk := mem_realHalfOpenInterval.mp (hCoords k hk)
        exact mem_realHalfOpenInterval.mpr ⟨hxk.1, hxk.2.1, hlt⟩
      · simpa only [(hOff i hi he).1] using hCoords i hi
  have hRight : ∀ x, x ∈ realHalfOpenBox I l b ↔
      x ∈ realHalfOpenBox I a b ∧ realLE (u ‘ k) (x ‘ k) := by
    intro x
    constructor
    · intro hx
      obtain ⟨hxI, hCoords⟩ := mem_realHalfOpenBox.mp hx
      have hxk := mem_realHalfOpenInterval.mp (hCoords k hk)
      have hle : realLE (u ‘ k) (x ‘ k) := hAt.symm ▸ hxk.2.1
      refine ⟨mem_realHalfOpenBox.mpr ⟨hxI, ?_⟩, hle⟩
      intro i hi
      by_cases he : i = k
      · subst i
        exact mem_realHalfOpenInterval.mpr
          ⟨hxk.1, realLE_trans hLower hle, hxk.2.2⟩
      · simpa only [(hOff i hi he).2] using hCoords i hi
    · rintro ⟨hx, hle⟩
      obtain ⟨hxI, hCoords⟩ := mem_realHalfOpenBox.mp hx
      refine mem_realHalfOpenBox.mpr ⟨hxI, ?_⟩
      intro i hi
      by_cases he : i = k
      · subst i
        have hxk := mem_realHalfOpenInterval.mp (hCoords k hk)
        exact mem_realHalfOpenInterval.mpr ⟨hxk.1, hAt ▸ hle, hxk.2.2⟩
      · simpa only [(hOff i hi he).2] using hCoords i hi
  constructor
  · ext x
    simp only [mem_union_iff, hLeft, hRight]
    constructor
    · exact fun h ↦ h.elim And.left And.left
    · intro hx
      have hxR := (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 k hk)).1
      by_cases hlt : realLT (x ‘ k) (u ‘ k)
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, realLE_of_not_reverse_realLT hLower.2.1 hxR hlt⟩
  · ext x
    simp only [mem_inter_iff, hLeft, hRight]
    constructor
    · rintro ⟨⟨_, hlt⟩, ⟨_, hle⟩⟩
      exact False.elim (realLT_not_reverse_realLE hlt hle)
    · intro hx
      exact False.elim (not_mem_empty hx)

/-- Coordinate-cut additivity, including boundary cuts and empty pieces. -/
theorem realBoxVolume_coordinate_cut {n a b u l k : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n)
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hu : u ∈ realCoordinateSpace n) (hl : l ∈ realCoordinateSpace n)
    (hAt : u ‘ k = l ‘ k)
    (hLower : realLE (a ‘ k) (u ‘ k)) (hUpper : realLE (u ‘ k) (b ‘ k))
    (hOff : ∀ i ∈ n, i ≠ k → u ‘ i = b ‘ i ∧ l ‘ i = a ‘ i) :
    realBoxVolume n a b = realAdd (realBoxVolume n a u) (realBoxVolume n l b) := by
  classical
  have hUnion := (realHalfOpenBox_coordinate_partition hk hAt hLower hUpper hOff).1
  by_cases hLeft : realHalfOpenBox n a u = ∅
  · have he : realHalfOpenBox n a b = realHalfOpenBox n l b := by
      simpa only [hLeft, empty_union] using hUnion.symm
    rw [realBoxVolume_eq_of_box_eq ha hb hl hb he, realBoxVolume_empty hLeft,
      realAdd_zero_left (realBoxVolume_mem_reals hn hl hb)]
  by_cases hRight : realHalfOpenBox n l b = ∅
  · have he : realHalfOpenBox n a b = realHalfOpenBox n a u := by
      simpa only [hRight, union_empty] using hUnion.symm
    rw [realBoxVolume_eq_of_box_eq ha hb ha hu he, realBoxVolume_empty hRight,
      realAdd_zero_right (realBoxVolume_mem_reals hn ha hu)]
  have hAB : realHalfOpenBox n a b ≠ ∅ := by
    intro he
    apply hLeft
    apply subset_antisymm
    · intro x hx
      have hmem := mem_union_iff.mpr (Or.inl hx :
        x ∈ realHalfOpenBox n a u ∨ x ∈ realHalfOpenBox n l b)
      rw [hUnion, he] at hmem
      exact False.elim (not_mem_empty hmem)
    · exact empty_subset _
  exact realBoxVolume_coordinate_split hn hk ha hb hu hl hAB hLeft hRight hAt hOff

/-- Replacing one coordinate of a real tuple is a definable graph construction. -/
theorem exists_realCoordinateReplacement {I a k t : V}
    (ha : a ∈ realCoordinateSpace I) (hk : k ∈ I) (ht : t ∈ (reals : V)) :
    ∃ u ∈ realCoordinateSpace I, u ‘ k = t ∧ ∀ i ∈ I, i ≠ k → u ‘ i = a ‘ i := by
  classical
  let F := fun i : V ↦ if i = k then t else a ‘ i
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun r i ↦
        (i = k ∧ r = t) ∨ (i ≠ k ∧ r = a ‘ i)) := by zdef
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split_ifs <;> simp_all
  have hFMap : ∀ i ∈ I, F i ∈ (reals : V) := fun i hi ↦ by
    dsimp [F]
    split_ifs
    · exact ht
    · exact range_subset_of_mem_function ha _ (value_mem_range ha hi)
  let u := graphOfDefinable I (reals : V) F hF
  have hu : u ∈ realCoordinateSpace I := graphOfDefinable_mem_function hF hFMap
  have huv : ∀ i ∈ I, u ‘ i = F i := fun _ hi ↦ value_graphOfDefinable hF hFMap hi
  refine ⟨u, hu, ?_, ?_⟩
  · rw [huv k hk]
    simp only [F, ↓reduceIte]
  · intro i hi hne
    rw [huv i hi]
    simp only [F, hne, ↓reduceIte]

/-- Every coordinate cut between the endpoints supplies two boxes, a disjoint union
decomposition, and its volume identity. -/
theorem exists_realHalfOpenBox_coordinate_cut {n a b k t : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n)
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hLower : realLE (a ‘ k) t) (hUpper : realLE t (b ‘ k)) :
    ∃ u ∈ realCoordinateSpace n, ∃ l ∈ realCoordinateSpace n,
      u ‘ k = t ∧ l ‘ k = t ∧
      (∀ i ∈ n, i ≠ k → u ‘ i = b ‘ i ∧ l ‘ i = a ‘ i) ∧
      realHalfOpenBox n a u ∪ realHalfOpenBox n l b = realHalfOpenBox n a b ∧
      realHalfOpenBox n a u ∩ realHalfOpenBox n l b = ∅ ∧
      realBoxVolume n a b = realAdd (realBoxVolume n a u) (realBoxVolume n l b) := by
  obtain ⟨u, hu, hut, huOff⟩ := exists_realCoordinateReplacement hb hk hLower.2.1
  obtain ⟨l, hl, hlt, hlOff⟩ := exists_realCoordinateReplacement ha hk hLower.2.1
  have hAt : u ‘ k = l ‘ k := hut.trans hlt.symm
  have hOff : ∀ i ∈ n, i ≠ k → u ‘ i = b ‘ i ∧ l ‘ i = a ‘ i :=
    fun i hi hne ↦ ⟨huOff i hi hne, hlOff i hi hne⟩
  have hLo : realLE (a ‘ k) (u ‘ k) := hut.symm ▸ hLower
  have hUp : realLE (u ‘ k) (b ‘ k) := hut.symm ▸ hUpper
  obtain ⟨hUnion, hDisjoint⟩ := realHalfOpenBox_coordinate_partition hk hAt hLo hUp hOff
  exact ⟨u, hu, l, hl, hut, hlt, hOff, hUnion, hDisjoint,
    realBoxVolume_coordinate_cut hn hk ha hb hu hl hAt hLo hUp hOff⟩

end FFL.FirstOrder.SetTheory
