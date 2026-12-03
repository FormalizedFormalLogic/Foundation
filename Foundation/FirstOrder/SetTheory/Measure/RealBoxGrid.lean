module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Basic
public import Foundation.FirstOrder.SetTheory.Cardinal.Choice
public import Foundation.FirstOrder.SetTheory.Measure.ExtendedSums
public import Foundation.FirstOrder.SetTheory.Measure.RealBox

/-!
# Finite Grid Refinements and Volume-Preserving Box Partitions

This file constructs finite coordinate-cut grid refinements and proves volume preservation
for box partitions in `ℝⁿ` inside `𝗭𝗙`:

- coordinate-cut separation (`IsRealBoxCutSeparated`), single-cut partition data
  (`HasRealBoxCutPartitionData`, `exists_realBox_cut_partition_endpoint_data`), and simultaneous
  finite grid refinements (`exists_realBox_finite_cut_refinement`,
  `exists_realBox_finite_grid_refinement`),
- telescoping slab sums and slab partitions (`exists_realBoxSlabSum`,
  `exists_realBoxSlabPartition`, `exists_realBoxSlabIndexedPartition`),
- enumerated box-volume sum sequences (`IsRealBoxVolumeSumSequence`,
  `exists_realBoxVolumeSumSequence`, `IsRealBoxVolumeSumSequence.prefix_coordinate_cuts`,
  `realBox_rectangular_extension_sum`, `IsRealBoxVolumeSumSequence.prefix_to_indexed`,
  `IsRealBoxVolumeSumSequence.relabelled_indexed`,
  `IsRealBoxVolumeSumSequence.disjoint_family_indexed`, `realBox_refinement_rows_indexed`),
- grid containment and endpoint-cut extraction (`realBox_grid_cell_subset_of_intersects`,
  `realBox_grid_unique_parent`, `exists_realBox_partition_endpoint_cuts`,
  `exists_realBox_partition_compatible_volume_grid`),
- volume-preserving coordinate-cut and grid refinements
  (`exists_realBox_volume_cut_partition`, `exists_realBox_volume_cut_refinement`,
  `exists_realBox_volume_grid_refinement`, `exists_realBox_volume_grid_partition`),
- coordinate extension partitions (`exists_realCoordinateExtensionSequence`,
  `exists_realBoxExtensionPartition`, `exists_realBoxExtensionIndexedPartition`),
- endpoint-supported grids and uniqueness of nonempty grid cells
  (`HasRealBoxEndpointSupport`, `exists_realBox_supported_volume_grid_refinement`,
  `exists_realBox_supported_volume_grid_partition`,
  `realBox_supported_grids_same_nonempty_cells`, `realBox_supported_grids_sum_eq`).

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

/-! ### Finite coordinate-cut refinements -/

/-- Every cell lies entirely below the cut or entirely at or above it. -/
def IsRealBoxCutSeparated (k t J : V) : Prop :=
  ∀ D ∈ J, (∀ x ∈ D, realLT (x ‘ k) t) ∨ (∀ x ∈ D, realLE t (x ‘ k))

instance IsRealBoxCutSeparated.definable : ℒₛₑₜ-relation₃[V] IsRealBoxCutSeparated := by
  unfold IsRealBoxCutSeparated; zdef

private theorem singleton_partition {B C : V} (hC : C ∈ B) :
    IsFinitePartitionIn B C ({C} : V) := by
  refine ⟨fun D hD ↦ (mem_singleton_iff.mp hD).symm ▸ hC,
    IsFinite.singleton C, sUnion_singleton_eq C, ?_⟩
  intro D hD E hE hDE
  exact False.elim (hDE ((mem_singleton_iff.mp hD).trans (mem_singleton_iff.mp hE).symm))

/-- Construction data for a cut: either the original cell is retained, or two endpoint-defined
disjoint cells satisfy the box-volume additivity identity. -/
def HasRealBoxCutPartitionData (n C J : V) : Prop :=
  J = ({C} : V) ∨ ∃ a ∈ realCoordinateSpace n, ∃ b ∈ realCoordinateSpace n,
    ∃ u ∈ realCoordinateSpace n, ∃ l ∈ realCoordinateSpace n,
      C = realHalfOpenBox n a b ∧
      J = ({realHalfOpenBox n a u} : V) ∪ {realHalfOpenBox n l b} ∧
      realHalfOpenBox n a u ∩ realHalfOpenBox n l b = ∅ ∧
      realBoxVolume n a b = realAdd (realBoxVolume n a u) (realBoxVolume n l b)

theorem exists_realBox_cut_partition_endpoint_data {n k t C : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hC : C ∈ realHalfOpenBoxes n) :
    ∃ J, IsFinitePartitionIn (realHalfOpenBoxes n) C J ∧
      IsRealBoxCutSeparated k t J ∧ HasRealBoxCutPartitionData n C J ∧
      (J = ({C} : V) ∨ ∃ a ∈ realCoordinateSpace n, ∃ b ∈ realCoordinateSpace n,
        ∃ u ∈ realCoordinateSpace n, ∃ l ∈ realCoordinateSpace n,
          C = realHalfOpenBox n a b ∧
          J = ({realHalfOpenBox n a u} : V) ∪ {realHalfOpenBox n l b} ∧
          u ‘ k = t ∧ l ‘ k = t ∧
          ∀ i ∈ n, i ≠ k → u ‘ i = b ‘ i ∧ l ‘ i = a ‘ i) := by
  classical
  rcases mem_realHalfOpenBoxes.mp hC with rfl | ⟨a, ha, b, hb, rfl⟩
  · refine ⟨{∅}, singleton_partition (realHalfOpenBoxes_empty_mem n), ?_,
      Or.inl rfl, Or.inl rfl⟩
    intro D hD
    have he := mem_singleton_iff.mp hD
    subst D
    exact Or.inl (fun x hx ↦ False.elim (not_mem_empty hx))
  have hak := range_subset_of_mem_function ha _ (value_mem_range ha hk)
  have hbk := range_subset_of_mem_function hb _ (value_mem_range hb hk)
  by_cases hLo : realLT (a ‘ k) t
  · by_cases hUp : realLT t (b ‘ k)
    · obtain ⟨u, hu, l, hl, hut, hlt, hOff, hUnion, hDisjoint, hVolume⟩ :=
        exists_realHalfOpenBox_coordinate_cut hn hk ha hb
          (realLE_of_realLT hLo) (realLE_of_realLT hUp)
      let L := realHalfOpenBox n a u
      let U := realHalfOpenBox n l b
      have hLB : L ∈ realHalfOpenBoxes n := mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, u, hu, rfl⟩)
      have hUB : U ∈ realHalfOpenBoxes n := mem_realHalfOpenBoxes.mpr (Or.inr ⟨l, hl, b, hb, rfl⟩)
      refine ⟨{L} ∪ {U}, ⟨?_, (IsFinite.singleton L).union (IsFinite.singleton U), ?_, ?_⟩,
        ?_, Or.inr ⟨a, ha, b, hb, u, hu, l, hl, rfl, rfl, hDisjoint, hVolume⟩,
        Or.inr ⟨a, ha, b, hb, u, hu, l, hl, rfl, rfl, hut, hlt, hOff⟩⟩
      · intro D hD
        rcases mem_union_iff.mp hD with hD | hD
        · exact (mem_singleton_iff.mp hD).symm ▸ hLB
        · exact (mem_singleton_iff.mp hD).symm ▸ hUB
      · have he : ⋃ˢ (({L} : V) ∪ {U}) = L ∪ U := by
          ext x
          simp only [mem_sUnion_iff, mem_union_iff, mem_singleton_iff]
          constructor
          · rintro ⟨D, rfl | rfl, hx⟩
            · exact Or.inl hx
            · exact Or.inr hx
          · intro hx
            exact hx.elim (fun hx ↦ ⟨L, Or.inl rfl, hx⟩) (fun hx ↦ ⟨U, Or.inr rfl, hx⟩)
        exact he.trans hUnion
      · intro D hD E hE hDE
        have hD' : D = L ∨ D = U := by simpa only [mem_union_iff, mem_singleton_iff] using hD
        have hE' : E = L ∨ E = U := by simpa only [mem_union_iff, mem_singleton_iff] using hE
        rcases hD' with rfl | rfl <;> rcases hE' with rfl | rfl
        · exact False.elim (hDE rfl)
        · exact hDisjoint
        · rw [inter_comm]; exact hDisjoint
        · exact False.elim (hDE rfl)
      · intro D hD
        rcases mem_union_iff.mp hD with hD | hD
        · have he := mem_singleton_iff.mp hD
          subst D
          refine Or.inl ?_
          intro x hx
          have hh := (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 k hk)).2.2
          exact hut ▸ hh
        · have he := mem_singleton_iff.mp hD
          subst D
          refine Or.inr ?_
          intro x hx
          have hh := (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 k hk)).2.1
          exact hlt ▸ hh
    · refine ⟨{realHalfOpenBox n a b}, singleton_partition
        (mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)), ?_,
        Or.inl rfl, Or.inl rfl⟩
      intro D hD
      have he := mem_singleton_iff.mp hD
      subst D
      refine Or.inl ?_
      intro x hx
      exact realLT_of_realLT_of_realLE
        (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 k hk)).2.2
        (realLE_of_not_reverse_realLT hbk ht hUp)
  · refine ⟨{realHalfOpenBox n a b}, singleton_partition
      (mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, rfl⟩)), ?_,
      Or.inl rfl, Or.inl rfl⟩
    intro D hD
    have he := mem_singleton_iff.mp hD
    subst D
    refine Or.inr ?_
    intro x hx
    exact realLE_trans (realLE_of_not_reverse_realLT ht hak hLo)
      (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 k hk)).2.1

/-- Cut partition retaining volume data without exposing intermediate endpoints. -/
theorem exists_realBox_cut_partition_data {n k t C : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hC : C ∈ realHalfOpenBoxes n) :
    ∃ J, IsFinitePartitionIn (realHalfOpenBoxes n) C J ∧
      IsRealBoxCutSeparated k t J ∧ HasRealBoxCutPartitionData n C J := by
  obtain ⟨J, hJ, hSeparated, hData, _⟩ :=
    exists_realBox_cut_partition_endpoint_data hn hk ht hC
  exact ⟨J, hJ, hSeparated, hData⟩

theorem exists_realBox_cut_separated_partition {n k t C : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hC : C ∈ realHalfOpenBoxes n) :
    ∃ J, IsFinitePartitionIn (realHalfOpenBoxes n) C J ∧ IsRealBoxCutSeparated k t J := by
  obtain ⟨J, hJ, hSeparated, _⟩ := exists_realBox_cut_partition_data hn hk ht hC
  exact ⟨J, hJ, hSeparated⟩

/-- One cut simultaneously refines all cells of a finite box partition. -/
theorem exists_realBox_finite_cut_refinement {n k t C H : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H) :
    ∃ R ∈ (℘ (realHalfOpenBoxes n)) ^ H,
      (∀ A ∈ H, IsFinitePartitionIn (realHalfOpenBoxes n) A (R ‘ A) ∧
        IsRealBoxCutSeparated k t (R ‘ A)) ∧
      IsFinitePartitionIn (realHalfOpenBoxes n) C (⋃ˢ (R “ H)) ∧
      IsRealBoxCutSeparated k t (⋃ˢ (R “ H)) := by
  have hP : ℒₛₑₜ-relation[V] (fun (_ : V) J ↦ IsRealBoxCutSeparated k t J) := by zdef
  obtain ⟨R, hR, hRows, hPartition, _⟩ :=
    exists_finite_partition_assembly_of_definableRelation hH hP (fun A hA ↦
      exists_realBox_cut_separated_partition hn hk ht (hH.1 A hA))
  refine ⟨R, hR, hRows, hPartition, ?_⟩
  intro D hD
  obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
  obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
  exact (hRows A hA).2 D ((value_eq_of_kpair_mem hR hAJ).symm ▸ hDJ)

/-- Refining cells preserves separation at any cut already imposed. -/
theorem IsRealBoxCutSeparated.refinement {k t B H R : V}
    (hSep : IsRealBoxCutSeparated k t H) (hR : R ∈ (℘ B) ^ H)
    (hRows : ∀ A ∈ H, IsFinitePartitionIn B A (R ‘ A)) :
    IsRealBoxCutSeparated k t (⋃ˢ (R “ H)) := by
  intro D hD
  obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
  obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
  have hDA : D ∈ R ‘ A := (value_eq_of_kpair_mem hR hAJ).symm ▸ hDJ
  have hChild : D ⊆ A := by
    intro x hx
    exact (hRows A hA).2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hDA, hx⟩
  exact (hSep A hA).elim
    (fun hBelow ↦ Or.inl (fun x hx ↦ hBelow x (hChild x hx)))
    (fun hAbove ↦ Or.inr (fun x hx ↦ hAbove x (hChild x hx)))

/-- A finite family of coordinate cuts admits a finite disjoint box refinement simultaneously
separated by every cut. -/
theorem exists_realBox_finite_grid_refinement {n C H K : V}
    (hn : n ∈ (ω : V)) (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hK : IsFinite K) (hCuts : K ⊆ n ×ˢ (reals : V)) :
    ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
      ∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G := by
  have h := finiteSet_induction
    (P := fun J : V ↦ J ⊆ n ×ˢ (reals : V) →
      ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
        ∀ z ∈ J, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G)
    (by zdef) ?_ ?_ hK
  · exact h hCuts
  · intro _
    exact ⟨H, hH, fun z hz ↦ False.elim (not_mem_empty hz)⟩
  · intro z J ih hJ
    have hJsub : J ⊆ n ×ˢ (reals : V) := fun w hw ↦ hJ w (mem_insert.mpr (Or.inr hw))
    obtain ⟨G, hG, hSeparated⟩ := ih hJsub
    obtain ⟨k, hk, t, ht, rfl⟩ := mem_prod_iff.mp (hJ z (mem_insert.mpr (Or.inl rfl)))
    obtain ⟨R, hR, hRows, hNew, hNewCut⟩ := exists_realBox_finite_cut_refinement hn hk ht hG
    refine ⟨⋃ˢ (R “ G), hNew, ?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | hwJ
    · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hNewCut
    · exact (hSeparated w hwJ).refinement hR (fun A hA ↦ (hRows A hA).1)

/-! ### Slab sums and box-volume sum sequences -/

/-- Successive cuts in one coordinate yield a finite telescoping sum of slab volumes. -/
theorem exists_realBoxSlabSum {n N a b U L k : V}
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V)) (hk : k ∈ n)
    (ha : a ∈ realCoordinateSpace n)
    (hU : U ∈ realCoordinateSpace n ^ (ω : V))
    (hL : L ∈ realCoordinateSpace n ^ (ω : V))
    (hStart : (U ‘ (0 : V)) ‘ k = a ‘ k)
    (hAt : ∀ m ∈ (ω : V), (U ‘ m) ‘ k = (L ‘ m) ‘ k)
    (hFixedU : ∀ m ∈ (ω : V), ∀ i ∈ n, i ≠ k → (U ‘ m) ‘ i = b ‘ i)
    (hFixedL : ∀ m ∈ (ω : V), ∀ i ∈ n, i ≠ k → (L ‘ m) ‘ i = a ‘ i)
    (hLower : ∀ m ∈ N, realLE (a ‘ k) ((U ‘ m) ‘ k))
    (hIncreasing : ∀ m ∈ N, realLE ((U ‘ m) ‘ k) ((U ‘ (succ m)) ‘ k)) :
    ∃ s p, IsRealPartialSumSequence s p ∧
      (∀ m ∈ N, s ‘ m = realBoxVolume n (L ‘ m) (U ‘ (succ m))) ∧
      p ‘ N = realBoxVolume n a (U ‘ N) := by
  have hUv : ∀ m ∈ (ω : V), U ‘ m ∈ realCoordinateSpace n := fun m hm ↦
    range_subset_of_mem_function hU _ (value_mem_range hU hm)
  have hLv : ∀ m ∈ (ω : V), L ‘ m ∈ realCoordinateSpace n := fun m hm ↦
    range_subset_of_mem_function hL _ (value_mem_range hL hm)
  let F := fun m : V ↦ realBoxVolume n a (U ‘ m)
  let G := fun m : V ↦ realBoxVolume n (L ‘ m) (U ‘ (succ m))
  have hFd : ℒₛₑₜ-function₁[V] F := Language.DefinableFunction₃.comp
    (F := realBoxVolume) (.const n) (.const a)
    (Language.DefinableFunction₂.comp (F := value) (.const U) (.projection 0))
  have hGd : ℒₛₑₜ-function₁[V] G := Language.DefinableFunction₃.comp
    (F := realBoxVolume) (.const n)
    (Language.DefinableFunction₂.comp (F := value) (.const L) (.projection 0))
    (Language.DefinableFunction₂.comp (F := value) (.const U)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 0)))
  have hFMap : ∀ m ∈ (ω : V), F m ∈ (reals : V) := fun m hm ↦
    realBoxVolume_mem_reals hn ha (hUv m hm)
  have hGMap : ∀ m ∈ (ω : V), G m ∈ (reals : V) := fun m hm ↦
    realBoxVolume_mem_reals hn (hLv m hm) (hUv (succ m) (ω_succ_closed hm))
  let v := graphOfDefinable (ω : V) (reals : V) F hFd
  let s := graphOfDefinable (ω : V) (reals : V) G hGd
  have hv : v ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hFd hFMap
  have hs : s ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hGd hGMap
  have hvv : ∀ m ∈ (ω : V), v ‘ m = F m := fun _ hm ↦ value_graphOfDefinable hFd hFMap hm
  have hsv : ∀ m ∈ (ω : V), s ‘ m = G m := fun _ hm ↦ value_graphOfDefinable hGd hGMap hm
  have hZero : v ‘ (0 : V) = realZero := by
    rw [hvv 0 zero_mem_ω]
    apply realBoxVolume_empty
    apply realHalfOpenBox_eq_empty_of_bad_coordinate hk
    rw [hStart]
    intro hlt
    exact realLT_not_reverse_realLE hlt (realLE_refl hlt.1)
  have hStep : ∀ m ∈ N, v ‘ (succ m) = realAdd (v ‘ m) (s ‘ m) := by
    intro m hm
    have hmω := IsOrdinal.ω.transitive _ hN _ hm
    have hsmω := ω_succ_closed hmω
    rw [hvv (succ m) hsmω, hvv m hmω, hsv m hmω]
    apply realBoxVolume_coordinate_cut hn hk ha (hUv (succ m) hsmω)
      (hUv m hmω) (hLv m hmω) (hAt m hmω) (hLower m hm) (hIncreasing m hm)
    intro i hi hik
    exact ⟨(hFixedU m hmω i hi hik).trans (hFixedU (succ m) hsmω i hi hik).symm,
      hFixedL m hmω i hi hik⟩
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hs
  refine ⟨s, p, hp, ?_, ?_⟩
  · intro m hm
    exact hsv m (IsOrdinal.ω.transitive _ hN _ hm)
  · rw [hp.prefix_of_zero_increments hv hN hZero hStep, hvv N hN]

/-- Real volumes and running sums for an internally enumerated family of boxes. -/
def IsRealBoxVolumeSumSequence (n A B s p : V) : Prop :=
  IsRealPartialSumSequence s p ∧
    ∀ m ∈ (ω : V), s ‘ m = realBoxVolume n (A ‘ m) (B ‘ m)

instance IsRealBoxVolumeSumSequence.definable :
    ℒₛₑₜ-relation₅[V] IsRealBoxVolumeSumSequence := by
  unfold IsRealBoxVolumeSumSequence
  apply Language.Definable.and
  · zdef
  apply Language.Definable.all
  apply Language.Definable.imp
  · zdef
  exact Language.Definable.substitution
    (f := ![(fun v : Fin 6 → V ↦ (v 4) ‘ (v 0)),
      (fun v ↦ realBoxVolume (v 1) ((v 2) ‘ (v 0)) ((v 3) ‘ (v 0)))])
    Language.Definable.eq (by
      intro i
      fin_cases i
      · exact Language.DefinableFunction₂.comp (F := value) (.projection 4) (.projection 0)
      · exact Language.DefinableFunction₃.comp (F := realBoxVolume) (.projection 1)
          (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.projection 0))
          (Language.DefinableFunction₂.comp (F := value) (.projection 3) (.projection 0)))

theorem exists_realBoxVolumeSumSequence {n A B : V} (hn : n ∈ (ω : V))
    (hA : A ∈ realCoordinateSpace n ^ (ω : V))
    (hB : B ∈ realCoordinateSpace n ^ (ω : V)) :
    ∃ s p, IsRealBoxVolumeSumSequence n A B s p := by
  have hF : ℒₛₑₜ-function₁[V] (fun m ↦ realBoxVolume n (A ‘ m) (B ‘ m)) :=
    Language.DefinableFunction₃.comp (F := realBoxVolume) (.const n)
      (Language.DefinableFunction₂.comp (F := value) (.const A) (.projection 0))
      (Language.DefinableFunction₂.comp (F := value) (.const B) (.projection 0))
  have hFMap : ∀ m ∈ (ω : V), realBoxVolume n (A ‘ m) (B ‘ m) ∈ (reals : V) := fun m hm ↦
    realBoxVolume_mem_reals hn
      (range_subset_of_mem_function hA _ (value_mem_range hA hm))
      (range_subset_of_mem_function hB _ (value_mem_range hB hm))
  let s := graphOfDefinable (ω : V) (reals : V) (fun m ↦ realBoxVolume n (A ‘ m) (B ‘ m)) hF
  have hs : s ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hF hFMap
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hs
  exact ⟨s, p, hp, fun _ hm ↦ value_graphOfDefinable hF hFMap hm⟩

/-- Cutting every member of a finite box enumeration in one coordinate preserves volume. -/
theorem IsRealBoxVolumeSumSequence.prefix_coordinate_cuts {n N k A B U L s p t q v r : V}
    (hOriginal : IsRealBoxVolumeSumSequence n A B s p)
    (hLeft : IsRealBoxVolumeSumSequence n A U t q)
    (hRight : IsRealBoxVolumeSumSequence n L B v r)
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V)) (hk : k ∈ n)
    (hA : A ∈ realCoordinateSpace n ^ (ω : V))
    (hB : B ∈ realCoordinateSpace n ^ (ω : V))
    (hU : U ∈ realCoordinateSpace n ^ (ω : V))
    (hL : L ∈ realCoordinateSpace n ^ (ω : V))
    (hAt : ∀ m ∈ N, (U ‘ m) ‘ k = (L ‘ m) ‘ k)
    (hLower : ∀ m ∈ N, realLE ((A ‘ m) ‘ k) ((U ‘ m) ‘ k))
    (hUpper : ∀ m ∈ N, realLE ((U ‘ m) ‘ k) ((B ‘ m) ‘ k))
    (hOff : ∀ m ∈ N, ∀ i ∈ n, i ≠ k →
      (U ‘ m) ‘ i = (B ‘ m) ‘ i ∧ (L ‘ m) ‘ i = (A ‘ m) ‘ i) :
    p ‘ N = realAdd (q ‘ N) (r ‘ N) := by
  apply hLeft.1.prefix_add hRight.1 hOriginal.1 hN
  intro m hm
  have hmω := IsOrdinal.ω.transitive _ hN _ hm
  rw [hOriginal.2 m hmω, hLeft.2 m hmω, hRight.2 m hmω]
  exact realBoxVolume_coordinate_cut hn hk
    (range_subset_of_mem_function hA _ (value_mem_range hA hmω))
    (range_subset_of_mem_function hB _ (value_mem_range hB hmω))
    (range_subset_of_mem_function hU _ (value_mem_range hU hmω))
    (range_subset_of_mem_function hL _ (value_mem_range hL hmω))
    (hAt m hm) (hLower m hm) (hUpper m hm) (hOff m hm)

/-! ### Grid containment and volume-preserving grid refinements -/

/-- A cell separated at both endpoints in every coordinate cannot cross a half-open box boundary. -/
theorem realBox_grid_cell_subset_of_intersects {n a b G D x : V}
    (hD : D ∈ G) (hSpace : D ⊆ realCoordinateSpace n)
    (hLower : ∀ k ∈ n, IsRealBoxCutSeparated k (a ‘ k) G)
    (hUpper : ∀ k ∈ n, IsRealBoxCutSeparated k (b ‘ k) G)
    (hxD : x ∈ D) (hxBox : x ∈ realHalfOpenBox n a b) :
    D ⊆ realHalfOpenBox n a b := by
  intro y hy
  refine mem_realHalfOpenBox.mpr ⟨hSpace y hy, ?_⟩
  intro k hk
  have hxk := mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hxBox).2 k hk)
  have hLo : realLE (a ‘ k) (y ‘ k) := by
    rcases hLower k hk D hD with h | h
    · exact False.elim (realLT_not_reverse_realLE (h x hxD) hxk.2.1)
    · exact h y hy
  have hUp : realLT (y ‘ k) (b ‘ k) := by
    rcases hUpper k hk D hD with h | h
    · exact h y hy
    · exact False.elim (realLT_not_reverse_realLE hxk.2.2 (h x hxD))
  exact mem_realHalfOpenInterval.mpr ⟨hLo.2.1, hLo, hUp⟩

/-- Endpoint-separated cells are either contained in the box or disjoint from it. -/
theorem realBox_grid_cell_subset_or_disjoint {n a b G D : V}
    (hD : D ∈ G) (hSpace : D ⊆ realCoordinateSpace n)
    (hLower : ∀ k ∈ n, IsRealBoxCutSeparated k (a ‘ k) G)
    (hUpper : ∀ k ∈ n, IsRealBoxCutSeparated k (b ‘ k) G) :
    D ⊆ realHalfOpenBox n a b ∨ D ∩ realHalfOpenBox n a b = ∅ := by
  classical
  by_cases h : ∃ x ∈ D, x ∈ realHalfOpenBox n a b
  · obtain ⟨x, hxD, hxBox⟩ := h
    exact Or.inl (realBox_grid_cell_subset_of_intersects hD hSpace hLower hUpper hxD hxBox)
  · right
    ext x
    constructor
    · intro hx
      obtain ⟨hxD, hxBox⟩ := mem_inter_iff.mp hx
      exact False.elim (h ⟨x, hxD, hxBox⟩)
    · intro hx
      exact False.elim (not_mem_empty hx)

/-- A grid separated at all endpoints of a finite box partition refines that partition. -/
theorem realBox_grid_unique_parent {n C H G D : V}
    (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hD : D ∈ G) (hSpace : D ⊆ realCoordinateSpace n) (hDC : D ⊆ C)
    (hEndpoints : ∀ A ∈ H, ∀ a ∈ realCoordinateSpace n,
      ∀ b ∈ realCoordinateSpace n, A = realHalfOpenBox n a b →
        ∀ k ∈ n, IsRealBoxCutSeparated k (a ‘ k) G ∧
          IsRealBoxCutSeparated k (b ‘ k) G)
    (hne : IsNonempty D) : ∃! A, A ∈ H ∧ D ⊆ A := by
  obtain ⟨x, hxD⟩ := hne
  have hxC := hDC x hxD
  rw [← hH.2.2.1] at hxC
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxC
  have hDA : D ⊆ A := by
    rcases mem_realHalfOpenBoxes.mp (hH.1 A hA) with hEmpty | ⟨a, ha, b, hb, hBox⟩
    · rw [hEmpty] at hxA
      exact False.elim (not_mem_empty hxA)
    · rw [hBox] at hxA ⊢
      exact realBox_grid_cell_subset_of_intersects hD hSpace
        (fun k hk ↦ (hEndpoints A hA a ha b hb hBox k hk).1)
        (fun k hk ↦ (hEndpoints A hA a ha b hb hBox k hk).2) hxD hxA
  refine ⟨A, ⟨hA, hDA⟩, ?_⟩
  intro E hE
  by_contra hEA
  have hx := mem_inter_iff.mpr ⟨hE.2 x hxD, hDA x hxD⟩
  rw [hH.2.2.2 E hE.1 A hA hEA] at hx
  exact not_mem_empty hx

theorem HasRealBoxCutPartitionData.indexed_sum {n C J μ : V}
    (hData : HasRealBoxCutPartitionData n C J) (hn : n ∈ (ω : V))
    (hC : C ∈ realHalfOpenBoxes n)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    HasIndexedExtendedSum (μ ↾ J) J (μ ‘ C) := by
  rcases hData with hJ | ⟨a, ha, b, hb, u, hu, l, hl, rfl, rfl, hDisjoint, hVolume⟩
  · simpa only [hJ] using hasIndexedExtendedSum_restrict_singleton hμ hC
  · have hSum := hasIndexedExtendedSum_disjoint_pair hμ
      (mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, u, hu, rfl⟩))
      (mem_realHalfOpenBoxes.mpr (Or.inr ⟨l, hl, b, hb, rfl⟩)) hDisjoint hEmpty
    rwa [hMass a ha u hu, hMass l hl b hb,
      extendedNonnegativeRealAdd_eq_realAdd
        (realBoxVolume_mem_reals hn ha hu) (realBoxVolume_mem_reals hn hl hb),
      ← hVolume, ← hMass a ha b hb] at hSum

/-- Each coordinate cut has a separated, volume-preserving finite partition. -/
theorem exists_realBox_volume_cut_partition {n k t C μ : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hC : C ∈ realHalfOpenBoxes n)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    ∃ J, IsFinitePartitionIn (realHalfOpenBoxes n) C J ∧
      IsRealBoxCutSeparated k t J ∧ HasIndexedExtendedSum (μ ↾ J) J (μ ‘ C) := by
  obtain ⟨J, hJ, hSeparated, hData⟩ := exists_realBox_cut_partition_data hn hk ht hC
  exact ⟨J, hJ, hSeparated, hData.indexed_sum hn hC hμ hEmpty hMass⟩

/-- Simultaneous cutting preserves the indexed volume sum of a finite box partition. -/
theorem exists_realBox_volume_cut_refinement {n k t C H μ s : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b)
    (hs : HasIndexedExtendedSum (μ ↾ H) H s) :
    ∃ R ∈ (℘ (realHalfOpenBoxes n)) ^ H,
      (∀ A ∈ H, IsFinitePartitionIn (realHalfOpenBoxes n) A (R ‘ A) ∧
        IsRealBoxCutSeparated k t (R ‘ A) ∧
        HasIndexedExtendedSum (μ ↾ (R ‘ A)) (R ‘ A) (μ ‘ A)) ∧
      IsFinitePartitionIn (realHalfOpenBoxes n) C (⋃ˢ (R “ H)) ∧
      IsRealBoxCutSeparated k t (⋃ˢ (R “ H)) ∧
      HasIndexedExtendedSum (μ ↾ (⋃ˢ (R “ H))) (⋃ˢ (R “ H)) s := by
  have hP : ℒₛₑₜ-relation[V] (fun A J ↦ IsRealBoxCutSeparated k t J ∧
      HasIndexedExtendedSum (μ ↾ J) J (μ ‘ A)) := by zdef
  obtain ⟨R, hR, hRows, hPartition, _⟩ :=
    exists_finite_partition_assembly_of_definableRelation hH hP (fun A hA ↦
      exists_realBox_volume_cut_partition hn hk ht (hH.1 A hA) hμ hEmpty hMass)
  refine ⟨R, hR, hRows, hPartition, ?_, ?_⟩
  · intro D hD
    obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
    obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
    exact (hRows A hA).2.1 D ((value_eq_of_kpair_mem hR hAJ).symm ▸ hDJ)
  · exact finite_partition_refinement_indexed_sum hH hR (fun A hA ↦ (hRows A hA).1)
      hμ hEmpty hs (fun A hA ↦ (hRows A hA).2.2)

/-- An arbitrary finite family of coordinate cuts has a finite disjoint grid refinement
preserving the initial partition's indexed volume sum. -/
theorem exists_realBox_volume_grid_refinement {n C H K μ s : V}
    (hn : n ∈ (ω : V)) (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hK : IsFinite K) (hCuts : K ⊆ n ×ˢ (reals : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b)
    (hs : HasIndexedExtendedSum (μ ↾ H) H s) :
    ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
      (∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G) ∧
      HasIndexedExtendedSum (μ ↾ G) G s := by
  have h := finiteSet_induction
    (P := fun J : V ↦ J ⊆ n ×ˢ (reals : V) →
      ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
        (∀ z ∈ J, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G) ∧
        HasIndexedExtendedSum (μ ↾ G) G s)
    (by zdef) ?_ ?_ hK
  · exact h hCuts
  · intro _
    exact ⟨H, hH, (fun z hz ↦ False.elim (not_mem_empty hz)), hs⟩
  · intro z J ih hJ
    have hJsub : J ⊆ n ×ˢ (reals : V) := fun w hw ↦ hJ w (mem_insert.mpr (Or.inr hw))
    obtain ⟨G, hG, hSeparated, hSum⟩ := ih hJsub
    obtain ⟨k, hk, t, ht, rfl⟩ := mem_prod_iff.mp (hJ z (mem_insert.mpr (Or.inl rfl)))
    obtain ⟨R, hR, hRows, hNew, hNewCut, hNewSum⟩ :=
      exists_realBox_volume_cut_refinement hn hk ht hG hμ hEmpty hMass hSum
    refine ⟨⋃ˢ (R “ G), hNew, ?_, hNewSum⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | hwJ
    · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hNewCut
    · exact (hSeparated w hwJ).refinement hR (fun A hA ↦ (hRows A hA).1)

/-- Starting from a single box yields a grid partition whose total weight is that box's volume. -/
theorem exists_realBox_volume_grid_partition {n C K μ : V}
    (hn : n ∈ (ω : V)) (hC : C ∈ realHalfOpenBoxes n)
    (hK : IsFinite K) (hCuts : K ⊆ n ×ˢ (reals : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
      (∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G) ∧
      HasIndexedExtendedSum (μ ↾ G) G (μ ‘ C) := by
  have hH : IsFinitePartitionIn (realHalfOpenBoxes n) C ({C} : V) := by
    refine ⟨fun D hD ↦ (mem_singleton_iff.mp hD).symm ▸ hC,
      IsFinite.singleton C, sUnion_singleton_eq C, ?_⟩
    intro D hD E hE hDE
    exact False.elim (hDE ((mem_singleton_iff.mp hD).trans (mem_singleton_iff.mp hE).symm))
  exact exists_realBox_volume_grid_refinement hn hH hK hCuts hμ hEmpty hMass
    (hasIndexedExtendedSum_restrict_singleton hμ hC)

/-! ### Slab partitions, rectangular extension sums, and indexed volume sums -/

/-- A finite sequence of coordinate cuts supplies a finite disjoint partition and an enumerated
sum of its slab volumes. -/
theorem exists_realBoxSlabPartition {n N a b U L k : V}
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V)) (hk : k ∈ n)
    (ha : a ∈ realCoordinateSpace n)
    (hU : U ∈ realCoordinateSpace n ^ (ω : V))
    (hL : L ∈ realCoordinateSpace n ^ (ω : V))
    (hStart : (U ‘ (0 : V)) ‘ k = a ‘ k)
    (hAt : ∀ m ∈ (ω : V), (U ‘ m) ‘ k = (L ‘ m) ‘ k)
    (hFixedU : ∀ m ∈ (ω : V), ∀ i ∈ n, i ≠ k → (U ‘ m) ‘ i = b ‘ i)
    (hFixedL : ∀ m ∈ (ω : V), ∀ i ∈ n, i ≠ k → (L ‘ m) ‘ i = a ‘ i)
    (hLower : ∀ m ∈ N, realLE (a ‘ k) ((U ‘ m) ‘ k))
    (hIncreasing : ∀ m ∈ N, realLE ((U ‘ m) ‘ k) ((U ‘ (succ m)) ‘ k)) :
    ∃ D ∈ realHalfOpenBoxes n ^ (ω : V),
      (∀ m ∈ (ω : V), D ‘ m = realHalfOpenBox n (L ‘ m) (U ‘ (succ m))) ∧
      IsFinite (D “ N) ∧ ⋃ˢ (D “ N) = realHalfOpenBox n a (U ‘ N) ∧
      (∀ A ∈ D “ N, ∀ B ∈ D “ N, A ≠ B → A ∩ B = ∅) ∧
      (∀ i ∈ N, ∀ j ∈ N, i ≠ j → D ‘ i ∩ D ‘ j = ∅) ∧
      ∃ s p, IsRealPartialSumSequence s p ∧
        (∀ m ∈ N, s ‘ m = realBoxVolume n (L ‘ m) (U ‘ (succ m))) ∧
        p ‘ N = realBoxVolume n a (U ‘ N) := by
  have hUv : ∀ m ∈ (ω : V), U ‘ m ∈ realCoordinateSpace n := fun m hm ↦
    range_subset_of_mem_function hU _ (value_mem_range hU hm)
  have hLv : ∀ m ∈ (ω : V), L ‘ m ∈ realCoordinateSpace n := fun m hm ↦
    range_subset_of_mem_function hL _ (value_mem_range hL hm)
  let F := fun m : V ↦ realHalfOpenBox n a (U ‘ m)
  let G := fun m : V ↦ realHalfOpenBox n (L ‘ m) (U ‘ (succ m))
  have hFd : ℒₛₑₜ-function₁[V] F := by unfold F; zdef
  have hGd : ℒₛₑₜ-function₁[V] G := by unfold G; zdef
  have hFMap : ∀ m ∈ (ω : V), F m ∈ realHalfOpenBoxes n := fun m hm ↦
    mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, U ‘ m, hUv m hm, rfl⟩)
  have hGMap : ∀ m ∈ (ω : V), G m ∈ realHalfOpenBoxes n := fun m hm ↦
    mem_realHalfOpenBoxes.mpr
      (Or.inr ⟨L ‘ m, hLv m hm, U ‘ (succ m), hUv (succ m) (ω_succ_closed hm), rfl⟩)
  let C := graphOfDefinable (ω : V) (realHalfOpenBoxes n) F hFd
  let D := graphOfDefinable (ω : V) (realHalfOpenBoxes n) G hGd
  have hD : D ∈ realHalfOpenBoxes n ^ (ω : V) := graphOfDefinable_mem_function hGd hGMap
  have hCv : ∀ m ∈ (ω : V), C ‘ m = F m := fun _ hm ↦ value_graphOfDefinable hFd hFMap hm
  have hDv : ∀ m ∈ (ω : V), D ‘ m = G m := fun _ hm ↦ value_graphOfDefinable hGd hGMap hm
  have hZero : C ‘ (0 : V) = ∅ := by
    rw [hCv 0 zero_mem_ω]
    apply realHalfOpenBox_eq_empty_of_bad_coordinate hk
    rw [hStart]
    intro hlt
    exact realLT_not_reverse_realLE hlt (realLE_refl hlt.1)
  have hStep : ∀ m ∈ N, C ‘ m ∪ D ‘ m = C ‘ (succ m) ∧ C ‘ m ∩ D ‘ m = ∅ := by
    intro m hm
    have hmω := IsOrdinal.ω.transitive _ hN _ hm
    have hsω := ω_succ_closed hmω
    rw [hCv m hmω, hDv m hmω, hCv (succ m) hsω]
    apply realHalfOpenBox_coordinate_partition hk (hAt m hmω) (hLower m hm) (hIncreasing m hm)
    intro i hi hik
    exact ⟨(hFixedU m hmω i hi hik).trans (hFixedU (succ m) hsω i hi hik).symm,
      hFixedL m hmω i hi hik⟩
  obtain ⟨_, hFinite, hUnion, hDisjoint⟩ := finite_disjoint_increment_partition hD hN hZero hStep
  refine ⟨D, hD, hDv, hFinite, ?_, hDisjoint,
    finite_disjoint_increment_positions hD hN hZero hStep, ?_⟩
  · exact hUnion.trans (hCv N hN)
  · exact exists_realBoxSlabSum hn hN hk ha hU hL hStart hAt hFixedU hFixedL hLower hIncreasing

/-- Extending every box of a finite family by every interval of another finite family factors
the total volume into the two finite totals. -/
theorem realBox_rectangular_extension_sum {n N K A B a p l u b q X Y T P c r : V}
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V)) (hK : K ∈ (ω : V))
    (hBase : IsRealBoxVolumeSumSequence n A B a p)
    (hA : A ∈ realCoordinateSpace n ^ (ω : V))
    (hWidths : IsRealPartialSumSequence b q)
    (hWidthTerms : ∀ j ∈ K, b ‘ j = realHalfOpenSideLength (l ‘ j) (u ‘ j))
    (hRows : ∀ i ∈ N,
      IsRealBoxVolumeSumSequence (succ n) (X ‘ i) (Y ‘ i) (T ‘ i) (P ‘ i))
    (hX : ∀ i ∈ N, ∀ j ∈ K, (X ‘ i) ‘ j ∈ realCoordinateSpace (succ n))
    (hY : ∀ i ∈ N, ∀ j ∈ K, (Y ‘ i) ‘ j ∈ realCoordinateSpace (succ n))
    (hLower : ∀ i ∈ N, ∀ j ∈ K, ∀ k ∈ n, ((X ‘ i) ‘ j) ‘ k = (A ‘ i) ‘ k)
    (hUpper : ∀ i ∈ N, ∀ j ∈ K, ∀ k ∈ n, ((Y ‘ i) ‘ j) ‘ k = (B ‘ i) ‘ k)
    (hLastLower : ∀ i ∈ N, ∀ j ∈ K, ((X ‘ i) ‘ j) ‘ n = l ‘ j)
    (hLastUpper : ∀ i ∈ N, ∀ j ∈ K, ((Y ‘ i) ‘ j) ‘ n = u ‘ j)
    (hOuter : IsRealPartialSumSequence c r)
    (hTotals : ∀ i ∈ N, c ‘ i = (P ‘ i) ‘ K) :
    r ‘ N = realMul (p ‘ N) (q ‘ K) := by
  apply real_rectangular_product_sum hBase.1 hWidths hOuter hN hK
    (fun i hi ↦ (hRows i hi).1) ?_ hTotals
  intro i hi j hj
  have hiω := IsOrdinal.ω.transitive _ hN _ hi
  have hjω := IsOrdinal.ω.transitive _ hK _ hj
  rw [(hRows i hi).2 j hjω, hBase.2 i hiω, hWidthTerms j hj]
  have he := realBoxVolume_successor_of_prefix hn (hX i hi j hj) (hY i hi j hj)
    (range_subset_of_mem_function hA _ (value_mem_range hA hiω))
    (fun k hk ↦ (hLower i hi j hj k hk).symm)
    (fun k hk ↦ (hUpper i hi j hj k hk).symm)
  simpa only [hLastLower i hi j hj, hLastUpper i hi j hj] using he

theorem IsRealBoxVolumeSumSequence.prefix_to_indexed {n A B s p N f : V}
    (hs : IsRealBoxVolumeSumSequence n A B s p)
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hA : A ∈ realCoordinateSpace n ^ (ω : V))
    (hB : B ∈ realCoordinateSpace n ^ (ω : V))
    (hf : f ∈ (extendedNonnegativeReals : V) ^ N)
    (hTerms : ∀ i ∈ N, f ‘ i = realBoxVolume n (A ‘ i) (B ‘ i)) :
    HasIndexedExtendedSum f N (p ‘ N) := by
  refine hs.1.prefix_to_indexed ?_ hN hf ?_
  · intro i hi
    rw [hs.2 i hi]
    exact realBoxVolume_nonnegative hn
      (range_subset_of_mem_function hA _ (value_mem_range hA hi))
      (range_subset_of_mem_function hB _ (value_mem_range hB hi))
  · intro i hi
    rw [hTerms i hi, hs.2 i (IsOrdinal.ω.transitive _ hN _ hi)]

/-- A bijective enumeration of a finite box family transports the enumerated volume sum to its
set-indexed sum. -/
theorem IsRealBoxVolumeSumSequence.relabelled_indexed {n A B s p N H e μ : V}
    (hs : IsRealBoxVolumeSumSequence n A B s p)
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hA : A ∈ realCoordinateSpace n ^ (ω : V))
    (hB : B ∈ realCoordinateSpace n ^ (ω : V))
    (he : Bijective e N H) (hμ : μ ∈ (extendedNonnegativeReals : V) ^ H)
    (hTerms : ∀ i ∈ N, μ ‘ (e ‘ i) = realBoxVolume n (A ‘ i) (B ‘ i)) :
    HasIndexedExtendedSum μ H (p ‘ N) := by
  have hF : ℒₛₑₜ-function₁[V] (fun i ↦ μ ‘ (e ‘ i)) := by zdef
  have hFMap : ∀ i ∈ N, μ ‘ (e ‘ i) ∈ (extendedNonnegativeReals : V) := fun i hi ↦
    range_subset_of_mem_function hμ _ (value_mem_range hμ
      (range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)))
  let f := graphOfDefinable N (extendedNonnegativeReals : V) (fun i ↦ μ ‘ (e ‘ i)) hF
  have hf : f ∈ (extendedNonnegativeReals : V) ^ N := graphOfDefinable_mem_function hF hFMap
  have hfv : ∀ i ∈ N, f ‘ i = μ ‘ (e ‘ i) := fun _ hi ↦ value_graphOfDefinable hF hFMap hi
  have hSum := hs.prefix_to_indexed hn hN hA hB hf
    (fun i hi ↦ (hfv i hi).trans (hTerms i hi))
  refine ⟨hμ, ?_⟩
  have hSup := hSum.2
  rw [finiteExtendedSubsums_eq_of_bijective_relabelling he hfv] at hSup
  exact hSup

/-- A disjoint finite box enumeration gives an indexed volume sum on its set of boxes. -/
theorem IsRealBoxVolumeSumSequence.disjoint_family_indexed {n A B s p D N μ : V}
    (hs : IsRealBoxVolumeSumSequence n A B s p)
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hA : A ∈ realCoordinateSpace n ^ (ω : V))
    (hB : B ∈ realCoordinateSpace n ^ (ω : V))
    (hD : D ∈ realHalfOpenBoxes n ^ (ω : V))
    (hLabel : ∀ i ∈ N, D ‘ i = realHalfOpenBox n (A ‘ i) (B ‘ i))
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → D ‘ i ∩ D ‘ j = ∅)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ (D “ N))
    (hTerms : ∀ i ∈ N, μ ‘ (D ‘ i) = realBoxVolume n (A ‘ i) (B ‘ i)) :
    HasIndexedExtendedSum μ (D “ N) (p ‘ N) := by
  classical
  have hNonneg : ∀ i ∈ (ω : V), realLE realZero (s ‘ i) := by
    intro i hi
    rw [hs.2 i hi]
    exact realBoxVolume_nonnegative hn
      (range_subset_of_mem_function hA _ (value_mem_range hA hi))
      (range_subset_of_mem_function hB _ (value_mem_range hB hi))
  refine finite_zero_family_indexed_sum (hs.1.to_extended_partial hNonneg) hD hN hμ ?_ ?_
  · intro i hi
    exact (hs.2 i (IsOrdinal.ω.transitive _ hN _ hi)).trans (hTerms i hi).symm
  · intro i hi j hj he
    by_cases hij : i = j
    · exact Or.inl hij
    · have hEmpty := hDisjoint i hi j hj hij
      rw [← he, inter_self] at hEmpty
      right
      left
      rw [hs.2 i (IsOrdinal.ω.transitive _ hN _ hi)]
      exact realBoxVolume_empty ((hLabel i hi).symm.trans hEmpty)

/-- Volume-preserving refinements of finitely many disjoint boxes preserve the total sum. -/
theorem realBox_refinement_rows_indexed {n N A B a p R μ : V}
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hA : A ∈ realCoordinateSpace n ^ (ω : V))
    (hB : B ∈ realCoordinateSpace n ^ (ω : V))
    (hSum : IsRealBoxVolumeSumSequence n A B a p)
    (hR : R ∈ (℘ (realHalfOpenBoxes n)) ^ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hFinite : ∀ i ∈ N, IsFinite (R ‘ i))
    (hCover : ∀ i ∈ N, ⋃ˢ (R ‘ i) = realHalfOpenBox n (A ‘ i) (B ‘ i))
    (hParents : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      realHalfOpenBox n (A ‘ i) (B ‘ i) ∩ realHalfOpenBox n (A ‘ j) (B ‘ j) = ∅)
    (hRowSums : ∀ i ∈ N, HasIndexedExtendedSum (μ ↾ (R ‘ i)) (R ‘ i)
      (realBoxVolume n (A ‘ i) (B ‘ i))) :
    HasIndexedExtendedSum (μ ↾ (⋃ˢ (R “ N))) (⋃ˢ (R “ N)) (p ‘ N) := by
  have hNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i) := by
    intro i hi
    rw [hSum.2 i hi]
    exact realBoxVolume_nonnegative hn
      (range_subset_of_mem_function hA _ (value_mem_range hA hi))
      (range_subset_of_mem_function hB _ (value_mem_range hB hi))
  refine finite_rows_indexedExtendedSum hR hμ (hSum.1.to_extended_partial hNonneg)
    hN hFinite ?_ ?_
  · intro i hi
    rw [hSum.2 i (IsOrdinal.ω.transitive _ hN _ hi)]
    exact hRowSums i hi
  · intro i hi j hj hij D hDi hDj
    have hDEmpty : D = ∅ := by
      ext x
      constructor
      · intro hx
        have hxi := mem_sUnion_iff.mpr ⟨D, hDi, hx⟩
        have hxj := mem_sUnion_iff.mpr ⟨D, hDj, hx⟩
        rw [hCover i hi] at hxi
        rw [hCover j hj] at hxj
        have hbad := mem_inter_iff.mpr ⟨hxi, hxj⟩
        rw [hParents i hi j hj hij] at hbad
        exact False.elim (not_mem_empty hbad)
      · intro hx
        exact False.elim (not_mem_empty hx)
    rw [hDEmpty, hEmpty]

/-! ### Partition endpoint cuts and coordinate extensions -/

/-- A finite family of boxes has finitely many coordinate endpoints. -/
theorem exists_realBox_partition_endpoint_cuts {n H : V}
    (hn : n ∈ (ω : V)) (hFinite : IsFinite H)
    (hBoxes : H ⊆ realHalfOpenBoxes n) :
    ∃ K, IsFinite K ∧ K ⊆ n ×ˢ (reals : V) ∧
      ∀ A ∈ H, A = ∅ ∨ ∃ a ∈ realCoordinateSpace n,
        ∃ b ∈ realCoordinateSpace n, A = realHalfOpenBox n a b ∧ a ⊆ K ∧ b ⊆ K := by
  have h := finiteSet_induction
    (P := fun J : V ↦ J ⊆ realHalfOpenBoxes n →
      ∃ K, IsFinite K ∧ K ⊆ n ×ˢ (reals : V) ∧
        ∀ A ∈ J, A = ∅ ∨ ∃ a ∈ realCoordinateSpace n,
          ∃ b ∈ realCoordinateSpace n, A = realHalfOpenBox n a b ∧ a ⊆ K ∧ b ⊆ K)
    (by zdef) ?_ ?_ hFinite
  · exact h hBoxes
  · intro _
    exact ⟨∅, by simpa only [zero_def] using (IsFinite.of_mem_ω (zero_mem_ω (V := V))),
      empty_subset _, fun A hA ↦ False.elim (not_mem_empty hA)⟩
  · intro A J ih hJ
    obtain ⟨K, hKF, hKsub, hEndpoints⟩ := ih
      (fun B hB ↦ hJ B (mem_insert.mpr (Or.inr hB)))
    rcases mem_realHalfOpenBoxes.mp (hJ A (mem_insert.mpr (Or.inl rfl))) with hEmpty |
      ⟨a, ha, b, hb, hBox⟩
    · refine ⟨K, hKF, hKsub, ?_⟩
      intro B hB
      rcases mem_insert.mp hB with rfl | hB
      · exact Or.inl hEmpty
      · exact hEndpoints B hB
    · have haF : IsFinite a := (IsFinite.of_mem_ω hn).of_cardLE
        (graph_cardEQ_domain_of_mem_function ha).le
      have hbF : IsFinite b := (IsFinite.of_mem_ω hn).of_cardLE
        (graph_cardEQ_domain_of_mem_function hb).le
      refine ⟨K ∪ (a ∪ b), hKF.union (haF.union hbF), ?_, ?_⟩
      · intro z hz
        rcases mem_union_iff.mp hz with hz | hz
        · exact hKsub z hz
        · rcases mem_union_iff.mp hz with hz | hz
          · exact subset_prod_of_mem_function ha z hz
          · exact subset_prod_of_mem_function hb z hz
      · intro B hB
        rcases mem_insert.mp hB with rfl | hB
        · exact Or.inr ⟨a, ha, b, hb, hBox,
            fun z hz ↦ mem_union_iff.mpr (Or.inr (mem_union_iff.mpr (Or.inl hz))),
            fun z hz ↦ mem_union_iff.mpr (Or.inr (mem_union_iff.mpr (Or.inr hz)))⟩
        · rcases hEndpoints B hB with hEmpty | ⟨c, hc, d, hd, hBox, hcK, hdK⟩
          · exact Or.inl hEmpty
          · exact Or.inr ⟨c, hc, d, hd, hBox,
              fun z hz ↦ mem_union_iff.mpr (Or.inl (hcK z hz)),
              fun z hz ↦ mem_union_iff.mpr (Or.inl (hdK z hz))⟩

/-- Any finite box partition admits a grid with the total volume of the original box where every
nonempty grid cell lies in a unique member of the partition. -/
theorem exists_realBox_partition_compatible_volume_grid {n C H μ : V}
    (hn : n ∈ (ω : V)) (hC : C ∈ realHalfOpenBoxes n)
    (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
      HasIndexedExtendedSum (μ ↾ G) G (μ ‘ C) ∧
      ∀ D ∈ G, IsNonempty D → ∃! A, A ∈ H ∧ D ⊆ A := by
  obtain ⟨K, hKF, hKsub, hEndpoints⟩ :=
    exists_realBox_partition_endpoint_cuts hn hH.2.1 hH.1
  obtain ⟨G, hG, hSep, hSum⟩ :=
    exists_realBox_volume_grid_partition hn hC hKF hKsub hμ hEmpty hMass
  refine ⟨G, hG, hSum, ?_⟩
  intro D hD hne
  obtain ⟨x, hxD⟩ := hne
  have hxC : x ∈ C := hG.2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hD, hxD⟩
  rw [← hH.2.2.1] at hxC
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxC
  have hSpace : D ⊆ realCoordinateSpace n :=
    (mem_sep_iff.mp (hG.1 D hD)).1 |> mem_power_iff.mp
  have hDA : D ⊆ A := by
    rcases hEndpoints A hA with hEmptyA | ⟨a, ha, b, hb, hBox, haK, hbK⟩
    · rw [hEmptyA] at hxA
      exact False.elim (not_mem_empty hxA)
    · have hCuts : ∀ f ∈ realCoordinateSpace n, f ⊆ K →
          ∀ k ∈ n, IsRealBoxCutSeparated k (f ‘ k) G := by
        intro f hf hfK k hk
        obtain ⟨y, _, hky⟩ := exists_of_mem_function hf k hk
        have hPair : ⟨k, f ‘ k⟩ₖ ∈ f := by
          simpa only [value_eq_of_kpair_mem hf hky] using hky
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hSep _ (hfK _ hPair)
      rw [hBox] at hxA ⊢
      exact realBox_grid_cell_subset_of_intersects hD hSpace
        (hCuts a ha haK) (hCuts b hb hbK) hxD hxA
  refine ⟨A, ⟨hA, hDA⟩, ?_⟩
  intro E hE
  by_contra hEA
  have hx := mem_inter_iff.mpr ⟨hE.2 x hxD, hDA x hxD⟩
  rw [hH.2.2.2 E hE.1 A hA hEA] at hx
  exact not_mem_empty hx

/-- Append each term of a real sequence to the same coordinate tuple. -/
theorem exists_realCoordinateExtensionSequence {n a t : V}
    (ha : a ∈ realCoordinateSpace n) (ht : t ∈ (reals : V) ^ (ω : V)) :
    ∃ E ∈ realCoordinateSpace (succ n) ^ (ω : V),
      ∀ i ∈ (ω : V), E ‘ i = functionAppend a n (t ‘ i) := by
  have hF : ℒₛₑₜ-function₁[V] (fun i ↦ functionAppend a n (t ‘ i)) := by zdef
  have hFMap : ∀ i ∈ (ω : V), functionAppend a n (t ‘ i) ∈ realCoordinateSpace (succ n) :=
    fun i hi ↦ functionAppend_mem_function ha
      (range_subset_of_mem_function ht _ (value_mem_range ht hi))
  exact ⟨graphOfDefinable (ω : V) (realCoordinateSpace (succ n))
      (fun i ↦ functionAppend a n (t ‘ i)) hF,
    graphOfDefinable_mem_function hF hFMap, fun _ hi ↦ value_graphOfDefinable hF hFMap hi⟩

/-- A finite increasing list of cuts extends a base box to a finite disjoint slab partition. -/
theorem exists_realBoxExtensionPartition {n N a b t : V}
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (ht : t ∈ (reals : V) ^ (ω : V))
    (hLower : ∀ i ∈ N, realLE (t ‘ (0 : V)) (t ‘ i))
    (hIncreasing : ∀ i ∈ N, realLE (t ‘ i) (t ‘ (succ i))) :
    ∃ D ∈ realHalfOpenBoxes (succ n) ^ (ω : V),
      (∀ i ∈ (ω : V), D ‘ i = realHalfOpenBox (succ n)
        (functionAppend a n (t ‘ i)) (functionAppend b n (t ‘ (succ i)))) ∧
      IsFinite (D “ N) ∧
      ⋃ˢ (D “ N) = realHalfOpenBox (succ n)
        (functionAppend a n (t ‘ (0 : V))) (functionAppend b n (t ‘ N)) ∧
      (∀ A ∈ D “ N, ∀ B ∈ D “ N, A ≠ B → A ∩ B = ∅) ∧
      (∀ i ∈ N, ∀ j ∈ N, i ≠ j → D ‘ i ∩ D ‘ j = ∅) ∧
      ∃ s p, IsRealPartialSumSequence s p ∧
        (∀ i ∈ N, s ‘ i = realBoxVolume (succ n)
          (functionAppend a n (t ‘ i)) (functionAppend b n (t ‘ (succ i)))) ∧
        p ‘ N = realMul (realBoxVolume n a b)
          (realHalfOpenSideLength (t ‘ (0 : V)) (t ‘ N)) := by
  have htv : ∀ i ∈ (ω : V), t ‘ i ∈ (reals : V) := fun i hi ↦
    range_subset_of_mem_function ht _ (value_mem_range ht hi)
  obtain ⟨L, hL, hLv⟩ := exists_realCoordinateExtensionSequence ha ht
  obtain ⟨U, hU, hUv⟩ := exists_realCoordinateExtensionSequence hb ht
  let aa := functionAppend a n (t ‘ (0 : V))
  let bb := functionAppend b n (t ‘ N)
  have hAA : aa ∈ realCoordinateSpace (succ n) :=
    functionAppend_mem_function ha (htv 0 zero_mem_ω)
  have hBB : bb ∈ realCoordinateSpace (succ n) :=
    functionAppend_mem_function hb (htv N hN)
  have hStart : (U ‘ (0 : V)) ‘ n = aa ‘ n := by
    rw [hUv 0 zero_mem_ω]
    exact (functionAppend_value_last hb (htv 0 zero_mem_ω)).trans
      (functionAppend_value_last ha (htv 0 zero_mem_ω)).symm
  have hAt : ∀ i ∈ (ω : V), (U ‘ i) ‘ n = (L ‘ i) ‘ n := by
    intro i hi
    rw [hUv i hi, hLv i hi, functionAppend_value_last hb (htv i hi),
      functionAppend_value_last ha (htv i hi)]
  have hFixedU : ∀ i ∈ (ω : V), ∀ k ∈ succ n, k ≠ n → (U ‘ i) ‘ k = bb ‘ k := by
    intro i hi k hk hkn
    have hkn' : k ∈ n := (mem_succ_iff.mp hk).resolve_left hkn
    rw [hUv i hi]
    exact (functionAppend_value_old hb (htv i hi) hkn').trans
      (functionAppend_value_old hb (htv N hN) hkn').symm
  have hFixedL : ∀ i ∈ (ω : V), ∀ k ∈ succ n, k ≠ n → (L ‘ i) ‘ k = aa ‘ k := by
    intro i hi k hk hkn
    have hkn' : k ∈ n := (mem_succ_iff.mp hk).resolve_left hkn
    rw [hLv i hi]
    exact (functionAppend_value_old ha (htv i hi) hkn').trans
      (functionAppend_value_old ha (htv 0 zero_mem_ω) hkn').symm
  have hLow : ∀ i ∈ N, realLE (aa ‘ n) ((U ‘ i) ‘ n) := by
    intro i hi
    have hiω := IsOrdinal.ω.transitive _ hN _ hi
    change realLE ((functionAppend a n (t ‘ (0 : V))) ‘ n) ((U ‘ i) ‘ n)
    rw [hUv i hiω, functionAppend_value_last ha (htv 0 zero_mem_ω),
      functionAppend_value_last hb (htv i hiω)]
    exact hLower i hi
  have hInc : ∀ i ∈ N, realLE ((U ‘ i) ‘ n) ((U ‘ (succ i)) ‘ n) := by
    intro i hi
    have hiω := IsOrdinal.ω.transitive _ hN _ hi
    rw [hUv i hiω, hUv (succ i) (ω_succ_closed hiω),
      functionAppend_value_last hb (htv i hiω),
      functionAppend_value_last hb (htv (succ i) (ω_succ_closed hiω))]
    exact hIncreasing i hi
  obtain ⟨D, hD, hLabels, hFinite, hUnion, hDisjoint, hPositions, s, p, hs, hTerms, hTotal⟩ :=
    exists_realBoxSlabPartition (ω_succ_closed hn) hN (mem_succ_self n) hAA hU hL
      hStart hAt hFixedU hFixedL hLow hInc
  refine ⟨D, hD, ?_, hFinite, ?_, hDisjoint, hPositions, s, p, hs, ?_, ?_⟩
  · intro i hi
    rw [hLabels i hi, hLv i hi, hUv (succ i) (ω_succ_closed hi)]
  · simpa only [aa, hUv N hN] using hUnion
  · intro i hi
    have hiω := IsOrdinal.ω.transitive _ hN _ hi
    rw [hTerms i hi, hLv i hiω, hUv (succ i) (ω_succ_closed hiω)]
  · rw [hTotal, hUv N hN]
    have he := realBoxVolume_successor_of_prefix hn hAA hBB ha
      (fun k hk ↦ (functionAppend_value_old ha (htv 0 zero_mem_ω) hk).symm)
      (fun k hk ↦ (functionAppend_value_old hb (htv N hN) hk).symm)
    simpa only [aa, bb, functionAppend_value_last ha (htv 0 zero_mem_ω),
      functionAppend_value_last hb (htv N hN)] using he

/-- Slab partitions satisfy set-indexed volume additivity with empty repetitions collapsed. -/
theorem exists_realBoxSlabIndexedPartition {n N a b U L k μ : V}
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V)) (hk : k ∈ n)
    (ha : a ∈ realCoordinateSpace n)
    (hU : U ∈ realCoordinateSpace n ^ (ω : V))
    (hL : L ∈ realCoordinateSpace n ^ (ω : V))
    (hStart : (U ‘ (0 : V)) ‘ k = a ‘ k)
    (hAt : ∀ m ∈ (ω : V), (U ‘ m) ‘ k = (L ‘ m) ‘ k)
    (hFixedU : ∀ m ∈ (ω : V), ∀ i ∈ n, i ≠ k → (U ‘ m) ‘ i = b ‘ i)
    (hFixedL : ∀ m ∈ (ω : V), ∀ i ∈ n, i ≠ k → (L ‘ m) ‘ i = a ‘ i)
    (hLower : ∀ m ∈ N, realLE (a ‘ k) ((U ‘ m) ‘ k))
    (hIncreasing : ∀ m ∈ N, realLE ((U ‘ m) ‘ k) ((U ‘ (succ m)) ‘ k))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hMass : ∀ c ∈ realCoordinateSpace n, ∀ d ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n c d) = realBoxVolume n c d) :
    ∃ H, H ⊆ realHalfOpenBoxes n ∧ IsFinite H ∧
      ⋃ˢ H = realHalfOpenBox n a (U ‘ N) ∧
      (∀ D ∈ H, ∀ E ∈ H, D ≠ E → D ∩ E = ∅) ∧
      HasIndexedExtendedSum (μ ↾ H) H (realBoxVolume n a (U ‘ N)) := by
  obtain ⟨D, hD, hDv, hFinite, hUnion, hDisjoint, hPositions, s, p, hp, hsv, hEnd⟩ :=
    exists_realBoxSlabPartition hn hN hk ha hU hL hStart hAt hFixedU hFixedL hLower hIncreasing
  let H := D “ N
  have hHB : H ⊆ realHalfOpenBoxes n := image_subset_of_mem_function hD
  have hν : μ ↾ H ∈ (extendedNonnegativeReals : V) ^ H :=
    restrict_mem_function_of_mapsTo hμ hHB (fun C hC ↦
      range_subset_of_mem_function hμ _ (value_mem_range hμ (hHB C hC)))
  have hDI : ∀ i ∈ N, D ‘ i ∈ H := by
    intro i hi
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function hD i (IsOrdinal.ω.transitive _ hN _ hi)
    exact (value_eq_of_kpair_mem hD hiy).symm ▸ mem_image_iff.mpr ⟨i, hi, hiy⟩
  have hUv : ∀ i ∈ (ω : V), U ‘ i ∈ realCoordinateSpace n := fun i hi ↦
    range_subset_of_mem_function hU _ (value_mem_range hU hi)
  have hLv : ∀ i ∈ (ω : V), L ‘ i ∈ realCoordinateSpace n := fun i hi ↦
    range_subset_of_mem_function hL _ (value_mem_range hL hi)
  have hSum : HasIndexedExtendedSum (μ ↾ H) H (p ‘ N) := by
    refine real_finite_zero_family_indexed_sum hp hD hN ?_ hν ?_ ?_
    · intro i hi
      have hiω := IsOrdinal.ω.transitive _ hN _ hi
      rw [hsv i hi]
      exact realBoxVolume_nonnegative hn (hLv i hiω) (hUv (succ i) (ω_succ_closed hiω))
    · intro i hi
      have hiω := IsOrdinal.ω.transitive _ hN _ hi
      rw [restrict_value_eq_on_domain hμ hν (hDI i hi), hDv i hiω,
        hMass _ (hLv i hiω) _ (hUv (succ i) (ω_succ_closed hiω)), hsv i hi]
    · intro i hi j hj he
      by_cases hij : i = j
      · exact Or.inl hij
      · have hEmpty := hPositions i hi j hj hij
        rw [← he, inter_self] at hEmpty
        have hiω := IsOrdinal.ω.transitive _ hN _ hi
        rw [hDv i hiω] at hEmpty
        exact Or.inr (Or.inl ((hsv i hi).trans (realBoxVolume_empty hEmpty)))
  refine ⟨H, hHB, hFinite, hUnion, hDisjoint, ?_⟩
  rwa [hEnd] at hSum

/-- The constructed extension partition has an indexed sum on its set of cells. -/
theorem exists_realBoxExtensionIndexedPartition {n N a b t μ : V}
    (hn : n ∈ (ω : V)) (hN : N ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (ht : t ∈ (reals : V) ^ (ω : V))
    (hLower : ∀ i ∈ N, realLE (t ‘ (0 : V)) (t ‘ i))
    (hIncreasing : ∀ i ∈ N, realLE (t ‘ i) (t ‘ (succ i)))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes (succ n))
    (hMass : ∀ c ∈ realCoordinateSpace (succ n), ∀ d ∈ realCoordinateSpace (succ n),
      μ ‘ (realHalfOpenBox (succ n) c d) = realBoxVolume (succ n) c d) :
    ∃ H, H ⊆ realHalfOpenBoxes (succ n) ∧ IsFinite H ∧
      ⋃ˢ H = realHalfOpenBox (succ n)
        (functionAppend a n (t ‘ (0 : V))) (functionAppend b n (t ‘ N)) ∧
      (∀ C ∈ H, ∀ E ∈ H, C ≠ E → C ∩ E = ∅) ∧
      HasIndexedExtendedSum (μ ↾ H) H
        (realMul (realBoxVolume n a b) (realHalfOpenSideLength (t ‘ (0 : V)) (t ‘ N))) := by
  obtain ⟨D, hD, hLabels, hFinite, hUnion, hDisjoint, hPositions, s, p, hp, hTerms, hTotal⟩ :=
    exists_realBoxExtensionPartition hn hN ha hb ht hLower hIncreasing
  let H := D “ N
  have hHB : H ⊆ realHalfOpenBoxes (succ n) := image_subset_of_mem_function hD
  have hν : μ ↾ H ∈ (extendedNonnegativeReals : V) ^ H :=
    restrict_mem_function_of_mapsTo hμ hHB (fun C hC ↦
      range_subset_of_mem_function hμ _ (value_mem_range hμ (hHB C hC)))
  have hDI : ∀ i ∈ N, D ‘ i ∈ H := by
    intro i hi
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function hD i (IsOrdinal.ω.transitive _ hN _ hi)
    exact (value_eq_of_kpair_mem hD hiy).symm ▸ mem_image_iff.mpr ⟨i, hi, hiy⟩
  have htv : ∀ i ∈ (ω : V), t ‘ i ∈ (reals : V) := fun i hi ↦
    range_subset_of_mem_function ht _ (value_mem_range ht hi)
  have hSum : HasIndexedExtendedSum (μ ↾ H) H (p ‘ N) := by
    refine real_finite_zero_family_indexed_sum hp hD hN ?_ hν ?_ ?_
    · intro i hi
      have hiω := IsOrdinal.ω.transitive _ hN _ hi
      rw [hTerms i hi]
      exact realBoxVolume_nonnegative (ω_succ_closed hn)
        (functionAppend_mem_function ha (htv i hiω))
        (functionAppend_mem_function hb (htv (succ i) (ω_succ_closed hiω)))
    · intro i hi
      have hiω := IsOrdinal.ω.transitive _ hN _ hi
      rw [restrict_value_eq_on_domain hμ hν (hDI i hi), hLabels i hiω,
        hMass _ (functionAppend_mem_function ha (htv i hiω))
          _ (functionAppend_mem_function hb (htv (succ i) (ω_succ_closed hiω))), hTerms i hi]
    · intro i hi j hj he
      by_cases hij : i = j
      · exact Or.inl hij
      · have hEmpty := hPositions i hi j hj hij
        rw [← he, inter_self] at hEmpty
        have hiω := IsOrdinal.ω.transitive _ hN _ hi
        rw [hLabels i hiω] at hEmpty
        exact Or.inr (Or.inl ((hTerms i hi).trans (realBoxVolume_empty hEmpty)))
  refine ⟨H, hHB, hFinite, hUnion, hDisjoint, ?_⟩
  rwa [hTotal] at hSum

/-! ### Endpoint-supported grids and comparison of grid sums -/

/-- All endpoints of a nonempty box belong to the specified coordinate-cut set. -/
def HasRealBoxEndpointSupport (n K C : V) : Prop :=
  C = ∅ ∨ ∃ a ∈ realCoordinateSpace n, ∃ b ∈ realCoordinateSpace n,
    C = realHalfOpenBox n a b ∧ a ⊆ K ∧ b ⊆ K

instance HasRealBoxEndpointSupport.definable :
    ℒₛₑₜ-relation₃[V] HasRealBoxEndpointSupport := by
  unfold HasRealBoxEndpointSupport; zdef

theorem HasRealBoxEndpointSupport.mono {n K L C : V}
    (h : HasRealBoxEndpointSupport n K C) (hKL : K ⊆ L) :
    HasRealBoxEndpointSupport n L C := by
  rcases h with hEmpty | ⟨a, ha, b, hb, hBox, haK, hbK⟩
  · exact Or.inl hEmpty
  · exact Or.inr ⟨a, ha, b, hb, hBox,
      fun z hz ↦ hKL z (haK z hz), fun z hz ↦ hKL z (hbK z hz)⟩

/-- Nonempty boxes have unique endpoints, so support is independent of representation. -/
theorem HasRealBoxEndpointSupport.endpoints {n K C a b : V}
    (h : HasRealBoxEndpointSupport n K C) (hne : C ≠ ∅)
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n)
    (hBox : C = realHalfOpenBox n a b) : a ⊆ K ∧ b ⊆ K := by
  rcases h with hEmpty | ⟨c, hc, d, hd, hCD, hcK, hdK⟩
  · exact False.elim (hne hEmpty)
  · obtain ⟨rfl, rfl⟩ := realHalfOpenBox_endpoints_unique hc hd ha hb
      (fun he ↦ hne (hCD.trans he)) (hCD.symm.trans hBox)
    exact ⟨hcK, hdK⟩

/-- Replacing a coordinate by a supported cut does not introduce new endpoints. -/
theorem realCoordinateReplacement_endpoint_support {n K a u k t : V}
    (ha : a ∈ realCoordinateSpace n) (hu : u ∈ realCoordinateSpace n)
    (haK : a ⊆ K) (hCut : ⟨k, t⟩ₖ ∈ K) (hut : u ‘ k = t)
    (hOff : ∀ i ∈ n, i ≠ k → u ‘ i = a ‘ i) : u ⊆ K := by
  intro z hz
  obtain ⟨i, hi, y, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hu z hz)
  have hy := value_eq_of_kpair_mem hu hz
  by_cases hik : i = k
  · subst i
    have he : y = t := hy.symm.trans hut
    exact he.symm ▸ hCut
  · have hia : a ‘ i = y := (hOff i hi hik).symm.trans hy
    obtain ⟨w, _, hiw⟩ := exists_of_mem_function ha i hi
    have hw : w = y := (value_eq_of_kpair_mem ha hiw).symm.trans hia
    exact haK _ (hw ▸ hiw)

/-- A supported coordinate cut preserves endpoint support and volume. -/
theorem exists_realBox_supported_volume_cut_partition {n K k t C μ : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hC : C ∈ realHalfOpenBoxes n) (hSupport : HasRealBoxEndpointSupport n K C)
    (hCut : ⟨k, t⟩ₖ ∈ K)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    ∃ J, IsFinitePartitionIn (realHalfOpenBoxes n) C J ∧
      IsRealBoxCutSeparated k t J ∧ HasIndexedExtendedSum (μ ↾ J) J (μ ‘ C) ∧
      ∀ D ∈ J, HasRealBoxEndpointSupport n K D := by
  classical
  obtain ⟨J, hJ, hSep, hData, hEndpoints⟩ :=
    exists_realBox_cut_partition_endpoint_data hn hk ht hC
  refine ⟨J, hJ, hSep, hData.indexed_sum hn hC hμ hEmpty hMass, ?_⟩
  intro D hD
  by_cases hCEmpty : C = ∅
  · left
    apply subset_antisymm
    · intro x hx
      have hxC := hJ.2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hD, hx⟩
      rw [hCEmpty] at hxC
      exact False.elim (not_mem_empty hxC)
    · exact empty_subset _
  rcases hEndpoints with hSingle | ⟨a, ha, b, hb, u, hu, l, hl, hBox, hPair, hut, hlt, hOff⟩
  · have hDC : D = C := mem_singleton_iff.mp (hSingle ▸ hD)
    exact hDC.symm ▸ hSupport
  · obtain ⟨haK, hbK⟩ := hSupport.endpoints hCEmpty ha hb hBox
    have huK := realCoordinateReplacement_endpoint_support hb hu hbK hCut hut
      (fun i hi hne ↦ (hOff i hi hne).1)
    have hlK := realCoordinateReplacement_endpoint_support ha hl haK hCut hlt
      (fun i hi hne ↦ (hOff i hi hne).2)
    rw [hPair] at hD
    rcases mem_union_iff.mp hD with hD | hD
    · exact Or.inr ⟨a, ha, u, hu, mem_singleton_iff.mp hD, haK, huK⟩
    · exact Or.inr ⟨l, hl, b, hb, mem_singleton_iff.mp hD, hlK, hbK⟩

/-- Cutting all parents retains a fixed endpoint support set. -/
theorem exists_realBox_supported_volume_cut_refinement {n K k t C H μ s : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ n) (ht : t ∈ (reals : V))
    (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hSupport : ∀ A ∈ H, HasRealBoxEndpointSupport n K A) (hCut : ⟨k, t⟩ₖ ∈ K)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b)
    (hs : HasIndexedExtendedSum (μ ↾ H) H s) :
    ∃ R ∈ (℘ (realHalfOpenBoxes n)) ^ H,
      (∀ A ∈ H, IsFinitePartitionIn (realHalfOpenBoxes n) A (R ‘ A)) ∧
      IsFinitePartitionIn (realHalfOpenBoxes n) C (⋃ˢ (R “ H)) ∧
      IsRealBoxCutSeparated k t (⋃ˢ (R “ H)) ∧
      HasIndexedExtendedSum (μ ↾ (⋃ˢ (R “ H))) (⋃ˢ (R “ H)) s ∧
      ∀ D ∈ ⋃ˢ (R “ H), HasRealBoxEndpointSupport n K D := by
  have hP : ℒₛₑₜ-relation[V] (fun A J ↦ IsRealBoxCutSeparated k t J ∧
      HasIndexedExtendedSum (μ ↾ J) J (μ ‘ A) ∧
      ∀ D ∈ J, HasRealBoxEndpointSupport n K D) := by zdef
  obtain ⟨R, hR, hRows, hPartition, _⟩ :=
    exists_finite_partition_assembly_of_definableRelation hH hP (fun A hA ↦
      exists_realBox_supported_volume_cut_partition hn hk ht (hH.1 A hA)
        (hSupport A hA) hCut hμ hEmpty hMass)
  have hPart := fun A hA ↦ (hRows A hA).1
  have hSum := finite_partition_refinement_indexed_sum hH hR hPart hμ hEmpty hs
    (fun A hA ↦ (hRows A hA).2.2.1)
  have hChild : ∀ D ∈ ⋃ˢ (R “ H),
      (∀ x ∈ D, realLT (x ‘ k) t) ∨ (∀ x ∈ D, realLE t (x ‘ k)) := by
    intro D hD
    obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
    obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
    exact (hRows A hA).2.1 D ((value_eq_of_kpair_mem hR hAJ).symm ▸ hDJ)
  refine ⟨R, hR, hPart, hPartition, hChild, hSum, ?_⟩
  intro D hD
  obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
  obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
  exact (hRows A hA).2.2.2 D ((value_eq_of_kpair_mem hR hAJ).symm ▸ hDJ)

/-- Refining at a finite set of supported cuts preserves volume, endpoint support, and
separation at every cut. -/
theorem exists_realBox_supported_volume_grid_refinement {n C H K μ s : V}
    (hn : n ∈ (ω : V)) (hH : IsFinitePartitionIn (realHalfOpenBoxes n) C H)
    (hK : IsFinite K) (hCuts : K ⊆ n ×ˢ (reals : V))
    (hSupport : ∀ A ∈ H, HasRealBoxEndpointSupport n K A)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b)
    (hs : HasIndexedExtendedSum (μ ↾ H) H s) :
    ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
      (∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G) ∧
      HasIndexedExtendedSum (μ ↾ G) G s ∧
      ∀ D ∈ G, HasRealBoxEndpointSupport n K D := by
  have h := finiteSet_induction
    (P := fun J : V ↦ J ⊆ K →
      ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
        (∀ z ∈ J, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G) ∧
        HasIndexedExtendedSum (μ ↾ G) G s ∧
        ∀ D ∈ G, HasRealBoxEndpointSupport n K D)
    (by zdef) ?_ ?_ hK
  · exact h (fun _ hz ↦ hz)
  · intro _
    exact ⟨H, hH, (fun z hz ↦ False.elim (not_mem_empty hz)), hs, hSupport⟩
  · intro z J ih hJK
    have hJsub : J ⊆ K := fun w hw ↦ hJK w (mem_insert.mpr (Or.inr hw))
    obtain ⟨G, hG, hSeparated, hSum, hGSupport⟩ := ih hJsub
    have hzK := hJK z (mem_insert.mpr (Or.inl rfl))
    obtain ⟨k, hk, t, ht, rfl⟩ := mem_prod_iff.mp (hCuts z hzK)
    obtain ⟨R, hR, hRows, hNew, hNewCut, hNewSum, hNewSupport⟩ :=
      exists_realBox_supported_volume_cut_refinement hn hk ht hG hGSupport hzK
        hμ hEmpty hMass hSum
    refine ⟨⋃ˢ (R “ G), hNew, ?_, hNewSum, hNewSupport⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | hwJ
    · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hNewCut
    · exact (hSeparated w hwJ).refinement hR hRows

/-- A supported box has a supported grid whose sum is its volume. -/
theorem exists_realBox_supported_volume_grid_partition {n C K μ : V}
    (hn : n ∈ (ω : V)) (hC : C ∈ realHalfOpenBoxes n)
    (hK : IsFinite K) (hCuts : K ⊆ n ×ˢ (reals : V))
    (hSupport : HasRealBoxEndpointSupport n K C)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hMass : ∀ a ∈ realCoordinateSpace n, ∀ b ∈ realCoordinateSpace n,
      μ ‘ (realHalfOpenBox n a b) = realBoxVolume n a b) :
    ∃ G, IsFinitePartitionIn (realHalfOpenBoxes n) C G ∧
      (∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G) ∧
      HasIndexedExtendedSum (μ ↾ G) G (μ ‘ C) ∧
      ∀ D ∈ G, HasRealBoxEndpointSupport n K D := by
  have hH : IsFinitePartitionIn (realHalfOpenBoxes n) C ({C} : V) := by
    refine ⟨fun D hD ↦ (mem_singleton_iff.mp hD).symm ▸ hC,
      IsFinite.singleton C, sUnion_singleton_eq C, ?_⟩
    intro D hD E hE hDE
    exact False.elim (hDE ((mem_singleton_iff.mp hD).trans (mem_singleton_iff.mp hE).symm))
  exact exists_realBox_supported_volume_grid_refinement hn hH hK hCuts
    (fun A hA ↦ (mem_singleton_iff.mp hA).symm ▸ hSupport) hμ hEmpty hMass
    (hasIndexedExtendedSum_restrict_singleton hμ hC)

theorem HasRealBoxEndpointSupport.cell_subset_of_intersects {n K A G D x : V}
    (hSupport : HasRealBoxEndpointSupport n K A)
    (hSep : ∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G)
    (hD : D ∈ G) (hSpace : D ⊆ realCoordinateSpace n)
    (hxD : x ∈ D) (hxA : x ∈ A) : D ⊆ A := by
  rcases hSupport with hEmpty | ⟨a, ha, b, hb, hBox, haK, hbK⟩
  · rw [hEmpty] at hxA
    exact False.elim (not_mem_empty hxA)
  · have hCuts : ∀ f ∈ realCoordinateSpace n, f ⊆ K →
        ∀ k ∈ n, IsRealBoxCutSeparated k (f ‘ k) G := by
      intro f hf hfK k hk
      obtain ⟨y, _, hky⟩ := exists_of_mem_function hf k hk
      have hPair : ⟨k, f ‘ k⟩ₖ ∈ f := by
        simpa only [value_eq_of_kpair_mem hf hky] using hky
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hSep _ (hfK _ hPair)
    rw [hBox] at hxA ⊢
    exact realBox_grid_cell_subset_of_intersects hD hSpace
      (hCuts a ha haK) (hCuts b hb hbK) hxD hxA

/-- Supported and fully separated grids of the same set have exactly the same nonempty cells. -/
theorem realBox_supported_grids_same_nonempty_cells {n K C G F : V}
    (hG : IsFinitePartitionIn (realHalfOpenBoxes n) C G)
    (hF : IsFinitePartitionIn (realHalfOpenBoxes n) C F)
    (hGS : ∀ D ∈ G, HasRealBoxEndpointSupport n K D)
    (hFS : ∀ D ∈ F, HasRealBoxEndpointSupport n K D)
    (hGSep : ∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G)
    (hFSep : ∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) F) :
    ∀ D, IsNonempty D → (D ∈ G ↔ D ∈ F) := by
  have hOneWay : ∀ J L,
      IsFinitePartitionIn (realHalfOpenBoxes n) C J →
      IsFinitePartitionIn (realHalfOpenBoxes n) C L →
      (∀ A ∈ J, HasRealBoxEndpointSupport n K A) →
      (∀ A ∈ L, HasRealBoxEndpointSupport n K A) →
      (∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) J) →
      (∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) L) →
      ∀ D ∈ J, IsNonempty D → D ∈ L := by
    intro J L hJ hL hJS hLS hJSep hLSep D hD hne
    obtain ⟨x, hxD⟩ := hne
    have hxC : x ∈ C := hJ.2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hD, hxD⟩
    rw [← hL.2.2.1] at hxC
    obtain ⟨E, hE, hxE⟩ := mem_sUnion_iff.mp hxC
    have hDSpace : D ⊆ realCoordinateSpace n :=
      mem_power_iff.mp (mem_sep_iff.mp (hJ.1 D hD)).1
    have hESpace : E ⊆ realCoordinateSpace n :=
      mem_power_iff.mp (mem_sep_iff.mp (hL.1 E hE)).1
    have hDE := (hLS E hE).cell_subset_of_intersects hJSep hD hDSpace hxD hxE
    have hED := (hJS D hD).cell_subset_of_intersects hLSep hE hESpace hxE hxD
    exact (subset_antisymm hDE hED).symm ▸ hE
  intro D hne
  exact ⟨fun hD ↦ hOneWay G F hG hF hGS hFS hGSep hFSep D hD hne,
    fun hD ↦ hOneWay F G hF hG hFS hGS hFSep hGSep D hD hne⟩

/-- Comparing supported grids preserves their indexed volume sums. -/
theorem realBox_supported_grids_sum_eq {n K C G F μ s t : V}
    (hG : IsFinitePartitionIn (realHalfOpenBoxes n) C G)
    (hF : IsFinitePartitionIn (realHalfOpenBoxes n) C F)
    (hGS : ∀ D ∈ G, HasRealBoxEndpointSupport n K D)
    (hFS : ∀ D ∈ F, HasRealBoxEndpointSupport n K D)
    (hGSep : ∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) G)
    (hFSep : ∀ z ∈ K, IsRealBoxCutSeparated (kpair.π₁ z) (kpair.π₂ z) F)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ realHalfOpenBoxes n)
    (hEmpty : μ ‘ (∅ : V) = realZero)
    (hs : HasIndexedExtendedSum (μ ↾ G) G s)
    (ht : HasIndexedExtendedSum (μ ↾ F) F t) : s = t := by
  have hSame := realBox_supported_grids_same_nonempty_cells hG hF hGS hFS hGSep hFSep
  apply hs.eq_of_finite_support_congr ht hG.2.1 hF.2.1
  · intro D hDG hDF
    rw [restrict_value_eq_on_domain hμ hs.1 hDG,
      restrict_value_eq_on_domain hμ ht.1 hDF]
  · intro D hDG hDF
    have hDEmpty : D = ∅ := by
      by_contra hne
      exact hDF ((hSame D (ne_empty_iff_isNonempty.mp hne)).mp hDG)
    rw [restrict_value_eq_on_domain hμ hs.1 hDG, hDEmpty, hEmpty]
  · intro D hDF hDG
    have hDEmpty : D = ∅ := by
      by_contra hne
      exact hDG ((hSame D (ne_empty_iff_isNonempty.mp hne)).mpr hDF)
    rw [restrict_value_eq_on_domain hμ ht.1 hDF, hDEmpty, hEmpty]

end FFL.FirstOrder.SetTheory
