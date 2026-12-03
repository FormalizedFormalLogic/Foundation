module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Measure.Series
public import Foundation.FirstOrder.SetTheory.Topology.Metric
public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Basic

/-!
# Binary Products, Compactness, and Coordinate Subset Products

This file develops internal compactness and product topology constructions in
$\mathrm{ZF}$:

- ordered-pair binary products (`binaryProductSpace`), their second
  countability (`IsSecondCountable.binaryProduct`), and the tube lemma /
  binary product compactness (`IsCompactSubset.binaryProduct`);
- internal compactness (`IsCompactSubset`), closure under finite unions and
  closed subsets, countable open-cover finite prefix reduction
  (`IsCompactSubset.exists_finite_prefix_subcover`), and the Heine–Borel
  compactness of bounded closed real intervals
  (`realClosedInterval_isCompactSubset`);
- function-coded coordinate subset products (`coordinateSubsetProduct`) and
  their successor decomposition along `functionAppend`.

## References

- [Jec03] Thomas Jech, *Set Theory*, Chapter 11 (Polish Spaces).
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

/-! ### Basis refinement and binary product spaces -/

theorem IsBasisFor.refined {T B C : V} (hT : IsTopologicalSpace T)
    (hB : IsBasisFor T B) (hC : C ⊆ Topology.topology T)
    (hRef : ∀ R ∈ B, ∀ x ∈ R, ∃ U ∈ C, x ∈ U ∧ U ⊆ R) : IsBasisFor T C := by
  refine ⟨⟨fun U hU ↦ mem_power_iff.mpr (hT.member_subset_space (hC U hU)), ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨R, hRB, hxR⟩ := hB.1.2.1 x hx
    obtain ⟨U, hUC, hxU, _⟩ := hRef R hRB x hxR
    exact ⟨U, hUC, hxU⟩
  · intro U hU W hW x hx
    have hInter : U ∩ W ∈ Topology.topology T := hT.inter_mem (hC U hU) (hC W hW)
    obtain ⟨R, hRB, hxR, hRUW⟩ := hB.exists_subset_of_open hInter hx
    obtain ⟨Z, hZC, hxZ, hZR⟩ := hRef R hRB x hxR
    exact ⟨Z, hZC, hxZ, subset_trans hZR hRUW⟩
  · ext O
    constructor
    · intro hO
      refine mem_basisTopology_iff.mpr ⟨hT.member_subset_space hO, fun x hx ↦ ?_⟩
      obtain ⟨R, hRB, hxR, hRO⟩ := hB.exists_subset_of_open hO hx
      obtain ⟨U, hUC, hxU, hUR⟩ := hRef R hRB x hxR
      exact ⟨U, hUC, hxU, subset_trans hUR hRO⟩
    · intro hO
      obtain ⟨hOX, hLoc⟩ := mem_basisTopology_iff.mp hO
      rw [hB.2]
      refine mem_basisTopology_iff.mpr ⟨hOX, fun x hx ↦ ?_⟩
      obtain ⟨U, hUC, hxU, hUO⟩ := hLoc x hx
      obtain ⟨R, hRB, hxR, hRU⟩ := hB.exists_subset_of_open (hC U hUC) hxU
      exact ⟨R, hRB, hxR, subset_trans hRU hUO⟩

/-- Open rectangles on ordered pairs. -/
noncomputable def binaryProductBasis (S T : V) : V :=
  sep (℘ (Topology.space S ×ˢ Topology.space T))
    (fun R ↦ ∃ U ∈ Topology.topology S, ∃ W ∈ Topology.topology T, R = U ×ˢ W) (by zdef)

theorem rectangle_mem_binaryProductBasis {S T U W : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hU : U ∈ Topology.topology S) (hW : W ∈ Topology.topology T) :
    U ×ˢ W ∈ binaryProductBasis S T :=
  mem_sep_iff.mpr ⟨mem_power_iff.mpr (prod_subset_prod_of_subset
    (hS.member_subset_space hU) (hT.member_subset_space hW)), U, hU, W, hW, rfl⟩

theorem binaryProductBasis_isBasis {S T : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsBasisOn (binaryProductBasis S T) (Topology.space S ×ˢ Topology.space T) := by
  refine ⟨sep_subset, ?_, ?_⟩
  · intro p hp
    exact ⟨_, rectangle_mem_binaryProductBasis hS hT hS.space_mem_topology
      hT.space_mem_topology, hp⟩
  · intro R hR Q hQ p hp
    obtain ⟨_, U, hU, W, hW, rfl⟩ := mem_sep_iff.mp hR
    obtain ⟨_, U', hU', W', hW', rfl⟩ := mem_sep_iff.mp hQ
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (mem_inter_iff.mp hp).1
    obtain ⟨hx', hy'⟩ := kpair_mem_iff.mp (mem_inter_iff.mp hp).2
    refine ⟨(U ∩ U') ×ˢ (W ∩ W'),
      rectangle_mem_binaryProductBasis hS hT (hS.inter_mem hU hU') (hT.inter_mem hW hW'),
      kpair_mem_iff.mpr ⟨mem_inter_iff.mpr ⟨hx, hx'⟩, mem_inter_iff.mpr ⟨hy, hy'⟩⟩, ?_⟩
    intro q hq
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hq
    exact mem_inter_iff.mpr ⟨kpair_mem_iff.mpr
      ⟨(mem_inter_iff.mp ha).1, (mem_inter_iff.mp hb).1⟩,
      kpair_mem_iff.mpr ⟨(mem_inter_iff.mp ha).2, (mem_inter_iff.mp hb).2⟩⟩

/-- The binary product topology on ordered pairs. -/
noncomputable def binaryProductSpace (S T : V) : V :=
  Topology.mk (Topology.space S ×ˢ Topology.space T)
    (basisTopology (binaryProductBasis S T) (Topology.space S ×ˢ Topology.space T))

instance binaryProductBasis.definable : ℒₛₑₜ-function₂[V] binaryProductBasis := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B S T ↦ ∀ R, R ∈ B ↔
      R ∈ ℘ (Topology.space S ×ˢ Topology.space T) ∧
      ∃ U ∈ Topology.topology S, ∃ W ∈ Topology.topology T, R = U ×ˢ W) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = binaryProductBasis (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, binaryProductBasis, mem_sep_iff]

instance binaryProductSpace.definable : ℒₛₑₜ-function₂[V] binaryProductSpace := by
  unfold binaryProductSpace; zdef

@[simp] theorem space_binaryProductSpace (S T : V) :
    Topology.space (binaryProductSpace S T) = Topology.space S ×ˢ Topology.space T := by
  simp [binaryProductSpace]

@[simp] theorem topology_binaryProductSpace (S T : V) :
    Topology.topology (binaryProductSpace S T) =
      basisTopology (binaryProductBasis S T) (Topology.space S ×ˢ Topology.space T) := by
  simp [binaryProductSpace]

theorem binaryProductSpace_isTopologicalSpace {S T : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsTopologicalSpace (binaryProductSpace S T) := by
  simpa only [IsTopologicalSpace, space_binaryProductSpace, topology_binaryProductSpace] using
    (binaryProductBasis_isBasis hS hT).basisTopology_isTopologyOn

theorem mem_binaryProductSpace_of_local_rectangles {S T A : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hA : A ⊆ Topology.space S ×ˢ Topology.space T)
    (hLocal : ∀ x ∈ Topology.space S, ∀ y ∈ Topology.space T, ⟨x, y⟩ₖ ∈ A →
      ∃ U ∈ Topology.topology S, ∃ W ∈ Topology.topology T,
        x ∈ U ∧ y ∈ W ∧ U ×ˢ W ⊆ A) :
    A ∈ Topology.topology (binaryProductSpace S T) := by
  rw [topology_binaryProductSpace]
  refine mem_basisTopology_iff.mpr ⟨hA, fun p hp ↦ ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (hA p hp)
  obtain ⟨U, hU, W, hW, hxU, hyW, hSub⟩ := hLocal x hx y hy hp
  exact ⟨U ×ˢ W, rectangle_mem_binaryProductBasis hS hT hU hW,
    kpair_mem_iff.mpr ⟨hxU, hyW⟩, hSub⟩

/-- Countable rectangle bases give second countability of binary products in `ZF`. -/
theorem IsSecondCountable.binaryProduct {S T : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hSC : IsSecondCountable S) (hTC : IsSecondCountable T) :
    IsSecondCountable (binaryProductSpace S T) := by
  obtain ⟨B, hBc, hB⟩ := hSC
  obtain ⟨C, hCc, hC⟩ := hTC
  have hgDef : ℒₛₑₜ-function₁[V] (fun p ↦ kpair.π₁ p ×ˢ kpair.π₂ p) := by zdef
  have hgMap : ∀ p ∈ B ×ˢ C,
      kpair.π₁ p ×ˢ kpair.π₂ p ∈ ℘ (Topology.space S ×ˢ Topology.space T) := fun p hp ↦ by
    obtain ⟨U, hU, W, hW, rfl⟩ := mem_prod_iff.mp hp
    simp only [kpair.π₁_kpair, kpair.π₂_kpair]
    exact mem_power_iff.mpr (prod_subset_prod_of_subset
      (hS.member_subset_space (hB.mem_topology hU))
      (hT.member_subset_space (hC.mem_topology hW)))
  let g := graphOfDefinable (B ×ˢ C) (℘ (Topology.space S ×ˢ Topology.space T))
    (fun p ↦ kpair.π₁ p ×ˢ kpair.π₂ p) hgDef
  have hg : g ∈ (℘ (Topology.space S ×ˢ Topology.space T)) ^ (B ×ˢ C) :=
    graphOfDefinable_mem_function hgDef hgMap
  have hProdC : B ×ˢ C ≤# (ω : V) := (hBc.prod hCc).trans
    (prod_cardEQ_self_of_isCardinal_of_ω_subset isCardinal_ω (subset_refl _)).le
  have hBasis : IsBasisFor (binaryProductSpace S T) (binaryProductBasis S T) :=
    ⟨by simpa only [space_binaryProductSpace] using binaryProductBasis_isBasis hS hT,
      by simp only [topology_binaryProductSpace, space_binaryProductSpace]⟩
  refine ⟨range g, range_cardLE_omega_of_mem_function_of_cardLE_omega hg hProdC,
    hBasis.refined (binaryProductSpace_isTopologicalSpace hS hT) ?_ ?_⟩
  · intro R hR
    obtain ⟨p, hpR⟩ := mem_range_iff.mp hR
    obtain ⟨U, hU, W, hW, rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions hg hpR).1
    have he : R = U ×ˢ W := by
      have hv := (value_eq_of_kpair_mem hg hpR).symm.trans
        (value_graphOfDefinable hgDef hgMap (kpair_mem_iff.mpr ⟨hU, hW⟩))
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hv
    rw [he]
    exact hBasis.mem_topology (rectangle_mem_binaryProductBasis hS hT
      (hB.mem_topology hU) (hC.mem_topology hW))
  · intro R hR p hp
    obtain ⟨_, U, hU, W, hW, rfl⟩ := mem_sep_iff.mp hR
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨U', hU', hx', hsubU⟩ := hB.exists_subset_of_open hU hx
    obtain ⟨W', hW', hy', hsubW⟩ := hC.exists_subset_of_open hW hy
    refine ⟨U' ×ˢ W', ?_, kpair_mem_iff.mpr ⟨hx', hy'⟩,
      prod_subset_prod_of_subset hsubU hsubW⟩
    have hMem : ⟨⟨U', W'⟩ₖ, U' ×ˢ W'⟩ₖ ∈ g := kpair_mem_graphOfDefinable_iff.mpr
      ⟨kpair_mem_iff.mpr ⟨hU', hW'⟩, by
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hgMap _ (kpair_mem_iff.mpr ⟨hU', hW'⟩),
        by simp only [kpair.π₁_kpair, kpair.π₂_kpair]⟩
    exact mem_range_of_kpair_mem hMem

/-! ### Internal compactness and product compactness -/

/-- An internal subset is compact when every open cover admits an internally finite subcover. -/
def IsCompactSubset (T K : V) : Prop :=
  K ⊆ Topology.space T ∧
    ∀ C : V, C ⊆ Topology.topology T → K ⊆ ⋃ˢ C →
      ∃ D : V, D ⊆ C ∧ IsFinite D ∧ K ⊆ ⋃ˢ D

instance IsCompactSubset.definable : ℒₛₑₜ-relation[V] IsCompactSubset := by
  unfold IsCompactSubset; zdef

namespace IsCompactSubset

theorem subset_space {T K : V} (hK : IsCompactSubset T K) :
    K ⊆ Topology.space T := hK.1

theorem finite_subcover {T K C : V} (hK : IsCompactSubset T K)
    (hC : C ⊆ Topology.topology T) (hCover : K ⊆ ⋃ˢ C) :
    ∃ D : V, D ⊆ C ∧ IsFinite D ∧ K ⊆ ⋃ˢ D := hK.2 C hC hCover

theorem empty (T : V) : IsCompactSubset T (∅ : V) :=
  ⟨empty_subset _, fun _ _ _ ↦ ⟨∅, empty_subset _, IsFinite.of_mem_ω zero_mem_ω, empty_subset _⟩⟩

theorem singleton {T x : V} (hx : x ∈ Topology.space T) :
    IsCompactSubset T {x} := by
  refine ⟨fun _ hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx, fun C _ hCover ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp (hCover x (mem_singleton_iff.mpr rfl))
  refine ⟨{U}, fun _ hW ↦ (mem_singleton_iff.mp hW).symm ▸ hU, IsFinite.singleton U, fun y hy ↦ ?_⟩
  exact mem_sUnion_iff.mpr ⟨U, mem_singleton_iff.mpr rfl, (mem_singleton_iff.mp hy).symm ▸ hxU⟩

theorem union {T K L : V} (hK : IsCompactSubset T K) (hL : IsCompactSubset T L) :
    IsCompactSubset T (K ∪ L) := by
  refine ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hK.1 x) (hL.1 x), fun C hC hCover ↦ ?_⟩
  obtain ⟨D, hDC, hD, hKD⟩ := hK.finite_subcover hC
    fun x hx ↦ hCover x (mem_union_iff.mpr (Or.inl hx))
  obtain ⟨E, hEC, hE, hLE⟩ := hL.finite_subcover hC
    fun x hx ↦ hCover x (mem_union_iff.mpr (Or.inr hx))
  refine ⟨D ∪ E, fun U hU ↦ (mem_union_iff.mp hU).elim (hDC U) (hEC U), hD.union hE, fun x hx ↦ ?_⟩
  rcases mem_union_iff.mp hx with hx | hx
  · obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp (hKD x hx)
    exact mem_sUnion_iff.mpr ⟨U, mem_union_iff.mpr (Or.inl hU), hxU⟩
  · obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp (hLE x hx)
    exact mem_sUnion_iff.mpr ⟨U, mem_union_iff.mpr (Or.inr hU), hxU⟩

/-- A finite family of compact subsets has compact union (without choice). -/
theorem sUnion {T H : V} (hH : IsFinite H)
    (hEach : ∀ K ∈ H, IsCompactSubset T K) : IsCompactSubset T (⋃ˢ H) := by
  have h := finiteSet_induction
    (P := fun H : V ↦ (∀ K ∈ H, IsCompactSubset T K) → IsCompactSubset T (⋃ˢ H))
    (by zdef) ?_ ?_ hH
  · exact h hEach
  · intro _
    simpa using empty (V := V) T
  · intro K H ih hEach
    have hK := hEach K (mem_insert.mpr (Or.inl rfl))
    have hU := ih fun L hL ↦ hEach L (mem_insert.mpr (Or.inr hL))
    have he : ⋃ˢ insert K H = K ∪ ⋃ˢ H := by ext x; simp [mem_sUnion_iff]
    rw [he]
    exact hK.union hU

/-- Every internally finite subset of the ambient space is compact. -/
theorem of_finite {T K : V} (hK : IsFinite K) (hKS : K ⊆ Topology.space T) :
    IsCompactSubset T K := by
  have h := finiteSet_induction
    (P := fun K : V ↦ K ⊆ Topology.space T → IsCompactSubset T K) (by zdef) ?_ ?_ hK
  · exact h hKS
  · intro _; exact empty T
  · intro x K ih hSub
    have hx : x ∈ Topology.space T := hSub x (mem_insert.mpr (Or.inl rfl))
    have hKSub : K ⊆ Topology.space T := fun y hy ↦ hSub y (mem_insert.mpr (Or.inr hy))
    have he : insert x K = {x} ∪ K := by ext y; simp
    rw [he]
    exact (singleton hx).union (ih hKSub)

/-- Intersecting a compact subset with a closed set preserves compactness. -/
theorem inter_closed {T K A : V} (hK : IsCompactSubset T K)
    (hA : IsClosed T A) : IsCompactSubset T (K ∩ A) := by
  refine ⟨fun x hx ↦ hK.subset_space x (mem_inter_iff.mp hx).1, fun C hC hCover ↦ ?_⟩
  let O := Topology.space T \ A
  have hO : O ∈ Topology.topology T := hA.2
  have hCoverK : K ⊆ ⋃ˢ insert O C := by
    intro x hx
    by_cases hxA : x ∈ A
    · obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp (hCover x (mem_inter_iff.mpr ⟨hx, hxA⟩))
      exact mem_sUnion_iff.mpr ⟨U, mem_insert.mpr (Or.inr hU), hxU⟩
    · exact mem_sUnion_iff.mpr ⟨O, mem_insert.mpr (Or.inl rfl),
        mem_sdiff_iff.mpr ⟨hK.subset_space x hx, hxA⟩⟩
  obtain ⟨D, hD, hFin, hKD⟩ := hK.finite_subcover
    (fun U hU ↦ (mem_insert.mp hU).elim (fun he ↦ he.symm ▸ hO) (hC U)) hCoverK
  refine ⟨D ∩ C, fun _ hU ↦ (mem_inter_iff.mp hU).2,
    hFin.of_subset (fun _ hU ↦ (mem_inter_iff.mp hU).1), fun x hx ↦ ?_⟩
  obtain ⟨hxK, hxA⟩ := mem_inter_iff.mp hx
  obtain ⟨U, hUD, hxU⟩ := mem_sUnion_iff.mp (hKD x hxK)
  have hUC : U ∈ C := by
    rcases mem_insert.mp (hD U hUD) with he | hUC
    · exact ((mem_sdiff_iff.mp (he ▸ hxU)).2 hxA).elim
    · exact hUC
  exact mem_sUnion_iff.mpr ⟨U, mem_inter_iff.mpr ⟨hUD, hUC⟩, hxU⟩

theorem closed_subset {T K A : V} (hK : IsCompactSubset T K)
    (hA : IsClosed T A) (hAK : A ⊆ K) : IsCompactSubset T A := by
  have he : K ∩ A = A := by
    ext x
    exact ⟨fun hx ↦ (mem_inter_iff.mp hx).2, fun hx ↦ mem_inter_iff.mpr ⟨hAK x hx, hx⟩⟩
  simpa only [he] using hK.inter_closed hA

/-- Tube lemma: an open cover of a compact vertical fiber covers a whole horizontal tube with
finitely many of its members (in `ZF`). -/
theorem binaryProduct_tube {S T L C x : V}
    (hS : IsTopologicalSpace S) (hL : IsCompactSubset T L)
    (hx : x ∈ Topology.space S)
    (hC : C ⊆ Topology.topology (binaryProductSpace S T))
    (hCover : ∀ y ∈ L, ⟨x, y⟩ₖ ∈ ⋃ˢ C) :
    ∃ U ∈ Topology.topology S, x ∈ U ∧
      ∃ D, D ⊆ C ∧ IsFinite D ∧ U ×ˢ L ⊆ ⋃ˢ D := by
  let F : V := sep (Topology.topology T)
    (fun W ↦ ∃ U ∈ Topology.topology S, x ∈ U ∧ ∃ O ∈ C, U ×ˢ W ⊆ O) (by zdef)
  have hF : F ⊆ Topology.topology T := sep_subset
  have hLF : L ⊆ ⋃ˢ F := by
    intro y hy
    obtain ⟨O, hO, hxyO⟩ := mem_sUnion_iff.mp (hCover y hy)
    have hOpen := hC O hO
    rw [topology_binaryProductSpace] at hOpen
    obtain ⟨R, hR, hxyR, hRO⟩ := (mem_basisTopology_iff.mp hOpen).2 _ hxyO
    obtain ⟨_, U, hU, W, hW, rfl⟩ := mem_sep_iff.mp hR
    obtain ⟨hxU, hyW⟩ := kpair_mem_iff.mp hxyR
    exact mem_sUnion_iff.mpr ⟨W, mem_sep_iff.mpr ⟨hW, U, hU, hxU, O, hO, hRO⟩, hyW⟩
  obtain ⟨J, hJF, hJ, hLJ⟩ := hL.finite_subcover hF hLF
  have hBuild := finiteSet_induction
    (P := fun J : V ↦ J ⊆ F →
      ∃ U ∈ Topology.topology S, x ∈ U ∧
        ∃ D, D ⊆ C ∧ IsFinite D ∧ U ×ˢ (⋃ˢ J) ⊆ ⋃ˢ D)
    (by zdef) ?_ ?_ hJ
  · obtain ⟨U, hU, hxU, D, hDC, hD, hTube⟩ := hBuild hJF
    exact ⟨U, hU, hxU, D, hDC, hD,
      subset_trans (prod_subset_prod_of_subset (subset_refl U) hLJ) hTube⟩
  · intro _
    refine ⟨Topology.space S, hS.space_mem_topology, hx, ∅,
      empty_subset C, IsFinite.of_mem_ω zero_mem_ω, ?_⟩
    simp only [sUnion_empty_eq_empty, prod_empty]
    exact empty_subset _
  · intro W J ih hSub
    obtain ⟨_, U, hU, hxU, O, hO, hRect⟩ :=
      mem_sep_iff.mp (hSub W (mem_insert.mpr (Or.inl rfl)))
    obtain ⟨A, hA, hxA, D, hDC, hD, hTube⟩ :=
      ih fun Z hZ ↦ hSub Z (mem_insert.mpr (Or.inr hZ))
    have hInsert : IsFinite (insert O D) := by
      have he : insert O D = ({O} : V) ∪ D := by
        ext Q; simp only [mem_insert, mem_union_iff, mem_singleton_iff]
      rw [he]
      exact (IsFinite.singleton O).union hD
    refine ⟨U ∩ A, hS.inter_mem hU hA, mem_inter_iff.mpr ⟨hxU, hxA⟩,
      insert O D, fun Q hQ ↦ (mem_insert.mp hQ).elim (fun he ↦ he ▸ hO) (hDC Q), hInsert, ?_⟩
    intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨haU, haA⟩ := mem_inter_iff.mp ha
    obtain ⟨Z, hZ, hbZ⟩ := mem_sUnion_iff.mp hb
    rcases mem_insert.mp hZ with rfl | hZJ
    · exact mem_sUnion_iff.mpr ⟨O, mem_insert.mpr (Or.inl rfl),
        hRect _ (kpair_mem_iff.mpr ⟨haU, hbZ⟩)⟩
    · obtain ⟨Q, hQ, habQ⟩ := mem_sUnion_iff.mp
        (hTube _ (kpair_mem_iff.mpr ⟨haA, mem_sUnion_iff.mpr ⟨Z, hZJ, hbZ⟩⟩))
      exact mem_sUnion_iff.mpr ⟨Q, mem_insert.mpr (Or.inr hQ), habQ⟩

/-- The binary product of two compact subsets is compact in `ZF`. -/
theorem binaryProduct {S T K L : V}
    (hS : IsTopologicalSpace S) (_hT : IsTopologicalSpace T)
    (hK : IsCompactSubset S K) (hL : IsCompactSubset T L) :
    IsCompactSubset (binaryProductSpace S T) (K ×ˢ L) := by
  refine ⟨?_, fun C hC hCover ↦ ?_⟩
  · rw [space_binaryProductSpace]
    exact prod_subset_prod_of_subset hK.subset_space hL.subset_space
  let F : V := sep (Topology.topology S)
    (fun U ↦ ∃ D, D ⊆ C ∧ IsFinite D ∧ U ×ˢ L ⊆ ⋃ˢ D) (by zdef)
  have hF : F ⊆ Topology.topology S := sep_subset
  have hKF : K ⊆ ⋃ˢ F := by
    intro x hx
    obtain ⟨U, hU, hxU, D, hDC, hD, hTube⟩ :=
      hL.binaryProduct_tube hS (hK.subset_space x hx) hC
        fun y hy ↦ hCover _ (kpair_mem_iff.mpr ⟨hx, hy⟩)
    exact mem_sUnion_iff.mpr ⟨U, mem_sep_iff.mpr ⟨hU, D, hDC, hD, hTube⟩, hxU⟩
  obtain ⟨J, hJF, hJ, hKJ⟩ := hK.finite_subcover hF hKF
  have hBuild := finiteSet_induction
    (P := fun J : V ↦ J ⊆ F → ∃ D, D ⊆ C ∧ IsFinite D ∧ (⋃ˢ J) ×ˢ L ⊆ ⋃ˢ D)
    (by zdef) ?_ ?_ hJ
  · obtain ⟨D, hDC, hD, hTube⟩ := hBuild hJF
    exact ⟨D, hDC, hD, subset_trans (prod_subset_prod_of_subset hKJ (subset_refl L)) hTube⟩
  · intro _
    refine ⟨∅, empty_subset C, IsFinite.of_mem_ω zero_mem_ω, ?_⟩
    simp only [sUnion_empty_eq_empty, empty_prod]
    exact empty_subset _
  · intro U J ih hSub
    obtain ⟨_, D, hDC, hD, hTube⟩ := mem_sep_iff.mp (hSub U (mem_insert.mpr (Or.inl rfl)))
    obtain ⟨E, hEC, hE, hOld⟩ := ih fun A hA ↦ hSub A (mem_insert.mpr (Or.inr hA))
    refine ⟨D ∪ E, fun O hO ↦ (mem_union_iff.mp hO).elim (hDC O) (hEC O), hD.union hE, ?_⟩
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    rcases mem_insert.mp hA with rfl | hAJ
    · obtain ⟨O, hO, hxyO⟩ := mem_sUnion_iff.mp (hTube _ (kpair_mem_iff.mpr ⟨hxA, hy⟩))
      exact mem_sUnion_iff.mpr ⟨O, mem_union_iff.mpr (Or.inl hO), hxyO⟩
    · obtain ⟨O, hO, hxyO⟩ := mem_sUnion_iff.mp
        (hOld _ (kpair_mem_iff.mpr ⟨mem_sUnion_iff.mpr ⟨A, hAJ, hxA⟩, hy⟩))
      exact mem_sUnion_iff.mpr ⟨O, mem_union_iff.mpr (Or.inr hO), hxyO⟩

/-- A sequence of open sets covering a compact subset already covers it through some finite
initial segment (without countable choice). -/
theorem exists_finite_prefix_subcover {T K f : V}
    (hK : IsCompactSubset T K) (hf : f ∈ (Topology.topology T) ^ (ω : V))
    (hCover : K ⊆ ⋃ˢ range f) :
    ∃ N ∈ (ω : V), K ⊆ ⋃ˢ (f “ N) := by
  obtain ⟨D, hDr, hD, hCoverD⟩ := hK.finite_subcover (range_subset_of_mem_function hf) hCover
  have hTotal : ∀ U ∈ D, ∃ n ∈ (ω : V), f ‘ n = U := fun U hU ↦ by
    obtain ⟨n, hnU⟩ := mem_range_iff.mp (hDr U hU)
    exact ⟨n, (mem_of_mem_functions hf hnU).1, value_eq_of_kpair_mem hf hnU⟩
  obtain ⟨e, he, hSelected⟩ := exists_function_on_finite_of_definableRelation
    (X := D) (Y := (ω : V)) (P := fun U n : V ↦ f ‘ n = U) hD (by zdef) hTotal
  have hIndices : IsFinite (e “ D) := hD.image_of_mem_function he (subset_refl D)
  obtain ⟨N, hN, hBound⟩ := hIndices.bounded_in_omega (image_subset_of_mem_function he)
  refine ⟨N, hN, fun x hx ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp (hCoverD x hx)
  obtain ⟨n, hnω, hUn⟩ := exists_of_mem_function he U hU
  have hnN : n ∈ N := hBound n (mem_image_iff.mpr ⟨U, hU, hUn⟩)
  have hfn : f ‘ n = U := by
    have hh := hSelected U hU
    rw [value_eq_of_kpair_mem he hUn] at hh
    exact hh
  obtain ⟨W, _, hnW⟩ := exists_of_mem_function hf n hnω
  have hWU : W = U := (value_eq_of_kpair_mem hf hnW).symm.trans hfn
  exact mem_sUnion_iff.mpr ⟨U, mem_image_iff.mpr ⟨n, hnN, hWU ▸ hnW⟩, hxU⟩

end IsCompactSubset

/-! ### Heine–Borel compactness of bounded closed real intervals -/

/-- A bounded closed real interval `[a, b]` of internal Dedekind reals. -/
noncomputable def realClosedInterval (a b : V) : V :=
  sep (reals : V) (fun x ↦ realLE a x ∧ realLE x b) (by zdef)

@[simp] theorem mem_realClosedInterval {a b x : V} :
    x ∈ realClosedInterval a b ↔ x ∈ (reals : V) ∧ realLE a x ∧ realLE x b := mem_sep_iff

instance realClosedInterval.definable : ℒₛₑₜ-function₂[V] realClosedInterval := by
  have hd : ℒₛₑₜ-relation₃[V] (fun I a b ↦ ∀ x,
      x ∈ I ↔ x ∈ (reals : V) ∧ realLE a x ∧ realLE x b) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = realClosedInterval (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_realClosedInterval]

theorem realClosedInterval_subset_reals (a b : V) :
    realClosedInterval a b ⊆ (reals : V) := fun _ hx ↦ (mem_realClosedInterval.mp hx).1

theorem realClosedInterval_eq_empty_of_not_le {a b : V} (hab : ¬ realLE a b) :
    realClosedInterval a b = ∅ := by
  ext x
  simp only [mem_realClosedInterval, not_mem_empty, iff_false]
  intro hh
  exact hab (realLE_trans hh.2.1 hh.2.2)

theorem realClosedInterval_self {a : V} (ha : a ∈ (reals : V)) :
    realClosedInterval a a = {a} := by
  ext x
  constructor
  · intro hx
    have hh := mem_realClosedInterval.mp hx
    exact mem_singleton_iff.mpr (realLE_antisymm hh.2.2 hh.2.1)
  · intro hx
    exact (mem_singleton_iff.mp hx).symm ▸
      mem_realClosedInterval.mpr ⟨ha, realLE_refl ha, realLE_refl ha⟩

/-- Ordered intervals can be joined at any overlap point. -/
theorem realClosedInterval_subset_union_of_overlap {a c l r t : V}
    (hlt : realLE l t) (hcr : realLE c r) :
    realClosedInterval a c ⊆ realClosedInterval a t ∪ realClosedInterval l r := by
  intro x hx
  obtain ⟨hxR, hax, hxc⟩ := mem_realClosedInterval.mp hx
  rcases le_total (⟨x, hxR⟩ : RealSet V) ⟨t, hlt.2.1⟩ with hxt | htx
  · exact mem_union_iff.mpr (Or.inl (mem_realClosedInterval.mpr ⟨hxR, hax, hxt⟩))
  · exact mem_union_iff.mpr (Or.inr (mem_realClosedInterval.mpr
      ⟨hxR, realLE_trans hlt htx, realLE_trans hxc hcr⟩))

/-- Every open real neighborhood contains a nondegenerate closed interval around its point. -/
theorem realMetricTopology_exists_closedInterval {U x : V}
    (hU : U ∈ Topology.topology (realMetricTopologicalSpace : V)) (hxU : x ∈ U) :
    ∃ l r : V, realLT l x ∧ realLT x r ∧ realClosedInterval l r ⊆ U := by
  have hMetric : IsMetricOn (realDistance : V) (reals : V) := realDistance_isMetricOn
  have hTop : IsTopologicalSpace (realMetricTopologicalSpace : V) := by
    simpa [realMetricTopologicalSpace, realMetricSpace, Metric.topologicalSpace] using
      hMetric.metricTopologicalSpace_isTopologicalSpace
  have hx : x ∈ (reals : V) := by
    simpa [realMetricTopologicalSpace, realMetricSpace, Metric.topologicalSpace] using
      hTop.member_subset_space hU x hxU
  have hU' : U ∈ Topology.topology (metricTopologicalSpace (realDistance : V) (reals : V)) := by
    simpa [realMetricTopologicalSpace, realMetricSpace, Metric.topologicalSpace] using hU
  obtain ⟨B, hB, hxB, hBU⟩ := hMetric.metricBasis_isBasisFor.exists_subset_of_open hU' hxU
  obtain ⟨_, z, hz, ε, hε, rfl⟩ := mem_sep_iff.mp hB
  obtain ⟨_, hzx⟩ := mem_metricBall_iff.mp hxB
  let X : RealSet V := ⟨x, hx⟩
  let E : RealSet V := ⟨ε, hε.2.1⟩
  let δ : RealSet V := E - hMetric.dist hz hx
  have hδPos : (0 : RealSet V) < δ := sub_pos.mpr hzx
  have h2Pos : (0 : RealSet V) < 2 := by linarith [zero_lt_one (α := RealSet V)]
  let q : RealSet V := δ / 2
  have hqPos : (0 : RealSet V) < q := div_pos hδPos h2Pos
  have hqδ : q < δ := by dsimp [q]; linarith
  let L : RealSet V := X - q
  let R : RealSet V := X + q
  refine ⟨L.val, R.val, show L < X from sub_lt_self X hqPos,
    show X < R from lt_add_of_pos_right X hqPos, fun y hy ↦ ?_⟩
  obtain ⟨hyR, hly, hyr⟩ := mem_realClosedInterval.mp hy
  let Y : RealSet V := ⟨y, hyR⟩
  have hLleY : X - q ≤ Y := hly
  have hYleR : Y ≤ X + q := hyr
  have hAbs : |X - Y| < δ := by
    rw [abs_lt]
    constructor <;> linarith
  have hDistVal : hMetric.dist hx hyR = |X - Y| :=
    RealSet.ext ((realDistance_value hx hyR).trans (RealSet.realAbs_eq_abs (X - Y)))
  have hyBall : y ∈ metricBall (realDistance : V) (reals : V) x δ.val :=
    mem_metricBall_iff.mpr ⟨hyR, show hMetric.dist hx hyR < δ from hDistVal ▸ hAbs⟩
  exact hBU y (hMetric.metricBall_subset_of_radius_le_sub hz hx E.mem δ.mem (le_refl δ) y hyBall)

/-- Heine–Borel theorem: every bounded closed interval of internal real numbers is compact
(in `ZF`). -/
theorem realClosedInterval_isCompactSubset {a b : V}
    (ha : a ∈ (reals : V)) (hb : b ∈ (reals : V)) :
    IsCompactSubset (realMetricTopologicalSpace : V) (realClosedInterval a b) := by
  by_cases hab : realLE a b
  swap
  · rw [realClosedInterval_eq_empty_of_not_le hab]
    exact IsCompactSubset.empty _
  refine ⟨by simpa [realMetricTopologicalSpace, realMetricSpace, Metric.topologicalSpace] using
    realClosedInterval_subset_reals (V := V) a b, fun C hC hCover ↦ ?_⟩
  let S : V := sep (realClosedInterval a b)
    (fun c ↦ ∃ D : V, D ⊆ C ∧ IsFinite D ∧ realClosedInterval a c ⊆ ⋃ˢ D) (by zdef)
  have haI : a ∈ realClosedInterval a b :=
    mem_realClosedInterval.mpr ⟨ha, realLE_refl ha, hab⟩
  obtain ⟨Oa, hOa, haOa⟩ := mem_sUnion_iff.mp (hCover a haI)
  have haS : a ∈ S := by
    refine mem_sep_iff.mpr ⟨haI, {Oa},
      fun _ hU ↦ (mem_singleton_iff.mp hU).symm ▸ hOa, IsFinite.singleton Oa, fun x hx ↦ ?_⟩
    have hh := mem_realClosedInterval.mp hx
    have hxa : x = a := realLE_antisymm hh.2.2 hh.2.1
    exact mem_sUnion_iff.mpr ⟨Oa, mem_singleton_iff.mpr rfl, hxa.symm ▸ haOa⟩
  have hUpperB : IsUpperBound S b :=
    ⟨hb, fun _ hc ↦ (mem_realClosedInterval.mp (mem_sep_iff.mp hc).1).2.2⟩
  have hSsub : S ⊆ (reals : V) := fun _ hc ↦ (mem_realClosedInterval.mp (mem_sep_iff.mp hc).1).1
  let s : V := ⋃ˢ S
  have hSup : IsLeastUpperBound S s := sUnion_isLeastUpperBound hSsub ⟨a, haS⟩ ⟨b, hUpperB⟩
  have hs : s ∈ (reals : V) := hSup.1.1
  have has : realLE a s := hSup.1.2 a haS
  have hsb : realLE s b := hSup.2 b hUpperB
  have hsI : s ∈ realClosedInterval a b := mem_realClosedInterval.mpr ⟨hs, has, hsb⟩
  obtain ⟨O, hOC, hsO⟩ := mem_sUnion_iff.mp (hCover s hsI)
  obtain ⟨l, r, hls, hsr, hIntervalO⟩ :=
    realMetricTopology_exists_closedInterval (hC O hOC) hsO
  have hExists : ∃ t ∈ S, realLT l t := by
    by_contra hNot
    have hUpperL : IsUpperBound S l := by
      refine ⟨hls.1, fun t ht ↦ ?_⟩
      have htR : t ∈ (reals : V) := (mem_realClosedInterval.mp (mem_sep_iff.mp ht).1).1
      rcases realLT_trichotomy hls.1 htR with hlt | he | htl
      · exact (hNot ⟨t, ht, hlt⟩).elim
      · exact he ▸ realLE_refl hls.1
      · exact realLE_of_realLT htl
    exact realLT_irrefl (realLT_of_realLT_of_realLE hls (hSup.2 l hUpperL))
  obtain ⟨t, htS, hlt⟩ := hExists
  obtain ⟨_, D, hDC, hD, hCoverD⟩ := mem_sep_iff.mp htS
  have hExtend (c : V) (hcr : realLE c r) :
      ∃ E : V, E ⊆ C ∧ IsFinite E ∧ realClosedInterval a c ⊆ ⋃ˢ E := by
    have hFin : IsFinite (insert O D) := by
      have he : insert O D = {O} ∪ D := by ext U; simp
      rw [he]
      exact (IsFinite.singleton O).union hD
    refine ⟨insert O D, fun U hU ↦ (mem_insert.mp hU).elim (fun he ↦ he.symm ▸ hOC) (hDC U),
      hFin, fun x hx ↦ ?_⟩
    have hxUnion := realClosedInterval_subset_union_of_overlap (realLE_of_realLT hlt) hcr x hx
    rcases mem_union_iff.mp hxUnion with hxt | hxInterval
    · obtain ⟨U, hUD, hxU⟩ := mem_sUnion_iff.mp (hCoverD x hxt)
      exact mem_sUnion_iff.mpr ⟨U, mem_insert.mpr (Or.inr hUD), hxU⟩
    · exact mem_sUnion_iff.mpr ⟨O, mem_insert.mpr (Or.inl rfl), hIntervalO x hxInterval⟩
  rcases le_total (⟨b, hb⟩ : RealSet V) ⟨r, hsr.2.1⟩ with hbr | hrb
  · exact hExtend b hbr
  · have har : realLE a r := realLE_of_realLT (realLT_of_realLE_of_realLT has hsr)
    have hrS : r ∈ S := mem_sep_iff.mpr
      ⟨mem_realClosedInterval.mpr ⟨hsr.2.1, har, hrb⟩, hExtend r (realLE_refl hsr.2.1)⟩
    exact (realLT_irrefl (realLT_of_realLT_of_realLE hsr (hSup.1.2 r hrS))).elim

/-! ### Coordinate subset products -/

/-- A function-coded Cartesian product of coordinate subsets of a fixed ambient set. -/
noncomputable def coordinateSubsetProduct (X I K : V) : V :=
  sep (X ^ I) (fun f ↦ ∀ i ∈ I, f ‘ i ∈ K ‘ i) (by zdef)

@[simp] theorem mem_coordinateSubsetProduct {X I K f : V} :
    f ∈ coordinateSubsetProduct X I K ↔ f ∈ X ^ I ∧ ∀ i ∈ I, f ‘ i ∈ K ‘ i := by
  simp only [coordinateSubsetProduct, mem_sep_iff]

instance coordinateSubsetProduct.definable :
    ℒₛₑₜ-function₃[V] coordinateSubsetProduct := by
  have hd : ℒₛₑₜ-relation₄[V] (fun P X I K ↦ ∀ f, f ∈ P ↔
      f ∈ X ^ I ∧ ∀ i ∈ I, f ‘ i ∈ K ‘ i) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = coordinateSubsetProduct (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_coordinateSubsetProduct]

theorem coordinateSubsetProduct_subset (X I K : V) :
    coordinateSubsetProduct X I K ⊆ X ^ I := sep_subset

@[simp] theorem coordinateSubsetProduct_zero (X K : V) :
    coordinateSubsetProduct X (0 : V) K = {∅} := by
  ext f
  constructor
  · intro hf
    have hSub := subset_prod_of_mem_function (mem_coordinateSubsetProduct.mp hf).1
    have hEmpty : f = ∅ :=
      subset_antisymm (by simpa only [zero_def, empty_prod] using hSub) (empty_subset _)
    exact mem_singleton_iff.mpr hEmpty
  · intro hf
    have he : f = ∅ := mem_singleton_iff.mp hf
    subst f
    refine mem_coordinateSubsetProduct.mpr ⟨mem_function.intro (empty_subset _) fun _ hi ↦
      (not_mem_empty (zero_def (V := V) ▸ hi)).elim,
      fun _ hi ↦ (not_mem_empty (zero_def (V := V) ▸ hi)).elim⟩

theorem coordinateSubsetFamily_restrict_mem {X I J K : V}
    (hK : K ∈ (℘ X) ^ I) (hJI : J ⊆ I) : K ↾ J ∈ (℘ X) ^ J :=
  restrict_mem_function_of_mapsTo hK hJI fun i hi ↦
    range_subset_of_mem_function hK _ (value_mem_range hK (hJI i hi))

theorem coordinateSubsetProduct_restrict_mem {X I J K f : V}
    (hK : K ∈ (℘ X) ^ I) (hJI : J ⊆ I)
    (hf : f ∈ coordinateSubsetProduct X I K) :
    f ↾ J ∈ coordinateSubsetProduct X J (K ↾ J) := by
  obtain ⟨hf, hValues⟩ := mem_coordinateSubsetProduct.mp hf
  have hKr := coordinateSubsetFamily_restrict_mem hK hJI
  have hfr : f ↾ J ∈ X ^ J := restrict_mem_function_of_mapsTo hf hJI fun i hi ↦
    range_subset_of_mem_function hf _ (value_mem_range hf (hJI i hi))
  refine mem_coordinateSubsetProduct.mpr ⟨hfr, fun i hi ↦ ?_⟩
  rw [restrict_value_eq_on_domain hf hfr hi, restrict_value_eq_on_domain hK hKr hi]
  exact hValues i (hJI i hi)

theorem functionAppend_restrict {X n f y : V} (hf : f ∈ X ^ n) :
    (functionAppend f n y) ↾ n = f := by
  have : IsFunction f := IsFunction.of_mem hf
  rw [functionAppend, restrict_insert_kpair_eq_restrict_of_not_mem (mem_irrefl n)]
  exact IsFunction.restrict_eq_self f n (by rw [domain_eq_of_mem_function hf])

theorem functionAppend_restrict_value {X n f : V} (hf : f ∈ X ^ succ n) :
    functionAppend (f ↾ n) n (f ‘ n) = f := by
  have hSub : n ⊆ succ n := fun _ hi ↦ mem_succ_iff.mpr (Or.inr hi)
  have hr : f ↾ n ∈ X ^ n := restrict_mem_function_of_mapsTo hf hSub fun i hi ↦
    range_subset_of_mem_function hf _ (value_mem_range hf (hSub i hi))
  have hy : f ‘ n ∈ X :=
    range_subset_of_mem_function hf _ (value_mem_range hf (mem_succ_self n))
  have hApp := functionAppend_mem_function hr hy
  have hValues : ∀ i ∈ succ n, (functionAppend (f ↾ n) n (f ‘ n)) ‘ i = f ‘ i := fun i hi ↦ by
    rcases mem_succ_iff.mp hi with rfl | hi
    · exact functionAppend_value_last hr hy
    · rw [functionAppend_value_old hr hy hi, restrict_value_eq_on_domain hf hr hi]
  apply function_ext hApp hf
  intro i hi z _ hiz
  obtain ⟨w, _, hiw⟩ := exists_of_mem_function hf i hi
  have hwz : w = z := (value_eq_of_kpair_mem hf hiw).symm.trans
    ((hValues i hi).symm.trans (value_eq_of_kpair_mem hApp hiz))
  exact hwz ▸ hiw

theorem functionAppend_mem_coordinateSubsetProduct {X n K f y : V}
    (hK : K ∈ (℘ X) ^ succ n)
    (hf : f ∈ coordinateSubsetProduct X n (K ↾ n)) (hy : y ∈ K ‘ n) :
    functionAppend f n y ∈ coordinateSubsetProduct X (succ n) K := by
  obtain ⟨hf, hValues⟩ := mem_coordinateSubsetProduct.mp hf
  have hSub : n ⊆ succ n := fun _ hi ↦ mem_succ_iff.mpr (Or.inr hi)
  have hKr := coordinateSubsetFamily_restrict_mem hK hSub
  have hLast : K ‘ n ⊆ X := mem_power_iff.mp
    (range_subset_of_mem_function hK _ (value_mem_range hK (mem_succ_self n)))
  have hyX := hLast y hy
  refine mem_coordinateSubsetProduct.mpr ⟨functionAppend_mem_function hf hyX, fun i hi ↦ ?_⟩
  rcases mem_succ_iff.mp hi with rfl | hi
  · rwa [functionAppend_value_last hf hyX]
  · rw [functionAppend_value_old hf hyX hi]
    have hv := hValues i hi
    rwa [restrict_value_eq_on_domain hK hKr hi] at hv

theorem mem_coordinateSubsetProduct_successor_iff {X n K g : V}
    (hK : K ∈ (℘ X) ^ succ n) :
    g ∈ coordinateSubsetProduct X (succ n) K ↔
      ∃ f ∈ coordinateSubsetProduct X n (K ↾ n),
        ∃ y ∈ K ‘ n, g = functionAppend f n y := by
  constructor
  · intro hg
    have hSub : n ⊆ succ n := fun _ hi ↦ mem_succ_iff.mpr (Or.inr hi)
    exact ⟨g ↾ n, coordinateSubsetProduct_restrict_mem hK hSub hg,
      g ‘ n, (mem_coordinateSubsetProduct.mp hg).2 n (mem_succ_self n),
      (functionAppend_restrict_value (mem_coordinateSubsetProduct.mp hg).1).symm⟩
  · rintro ⟨f, hf, y, hy, rfl⟩
    exact functionAppend_mem_coordinateSubsetProduct hK hf hy

theorem coordinateSubsetProduct_append_image {X n K A : V}
    (hK : K ∈ (℘ X) ^ succ n)
    (hA : A ∈ (X ^ succ n) ^ ((X ^ n) ×ˢ X))
    (hValues : ∀ f ∈ X ^ n, ∀ y ∈ X, A ‘ ⟨f, y⟩ₖ = functionAppend f n y) :
    A “ (coordinateSubsetProduct X n (K ↾ n) ×ˢ (K ‘ n)) =
      coordinateSubsetProduct X (succ n) K := by
  have hLast : K ‘ n ⊆ X := mem_power_iff.mp
    (range_subset_of_mem_function hK _ (value_mem_range hK (mem_succ_self n)))
  ext g
  constructor
  · intro hg
    obtain ⟨p, hp, hpg⟩ := mem_image_iff.mp hg
    obtain ⟨f, hf, y, hy, rfl⟩ := mem_prod_iff.mp hp
    have he := value_eq_of_kpair_mem hA hpg
    rw [hValues f (mem_coordinateSubsetProduct.mp hf).1 y (hLast y hy)] at he
    exact he ▸ functionAppend_mem_coordinateSubsetProduct hK hf hy
  · intro hg
    obtain ⟨f, hf, y, hy, rfl⟩ := (mem_coordinateSubsetProduct_successor_iff hK).mp hg
    have hp : ⟨f, y⟩ₖ ∈ (X ^ n) ×ˢ X :=
      kpair_mem_iff.mpr ⟨(mem_coordinateSubsetProduct.mp hf).1, hLast y hy⟩
    obtain ⟨z, _, hpz⟩ := exists_of_mem_function hA _ hp
    have he : z = functionAppend f n y := (value_eq_of_kpair_mem hA hpz).symm.trans
      (hValues f (mem_coordinateSubsetProduct.mp hf).1 y (hLast y hy))
    exact mem_image_iff.mpr ⟨⟨f, y⟩ₖ, kpair_mem_iff.mpr ⟨hf, hy⟩, he ▸ hpz⟩

end FFL.FirstOrder.SetTheory
