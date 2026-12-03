module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Topology.Compact
public import Foundation.FirstOrder.SetTheory.Descriptive.Borel

/-!
# Continuous Maps, Compact-Hausdorff Embeddings, and Finite Topological Powers

This file develops continuity and topological-product constructions for
set-coded topological spaces in $\mathrm{ZF}$:

- topology inclusion criteria for bases and subbases (`IsTopologyOn.basisTopology_subset_of_subset`,
  `IsTopologyOn.subbasisTopology_subset_of_subset`, `isContinuousMap_of_subbasis`);
- binary-product continuous maps (`binarySecondMap`, `binaryDiagonalMap`,
  `binaryPairMap`, `binaryCoordinateMap`), composition (`IsContinuousMap.comp`),
  and closed reversed graphs into Hausdorff targets (`IsContinuousMap.inverse_isClosed`);
- compact images (`IsContinuousMap.image_compact`), compact subsets of Hausdorff
  spaces being closed (`IsCompactSubset.isClosed`), and compact-to-Hausdorff
  continuous injections being topological embeddings
  (`IsContinuousMap.isTopologicalEmbedding_of_compact`,
  `IsContinuousMap.perfect_range_of_compact`);
- function-coded Cartesian powers (`topologicalPower`), coordinate-product bases
  (`coordinateProductBasis`, `topologicalPower_topology_subset_coordinateBasis`),
  coordinate-append continuity (`topologicalPowerAppendMap_continuous`), and
  finite-dimensional compactness (`coordinateSubsetProduct_isCompactSubset`).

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

/-! ### Basis, subbasis, and product topology helpers -/

theorem IsBasisOn.mem_basisTopology {B X U : V} (hB : IsBasisOn B X) (hU : U ∈ B) :
    U ∈ basisTopology B X :=
  mem_basisTopology_iff.mpr
    ⟨mem_power_iff.mp (hB.1 U hU), fun _ hx ↦ ⟨U, hU, hx, subset_refl U⟩⟩

theorem IsSubbasisOn.mem_subbasisTopology {S X U : V} (hS : IsSubbasisOn S X) (hU : U ∈ S) :
    U ∈ subbasisTopology S X := by
  have hUX : U ⊆ X := fun z hz ↦ hS ▸ mem_sUnion_iff.mpr ⟨U, hU, hz⟩
  have hMem : U ∈ finiteIntersections S X :=
    mem_sep_iff.mpr ⟨mem_power_iff.mpr hUX, {U},
      fun _ hz ↦ mem_singleton_iff.mp hz ▸ hU, IsFinite.singleton U,
      ⟨U, mem_singleton_iff.mpr rfl⟩,
      by
        ext z
        simp only [mem_sInter_iff, mem_singleton_iff]
        exact ⟨fun hz ↦ ⟨⟨U, mem_singleton_iff.mpr rfl⟩, fun _ he ↦ he ▸ hz⟩,
          fun ⟨_, h⟩ ↦ h U rfl⟩⟩
  exact (finiteIntersections_isBasisOn hS).mem_basisTopology hMem

theorem IsTopologyOn.basisTopology_subset_of_subset {τ X B : V}
    (hτ : IsTopologyOn τ X) (hB : B ⊆ τ) : basisTopology B X ⊆ τ := by
  intro U hU
  obtain ⟨_, hLoc⟩ := mem_basisTopology_iff.mp hU
  let K : V := sep B (fun Z ↦ Z ⊆ U) (by zdef)
  have hEq : U = ⋃ˢ K := by
    ext x
    constructor
    · intro hx
      obtain ⟨Z, hZB, hxZ, hZU⟩ := hLoc x hx
      exact mem_sUnion_iff.mpr ⟨Z, mem_sep_iff.mpr ⟨hZB, hZU⟩, hxZ⟩
    · intro hx
      obtain ⟨Z, hZK, hxZ⟩ := mem_sUnion_iff.mp hx
      exact (mem_sep_iff.mp hZK).2 x hxZ
  rw [hEq]
  exact hτ.sUnion_mem fun Z hZ ↦ hB Z (mem_sep_iff.mp hZ).1

theorem IsTopologicalSpace.basisTopology_subset {T B : V}
    (hT : IsTopologicalSpace T) (hB : B ⊆ Topology.topology T) :
    basisTopology B (Topology.space T) ⊆ Topology.topology T :=
  hT.isTopologyOn.basisTopology_subset_of_subset hB

theorem IsTopologyOn.subbasisTopology_subset_of_subset {τ X S : V}
    (hτ : IsTopologyOn τ X) (hS : S ⊆ τ) : subbasisTopology S X ⊆ τ := by
  refine hτ.basisTopology_subset_of_subset fun U hU ↦ ?_
  obtain ⟨_, F, hFS, hFin, hNe, rfl⟩ := mem_sep_iff.mp hU
  have hInd : ∀ G : V, IsFinite G → G ⊆ S → IsNonempty G → ⋂ˢ G ∈ τ := fun G hG ↦ by
    apply finiteSet_induction (P := fun G : V ↦ G ⊆ S → IsNonempty G → ⋂ˢ G ∈ τ) (by zdef)
      ?_ ?_ hG
    · intro _ hNe0
      obtain ⟨a, ha⟩ := hNe0
      exact (not_mem_empty ha).elim
    · intro A G ih hGS _
      have hAτ : A ∈ τ := hS A (hGS A (mem_insert.mpr (Or.inl rfl)))
      have hGsub : G ⊆ S := fun Z hZ ↦ hGS Z (mem_insert.mpr (Or.inr hZ))
      by_cases hGne : IsNonempty G
      · have hEq : ⋂ˢ insert A G = A ∩ ⋂ˢ G := by
          ext x
          simp only [mem_sInter_iff, mem_inter_iff, mem_insert]
          constructor
          · intro ⟨_, hAll⟩
            exact ⟨hAll A (Or.inl rfl), hGne, fun Z hZ ↦ hAll Z (Or.inr hZ)⟩
          · rintro ⟨hxA, _, hAll⟩
            exact ⟨⟨A, mem_insert.mpr (Or.inl rfl)⟩,
              fun Z hZ ↦ hZ.elim (fun he ↦ he ▸ hxA) (hAll Z)⟩
        rw [hEq]
        exact hτ.inter_mem hAτ (ih hGsub hGne)
      · have hGempty : G = ∅ := by
          ext z
          simp only [not_mem_empty, iff_false]
          intro hz
          exact hGne ⟨z, hz⟩
        have hEq : ⋂ˢ insert A G = A := by
          rw [hGempty]
          ext x
          simp only [mem_sInter_iff, mem_insert, not_mem_empty, or_false]
          exact ⟨fun ⟨_, h⟩ ↦ h A rfl,
            fun hx ↦ ⟨⟨A, mem_insert.mpr (Or.inl rfl)⟩, fun _ he ↦ he ▸ hx⟩⟩
        rw [hEq]
        exact hAτ
  exact hInd F hFin hFS hNe

theorem IsTopologicalSpace.sdiff_isClosed {T U : V}
    (hT : IsTopologicalSpace T) (hU : U ∈ Topology.topology T) :
    IsClosed T (Topology.space T \ U) := by
  refine ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
  have hEq : Topology.space T \ (Topology.space T \ U) = U := by
    ext x
    simp only [mem_sdiff_iff]
    constructor
    · intro hx
      by_contra hxU
      exact hx.2 ⟨hx.1, hxU⟩
    · intro hxU
      exact ⟨hT.member_subset_space hU x hxU, fun h ↦ h.2 hxU⟩
  rw [hEq]
  exact hU

@[simp] theorem mem_productSpace_iff {F I f : V} :
    f ∈ productSpace F I ↔ f ∈ indexedSpaceUnion F I ^ I ∧
      ∀ i ∈ I, f ‘ i ∈ Topology.space (F ‘ i) := by
  simp only [productSpace, mem_sep_iff]

@[simp] theorem mem_productCylinder_iff {F I i U f : V} :
    f ∈ productCylinder F I i U ↔ f ∈ productSpace F I ∧ f ‘ i ∈ U := by
  simp only [productCylinder, mem_sep_iff]

theorem IsTopologicalFamilyOn.productCylinder_mem_subbasis {F I i U : V}
    (_hF : IsTopologicalFamilyOn F I) (hi : i ∈ I) (hU : U ∈ Topology.topology (F ‘ i)) :
    productCylinder F I i U ∈ productSubbasis F I :=
  mem_productSubbasis_or_carrier_iff.mpr ⟨sep_subset, Or.inr ⟨i, hi, U, hU, rfl⟩⟩

theorem omega_pow_nat_cardLE_omega {n : V} (hn : n ∈ (ω : V)) : (ω : V) ^ n ≤# (ω : V) := by
  let G : V → V := fun c ↦ ⟨n, c⟩ₖ
  have hG : ℒₛₑₜ-function₁[V] G := by unfold G; zdef
  have hMap : ∀ c ∈ (ω : V) ^ n, G c ∈ (finiteOmegaSeqs : V) := fun c hc ↦
    mem_finiteOmegaSeqs_iff.mpr ⟨n, hn, c, hc, rfl⟩
  let g := graphOfDefinable ((ω : V) ^ n) finiteOmegaSeqs G hG
  have hg : g ∈ (finiteOmegaSeqs : V) ^ ((ω : V) ^ n) := graphOfDefinable_mem_function hG hMap
  have hInj : Injective g := by
    intro c₁ c₂ p h₁ h₂
    obtain ⟨_, _, hp₁⟩ := kpair_mem_graphOfDefinable_iff.mp h₁
    obtain ⟨_, _, hp₂⟩ := kpair_mem_graphOfDefinable_iff.mp h₂
    exact (kpair_iff.mp (hp₁.symm.trans hp₂)).2
  exact (show (ω : V) ^ n ≤# (finiteOmegaSeqs : V) from ⟨g, hg, hInj⟩).trans
    finiteOmegaSeqs_cardLE_omega

/-! ### Binary-product continuous maps, subbasis criterion, and closed graphs -/

/-- Apply a function to the second coordinate, leaving the first unchanged. -/
noncomputable def binarySecondMap (X Y Z f : V) : V :=
  sep ((X ×ˢ Y) ×ˢ (X ×ˢ Z))
    (fun q ↦ kpair.π₂ q = ⟨kpair.π₁ (kpair.π₁ q), f ‘ (kpair.π₂ (kpair.π₁ q))⟩ₖ) (by zdef)

instance binarySecondMap.definable : ℒₛₑₜ-function₄[V] binarySecondMap := by
  have hd : ℒₛₑₜ-relation₅[V] (fun g X Y Z f ↦ ∀ q,
      q ∈ g ↔ q ∈ (X ×ˢ Y) ×ˢ (X ×ˢ Z) ∧
        kpair.π₂ q = ⟨kpair.π₁ (kpair.π₁ q), f ‘ (kpair.π₂ (kpair.π₁ q))⟩ₖ) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = binarySecondMap (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, binarySecondMap, mem_sep_iff]

theorem binarySecondMap_mem {X Y Z f : V} (hf : f ∈ Z ^ Y) :
    binarySecondMap X Y Z f ∈ (X ×ˢ Z) ^ (X ×ˢ Y) := by
  apply mem_function.intro sep_subset
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
  have hfy := range_subset_of_mem_function hf _ (value_mem_range hf hy)
  refine ⟨⟨x, f ‘ y⟩ₖ, ?_, ?_⟩
  · simp only [mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨⟨⟨hx, hy⟩, hx, hfy⟩, trivial⟩
  · intro q hq
    simpa only [binarySecondMap, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using
      (mem_sep_iff.mp hq).2

theorem binarySecondMap_value {X Y Z f x y : V} (hf : f ∈ Z ^ Y)
    (hx : x ∈ X) (hy : y ∈ Y) :
    (binarySecondMap X Y Z f) ‘ ⟨x, y⟩ₖ = ⟨x, f ‘ y⟩ₖ := by
  apply value_eq_of_kpair_mem (binarySecondMap_mem hf)
  have hfy := range_subset_of_mem_function hf _ (value_mem_range hf hy)
  simp only [binarySecondMap, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨⟨⟨hx, hy⟩, hx, hfy⟩, trivial⟩

theorem IsContinuousMap.binarySecondMap {S T W f : V}
    (hf : IsContinuousMap f T W) (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsContinuousMap (binarySecondMap (Topology.space S) (Topology.space T) (Topology.space W) f)
      (binaryProductSpace S T) (binaryProductSpace S W) := by
  refine ⟨by simpa only [space_binaryProductSpace] using
    binarySecondMap_mem (X := Topology.space S) hf.1, ?_⟩
  intro A hA
  rw [topology_binaryProductSpace] at hA
  obtain ⟨_, hLocal⟩ := mem_basisTopology_iff.mp hA
  apply mem_binaryProductSpace_of_local_rectangles hS hT
  · intro p hp
    simpa only [space_binaryProductSpace] using (mem_filterPreimage.mp hp).1
  · intro x hx y hy hxy
    have hfxy := (mem_filterPreimage.mp hxy).2
    rw [binarySecondMap_value hf.1 hx hy] at hfxy
    obtain ⟨Q, hQ, hxyQ, hQA⟩ := hLocal _ hfxy
    obtain ⟨_, U, hU, O, hO, rfl⟩ := mem_sep_iff.mp hQ
    obtain ⟨hxU, hfyO⟩ := kpair_mem_iff.mp hxyQ
    refine ⟨U, hU, filterPreimage f (Topology.space T) O, hf.2 O hO,
      hxU, mem_filterPreimage.mpr ⟨hy, hfyO⟩, ?_⟩
    intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨hbT, hfb⟩ := mem_filterPreimage.mp hb
    have haS := hS.member_subset_space hU a ha
    refine mem_filterPreimage.mpr ⟨?_, ?_⟩
    · rw [space_binaryProductSpace]
      exact kpair_mem_iff.mpr ⟨haS, hbT⟩
    · rw [binarySecondMap_value hf.1 haS hbT]
      exact hQA _ (kpair_mem_iff.mpr ⟨ha, hfb⟩)

/-- Continuous images of compact subsets are compact internally in `ZF`. -/
theorem IsContinuousMap.image_compact {f S T K : V}
    (hf : IsContinuousMap f S T) (hK : IsCompactSubset S K) :
    IsCompactSubset T (f “ K) := by
  have : IsFunction f := IsFunction.of_mem hf.1
  refine ⟨image_subset_of_mem_function hf.1, fun C hC hCover ↦ ?_⟩
  have hgDef : ℒₛₑₜ-function₁[V] (fun U ↦ filterPreimage f (Topology.space S) U) := by zdef
  have hgMap : ∀ U ∈ C, filterPreimage f (Topology.space S) U ∈ ℘ (Topology.space S) :=
    fun _ _ ↦ mem_power_iff.mpr fun _ hx ↦ (mem_filterPreimage.mp hx).1
  let g := graphOfDefinable C (℘ (Topology.space S))
    (fun U ↦ filterPreimage f (Topology.space S) U) hgDef
  have hg : g ∈ (℘ (Topology.space S)) ^ C := graphOfDefinable_mem_function hgDef hgMap
  have hOpen : (g “ C) ⊆ Topology.topology S := fun A hA ↦ by
    obtain ⟨U, hUC, hUA⟩ := mem_image_iff.mp hA
    have he := (kpair_mem_graphOfDefinable_iff.mp hUA).2.2
    rw [he]
    exact hf.2 U (hC U hUC)
  have hPreCover : K ⊆ ⋃ˢ (g “ C) := fun x hx ↦ by
    have hxS := hK.subset_space x hx
    have hfxK : f ‘ x ∈ (f “ K) := mem_image_iff.mpr ⟨x, hx,
      (IsFunction.value_eq_iff_kpair_mem
        (by simpa only [domain_eq_of_mem_function hf.1] using hxS)).mp rfl⟩
    obtain ⟨U, hUC, hfxU⟩ := mem_sUnion_iff.mp (hCover _ hfxK)
    exact mem_sUnion_iff.mpr ⟨filterPreimage f (Topology.space S) U,
      mem_image_iff.mpr ⟨U, hUC,
        kpair_mem_graphOfDefinable_iff.mpr ⟨hUC, hgMap U hUC, rfl⟩⟩,
      mem_filterPreimage.mpr ⟨hxS, hfxU⟩⟩
  obtain ⟨D, hDg, hD, hKD⟩ := hK.finite_subcover hOpen hPreCover
  obtain ⟨e, he, hValues⟩ := exists_function_on_finite_of_definableRelation
    (X := D) (Y := C) (P := fun A U ↦ A = filterPreimage f (Topology.space S) U) hD (by zdef)
    fun A hA ↦ by
      obtain ⟨U, hUC, hUA⟩ := mem_image_iff.mp (hDg A hA)
      exact ⟨U, hUC, (kpair_mem_graphOfDefinable_iff.mp hUA).2.2⟩
  have : IsFunction e := IsFunction.of_mem he
  refine ⟨e “ D, image_subset_of_mem_function he,
    hD.image_of_mem_function he (subset_refl D), fun y hy ↦ ?_⟩
  obtain ⟨x, hxK, hxy⟩ := mem_image_iff.mp hy
  have hfx : f ‘ x = y := value_eq_of_kpair_mem hf.1 hxy
  obtain ⟨A, hAD, hxA⟩ := mem_sUnion_iff.mp (hKD x hxK)
  have hxPre : x ∈ filterPreimage f (Topology.space S) (e ‘ A) := hValues A hAD ▸ hxA
  exact mem_sUnion_iff.mpr ⟨e ‘ A,
    mem_image_iff.mpr ⟨A, hAD,
      (IsFunction.value_eq_iff_kpair_mem
        (by simpa only [domain_eq_of_mem_function he] using hAD)).mp rfl⟩,
    hfx ▸ (mem_filterPreimage.mp hxPre).2⟩

/-- The subsets of the codomain with open inverse image form a topology. -/
noncomputable def preimageTopology (f S Y : V) : V :=
  sep (℘ Y) (fun U ↦ filterPreimage f (Topology.space S) U ∈ Topology.topology S) (by zdef)

theorem preimageTopology_isTopology {f S Y : V} (hS : IsTopologicalSpace S)
    (hf : f ∈ Y ^ Topology.space S) : IsTopologyOn (preimageTopology f S Y) Y := by
  have hEmpty : filterPreimage f (Topology.space S) (∅ : V) = ∅ := by ext x; simp
  have hFull : filterPreimage f (Topology.space S) Y = Topology.space S := by
    ext x
    exact mem_filterPreimage.trans ⟨And.left, fun hx ↦
      ⟨hx, range_subset_of_mem_function hf _ (value_mem_range hf hx)⟩⟩
  refine ⟨sep_subset, mem_sep_iff.mpr ⟨by simp, by rw [hEmpty]; exact hS.empty_mem_topology⟩,
    mem_sep_iff.mpr ⟨by simp, by rw [hFull]; exact hS.space_mem_topology⟩, fun H hH ↦ ?_,
    fun U hU W hW ↦ ?_⟩
  · have hHsub := mem_power_iff.mp hH
    have hHY : ⋃ˢ H ⊆ Y := fun x hx ↦ by
      obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hx
      exact mem_power_iff.mp (mem_sep_iff.mp (hHsub U hU)).1 x hxU
    refine mem_sep_iff.mpr ⟨mem_power_iff.mpr hHY, ?_⟩
    let K := sep (Topology.topology S)
      (fun O ↦ ∃ U ∈ H, O = filterPreimage f (Topology.space S) U) (by zdef)
    have hEq : filterPreimage f (Topology.space S) (⋃ˢ H) = ⋃ˢ K := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxS, hxU⟩ := mem_filterPreimage.mp hx
        obtain ⟨U, hU, hfxU⟩ := mem_sUnion_iff.mp hxU
        exact mem_sUnion_iff.mpr ⟨_, mem_sep_iff.mpr
          ⟨(mem_sep_iff.mp (hHsub U hU)).2, U, hU, rfl⟩,
          mem_filterPreimage.mpr ⟨hxS, hfxU⟩⟩
      · intro hx
        obtain ⟨O, hO, hxO⟩ := mem_sUnion_iff.mp hx
        obtain ⟨_, U, hU, rfl⟩ := mem_sep_iff.mp hO
        obtain ⟨hxS, hxU⟩ := mem_filterPreimage.mp hxO
        exact mem_filterPreimage.mpr ⟨hxS, mem_sUnion_iff.mpr ⟨U, hU, hxU⟩⟩
    rw [hEq]
    exact hS.sUnion_mem fun _ hO ↦ (mem_sep_iff.mp hO).1
  · obtain ⟨hUY, hUopen⟩ := mem_sep_iff.mp hU
    obtain ⟨_, hWopen⟩ := mem_sep_iff.mp hW
    have hEq : filterPreimage f (Topology.space S) (U ∩ W) =
        filterPreimage f (Topology.space S) U ∩ filterPreimage f (Topology.space S) W := by
      ext x; simp only [mem_filterPreimage, mem_inter_iff]; tauto
    refine mem_sep_iff.mpr ⟨mem_power_iff.mpr fun x hx ↦
      mem_power_iff.mp hUY x (mem_inter_iff.mp hx).1, ?_⟩
    rw [hEq]
    exact hS.inter_mem hUopen hWopen

/-- Checking inverse images of a subbasis suffices for continuity. -/
theorem isContinuousMap_of_subbasis {f S T B : V}
    (hS : IsTopologicalSpace S) (hf : f ∈ Topology.space T ^ Topology.space S)
    (hTopology : Topology.topology T = subbasisTopology B (Topology.space T))
    (hB : B ⊆ ℘ (Topology.space T))
    (hOpen : ∀ U ∈ B, filterPreimage f (Topology.space S) U ∈ Topology.topology S) :
    IsContinuousMap f S T := by
  refine ⟨hf, fun U hU ↦ ?_⟩
  rw [hTopology] at hU
  have hSub : B ⊆ preimageTopology f S (Topology.space T) :=
    fun U hU ↦ mem_sep_iff.mpr ⟨hB U hU, hOpen U hU⟩
  exact (mem_sep_iff.mp
    ((preimageTopology_isTopology hS hf).subbasisTopology_subset_of_subset hSub U hU)).2

/-- The internal diagonal function, sending `x` to `⟨x, x⟩ₖ`. -/
noncomputable def binaryDiagonalMap (X : V) : V :=
  sep (X ×ˢ (X ×ˢ X)) (fun p ↦ kpair.π₂ p = ⟨kpair.π₁ p, kpair.π₁ p⟩ₖ) (by zdef)

instance binaryDiagonalMap.definable : ℒₛₑₜ-function₁[V] binaryDiagonalMap := by
  have hd : ℒₛₑₜ-relation[V] (fun f X ↦ ∀ p,
      p ∈ f ↔ p ∈ X ×ˢ (X ×ˢ X) ∧ kpair.π₂ p = ⟨kpair.π₁ p, kpair.π₁ p⟩ₖ) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = binaryDiagonalMap (v 1) ↔ _
  simp only [mem_ext_iff, binaryDiagonalMap, mem_sep_iff]

theorem binaryDiagonalMap_mem (X : V) : binaryDiagonalMap X ∈ (X ×ˢ X) ^ X := by
  apply mem_function.intro sep_subset
  intro x hx
  refine ⟨⟨x, x⟩ₖ, ?_, ?_⟩
  · simp only [mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨⟨hx, hx, hx⟩, trivial⟩
  · intro p hp
    simpa only [binaryDiagonalMap, kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hp).2

theorem binaryDiagonalMap_value {X x : V} (hx : x ∈ X) :
    (binaryDiagonalMap X) ‘ x = ⟨x, x⟩ₖ := by
  apply value_eq_of_kpair_mem (binaryDiagonalMap_mem X)
  simp only [binaryDiagonalMap, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨⟨hx, hx, hx⟩, trivial⟩

/-- The diagonal is continuous for every topological space. -/
theorem IsTopologicalSpace.binaryDiagonalMap_continuous {T : V} (hT : IsTopologicalSpace T) :
    IsContinuousMap (binaryDiagonalMap (Topology.space T)) T (binaryProductSpace T T) := by
  refine ⟨by simpa only [space_binaryProductSpace] using
    binaryDiagonalMap_mem (Topology.space T), fun A hA ↦ ?_⟩
  rw [topology_binaryProductSpace] at hA
  obtain ⟨_, hLocal⟩ := mem_basisTopology_iff.mp hA
  apply hT.basisTopology_subset (B := Topology.topology T) (subset_refl _)
  refine mem_basisTopology_iff.mpr ⟨fun x hx ↦ (mem_filterPreimage.mp hx).1, fun x hx ↦ ?_⟩
  obtain ⟨hxT, hxA⟩ := mem_filterPreimage.mp hx
  rw [binaryDiagonalMap_value hxT] at hxA
  obtain ⟨R, hR, hxxR, hRA⟩ := hLocal _ hxA
  obtain ⟨_, U, hU, W, hW, rfl⟩ := mem_sep_iff.mp hR
  obtain ⟨hxU, hxW⟩ := kpair_mem_iff.mp hxxR
  refine ⟨U ∩ W, hT.inter_mem hU hW, mem_inter_iff.mpr ⟨hxU, hxW⟩, fun y hy ↦ ?_⟩
  obtain ⟨hyU, hyW⟩ := mem_inter_iff.mp hy
  have hyT := hT.member_subset_space hU y hyU
  refine mem_filterPreimage.mpr ⟨hyT, ?_⟩
  rw [binaryDiagonalMap_value hyT]
  exact hRA _ (kpair_mem_iff.mpr ⟨hyU, hyW⟩)

theorem IsContinuousMap.closed_preimage {f S T A : V}
    (hf : IsContinuousMap f S T) (hA : IsClosed T A) :
    IsClosed S (filterPreimage f (Topology.space S) A) := by
  refine ⟨fun x hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩
  rw [← filterPreimage_complement hf.1]
  exact hf.2 _ hA.2

/-- The reversed graph is closed when the target is Hausdorff. -/
theorem IsContinuousMap.inverse_isClosed {f S T : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T) :
    IsClosed (binaryProductSpace T S) (inverse f) := by
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · obtain ⟨y, x, hyx, rfl⟩ := mem_inverse_iff.mp hp
    rw [space_binaryProductSpace]
    obtain ⟨hy, hx⟩ := mem_of_mem_functions hf.1 hyx
    exact kpair_mem_iff.mpr ⟨hx, hy⟩
  · apply mem_binaryProductSpace_of_local_rectangles hT hS
    · intro p hp
      simpa only [space_binaryProductSpace] using (mem_sdiff_iff.mp hp).1
    · intro x hx y hy hxy
      have hfy := range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hy)
      have hne : x ≠ f ‘ y := by
        intro heq
        obtain ⟨z, _, hyz⟩ := exists_of_mem_function hf.1 y hy
        have hz := value_eq_of_kpair_mem hf.1 hyz
        have hInv : ⟨x, y⟩ₖ ∈ inverse f :=
          kpair_mem_inverse_iff.mpr (by simpa only [← hz, ← heq] using hyz)
        exact (mem_sdiff_iff.mp hxy).2 hInv
      obtain ⟨U, hU, hxU, W, hW, hfyW, hUW⟩ := hHaus x hx (f ‘ y) hfy hne
      refine ⟨U, hU, filterPreimage f (Topology.space S) W, hf.2 _ hW,
        hxU, mem_filterPreimage.mpr ⟨hy, hfyW⟩, fun p hp ↦ ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
      obtain ⟨hbS, hfbW⟩ := mem_filterPreimage.mp hb
      refine mem_sdiff_iff.mpr ⟨?_, fun hgraph ↦ ?_⟩
      · rw [space_binaryProductSpace]
        exact kpair_mem_iff.mpr ⟨hT.member_subset_space hU a ha, hbS⟩
      · have heq := value_eq_of_kpair_mem hf.1 (kpair_mem_inverse_iff.mp hgraph)
        have hbad : a ∈ U ∩ W := mem_inter_iff.mpr ⟨ha, by simpa only [heq] using hfbW⟩
        rw [hUW] at hbad
        exact not_mem_empty hbad

/-! ### Compact subsets of Hausdorff spaces and topological embeddings -/

/-- A topological embedding is continuous and injective, and every source open set is the
preimage of an ambient target open set. -/
def IsTopologicalEmbedding (f S T : V) : Prop :=
  IsContinuousMap f S T ∧ Injective f ∧
    ∀ U ∈ Topology.topology S, ∃ W ∈ Topology.topology T,
      filterPreimage f (Topology.space S) W = U

instance IsTopologicalEmbedding.definable : ℒₛₑₜ-relation₃[V] IsTopologicalEmbedding := by
  unfold IsTopologicalEmbedding; zdef

/-- A point outside a compact subset of a Hausdorff space has an open neighborhood disjoint
from it. -/
theorem IsCompactSubset.exists_disjoint_open_of_not_mem {T K x : V}
    (hK : IsCompactSubset T K) (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hx : x ∈ Topology.space T) (hxK : x ∉ K) :
    ∃ U ∈ Topology.topology T, x ∈ U ∧ U ∩ K = ∅ := by
  let C : V := sep (Topology.topology T)
    (fun W ↦ ∃ U ∈ Topology.topology T, x ∈ U ∧ U ∩ W = ∅) (by zdef)
  have hCOpen : C ⊆ Topology.topology T := sep_subset
  have hCover : K ⊆ ⋃ˢ C := fun y hy ↦ by
    obtain ⟨U, hU, hxU, W, hW, hyW, hUW⟩ :=
      hHaus x hx y (hK.subset_space y hy) (fun hxy ↦ hxK (hxy.symm ▸ hy))
    exact mem_sUnion_iff.mpr ⟨W, mem_sep_iff.mpr ⟨hW, U, hU, hxU, hUW⟩, hyW⟩
  obtain ⟨D, hDC, hFinite, hKD⟩ := hK.finite_subcover hCOpen hCover
  have hCombine : ∀ H : V, IsFinite H → H ⊆ C →
      ∃ U ∈ Topology.topology T, x ∈ U ∧ U ∩ ⋃ˢ H = ∅ := fun H hFin ↦ by
    apply finiteSet_induction
      (P := fun H : V ↦ H ⊆ C → ∃ U ∈ Topology.topology T, x ∈ U ∧ U ∩ ⋃ˢ H = ∅)
      (by zdef) ?_ ?_ hFin
    · intro _
      exact ⟨Topology.space T, hT.space_mem_topology, hx, by ext z; simp⟩
    · intro W H ih hHC
      obtain ⟨U, hU, hxU, hUW⟩ := (mem_sep_iff.mp (hHC W (mem_insert.mpr (Or.inl rfl)))).2
      obtain ⟨O, hO, hxO, hOH⟩ := ih fun Z hZ ↦ hHC Z (mem_insert.mpr (Or.inr hZ))
      refine ⟨U ∩ O, hT.isTopologyOn.inter_mem hU hO, mem_inter_iff.mpr ⟨hxU, hxO⟩,
        subset_empty_iff_eq_empty.mp fun z hz ↦ ?_⟩
      obtain ⟨hzN, hzUnion⟩ := mem_inter_iff.mp hz
      obtain ⟨Z, hZ, hzZ⟩ := mem_sUnion_iff.mp hzUnion
      rcases mem_insert.mp hZ with hZW | hZH
      · have he : z ∈ U ∩ W := mem_inter_iff.mpr ⟨(mem_inter_iff.mp hzN).1, hZW ▸ hzZ⟩
        rwa [hUW] at he
      · have he : z ∈ O ∩ ⋃ˢ H :=
          mem_inter_iff.mpr ⟨(mem_inter_iff.mp hzN).2, mem_sUnion_iff.mpr ⟨Z, hZH, hzZ⟩⟩
        rwa [hOH] at he
  obtain ⟨U, hU, hxU, hUD⟩ := hCombine D hFinite hDC
  refine ⟨U, hU, hxU, subset_empty_iff_eq_empty.mp fun z hz ↦ ?_⟩
  have he : z ∈ U ∩ ⋃ˢ D :=
    mem_inter_iff.mpr ⟨(mem_inter_iff.mp hz).1, hKD z (mem_inter_iff.mp hz).2⟩
  rwa [hUD] at he

/-- Compact subsets of Hausdorff spaces are closed internally in `ZF`. -/
theorem IsCompactSubset.isClosed {T K : V} (hK : IsCompactSubset T K)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T) : IsClosed T K := by
  have hEq : closure T K = K := by
    apply subset_antisymm
    · intro x hx
      by_contra hxK
      obtain ⟨U, hU, hxU, hUK⟩ := hK.exists_disjoint_open_of_not_mem hT hHaus
        ((closure_isClosed hT).1 x hx) hxK
      obtain ⟨y, hy⟩ := ((mem_closure_iff hT).mp hx).2 U hU hxU
      rw [hUK] at hy
      exact not_mem_empty hy
    · exact subset_closure hT hK.subset_space
  exact hEq ▸ closure_isClosed hT

/-- Taking the image of the whole internal source gives the literal range. -/
theorem image_source_eq_range {f X Y : V} (hf : f ∈ Y ^ X) : (f “ X) = range f := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, _, hxy⟩ := mem_image_iff.mp hy
    exact mem_range_iff.mpr ⟨x, hxy⟩
  · intro hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
    exact mem_image_iff.mpr ⟨x, (mem_of_mem_functions hf hxy).1, hxy⟩

/-- A continuous map from a compact carrier has compact range. -/
theorem IsContinuousMap.range_compact {f S T : V} (hf : IsContinuousMap f S T)
    (hCompact : IsCompactSubset S (Topology.space S)) : IsCompactSubset T (range f) := by
  simpa only [image_source_eq_range hf.1] using hf.image_compact hCompact

/-- A compact-source continuous map into a Hausdorff target has closed range. -/
theorem IsContinuousMap.range_isClosed_of_compact {f S T : V}
    (hf : IsContinuousMap f S T) (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hCompact : IsCompactSubset S (Topology.space S)) : IsClosed T (range f) :=
  (hf.range_compact hCompact).isClosed hT hHaus

/-- Every continuous injection from a compact space into a Hausdorff space is a topological
embedding. -/
theorem IsContinuousMap.isTopologicalEmbedding_of_compact {f S T : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hCompact : IsCompactSubset S (Topology.space S)) (hInj : Injective f) :
    IsTopologicalEmbedding f S T := by
  refine ⟨hf, hInj, fun U hU ↦ ?_⟩
  have hPair (x : V) (hx : x ∈ Topology.space S) : ⟨x, f ‘ x⟩ₖ ∈ f := by
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf.1 x hx
    exact (value_eq_of_kpair_mem hf.1 hxy).symm ▸ hxy
  let A := Topology.space S \ U
  have hAClosed : IsClosed S A := hS.sdiff_isClosed hU
  have hACompact := hCompact.closed_subset hAClosed hAClosed.1
  have hImageClosed := (hf.image_compact hACompact).isClosed hT hHaus
  refine ⟨Topology.space T \ (f “ A), hImageClosed.2, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxS, hfx⟩ := mem_filterPreimage.mp hx
    by_contra hxU
    exact (mem_sdiff_iff.mp hfx).2
      (mem_image_iff.mpr ⟨x, mem_sdiff_iff.mpr ⟨hxS, hxU⟩, hPair x hxS⟩)
  · intro hx
    have hxS := hS.isTopologyOn.member_subset_space hU x hx
    refine mem_filterPreimage.mpr ⟨hxS, mem_sdiff_iff.mpr
      ⟨range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hxS), fun hfxA ↦ ?_⟩⟩
    obtain ⟨z, hzA, hzx⟩ := mem_image_iff.mp hfxA
    have hzxEq : z = x := hInj z x (f ‘ x) hzx (hPair x hxS)
    exact (mem_sdiff_iff.mp hzA).2 (hzxEq.symm ▸ hx)

/-- Continuous injections carry limit points to limit points of the image. -/
theorem IsContinuousMap.limitPoint_image_of_injective {f S T A x : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S) (hInj : Injective f)
    (hx : IsLimitPoint S A x) : IsLimitPoint T (f “ A) (f ‘ x) := by
  have hPair (z : V) (hz : z ∈ Topology.space S) : ⟨z, f ‘ z⟩ₖ ∈ f := by
    obtain ⟨y, _, hzy⟩ := exists_of_mem_function hf.1 z hz
    exact (value_eq_of_kpair_mem hf.1 hzy).symm ▸ hzy
  refine ⟨range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hx.1), fun U hU ↦ ?_⟩
  obtain ⟨W, hW, hfxW, hWU⟩ := hU.2
  have hPre := hf.2 W hW
  obtain ⟨y, hy⟩ := hx.2 (filterPreimage f (Topology.space S) W)
    (IsNeighborhood.of_open hS hPre (mem_filterPreimage.mpr ⟨hx.1, hfxW⟩))
  obtain ⟨hyPre, hyDiff⟩ := mem_inter_iff.mp hy
  obtain ⟨hyS, hfyW⟩ := mem_filterPreimage.mp hyPre
  obtain ⟨hyA, hyNot⟩ := mem_sdiff_iff.mp hyDiff
  refine ⟨f ‘ y, mem_inter_iff.mpr ⟨hWU _ hfyW,
    mem_sdiff_iff.mpr ⟨mem_image_iff.mpr ⟨y, hyA, hPair y hyS⟩, fun hEqual ↦ ?_⟩⟩⟩
  have hVal : f ‘ y = f ‘ x := mem_singleton_iff.mp hEqual
  have hyx : y = x := hInj y x (f ‘ x) (hVal ▸ hPair y hyS) (hPair x hx.1)
  exact hyNot (mem_singleton_iff.mpr hyx)

/-- A compact-source continuous injection into a Hausdorff space has a perfect range whenever
every source point is a limit point of the carrier. -/
theorem IsContinuousMap.perfect_range_of_compact {f S T : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hCompact : IsCompactSubset S (Topology.space S)) (hInj : Injective f)
    (hNoIsolated : ∀ x ∈ Topology.space S, IsLimitPoint S (Topology.space S) x) :
    IsPerfect T (range f) := by
  refine ⟨hf.range_isClosed_of_compact hT hHaus hCompact, fun y hy ↦ ?_⟩
  obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
  have hxS := (mem_of_mem_functions hf.1 hxy).1
  have hLimit := hf.limitPoint_image_of_injective hS hInj (hNoIsolated x hxS)
  simpa only [image_source_eq_range hf.1, value_eq_of_kpair_mem hf.1 hxy] using hLimit

/-! ### Continuous map operations and coordinate projections -/

theorem IsContinuousMap.comp {f g S T W : V}
    (hf : IsContinuousMap f S T) (hg : IsContinuousMap g T W) :
    IsContinuousMap (compose f g) S W := by
  refine ⟨compose_function hf.1 hg.1, fun O hO ↦ ?_⟩
  have heq : filterPreimage (compose f g) (Topology.space S) O =
      filterPreimage f (Topology.space S) (filterPreimage g (Topology.space T) O) := by
    ext x
    simp only [mem_filterPreimage]
    constructor
    · rintro ⟨hx, h⟩
      rw [value_compose_eq hf.1 hg.1 hx] at h
      exact ⟨hx, range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hx), h⟩
    · rintro ⟨hx, _, h⟩
      exact ⟨hx, by rwa [value_compose_eq hf.1 hg.1 hx]⟩
  rw [heq]
  exact hf.2 _ (hg.2 O hO)

/-- Pair two functions with the same domain. -/
noncomputable def binaryPairMap (X Y Z f g : V) : V :=
  sep (X ×ˢ (Y ×ˢ Z)) (fun q ↦ kpair.π₂ q = ⟨f ‘ (kpair.π₁ q), g ‘ (kpair.π₁ q)⟩ₖ) (by zdef)

theorem binaryPairMap_mem {X Y Z f g : V} (hf : f ∈ Y ^ X) (hg : g ∈ Z ^ X) :
    binaryPairMap X Y Z f g ∈ (Y ×ˢ Z) ^ X := by
  apply mem_function.intro sep_subset
  intro x hx
  have hfx := range_subset_of_mem_function hf _ (value_mem_range hf hx)
  have hgx := range_subset_of_mem_function hg _ (value_mem_range hg hx)
  refine ⟨⟨f ‘ x, g ‘ x⟩ₖ, ?_, ?_⟩
  · simp only [mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨⟨hx, hfx, hgx⟩, trivial⟩
  · intro y hy
    simpa only [binaryPairMap, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using
      (mem_sep_iff.mp hy).2

theorem binaryPairMap_value {X Y Z f g x : V}
    (hf : f ∈ Y ^ X) (hg : g ∈ Z ^ X) (hx : x ∈ X) :
    (binaryPairMap X Y Z f g) ‘ x = ⟨f ‘ x, g ‘ x⟩ₖ := by
  apply value_eq_of_kpair_mem (binaryPairMap_mem hf hg)
  simp only [binaryPairMap, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨⟨hx, range_subset_of_mem_function hf _ (value_mem_range hf hx),
    range_subset_of_mem_function hg _ (value_mem_range hg hx)⟩, trivial⟩

theorem IsContinuousMap.pair_continuous {f g S T W : V}
    (hf : IsContinuousMap f S T) (hg : IsContinuousMap g S W)
    (hS : IsTopologicalSpace S) :
    IsContinuousMap (binaryPairMap (Topology.space S) (Topology.space T)
      (Topology.space W) f g) S (binaryProductSpace T W) := by
  refine ⟨by simpa only [space_binaryProductSpace] using binaryPairMap_mem hf.1 hg.1,
    fun O hO ↦ ?_⟩
  rw [topology_binaryProductSpace] at hO
  obtain ⟨_, hLocal⟩ := mem_basisTopology_iff.mp hO
  apply hS.basisTopology_subset (B := Topology.topology S) (subset_refl _)
  refine mem_basisTopology_iff.mpr ⟨fun x hx ↦ (mem_filterPreimage.mp hx).1, fun x hx ↦ ?_⟩
  obtain ⟨hxS, hxO⟩ := mem_filterPreimage.mp hx
  rw [binaryPairMap_value hf.1 hg.1 hxS] at hxO
  obtain ⟨R, hR, hxR, hRO⟩ := hLocal _ hxO
  obtain ⟨_, U, hU, Z, hZ, rfl⟩ := mem_sep_iff.mp hR
  obtain ⟨hfxU, hgxZ⟩ := kpair_mem_iff.mp hxR
  refine ⟨filterPreimage f (Topology.space S) U ∩ filterPreimage g (Topology.space S) Z,
    hS.inter_mem (hf.2 _ hU) (hg.2 _ hZ),
    mem_inter_iff.mpr ⟨mem_filterPreimage.mpr ⟨hxS, hfxU⟩,
      mem_filterPreimage.mpr ⟨hxS, hgxZ⟩⟩, fun y hy ↦ ?_⟩
  obtain ⟨hyf, hyg⟩ := mem_inter_iff.mp hy
  obtain ⟨hyS, hfy⟩ := mem_filterPreimage.mp hyf
  have hgy := (mem_filterPreimage.mp hyg).2
  refine mem_filterPreimage.mpr ⟨hyS, ?_⟩
  rw [binaryPairMap_value hf.1 hg.1 hyS]
  exact hRO _ (kpair_mem_iff.mpr ⟨hfy, hgy⟩)

/-- The two canonical coordinate maps of a binary product. -/
noncomputable def binaryCoordinateMap (first : Bool) (X Y : V) : V :=
  sep ((X ×ˢ Y) ×ˢ (if first then X else Y))
    (fun q ↦ kpair.π₂ q =
      if first then kpair.π₁ (kpair.π₁ q) else kpair.π₂ (kpair.π₁ q))
    (by cases first <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> zdef)

theorem binaryCoordinateMap_mem (first : Bool) (X Y : V) :
    binaryCoordinateMap first X Y ∈ (if first then X else Y) ^ (X ×ˢ Y) := by
  apply mem_function.intro sep_subset
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
  cases first <;>
    simp only [Bool.false_eq_true, ite_false, ite_true,
      mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  · exact ⟨y, ⟨⟨⟨hx, hy⟩, hy⟩, rfl⟩, fun _ hz ↦ hz.2⟩
  · exact ⟨x, ⟨⟨⟨hx, hy⟩, hx⟩, rfl⟩, fun _ hz ↦ hz.2⟩

theorem binaryCoordinateMap_value (first : Bool) {X Y x y : V}
    (hx : x ∈ X) (hy : y ∈ Y) :
    (binaryCoordinateMap first X Y) ‘ ⟨x, y⟩ₖ = (if first then x else y) := by
  apply value_eq_of_kpair_mem (binaryCoordinateMap_mem first X Y)
  cases first <;>
    simp only [binaryCoordinateMap, Bool.false_eq_true, ite_false, ite_true,
      mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  · exact ⟨⟨⟨hx, hy⟩, hy⟩, trivial⟩
  · exact ⟨⟨⟨hx, hy⟩, hx⟩, trivial⟩

theorem binaryCoordinateMap_continuous (first : Bool) {S T : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsContinuousMap (binaryCoordinateMap first (Topology.space S) (Topology.space T))
      (binaryProductSpace S T) (if first then S else T) := by
  refine ⟨by simpa only [space_binaryProductSpace, apply_ite] using
    binaryCoordinateMap_mem first (Topology.space S) (Topology.space T), fun U hU ↦ ?_⟩
  apply mem_binaryProductSpace_of_local_rectangles hS hT
  · intro p hp
    simpa only [space_binaryProductSpace] using (mem_filterPreimage.mp hp).1
  · intro x hx y hy hxy
    have hv := (mem_filterPreimage.mp hxy).2
    rw [binaryCoordinateMap_value first hx hy] at hv
    cases first
    · simp only [Bool.false_eq_true, ite_false] at hU hv
      refine ⟨Topology.space S, hS.space_mem_topology, U, hU, hx, hv, fun p hp ↦ ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
      have hbT := hT.member_subset_space hU b hb
      refine mem_filterPreimage.mpr ⟨?_, ?_⟩
      · rw [space_binaryProductSpace]; exact kpair_mem_iff.mpr ⟨ha, hbT⟩
      · simpa only [binaryCoordinateMap_value false ha hbT, Bool.false_eq_true, ite_false] using hb
    · simp only [ite_true] at hU hv
      refine ⟨U, hU, Topology.space T, hT.space_mem_topology, hv, hy, fun p hp ↦ ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
      have haS := hS.member_subset_space hU a ha
      refine mem_filterPreimage.mpr ⟨?_, ?_⟩
      · rw [space_binaryProductSpace]; exact kpair_mem_iff.mpr ⟨haS, hb⟩
      · simpa only [binaryCoordinateMap_value true haS hb, ite_true] using ha

/-! ### Function-coded topological powers, coordinate bases, and compactness -/

/-- A constant family of canonical topological-space pairs. -/
noncomputable def constantTopologicalFamily (T I : V) : V :=
  I ×ˢ {Topology.mk (Topology.space T) (Topology.topology T)}

instance constantTopologicalFamily.definable :
    ℒₛₑₜ-function₂[V] constantTopologicalFamily := by
  unfold constantTopologicalFamily; zdef

theorem constantTopologicalFamily_mem_function (T I : V) :
    constantTopologicalFamily T I ∈
      ({Topology.mk (Topology.space T) (Topology.topology T)} : V) ^ I :=
  mem_function.intro (subset_refl _) fun _ hi ↦
    ExistsUnique.intro (Topology.mk (Topology.space T) (Topology.topology T))
      (kpair_mem_iff.mpr ⟨hi, mem_singleton_iff.mpr rfl⟩)
      fun _ hy ↦ mem_singleton_iff.mp (kpair_mem_iff.mp hy).2

@[simp] theorem constantTopologicalFamily_value {T I i : V} (hi : i ∈ I) :
    (constantTopologicalFamily T I) ‘ i =
      Topology.mk (Topology.space T) (Topology.topology T) :=
  value_eq_of_kpair_mem (constantTopologicalFamily_mem_function T I)
    (kpair_mem_iff.mpr ⟨hi, mem_singleton_iff.mpr rfl⟩)

theorem constantTopologicalFamily_isTopologicalFamily {T I : V}
    (hT : IsTopologicalSpace T) :
    IsTopologicalFamilyOn (constantTopologicalFamily T I) I := by
  have hf := constantTopologicalFamily_mem_function T I
  refine ⟨IsFunction.of_mem hf, domain_eq_of_mem_function hf, fun i hi ↦ ?_⟩
  rw [constantTopologicalFamily_value hi]
  refine ⟨by simp, ?_⟩
  simpa only [IsTopologicalSpace, Topology.space_mk, Topology.topology_mk] using hT

/-- Function-coded Cartesian powers, with the product topology. -/
noncomputable def topologicalPower (T I : V) : V :=
  productTopologicalSpace (constantTopologicalFamily T I) I

instance topologicalPower.definable : ℒₛₑₜ-function₂[V] topologicalPower := by
  unfold topologicalPower; zdef

theorem space_topologicalPower {T I : V} (hT : IsTopologicalSpace T) :
    Topology.space (topologicalPower T I) = Topology.space T ^ I := by
  let F := constantTopologicalFamily T I
  have hF : IsTopologicalFamilyOn F I := constantTopologicalFamily_isTopologicalFamily hT
  unfold topologicalPower
  rw [space_productTopologicalSpace]
  change productSpace F I = Topology.space T ^ I
  ext f
  constructor
  · intro hf
    obtain ⟨hf, hValues⟩ := mem_productSpace_iff.mp hf
    refine mem_function.intro (fun p hp ↦ ?_) (exists_unique_of_mem_function hf)
    obtain ⟨i, hi, y, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf p hp)
    have hy := hValues i hi
    have he : f ‘ i = y := value_eq_of_kpair_mem hf hp
    simpa only [F, constantTopologicalFamily_value hi, Topology.space_mk, he]
      using kpair_mem_iff.mpr ⟨hi, hy⟩
  · intro hf
    refine mem_productSpace_iff.mpr ⟨mem_function.intro (fun p hp ↦ ?_)
      (exists_unique_of_mem_function hf), fun i hi ↦ ?_⟩
    · obtain ⟨i, hi, y, hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf p hp)
      refine kpair_mem_iff.mpr ⟨hi, mem_indexedSpaceUnion_of_mem_space hF hi ?_⟩
      simpa only [F, constantTopologicalFamily_value hi, Topology.space_mk] using hy
    · have hy := range_subset_of_mem_function hf _ (value_mem_range hf hi)
      simpa only [F, constantTopologicalFamily_value hi, Topology.space_mk] using hy

theorem topologicalPower_isTopologicalSpace (T I : V) :
    IsTopologicalSpace (topologicalPower T I) :=
  productTopologicalSpace_isTopologicalSpace_unconditional _ _

/-- Products of members of a fixed coordinate family. -/
noncomputable def coordinateProductBasis (X I B : V) : V :=
  sep (℘ (X ^ I)) (fun U ↦ ∃ K ∈ B ^ I, U = coordinateSubsetProduct X I K) (by zdef)

@[simp] theorem mem_coordinateProductBasis {X I B U : V} :
    U ∈ coordinateProductBasis X I B ↔
      ∃ K ∈ B ^ I, U = coordinateSubsetProduct X I K := by
  simp only [coordinateProductBasis, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun ⟨K, hK, he⟩ ↦
    ⟨he ▸ coordinateSubsetProduct_subset X I K, K, hK, he⟩⟩

instance coordinateProductBasis.definable : ℒₛₑₜ-function₃[V] coordinateProductBasis := by
  have hd : ℒₛₑₜ-relation₄[V] (fun U X I B ↦ ∀ Z,
      Z ∈ U ↔ ∃ K ∈ B ^ I, Z = coordinateSubsetProduct X I K) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = coordinateProductBasis (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_coordinateProductBasis]

/-- Finite products of bases are bases, using only finite witness selection. -/
theorem IsBasisOn.coordinateProduct {X I B : V}
    (hB : IsBasisOn B X) (hI : IsFinite I) :
    IsBasisOn (coordinateProductBasis X I B) (X ^ I) := by
  refine ⟨fun U hU ↦ ?_, fun x hx ↦ ?_, fun U hU W hW x hx ↦ ?_⟩
  · obtain ⟨K, _, rfl⟩ := mem_coordinateProductBasis.mp hU
    exact mem_power_iff.mpr (coordinateSubsetProduct_subset X I K)
  · obtain ⟨K, hK, hValues⟩ := exists_function_on_finite_of_definableRelation hI
      (P := fun i U ↦ x ‘ i ∈ U) (by zdef) fun i hi ↦
        hB.2.1 _ (range_subset_of_mem_function hx _ (value_mem_range hx hi))
    exact ⟨coordinateSubsetProduct X I K,
      mem_coordinateProductBasis.mpr ⟨K, hK, rfl⟩,
      mem_coordinateSubsetProduct.mpr ⟨hx, hValues⟩⟩
  · obtain ⟨K, hK, rfl⟩ := mem_coordinateProductBasis.mp hU
    obtain ⟨L, hL, rfl⟩ := mem_coordinateProductBasis.mp hW
    obtain ⟨hxK, hxL⟩ := mem_inter_iff.mp hx
    obtain ⟨M, hM, hValues⟩ := exists_function_on_finite_of_definableRelation hI
      (P := fun i Z ↦ x ‘ i ∈ Z ∧ Z ⊆ (K ‘ i) ∩ (L ‘ i)) (by zdef) fun i hi ↦
        hB.2.2 _ (range_subset_of_mem_function hK _ (value_mem_range hK hi))
          _ (range_subset_of_mem_function hL _ (value_mem_range hL hi))
          _ (mem_inter_iff.mpr ⟨(mem_coordinateSubsetProduct.mp hxK).2 i hi,
            (mem_coordinateSubsetProduct.mp hxL).2 i hi⟩)
    refine ⟨coordinateSubsetProduct X I M,
      mem_coordinateProductBasis.mpr ⟨M, hM, rfl⟩,
      mem_coordinateSubsetProduct.mpr ⟨(mem_coordinateSubsetProduct.mp hxK).1,
        fun i hi ↦ (hValues i hi).1⟩, fun y hy ↦ ?_⟩
    obtain ⟨hySpace, hyValues⟩ := mem_coordinateSubsetProduct.mp hy
    exact mem_inter_iff.mpr
      ⟨mem_coordinateSubsetProduct.mpr ⟨hySpace, fun i hi ↦
          (mem_inter_iff.mp ((hValues i hi).2 _ (hyValues i hi))).1⟩,
        mem_coordinateSubsetProduct.mpr ⟨hySpace, fun i hi ↦
          (mem_inter_iff.mp ((hValues i hi).2 _ (hyValues i hi))).2⟩⟩

theorem coordinateProductBasis_cardLE_omega {X B n : V}
    (hB : B ≤# (ω : V)) (hn : n ∈ (ω : V)) :
    coordinateProductBasis X n B ≤# (ω : V) := by
  have hgDef : ℒₛₑₜ-function₁[V] (fun K ↦ coordinateSubsetProduct X n K) := by zdef
  have hgMap : ∀ K ∈ B ^ n, coordinateSubsetProduct X n K ∈ ℘ (X ^ n) :=
    fun K _ ↦ mem_power_iff.mpr (coordinateSubsetProduct_subset X n K)
  let g := graphOfDefinable (B ^ n) (℘ (X ^ n)) (fun K ↦ coordinateSubsetProduct X n K) hgDef
  have hg : g ∈ (℘ (X ^ n)) ^ (B ^ n) := graphOfDefinable_mem_function hgDef hgMap
  have he : range g = coordinateProductBasis X n B := by
    ext U
    constructor
    · intro hU
      obtain ⟨K, hKU⟩ := mem_range_iff.mp hU
      obtain ⟨hK, _, hEq⟩ := kpair_mem_graphOfDefinable_iff.mp hKU
      exact mem_coordinateProductBasis.mpr ⟨K, hK, hEq⟩
    · intro hU
      obtain ⟨K, hK, rfl⟩ := mem_coordinateProductBasis.mp hU
      exact mem_range_iff.mpr ⟨K, kpair_mem_graphOfDefinable_iff.mpr ⟨hK, hgMap K hK, rfl⟩⟩
  rw [← he]
  exact range_cardLE_omega_of_mem_function_of_cardLE_omega hg
    ((hB.function_base n).trans (omega_pow_nat_cardLE_omega hn))

/-- A scalar network which is a basis for some finer topology induces a network on every finite
native Cartesian power. -/
theorem topologicalPower_topology_subset_coordinateBasis {T I B : V}
    (hT : IsTopologicalSpace T) (hI : IsFinite I)
    (hB : IsBasisOn B (Topology.space T))
    (hRefine : ∀ U ∈ Topology.topology T, ∀ x ∈ U, ∃ Z ∈ B, x ∈ Z ∧ Z ⊆ U) :
    Topology.topology (topologicalPower T I) ⊆
      basisTopology (coordinateProductBasis (Topology.space T) I B)
        (Topology.space T ^ I) := by
  let F := constantTopologicalFamily T I
  let X := productSpace F I
  have hXEq : X = Topology.space T ^ I := by
    simpa only [topologicalPower, space_productTopologicalSpace, F, X] using
      space_topologicalPower (I := I) hT
  have hBasis := hB.coordinateProduct hI
  have hTop := hBasis.basisTopology_isTopologyOn
  have hSub : productSubbasis F I ⊆
      basisTopology (coordinateProductBasis (Topology.space T) I B) X := by
    intro W hW
    obtain ⟨hWX, hSide⟩ := mem_productSubbasis_or_carrier_iff.mp hW
    refine mem_basisTopology_iff.mpr ⟨hWX, fun x hxW ↦ ?_⟩
    have hx : x ∈ Topology.space T ^ I := hXEq ▸ hWX x hxW
    rcases hSide with rfl | ⟨i, hi, U, hU, hWEq⟩
    · obtain ⟨Z, hZ, hxZ⟩ := hBasis.2.1 x hx
      refine ⟨Z, hZ, hxZ, fun y hy ↦ ?_⟩
      have hyX : y ∈ Topology.space T ^ I := mem_power_iff.mp (hBasis.1 Z hZ) y hy
      exact show y ∈ X from hXEq.symm ▸ hyX
    · have hUT : U ∈ Topology.topology T := by
        simpa only [F, constantTopologicalFamily_value hi, Topology.topology_mk] using hU
      have hxiU : x ‘ i ∈ U := (mem_productCylinder_iff.mp (hWEq ▸ hxW)).2
      obtain ⟨K, hK, hValues⟩ := exists_function_on_finite_of_definableRelation hI
        (Y := B) (P := fun j Z ↦ x ‘ j ∈ Z ∧ (j = i → Z ⊆ U)) (by zdef) fun j hj ↦ by
          by_cases he : j = i
          · subst j
            obtain ⟨Z, hZ, hxZ, hZU⟩ := hRefine U hUT (x ‘ i) hxiU
            exact ⟨Z, hZ, hxZ, fun _ ↦ hZU⟩
          · obtain ⟨Z, hZ, hxZ⟩ := hB.2.1 _
              (range_subset_of_mem_function hx _ (value_mem_range hx hj))
            exact ⟨Z, hZ, hxZ, fun h ↦ (he h).elim⟩
      refine ⟨coordinateSubsetProduct (Topology.space T) I K,
        mem_coordinateProductBasis.mpr ⟨K, hK, rfl⟩,
        mem_coordinateSubsetProduct.mpr ⟨hx, fun j hj ↦ (hValues j hj).1⟩, fun y hy ↦ ?_⟩
      rw [hWEq]
      obtain ⟨hyFun, hyValues⟩ := mem_coordinateSubsetProduct.mp hy
      exact mem_productCylinder_iff.mpr
        ⟨(show y ∈ X from hXEq.symm ▸ hyFun), (hValues i hi).2 rfl _ (hyValues i hi)⟩
  have hTopX : IsTopologyOn
      (basisTopology (coordinateProductBasis (Topology.space T) I B) X) X := by
    simpa only [hXEq] using hTop
  have hResult := hTopX.subbasisTopology_subset_of_subset hSub
  simpa only [topologicalPower, topology_productTopologicalSpace, productTopology,
    F, X, hXEq] using hResult

/-- A countable basis/network yields a countable family decomposition by taking all its members
contained in the open set. -/
theorem mem_basisTopology_exists_countable_cover {B X U : V}
    (hB : B ≤# (ω : V)) (hU : U ∈ basisTopology B X) :
    ∃ H, H ⊆ B ∧ H ≤# (ω : V) ∧ ⋃ˢ H = U := by
  let H := sep B (fun Z ↦ Z ⊆ U) (by zdef)
  have hHB : H ⊆ B := sep_subset
  refine ⟨H, hHB, (cardLE_of_subset hHB).trans hB, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨Z, hZ, hxZ⟩ := mem_sUnion_iff.mp hx
    exact (mem_sep_iff.mp hZ).2 x hxZ
  · intro hx
    obtain ⟨Z, hZ, hxZ, hZU⟩ := (mem_basisTopology_iff.mp hU).2 x hx
    exact mem_sUnion_iff.mpr ⟨Z, mem_sep_iff.mpr ⟨hZ, hZU⟩, hxZ⟩

/-- The canonical map appending the second component to a finite tuple. -/
noncomputable def topologicalPowerAppendMap (T n : V) : V :=
  sep (((Topology.space T ^ n) ×ˢ Topology.space T) ×ˢ (Topology.space T ^ succ n))
    (fun q ↦ kpair.π₂ q = functionAppend (kpair.π₁ (kpair.π₁ q)) n (kpair.π₂ (kpair.π₁ q)))
    (by zdef)

instance topologicalPowerAppendMap.definable :
    ℒₛₑₜ-function₂[V] topologicalPowerAppendMap := by
  have hd : ℒₛₑₜ-relation₃[V] (fun g T n ↦ ∀ q,
      q ∈ g ↔ q ∈ ((Topology.space T ^ n) ×ˢ Topology.space T) ×ˢ
          (Topology.space T ^ succ n) ∧
        kpair.π₂ q = functionAppend (kpair.π₁ (kpair.π₁ q)) n (kpair.π₂ (kpair.π₁ q))) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = topologicalPowerAppendMap (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, topologicalPowerAppendMap, mem_sep_iff]

theorem topologicalPowerAppendMap_mem (T n : V) :
    topologicalPowerAppendMap T n ∈
      (Topology.space T ^ succ n) ^ ((Topology.space T ^ n) ×ˢ Topology.space T) := by
  apply mem_function.intro sep_subset
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
  refine ⟨functionAppend x n y, ?_, ?_⟩
  · simp only [mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨⟨⟨hx, hy⟩, functionAppend_mem_function hx hy⟩, trivial⟩
  · intro z hz
    simpa only [topologicalPowerAppendMap, mem_sep_iff,
      kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hz).2

theorem topologicalPowerAppendMap_value {T n x y : V}
    (hx : x ∈ Topology.space T ^ n) (hy : y ∈ Topology.space T) :
    (topologicalPowerAppendMap T n) ‘ ⟨x, y⟩ₖ = functionAppend x n y := by
  apply value_eq_of_kpair_mem (topologicalPowerAppendMap_mem T n)
  simp only [topologicalPowerAppendMap, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨⟨⟨hx, hy⟩, functionAppend_mem_function hx hy⟩, trivial⟩

/-- Appending a coordinate is continuous in the native function-coded product topology, uniformly
including the empty initial tuple. -/
theorem topologicalPowerAppendMap_continuous {T n : V} (hT : IsTopologicalSpace T) :
    IsContinuousMap (topologicalPowerAppendMap T n)
      (binaryProductSpace (topologicalPower T n) T) (topologicalPower T (succ n)) := by
  let F := constantTopologicalFamily T (succ n)
  let S := binaryProductSpace (topologicalPower T n) T
  have hS : IsTopologicalSpace S :=
    binaryProductSpace_isTopologicalSpace (topologicalPower_isTopologicalSpace T n) hT
  have hMap : topologicalPowerAppendMap T n ∈
      Topology.space (topologicalPower T (succ n)) ^ Topology.space S := by
    simpa only [S, space_binaryProductSpace, space_topologicalPower hT] using
      topologicalPowerAppendMap_mem T n
  apply isContinuousMap_of_subbasis (B := productSubbasis F (succ n)) hS hMap
  · simp only [topologicalPower, topology_productTopologicalSpace,
      space_productTopologicalSpace, F, productTopology]
  · intro A hA
    simpa only [topologicalPower, space_productTopologicalSpace, F] using
      mem_power_iff.mpr (mem_productSubbasis_or_carrier_iff.mp hA).1
  · intro A hA
    obtain ⟨_, hCarrier | ⟨i, hi, U, hU, rfl⟩⟩ := mem_productSubbasis_or_carrier_iff.mp hA
    · have he : filterPreimage (topologicalPowerAppendMap T n) (Topology.space S) A =
          Topology.space S := by
        ext p
        constructor
        · exact fun hp ↦ (mem_filterPreimage.mp hp).1
        · intro hp
          refine mem_filterPreimage.mpr ⟨hp, ?_⟩
          rw [hCarrier]
          have hv := range_subset_of_mem_function hMap _ (value_mem_range hMap hp)
          simpa only [topologicalPower, space_productTopologicalSpace, F] using hv
      rw [he]
      exact hS.space_mem_topology
    · have hUT : U ∈ Topology.topology T := by
        simpa only [F, constantTopologicalFamily_value hi, Topology.topology_mk] using hU
      rcases mem_succ_iff.mp hi with hiEq | hiOld
      · subst i
        have he : filterPreimage (topologicalPowerAppendMap T n) (Topology.space S)
            (productCylinder F (succ n) n U) =
          Topology.space (topologicalPower T n) ×ˢ U := by
          ext p
          constructor
          · intro hp
            obtain ⟨hpS, hpC⟩ := mem_filterPreimage.mp hp
            obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp
              (by simpa only [S, space_binaryProductSpace] using hpS)
            have hxFun : x ∈ Topology.space T ^ n := by
              simpa only [space_topologicalPower hT] using hx
            have hv := (mem_productCylinder_iff.mp hpC).2
            rw [topologicalPowerAppendMap_value hxFun hy,
              functionAppend_value_last hxFun hy] at hv
            exact kpair_mem_iff.mpr ⟨hx, hv⟩
          · intro hp
            obtain ⟨x, hx, y, hyU, rfl⟩ := mem_prod_iff.mp hp
            have hy := hT.member_subset_space hUT y hyU
            have hxFun : x ∈ Topology.space T ^ n := by
              simpa only [space_topologicalPower hT] using hx
            have hpS : ⟨x, y⟩ₖ ∈ Topology.space S := by
              simpa only [S, space_binaryProductSpace] using kpair_mem_iff.mpr ⟨hx, hy⟩
            refine mem_filterPreimage.mpr ⟨hpS, mem_productCylinder_iff.mpr ⟨?_, ?_⟩⟩
            · have hv := range_subset_of_mem_function hMap _ (value_mem_range hMap hpS)
              simpa only [topologicalPower, space_productTopologicalSpace, F] using hv
            · simpa only [topologicalPowerAppendMap_value hxFun hy,
                functionAppend_value_last hxFun hy] using hyU
        rw [he]
        have hPn := topologicalPower_isTopologicalSpace T n
        simpa only [S, topology_binaryProductSpace] using
          (binaryProductBasis_isBasis hPn hT).mem_basisTopology
            (rectangle_mem_binaryProductBasis hPn hT hPn.space_mem_topology hUT)
      · let G := constantTopologicalFamily T n
        let W := productCylinder G n i U
        have hG : IsTopologicalFamilyOn G n := constantTopologicalFamily_isTopologicalFamily hT
        have hW : W ∈ Topology.topology (topologicalPower T n) := by
          unfold topologicalPower
          rw [topology_productTopologicalSpace]
          change W ∈ subbasisTopology (productSubbasis G n) (productSpace G n)
          exact (productSubbasis_isSubbasis_unconditional G n).mem_subbasisTopology
            (hG.productCylinder_mem_subbasis hiOld
              (by simpa only [G, constantTopologicalFamily_value hiOld,
                Topology.topology_mk] using hUT))
        have he : filterPreimage (topologicalPowerAppendMap T n) (Topology.space S)
            (productCylinder F (succ n) i U) = W ×ˢ Topology.space T := by
          ext p
          constructor
          · intro hp
            obtain ⟨hpS, hpC⟩ := mem_filterPreimage.mp hp
            obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp
              (by simpa only [S, space_binaryProductSpace] using hpS)
            have hxFun : x ∈ Topology.space T ^ n := by
              simpa only [space_topologicalPower hT] using hx
            have hv := (mem_productCylinder_iff.mp hpC).2
            rw [topologicalPowerAppendMap_value hxFun hy,
              functionAppend_value_old hxFun hy hiOld] at hv
            refine kpair_mem_iff.mpr ⟨mem_productCylinder_iff.mpr ⟨?_, hv⟩, hy⟩
            simpa only [topologicalPower, space_productTopologicalSpace, G] using hx
          · intro hp
            obtain ⟨x, hxW, y, hy, rfl⟩ := mem_prod_iff.mp hp
            obtain ⟨hxG, hxi⟩ := mem_productCylinder_iff.mp hxW
            have hx : x ∈ Topology.space (topologicalPower T n) := by
              simpa only [topologicalPower, space_productTopologicalSpace, G] using hxG
            have hxFun : x ∈ Topology.space T ^ n := by
              simpa only [space_topologicalPower hT] using hx
            have hpS : ⟨x, y⟩ₖ ∈ Topology.space S := by
              simpa only [S, space_binaryProductSpace] using kpair_mem_iff.mpr ⟨hx, hy⟩
            refine mem_filterPreimage.mpr ⟨hpS, mem_productCylinder_iff.mpr ⟨?_, ?_⟩⟩
            · have hv := range_subset_of_mem_function hMap _ (value_mem_range hMap hpS)
              simpa only [topologicalPower, space_productTopologicalSpace, F] using hv
            · simpa only [topologicalPowerAppendMap_value hxFun hy,
                functionAppend_value_old hxFun hy hiOld] using hxi
        rw [he]
        have hPn := topologicalPower_isTopologicalSpace T n
        simpa only [S, topology_binaryProductSpace] using
          (binaryProductBasis_isBasis hPn hT).mem_basisTopology
            (rectangle_mem_binaryProductBasis hPn hT hW hT.space_mem_topology)

/-- A finite function-coded product of compact coordinate subsets is compact in the ambient
Cartesian-power topology. -/
theorem coordinateSubsetProduct_isCompactSubset {T n K : V}
    (hT : IsTopologicalSpace T) (hn : n ∈ (ω : V))
    (hK : K ∈ (℘ (Topology.space T)) ^ n)
    (hEach : ∀ i ∈ n, IsCompactSubset T (K ‘ i)) :
    IsCompactSubset (topologicalPower T n) (coordinateSubsetProduct (Topology.space T) n K) := by
  have hall : ∀ m ∈ (ω : V), ∀ L : V, L ∈ (℘ (Topology.space T)) ^ m →
      (∀ i ∈ m, IsCompactSubset T (L ‘ i)) →
      IsCompactSubset (topologicalPower T m)
        (coordinateSubsetProduct (Topology.space T) m L) := by
    apply naturalNumber_induction
      (P := fun m : V ↦ ∀ L : V, L ∈ (℘ (Topology.space T)) ^ m →
        (∀ i ∈ m, IsCompactSubset T (L ‘ i)) →
        IsCompactSubset (topologicalPower T m)
          (coordinateSubsetProduct (Topology.space T) m L)) (by zdef)
    · intro L _ _
      have hEmpty : (∅ : V) ∈ coordinateSubsetProduct (Topology.space T) (0 : V) L := by
        rw [coordinateSubsetProduct_zero]
        exact mem_singleton_iff.mpr rfl
      rw [coordinateSubsetProduct_zero]
      apply IsCompactSubset.singleton
      rw [space_topologicalPower hT]
      exact (mem_coordinateSubsetProduct.mp hEmpty).1
    · intro m _ ih L hL hEachL
      have hSub : m ⊆ succ m := fun _ hi ↦ mem_succ_iff.mpr (Or.inr hi)
      have hLr : L ↾ m ∈ (℘ (Topology.space T)) ^ m := coordinateSubsetFamily_restrict_mem hL hSub
      have hOld : IsCompactSubset (topologicalPower T m)
          (coordinateSubsetProduct (Topology.space T) m (L ↾ m)) :=
        ih (L ↾ m) hLr fun i hi ↦ by
          rw [restrict_value_eq_on_domain hL hLr hi]
          exact hEachL i (hSub i hi)
      have hLast : IsCompactSubset T (L ‘ m) := hEachL m (mem_succ_self m)
      have hBinary := IsCompactSubset.binaryProduct
        (topologicalPower_isTopologicalSpace T m) hT hOld hLast
      have hImage := (topologicalPowerAppendMap_continuous (n := m) hT).image_compact hBinary
      have hEq := coordinateSubsetProduct_append_image hL (topologicalPowerAppendMap_mem T m)
        fun _ hf _ hy ↦ topologicalPowerAppendMap_value hf hy
      rwa [hEq] at hImage
  exact hall n hn K hK hEach

end FFL.FirstOrder.SetTheory
