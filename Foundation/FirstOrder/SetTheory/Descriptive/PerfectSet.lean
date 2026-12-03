module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Descriptive.Continuous
public import Foundation.FirstOrder.SetTheory.Descriptive.Category
public import Foundation.FirstOrder.SetTheory.Descriptive.Polish
public import Foundation.FirstOrder.SetTheory.Descriptive.Analytic
public import Foundation.FirstOrder.SetTheory.Topology.Compact

/-!
# Perfect-Set and Baire-Property Theorems for Analytic Sets

This file proves the classical regularity theorems for continuous images of Baire space
(hence all analytic sets in Polish spaces) in `ZF + CC`:

- one-step countable-image condensation kernels (`countableImageKernel`,
  `exists_uncountable_image_kernel`);
- choice-free binary prefix schemes and Cantor-space compactness (`cantorPrefixNeighborhood`,
  `cantorSpace_isCompact`, `cantorSpace_isPerfect`);
- the **perfect-set theorem** for continuous Baire images in arbitrary Hausdorff spaces
  (`IsContinuousMap.exists_perfect_cantorSubset`,
  `exists_perfectSubset_of_uncountable_baireImage`);
- Baire-scheme dropouts and the **Baire-property theorem** for analytic sets via Suslin
  envelopes (`hasBaireProperty_suslin_of_meager_dropouts`,
  `IsContinuousMap.range_hasBaireProperty`,
  `IsSecondCountable.hasBaireProperty_of_baireImage`).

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

/-! ### Countable-image condensation kernels -/

/-- Basis neighborhoods with countable image under the supplied map. -/
noncomputable def countableImageBasis (_T B f : V) : V :=
  sep B (fun U ↦ image f U ≤# (ω : V)) (by zdef)

@[simp] theorem mem_countableImageBasis {T B f U : V} :
    U ∈ countableImageBasis T B f ↔ U ∈ B ∧ image f U ≤# (ω : V) := mem_sep_iff

instance countableImageBasis.definable : ℒₛₑₜ-function₃[V] countableImageBasis := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H T B f ↦
      ∀ U, U ∈ H ↔ U ∈ B ∧ image f U ≤# (ω : V)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = countableImageBasis (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_countableImageBasis]

/-- Delete all basis neighborhoods with countable image in one step. -/
noncomputable def countableImageKernel (T B f : V) : V :=
  Topology.space T \ ⋃ˢ countableImageBasis T B f

instance countableImageKernel.definable : ℒₛₑₜ-function₃[V] countableImageKernel := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K T B f ↦ ∀ x,
      x ∈ K ↔ x ∈ Topology.space T ∧ x ∉ ⋃ˢ countableImageBasis T B f) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = countableImageKernel (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, countableImageKernel, mem_sdiff_iff]

theorem countableImageKernel_subset_space (T B f : V) :
    countableImageKernel T B f ⊆ Topology.space T := fun _ hx ↦ (mem_sdiff_iff.mp hx).1

theorem countableImageKernel_isClosed {T B f : V}
    (hT : IsTopologicalSpace T) (hBasis : IsBasisFor T B) :
    IsClosed T (countableImageKernel T B f) := by
  apply hT.sdiff_isClosed
  apply hT.sUnion_mem
  exact fun U hU ↦ hBasis.mem_topology (mem_countableImageBasis.mp hU).1

private theorem union_countable (hCC : HasCountableChoice V) {A C : V}
    (hA : A ≤# (ω : V)) (hC : C ≤# (ω : V)) : A ∪ C ≤# (ω : V) := by
  have hPair : ({A} ∪ {C} : V) ≤# (ω : V) :=
    ((IsFinite.singleton A).union (IsFinite.singleton C)).cardLE_of_omega_subset (subset_refl _)
  have hAll : ∀ D ∈ ({A} ∪ {C} : V), D ≤# (ω : V) := fun D hD ↦ by
    rcases mem_union_iff.mp hD with hD | hD
    · exact (mem_singleton_iff.mp hD).symm ▸ hA
    · exact (mem_singleton_iff.mp hD).symm ▸ hC
  have hUnion : ⋃ˢ ({A} ∪ {C} : V) = A ∪ C := by
    ext x
    simp only [mem_sUnion_iff, mem_union_iff, mem_singleton_iff]
    constructor
    · rintro ⟨D, rfl | rfl, hx⟩ <;> tauto
    · rintro (hx | hx)
      · exact ⟨A, Or.inl rfl, hx⟩
      · exact ⟨C, Or.inr rfl, hx⟩
  exact hUnion ▸ hCC.sUnion_countable hPair hAll

/-- The deleted open part has countable image under `CC`. -/
theorem countableImageKernel_discarded_image_countable {T B f Y : V}
    (hCC : HasCountableChoice V) (hCount : B ≤# (ω : V))
    (hf : f ∈ Y ^ (Topology.space T)) :
    image f (⋃ˢ countableImageBasis T B f) ≤# (ω : V) := by
  let H := countableImageBasis T B f
  have hHCount : H ≤# (ω : V) :=
    (cardLE_of_subset (show H ⊆ B from sep_subset)).trans hCount
  have hdDef : ℒₛₑₜ-function₁[V] (fun U ↦ image f U) := by zdef
  have hdMap : ∀ U ∈ H, image f U ∈ ℘ Y :=
    fun _ _ ↦ mem_power_iff.mpr (image_subset_of_mem_function hf)
  let d := graphOfDefinable H (℘ Y) (fun U ↦ image f U) hdDef
  have hd : d ∈ (℘ Y) ^ H := graphOfDefinable_mem_function hdDef hdMap
  have hVal (U : V) (hU : U ∈ H) : d ‘ U = image f U := value_graphOfDefinable hdDef hdMap hU
  have hUnionCount : ⋃ˢ range d ≤# (ω : V) := by
    apply hCC.sUnion_countable (range_cardLE_omega_of_mem_function_of_cardLE_omega hd hHCount)
    intro C hC
    obtain ⟨U, hUC⟩ := mem_range_iff.mp hC
    have hU := (mem_of_mem_functions hd hUC).1
    rw [← value_eq_of_kpair_mem hd hUC, hVal U hU]
    exact (mem_countableImageBasis.mp hU).2
  apply (cardLE_of_subset (show image f (⋃ˢ H) ⊆ ⋃ˢ range d from fun y hy ↦ by
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hx
    exact mem_sUnion_iff.mpr ⟨d ‘ U, value_mem_range hd hU,
      (hVal U hU).symm ▸ mem_image_iff.mpr ⟨x, hxU, hxy⟩⟩)).trans hUnionCount

/-- Every nonempty relatively open portion of the one-step kernel has uncountable image. -/
theorem countableImageKernel_open_image_uncountable {T B f Y U : V}
    (_hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V))
    (hf : f ∈ Y ^ (Topology.space T)) (hU : U ∈ Topology.topology T)
    (hNe : IsNonempty (countableImageKernel T B f ∩ U)) :
    ¬ image f (countableImageKernel T B f ∩ U) ≤# (ω : V) := by
  classical
  intro hSmall
  obtain ⟨x, hx⟩ := hNe
  obtain ⟨hxK, hxU⟩ := mem_inter_iff.mp hx
  obtain ⟨W, hWB, hxW, hWU⟩ := hBasis.exists_subset_of_open hU hxU
  have hRemoved := countableImageKernel_discarded_image_countable hCC hCount hf
  have hCover : image f W ⊆ image f (countableImageKernel T B f ∩ U) ∪
      image f (⋃ˢ countableImageBasis T B f) := fun y hy ↦ by
    obtain ⟨z, hzW, hzy⟩ := mem_image_iff.mp hy
    by_cases hzK : z ∈ countableImageKernel T B f
    · exact mem_union_iff.mpr (Or.inl (mem_image_iff.mpr
        ⟨z, mem_inter_iff.mpr ⟨hzK, hWU z hzW⟩, hzy⟩))
    · have hzS := (mem_of_mem_functions hf hzy).1
      have hzN : z ∈ ⋃ˢ countableImageBasis T B f := by
        by_contra hzNot
        exact hzK (mem_sdiff_iff.mpr ⟨hzS, hzNot⟩)
      exact mem_union_iff.mpr (Or.inr (mem_image_iff.mpr ⟨z, hzN, hzy⟩))
  have hWSmall := (cardLE_of_subset hCover).trans (union_countable hCC hSmall hRemoved)
  exact (mem_sdiff_iff.mp hxK).2 (mem_sUnion_iff.mpr
    ⟨W, mem_countableImageBasis.mpr ⟨hWB, hWSmall⟩, hxW⟩)

/-- An uncountable total image stays uncountable on the closed kernel. -/
theorem countableImageKernel_image_uncountable {T B f Y : V}
    (hCC : HasCountableChoice V) (hCount : B ≤# (ω : V))
    (hf : f ∈ Y ^ (Topology.space T)) (hUncount : ¬ range f ≤# (ω : V)) :
    ¬ image f (countableImageKernel T B f) ≤# (ω : V) := by
  classical
  intro hSmall
  apply hUncount
  have hRemoved := countableImageKernel_discarded_image_countable hCC hCount hf
  apply (cardLE_of_subset (show range f ⊆ image f (countableImageKernel T B f) ∪
    image f (⋃ˢ countableImageBasis T B f) from fun y hy ↦ by
      obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
      by_cases hxK : x ∈ countableImageKernel T B f
      · exact mem_union_iff.mpr (Or.inl (mem_image_iff.mpr ⟨x, hxK, hxy⟩))
      · have hxS := (mem_of_mem_functions hf hxy).1
        have hxN : x ∈ ⋃ˢ countableImageBasis T B f := by
          by_contra hxNot
          exact hxK (mem_sdiff_iff.mpr ⟨hxS, hxNot⟩)
        exact mem_union_iff.mpr (Or.inr (mem_image_iff.mpr ⟨x, hxN, hxy⟩)))).trans
    (union_countable hCC hSmall hRemoved)

/-- A second-countable source has a closed image-condensation kernel. -/
theorem exists_uncountable_image_kernel {T B f Y : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V))
    (hf : f ∈ Y ^ (Topology.space T)) (hUncount : ¬ range f ≤# (ω : V)) :
    ∃ K, IsClosed T K ∧ ¬ image f K ≤# (ω : V) ∧
      ∀ U ∈ Topology.topology T, IsNonempty (K ∩ U) → ¬ image f (K ∩ U) ≤# (ω : V) :=
  ⟨countableImageKernel T B f, countableImageKernel_isClosed hT hBasis,
    countableImageKernel_image_uncountable hCC hCount hf hUncount,
    fun _ hU hNe ↦ countableImageKernel_open_image_uncountable hT hCC hBasis hCount hf hU hNe⟩

/-! ### Binary splitting of Baire kernel cells -/

/-- The part of a closed kernel in one finite Baire cylinder. -/
noncomputable def baireKernelCell (K p : V) : V :=
  K ∩ bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p)

instance baireKernelCell.definable : ℒₛₑₜ-function₂[V] baireKernelCell := by
  unfold baireKernelCell; zdef

/-- Finite cylinders meeting the kernel. -/
noncomputable def baireKernelPrefixes (K : V) : V :=
  sep (denseSequencePrefixParameters : V) (fun p ↦ IsNonempty (baireKernelCell K p)) (by zdef)

@[simp] theorem mem_baireKernelPrefixes {K p : V} :
    p ∈ baireKernelPrefixes K ↔ p ∈ (denseSequencePrefixParameters : V) ∧
      IsNonempty (baireKernelCell K p) := mem_sep_iff

instance baireKernelPrefixes.definable : ℒₛₑₜ-function₁[V] baireKernelPrefixes := by
  have hd : ℒₛₑₜ-relation[V] (fun D K ↦ ∀ p,
      p ∈ D ↔ p ∈ (denseSequencePrefixParameters : V) ∧
        IsNonempty (baireKernelCell K p)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = baireKernelPrefixes (v 1) ↔ _
  simp only [mem_ext_iff, mem_baireKernelPrefixes]

/-- Strict extension of length-tagged prefixes. -/
def IsStrictBairePrefixExtension (p q : V) : Prop :=
  kpair.π₁ p ∈ kpair.π₁ q ∧ kpair.π₂ p ⊆ kpair.π₂ q

instance IsStrictBairePrefixExtension.definable :
    ℒₛₑₜ-relation[V] IsStrictBairePrefixExtension := by
  unfold IsStrictBairePrefixExtension; zdef

/-- Prefix neighborhoods can be required to have any prescribed minimum length. -/
theorem bairePrefixNeighborhood_refines_open_long {c O N : V}
    (hO : O ∈ Topology.topology (baireSpace : V)) (hcO : c ∈ O)
    (hN : N ∈ (ω : V)) :
    ∃ n ∈ (ω : V), N ⊆ n ∧ bairePrefixNeighborhood c n ⊆ O := by
  obtain ⟨n, hn, hSub⟩ := bairePrefixNeighborhood_refines_open hO hcO
  have : IsOrdinal n := IsOrdinal.nat hn
  have : IsOrdinal N := IsOrdinal.nat hN
  rcases IsOrdinal.mem_trichotomy n N with hlt | heq | hgt
  · exact ⟨N, hN, subset_refl _, subset_trans
      (bairePrefixNeighborhood_antitone ((IsOrdinal.nat hN).transitive _ hlt)) hSub⟩
  · exact ⟨n, hn, heq ▸ subset_refl n, hSub⟩
  · exact ⟨n, hn, (IsOrdinal.nat hn).transitive _ hgt, hSub⟩

/-- A longer initial segment of a member of a cylinder extends its label. -/
theorem strictBairePrefixExtension_of_mem {p c n : V}
    (hp : p ∈ (denseSequencePrefixParameters : V))
    (hc : c ∈ bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p))
    (hnat : n ∈ (ω : V)) (hn : kpair.π₁ p ∈ n) :
    IsStrictBairePrefixExtension p ⟨n, c ↾ n⟩ₖ := by
  obtain ⟨hcFun, hAgree⟩ := mem_bairePrefixNeighborhood.mp hc
  have hpFun := (mem_denseSequencePrefixParameters_iff.mp hp).2
  have hplen : kpair.π₁ p ∈ (ω : V) := by
    obtain ⟨m, hm, v, _, he⟩ := mem_prod_iff.mp (mem_denseSequencePrefixParameters_iff.mp hp).1
    simpa only [he, kpair.π₁_kpair] using hm
  refine ⟨by simpa only [kpair.π₁_kpair] using hn, ?_⟩
  simp only [kpair.π₂_kpair]
  intro z hz
  obtain ⟨i, hi, y, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hpFun z hz)
  have hEq : c ‘ i = y := (hAgree i hi).trans (value_eq_of_kpair_mem hpFun hz)
  have hci : ⟨i, y⟩ₖ ∈ c := by
    obtain ⟨v, _, hiv⟩ := exists_of_mem_function hcFun i (IsOrdinal.ω.transitive _ hplen i hi)
    exact (value_eq_of_kpair_mem hcFun hiv).symm.trans hEq ▸ hiv
  have hnOrd : IsOrdinal n := IsOrdinal.nat hnat
  exact kpair_mem_restrict_iff.mpr ⟨hci, hnOrd.transitive _ hn i hi⟩

/-- An uncountable internal set contains two distinct points. -/
theorem exists_two_of_not_cardLE_omega {A : V} (hA : ¬ A ≤# (ω : V)) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y := by
  classical
  have hNe : IsNonempty A := by
    by_contra h
    apply hA
    have hEmpty : A = ∅ := subset_antisymm (fun x hx ↦ (h ⟨x, hx⟩).elim) (empty_subset _)
    rw [hEmpty]
    exact cardLE_empty _
  obtain ⟨x, hx⟩ := hNe
  by_contra h
  apply hA
  have hSub : A ⊆ ({x} : V) := fun y hy ↦ by
    by_contra hyn
    exact h ⟨x, hx, y, hy, fun he ↦ hyn (mem_singleton_iff.mpr he.symm)⟩
  exact (cardLE_of_subset hSub).trans
    ((IsFinite.singleton x).cardLE_of_omega_subset (subset_refl _))

/-- An uncountable cylinder image admits two longer kernel cylinders with disjoint images. -/
theorem exists_baireKernel_split {f T K p : V}
    (hf : IsContinuousMap f (baireSpace : V) T) (hHaus : IsHausdorff T)
    (hp : p ∈ baireKernelPrefixes K)
    (hUncount : ¬ image f (baireKernelCell K p) ≤# (ω : V)) :
    ∃ q ∈ baireKernelPrefixes K, ∃ r ∈ baireKernelPrefixes K,
      IsStrictBairePrefixExtension p q ∧ IsStrictBairePrefixExtension p r ∧
      image f (baireKernelCell K q) ∩ image f (baireKernelCell K r) = ∅ := by
  obtain ⟨hp, _⟩ := mem_baireKernelPrefixes.mp hp
  have hlen : kpair.π₁ p ∈ (ω : V) := by
    obtain ⟨n, hn, _, _, he⟩ := mem_prod_iff.mp (mem_denseSequencePrefixParameters_iff.mp hp).1
    simpa only [he, kpair.π₁_kpair] using hn
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_two_of_not_cardLE_omega hUncount
  obtain ⟨a, ha, hax⟩ := mem_image_iff.mp hx
  obtain ⟨b, hb, hby⟩ := mem_image_iff.mp hy
  have hxT := (mem_of_mem_functions hf.1 hax).2
  have hyT := (mem_of_mem_functions hf.1 hby).2
  obtain ⟨U, hU, hxU, W, hW, hyW, hUW⟩ := hHaus x hxT y hyT hxy
  obtain ⟨haK, haP⟩ := mem_inter_iff.mp ha
  obtain ⟨hbK, hbP⟩ := mem_inter_iff.mp hb
  have haB := (mem_bairePrefixNeighborhood.mp haP).1
  have hbB := (mem_bairePrefixNeighborhood.mp hbP).1
  have haPre : a ∈ filterPreimage f (Topology.space (baireSpace : V)) U :=
    mem_filterPreimage.mpr ⟨by rwa [space_baireSpace],
      (value_eq_of_kpair_mem hf.1 hax).symm ▸ hxU⟩
  have hbPre : b ∈ filterPreimage f (Topology.space (baireSpace : V)) W :=
    mem_filterPreimage.mpr ⟨by rwa [space_baireSpace],
      (value_eq_of_kpair_mem hf.1 hby).symm ▸ hyW⟩
  obtain ⟨n, hn, hBoundN, hN⟩ := bairePrefixNeighborhood_refines_open_long
    (hf.2 U hU) haPre (ω_succ_closed hlen)
  obtain ⟨m, hm, hBoundM, hM⟩ := bairePrefixNeighborhood_refines_open_long
    (hf.2 W hW) hbPre (ω_succ_closed hlen)
  let q : V := ⟨n, a ↾ n⟩ₖ
  let r : V := ⟨m, b ↾ m⟩ₖ
  have hq : q ∈ (denseSequencePrefixParameters : V) :=
    kpair_mem_denseSequencePrefixParameters_iff.mpr
      ⟨hn, restrict_mem_function_of_subset haB (IsOrdinal.ω.transitive _ hn)⟩
  have hr : r ∈ (denseSequencePrefixParameters : V) :=
    kpair_mem_denseSequencePrefixParameters_iff.mpr
      ⟨hm, restrict_mem_function_of_subset hbB (IsOrdinal.ω.transitive _ hm)⟩
  have hCq : baireKernelCell K q = K ∩ bairePrefixNeighborhood a n := by
    simp only [baireKernelCell, q, kpair.π₁_kpair, kpair.π₂_kpair,
      bairePrefixNeighborhood_restricted_parameter haB hn]
  have hCr : baireKernelCell K r = K ∩ bairePrefixNeighborhood b m := by
    simp only [baireKernelCell, r, kpair.π₁_kpair, kpair.π₂_kpair,
      bairePrefixNeighborhood_restricted_parameter hbB hm]
  refine ⟨q, mem_baireKernelPrefixes.mpr ⟨hq, ?_⟩,
    r, mem_baireKernelPrefixes.mpr ⟨hr, ?_⟩,
    strictBairePrefixExtension_of_mem hp haP hn (hBoundN _ (mem_succ_self _)),
    strictBairePrefixExtension_of_mem hp hbP hm (hBoundM _ (mem_succ_self _)), ?_⟩
  · rw [hCq]
    exact ⟨a, mem_inter_iff.mpr ⟨haK, mem_bairePrefixNeighborhood.mpr ⟨haB, fun _ _ ↦ rfl⟩⟩⟩
  · rw [hCr]
    exact ⟨b, mem_inter_iff.mpr ⟨hbK, mem_bairePrefixNeighborhood.mpr ⟨hbB, fun _ _ ↦ rfl⟩⟩⟩
  · apply subset_empty_iff_eq_empty.mp
    intro z hz
    obtain ⟨hzL, hzR⟩ := mem_inter_iff.mp hz
    obtain ⟨u, hu, huz⟩ := mem_image_iff.mp hzL
    obtain ⟨v, hv, hvz⟩ := mem_image_iff.mp hzR
    rw [hCq] at hu
    rw [hCr] at hv
    have hzU := (mem_filterPreimage.mp (hN u (mem_inter_iff.mp hu).2)).2
    have hzW := (mem_filterPreimage.mp (hM v (mem_inter_iff.mp hv).2)).2
    rw [value_eq_of_kpair_mem hf.1 huz] at hzU
    rw [value_eq_of_kpair_mem hf.1 hvz] at hzW
    have hzBoth : z ∈ U ∩ W := mem_inter_iff.mpr ⟨hzU, hzW⟩
    exact hUW ▸ hzBoth

/-- All binary splittings can be selected deterministically by least countable codes. -/
theorem exists_baireKernel_splitSelector {f T K : V}
    (hf : IsContinuousMap f (baireSpace : V) T) (hHaus : IsHausdorff T)
    (hThick : ∀ p ∈ baireKernelPrefixes K, ¬ image f (baireKernelCell K p) ≤# (ω : V)) :
    ∃ s ∈ ((baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K)) ^ (baireKernelPrefixes K),
      ∀ p ∈ baireKernelPrefixes K,
        IsStrictBairePrefixExtension p (kpair.π₁ (s ‘ p)) ∧
        IsStrictBairePrefixExtension p (kpair.π₂ (s ‘ p)) ∧
        image f (baireKernelCell K (kpair.π₁ (s ‘ p))) ∩
          image f (baireKernelCell K (kpair.π₂ (s ‘ p))) = ∅ := by
  have hCount : baireKernelPrefixes K ≤# (ω : V) :=
    (cardLE_of_subset (sep_subset : baireKernelPrefixes K ⊆ _)).trans
      denseSequencePrefixParameters_cardLE_omega
  obtain ⟨e, he, hei⟩ := prod_cardLE_omega hCount hCount
  let R : V → V → Prop := fun p q ↦
    IsStrictBairePrefixExtension p (kpair.π₁ q) ∧
    IsStrictBairePrefixExtension p (kpair.π₂ q) ∧
    image f (baireKernelCell K (kpair.π₁ q)) ∩ image f (baireKernelCell K (kpair.π₂ q)) = ∅
  have hR : ℒₛₑₜ-relation[V] R := by unfold R; zdef
  apply exists_leastCodeSelector he hei hR
  intro p hp
  obtain ⟨q, hq, r, hr, hExtQ, hExtR, hDisj⟩ :=
    exists_baireKernel_split hf hHaus hp (hThick p hp)
  exact ⟨⟨q, r⟩ₖ, kpair_mem_iff.mpr ⟨hq, hr⟩, by
    simpa only [R, kpair.π₁_kpair, kpair.π₂_kpair] using ⟨hExtQ, hExtR, hDisj⟩⟩

/-! ### Increasing Baire prefixes and closedness criterion -/

/-- Extending a finite prefix is exactly enough to lie in its cylinder. -/
theorem mem_bairePrefixNeighborhood_of_prefix_subset {p c : V}
    (hp : p ∈ (denseSequencePrefixParameters : V))
    (hc : c ∈ (ω : V) ^ (ω : V)) (hSub : kpair.π₂ p ⊆ c) :
    c ∈ bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p) := by
  have hPrefix := (mem_denseSequencePrefixParameters_iff.mp hp).2
  refine mem_bairePrefixNeighborhood.mpr ⟨hc, fun i hi ↦ ?_⟩
  obtain ⟨y, _, hiy⟩ := exists_of_mem_function hPrefix i hi
  exact (value_eq_of_kpair_mem hc (hSub _ hiy)).trans (value_eq_of_kpair_mem hPrefix hiy).symm

/-- Increasing finite prefixes of unbounded lengths have a unique Baire extension. -/
theorem exists_bairePoint_of_increasing_prefixes {b : V}
    (hb : b ∈ (denseSequencePrefixParameters : V) ^ (ω : V))
    (hStep : ∀ n ∈ (ω : V), kpair.π₂ (b ‘ n) ⊆ kpair.π₂ (b ‘ (succ n)))
    (hLong : ∀ n ∈ (ω : V), n ⊆ kpair.π₁ (b ‘ n)) :
    ∃ c ∈ (ω : V) ^ (ω : V),
      (∀ n ∈ (ω : V), kpair.π₂ (b ‘ n) ⊆ c) ∧
      ∀ d ∈ (ω : V) ^ (ω : V), (∀ n ∈ (ω : V), kpair.π₂ (b ‘ n) ⊆ d) → d = c := by
  have hParam (n : V) (hn : n ∈ (ω : V)) : b ‘ n ∈ (denseSequencePrefixParameters : V) :=
    range_subset_of_mem_function hb _ (value_mem_range hb hn)
  have hPrefix (n : V) (hn : n ∈ (ω : V)) :
      kpair.π₂ (b ‘ n) ∈ (ω : V) ^ (kpair.π₁ (b ‘ n)) :=
    (mem_denseSequencePrefixParameters_iff.mp (hParam n hn)).2
  have hLength (n : V) (hn : n ∈ (ω : V)) : kpair.π₁ (b ‘ n) ∈ (ω : V) := by
    obtain ⟨i, hi, _, _, he⟩ := mem_prod_iff.mp
      (mem_denseSequencePrefixParameters_iff.mp (hParam n hn)).1
    simpa only [he, kpair.π₁_kpair] using hi
  have hMono : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), m ⊆ n →
      kpair.π₂ (b ‘ m) ⊆ kpair.π₂ (b ‘ n) := by
    apply naturalNumber_induction (P := fun n ↦ ∀ m ∈ (ω : V), m ⊆ n →
      kpair.π₂ (b ‘ m) ⊆ kpair.π₂ (b ‘ n)) (by zdef)
    · intro m _ hm
      have he : m = 0 := subset_antisymm hm (empty_subset m)
      rw [he]
    · intro n hn ih m hm hmn
      have : IsOrdinal m := IsOrdinal.nat hm
      have : IsOrdinal n := IsOrdinal.nat hn
      rcases IsOrdinal.mem_trichotomy m n with hlt | he | hgt
      · exact subset_trans (ih m hm ((IsOrdinal.nat hn).transitive _ hlt)) (hStep n hn)
      · exact he ▸ hStep n hn
      · have he : m = succ n := subset_antisymm hmn (Ordinal.subset_succ_iff.mpr hgt)
        rw [he]
  have hMonoValue (n : V) (hn : n ∈ (ω : V)) (m : V) (hm : m ∈ (ω : V))
      (hnm : n ⊆ m) (i : V) (hi : i ∈ kpair.π₁ (b ‘ n)) :
      (kpair.π₂ (b ‘ n)) ‘ i = (kpair.π₂ (b ‘ m)) ‘ i := by
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function (hPrefix n hn) i hi
    exact (value_eq_of_kpair_mem (hPrefix n hn) hiy).trans
      (value_eq_of_kpair_mem (hPrefix m hm) (hMono m hm n hn hnm _ hiy)).symm
  have hcDef : ℒₛₑₜ-function₁[V] (fun i ↦ (kpair.π₂ (b ‘ (succ i))) ‘ i) := by zdef
  have hcMap : ∀ i ∈ (ω : V), (kpair.π₂ (b ‘ (succ i))) ‘ i ∈ (ω : V) := fun i hi ↦
    range_subset_of_mem_function (hPrefix _ (ω_succ_closed hi)) _
      (value_mem_range (hPrefix _ (ω_succ_closed hi))
        (hLong _ (ω_succ_closed hi) _ (mem_succ_self i)))
  let c := graphOfDefinable (ω : V) (ω : V) (fun i ↦ (kpair.π₂ (b ‘ (succ i))) ‘ i) hcDef
  have hc : c ∈ (ω : V) ^ (ω : V) := graphOfDefinable_mem_function hcDef hcMap
  have hExt : ∀ n ∈ (ω : V), kpair.π₂ (b ‘ n) ⊆ c := fun n hn q hq ↦ by
    obtain ⟨i, hi, k, hk, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function (hPrefix n hn) _ hq)
    have hiω := IsOrdinal.ω.transitive _ (hLength n hn) _ hi
    have hsi := ω_succ_closed hiω
    have hiStage := hLong (succ i) hsi i (mem_succ_self i)
    have hEq : (kpair.π₂ (b ‘ n)) ‘ i = (kpair.π₂ (b ‘ (succ i))) ‘ i := by
      have : IsOrdinal n := IsOrdinal.nat hn
      have : IsOrdinal (succ i) := IsOrdinal.nat hsi
      rcases IsOrdinal.mem_trichotomy n (succ i) with hlt | he | hgt
      · exact hMonoValue n hn (succ i) hsi ((IsOrdinal.nat hsi).transitive _ hlt) i hi
      · rw [he]
      · exact (hMonoValue (succ i) hsi n hn ((IsOrdinal.nat hn).transitive _ hgt) i hiStage).symm
    exact kpair_mem_graphOfDefinable_iff.mpr
      ⟨hiω, hk, (value_eq_of_kpair_mem (hPrefix n hn) hq).symm.trans hEq⟩
  refine ⟨c, hc, hExt, fun d hd hD ↦ ?_⟩
  apply function_ext hd hc
  intro i hi y _ hiy
  have hsi := ω_succ_closed hi
  obtain ⟨z, _, hiz⟩ := exists_of_mem_function (hPrefix (succ i) hsi) i
    (hLong (succ i) hsi i (mem_succ_self i))
  have hzy : z = y := (value_eq_of_kpair_mem hd (hD _ hsi _ hiz)).symm.trans
    (value_eq_of_kpair_mem hd hiy)
  exact hzy ▸ hExt _ hsi _ hiz

/-- A common extension of long enough prefixes lies in a closed Baire set whenever
every corresponding cylinder meets that set. -/
theorem IsClosed.mem_of_bairePrefix_meets {K b c : V}
    (hK : IsClosed (baireSpace : V) K)
    (hb : b ∈ (denseSequencePrefixParameters : V) ^ (ω : V))
    (hLong : ∀ n ∈ (ω : V), n ⊆ kpair.π₁ (b ‘ n))
    (hc : c ∈ (ω : V) ^ (ω : V))
    (hExt : ∀ n ∈ (ω : V), kpair.π₂ (b ‘ n) ⊆ c)
    (hMeet : ∀ n ∈ (ω : V), IsNonempty
      (K ∩ bairePrefixNeighborhood (kpair.π₂ (b ‘ n)) (kpair.π₁ (b ‘ n)))) : c ∈ K := by
  classical
  by_contra hcNotK
  have hcS : c ∈ Topology.space (baireSpace : V) := by rwa [space_baireSpace]
  obtain ⟨n, hn, hRefine⟩ := bairePrefixNeighborhood_refines_open hK.2
    (mem_sdiff_iff.mpr ⟨hcS, hcNotK⟩)
  obtain ⟨y, hy⟩ := hMeet n hn
  obtain ⟨hyK, hyCyl⟩ := mem_inter_iff.mp hy
  have hParam := range_subset_of_mem_function hb _ (value_mem_range hb hn)
  have hcCyl := mem_bairePrefixNeighborhood_of_prefix_subset hParam hc (hExt n hn)
  have hyPrefix : y ∈ bairePrefixNeighborhood c n := by
    obtain ⟨hyFun, hyValues⟩ := mem_bairePrefixNeighborhood.mp hyCyl
    refine mem_bairePrefixNeighborhood.mpr ⟨hyFun, fun i hi ↦ ?_⟩
    exact (hyValues i (hLong n hn i hi)).trans
      ((mem_bairePrefixNeighborhood.mp hcCyl).2 i (hLong n hn i hi)).symm
  exact (mem_sdiff_iff.mp (hRefine y hyPrefix)).2 hyK

/-- A carrier subset of Baire space is closed iff every point whose finite prefixes
all extend into it lies in it. -/
theorem isClosed_baire_iff_prefix_meets {K : V}
    (hK : K ⊆ Topology.space (baireSpace : V)) :
    IsClosed (baireSpace : V) K ↔ ∀ c ∈ (ω : V) ^ (ω : V),
      c ∈ K ↔ ∀ n ∈ (ω : V), IsNonempty (K ∩ bairePrefixNeighborhood c n) := by
  classical
  constructor
  · intro hClosed c hc
    constructor
    · intro hcK n _
      exact ⟨c, mem_inter_iff.mpr ⟨hcK,
        mem_bairePrefixNeighborhood.mpr ⟨hc, fun _ _ ↦ rfl⟩⟩⟩
    · intro hAll
      by_contra hcNotK
      have hcS : c ∈ Topology.space (baireSpace : V) := by rwa [space_baireSpace]
      obtain ⟨n, hn, hRefine⟩ := bairePrefixNeighborhood_refines_open hClosed.2
        (mem_sdiff_iff.mpr ⟨hcS, hcNotK⟩)
      obtain ⟨y, hy⟩ := hAll n hn
      obtain ⟨hyK, hyPrefix⟩ := mem_inter_iff.mp hy
      exact (mem_sdiff_iff.mp (hRefine y hyPrefix)).2 hyK
  · intro hCriterion
    have hT := baireSpace_isTopologicalSpace (V := V)
    have hEq : closure (baireSpace : V) K = K := by
      apply subset_antisymm
      · intro c hcClosure
        have hcS := (closure_isClosed hT).1 c hcClosure
        have hc : c ∈ (ω : V) ^ (ω : V) := by rwa [← space_baireSpace]
        apply (hCriterion c hc).mpr
        intro n hn
        have hOpen := bairePrefixNeighborhood_open hc hn
        have hcPrefix : c ∈ bairePrefixNeighborhood c n :=
          mem_bairePrefixNeighborhood.mpr ⟨hc, fun _ _ ↦ rfl⟩
        obtain ⟨y, hy⟩ := ((mem_closure_iff hT).mp hcClosure).2 _ hOpen hcPrefix
        obtain ⟨hyPrefix, hyK⟩ := mem_inter_iff.mp hy
        exact ⟨y, mem_inter_iff.mpr ⟨hyK, hyPrefix⟩⟩
      · exact subset_closure hT hK
    exact hEq ▸ closure_isClosed hT

/-! ### Baire-scheme dropouts and Baire property of Suslin operations -/

/-- The union of all immediate successors of one finite-prefix node. -/
noncomputable def baireSchemeChildUnion (X G p : V) : V :=
  sep X (fun x ↦ ∃ k ∈ (ω : V), x ∈ G ‘ (baireSchemeChild p k)) (by zdef)

@[simp] theorem mem_baireSchemeChildUnion {X G p x : V} :
    x ∈ baireSchemeChildUnion X G p ↔
      x ∈ X ∧ ∃ k ∈ (ω : V), x ∈ G ‘ (baireSchemeChild p k) := mem_sep_iff

instance baireSchemeChildUnion.definable : ℒₛₑₜ-function₃[V] baireSchemeChildUnion := by
  have hd : ℒₛₑₜ-relation₄[V] (fun U X G p ↦ ∀ x,
      x ∈ U ↔ x ∈ X ∧ ∃ k ∈ (ω : V), x ∈ G ‘ (baireSchemeChild p k)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = baireSchemeChildUnion (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_baireSchemeChildUnion]

/-- Prefix images are covered by the scheme's child union whenever the scheme contains
all prefix images. -/
theorem bairePrefixImage_subset_childUnion {X f G p : V}
    (hf : f ∈ X ^ ((ω : V) ^ (ω : V)))
    (hp : p ∈ (denseSequencePrefixParameters : V))
    (hLower : ∀ q ∈ (denseSequencePrefixParameters : V), bairePrefixImage f q ⊆ G ‘ q) :
    bairePrefixImage f p ⊆ baireSchemeChildUnion X G p := by
  have hc := (mem_denseSequencePrefixParameters_iff.mp hp).2
  have hn : kpair.π₁ p ∈ (ω : V) := by
    obtain ⟨n, hn, _, _, he⟩ := mem_prod_iff.mp (mem_denseSequencePrefixParameters_iff.mp hp).1
    simpa only [he, kpair.π₁_kpair] using hn
  intro x hx
  obtain ⟨b, hb, hbx⟩ := mem_image_iff.mp hx
  have hbFun := (mem_bairePrefixNeighborhood.mp hb).1
  have hk := range_subset_of_mem_function hbFun _ (value_mem_range hbFun hn)
  have hImageChild : x ∈ bairePrefixImage f (baireSchemeChild p (b ‘ (kpair.π₁ p))) := by
    simp only [bairePrefixImage, baireSchemeChild_fst, baireSchemeChild_snd,
      bairePrefixNeighborhood_append hc hk]
    exact mem_image_iff.mpr ⟨b, mem_bairePrefixChild.mpr ⟨hb, rfl⟩, hbx⟩
  exact mem_sep_iff.mpr ⟨(mem_of_mem_functions hf hbx).2,
    b ‘ (kpair.π₁ p), hk, hLower _ (baireSchemeChild_mem hp hk) x hImageChild⟩

/-- Points that disappear from a node before any immediate successor. -/
noncomputable def baireSchemeDropout (X G p : V) : V :=
  (G ‘ p) \ baireSchemeChildUnion X G p

instance baireSchemeDropout.definable : ℒₛₑₜ-function₃[V] baireSchemeDropout := by
  have hd : ℒₛₑₜ-relation₄[V] (fun D X G p ↦ ∀ x,
      x ∈ D ↔ x ∈ G ‘ p ∧ x ∉ baireSchemeChildUnion X G p) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = baireSchemeDropout (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, baireSchemeDropout, mem_sdiff_iff]

/-- The union of the dropouts over the countable finite-prefix carrier. -/
noncomputable def baireSchemeDropoutUnion (X G : V) : V :=
  sep X (fun x ↦ ∃ p ∈ (denseSequencePrefixParameters : V),
    x ∈ baireSchemeDropout X G p) (by zdef)

@[simp] theorem mem_baireSchemeDropoutUnion {X G x : V} :
    x ∈ baireSchemeDropoutUnion X G ↔
      x ∈ X ∧ ∃ p ∈ (denseSequencePrefixParameters : V),
        x ∈ baireSchemeDropout X G p := mem_sep_iff

instance baireSchemeDropoutUnion.definable : ℒₛₑₜ-function₂[V] baireSchemeDropoutUnion := by
  have hd : ℒₛₑₜ-relation₃[V] (fun N X G ↦ ∀ x,
      x ∈ N ↔ x ∈ X ∧ ∃ p ∈ (denseSequencePrefixParameters : V),
        x ∈ baireSchemeDropout X G p) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = baireSchemeDropoutUnion (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_baireSchemeDropoutUnion]

/-- The child union has its canonical `ω`-indexed family. -/
theorem exists_baireSchemeChild_family {X G p : V}
    (hG : G ∈ (℘ X) ^ (denseSequencePrefixParameters : V))
    (hp : p ∈ (denseSequencePrefixParameters : V)) :
    ∃ c ∈ (℘ X) ^ (ω : V),
      (∀ k ∈ (ω : V), c ‘ k = G ‘ (baireSchemeChild p k)) ∧
      ⋃ˢ range c = baireSchemeChildUnion X G p := by
  have hcDef : ℒₛₑₜ-function₁[V] (fun k ↦ G ‘ (baireSchemeChild p k)) := by zdef
  have hcMap : ∀ k ∈ (ω : V), G ‘ (baireSchemeChild p k) ∈ ℘ X := fun k hk ↦
    range_subset_of_mem_function hG _ (value_mem_range hG (baireSchemeChild_mem hp hk))
  let c := graphOfDefinable (ω : V) (℘ X) (fun k ↦ G ‘ (baireSchemeChild p k)) hcDef
  have hc : c ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hcDef hcMap
  have hValue (k : V) (hk : k ∈ (ω : V)) : c ‘ k = G ‘ (baireSchemeChild p k) :=
    value_graphOfDefinable hcDef hcMap hk
  refine ⟨c, hc, hValue, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    obtain ⟨k, hk, rfl⟩ := function_range_preimage hc hC
    exact mem_baireSchemeChildUnion.mpr
      ⟨mem_power_iff.mp (range_subset_of_mem_function hc _ (value_mem_range hc hk)) x hxC,
        k, hk, hValue k hk ▸ hxC⟩
  · intro hx
    obtain ⟨_, k, hk, hxChild⟩ := mem_baireSchemeChildUnion.mp hx
    exact mem_sUnion_iff.mpr ⟨c ‘ k, value_mem_range hc hk, (hValue k hk).symm ▸ hxChild⟩

/-- All dropouts form a definable family on the finite-prefix carrier. -/
theorem exists_baireSchemeDropout_family {X G : V}
    (hG : G ∈ (℘ X) ^ (denseSequencePrefixParameters : V)) :
    ∃ D ∈ (℘ X) ^ (denseSequencePrefixParameters : V),
      (∀ p ∈ (denseSequencePrefixParameters : V), D ‘ p = baireSchemeDropout X G p) ∧
      ⋃ˢ range D = baireSchemeDropoutUnion X G := by
  have hSubset (p : V) (hp : p ∈ (denseSequencePrefixParameters : V)) :
      baireSchemeDropout X G p ⊆ X := fun x hx ↦
    mem_power_iff.mp (range_subset_of_mem_function hG _ (value_mem_range hG hp)) x
      (mem_sdiff_iff.mp hx).1
  have hDDef : ℒₛₑₜ-function₁[V] (baireSchemeDropout X G) := by zdef
  have hDMap : ∀ p ∈ (denseSequencePrefixParameters : V),
      baireSchemeDropout X G p ∈ ℘ X := fun p hp ↦ mem_power_iff.mpr (hSubset p hp)
  let D := graphOfDefinable (denseSequencePrefixParameters : V) (℘ X)
    (baireSchemeDropout X G) hDDef
  have hD : D ∈ (℘ X) ^ (denseSequencePrefixParameters : V) :=
    graphOfDefinable_mem_function hDDef hDMap
  have hValue (p : V) (hp : p ∈ (denseSequencePrefixParameters : V)) :
      D ‘ p = baireSchemeDropout X G p := value_graphOfDefinable hDDef hDMap hp
  refine ⟨D, hD, hValue, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    obtain ⟨p, hp, rfl⟩ := function_range_preimage hD hC
    have hxDropout : x ∈ baireSchemeDropout X G p := hValue p hp ▸ hxC
    exact mem_baireSchemeDropoutUnion.mpr ⟨hSubset p hp x hxDropout, p, hp, hxDropout⟩
  · intro hx
    obtain ⟨_, p, hp, hxDropout⟩ := mem_baireSchemeDropoutUnion.mp hx
    exact mem_sUnion_iff.mpr ⟨D ‘ p, value_mem_range hD hp, (hValue p hp).symm ▸ hxDropout⟩

/-- Every point of the root outside the Suslin operation drops out at some finite node. -/
theorem baireScheme_root_sdiff_suslin_subset_dropouts {X G : V}
    (hG : G ∈ (℘ X) ^ (denseSequencePrefixParameters : V)) :
    (G ‘ (baireSchemeRoot : V)) \ suslinOperation X G ⊆ baireSchemeDropoutUnion X G := by
  classical
  intro x hx
  obtain ⟨hxRoot, hxNotSuslin⟩ := mem_sdiff_iff.mp hx
  have hxX : x ∈ X := mem_power_iff.mp
    (range_subset_of_mem_function hG _ (value_mem_range hG baireSchemeRoot_mem)) x hxRoot
  by_contra hxNotDropout
  have hChild : ∀ p ∈ (denseSequencePrefixParameters : V), x ∈ G ‘ p →
      ∃ k ∈ (ω : V), x ∈ G ‘ (baireSchemeChild p k) := fun p hp hxP ↦ by
    have hxChildren : x ∈ baireSchemeChildUnion X G p := by
      by_contra hxNotChildren
      exact hxNotDropout (mem_baireSchemeDropoutUnion.mpr
        ⟨hxX, p, hp, mem_sdiff_iff.mpr ⟨hxP, hxNotChildren⟩⟩)
    exact (mem_baireSchemeChildUnion.mp hxChildren).2
  obtain ⟨c, hc, hAlong⟩ := exists_baireScheme_branch hG hxX hxRoot hChild
  exact hxNotSuslin (mem_sep_iff.mpr ⟨hxX, c, hc, hAlong⟩)

theorem hasBaireProperty_baireSchemeChildUnion {T G p : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hG : G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V))
    (hEach : ∀ q ∈ (denseSequencePrefixParameters : V), HasBaireProperty T (G ‘ q))
    (hp : p ∈ (denseSequencePrefixParameters : V)) :
    HasBaireProperty T (baireSchemeChildUnion (Topology.space T) G p) := by
  obtain ⟨c, hc, hValue, hUnion⟩ := exists_baireSchemeChild_family hG hp
  have hUnionBP : HasBaireProperty T (⋃ˢ range c) := by
    apply hasBaireProperty_sUnion hT hCC
      (range_cardLE_omega_of_mem_function_of_cardLE_omega hc (CardLE.refl (ω : V)))
    intro C hC
    obtain ⟨k, hkC⟩ := mem_range_iff.mp hC
    have hk := (mem_of_mem_functions hc hkC).1
    rw [← value_eq_of_kpair_mem hc hkC, hValue k hk]
    exact hEach _ (baireSchemeChild_mem hp hk)
  exact hUnion ▸ hUnionBP

theorem hasBaireProperty_baireSchemeDropout {T G p : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hG : G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V))
    (hEach : ∀ q ∈ (denseSequencePrefixParameters : V), HasBaireProperty T (G ‘ q))
    (hp : p ∈ (denseSequencePrefixParameters : V)) :
    HasBaireProperty T (baireSchemeDropout (Topology.space T) G p) :=
  (hEach p hp).diff hT (hasBaireProperty_baireSchemeChildUnion hT hCC hG hEach hp)

/-- A Baire-property countable-prefix scheme with meager dropouts has a Baire-property
Suslin operation. -/
theorem hasBaireProperty_suslin_of_meager_dropouts {T G : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hG : G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V))
    (hEach : ∀ p ∈ (denseSequencePrefixParameters : V), HasBaireProperty T (G ‘ p))
    (hDrop : ∀ p ∈ (denseSequencePrefixParameters : V),
      IsMeager T (baireSchemeDropout (Topology.space T) G p)) :
    HasBaireProperty T (suslinOperation (Topology.space T) G) := by
  classical
  obtain ⟨D, hD, hValue, hUnion⟩ := exists_baireSchemeDropout_family hG
  have hUnionMeager : IsMeager T (⋃ˢ range D) := by
    apply isMeager_sUnion hCC
      (range_cardLE_omega_of_mem_function_of_cardLE_omega hD
        denseSequencePrefixParameters_cardLE_omega)
    intro C hC
    obtain ⟨p, hpC⟩ := mem_range_iff.mp hC
    have hp := (mem_of_mem_functions hD hpC).1
    rw [← value_eq_of_kpair_mem hD hpC, hValue p hp]
    exact hDrop p hp
  have hNMeager : IsMeager T (baireSchemeDropoutUnion (Topology.space T) G) :=
    hUnion ▸ hUnionMeager
  have hRoot := hEach _ baireSchemeRoot_mem
  have hLowerBP : HasBaireProperty T
      ((G ‘ (baireSchemeRoot : V)) \ baireSchemeDropoutUnion (Topology.space T) G) :=
    hRoot.diff hT (hNMeager.hasBaireProperty hT)
  have hBelow : (G ‘ (baireSchemeRoot : V)) \ baireSchemeDropoutUnion (Topology.space T) G ⊆
      suslinOperation (Topology.space T) G := fun x hx ↦ by
    obtain ⟨hxRoot, hxNot⟩ := mem_sdiff_iff.mp hx
    by_contra hxNotSuslin
    exact hxNot (baireScheme_root_sdiff_suslin_subset_dropouts hG x
      (mem_sdiff_iff.mpr ⟨hxRoot, hxNotSuslin⟩))
  have hAbove : suslinOperation (Topology.space T) G ⊆ G ‘ (baireSchemeRoot : V) := fun x hx ↦ by
    obtain ⟨_, c, _, hAlong⟩ := mem_sep_iff.mp hx
    have hZero : c ↾ (0 : V) = ∅ := by
      ext z
      simp only [mem_restrict_iff, zero_def, not_mem_empty, false_and, exists_false, and_false]
    simpa only [baireSchemeRoot, hZero] using hAlong 0 zero_mem_ω
  apply hLowerBP.of_meager_sandwich hT hRoot.1 hBelow hAbove
  apply hNMeager.of_subset
  intro x hx
  obtain ⟨hxRoot, hxNotLower⟩ := mem_sdiff_iff.mp hx
  by_contra hxNotN
  exact hxNotLower (mem_sdiff_iff.mpr ⟨hxRoot, hxNotN⟩)

/-- Canonical Baire envelopes of prefix images, clipped by their closures, form a
definable scheme. -/
theorem IsContinuousMap.exists_baireEnvelope_prefix_scheme {f T B : V}
    (hf : IsContinuousMap f (baireSpace : V) T) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V)) :
    ∃ G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V),
      (∀ p ∈ (denseSequencePrefixParameters : V), HasBaireProperty T (G ‘ p)) ∧
      (∀ p ∈ (denseSequencePrefixParameters : V), bairePrefixImage f p ⊆ G ‘ p) ∧
      (∀ p ∈ (denseSequencePrefixParameters : V),
        G ‘ p ⊆ closure T (bairePrefixImage f p)) ∧
      ∀ p ∈ (denseSequencePrefixParameters : V), ∀ D,
        D ⊆ (G ‘ p) \ bairePrefixImage f p → HasBaireProperty T D → IsMeager T D := by
  let C : V → V := fun p ↦
    baireEnvelope T B (bairePrefixImage f p) ∩ closure T (bairePrefixImage f p)
  have hCd : ℒₛₑₜ-function₁[V] C := by unfold C; zdef
  have hImageSpace (p : V) : bairePrefixImage f p ⊆ Topology.space T :=
    image_subset_of_mem_function hf.1
  have hEnvelope (p : V) : IsBaireEnvelope T (bairePrefixImage f p)
      (baireEnvelope T B (bairePrefixImage f p)) :=
    baireEnvelope_isBaireEnvelope hT hCC hBasis hCount (hImageSpace p)
  have hCBP (p : V) : HasBaireProperty T (C p) :=
    (hEnvelope p).2.1.inter hT ((closure_isClosed hT).hasBaireProperty hT)
  have hCMap : ∀ p ∈ (denseSequencePrefixParameters : V), C p ∈ bairePropertySets T :=
    fun p _ ↦ mem_bairePropertySets.mpr (hCBP p)
  let G := graphOfDefinable (denseSequencePrefixParameters : V) (bairePropertySets T) C hCd
  have hGBP : G ∈ (bairePropertySets T) ^ (denseSequencePrefixParameters : V) :=
    graphOfDefinable_mem_function hCd hCMap
  have hValue (p : V) (hp : p ∈ (denseSequencePrefixParameters : V)) : G ‘ p = C p :=
    value_graphOfDefinable hCd hCMap hp
  have hG : G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V) :=
    mem_function_of_mem_function_of_subset hGBP
      (fun _ hU ↦ mem_power_iff.mpr (mem_bairePropertySets.mp hU).1)
  refine ⟨G, hG, ?_, ?_, ?_, ?_⟩
  · intro p hp; rw [hValue p hp]; exact hCBP p
  · intro p hp x hx
    rw [hValue p hp]
    exact mem_inter_iff.mpr ⟨(hEnvelope p).1 x hx,
      subset_closure hT (hImageSpace p) x hx⟩
  · intro p hp x hx
    rw [hValue p hp] at hx
    exact (mem_inter_iff.mp hx).2
  · intro p hp D hD hDBP
    apply (hEnvelope p).2.2 D _ hDBP
    intro x hx
    obtain ⟨hxG, hxNot⟩ := mem_sdiff_iff.mp (hD x hx)
    rw [hValue p hp] at hxG
    exact mem_sdiff_iff.mpr ⟨(mem_inter_iff.mp hxG).1, hxNot⟩

/-- Under `CC`, a continuous Baire image in a Hausdorff space with a countable basis has
the Baire property. -/
theorem IsContinuousMap.range_hasBaireProperty_of_countable_basis {f T B : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hCC : HasCountableChoice V) (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V)) :
    HasBaireProperty T (range f) := by
  obtain ⟨G, hG, hBP, hLower, hUpper, hMinimal⟩ :=
    hf.exists_baireEnvelope_prefix_scheme hT hCC hBasis hCount
  have hFun : f ∈ (Topology.space T) ^ ((ω : V) ^ (ω : V)) := by
    simpa only [space_baireSpace] using hf.1
  have hDrop : ∀ p ∈ (denseSequencePrefixParameters : V),
      IsMeager T (baireSchemeDropout (Topology.space T) G p) := fun p hp ↦ by
    apply hMinimal p hp _ _ (hasBaireProperty_baireSchemeDropout hT hCC hG hBP hp)
    intro x hx
    obtain ⟨hxG, hxNotChild⟩ := mem_sdiff_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hxG, fun hxImage ↦
      hxNotChild (bairePrefixImage_subset_childUnion hFun hp hLower x hxImage)⟩
  have hSuslin := hasBaireProperty_suslin_of_meager_dropouts hT hCC hG hBP hDrop
  have hEq := hf.suslinOperation_eq_range_of_prefix_images hT hHaus hG hLower hUpper
  exact hEq ▸ hSuslin

/-- Under `CC`, every continuous image of Baire space in a second-countable Hausdorff
space has the Baire property. -/
theorem IsContinuousMap.range_hasBaireProperty {f T : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hSecond : IsSecondCountable T) (hCC : HasCountableChoice V) :
    HasBaireProperty T (range f) := by
  obtain ⟨B, hCount, hBasis⟩ := hSecond
  exact hf.range_hasBaireProperty_of_countable_basis hT hHaus hCC hBasis hCount

/-- Set-level Baire-property theorem for continuous images of Baire space. -/
theorem IsSecondCountable.hasBaireProperty_of_baireImage {T A : V}
    (hSecond : IsSecondCountable T) (hT : IsTopologicalSpace T)
    (hHaus : IsHausdorff T) (hCC : HasCountableChoice V)
    (hImage : ∃ f, IsContinuousMap f (baireSpace : V) T ∧ range f = A) :
    HasBaireProperty T A := by
  obtain ⟨f, hf, rfl⟩ := hImage
  exact hf.range_hasBaireProperty hT hHaus hSecond hCC

/-! ### Cantor prefix basis, compactness, and binary schemes -/

theorem cantorSpace_isHausdorff : IsHausdorff (cantorSpace : V) := by
  simpa only [cantorMetricSpace_topologicalSpace_eq] using
    Metric.topologicalSpace_isHausdorff (cantorMetricSpace_isPolishMetricSpace (V := V)).1.1

/-- The native Cantor cylinder fixing a finite initial segment. -/
noncomputable def cantorPrefixNeighborhood (c n : V) : V :=
  sep ((2 : V) ^ (ω : V)) (fun b ↦ ∀ i ∈ n, b ‘ i = c ‘ i) (by zdef)

@[simp] theorem mem_cantorPrefixNeighborhood {b c n : V} :
    b ∈ cantorPrefixNeighborhood c n ↔
      b ∈ (2 : V) ^ (ω : V) ∧ ∀ i ∈ n, b ‘ i = c ‘ i := mem_sep_iff

instance cantorPrefixNeighborhood.definable : ℒₛₑₜ-function₂[V] cantorPrefixNeighborhood := by
  have hd : ℒₛₑₜ-relation₃[V] (fun U c n ↦
      ∀ b, b ∈ U ↔ b ∈ (2 : V) ^ (ω : V) ∧ ∀ i ∈ n, b ‘ i = c ‘ i) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = cantorPrefixNeighborhood (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_cantorPrefixNeighborhood]

theorem cantor_coordinate_cylinder_open {n k : V} (hn : n ∈ (ω : V)) (hk : k ∈ (2 : V)) :
    productCylinder (cantorFamily : V) (ω : V) n {k} ∈
      Topology.topology (cantorSpace : V) := by
  have hF := cantorFamily_isTopologicalFamilyOn (V := V)
  rw [cantorSpace, topology_productTopologicalSpace, productTopology]
  refine (productSubbasis_isSubbasis_unconditional (cantorFamily : V) (ω : V)).mem_subbasisTopology
    (hF.productCylinder_mem_subbasis hn ?_)
  simpa only [cantorFamily, constantDiscreteFamily_value (2 : V) hn,
    discreteSpace, Topology.topology_mk, discreteTopology, mem_power_iff,
    singleton_subset_iff_mem] using hk

theorem cantorPrefixNeighborhood_open {c n : V}
    (hc : c ∈ (2 : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
    cantorPrefixNeighborhood c n ∈ Topology.topology (cantorSpace : V) := by
  let P : V → Prop := fun n ↦ cantorPrefixNeighborhood c n ∈ Topology.topology (cantorSpace : V)
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  apply naturalNumber_induction (P := P) hP ?_ ?_ n hn
  · have heq : cantorPrefixNeighborhood c (∅ : V) = Topology.space (cantorSpace : V) := by
      rw [space_cantorSpace]
      ext b
      simp only [mem_cantorPrefixNeighborhood, not_mem_empty, false_implies, implies_true, and_true]
    simpa only [P, zero_def, heq] using cantorSpace_isTopologicalSpace.space_mem_topology (V := V)
  · intro m hm ih
    have hcm := range_subset_of_mem_function hc _ (value_mem_range hc hm)
    have heq : cantorPrefixNeighborhood c (succ m) = cantorPrefixNeighborhood c m ∩
        productCylinder (cantorFamily : V) (ω : V) m {c ‘ m} := by
      ext b
      simp only [mem_cantorPrefixNeighborhood, mem_inter_iff, mem_productCylinder_iff,
        mem_singleton_iff]
      have hSpace : productSpace (cantorFamily : V) (ω : V) = (2 : V) ^ (ω : V) := by
        simpa only [cantorSpace, space_productTopologicalSpace] using space_cantorSpace (V := V)
      rw [hSpace]
      constructor
      · rintro ⟨hb, h⟩
        exact ⟨⟨hb, fun i hi ↦ h i (mem_succ_iff.mpr (Or.inr hi))⟩,
          hb, h m (mem_succ_self m)⟩
      · rintro ⟨⟨hb, h⟩, _, hbm⟩
        refine ⟨hb, fun i hi ↦ ?_⟩
        rcases mem_succ_iff.mp hi with rfl | hi
        · exact hbm
        · exact h i hi
    change cantorPrefixNeighborhood c (succ m) ∈ Topology.topology (cantorSpace : V)
    rw [heq]
    exact cantorSpace_isTopologicalSpace.inter_mem ih (cantor_coordinate_cylinder_open hm hcm)

/-- Every open neighborhood of a Cantor point contains an initial-segment cylinder. -/
theorem cantorPrefixNeighborhood_refines_open {c O : V}
    (hO : O ∈ Topology.topology (cantorSpace : V)) (hcO : c ∈ O) :
    ∃ n ∈ (ω : V), cantorPrefixNeighborhood c n ⊆ O := by
  have hF := cantorFamily_isTopologicalFamilyOn (V := V)
  have : IsNonempty (ω : V) := ⟨0, zero_mem_ω⟩
  have hO' : O ∈ basisTopology
      (finiteIntersections (productSubbasis (cantorFamily : V) (ω : V))
        (productSpace (cantorFamily : V) (ω : V)))
      (productSpace (cantorFamily : V) (ω : V)) := by
    simpa only [cantorSpace, topology_productTopologicalSpace, productTopology,
      subbasisTopology] using hO
  obtain ⟨_, hLocal⟩ := mem_basisTopology_iff.mp hO'
  obtain ⟨U, hU, hcU, hUO⟩ := hLocal c hcO
  obtain ⟨_, H, hH, hFinite, hNe, rfl⟩ := mem_sep_iff.mp hU
  have : IsNonempty H := hNe
  let Cyl : V → V → V := fun n Z ↦ productCylinder (cantorFamily : V) (ω : V) n Z
  let Tops : V → V := fun n ↦ Topology.topology ((cantorFamily : V) ‘ n)
  have : ℒₛₑₜ-function₂[V] Cyl := Language.DefinableFunction₄.comp (F := productCylinder)
    (Language.DefinableFunction.const cantorFamily) (Language.DefinableFunction.const ω)
    (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)
  have : ℒₛₑₜ-function₁[V] Tops := Language.DefinableFunction₁.comp (F := Topology.topology)
    (Language.DefinableFunction₂.comp (F := value) (Language.DefinableFunction.const cantorFamily)
      (Language.DefinableFunction.projection 0))
  obtain ⟨j, hj, hSelected⟩ := exists_leastCodeSelector
    (I := H) (identity_mem_function (ω : V)) (identity_injective (ω : V))
    (R := fun Q n ↦ ∃ Z ∈ Tops n, Q = Cyl n Z) (by zdef) fun Q hQ ↦ by
      obtain ⟨_, n, hn, Z, hZ, heq⟩ := (mem_productSubbasis_iff hF).mp (hH Q hQ)
      exact ⟨n, hn, Z, hZ, heq⟩
  have hIndices := hFinite.image_of_mem_function hj (subset_refl H)
  obtain ⟨n, hn, hBound⟩ := hIndices.bounded_in_omega (image_subset_of_mem_function hj)
  refine ⟨n, hn, fun b hb ↦ hUO b (mem_sInter_iff_of_nonempty.mpr fun Q hQ ↦ ?_)⟩
  obtain ⟨Z, _, hQeq⟩ := hSelected Q hQ
  have hcQ := mem_sInter_iff_of_nonempty.mp hcU Q hQ
  have hi : j ‘ Q ∈ n := hBound _ (by
    obtain ⟨i, _, hQi⟩ := exists_of_mem_function hj Q hQ
    rw [value_eq_of_kpair_mem hj hQi]
    exact mem_image_iff.mpr ⟨Q, hQ, hQi⟩)
  obtain ⟨hbFun, hPrefix⟩ := mem_cantorPrefixNeighborhood.mp hb
  rw [hQeq] at hcQ ⊢
  obtain ⟨_, hcCoord⟩ := mem_productCylinder_iff.mp hcQ
  refine mem_productCylinder_iff.mpr ⟨?_, by rw [hPrefix _ hi]; exact hcCoord⟩
  have hSpace : productSpace (cantorFamily : V) (ω : V) = (2 : V) ^ (ω : V) := by
    simpa only [cantorSpace, space_productTopologicalSpace] using space_cantorSpace (V := V)
  rwa [hSpace]

theorem cantorPrefixNeighborhood_eq_of_values {c d n : V}
    (h : ∀ i ∈ n, c ‘ i = d ‘ i) :
    cantorPrefixNeighborhood c n = cantorPrefixNeighborhood d n := by
  ext b
  simp only [mem_cantorPrefixNeighborhood]
  exact ⟨fun ⟨hb, hv⟩ ↦ ⟨hb, fun i hi ↦ (hv i hi).trans (h i hi)⟩,
    fun ⟨hb, hv⟩ ↦ ⟨hb, fun i hi ↦ (hv i hi).trans (h i hi).symm⟩⟩

private theorem two_subset_omega : (2 : V) ⊆ (ω : V) := fun k hk ↦ by
  rcases (mem_two_iff k).mp hk with rfl | rfl
  · exact zero_mem_ω
  · exact one_mem_ω

private theorem bairePrefixAppend_mem_two {c n k : V} (hc : c ∈ (2 : V) ^ n)
    (hk : k ∈ (2 : V)) : bairePrefixAppend c n k ∈ (2 : V) ^ succ n := by
  have hcω := mem_function_of_mem_function_of_subset hc (two_subset_omega (V := V))
  have hkω := two_subset_omega k hk
  have hFun := bairePrefixAppend_mem hcω hkω
  have : IsFunction (bairePrefixAppend c n k) := IsFunction.of_mem hFun
  have hSelf := IsFunction.mem_function (bairePrefixAppend c n k)
  rw [domain_eq_of_mem_function hFun] at hSelf
  apply mem_function_of_mem_function_of_subset hSelf
  intro y hy
  obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
  rcases mem_union_iff.mp hiy with hOld | hNew
  · exact (mem_of_mem_functions hc hOld).2
  · have hEq := kpair_iff.mp (mem_singleton_iff.mp hNew)
    exact hEq.2.symm ▸ hk

private theorem cantorPrefixNeighborhood_subset_append_union {c n : V}
    (hc : c ∈ (2 : V) ^ n) (hn : n ∈ (ω : V)) :
    cantorPrefixNeighborhood c n ⊆
      cantorPrefixNeighborhood (bairePrefixAppend c n 0) (succ n) ∪
      cantorPrefixNeighborhood (bairePrefixAppend c n 1) (succ n) := by
  have hcω := mem_function_of_mem_function_of_subset hc (two_subset_omega (V := V))
  have hChild {b k : V} (hb : b ∈ cantorPrefixNeighborhood c n)
      (hk : k ∈ (2 : V)) (hbk : b ‘ n = k) :
      b ∈ cantorPrefixNeighborhood (bairePrefixAppend c n k) (succ n) := by
    obtain ⟨hbFun, hValues⟩ := mem_cantorPrefixNeighborhood.mp hb
    have hkω := two_subset_omega k hk
    refine mem_cantorPrefixNeighborhood.mpr ⟨hbFun, fun i hi ↦ ?_⟩
    rcases mem_succ_iff.mp hi with rfl | hi
    · exact hbk.trans (bairePrefixAppend_value_new hcω hkω).symm
    · exact (hValues i hi).trans (bairePrefixAppend_value_old hcω hkω hi).symm
  intro b hb
  have hbn := range_subset_of_mem_function (mem_cantorPrefixNeighborhood.mp hb).1 _
    (value_mem_range (mem_cantorPrefixNeighborhood.mp hb).1 hn)
  rcases (mem_two_iff (b ‘ n)).mp hbn with h0 | h1
  · exact mem_union_iff.mpr (Or.inl (hChild hb ((mem_two_iff 0).mpr (Or.inl rfl)) h0))
  · exact mem_union_iff.mpr (Or.inr (hChild hb ((mem_two_iff 1).mpr (Or.inr rfl)) h1))

/-- Cantor space `2 ^ ω` is compact in `ZF` (via deterministic least-child branch
selection on the pruned binary tree of uncovered cylinders). -/
theorem cantorSpace_isCompact :
    IsCompactSubset (cantorSpace : V) (Topology.space (cantorSpace : V)) := by
  classical
  refine ⟨subset_refl _, fun C hC hCover ↦ ?_⟩
  by_contra hNo
  let Good : V → V → Prop := fun c n ↦ ∃ D, D ⊆ C ∧ IsFinite D ∧
    cantorPrefixNeighborhood c n ⊆ ⋃ˢ D
  let Bad : V → Prop := fun p ↦ kpair.π₂ p ∈ (2 : V) ^ (kpair.π₁ p) ∧
    ¬ Good (kpair.π₂ p) (kpair.π₁ p)
  have hBadDef : ℒₛₑₜ-predicate[V] Bad := by unfold Bad Good; zdef
  let F : V → V := fun p ↦ sep ({(0 : V)} : V) (fun _ ↦ Bad p) (by zdef)
  have hFDef : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun U p ↦ ∀ z,
        z ∈ U ↔ z ∈ ({(0 : V)} : V) ∧ Bad p) := by zdef
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    simp only [F, mem_ext_iff, mem_sep_iff]
  have hFMap : ∀ p ∈ (denseSequencePrefixParameters : V), F p ∈ ℘ ({(0 : V)} : V) :=
    fun _ _ ↦ mem_power_iff.mpr sep_subset
  let G := graphOfDefinable (denseSequencePrefixParameters : V) (℘ ({(0 : V)} : V)) F hFDef
  have hG : G ∈ (℘ ({(0 : V)} : V)) ^ (denseSequencePrefixParameters : V) :=
    graphOfDefinable_mem_function hFDef hFMap
  have hValue (p : V) (hp : p ∈ (denseSequencePrefixParameters : V)) :
      G ‘ p = F p := value_graphOfDefinable hFDef hFMap hp
  have hRoot : (0 : V) ∈ G ‘ (baireSchemeRoot : V) := by
    rw [hValue _ baireSchemeRoot_mem]
    refine mem_sep_iff.mpr ⟨mem_singleton_iff.mpr rfl, ?_⟩
    simp only [Bad, baireSchemeRoot, kpair.π₁_kpair, kpair.π₂_kpair]
    refine ⟨mem_function.intro (empty_subset _) fun _ hi ↦
        (not_mem_empty (zero_def (V := V) ▸ hi)).elim, fun hGood ↦ ?_⟩
    obtain ⟨D, hD, hDFin, hDCover⟩ := hGood
    apply hNo
    refine ⟨D, hD, hDFin, fun b hb ↦ hDCover b (mem_cantorPrefixNeighborhood.mpr
      ⟨by rwa [← space_cantorSpace], fun _ hi ↦ (not_mem_empty (zero_def (V := V) ▸ hi)).elim⟩)⟩
  have hChild : ∀ p ∈ (denseSequencePrefixParameters : V), (0 : V) ∈ G ‘ p →
      ∃ k ∈ (ω : V), (0 : V) ∈ G ‘ (baireSchemeChild p k) := fun p hp hLive ↦ by
    rw [hValue p hp] at hLive
    obtain ⟨hc, hBad⟩ := (mem_sep_iff.mp hLive).2
    have hn : kpair.π₁ p ∈ (ω : V) := by
      obtain ⟨n, hn, _, _, he⟩ := mem_prod_iff.mp (mem_denseSequencePrefixParameters_iff.mp hp).1
      simpa only [he, kpair.π₁_kpair] using hn
    have hNext : ∃ k ∈ (2 : V),
        ¬ Good (bairePrefixAppend (kpair.π₂ p) (kpair.π₁ p) k) (succ (kpair.π₁ p)) := by
      by_cases h0 : Good (bairePrefixAppend (kpair.π₂ p) (kpair.π₁ p) 0) (succ (kpair.π₁ p))
      · by_cases h1 : Good (bairePrefixAppend (kpair.π₂ p) (kpair.π₁ p) 1) (succ (kpair.π₁ p))
        · exfalso
          apply hBad
          obtain ⟨D, hD, hDFin, hDcov⟩ := h0
          obtain ⟨E, hE, hEFin, hEcov⟩ := h1
          refine ⟨D ∪ E, fun U hU ↦ (mem_union_iff.mp hU).elim (hD U) (hE U),
            hDFin.union hEFin, fun b hb ↦ ?_⟩
          rcases mem_union_iff.mp (cantorPrefixNeighborhood_subset_append_union hc hn b hb) with
            hb | hb
          · obtain ⟨U, hUD, hbU⟩ := mem_sUnion_iff.mp (hDcov b hb)
            exact mem_sUnion_iff.mpr ⟨U, mem_union_iff.mpr (Or.inl hUD), hbU⟩
          · obtain ⟨U, hUE, hbU⟩ := mem_sUnion_iff.mp (hEcov b hb)
            exact mem_sUnion_iff.mpr ⟨U, mem_union_iff.mpr (Or.inr hUE), hbU⟩
        · exact ⟨1, (mem_two_iff 1).mpr (Or.inr rfl), h1⟩
      · exact ⟨0, (mem_two_iff 0).mpr (Or.inl rfl), h0⟩
    obtain ⟨k, hk, hBadK⟩ := hNext
    have hkω := two_subset_omega k hk
    refine ⟨k, hkω, ?_⟩
    rw [hValue _ (baireSchemeChild_mem hp hkω)]
    refine mem_sep_iff.mpr ⟨mem_singleton_iff.mpr rfl, ?_⟩
    simp only [Bad, baireSchemeChild_fst, baireSchemeChild_snd]
    exact ⟨bairePrefixAppend_mem_two hc hk, hBadK⟩
  obtain ⟨b, hb, hAlong⟩ := exists_baireScheme_branch hG (mem_singleton_iff.mpr rfl) hRoot hChild
  have hBadAlong (n : V) (hn : n ∈ (ω : V)) :
      b ↾ n ∈ (2 : V) ^ n ∧ ¬ Good (b ↾ n) n := by
    have hp := kpair_mem_denseSequencePrefixParameters_iff.mpr
      ⟨hn, restrict_mem_function_of_subset hb (IsOrdinal.ω.transitive _ hn)⟩
    have hLive := hAlong n hn
    rw [hValue _ hp] at hLive
    simpa only [Bad, kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hLive).2
  have hbTwo : b ∈ (2 : V) ^ (ω : V) := by
    have : IsFunction b := IsFunction.of_mem hb
    have hSelf := IsFunction.mem_function b
    rw [domain_eq_of_mem_function hb] at hSelf
    apply mem_function_of_mem_function_of_subset hSelf
    intro y hy
    obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
    have hi := (mem_of_mem_functions hb hiy).1
    have hPrefix := (hBadAlong (succ i) (ω_succ_closed hi)).1
    have hbi := range_subset_of_mem_function hPrefix _ (value_mem_range hPrefix (mem_succ_self i))
    rw [restrict_value_eq_of_mem_function hb
      (IsOrdinal.ω.transitive _ (ω_succ_closed hi)) (mem_succ_self i),
      value_eq_of_kpair_mem hb hiy] at hbi
    exact hbi
  have hbSpace : b ∈ Topology.space (cantorSpace : V) := by rwa [space_cantorSpace]
  obtain ⟨O, hOC, hbO⟩ := mem_sUnion_iff.mp (hCover b hbSpace)
  obtain ⟨n, hn, hPrefix⟩ := cantorPrefixNeighborhood_refines_open (hC O hOC) hbO
  apply (hBadAlong n hn).2
  refine ⟨{O}, fun U hU ↦ (mem_singleton_iff.mp hU).symm ▸ hOC, IsFinite.singleton O,
    fun c hc ↦ mem_sUnion_iff.mpr ⟨O, mem_singleton_iff.mpr rfl, hPrefix c ?_⟩⟩
  have hEq : cantorPrefixNeighborhood (b ↾ n) n = cantorPrefixNeighborhood b n :=
    cantorPrefixNeighborhood_eq_of_values
      (fun i hi ↦ restrict_value_eq_of_mem_function hb (IsOrdinal.ω.transitive _ hn) hi)
  exact hEq ▸ hc

/-- The binary-function carrier version of Cantor compactness. -/
theorem cantorSpace_pow_isCompact : IsCompactSubset (cantorSpace : V) ((2 : V) ^ (ω : V)) := by
  simpa only [space_cantorSpace] using (cantorSpace_isCompact (V := V))

/-- Every Cantor point is a limit point of the whole carrier. -/
theorem cantorSpace_isLimitPoint {x : V} (hx : x ∈ Topology.space (cantorSpace : V)) :
    IsLimitPoint (cantorSpace : V) (Topology.space (cantorSpace : V)) x := by
  classical
  refine ⟨hx, fun U hU ↦ ?_⟩
  obtain ⟨O, hO, hxO, hOU⟩ := hU.2
  obtain ⟨n, hn, hPrefix⟩ := cantorPrefixNeighborhood_refines_open hO hxO
  have hxFun : x ∈ (2 : V) ^ (ω : V) := by rwa [← space_cantorSpace]
  have hxN := range_subset_of_mem_function hxFun _ (value_mem_range hxFun hn)
  have hOther : ∃ k ∈ (2 : V), k ≠ x ‘ n := by
    rcases (mem_two_iff (x ‘ n)).mp hxN with h0 | h1
    · exact ⟨1, (mem_two_iff 1).mpr (Or.inr rfl), h0.symm ▸ one_ne_zero⟩
    · exact ⟨0, (mem_two_iff 0).mpr (Or.inl rfl), h1.symm ▸ zero_ne_one⟩
  obtain ⟨k, hk, hne⟩ := hOther
  let F : V → V := fun i ↦ if i = n then k else x ‘ i
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun y i ↦ (i = n ∧ y = k) ∨ (i ≠ n ∧ y = x ‘ i)) := by zdef
    apply hd.of_iff
    intro v
    change v 0 = (if v 1 = n then k else x ‘ (v 1)) ↔ _
    split_ifs with h <;> simp [h]
  have hFMap : ∀ i ∈ (ω : V), F i ∈ (2 : V) := fun i hi ↦ by
    dsimp [F]
    split_ifs
    · exact hk
    · exact range_subset_of_mem_function hxFun _ (value_mem_range hxFun hi)
  let y := graphOfDefinable (ω : V) (2 : V) F hF
  have hy : y ∈ (2 : V) ^ (ω : V) := graphOfDefinable_mem_function hF hFMap
  have hValue (i : V) (hi : i ∈ (ω : V)) : y ‘ i = F i := value_graphOfDefinable hF hFMap hi
  have hyPrefix : y ∈ cantorPrefixNeighborhood x n := by
    refine mem_cantorPrefixNeighborhood.mpr ⟨hy, fun i hi ↦ ?_⟩
    rw [hValue i (IsOrdinal.ω.transitive _ hn _ hi)]
    simp only [F, ne_of_mem hi, ite_false]
  have hyNe : y ≠ x := fun he ↦ by
    apply hne
    have hyN := hValue n hn
    simpa only [F, ite_true, he] using hyN.symm
  refine ⟨y, mem_inter_iff.mpr ⟨hOU y (hPrefix y hyPrefix), mem_sdiff_iff.mpr ⟨?_, ?_⟩⟩⟩
  · rwa [space_cantorSpace]
  · intro hySingleton
    exact hyNe (mem_singleton_iff.mp hySingleton)

theorem cantorSpace_isPerfect :
    IsPerfect (cantorSpace : V) (Topology.space (cantorSpace : V)) := by
  refine ⟨⟨subset_refl _, ?_⟩, fun _ hx ↦ cantorSpace_isLimitPoint hx⟩
  have hEq : Topology.space (cantorSpace : V) \ Topology.space (cantorSpace : V) = ∅ := by
    ext z
    simp only [mem_sdiff_iff, not_mem_empty]
    tauto
  rw [hEq]
  exact cantorSpace_isTopologicalSpace.empty_mem_topology

/-! ### Binary schemes and Cantor embeddings of thick kernels -/

@[simp] theorem binaryPairChild_zero (p : V) : binaryPairChild p 0 = kpair.π₁ p := by
  simp only [binaryPairChild, ite_true]

@[simp] theorem binaryPairChild_one (p : V) : binaryPairChild p 1 = kpair.π₂ p := by
  simp only [binaryPairChild, one_ne_zero, ite_false]

/-- One step of a binary scheme indexed by depth, current node, and next binary digit. -/
noncomputable def binarySchemeStep (F c s : V) : V :=
  ⟨succ (kpair.π₁ s), binaryPairChild (F ‘ ⟨kpair.π₁ s, kpair.π₂ s⟩ₖ) (c ‘ (kpair.π₁ s))⟩ₖ

instance binarySchemeStep.definable : ℒₛₑₜ-function₃[V] binarySchemeStep := by
  unfold binarySchemeStep; zdef

theorem binarySchemeStep_fixed_definable (F c : V) :
    ℒₛₑₜ-function₁[V] (binarySchemeStep F c) := by zdef

/-- Recursion state for a binary tree scheme. -/
noncomputable def binarySchemeState (F r c n : V) : V :=
  succLimitRec ⟨(0 : V), r⟩ₖ (binarySchemeStep F c) (binarySchemeStep_fixed_definable F c)
    (fun _ ↦ ∅) emptyConst_definable n

private noncomputable def binarySchemeRecStep (F r c t : V) : V :=
  succLimitStep ⟨(0 : V), r⟩ₖ (binarySchemeStep F c) (fun _ ↦ ∅) t

private instance binarySchemeRecStep.definable (F r : V) :
    ℒₛₑₜ-function₂[V] (binarySchemeRecStep F r) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun y c t ↦
      (lh t = ∅ ∧ y = ⟨(0 : V), r⟩ₖ) ∨
      (∃ β, lh t = succ β ∧ y = binarySchemeStep F c (znth t β)) ∨
      (lh t ≠ ∅ ∧ (∀ β, lh t ≠ succ β) ∧ y = ∅)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = binarySchemeRecStep F r (v 1) (v 2) ↔ _
  classical
  unfold binarySchemeRecStep
  by_cases h0 : lh (v 2) = ∅
  · simp only [succLimitStep, h0, ite_true, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨β, hβ, _⟩ ↦
      (not_mem_empty (hβ.symm ▸ mem_succ_self β)).elim⟩
  · by_cases hs : ∃ β, lh (v 2) = succ β
    · simp only [succLimitStep, h0, hs, ite_false, dite_true, false_and, false_or]
      constructor
      · intro hy; exact Or.inl ⟨hs.choose, hs.choose_spec, hy⟩
      · rintro (⟨β, hβ, hy⟩ | ⟨_, hns, _⟩)
        · have hβEq : hs.choose = β := succ_inj.mp (hs.choose_spec.symm.trans hβ)
          exact hβEq.symm ▸ hy
        · exact (hns hs.choose hs.choose_spec).elim
    · have hns : ∀ β, lh (v 2) ≠ succ β := fun β hβ ↦ hs ⟨β, hβ⟩
      simp only [succLimitStep, h0, hs, ite_false, dite_false, false_and, false_or]
      exact ⟨fun hy ↦ Or.inr ⟨h0, hns, hy⟩, fun h ↦ h.elim (fun ⟨β, hβ, _⟩ ↦ (hs ⟨β, hβ⟩).elim)
        fun ⟨_, _, hy⟩ ↦ hy⟩

instance binarySchemeState_definable (F r : V) :
    ℒₛₑₜ-function₂[V] (binarySchemeState F r) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun y c α ↦
      (IsOrdinal α ∧ ∃ g, Seq g ∧ lh g = α ∧
        (∀ β ∈ lh g, ∀ z, ⟨β, z⟩ₖ ∈ g ↔ z = binarySchemeRecStep F r c (g ↾ β)) ∧
        y = binarySchemeRecStep F r c g) ∨
      (¬ IsOrdinal α ∧ y = ∅)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = binarySchemeState F r (v 1) (v 2) ↔ _
  by_cases hα : IsOrdinal (v 2)
  · simp only [hα, true_and, not_true_eq_false, false_and, or_false]
    let α : Ordinal V := ⟨v 2, hα⟩
    have hStepDef := succLimitStep_definable ⟨(0 : V), r⟩ₖ
      (binarySchemeStep_fixed_definable F (v 1)) emptyConst_definable
    have hAtt := Replacement.isAttempt_attemptOrEmpty (binarySchemeRecStep F r (v 1)) hStepDef α
    have hLh := Replacement.lh_attemptOrEmpty_eq (binarySchemeRecStep F r (v 1)) hStepDef α
    have hEq : attemptOrEmpty (binarySchemeRecStep F r (v 1)) α =
        Replacement.replAttemptOrEmpty (binarySchemeRecStep F r (v 1)) hStepDef α :=
      Replacement.attemptOrEmpty_eq_replAttemptOrEmpty _ _ α
    constructor
    · intro hy
      refine ⟨attemptOrEmpty (binarySchemeRecStep F r (v 1)) α, hAtt.1, hLh, hAtt.2, ?_⟩
      rw [binarySchemeState, succLimitRec, Replacement.transfiniteRec] at hy
      simp only [hα, ite_true] at hy
      rw [hy]
      exact congrArg (binarySchemeRecStep F r (v 1)) hEq.symm
    · rintro ⟨g, hSeq, hGLh, hGRec, hy⟩
      have hGAtt : IsAttempt (binarySchemeRecStep F r (v 1)) g := ⟨hSeq, hGRec⟩
      have : IsFunction g := hSeq.IsFunction
      have : IsFunction (attemptOrEmpty (binarySchemeRecStep F r (v 1)) α) := hAtt.1.IsFunction
      have hgEq : g = attemptOrEmpty (binarySchemeRecStep F r (v 1)) α :=
        IsAttempt.isAttempt_unique hGAtt hAtt hGLh hLh
      rw [hy, binarySchemeState, succLimitRec, Replacement.transfiniteRec]
      simp only [hα, ite_true, hgEq]
      exact congrArg (binarySchemeRecStep F r (v 1)) hEq
  · simp only [binarySchemeState, succLimitRec, Replacement.transfiniteRec, hα, ite_false,
      false_and, not_false_eq_true, true_and, false_or]

/-- The `n`-th node selected along the binary branch `c`. -/
noncomputable def binarySchemeNode (F r c n : V) : V :=
  kpair.π₂ (binarySchemeState F r c n)

instance binarySchemeNode_definable (F r : V) :
    ℒₛₑₜ-function₂[V] (binarySchemeNode F r) := by
  unfold binarySchemeNode; zdef

private theorem binarySchemeState_zero (F r c : V) :
    binarySchemeState F r c 0 = ⟨(0 : V), r⟩ₖ :=
  succLimitRec_zero _ _ _

private theorem binarySchemeState_succ (F r c : V) {n : V} (hn : n ∈ (ω : V)) :
    binarySchemeState F r c (succ n) = binarySchemeStep F c (binarySchemeState F r c n) := by
  have : IsOrdinal n := IsOrdinal.nat hn
  exact succLimitRec_succ _ _ _

private theorem binarySchemeState_fst (F r c : V) {n : V} (hn : n ∈ (ω : V)) :
    kpair.π₁ (binarySchemeState F r c n) = n := by
  let P : V → Prop := fun n ↦ kpair.π₁ (binarySchemeState F r c n) = n
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  apply naturalNumber_induction (P := P) hP ?_ ?_ n hn
  · simp [P, binarySchemeState_zero]
  · intro m hm ih
    change kpair.π₁ (binarySchemeState F r c (succ m)) = succ m
    rw [binarySchemeState_succ F r c hm]
    simpa only [binarySchemeStep, kpair.π₁_kpair] using congrArg succ ih

theorem binarySchemeNode_zero (F r c : V) : binarySchemeNode F r c 0 = r := by
  simp only [binarySchemeNode, binarySchemeState_zero, kpair.π₂_kpair]

theorem binarySchemeNode_succ (F r c : V) {n : V} (hn : n ∈ (ω : V)) :
    binarySchemeNode F r c (succ n) =
      binaryPairChild (F ‘ ⟨n, binarySchemeNode F r c n⟩ₖ) (c ‘ n) := by
  rw [binarySchemeNode, binarySchemeState_succ F r c hn]
  simp only [binarySchemeStep, kpair.π₂_kpair, binarySchemeState_fst F r c hn]
  rfl

theorem binarySchemeNode_mem (F r A : V) {c n : V} (hr : r ∈ A)
    (hF : ∀ m ∈ (ω : V), ∀ p ∈ A, F ‘ ⟨m, p⟩ₖ ∈ A ×ˢ A) (hn : n ∈ (ω : V)) :
    binarySchemeNode F r c n ∈ A := by
  let P : V → Prop := fun m ↦ binarySchemeNode F r c m ∈ A
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  apply naturalNumber_induction (P := P) hP (by simpa only [P, binarySchemeNode_zero] using hr)
    ?_ n hn
  intro m hm ih
  change binarySchemeNode F r c (succ m) ∈ A
  rw [binarySchemeNode_succ F r c hm]
  obtain ⟨a, ha, b, hb, hEq⟩ := mem_prod_iff.mp (hF m hm _ ih)
  classical
  by_cases hi : c ‘ m = 0
  · simpa only [binaryPairChild, hi, ite_true, hEq, kpair.π₁_kpair] using ha
  · simpa only [binaryPairChild, hi, ite_false, hEq, kpair.π₂_kpair] using hb

theorem binarySchemeNode_eq_of_prefix (F r : V) {c d n : V} (hn : n ∈ (ω : V))
    (hcd : ∀ i ∈ n, d ‘ i = c ‘ i) :
    binarySchemeNode F r d n = binarySchemeNode F r c n := by
  let P : V → Prop := fun m ↦ (∀ i ∈ m, d ‘ i = c ‘ i) →
    binarySchemeNode F r d m = binarySchemeNode F r c m
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  refine naturalNumber_induction (P := P) hP ?_ ?_ n hn hcd
  · intro _; simp only [binarySchemeNode_zero]
  · intro m hm ih hSucc
    rw [binarySchemeNode_succ F r d hm, binarySchemeNode_succ F r c hm,
      ih (fun i hi ↦ hSucc i (mem_succ_iff.mpr (Or.inr hi))), hSucc m (mem_succ_self m)]

theorem exists_binarySchemeBranch (F r A c : V) (hr : r ∈ A)
    (hF : ∀ m ∈ (ω : V), ∀ p ∈ A, F ‘ ⟨m, p⟩ₖ ∈ A ×ˢ A) :
    ∃ b ∈ A ^ (ω : V), ∀ n ∈ (ω : V), b ‘ n = binarySchemeNode F r c n := by
  have hbDef : ℒₛₑₜ-function₁[V] (binarySchemeNode F r c) := by zdef
  have hbMap : ∀ n ∈ (ω : V), binarySchemeNode F r c n ∈ A :=
    fun _ hn ↦ binarySchemeNode_mem F r A hr hF hn
  exact ⟨graphOfDefinable (ω : V) A (binarySchemeNode F r c) hbDef,
    graphOfDefinable_mem_function hbDef hbMap,
    fun _ hn ↦ value_graphOfDefinable hbDef hbMap hn⟩

private theorem baireKernelPrefix_length_mem {K p : V} (hp : p ∈ baireKernelPrefixes K) :
    kpair.π₁ p ∈ (ω : V) := by
  obtain ⟨n, hn, _, _, he⟩ := mem_prod_iff.mp
    (mem_denseSequencePrefixParameters_iff.mp (mem_baireKernelPrefixes.mp hp).1).1
  simpa only [he, kpair.π₁_kpair] using hn

private theorem binaryKernelSchemeNode_strict {K F r c n : V}
    (hr : r ∈ baireKernelPrefixes K)
    (hF : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      F ‘ ⟨n, p⟩ₖ ∈ (baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K))
    (hStrict : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      IsStrictBairePrefixExtension p (kpair.π₁ (F ‘ ⟨n, p⟩ₖ)) ∧
      IsStrictBairePrefixExtension p (kpair.π₂ (F ‘ ⟨n, p⟩ₖ)))
    (hn : n ∈ (ω : V)) :
    IsStrictBairePrefixExtension (binarySchemeNode F r c n)
      (binarySchemeNode F r c (succ n)) := by
  classical
  have hh := hStrict n hn _ (binarySchemeNode_mem F r (baireKernelPrefixes K) hr hF (c := c) hn)
  rw [binarySchemeNode_succ F r c hn]
  by_cases hi : c ‘ n = 0
  · simpa only [binaryPairChild, hi, ite_true] using hh.1
  · simpa only [binaryPairChild, hi, ite_false] using hh.2

private theorem binaryKernelSchemeNode_long {K F r c : V}
    (hr : r ∈ baireKernelPrefixes K)
    (hF : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      F ‘ ⟨n, p⟩ₖ ∈ (baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K))
    (hStrict : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      IsStrictBairePrefixExtension p (kpair.π₁ (F ‘ ⟨n, p⟩ₖ)) ∧
      IsStrictBairePrefixExtension p (kpair.π₂ (F ‘ ⟨n, p⟩ₖ))) :
    ∀ n ∈ (ω : V), n ⊆ kpair.π₁ (binarySchemeNode F r c n) := by
  apply naturalNumber_induction
    (fun n ↦ n ⊆ kpair.π₁ (binarySchemeNode F r c n)) (by zdef)
  · exact empty_subset _
  · intro n hn ih
    have hNode (m : V) (hm : m ∈ (ω : V)) :=
      binarySchemeNode_mem F r (baireKernelPrefixes K) hr hF (c := c) hm
    have hStep := binaryKernelSchemeNode_strict hr hF hStrict (c := c) hn
    have : IsOrdinal n := IsOrdinal.nat hn
    have : IsOrdinal (kpair.π₁ (binarySchemeNode F r c n)) :=
      IsOrdinal.nat (baireKernelPrefix_length_mem (hNode n hn))
    have hNextOrd := IsOrdinal.nat
      (baireKernelPrefix_length_mem (hNode (succ n) (ω_succ_closed hn)))
    have : IsOrdinal (kpair.π₁ (binarySchemeNode F r c (succ n))) := hNextOrd
    have hnNext : n ∈ kpair.π₁ (binarySchemeNode F r c (succ n)) := by
      rcases IsOrdinal.subset_iff.mp ih with he | hlt
      · have hh := hStep.1
        rwa [← he] at hh
      · exact hNextOrd.transitive _ hStep.1 _ hlt
    exact Ordinal.subset_succ_iff.mpr hnNext

private theorem existsUnique_baireKernel_schemePoint {K F r c : V}
    (hK : IsClosed (baireSpace : V) K) (hr : r ∈ baireKernelPrefixes K)
    (hF : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      F ‘ ⟨n, p⟩ₖ ∈ (baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K))
    (hStrict : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      IsStrictBairePrefixExtension p (kpair.π₁ (F ‘ ⟨n, p⟩ₖ)) ∧
      IsStrictBairePrefixExtension p (kpair.π₂ (F ‘ ⟨n, p⟩ₖ))) :
    ∃! a, a ∈ K ∧ ∀ n ∈ (ω : V), kpair.π₂ (binarySchemeNode F r c n) ⊆ a := by
  obtain ⟨b, hb, hVal⟩ := exists_binarySchemeBranch F r (baireKernelPrefixes K) c hr hF
  have hbP : b ∈ (denseSequencePrefixParameters : V) ^ (ω : V) :=
    mem_function_of_mem_function_of_subset hb (fun _ hp ↦ (mem_baireKernelPrefixes.mp hp).1)
  have hLongB : ∀ n ∈ (ω : V), n ⊆ kpair.π₁ (b ‘ n) := fun n hn ↦ by
    rw [hVal n hn]
    exact binaryKernelSchemeNode_long hr hF hStrict n hn
  obtain ⟨a, ha, hExt, hOnly⟩ := exists_bairePoint_of_increasing_prefixes hbP (fun n hn ↦ by
    rw [hVal n hn, hVal _ (ω_succ_closed hn)]
    exact (binaryKernelSchemeNode_strict hr hF hStrict (c := c) hn).2) hLongB
  have haK : a ∈ K := hK.mem_of_bairePrefix_meets hbP hLongB ha hExt fun n hn ↦ by
    rw [hVal n hn]
    exact (mem_baireKernelPrefixes.mp
      (binarySchemeNode_mem F r (baireKernelPrefixes K) hr hF (c := c) hn)).2
  refine ExistsUnique.intro a ⟨haK, fun n hn ↦ by simpa only [hVal n hn] using hExt n hn⟩
    fun d hd ↦ ?_
  have hdB : d ∈ (ω : V) ^ (ω : V) := by
    simpa only [space_baireSpace] using hK.1 d hd.1
  exact hOnly d hdB fun n hn ↦ by simpa only [hVal n hn] using hd.2 n hn

/-- Strict active prefix splitting determines a continuous Baire point on every binary
branch. -/
theorem exists_continuous_baireKernel_schemeMap {K F r : V}
    (hK : IsClosed (baireSpace : V) K) (hr : r ∈ baireKernelPrefixes K)
    (hF : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      F ‘ ⟨n, p⟩ₖ ∈ (baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K))
    (hStrict : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      IsStrictBairePrefixExtension p (kpair.π₁ (F ‘ ⟨n, p⟩ₖ)) ∧
      IsStrictBairePrefixExtension p (kpair.π₂ (F ‘ ⟨n, p⟩ₖ))) :
    ∃ h, IsContinuousMap h (cantorSpace : V) (baireSpace : V) ∧
      ∀ c ∈ (2 : V) ^ (ω : V), ∀ n ∈ (ω : V),
        h ‘ c ∈ baireKernelCell K (binarySchemeNode F r c n) := by
  have hNode (c n : V) (hn : n ∈ (ω : V)) :
      binarySchemeNode F r c n ∈ baireKernelPrefixes K :=
    binarySchemeNode_mem F r (baireKernelPrefixes K) hr hF hn
  have hLong (c : V) := binaryKernelSchemeNode_long hr hF hStrict (c := c)
  let R : V → V → Prop := fun c a ↦ a ∈ K ∧ ∀ n ∈ (ω : V),
    kpair.π₂ (binarySchemeNode F r c n) ⊆ a
  have hR : ℒₛₑₜ-relation[V] R := by unfold R; zdef
  have hUnique : ∀ c ∈ (2 : V) ^ (ω : V), ∃! a, R c a :=
    fun _ _ ↦ existsUnique_baireKernel_schemePoint hK hr hF hStrict
  let h : V := sep (((2 : V) ^ (ω : V)) ×ˢ K) (fun q ↦ R (kpair.π₁ q) (kpair.π₂ q))
    (Language.DefinableRel.comp (P := R) (by zdef) (by zdef))
  have hPair {c a : V} (hc : c ∈ (2 : V) ^ (ω : V)) : ⟨c, a⟩ₖ ∈ h ↔ R c a := by
    simp only [h, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨fun hh ↦ hh.2, fun hh ↦ ⟨⟨hc, hh.1⟩, hh⟩⟩
  have hh : h ∈ K ^ ((2 : V) ^ (ω : V)) := by
    apply mem_function.intro sep_subset
    intro c hc
    obtain ⟨a, ha, hOnly⟩ := hUnique c hc
    exact ⟨a, (hPair hc).mpr ha, fun d hd ↦ hOnly d ((hPair hc).mp hd)⟩
  have hValue (c : V) (hc : c ∈ (2 : V) ^ (ω : V)) : R c (h ‘ c) := by
    obtain ⟨a, _, hca⟩ := exists_of_mem_function hh c hc
    exact (value_eq_of_kpair_mem hh hca).symm ▸ (hPair hc).mp hca
  have hFull (c : V) (hc : c ∈ (2 : V) ^ (ω : V)) : h ‘ c ∈ (ω : V) ^ (ω : V) := by
    simpa only [space_baireSpace] using hK.1 _ (hValue c hc).1
  have hFun : h ∈ (Topology.space (baireSpace : V)) ^ (Topology.space (cantorSpace : V)) := by
    rw [space_cantorSpace]
    exact mem_function_of_mem_function_of_subset hh hK.1
  have hAgree {c d n : V} (hc : c ∈ (2 : V) ^ (ω : V))
      (hd : d ∈ (2 : V) ^ (ω : V)) (hn : n ∈ (ω : V))
      (hcd : ∀ i ∈ n, d ‘ i = c ‘ i) : ∀ i ∈ n, (h ‘ d) ‘ i = (h ‘ c) ‘ i := by
    have heq := binarySchemeNode_eq_of_prefix F r hn hcd
    have hBody := (mem_denseSequencePrefixParameters_iff.mp
      (mem_baireKernelPrefixes.mp (hNode c n hn)).1).2
    intro i hi
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function hBody i (hLong c n hn i hi)
    have hdi : ⟨i, y⟩ₖ ∈ h ‘ d := (hValue d hd).2 n hn _ (heq.symm ▸ hiy)
    have hci : ⟨i, y⟩ₖ ∈ h ‘ c := (hValue c hc).2 n hn _ hiy
    exact (value_eq_of_kpair_mem (hFull d hd) hdi).trans
      (value_eq_of_kpair_mem (hFull c hc) hci).symm
  have hCont : IsContinuousMap h (cantorSpace : V) (baireSpace : V) := by
    refine ⟨hFun, fun O hO ↦ ?_⟩
    apply cantorSpace_isTopologicalSpace.basisTopology_subset
      (B := Topology.topology (cantorSpace : V)) (subset_refl _)
    refine mem_basisTopology_iff.mpr ⟨fun c hc ↦ (mem_filterPreimage.mp hc).1, fun c hc ↦ ?_⟩
    obtain ⟨hcS, hcO⟩ := mem_filterPreimage.mp hc
    have hcB : c ∈ (2 : V) ^ (ω : V) := by rwa [← space_cantorSpace]
    obtain ⟨n, hn, hSub⟩ := bairePrefixNeighborhood_refines_open hO hcO
    refine ⟨cantorPrefixNeighborhood c n, cantorPrefixNeighborhood_open hcB hn,
      mem_cantorPrefixNeighborhood.mpr ⟨hcB, fun _ _ ↦ rfl⟩, fun d hd ↦ ?_⟩
    obtain ⟨hdB, hdc⟩ := mem_cantorPrefixNeighborhood.mp hd
    refine mem_filterPreimage.mpr ⟨by rwa [space_cantorSpace], hSub _ ?_⟩
    exact mem_bairePrefixNeighborhood.mpr ⟨hFull d hdB, hAgree hcB hdB hn hdc⟩
  exact ⟨h, hCont, fun c hc n hn ↦ mem_inter_iff.mpr ⟨(hValue c hc).1,
    mem_bairePrefixNeighborhood_of_prefix_subset
      (mem_baireKernelPrefixes.mp (hNode c n hn)).1 (hFull c hc) ((hValue c hc).2 n hn)⟩⟩

private theorem binaryKernelBranches_eq_of_common_image {K F r f c b x : V}
    (hr : r ∈ baireKernelPrefixes K)
    (hF : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      F ‘ ⟨n, p⟩ₖ ∈ (baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K))
    (hDisjoint : ∀ n ∈ (ω : V), ∀ p ∈ baireKernelPrefixes K,
      image f (baireKernelCell K (kpair.π₁ (F ‘ ⟨n, p⟩ₖ))) ∩
        image f (baireKernelCell K (kpair.π₂ (F ‘ ⟨n, p⟩ₖ))) = ∅)
    (hc : c ∈ (2 : V) ^ (ω : V)) (hb : b ∈ (2 : V) ^ (ω : V))
    (hxc : ∀ n ∈ (ω : V), x ∈ image f (baireKernelCell K (binarySchemeNode F r c n)))
    (hxb : ∀ n ∈ (ω : V), x ∈ image f (baireKernelCell K (binarySchemeNode F r b n))) :
    c = b := by
  classical
  have hAll : ∀ n ∈ (ω : V), ∀ i ∈ n, c ‘ i = b ‘ i := by
    apply naturalNumber_induction (fun n ↦ ∀ i ∈ n, c ‘ i = b ‘ i) (by zdef)
    · intro _ hi; exact (not_mem_empty hi).elim
    · intro n hn ih
      have hDigit : c ‘ n = b ‘ n := by
        by_contra hne
        have hNode := binarySchemeNode_mem F r (baireKernelPrefixes K) hr hF (c := b) hn
        have hDisj : image f (baireKernelCell K (binarySchemeNode F r c (succ n))) ∩
            image f (baireKernelCell K (binarySchemeNode F r b (succ n))) = ∅ := by
          rw [binarySchemeNode_succ F r c hn, binarySchemeNode_succ F r b hn,
            binarySchemeNode_eq_of_prefix F r hn ih]
          have hLeft := range_subset_of_mem_function hc _ (value_mem_range hc hn)
          have hRight := range_subset_of_mem_function hb _ (value_mem_range hb hn)
          rcases (mem_two_iff _).mp hLeft with hLeft | hLeft <;>
            rcases (mem_two_iff _).mp hRight with hRight | hRight
          · exact (hne (hLeft.trans hRight.symm)).elim
          · simpa only [hLeft, hRight, binaryPairChild_zero, binaryPairChild_one] using
              hDisjoint n hn _ hNode
          · simpa only [hLeft, hRight, binaryPairChild_zero, binaryPairChild_one, inter_comm] using
              hDisjoint n hn _ hNode
          · exact (hne (hLeft.trans hRight.symm)).elim
        have hxBoth := mem_inter_iff.mpr
          ⟨hxc (succ n) (ω_succ_closed hn), hxb (succ n) (ω_succ_closed hn)⟩
        rw [hDisj] at hxBoth
        exact not_mem_empty hxBoth
      intro i hi
      rcases mem_succ_iff.mp hi with rfl | hi
      · exact hDigit
      · exact ih i hi
  apply function_ext hc hb
  intro n hn y _ hny
  have hEq := hAll (succ n) (ω_succ_closed hn) n (mem_succ_self n)
  obtain ⟨z, _, hnz⟩ := exists_of_mem_function hb n hn
  have hzy : z = y := (value_eq_of_kpair_mem hb hnz).symm.trans
    (hEq.symm.trans (value_eq_of_kpair_mem hc hny))
  exact hzy ▸ hnz

/-- A closed kernel with uncountable image in every active cylinder yields a continuous
injection of Cantor space into the original Baire image. -/
theorem IsContinuousMap.exists_cantor_injection_of_thick_kernel {f T K : V}
    (hf : IsContinuousMap f (baireSpace : V) T) (hHaus : IsHausdorff T)
    (hK : IsClosed (baireSpace : V) K) (hNonemptyK : IsNonempty K)
    (hThick : ∀ p ∈ baireKernelPrefixes K, ¬ image f (baireKernelCell K p) ≤# (ω : V)) :
    ∃ g, IsContinuousMap g (cantorSpace : V) T ∧ Injective g ∧ range g ⊆ range f := by
  obtain ⟨s, hs, hSplit⟩ := exists_baireKernel_splitSelector hf hHaus hThick
  have hFDef : ℒₛₑₜ-function₁[V] (fun q ↦ s ‘ (kpair.π₂ q)) := by zdef
  have hFMap : ∀ q ∈ (ω : V) ×ˢ baireKernelPrefixes K,
      s ‘ (kpair.π₂ q) ∈ (baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K) := fun q hq ↦ by
    obtain ⟨_, _, p, hp, rfl⟩ := mem_prod_iff.mp hq
    simpa only [kpair.π₂_kpair] using range_subset_of_mem_function hs _ (value_mem_range hs hp)
  let F := graphOfDefinable ((ω : V) ×ˢ baireKernelPrefixes K)
    ((baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K)) (fun q ↦ s ‘ (kpair.π₂ q)) hFDef
  have hF : F ∈ ((baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K)) ^
      ((ω : V) ×ˢ baireKernelPrefixes K) := graphOfDefinable_mem_function hFDef hFMap
  have hFValue (n : V) (hn : n ∈ (ω : V)) (p : V) (hp : p ∈ baireKernelPrefixes K) :
      F ‘ ⟨n, p⟩ₖ = s ‘ p := by
    simpa only [kpair.π₂_kpair] using
      value_graphOfDefinable hFDef hFMap (kpair_mem_iff.mpr ⟨hn, hp⟩)
  have hFActive (n : V) (hn : n ∈ (ω : V)) (p : V) (hp : p ∈ baireKernelPrefixes K) :
      F ‘ ⟨n, p⟩ₖ ∈ (baireKernelPrefixes K) ×ˢ (baireKernelPrefixes K) :=
    range_subset_of_mem_function hF _ (value_mem_range hF (kpair_mem_iff.mpr ⟨hn, hp⟩))
  have hRoot : (baireSchemeRoot : V) ∈ baireKernelPrefixes K := by
    obtain ⟨a, ha⟩ := hNonemptyK
    have haB : a ∈ (ω : V) ^ (ω : V) := by simpa only [space_baireSpace] using hK.1 a ha
    refine mem_baireKernelPrefixes.mpr ⟨baireSchemeRoot_mem, a, mem_inter_iff.mpr ⟨ha, ?_⟩⟩
    simp only [baireSchemeRoot, kpair.π₁_kpair, kpair.π₂_kpair, mem_bairePrefixNeighborhood]
    exact ⟨haB, fun _ hi ↦ (not_mem_empty (zero_def (V := V) ▸ hi)).elim⟩
  obtain ⟨h, hCont, hCell⟩ := exists_continuous_baireKernel_schemeMap hK hRoot hFActive
    fun n hn p hp ↦ by rw [hFValue n hn p hp]; exact ⟨(hSplit p hp).1, (hSplit p hp).2.1⟩
  have hg := hCont.comp hf
  refine ⟨compose h f, hg, fun c b x hcx hbx ↦ ?_, fun x hx ↦ ?_⟩
  · have hcS := (mem_of_mem_functions hg.1 hcx).1
    have hbS := (mem_of_mem_functions hg.1 hbx).1
    have hc : c ∈ (2 : V) ^ (ω : V) := by rwa [← space_cantorSpace]
    have hb : b ∈ (2 : V) ^ (ω : V) := by rwa [← space_cantorSpace]
    obtain ⟨a, hca, hax⟩ := kpair_mem_compose_iff.mp hcx
    obtain ⟨d, hbd, hdx⟩ := kpair_mem_compose_iff.mp hbx
    rw [← value_eq_of_kpair_mem hCont.1 hca] at hax
    rw [← value_eq_of_kpair_mem hCont.1 hbd] at hdx
    exact binaryKernelBranches_eq_of_common_image hRoot hFActive
      (fun n hn p hp ↦ by rw [hFValue n hn p hp]; exact (hSplit p hp).2.2) hc hb
      (fun n hn ↦ mem_image_iff.mpr ⟨h ‘ c, hCell c hc n hn, hax⟩)
      (fun n hn ↦ mem_image_iff.mpr ⟨h ‘ b, hCell b hb n hn, hdx⟩)
  · obtain ⟨c, hcx⟩ := mem_range_iff.mp hx
    obtain ⟨a, _, hax⟩ := kpair_mem_compose_iff.mp hcx
    exact mem_range_iff.mpr ⟨a, hax⟩

/-! ### Perfect-set theorem for continuous Baire images -/

/-- **Perfect-set theorem for continuous Baire images** (in `ZF + CC`): an uncountable
continuous image of Baire space in any Hausdorff space contains a compact, nonempty
perfect subset homeomorphic to Cantor space. -/
theorem IsContinuousMap.exists_perfect_cantorSubset {f T : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hCC : HasCountableChoice V) (hUncount : ¬ range f ≤# (ω : V)) :
    ∃ g, IsTopologicalEmbedding g (cantorSpace : V) T ∧ range g ⊆ range f ∧
      IsCompactSubset T (range g) ∧ IsPerfect T (range g) ∧ IsNonempty (range g) := by
  have hSecond : IsSecondCountable (baireSpace : V) := by
    simpa only [baireMetricSpace_topologicalSpace_eq] using
      (baireMetricSpace_isPolishMetricSpace (V := V)).secondCountable
  obtain ⟨B, hCount, hBasis⟩ := hSecond
  obtain ⟨K, hK, hKUncount, hLocal⟩ :=
    exists_uncountable_image_kernel baireSpace_isTopologicalSpace hCC hBasis hCount hf.1 hUncount
  obtain ⟨x, hx, _⟩ := exists_two_of_not_cardLE_omega hKUncount
  obtain ⟨a, ha, _⟩ := mem_image_iff.mp hx
  have hThick : ∀ p ∈ baireKernelPrefixes K,
      ¬ image f (baireKernelCell K p) ≤# (ω : V) := fun p hp ↦ by
    obtain ⟨hp, c, hc⟩ := mem_baireKernelPrefixes.mp hp
    obtain ⟨hcFun, hAgree⟩ := mem_bairePrefixNeighborhood.mp (mem_inter_iff.mp hc).2
    have hn : kpair.π₁ p ∈ (ω : V) := by
      obtain ⟨n, hn, _, _, he⟩ := mem_prod_iff.mp (mem_denseSequencePrefixParameters_iff.mp hp).1
      simpa only [he, kpair.π₁_kpair] using hn
    have hOpen : bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p) ∈
        Topology.topology (baireSpace : V) := by
      rw [← bairePrefixNeighborhood_eq_of_values hAgree]
      exact bairePrefixNeighborhood_open hcFun hn
    exact hLocal _ hOpen ⟨c, hc⟩
  obtain ⟨g, hg, hInj, hRange⟩ :=
    hf.exists_cantor_injection_of_thick_kernel hHaus hK ⟨a, ha⟩ hThick
  have hCompact : IsCompactSubset (cantorSpace : V) (Topology.space (cantorSpace : V)) :=
    cantorSpace_isCompact (V := V)
  have hPerfect := hg.perfect_range_of_compact cantorSpace_isTopologicalSpace hT hHaus
    hCompact hInj (fun _ hx ↦ cantorSpace_isLimitPoint hx)
  have hNonempty : IsNonempty (range g) := by
    have hcDef : ℒₛₑₜ-function₁[V] (fun _ : V ↦ (0 : V)) := by zdef
    let c := graphOfDefinable (ω : V) (2 : V) (fun _ ↦ (0 : V)) hcDef
    have hc : c ∈ (2 : V) ^ (ω : V) :=
      graphOfDefinable_mem_function hcDef fun _ _ ↦ (mem_two_iff _).mpr (Or.inl rfl)
    have hcS : c ∈ Topology.space (cantorSpace : V) := by rwa [space_cantorSpace]
    exact ⟨g ‘ c, value_mem_range hg.1 hcS⟩
  exact ⟨g, hg.isTopologicalEmbedding_of_compact cantorSpace_isTopologicalSpace hT hHaus
    hCompact hInj, hRange, hg.range_compact hCompact, hPerfect, hNonempty⟩

/-- Set-level perfect-set theorem for continuous images of Baire space. -/
theorem exists_perfectSubset_of_uncountable_baireImage {T A : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T) (hCC : HasCountableChoice V)
    (hImage : ∃ f, IsContinuousMap f (baireSpace : V) T ∧ range f = A)
    (hUncount : ¬ A ≤# (ω : V)) :
    ∃ P, P ⊆ A ∧ IsNonempty P ∧ IsCompactSubset T P ∧ IsPerfect T P ∧
      ∃ g, IsTopologicalEmbedding g (cantorSpace : V) T ∧ range g = P := by
  obtain ⟨f, hf, rfl⟩ := hImage
  obtain ⟨g, hEmbed, hSub, hCompact, hPerfect, hNonempty⟩ :=
    hf.exists_perfect_cantorSubset hT hHaus hCC hUncount
  exact ⟨range g, hSub, hNonempty, hCompact, hPerfect, g, hEmbed, rfl⟩

end FFL.FirstOrder.SetTheory
