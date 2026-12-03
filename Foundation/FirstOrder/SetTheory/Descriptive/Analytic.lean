module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Descriptive.Borel
public import Foundation.FirstOrder.SetTheory.Descriptive.Continuous
public import Foundation.FirstOrder.SetTheory.Descriptive.Universal
public import Foundation.FirstOrder.SetTheory.Descriptive.Polish

/-!
# Analytic Sets, the Suslin Operation, and Lusin Separation

This file develops the classical theory of analytic ($\Sigma^1_1$) sets in
Polish and Hausdorff spaces in $\mathrm{ZF}$ (making countable choice explicit
wherever countable selections are used):

- closed Baire projections (`firstProjection`, `IsClosedBaireProjection`) and
  their closure under countable unions and intersections
  (`isClosedBaireProjection_sUnion`, `isClosedBaireProjection_countable_intersection`,
  `IsMetricOn.borel_isClosedBaireProjection`);
- equivalence between closed projections and continuous Baire images in Polish
  spaces (`IsPolishMetricOn.closedProjection_iff_baireImage`,
  `IsPolishMetricOn.borel_exists_continuous_baireMap`);
- the Suslin operation on length-tagged finite prefixes (`suslinOperation`,
  `IsClosedSuslinScheme`, `IsPolishMetricOn.suslinScheme_iff_baireImage`) and
  choice-free branch extraction (`exists_baireScheme_branch`);
- Lusin separation for disjoint continuous Baire images in Hausdorff spaces
  (`borelSeparated_of_disjoint_baireImages`) and Suslin's theorem that sets
  which are both analytic and coanalytic are Borel
  (`mem_borelSets_of_complementary_baireImages`).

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

/-! ### Length-tagged finite sequence parameters -/

/-- Length-tagged finite sequences `⟨n, c⟩ₖ` with `n ∈ ω` and `c ∈ ω ^ n`. -/
noncomputable def denseSequencePrefixParameters : V := finiteOmegaSeqs

theorem denseSequencePrefixParameters_cardLE_omega :
    (denseSequencePrefixParameters : V) ≤# (ω : V) :=
  finiteOmegaSeqs_cardLE_omega

theorem kpair_mem_denseSequencePrefixParameters_iff {n c : V} :
    ⟨n, c⟩ₖ ∈ (denseSequencePrefixParameters : V) ↔ n ∈ (ω : V) ∧ c ∈ (ω : V) ^ n := by
  simp only [denseSequencePrefixParameters, mem_finiteOmegaSeqs_iff, kpair_iff]
  exact ⟨fun ⟨N, hN, d, hd, h1, h2⟩ ↦ ⟨h1 ▸ hN, h1 ▸ h2 ▸ hd⟩,
    fun ⟨hn, hc⟩ ↦ ⟨n, hn, c, hc, rfl, rfl⟩⟩

theorem mem_denseSequencePrefixParameters_iff {p : V} :
    p ∈ (denseSequencePrefixParameters : V) ↔
      p ∈ (ω : V) ×ˢ ℘ ((ω : V) ×ˢ (ω : V)) ∧ kpair.π₂ p ∈ (ω : V) ^ kpair.π₁ p := by
  simp only [denseSequencePrefixParameters, mem_finiteOmegaSeqs_iff]
  constructor
  · rintro ⟨N, hN, c, hc, rfl⟩
    refine ⟨kpair_mem_iff.mpr ⟨hN, mem_power_iff.mpr fun z hz ↦ ?_⟩,
      by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hc⟩
    obtain ⟨i, hi, v, hv, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hc z hz)
    exact kpair_mem_iff.mpr ⟨IsOrdinal.ω.transitive _ hN _ hi, hv⟩
  · rintro ⟨hpProd, hpFun⟩
    obtain ⟨N, hN, c, _, rfl⟩ := mem_prod_iff.mp hpProd
    exact ⟨N, hN, c, by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hpFun, rfl⟩

/-! ### Closed Baire projections and Borel closure -/

/-- First-coordinate projection with explicit ambient carriers. -/
noncomputable def firstProjection (R X Y : V) : V :=
  sep X (fun x ↦ ∃ y ∈ Y, ⟨x, y⟩ₖ ∈ R) (by zdef)

instance firstProjection.definable : ℒₛₑₜ-function₃[V] firstProjection := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A R X Y ↦
      ∀ x, x ∈ A ↔ x ∈ X ∧ ∃ y ∈ Y, ⟨x, y⟩ₖ ∈ R) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = firstProjection (v 1) (v 2) (v 3) ↔ _
  simp only [firstProjection, mem_ext_iff, mem_sep_iff]

@[simp] theorem mem_firstProjection {R X Y x : V} :
    x ∈ firstProjection R X Y ↔ x ∈ X ∧ ∃ y ∈ Y, ⟨x, y⟩ₖ ∈ R := mem_sep_iff

/-- `A` is the first projection of a closed subset of `T × baireSpace`. -/
def IsClosedBaireProjection (T A : V) : Prop :=
  ∃ C, IsClosed (binaryProductSpace T (baireSpace : V)) C ∧
    firstProjection C (Topology.space T) (Topology.space (baireSpace : V)) = A

instance IsClosedBaireProjection.definable : ℒₛₑₜ-relation[V] IsClosedBaireProjection := by
  unfold IsClosedBaireProjection; zdef

theorem isClosedBaireProjection_definable (T : V) :
    ℒₛₑₜ-predicate[V] (IsClosedBaireProjection T) := by zdef

theorem baireSpace_isNonempty : IsNonempty (Topology.space (baireSpace : V)) := by
  have hfDef : ℒₛₑₜ-function₁[V] (fun _ : V ↦ (0 : V)) := by zdef
  have hfMap : ∀ _ ∈ (ω : V), (0 : V) ∈ (ω : V) := fun _ _ ↦ zero_mem_ω
  refine ⟨graphOfDefinable (ω : V) (ω : V) (fun _ ↦ (0 : V)) hfDef, ?_⟩
  rw [space_baireSpace]
  exact graphOfDefinable_mem_function hfDef hfMap

theorem IsClosed.prod_space {T S A : V} (hA : IsClosed T A)
    (hT : IsTopologicalSpace T) (hS : IsTopologicalSpace S) :
    IsClosed (binaryProductSpace T S) (A ×ˢ Topology.space S) := by
  refine ⟨by simpa only [space_binaryProductSpace] using
    prod_subset_prod_of_subset hA.1 (subset_refl _), ?_⟩
  apply mem_binaryProductSpace_of_local_rectangles hT hS
  · intro p hp
    simpa only [space_binaryProductSpace] using (mem_sdiff_iff.mp hp).1
  · intro x hx y hy hxy
    have hxA : x ∉ A := fun hxA ↦ (mem_sdiff_iff.mp hxy).2 (kpair_mem_iff.mpr ⟨hxA, hy⟩)
    refine ⟨Topology.space T \ A, hA.2, Topology.space S,
      hS.space_mem_topology, mem_sdiff_iff.mpr ⟨hx, hxA⟩, hy, fun p hp ↦ ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    refine mem_sdiff_iff.mpr ⟨?_, fun hab ↦ (mem_sdiff_iff.mp ha).2 (kpair_mem_iff.mp hab).1⟩
    rw [space_binaryProductSpace]
    exact kpair_mem_iff.mpr ⟨(mem_sdiff_iff.mp ha).1, hb⟩

theorem IsClosed.isClosedBaireProjection {T A : V}
    (hA : IsClosed T A) (hT : IsTopologicalSpace T) :
    IsClosedBaireProjection T A := by
  refine ⟨A ×ˢ Topology.space (baireSpace : V),
    hA.prod_space hT baireSpace_isTopologicalSpace, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨_, _, _, hxy⟩ := mem_firstProjection.mp hx
    exact (kpair_mem_iff.mp hxy).1
  · intro hx
    obtain ⟨y, hy⟩ := baireSpace_isNonempty (V := V)
    exact mem_firstProjection.mpr ⟨hA.1 x hx, y, hy, kpair_mem_iff.mpr ⟨hx, hy⟩⟩

theorem firstProjection_inverse {f X Y : V} (hf : f ∈ X ^ Y) :
    firstProjection (inverse f) X Y = range f := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, _, _, hxy⟩ := mem_firstProjection.mp hx
    exact mem_range_of_kpair_mem (kpair_mem_inverse_iff.mp hxy)
  · intro hx
    obtain ⟨y, hyx⟩ := mem_range_iff.mp hx
    obtain ⟨hy, hxX⟩ := mem_of_mem_functions hf hyx
    exact mem_firstProjection.mpr ⟨hxX, y, hy, kpair_mem_inverse_iff.mpr hyx⟩

/-- Every continuous Baire image in a Hausdorff space is a closed projection, in `ZF`. -/
theorem IsContinuousMap.range_isClosedBaireProjection {f T : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T) :
    IsClosedBaireProjection T (range f) :=
  ⟨inverse f, hf.inverse_isClosed baireSpace_isTopologicalSpace hT hHaus,
    firstProjection_inverse hf.1⟩

/-- Simultaneously impose countably many closed witness conditions using the rows of one Baire
parameter. -/
noncomputable def closedProjectionIntersection (b C X : V) : V :=
  sep (X ×ˢ ((ω : V) ^ (ω : V)))
    (fun p ↦ ∀ n ∈ (ω : V), ⟨kpair.π₁ p, baireRow b n (kpair.π₂ p)⟩ₖ ∈ C ‘ n) (by zdef)

@[simp] theorem pair_mem_closedProjectionIntersection {b C X x y : V} :
    ⟨x, y⟩ₖ ∈ closedProjectionIntersection b C X ↔
      x ∈ X ∧ y ∈ (ω : V) ^ (ω : V) ∧
        ∀ n ∈ (ω : V), ⟨x, baireRow b n y⟩ₖ ∈ C ‘ n := by
  simp only [closedProjectionIntersection, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem closedProjectionIntersection_isClosed {b C T : V}
    (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V))
    (hT : IsTopologicalSpace T)
    (hC : ∀ n ∈ (ω : V), IsClosed (binaryProductSpace T (baireSpace : V)) (C ‘ n)) :
    IsClosed (binaryProductSpace T (baireSpace : V))
      (closedProjectionIntersection b C (Topology.space T)) := by
  let P := binaryProductSpace T (baireSpace : V)
  have hP : IsTopologicalSpace P :=
    binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace
  let F := fun n ↦ binarySecondMap (Topology.space T)
    (Topology.space (baireSpace : V)) (Topology.space (baireSpace : V)) (baireRowMap b n)
  have hF (n : V) (hn : n ∈ (ω : V)) : IsContinuousMap (F n) P P :=
    (baireRowMap_continuous hb.1 hn).binarySecondMap hT baireSpace_isTopologicalSpace
  have hPre (n : V) (hn : n ∈ (ω : V)) :
      IsClosed P (filterPreimage (F n) (Topology.space P) (C ‘ n)) :=
    (hF n hn).closed_preimage (hC n hn)
  refine ⟨by rw [space_binaryProductSpace, space_baireSpace]; exact sep_subset, ?_⟩
  apply hP.basisTopology_subset (B := Topology.topology P) (subset_refl _)
  refine mem_basisTopology_iff.mpr ⟨fun p hp ↦ (mem_sdiff_iff.mp hp).1, fun p hp ↦ ?_⟩
  obtain ⟨hpP, hpD⟩ := mem_sdiff_iff.mp hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp
    (show p ∈ Topology.space T ×ˢ Topology.space (baireSpace : V) from
      by simpa only [P, space_binaryProductSpace] using hpP)
  have hyFun : y ∈ (ω : V) ^ (ω : V) := by rwa [← space_baireSpace]
  have hnot : ¬ ∀ n ∈ (ω : V), ⟨x, baireRow b n y⟩ₖ ∈ C ‘ n :=
    fun h ↦ hpD (pair_mem_closedProjectionIntersection.mpr ⟨hx, hyFun, h⟩)
  obtain ⟨n, hn⟩ := not_forall.mp hnot
  obtain ⟨hn, hbad⟩ := Classical.not_imp.mp hn
  have hRowMem : baireRowMap b n ∈
      Topology.space (baireSpace : V) ^ Topology.space (baireSpace : V) := by
    simpa only [space_baireSpace] using baireRowMap_mem hb.1 hn
  refine ⟨Topology.space P \ filterPreimage (F n) (Topology.space P) (C ‘ n),
    (hPre n hn).2, ?_, fun q hq ↦ ?_⟩
  · refine mem_sdiff_iff.mpr ⟨(by
      simpa only [P, space_binaryProductSpace] using kpair_mem_iff.mpr ⟨hx, hy⟩), fun hmem ↦ ?_⟩
    have hm := (mem_filterPreimage.mp hmem).2
    rw [binarySecondMap_value hRowMem hx hy, baireRowMap_value hb.1 hn hyFun] at hm
    exact hbad hm
  · obtain ⟨hqP, hqPre⟩ := mem_sdiff_iff.mp hq
    refine mem_sdiff_iff.mpr ⟨hqP, fun hqD ↦ ?_⟩
    obtain ⟨a, ha, z, hz, rfl⟩ := mem_prod_iff.mp
      (show q ∈ Topology.space T ×ˢ Topology.space (baireSpace : V) from
        by simpa only [P, space_binaryProductSpace] using hqP)
    have hzFun : z ∈ (ω : V) ^ (ω : V) := by rwa [← space_baireSpace]
    apply hqPre
    refine mem_filterPreimage.mpr ⟨hqP, ?_⟩
    rw [binarySecondMap_value hRowMem ha hz, baireRowMap_value hb.1 hn hzFun]
    exact (pair_mem_closedProjectionIntersection.mp hqD).2.2 n hn

theorem firstProjection_closedProjectionIntersection (hCC : HasCountableChoice V)
    {b C X x : V} (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V)) :
    x ∈ firstProjection (closedProjectionIntersection b C X) X ((ω : V) ^ (ω : V)) ↔
      x ∈ X ∧ ∀ n ∈ (ω : V), x ∈ firstProjection (C ‘ n) X ((ω : V) ^ (ω : V)) := by
  constructor
  · intro hx
    obtain ⟨hxX, y, hy, hxy⟩ := mem_firstProjection.mp hx
    exact ⟨hxX, fun n hn ↦ mem_firstProjection.mpr ⟨hxX,
      baireRow b n y, baireRow_mem hb.1 hn hy,
      (pair_mem_closedProjectionIntersection.mp hxy).2.2 n hn⟩⟩
  · rintro ⟨hxX, hAll⟩
    obtain ⟨p, hp, hSelected⟩ := hCC.select_definable_relation
      (Y := (ω : V) ^ (ω : V)) (CardLE.refl (ω : V))
      (fun n y ↦ ⟨x, y⟩ₖ ∈ C ‘ n) (by zdef)
      fun n hn ↦ (mem_firstProjection.mp (hAll n hn)).2
    obtain ⟨y, hy, hRows⟩ := baireRow_simultaneously_surjective hb hp
    exact mem_firstProjection.mpr ⟨hxX, y, hy, pair_mem_closedProjectionIntersection.mpr
      ⟨hxX, hy, fun n hn ↦ by rw [hRows n hn]; exact hSelected n hn⟩⟩

theorem isClosedBaireProjection_countable_intersection (hCC : HasCountableChoice V)
    {T A : V} (hT : IsTopologicalSpace T)
    (hA : ∀ n ∈ (ω : V), IsClosedBaireProjection T (A ‘ n)) :
    IsClosedBaireProjection T
      (sep (Topology.space T) (fun x ↦ ∀ n ∈ (ω : V), x ∈ A ‘ n) (by zdef)) := by
  let P := binaryProductSpace T (baireSpace : V)
  let X := Topology.space T
  let Y := Topology.space (baireSpace : V)
  obtain ⟨C, _, hSelected⟩ := hCC.select_definable_relation
    (Y := ℘ (Topology.space P)) (CardLE.refl (ω : V))
    (fun n R ↦ IsClosed P R ∧ firstProjection R X Y = A ‘ n) (by zdef) fun n hn ↦ by
      obtain ⟨R, hR, hRA⟩ := hA n hn
      exact ⟨R, mem_power_iff.mpr hR.1, hR, hRA⟩
  obtain ⟨b, hb, _, _⟩ := exists_baire_sequence_coding (V := V)
  refine ⟨closedProjectionIntersection b C X,
    closedProjectionIntersection_isClosed hb hT (fun n hn ↦ (hSelected n hn).1), ?_⟩
  ext x
  rw [space_baireSpace, firstProjection_closedProjectionIntersection hCC hb]
  simp only [mem_sep_iff]
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun n hn ↦ ?_⟩
    have heq := (hSelected n hn).2
    simp only [Y, space_baireSpace] at heq
    rw [← heq]
    exact hall n hn
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun n hn ↦ ?_⟩
    have heq := (hSelected n hn).2
    simp only [Y, space_baireSpace] at heq
    rw [heq]
    exact hall n hn

/-- One coordinate chooses the index; a separate row carries its witness. -/
noncomputable def closedProjectionUnion (b C X : V) : V :=
  sep (X ×ˢ ((ω : V) ^ (ω : V)))
    (fun p ↦ ⟨kpair.π₁ p, baireRow b (succ ∅) (kpair.π₂ p)⟩ₖ ∈
      C ‘ ((kpair.π₂ p) ‘ (b ‘ ⟨∅, ∅⟩ₖ))) (by zdef)

@[simp] theorem pair_mem_closedProjectionUnion {b C X x y : V} :
    ⟨x, y⟩ₖ ∈ closedProjectionUnion b C X ↔
      x ∈ X ∧ y ∈ (ω : V) ^ (ω : V) ∧
        ⟨x, baireRow b (succ ∅) y⟩ₖ ∈ C ‘ (y ‘ (b ‘ ⟨∅, ∅⟩ₖ)) := by
  simp only [closedProjectionUnion, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem baire_tag_row_surjective {b n z : V}
    (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V))
    (hn : n ∈ (ω : V)) (hz : z ∈ (ω : V) ^ (ω : V)) :
    ∃ y ∈ (ω : V) ^ (ω : V), y ‘ (b ‘ ⟨∅, ∅⟩ₖ) = n ∧ baireRow b (succ ∅) y = z := by
  have h0ω : (∅ : V) ∈ (ω : V) := zero_def (V := V) ▸ zero_mem_ω
  have h1ω : succ (∅ : V) ∈ (ω : V) := ω_succ_closed h0ω
  have hkDef : ℒₛₑₜ-function₁[V] (fun _ : V ↦ n) := by zdef
  have hkMap : ∀ _ ∈ (ω : V), n ∈ (ω : V) := fun _ _ ↦ hn
  let k := graphOfDefinable (ω : V) (ω : V) (fun _ ↦ n) hkDef
  have hk : k ∈ (ω : V) ^ (ω : V) := graphOfDefinable_mem_function hkDef hkMap
  have hk0 : k ‘ (∅ : V) = n := value_graphOfDefinable hkDef hkMap h0ω
  obtain ⟨y, hy, hy0, hy1⟩ := baire_two_rows_surjective hb hk hz
  refine ⟨y, hy, ?_, hy1⟩
  rw [← baireRow_value hb.1 h0ω hy h0ω, hy0, hk0]

theorem closedProjectionUnion_isClosed {b C T : V}
    (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V))
    (hT : IsTopologicalSpace T)
    (hC : ∀ n ∈ (ω : V), IsClosed (binaryProductSpace T (baireSpace : V)) (C ‘ n)) :
    IsClosed (binaryProductSpace T (baireSpace : V))
      (closedProjectionUnion b C (Topology.space T)) := by
  have h0ω : (∅ : V) ∈ (ω : V) := zero_def (V := V) ▸ zero_mem_ω
  have h1ω : succ (∅ : V) ∈ (ω : V) := ω_succ_closed h0ω
  let t := b ‘ ⟨(∅ : V), (∅ : V)⟩ₖ
  have ht : t ∈ (ω : V) := range_subset_of_mem_function hb.1 _
    (value_mem_range hb.1 (kpair_mem_iff.mpr ⟨h0ω, h0ω⟩))
  let F := binarySecondMap (Topology.space T) (Topology.space (baireSpace : V))
    (Topology.space (baireSpace : V)) (baireRowMap b (succ ∅))
  have hF : IsContinuousMap F (binaryProductSpace T (baireSpace : V))
      (binaryProductSpace T (baireSpace : V)) :=
    (baireRowMap_continuous hb.1 h1ω).binarySecondMap hT baireSpace_isTopologicalSpace
  have hRowMem : baireRowMap b (succ ∅) ∈
      Topology.space (baireSpace : V) ^ Topology.space (baireSpace : V) := by
    simpa only [space_baireSpace] using baireRowMap_mem hb.1 h1ω
  refine ⟨by rw [space_binaryProductSpace, space_baireSpace]; exact sep_subset, ?_⟩
  apply mem_binaryProductSpace_of_local_rectangles hT baireSpace_isTopologicalSpace
  · intro p hp
    simpa only [space_binaryProductSpace] using (mem_sdiff_iff.mp hp).1
  · intro x hx y hy hxy
    have hyFun : y ∈ (ω : V) ^ (ω : V) := by rwa [← space_baireSpace]
    have hn : y ‘ t ∈ (ω : V) := range_subset_of_mem_function hyFun _ (value_mem_range hyFun ht)
    have hbad : ⟨x, baireRow b (succ ∅) y⟩ₖ ∉ C ‘ (y ‘ t) :=
      fun h ↦ (mem_sdiff_iff.mp hxy).2 (pair_mem_closedProjectionUnion.mpr ⟨hx, hyFun, h⟩)
    have hOpen := hF.2 _ (hC _ hn).2
    have hmem : ⟨x, y⟩ₖ ∈ filterPreimage F
        (Topology.space (binaryProductSpace T (baireSpace : V)))
        (Topology.space (binaryProductSpace T (baireSpace : V)) \ C ‘ (y ‘ t)) := by
      refine mem_filterPreimage.mpr ⟨(by
        simpa only [space_binaryProductSpace] using kpair_mem_iff.mpr ⟨hx, hy⟩), ?_⟩
      rw [binarySecondMap_value hRowMem hx hy, baireRowMap_value hb.1 h1ω hyFun]
      refine mem_sdiff_iff.mpr ⟨?_, hbad⟩
      rw [space_binaryProductSpace, space_baireSpace]
      exact kpair_mem_iff.mpr ⟨hx, baireRow_mem hb.1 h1ω hyFun⟩
    rw [topology_binaryProductSpace] at hOpen
    obtain ⟨_, hLocal⟩ := mem_basisTopology_iff.mp hOpen
    obtain ⟨Q, hQ, hxyQ, hQsub⟩ := hLocal _ hmem
    obtain ⟨_, U, hU, W, hW, rfl⟩ := mem_sep_iff.mp hQ
    obtain ⟨hxU, hyW⟩ := kpair_mem_iff.mp hxyQ
    let E := productCylinder (baireFamily : V) (ω : V) t {y ‘ t}
    have hE := baire_coordinate_cylinder_open ht hn
    refine ⟨U, hU, W ∩ E, baireSpace_isTopologicalSpace.inter_mem hW hE,
      hxU, mem_inter_iff.mpr ⟨hyW, mem_productCylinder_iff.mpr
        ⟨by simpa only [baireSpace, space_productTopologicalSpace] using hy, by simp⟩⟩,
      fun p hp ↦ ?_⟩
    obtain ⟨a, ha, z, hz, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨hzW, hzE⟩ := mem_inter_iff.mp hz
    have hzS := baireSpace_isTopologicalSpace.member_subset_space hW z hzW
    have hzFun : z ∈ (ω : V) ^ (ω : V) := by rwa [← space_baireSpace]
    have haS := hT.member_subset_space hU a ha
    have hzeq : z ‘ t = y ‘ t := by
      simpa only [mem_singleton_iff] using (mem_productCylinder_iff.mp hzE).2
    have hpre := (mem_filterPreimage.mp (hQsub _ (kpair_mem_iff.mpr ⟨ha, hzW⟩))).2
    rw [binarySecondMap_value hRowMem haS hzS, baireRowMap_value hb.1 h1ω hzFun] at hpre
    refine mem_sdiff_iff.mpr ⟨(by
      simpa only [space_binaryProductSpace] using kpair_mem_iff.mpr ⟨haS, hzS⟩), fun hD ↦ ?_⟩
    have hDz := (pair_mem_closedProjectionUnion.mp hD).2.2
    change ⟨a, baireRow b (succ ∅) z⟩ₖ ∈ C ‘ (z ‘ t) at hDz
    rw [hzeq] at hDz
    exact (mem_sdiff_iff.mp hpre).2 hDz

theorem firstProjection_closedProjectionUnion {b C X x : V}
    (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V)) :
    x ∈ firstProjection (closedProjectionUnion b C X) X ((ω : V) ^ (ω : V)) ↔
      ∃ n ∈ (ω : V), x ∈ firstProjection (C ‘ n) X ((ω : V) ^ (ω : V)) := by
  have h0ω : (∅ : V) ∈ (ω : V) := zero_def (V := V) ▸ zero_mem_ω
  have h1ω : succ (∅ : V) ∈ (ω : V) := ω_succ_closed h0ω
  constructor
  · intro hx
    obtain ⟨hxX, y, hy, hD⟩ := mem_firstProjection.mp hx
    have ht : b ‘ ⟨(∅ : V), (∅ : V)⟩ₖ ∈ (ω : V) :=
      range_subset_of_mem_function hb.1 _ (value_mem_range hb.1 (kpair_mem_iff.mpr ⟨h0ω, h0ω⟩))
    exact ⟨_, range_subset_of_mem_function hy _ (value_mem_range hy ht),
      mem_firstProjection.mpr ⟨hxX, _, baireRow_mem hb.1 h1ω hy,
        (pair_mem_closedProjectionUnion.mp hD).2.2⟩⟩
  · rintro ⟨n, hn, hx⟩
    obtain ⟨hxX, z, hz, hxz⟩ := mem_firstProjection.mp hx
    obtain ⟨y, hy, hTag, hRow⟩ := baire_tag_row_surjective hb hn hz
    exact mem_firstProjection.mpr ⟨hxX, y, hy,
      pair_mem_closedProjectionUnion.mpr ⟨hxX, hy, by rwa [hTag, hRow]⟩⟩

theorem isClosedBaireProjection_countable_union (hCC : HasCountableChoice V)
    {T A : V} (hT : IsTopologicalSpace T)
    (hA : ∀ n ∈ (ω : V), IsClosedBaireProjection T (A ‘ n)) :
    IsClosedBaireProjection T
      (sep (Topology.space T) (fun x ↦ ∃ n ∈ (ω : V), x ∈ A ‘ n) (by zdef)) := by
  let P := binaryProductSpace T (baireSpace : V)
  let X := Topology.space T
  let Y := Topology.space (baireSpace : V)
  obtain ⟨C, _, hSelected⟩ := hCC.select_definable_relation
    (Y := ℘ (Topology.space P)) (CardLE.refl (ω : V))
    (fun n R ↦ IsClosed P R ∧ firstProjection R X Y = A ‘ n) (by zdef) fun n hn ↦ by
      obtain ⟨R, hR, hRA⟩ := hA n hn
      exact ⟨R, mem_power_iff.mpr hR.1, hR, hRA⟩
  obtain ⟨b, hb, _, _⟩ := exists_baire_sequence_coding (V := V)
  refine ⟨closedProjectionUnion b C X,
    closedProjectionUnion_isClosed hb hT (fun n hn ↦ (hSelected n hn).1), ?_⟩
  ext x
  rw [space_baireSpace, firstProjection_closedProjectionUnion hb]
  simp only [mem_sep_iff]
  constructor
  · rintro ⟨n, hn, hx⟩
    have hxX := (mem_firstProjection.mp hx).1
    have heq := (hSelected n hn).2
    simp only [Y, space_baireSpace] at heq
    rw [heq] at hx
    exact ⟨hxX, n, hn, hx⟩
  · rintro ⟨hxX, n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    have heq := (hSelected n hn).2
    simp only [Y, space_baireSpace] at heq
    rwa [heq]

theorem IsClosedBaireProjection.subset_space {T A : V}
    (hA : IsClosedBaireProjection T A) : A ⊆ Topology.space T := by
  obtain ⟨_, _, rfl⟩ := hA
  exact sep_subset

theorem isClosedBaireProjection_empty {T : V} (hT : IsTopologicalSpace T) :
    IsClosedBaireProjection T (∅ : V) :=
  hT.closed_empty.isClosedBaireProjection hT

theorem isClosedBaireProjection_space {T : V} (hT : IsTopologicalSpace T) :
    IsClosedBaireProjection T (Topology.space T) :=
  hT.closed_space.isClosedBaireProjection hT

theorem isClosedBaireProjection_sUnion (hCC : HasCountableChoice V) {T H : V}
    (hT : IsTopologicalSpace T) (hc : H ≤# (ω : V))
    (hH : ∀ A ∈ H, IsClosedBaireProjection T A) :
    IsClosedBaireProjection T (⋃ˢ H) := by
  by_cases hNe : IsNonempty H
  · obtain ⟨e, he, hRange⟩ := exists_surjection_of_cardLE hNe hc
    have hUnion := isClosedBaireProjection_countable_union hCC hT
      fun n hn ↦ hH _ (range_subset_of_mem_function he _ (value_mem_range he hn))
    have hEq : sep (Topology.space T) (fun x ↦ ∃ n ∈ (ω : V), x ∈ e ‘ n) (by zdef) = ⋃ˢ H := by
      ext x
      constructor
      · intro hx
        obtain ⟨_, n, hn, hx⟩ := mem_sep_iff.mp hx
        exact mem_sUnion_iff.mpr
          ⟨e ‘ n, range_subset_of_mem_function he _ (value_mem_range he hn), hx⟩
      · intro hx
        obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
        have hAr : A ∈ range e := by rwa [hRange]
        obtain ⟨n, hnA⟩ := mem_range_iff.mp hAr
        have hn := (mem_of_mem_functions he hnA).1
        exact mem_sep_iff.mpr ⟨(hH A hA).subset_space x hxA, n, hn,
          by simpa only [value_eq_of_kpair_mem he hnA] using hxA⟩
    exact hEq ▸ hUnion
  · have hEmpty : H = ∅ := by
      ext x
      simp only [not_mem_empty, iff_false]
      exact fun hx ↦ hNe ⟨x, hx⟩
    rw [hEmpty]
    simpa using isClosedBaireProjection_empty hT

theorem isClosedBaireProjection_complement_sUnion (hCC : HasCountableChoice V) {T H : V}
    (hT : IsTopologicalSpace T) (hc : H ≤# (ω : V))
    (hH : ∀ A ∈ H, IsClosedBaireProjection T (Topology.space T \ A)) :
    IsClosedBaireProjection T (Topology.space T \ ⋃ˢ H) := by
  by_cases hNe : IsNonempty H
  · obtain ⟨e, he, hRange⟩ := exists_surjection_of_cardLE hNe hc
    have hgDef : ℒₛₑₜ-function₁[V] (fun n ↦ Topology.space T \ e ‘ n) := by zdef
    have hgMap : ∀ n ∈ (ω : V), Topology.space T \ e ‘ n ∈ ℘ (Topology.space T) :=
      fun _ _ ↦ mem_power_iff.mpr fun _ hx ↦ (mem_sdiff_iff.mp hx).1
    let g := graphOfDefinable (ω : V) (℘ (Topology.space T))
      (fun n ↦ Topology.space T \ e ‘ n) hgDef
    have hg : g ∈ (℘ (Topology.space T)) ^ (ω : V) := graphOfDefinable_mem_function hgDef hgMap
    have hVal : ∀ n ∈ (ω : V), g ‘ n = Topology.space T \ e ‘ n :=
      fun n hn ↦ value_graphOfDefinable hgDef hgMap hn
    have hInter := isClosedBaireProjection_countable_intersection hCC hT (A := g) fun n hn ↦ by
      rw [hVal n hn]
      exact hH _ (range_subset_of_mem_function he _ (value_mem_range he hn))
    have hEq : sep (Topology.space T) (fun x ↦ ∀ n ∈ (ω : V), x ∈ g ‘ n) (by zdef) =
        Topology.space T \ ⋃ˢ H := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxT, hall⟩ := mem_sep_iff.mp hx
        refine mem_sdiff_iff.mpr ⟨hxT, fun hxH ↦ ?_⟩
        obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxH
        have hAr : A ∈ range e := by rwa [hRange]
        obtain ⟨n, hnA⟩ := mem_range_iff.mp hAr
        have hn := (mem_of_mem_functions he hnA).1
        have h := hall n hn
        rw [hVal n hn, value_eq_of_kpair_mem he hnA] at h
        exact (mem_sdiff_iff.mp h).2 hxA
      · intro hx
        obtain ⟨hxT, hxH⟩ := mem_sdiff_iff.mp hx
        refine mem_sep_iff.mpr ⟨hxT, fun n hn ↦ ?_⟩
        rw [hVal n hn]
        exact mem_sdiff_iff.mpr ⟨hxT, fun h ↦ hxH (mem_sUnion_iff.mpr
          ⟨e ‘ n, range_subset_of_mem_function he _ (value_mem_range he hn), h⟩)⟩
    exact hEq ▸ hInter
  · have hEmpty : H = ∅ := by
      ext x
      simp only [not_mem_empty, iff_false]
      exact fun hx ↦ hNe ⟨x, hx⟩
    rw [hEmpty]
    have hEq : Topology.space T \ ⋃ˢ (∅ : V) = Topology.space T := by ext x; simp
    rw [hEq]
    exact isClosedBaireProjection_space hT

theorem IsMetricOn.borelSigma_closedProjections (hCC : HasCountableChoice V)
    {d X α A : V} (hd : IsMetricOn d X)
    (hSecond : IsSecondCountable (metricTopologicalSpace d X))
    (hα : IsOrdinal α) (hA : A ∈ borelSigma (metricTopologicalSpace d X) α) :
    IsClosedBaireProjection (metricTopologicalSpace d X) A ∧
      IsClosedBaireProjection (metricTopologicalSpace d X) (X \ A) := by
  let T := metricTopologicalSpace d X
  have hT := hd.metricTopologicalSpace_isTopologicalSpace
  let P : V → Prop := fun α ↦ ∀ A ∈ borelSigma T α,
    IsClosedBaireProjection T A ∧ IsClosedBaireProjection T (X \ A)
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P T; zdef
  have hall : ∀ α : Ordinal V, P α.val := by
    apply transfinite_induction (P := P) hP
    intro α ih A hA
    by_cases hz : α.val = ∅
    · rw [hz, borelSigma_zero] at hA
      obtain ⟨H, hc, heq, hClosed⟩ := hd.open_eq_countable_union_closed hSecond hA
      refine ⟨?_, ?_⟩
      · rw [heq]
        exact isClosedBaireProjection_sUnion hCC hT hc
          fun B hB ↦ (hClosed B hB).isClosedBaireProjection hT
      · simpa only [space_metricTopologicalSpace] using
          (hT.sdiff_isClosed hA).isClosedBaireProjection hT
    · obtain ⟨_, K, hc, heq, hK⟩ := (mem_borelSigma_of_nonzero α.ordinal hz).mp hA
      have hBoth : ∀ B ∈ K, IsClosedBaireProjection T B ∧ IsClosedBaireProjection T (X \ B) := by
        intro B hB
        obtain ⟨β, hβ, hBβ⟩ := hK B hB
        obtain ⟨hBX, hComp⟩ := mem_borelPi.mp hBβ
        have hCompX : X \ B ∈ borelSigma T β := by
          simpa only [T, space_metricTopologicalSpace] using hComp
        have h := ih ⟨β, α.ordinal.of_mem hβ⟩ (Ordinal.lt_def.mpr hβ) _ hCompX
        have hBX' : B ⊆ X := by simpa only [T, space_metricTopologicalSpace] using hBX
        exact ⟨by simpa only [relativeComplement_involutive hBX'] using h.2, h.1⟩
      rw [heq]
      refine ⟨isClosedBaireProjection_sUnion hCC hT hc fun B hB ↦ (hBoth B hB).1, ?_⟩
      simpa only [space_metricTopologicalSpace] using
        isClosedBaireProjection_complement_sUnion hCC hT hc fun B hB ↦
          by simpa only [space_metricTopologicalSpace] using (hBoth B hB).2
  exact hall ⟨α, hα⟩ A hA

theorem IsMetricOn.borel_isClosedBaireProjection (hCC : HasCountableChoice V)
    {d X A : V} (hd : IsMetricOn d X)
    (hSecond : IsSecondCountable (metricTopologicalSpace d X))
    (hA : A ∈ borelSets (metricTopologicalSpace d X)) :
    IsClosedBaireProjection (metricTopologicalSpace d X) A := by
  obtain ⟨α, hα, hAα⟩ :=
    (hd.metricTopologicalSpace_isTopologicalSpace.mem_borelSets_iff_exists_sigma hCC).mp hA
  exact (hd.borelSigma_closedProjections hCC hSecond
    ((hartogs_isOrdinal (ω : V)).of_mem hα) hAα).1

theorem IsPolishMetricOn.borel_isClosedBaireProjection (hCC : HasCountableChoice V)
    {d X A : V} (hd : IsPolishMetricOn d X)
    (hA : A ∈ borelSets (metricTopologicalSpace d X)) :
    IsClosedBaireProjection (metricTopologicalSpace d X) A :=
  hd.1.1.borel_isClosedBaireProjection hCC (hd.1.1.secondCountable_of_separable hd.2) hA

theorem IsPolishMetricSpace.borel_isClosedBaireProjection (hCC : HasCountableChoice V)
    {M A : V} (hM : IsPolishMetricSpace M)
    (hA : A ∈ borelSets (Metric.topologicalSpace M)) :
    IsClosedBaireProjection (Metric.topologicalSpace M) A :=
  IsPolishMetricOn.borel_isClosedBaireProjection hCC hM hA

/-! ### Equivalence of closed projections, Baire images, and Suslin schemes -/

theorem IsPolishMetricOn.closedProjection_exists_continuous_baireMap {d X A : V}
    (hd : IsPolishMetricOn d X) (hA : IsClosedBaireProjection (metricTopologicalSpace d X) A)
    (hNe : IsNonempty A) :
    ∃ J, IsContinuousMap J (baireSpace : V) (metricTopologicalSpace d X) ∧ range J = A := by
  let T := metricTopologicalSpace d X
  let N := Topology.space (baireSpace : V)
  obtain ⟨a, ha⟩ := hNe
  have haX : a ∈ X := by simpa only [space_metricTopologicalSpace] using hA.subset_space a ha
  obtain ⟨f, hf, hfRange⟩ := hd.exists_continuous_baire_surjection ⟨a, haX⟩
  obtain ⟨L, M, hL, hM, hGRange⟩ := hf.exists_baire_product_parameterization
    (by simpa only [space_metricTopologicalSpace] using hfRange)
  let G := binaryPairMap N (Topology.space T) N L M
  have hG : IsContinuousMap G (baireSpace : V) (binaryProductSpace T (baireSpace : V)) :=
    hL.pair_continuous hM baireSpace_isTopologicalSpace
  obtain ⟨C, hC, hCA⟩ := hA
  let E := filterPreimage G N C
  have hE : IsClosed (baireSpace : V) E := hG.closed_preimage hC
  have hENe : IsNonempty E := by
    have haP : a ∈ firstProjection C (Topology.space T) N := by rwa [hCA]
    obtain ⟨_, y, hy, hayC⟩ := mem_firstProjection.mp haP
    have hayR : ⟨a, y⟩ₖ ∈ range G := by
      rw [hGRange]
      exact kpair_mem_iff.mpr ⟨by simpa only [space_metricTopologicalSpace] using haX, hy⟩
    obtain ⟨u, hu⟩ := mem_range_iff.mp hayR
    exact ⟨u, mem_filterPreimage.mpr ⟨(mem_of_mem_functions hG.1 hu).1,
      by simpa only [value_eq_of_kpair_mem hG.1 hu] using hayC⟩⟩
  have hEMetric : IsClosed (Metric.topologicalSpace (baireMetricSpace : V)) E := by
    simpa only [baireMetricSpace_topologicalSpace_eq] using hE
  obtain ⟨H, hHMetric, hHRange⟩ :=
    baireMetricSpace_isPolishMetricSpace.exists_continuous_baireMap_closed hEMetric hENe
  have hH : IsContinuousMap H (baireSpace : V) baireSpace := by
    simpa only [baireMetricSpace_topologicalSpace_eq] using hHMetric
  let J := compose H L
  have hJ : IsContinuousMap J (baireSpace : V) T := hH.comp hL
  refine ⟨J, hJ, subset_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · obtain ⟨c, hcx⟩ := mem_range_iff.mp hx
    have hc := (mem_of_mem_functions hJ.1 hcx).1
    have hu : H ‘ c ∈ E := by rw [← hHRange]; exact value_mem_range hH.1 hc
    obtain ⟨huN, huC⟩ := mem_filterPreimage.mp hu
    have hJx : L ‘ (H ‘ c) = x := by
      rw [← value_compose_eq hH.1 hL.1 hc]
      exact value_eq_of_kpair_mem hJ.1 hcx
    rw [binaryPairMap_value hL.1 hM.1 huN, hJx] at huC
    rw [← hCA]
    exact mem_firstProjection.mpr ⟨(mem_of_mem_functions hJ.1 hcx).2,
      M ‘ (H ‘ c), range_subset_of_mem_function hM.1 _ (value_mem_range hM.1 huN), huC⟩
  · have hxP : x ∈ firstProjection C (Topology.space T) N := by rwa [hCA]
    obtain ⟨hxT, y, hy, hxyC⟩ := mem_firstProjection.mp hxP
    have hxyR : ⟨x, y⟩ₖ ∈ range G := by rw [hGRange]; exact kpair_mem_iff.mpr ⟨hxT, hy⟩
    obtain ⟨u, hu⟩ := mem_range_iff.mp hxyR
    have huN := (mem_of_mem_functions hG.1 hu).1
    have hGu := value_eq_of_kpair_mem hG.1 hu
    have huE : u ∈ E := mem_filterPreimage.mpr ⟨huN, by rwa [hGu]⟩
    have huR : u ∈ range H := by rwa [hHRange]
    obtain ⟨c, hcu⟩ := mem_range_iff.mp huR
    have hc := (mem_of_mem_functions hH.1 hcu).1
    have hLu : L ‘ u = x := by
      rw [binaryPairMap_value hL.1 hM.1 huN] at hGu
      exact (kpair_iff.mp hGu).1
    have hJc : J ‘ c = x := by
      rw [value_compose_eq hH.1 hL.1 hc, value_eq_of_kpair_mem hH.1 hcu, hLu]
    rw [← hJc]
    exact value_mem_range hJ.1 hc

theorem IsPolishMetricOn.closedProjection_iff_baireImage {d X A : V}
    (hd : IsPolishMetricOn d X) (hNe : IsNonempty A) :
    IsClosedBaireProjection (metricTopologicalSpace d X) A ↔
      ∃ F, IsContinuousMap F (baireSpace : V) (metricTopologicalSpace d X) ∧ range F = A :=
  ⟨fun hA ↦ hd.closedProjection_exists_continuous_baireMap hA hNe,
    fun ⟨_, hF, hEq⟩ ↦ hEq ▸ hF.range_isClosedBaireProjection
      hd.1.1.metricTopologicalSpace_isTopologicalSpace
      hd.1.1.metricTopologicalSpace_isHausdorff⟩

theorem IsPolishMetricOn.borel_exists_continuous_baireMap (hCC : HasCountableChoice V)
    {d X A : V} (hd : IsPolishMetricOn d X)
    (hA : A ∈ borelSets (metricTopologicalSpace d X)) (hNe : IsNonempty A) :
    ∃ F, IsContinuousMap F (baireSpace : V) (metricTopologicalSpace d X) ∧ range F = A :=
  hd.closedProjection_exists_continuous_baireMap (hd.borel_isClosedBaireProjection hCC hA) hNe

theorem IsPolishMetricSpace.borel_exists_continuous_baireMap (hCC : HasCountableChoice V)
    {M A : V} (hM : IsPolishMetricSpace M)
    (hA : A ∈ borelSets (Metric.topologicalSpace M)) (hNe : IsNonempty A) :
    ∃ F, IsContinuousMap F (baireSpace : V) (Metric.topologicalSpace M) ∧ range F = A :=
  IsPolishMetricOn.borel_exists_continuous_baireMap hCC hM hA hNe

theorem IsPolishMetricSpace.closedProjection_iff_baireImage {M A : V}
    (hM : IsPolishMetricSpace M) (hNe : IsNonempty A) :
    IsClosedBaireProjection (Metric.topologicalSpace M) A ↔
      ∃ F, IsContinuousMap F (baireSpace : V) (Metric.topologicalSpace M) ∧ range F = A :=
  IsPolishMetricOn.closedProjection_iff_baireImage hM hNe

/-- The Suslin operation: union over branches of the intersection along their finite prefixes. -/
noncomputable def suslinOperation (X F : V) : V :=
  sep X (fun x ↦ ∃ c ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V), x ∈ F ‘ ⟨n, c ↾ n⟩ₖ) (by zdef)

def IsClosedSuslinScheme (T F : V) : Prop :=
  F ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V) ∧
    ∀ p ∈ (denseSequencePrefixParameters : V), IsClosed T (F ‘ p)

/-- Witnessing pairs `(x, c)` for the Suslin operation. -/
noncomputable def suslinWitnessSet (X F : V) : V :=
  sep (X ×ˢ ((ω : V) ^ (ω : V)))
    (fun p ↦ ∀ n ∈ (ω : V), kpair.π₁ p ∈ F ‘ ⟨n, (kpair.π₂ p) ↾ n⟩ₖ) (by zdef)

@[simp] theorem pair_mem_suslinWitnessSet {X F x c : V} :
    ⟨x, c⟩ₖ ∈ suslinWitnessSet X F ↔ x ∈ X ∧ c ∈ (ω : V) ^ (ω : V) ∧
      ∀ n ∈ (ω : V), x ∈ F ‘ ⟨n, c ↾ n⟩ₖ := by
  simp only [suslinWitnessSet, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem baire_restrict_eq_of_prefix {b c n : V}
    (hb : b ∈ (ω : V) ^ (ω : V)) (hc : c ∈ (ω : V) ^ (ω : V))
    (hn : n ∈ (ω : V)) (hEq : ∀ i ∈ n, b ‘ i = c ‘ i) : b ↾ n = c ↾ n := by
  have hnω := IsOrdinal.ω.transitive _ hn
  apply function_ext (restrict_mem_function_of_subset hb hnω)
    (restrict_mem_function_of_subset hc hnω)
  intro i hi y _ hiy
  have hiyb : ⟨i, y⟩ₖ ∈ b := (kpair_mem_restrict_iff.mp hiy).1
  have hcy : c ‘ i = y := (hEq i hi).symm.trans (value_eq_of_kpair_mem hb hiyb)
  obtain ⟨z, _, hiz⟩ := exists_of_mem_function hc i (hnω i hi)
  have hzy : z = y := (value_eq_of_kpair_mem hc hiz).symm.trans hcy
  subst z
  exact kpair_mem_restrict_iff.mpr ⟨hiz, hi⟩

theorem IsClosedSuslinScheme.witness_isClosed {T F : V}
    (hF : IsClosedSuslinScheme T F) (hT : IsTopologicalSpace T) :
    IsClosed (binaryProductSpace T (baireSpace : V)) (suslinWitnessSet (Topology.space T) F) := by
  refine ⟨by rw [space_binaryProductSpace, space_baireSpace]; exact sep_subset, ?_⟩
  apply mem_binaryProductSpace_of_local_rectangles hT baireSpace_isTopologicalSpace
  · intro p hp
    simpa only [space_binaryProductSpace] using (mem_sdiff_iff.mp hp).1
  · intro x hx c hc hxc
    have hcFun : c ∈ (ω : V) ^ (ω : V) := by rwa [← space_baireSpace]
    have hnot : ¬ ∀ n ∈ (ω : V), x ∈ F ‘ ⟨n, c ↾ n⟩ₖ :=
      fun h ↦ (mem_sdiff_iff.mp hxc).2 (pair_mem_suslinWitnessSet.mpr ⟨hx, hcFun, h⟩)
    obtain ⟨n, hn⟩ := not_forall.mp hnot
    obtain ⟨hn, hbad⟩ := Classical.not_imp.mp hn
    have hPrefix : ⟨n, c ↾ n⟩ₖ ∈ (denseSequencePrefixParameters : V) :=
      kpair_mem_denseSequencePrefixParameters_iff.mpr
        ⟨hn, restrict_mem_function_of_subset hcFun (IsOrdinal.ω.transitive _ hn)⟩
    have hClosed := hF.2 _ hPrefix
    refine ⟨Topology.space T \ F ‘ ⟨n, c ↾ n⟩ₖ, hClosed.2,
      bairePrefixNeighborhood c n, bairePrefixNeighborhood_open hcFun hn,
      mem_sdiff_iff.mpr ⟨hx, hbad⟩,
      mem_bairePrefixNeighborhood.mpr ⟨hcFun, fun _ _ ↦ rfl⟩, fun p hp ↦ ?_⟩
    obtain ⟨y, hy, b, hb, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨hyT, hyBad⟩ := mem_sdiff_iff.mp hy
    obtain ⟨hbFun, hbPrefix⟩ := mem_bairePrefixNeighborhood.mp hb
    refine mem_sdiff_iff.mpr ⟨?_, fun hD ↦ ?_⟩
    · rw [space_binaryProductSpace, space_baireSpace]
      exact kpair_mem_iff.mpr ⟨hyT, hbFun⟩
    · have h := (pair_mem_suslinWitnessSet.mp hD).2.2 n hn
      rw [baire_restrict_eq_of_prefix hbFun hcFun hn hbPrefix] at h
      exact hyBad h

theorem firstProjection_suslinWitnessSet (X F : V) :
    firstProjection (suslinWitnessSet X F) X ((ω : V) ^ (ω : V)) = suslinOperation X F := by
  ext x
  simp only [mem_firstProjection, pair_mem_suslinWitnessSet, suslinOperation, mem_sep_iff]
  tauto

theorem IsClosedSuslinScheme.isClosedBaireProjection {T F : V}
    (hF : IsClosedSuslinScheme T F) (hT : IsTopologicalSpace T) :
    IsClosedBaireProjection T (suslinOperation (Topology.space T) F) := by
  refine ⟨suslinWitnessSet (Topology.space T) F, hF.witness_isClosed hT, ?_⟩
  rw [space_baireSpace]
  exact firstProjection_suslinWitnessSet _ _

theorem IsPolishMetricOn.suslinOperation_exists_continuous_baireMap {d X F : V}
    (hd : IsPolishMetricOn d X) (hF : IsClosedSuslinScheme (metricTopologicalSpace d X) F)
    (hNe : IsNonempty (suslinOperation X F)) :
    ∃ g, IsContinuousMap g (baireSpace : V) (metricTopologicalSpace d X) ∧
      range g = suslinOperation X F :=
  hd.closedProjection_exists_continuous_baireMap
    (by simpa only [space_metricTopologicalSpace] using
      hF.isClosedBaireProjection hd.1.1.metricTopologicalSpace_isTopologicalSpace) hNe

/-! ### Baire prefix basis, scheme branches, and closed Suslin schemes -/

instance productCylinder.definable : ℒₛₑₜ-function₄[V] productCylinder := by
  have hd : ℒₛₑₜ-relation₅[V] (fun C F I i U ↦
      ∀ f, f ∈ C ↔ f ∈ productSpace F I ∧ f ‘ i ∈ U) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = productCylinder (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_productCylinder_iff]

/-- Finite-prefix cylinders refine every Baire open neighborhood. -/
theorem bairePrefixNeighborhood_refines_open {c O : V}
    (hO : O ∈ Topology.topology (baireSpace : V)) (hcO : c ∈ O) :
    ∃ n ∈ (ω : V), bairePrefixNeighborhood c n ⊆ O := by
  have hF := baireFamily_isTopologicalFamilyOn (V := V)
  have : IsNonempty (ω : V) := ⟨0, zero_mem_ω⟩
  have hO' : O ∈ basisTopology
      (finiteIntersections (productSubbasis (baireFamily : V) (ω : V))
        (productSpace (baireFamily : V) (ω : V)))
      (productSpace (baireFamily : V) (ω : V)) := by
    simpa only [baireSpace, topology_productTopologicalSpace, productTopology,
      subbasisTopology] using hO
  obtain ⟨_, hLocal⟩ := mem_basisTopology_iff.mp hO'
  obtain ⟨U, hU, hcU, hUO⟩ := hLocal c hcO
  obtain ⟨_, H, hH, hFinite, hNe, rfl⟩ := mem_sep_iff.mp hU
  have : IsNonempty H := hNe
  let Cyl : V → V → V := fun n Z ↦ productCylinder (baireFamily : V) (ω : V) n Z
  let Tops : V → V := fun n ↦ Topology.topology ((baireFamily : V) ‘ n)
  have : ℒₛₑₜ-function₂[V] Cyl := Language.DefinableFunction₄.comp (F := productCylinder)
    (Language.DefinableFunction.const baireFamily) (Language.DefinableFunction.const ω)
    (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)
  have : ℒₛₑₜ-function₁[V] Tops := Language.DefinableFunction₁.comp (F := Topology.topology)
    (Language.DefinableFunction₂.comp (F := value) (Language.DefinableFunction.const baireFamily)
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
  obtain ⟨hbFun, hPrefix⟩ := mem_bairePrefixNeighborhood.mp hb
  rw [hQeq] at hcQ ⊢
  obtain ⟨_, hcCoord⟩ := mem_productCylinder_iff.mp hcQ
  refine mem_productCylinder_iff.mpr ⟨?_, by rw [hPrefix _ hi]; exact hcCoord⟩
  rw [← space_productTopologicalSpace]
  change b ∈ Topology.space (baireSpace : V)
  rwa [space_baireSpace]

/-- The length-tagged empty finite prefix. -/
noncomputable def baireSchemeRoot : V := ⟨(0 : V), (∅ : V)⟩ₖ

theorem baireSchemeRoot_mem : (baireSchemeRoot : V) ∈ (denseSequencePrefixParameters : V) := by
  refine kpair_mem_denseSequencePrefixParameters_iff.mpr ⟨zero_mem_ω,
    mem_function.intro (empty_subset _) fun _ hi ↦
      (not_mem_empty (zero_def (V := V) ▸ hi)).elim⟩

/-- Append one natural digit to a length-tagged finite prefix. -/
noncomputable def baireSchemeChild (p k : V) : V :=
  ⟨succ (kpair.π₁ p), bairePrefixAppend (kpair.π₂ p) (kpair.π₁ p) k⟩ₖ

instance baireSchemeChild.definable : ℒₛₑₜ-function₂[V] baireSchemeChild := by
  unfold baireSchemeChild; zdef

@[simp] theorem baireSchemeChild_fst (p k : V) :
    kpair.π₁ (baireSchemeChild p k) = succ (kpair.π₁ p) := by
  simp only [baireSchemeChild, kpair.π₁_kpair]

@[simp] theorem baireSchemeChild_snd (p k : V) :
    kpair.π₂ (baireSchemeChild p k) = bairePrefixAppend (kpair.π₂ p) (kpair.π₁ p) k := by
  simp only [baireSchemeChild, kpair.π₂_kpair]

theorem baireSchemeChild_mem {p k : V} (hp : p ∈ (denseSequencePrefixParameters : V))
    (hk : k ∈ (ω : V)) : baireSchemeChild p k ∈ (denseSequencePrefixParameters : V) := by
  obtain ⟨hpProd, hpFun⟩ := mem_denseSequencePrefixParameters_iff.mp hp
  obtain ⟨n, hn, c, _, he⟩ := mem_prod_iff.mp hpProd
  have hc : c ∈ (ω : V) ^ n := by simpa only [he, kpair.π₁_kpair, kpair.π₂_kpair] using hpFun
  rw [he]
  simpa only [baireSchemeChild, kpair.π₁_kpair, kpair.π₂_kpair] using
    kpair_mem_denseSequencePrefixParameters_iff.mpr ⟨ω_succ_closed hn, bairePrefixAppend_mem hc hk⟩

/-- A live prefix with a live child at every stage determines a full Baire branch through the
scheme, choice-free. -/
theorem exists_baireScheme_branch {X G x : V}
    (_hG : G ∈ (℘ X) ^ (denseSequencePrefixParameters : V)) (_hx : x ∈ X)
    (hRoot : x ∈ G ‘ (baireSchemeRoot : V))
    (hChild : ∀ p ∈ (denseSequencePrefixParameters : V), x ∈ G ‘ p →
      ∃ k ∈ (ω : V), x ∈ G ‘ (baireSchemeChild p k)) :
    ∃ c ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V), x ∈ G ‘ ⟨n, c ↾ n⟩ₖ := by
  let H : V := sep (denseSequencePrefixParameters : V) (fun p ↦ x ∈ G ‘ p) (by zdef)
  have hRootH : (baireSchemeRoot : V) ∈ H := mem_sep_iff.mpr ⟨baireSchemeRoot_mem, hRoot⟩
  let R : V → V → Prop := fun p k ↦ x ∈ G ‘ (baireSchemeChild p k)
  have hR : ℒₛₑₜ-relation[V] R := by unfold R; zdef
  have hLiveInfo (p : V) (hp : p ∈ H) :
      p ∈ (denseSequencePrefixParameters : V) ∧ x ∈ G ‘ p := mem_sep_iff.mp hp
  obtain ⟨d, hd, hSelect⟩ := exists_leastCodeSelector (I := H) (B := (ω : V))
    (identity_mem_function (ω : V)) (identity_injective (ω : V)) hR
    fun p hp ↦ hChild p (hLiveInfo p hp).1 (hLiveInfo p hp).2
  have hNext (p : V) (hp : p ∈ H) : baireSchemeChild p (d ‘ p) ∈ H :=
    mem_sep_iff.mpr ⟨baireSchemeChild_mem (hLiveInfo p hp).1
      (range_subset_of_mem_function hd _ (value_mem_range hd hp)), hSelect p hp⟩
  have hfDef : ℒₛₑₜ-function₁[V] (fun q ↦ baireSchemeChild (kpair.π₂ q) (d ‘ (kpair.π₂ q))) := by
    zdef
  have hfMap : ∀ q ∈ (ω : V) ×ˢ H, baireSchemeChild (kpair.π₂ q) (d ‘ (kpair.π₂ q)) ∈ H :=
    fun q hq ↦ by
      obtain ⟨_, _, p, hp, rfl⟩ := mem_prod_iff.mp hq
      simpa only [kpair.π₂_kpair] using hNext p hp
  let f := graphOfDefinable ((ω : V) ×ˢ H) H
    (fun q ↦ baireSchemeChild (kpair.π₂ q) (d ‘ (kpair.π₂ q))) hfDef
  have hf : f ∈ H ^ ((ω : V) ×ˢ H) := graphOfDefinable_mem_function hfDef hfMap
  have hFVal (n : V) (hn : n ∈ (ω : V)) (p : V) (hp : p ∈ H) :
      f ‘ ⟨n, p⟩ₖ = baireSchemeChild p (d ‘ p) := by
    simpa only [kpair.π₂_kpair] using
      value_graphOfDefinable hfDef hfMap (kpair_mem_iff.mpr ⟨hn, hp⟩)
  obtain ⟨b, hb, hZero, hSucc⟩ := exists_indexedIteration (f := f) hRootH fun n hn p hp ↦ by
    rw [hFVal n hn p hp]
    exact hNext p hp
  have hLive (n : V) (hn : n ∈ (ω : V)) : b ‘ n ∈ H :=
    range_subset_of_mem_function hb _ (value_mem_range hb hn)
  have hParam (n : V) (hn : n ∈ (ω : V)) : b ‘ n ∈ (denseSequencePrefixParameters : V) :=
    (hLiveInfo _ (hLive n hn)).1
  have hLength : ∀ n ∈ (ω : V), kpair.π₁ (b ‘ n) = n := by
    apply naturalNumber_induction (fun n ↦ kpair.π₁ (b ‘ n) = n) (by zdef)
    · rw [hZero]; simp only [baireSchemeRoot, kpair.π₁_kpair]
    · intro n hn ih
      rw [hSucc n hn, hFVal n hn _ (hLive n hn), baireSchemeChild_fst, ih]
  have hPrefix (n : V) (hn : n ∈ (ω : V)) : kpair.π₂ (b ‘ n) ∈ (ω : V) ^ n := by
    simpa only [hLength n hn] using (mem_denseSequencePrefixParameters_iff.mp (hParam n hn)).2
  have hBound (n : V) (hn : n ∈ (ω : V)) : kpair.π₂ (b ‘ n) ∈ ℘ ((ω : V) ×ˢ (ω : V)) := by
    obtain ⟨_, _, c, hc, he⟩ := mem_prod_iff.mp
      (mem_denseSequencePrefixParameters_iff.mp (hParam n hn)).1
    simpa only [he, kpair.π₂_kpair] using hc
  have haDef : ℒₛₑₜ-function₁[V] (fun n ↦ kpair.π₂ (b ‘ n)) := by zdef
  let a := graphOfDefinable (ω : V) (℘ ((ω : V) ×ˢ (ω : V))) (fun n ↦ kpair.π₂ (b ‘ n)) haDef
  have ha : a ∈ (℘ ((ω : V) ×ˢ (ω : V))) ^ (ω : V) := graphOfDefinable_mem_function haDef hBound
  have hAVal (n : V) (hn : n ∈ (ω : V)) : a ‘ n = kpair.π₂ (b ‘ n) :=
    value_graphOfDefinable haDef hBound hn
  have hPrefixes : ∀ n ∈ (ω : V), a ‘ n ∈ (ω : V) ^ n := fun n hn ↦ by
    rw [hAVal n hn]; exact hPrefix n hn
  have hAppend : ∀ n ∈ (ω : V), ∃ k ∈ (ω : V), a ‘ (succ n) = bairePrefixAppend (a ‘ n) n k :=
    fun n hn ↦ ⟨d ‘ (b ‘ n), range_subset_of_mem_function hd _ (value_mem_range hd (hLive n hn)),
      by rw [hAVal _ (ω_succ_closed hn), hSucc n hn, hFVal n hn _ (hLive n hn),
        baireSchemeChild_snd, hAVal n hn, hLength n hn]⟩
  obtain ⟨c, hc, hAgree⟩ := exists_bairePoint_of_prefixes hPrefixes hAppend
  have hPrefixEq (n : V) (hn : n ∈ (ω : V)) : a ‘ n = c ↾ n := by
    apply function_ext (hPrefixes n hn)
      (restrict_mem_function_of_subset hc (IsOrdinal.ω.transitive _ hn))
    intro i hi y _ hiy
    obtain ⟨z, _, hiz⟩ := exists_of_mem_function hc i (IsOrdinal.ω.transitive _ hn _ hi)
    have hzy : z = y := (value_eq_of_kpair_mem hc hiz).symm.trans
      ((hAgree n hn i hi).trans (value_eq_of_kpair_mem (hPrefixes n hn) hiy))
    subst z
    exact kpair_mem_restrict_iff.mpr ⟨hiz, hi⟩
  have hNodeEq (n : V) (hn : n ∈ (ω : V)) : b ‘ n = ⟨n, a ‘ n⟩ₖ := by
    obtain ⟨i, _, v, _, he⟩ := mem_prod_iff.mp
      (mem_denseSequencePrefixParameters_iff.mp (hParam n hn)).1
    have hTag : i = n := by simpa only [he, kpair.π₁_kpair] using hLength n hn
    have hBody : a ‘ n = v := by rw [hAVal n hn, he, kpair.π₂_kpair]
    rw [he, hTag, hBody]
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  have hLiveX : x ∈ G ‘ (b ‘ n) := (mem_sep_iff.mp (hLive n hn)).2
  rwa [hNodeEq n hn, hPrefixEq n hn] at hLiveX

/-- The image of the cylinder specified by a length-tagged finite prefix. -/
noncomputable def bairePrefixImage (f p : V) : V :=
  image f (bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p))

instance bairePrefixImage.definable : ℒₛₑₜ-function₂[V] bairePrefixImage := by
  unfold bairePrefixImage; zdef

theorem bairePrefixNeighborhood_restricted_parameter {c n : V}
    (hc : c ∈ (ω : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
    bairePrefixNeighborhood (c ↾ n) n = bairePrefixNeighborhood c n := by
  ext b
  simp only [mem_bairePrefixNeighborhood]
  have hVal : ∀ i ∈ n, (c ↾ n) ‘ i = c ‘ i :=
    fun i hi ↦ restrict_value_eq_of_mem_function hc (IsOrdinal.ω.transitive _ hn) hi
  exact ⟨fun ⟨hb, h⟩ ↦ ⟨hb, fun i hi ↦ (h i hi).trans (hVal i hi)⟩,
    fun ⟨hb, h⟩ ↦ ⟨hb, fun i hi ↦ (h i hi).trans (hVal i hi).symm⟩⟩

theorem IsContinuousMap.eq_value_of_mem_closure_prefix_images {f T c x : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hc : c ∈ (ω : V) ^ (ω : V))
    (hAll : ∀ n ∈ (ω : V), x ∈ closure T (image f (bairePrefixNeighborhood c n))) :
    x = f ‘ c := by
  have hxT := (closure_isClosed hT).1 x (hAll 0 zero_mem_ω)
  have hcS : c ∈ Topology.space (baireSpace : V) := by rwa [space_baireSpace]
  have hfc := range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hcS)
  by_contra hne
  obtain ⟨U, hU, hxU, W, hW, hfcW, hUW⟩ := hHaus x hxT (f ‘ c) hfc hne
  obtain ⟨n, hn, hPrefix⟩ := bairePrefixNeighborhood_refines_open (hf.2 W hW)
    (mem_filterPreimage.mpr ⟨hcS, hfcW⟩)
  obtain ⟨y, hy⟩ := ((mem_closure_iff hT).mp (hAll n hn)).2 U hU hxU
  obtain ⟨hyU, hyImage⟩ := mem_inter_iff.mp hy
  obtain ⟨b, hb, hby⟩ := mem_image_iff.mp hyImage
  have hfbW := (mem_filterPreimage.mp (hPrefix b hb)).2
  rw [value_eq_of_kpair_mem hf.1 hby] at hfbW
  have hyEmpty : y ∈ U ∩ W := mem_inter_iff.mpr ⟨hyU, hfbW⟩
  rw [hUW] at hyEmpty
  exact not_mem_empty hyEmpty

theorem IsContinuousMap.suslinOperation_eq_range_of_prefix_images {f T G : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (_hG : G ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V))
    (hLower : ∀ p ∈ (denseSequencePrefixParameters : V),
      image f (bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p)) ⊆ G ‘ p)
    (hUpper : ∀ p ∈ (denseSequencePrefixParameters : V),
      G ‘ p ⊆ closure T (image f (bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p)))) :
    suslinOperation (Topology.space T) G = range f := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨_, c, hc, hAlong⟩ := mem_sep_iff.mp hx
    have hAll : ∀ n ∈ (ω : V),
        x ∈ closure T (image f (bairePrefixNeighborhood c n)) := fun n hn ↦ by
      have hp := kpair_mem_denseSequencePrefixParameters_iff.mpr
        ⟨hn, restrict_mem_function_of_subset hc (IsOrdinal.ω.transitive _ hn)⟩
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair,
        bairePrefixNeighborhood_restricted_parameter hc hn] using hUpper _ hp x (hAlong n hn)
    rw [hf.eq_value_of_mem_closure_prefix_images hT hHaus hc hAll]
    exact value_mem_range hf.1 (by rwa [space_baireSpace])
  · intro x hx
    obtain ⟨c, hcx⟩ := mem_range_iff.mp hx
    obtain ⟨hcS, hxT⟩ := mem_of_mem_functions hf.1 hcx
    have hc : c ∈ (ω : V) ^ (ω : V) := by rwa [← space_baireSpace]
    refine mem_sep_iff.mpr ⟨hxT, c, hc, fun n hn ↦ ?_⟩
    have hp := kpair_mem_denseSequencePrefixParameters_iff.mpr
      ⟨hn, restrict_mem_function_of_subset hc (IsOrdinal.ω.transitive _ hn)⟩
    have hImage : x ∈ image f (bairePrefixNeighborhood c n) :=
      mem_image_iff.mpr ⟨c, mem_bairePrefixNeighborhood.mpr ⟨hc, fun _ _ ↦ rfl⟩, hcx⟩
    have hLower' := hLower _ hp
    simp only [kpair.π₁_kpair, kpair.π₂_kpair,
      bairePrefixNeighborhood_restricted_parameter hc hn] at hLower'
    exact hLower' x hImage

theorem IsContinuousMap.exists_closedSuslinScheme {f T : V}
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T) :
    ∃ F, IsClosedSuslinScheme T F ∧ range f = suslinOperation (Topology.space T) F := by
  let G : V → V := fun p ↦ closure T (image f (bairePrefixNeighborhood (kpair.π₂ p) (kpair.π₁ p)))
  have hGdef : ℒₛₑₜ-function₁[V] G := by unfold G; zdef
  have hGmap : ∀ p ∈ (denseSequencePrefixParameters : V), G p ∈ ℘ (Topology.space T) :=
    fun _ _ ↦ mem_power_iff.mpr (closure_isClosed hT).1
  let F := graphOfDefinable (denseSequencePrefixParameters : V) (℘ (Topology.space T)) G hGdef
  have hF : F ∈ (℘ (Topology.space T)) ^ (denseSequencePrefixParameters : V) :=
    graphOfDefinable_mem_function hGdef hGmap
  have hVal : ∀ p ∈ (denseSequencePrefixParameters : V), F ‘ p = G p :=
    fun p hp ↦ value_graphOfDefinable hGdef hGmap hp
  have hBranchVal : ∀ c ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V),
      F ‘ ⟨n, c ↾ n⟩ₖ = closure T (image f (bairePrefixNeighborhood c n)) := fun c hc n hn ↦ by
    rw [hVal _ (kpair_mem_denseSequencePrefixParameters_iff.mpr
      ⟨hn, restrict_mem_function_of_subset hc (IsOrdinal.ω.transitive _ hn)⟩)]
    simp only [G, kpair.π₁_kpair, kpair.π₂_kpair,
      bairePrefixNeighborhood_restricted_parameter hc hn]
  refine ⟨F, ⟨hF, fun p hp ↦ by rw [hVal p hp]; exact closure_isClosed hT⟩,
    subset_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · obtain ⟨c, hcx⟩ := mem_range_iff.mp hx
    obtain ⟨hcS, hxT⟩ := mem_of_mem_functions hf.1 hcx
    have hc : c ∈ (ω : V) ^ (ω : V) := by rwa [← space_baireSpace]
    refine mem_sep_iff.mpr ⟨hxT, c, hc, fun n hn ↦ ?_⟩
    rw [hBranchVal c hc n hn]
    exact subset_closure hT (image_subset_of_mem_function hf.1) x
      (mem_image_iff.mpr ⟨c, mem_bairePrefixNeighborhood.mpr ⟨hc, fun _ _ ↦ rfl⟩, hcx⟩)
  · obtain ⟨_, c, hc, hAlong⟩ := mem_sep_iff.mp hx
    have hcS : c ∈ Topology.space (baireSpace : V) := by rwa [space_baireSpace]
    have hEq : x = f ‘ c := hf.eq_value_of_mem_closure_prefix_images hT hHaus hc fun n hn ↦
      by simpa only [hBranchVal c hc n hn] using hAlong n hn
    rw [hEq]
    exact value_mem_range hf.1 hcS

theorem IsPolishMetricOn.suslinScheme_iff_baireImage {d X A : V}
    (hd : IsPolishMetricOn d X) (hNe : IsNonempty A) :
    (∃ F, IsClosedSuslinScheme (metricTopologicalSpace d X) F ∧ A = suslinOperation X F) ↔
      ∃ f, IsContinuousMap f (baireSpace : V) (metricTopologicalSpace d X) ∧ range f = A := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact hd.suslinOperation_exists_continuous_baireMap hF hNe
  · rintro ⟨f, hf, hRange⟩
    obtain ⟨F, hF, hEq⟩ := hf.exists_closedSuslinScheme
      hd.1.1.metricTopologicalSpace_isTopologicalSpace hd.1.1.metricTopologicalSpace_isHausdorff
    exact ⟨F, hF, by simpa only [space_metricTopologicalSpace, hRange] using hEq⟩

theorem IsPolishMetricSpace.suslinScheme_iff_baireImage {M A : V}
    (hM : IsPolishMetricSpace M) (hNe : IsNonempty A) :
    (∃ F, IsClosedSuslinScheme (Metric.topologicalSpace M) F ∧
      A = suslinOperation (Metric.space M) F) ↔
        ∃ f, IsContinuousMap f (baireSpace : V) (Metric.topologicalSpace M) ∧ range f = A :=
  IsPolishMetricOn.suslinScheme_iff_baireImage hM hNe

/-! ### Lusin separation and Suslin's theorem -/

theorem bairePrefixNeighborhood_antitone {c n m : V} (h : n ⊆ m) :
    bairePrefixNeighborhood c m ⊆ bairePrefixNeighborhood c n := fun _ hb ↦ by
  obtain ⟨hbFun, hAgree⟩ := mem_bairePrefixNeighborhood.mp hb
  exact mem_bairePrefixNeighborhood.mpr ⟨hbFun, fun i hi ↦ hAgree i (h i hi)⟩

private theorem image_subset_of_subset {f A B : V} (h : A ⊆ B) : image f A ⊆ image f B :=
  fun _ hx ↦ by
    obtain ⟨b, hb, hbx⟩ := mem_image_iff.mp hx
    exact mem_image_iff.mpr ⟨b, h b hb, hbx⟩

theorem exists_borelSeparated_prefix_images {T f g c d : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hg : IsContinuousMap g (baireSpace : V) T)
    (hc : c ∈ Topology.space (baireSpace : V))
    (hd : d ∈ Topology.space (baireSpace : V)) (hNe : f ‘ c ≠ g ‘ d) :
    ∃ n ∈ (ω : V), ∃ m ∈ (ω : V),
      BorelSeparated T (image f (bairePrefixNeighborhood c n))
        (image g (bairePrefixNeighborhood d m)) := by
  have hfc := range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hc)
  have hgd := range_subset_of_mem_function hg.1 _ (value_mem_range hg.1 hd)
  obtain ⟨U, hU, hfcU, W, hW, hgdW, hUW⟩ := hHaus (f ‘ c) hfc (g ‘ d) hgd hNe
  obtain ⟨n, hn, hPrefixC⟩ := bairePrefixNeighborhood_refines_open (hf.2 U hU)
    (mem_filterPreimage.mpr ⟨hc, hfcU⟩)
  obtain ⟨m, hm, hPrefixD⟩ := bairePrefixNeighborhood_refines_open (hg.2 W hW)
    (mem_filterPreimage.mpr ⟨hd, hgdW⟩)
  refine ⟨n, hn, m, hm, hT.borelSeparated_of_open hU (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · obtain ⟨b, hb, hbx⟩ := mem_image_iff.mp hx
    have hxU := (mem_filterPreimage.mp (hPrefixC b hb)).2
    rwa [value_eq_of_kpair_mem hf.1 hbx] at hxU
  · obtain ⟨b, hb, hbx⟩ := mem_image_iff.mp hx
    have hxW := (mem_filterPreimage.mp (hPrefixD b hb)).2
    rw [value_eq_of_kpair_mem hg.1 hbx] at hxW
    refine mem_sdiff_iff.mpr ⟨hT.member_subset_space hW x hxW, fun hxU ↦ ?_⟩
    have hxEmpty : x ∈ (∅ : V) := hUW ▸ mem_inter_iff.mpr ⟨hxU, hxW⟩
    exact not_mem_empty hxEmpty

theorem exists_borelSeparated_equal_length_prefix_images {T f g c d : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hg : IsContinuousMap g (baireSpace : V) T)
    (hc : c ∈ Topology.space (baireSpace : V))
    (hd : d ∈ Topology.space (baireSpace : V)) (hNe : f ‘ c ≠ g ‘ d) :
    ∃ n ∈ (ω : V), BorelSeparated T (image f (bairePrefixNeighborhood c n))
      (image g (bairePrefixNeighborhood d n)) := by
  obtain ⟨n, hn, m, hm, hSep⟩ := exists_borelSeparated_prefix_images hT hHaus hf hg hc hd hNe
  have : IsOrdinal n := IsOrdinal.nat hn
  have : IsOrdinal m := IsOrdinal.nat hm
  rcases IsOrdinal.subset_or_supset n m with hnm | hmn
  · exact ⟨m, hm, hSep.mono
      (image_subset_of_subset (bairePrefixNeighborhood_antitone hnm)) (subset_refl _)⟩
  · exact ⟨n, hn, hSep.mono (subset_refl _)
      (image_subset_of_subset (bairePrefixNeighborhood_antitone hmn))⟩

theorem values_eq_of_inseparable_prefix_images {T f g c d : V}
    (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hg : IsContinuousMap g (baireSpace : V) T)
    (hc : c ∈ Topology.space (baireSpace : V))
    (hd : d ∈ Topology.space (baireSpace : V))
    (hNot : ∀ n ∈ (ω : V), ¬ BorelSeparated T (image f (bairePrefixNeighborhood c n))
      (image g (bairePrefixNeighborhood d n))) : f ‘ c = g ‘ d := by
  by_contra hNe
  obtain ⟨n, hn, hSep⟩ := exists_borelSeparated_equal_length_prefix_images hT hHaus hf hg hc hd hNe
  exact hNot n hn hSep

/-- Valid equal-length pairs of inseparable finite prefixes. -/
noncomputable def inseparablePrefixStates (T f g : V) : V :=
  sep ((denseSequencePrefixParameters : V) ×ˢ (denseSequencePrefixParameters : V))
    (fun p ↦ kpair.π₁ (kpair.π₁ p) = kpair.π₁ (kpair.π₂ p) ∧
      ¬ BorelSeparated T
        (image f (bairePrefixNeighborhood (kpair.π₂ (kpair.π₁ p)) (kpair.π₁ (kpair.π₁ p))))
        (image g (bairePrefixNeighborhood (kpair.π₂ (kpair.π₂ p)) (kpair.π₁ (kpair.π₂ p)))))
    (by zdef)

/-- A digit pair is admissible when the two child images remain inseparable. -/
def IsInseparablePrefixExtension (T f g p q : V) : Prop :=
  ¬ BorelSeparated T
    (image f (bairePrefixChild (kpair.π₂ (kpair.π₁ p)) (kpair.π₁ (kpair.π₁ p)) (kpair.π₁ q)))
    (image g (bairePrefixChild (kpair.π₂ (kpair.π₂ p)) (kpair.π₁ (kpair.π₂ p)) (kpair.π₂ q)))

theorem exists_inseparablePrefixSelector (hCC : HasCountableChoice V) {T f g : V}
    (hf : f ∈ Topology.space T ^ ((ω : V) ^ (ω : V)))
    (hg : g ∈ Topology.space T ^ ((ω : V) ^ (ω : V))) :
    ∃ r ∈ ((ω : V) ×ˢ (ω : V)) ^ inseparablePrefixStates T f g,
      ∀ p ∈ inseparablePrefixStates T f g, IsInseparablePrefixExtension T f g p (r ‘ p) := by
  obtain ⟨e, he, hei⟩ := prod_cardLE_omega (CardLE.refl (ω : V)) (CardLE.refl (ω : V))
  refine exists_leastCodeSelector he hei (R := IsInseparablePrefixExtension T f g)
    (by unfold IsInseparablePrefixExtension; zdef) fun p hp ↦ ?_
  obtain ⟨hpPair, hLengths, hNot⟩ := mem_sep_iff.mp hp
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hpPair
  obtain ⟨n, hn, c, _, rfl⟩ := mem_prod_iff.mp (mem_denseSequencePrefixParameters_iff.mp ha).1
  obtain ⟨m, hm, d, _, rfl⟩ := mem_prod_iff.mp (mem_denseSequencePrefixParameters_iff.mp hb).1
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hLengths hNot
  subst m
  obtain ⟨k, hk, l, hl, hChild⟩ := exists_inseparable_bairePrefixChildren hCC hf hg hn hNot
  refine ⟨⟨k, l⟩ₖ, kpair_mem_iff.mpr ⟨hk, hl⟩, ?_⟩
  simpa only [IsInseparablePrefixExtension, kpair.π₁_kpair, kpair.π₂_kpair] using hChild

/-- Advance both prefixes using the selected pair of digits. -/
noncomputable def inseparablePrefixNext (p q : V) : V :=
  ⟨⟨succ (kpair.π₁ (kpair.π₁ p)),
      bairePrefixAppend (kpair.π₂ (kpair.π₁ p)) (kpair.π₁ (kpair.π₁ p)) (kpair.π₁ q)⟩ₖ,
    ⟨succ (kpair.π₁ (kpair.π₂ p)),
      bairePrefixAppend (kpair.π₂ (kpair.π₂ p)) (kpair.π₁ (kpair.π₂ p)) (kpair.π₂ q)⟩ₖ⟩ₖ

instance inseparablePrefixNext.definable : ℒₛₑₜ-function₂[V] inseparablePrefixNext := by
  unfold inseparablePrefixNext; zdef

theorem inseparablePrefixNext_mem {T f g p q : V}
    (hp : p ∈ inseparablePrefixStates T f g) (hq : q ∈ (ω : V) ×ˢ (ω : V))
    (hExt : IsInseparablePrefixExtension T f g p q) :
    inseparablePrefixNext p q ∈ inseparablePrefixStates T f g := by
  obtain ⟨hpPair, hLengths, _⟩ := mem_sep_iff.mp hp
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hpPair
  obtain ⟨n, hn, c, _, rfl⟩ := mem_prod_iff.mp (mem_denseSequencePrefixParameters_iff.mp ha).1
  obtain ⟨m, hm, d, _, rfl⟩ := mem_prod_iff.mp (mem_denseSequencePrefixParameters_iff.mp hb).1
  have hc : c ∈ (ω : V) ^ n := by
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
      (mem_denseSequencePrefixParameters_iff.mp ha).2
  have hd : d ∈ (ω : V) ^ m := by
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
      (mem_denseSequencePrefixParameters_iff.mp hb).2
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hLengths
  subst m
  obtain ⟨k, hk, l, hl, rfl⟩ := mem_prod_iff.mp hq
  simp only [IsInseparablePrefixExtension, kpair.π₁_kpair, kpair.π₂_kpair] at hExt
  have hcNext := bairePrefixAppend_mem hc hk
  have hdNext := bairePrefixAppend_mem hd hl
  have hParam : ∀ e ∈ (ω : V) ^ succ n, ⟨succ n, e⟩ₖ ∈ (denseSequencePrefixParameters : V) :=
    fun _ he ↦ kpair_mem_denseSequencePrefixParameters_iff.mpr ⟨ω_succ_closed hn, he⟩
  unfold inseparablePrefixNext inseparablePrefixStates
  simp only [kpair.π₁_kpair, kpair.π₂_kpair, mem_sep_iff]
  refine ⟨kpair_mem_iff.mpr ⟨hParam _ hcNext, hParam _ hdNext⟩, trivial, ?_⟩
  rwa [bairePrefixNeighborhood_append hc hk, bairePrefixNeighborhood_append hd hl]

theorem exists_inseparablePrefixIteration {T f g r p : V}
    (hp : p ∈ inseparablePrefixStates T f g)
    (hr : r ∈ ((ω : V) ×ˢ (ω : V)) ^ inseparablePrefixStates T f g)
    (hSelect : ∀ s ∈ inseparablePrefixStates T f g,
      IsInseparablePrefixExtension T f g s (r ‘ s)) :
    ∃ b ∈ inseparablePrefixStates T f g ^ (ω : V), b ‘ 0 = p ∧
      ∀ n ∈ (ω : V), b ‘ (succ n) = inseparablePrefixNext (b ‘ n) (r ‘ (b ‘ n)) := by
  let H := inseparablePrefixStates T f g
  have hjDef : ℒₛₑₜ-function₁[V]
      (fun x ↦ inseparablePrefixNext (kpair.π₂ x) (r ‘ (kpair.π₂ x))) := by zdef
  have hjMap : ∀ x ∈ (ω : V) ×ˢ H,
      inseparablePrefixNext (kpair.π₂ x) (r ‘ (kpair.π₂ x)) ∈ H := fun x hx ↦ by
    obtain ⟨_, _, s, hs, rfl⟩ := mem_prod_iff.mp hx
    simp only [kpair.π₂_kpair]
    exact inseparablePrefixNext_mem hs
      (range_subset_of_mem_function hr _ (value_mem_range hr hs)) (hSelect s hs)
  let j := graphOfDefinable ((ω : V) ×ˢ H) H
    (fun x ↦ inseparablePrefixNext (kpair.π₂ x) (r ‘ (kpair.π₂ x))) hjDef
  have hj : j ∈ H ^ ((ω : V) ×ˢ H) := graphOfDefinable_mem_function hjDef hjMap
  have hVal : ∀ n ∈ (ω : V), ∀ s ∈ H, j ‘ ⟨n, s⟩ₖ = inseparablePrefixNext s (r ‘ s) :=
    fun n hn s hs ↦ by
      simpa only [kpair.π₂_kpair] using
        value_graphOfDefinable hjDef hjMap (kpair_mem_iff.mpr ⟨hn, hs⟩)
  obtain ⟨b, hb, hb0, hStep⟩ := exists_indexedIteration hp fun n hn s hs ↦
    range_subset_of_mem_function hj _ (value_mem_range hj (kpair_mem_iff.mpr ⟨hn, hs⟩))
  exact ⟨b, hb, hb0, fun n hn ↦
    (hStep n hn).trans (hVal n hn _ (range_subset_of_mem_function hb _ (value_mem_range hb hn)))⟩

theorem inseparablePrefixIteration_lengths {T f g r b : V}
    (_hb : b ∈ inseparablePrefixStates T f g ^ (ω : V))
    (hb0 : b ‘ 0 = ⟨⟨0, ∅⟩ₖ, ⟨0, ∅⟩ₖ⟩ₖ)
    (hStep : ∀ n ∈ (ω : V), b ‘ (succ n) = inseparablePrefixNext (b ‘ n) (r ‘ (b ‘ n))) :
    ∀ n ∈ (ω : V), kpair.π₁ (kpair.π₁ (b ‘ n)) = n ∧
      kpair.π₁ (kpair.π₂ (b ‘ n)) = n := by
  let P : V → Prop := fun n ↦ kpair.π₁ (kpair.π₁ (b ‘ n)) = n ∧ kpair.π₁ (kpair.π₂ (b ‘ n)) = n
  have hDef : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  apply naturalNumber_induction (P := P) hDef
  · simp [P, hb0]
  · intro n hn ih
    change _ = succ n ∧ _ = succ n
    rw [hStep n hn]
    simpa only [inseparablePrefixNext, kpair.π₁_kpair, kpair.π₂_kpair] using
      And.intro (congrArg succ ih.1) (congrArg succ ih.2)

theorem exists_bairePoints_of_inseparablePrefixIteration {T f g r b : V}
    (hb : b ∈ inseparablePrefixStates T f g ^ (ω : V))
    (hr : r ∈ ((ω : V) ×ˢ (ω : V)) ^ inseparablePrefixStates T f g)
    (hb0 : b ‘ 0 = ⟨⟨0, ∅⟩ₖ, ⟨0, ∅⟩ₖ⟩ₖ)
    (hStep : ∀ n ∈ (ω : V), b ‘ (succ n) = inseparablePrefixNext (b ‘ n) (r ‘ (b ‘ n))) :
    ∃ c ∈ (ω : V) ^ (ω : V), ∃ d ∈ (ω : V) ^ (ω : V),
      ∀ n ∈ (ω : V), ¬ BorelSeparated T (image f (bairePrefixNeighborhood c n))
        (image g (bairePrefixNeighborhood d n)) := by
  have hState : ∀ n ∈ (ω : V), b ‘ n ∈ inseparablePrefixStates T f g :=
    fun n hn ↦ range_subset_of_mem_function hb _ (value_mem_range hb hn)
  have hLen := inseparablePrefixIteration_lengths hb hb0 hStep
  have hPrefix : ∀ n ∈ (ω : V),
      kpair.π₂ (kpair.π₁ (b ‘ n)) ∈ (ω : V) ^ n ∧
      kpair.π₂ (kpair.π₂ (b ‘ n)) ∈ (ω : V) ^ n := fun n hn ↦ by
    obtain ⟨hPair, _, _⟩ := mem_sep_iff.mp (hState n hn)
    obtain ⟨s, hs, t, ht, he⟩ := mem_prod_iff.mp hPair
    have hsFun := (mem_denseSequencePrefixParameters_iff.mp hs).2
    have htFun := (mem_denseSequencePrefixParameters_iff.mp ht).2
    have hLengths := hLen n hn
    rw [he] at hLengths ⊢
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hLengths ⊢
    rw [hLengths.1] at hsFun
    rw [hLengths.2] at htFun
    exact ⟨hsFun, htFun⟩
  have haDef : ℒₛₑₜ-function₁[V] (fun n ↦ kpair.π₂ (kpair.π₁ (b ‘ n))) := by zdef
  have haMap : ∀ n ∈ (ω : V), kpair.π₂ (kpair.π₁ (b ‘ n)) ∈ ℘ ((ω : V) ×ˢ (ω : V)) :=
    fun n hn ↦ mem_power_iff.mpr fun z hz ↦ by
      obtain ⟨i, hi, v, hv, rfl⟩ :=
        mem_prod_iff.mp (subset_prod_of_mem_function (hPrefix n hn).1 z hz)
      exact kpair_mem_iff.mpr ⟨IsOrdinal.ω.transitive _ hn _ hi, hv⟩
  let a := graphOfDefinable (ω : V) (℘ ((ω : V) ×ˢ (ω : V)))
    (fun n ↦ kpair.π₂ (kpair.π₁ (b ‘ n))) haDef
  have ha : a ∈ (℘ ((ω : V) ×ˢ (ω : V))) ^ (ω : V) := graphOfDefinable_mem_function haDef haMap
  have heDef : ℒₛₑₜ-function₁[V] (fun n ↦ kpair.π₂ (kpair.π₂ (b ‘ n))) := by zdef
  have heMap : ∀ n ∈ (ω : V), kpair.π₂ (kpair.π₂ (b ‘ n)) ∈ ℘ ((ω : V) ×ˢ (ω : V)) :=
    fun n hn ↦ mem_power_iff.mpr fun z hz ↦ by
      obtain ⟨i, hi, v, hv, rfl⟩ :=
        mem_prod_iff.mp (subset_prod_of_mem_function (hPrefix n hn).2 z hz)
      exact kpair_mem_iff.mpr ⟨IsOrdinal.ω.transitive _ hn _ hi, hv⟩
  let e := graphOfDefinable (ω : V) (℘ ((ω : V) ×ˢ (ω : V)))
    (fun n ↦ kpair.π₂ (kpair.π₂ (b ‘ n))) heDef
  have he : e ∈ (℘ ((ω : V) ×ˢ (ω : V))) ^ (ω : V) := graphOfDefinable_mem_function heDef heMap
  have hA : ∀ n ∈ (ω : V), a ‘ n = kpair.π₂ (kpair.π₁ (b ‘ n)) :=
    fun n hn ↦ value_graphOfDefinable haDef haMap hn
  have hE : ∀ n ∈ (ω : V), e ‘ n = kpair.π₂ (kpair.π₂ (b ‘ n)) :=
    fun n hn ↦ value_graphOfDefinable heDef heMap hn
  have hDigits : ∀ n ∈ (ω : V),
      kpair.π₁ (r ‘ (b ‘ n)) ∈ (ω : V) ∧ kpair.π₂ (r ‘ (b ‘ n)) ∈ (ω : V) := fun n hn ↦ by
    obtain ⟨k, hk, l, hl, heq⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function hr _ (value_mem_range hr (hState n hn)))
    simpa only [heq, kpair.π₁_kpair, kpair.π₂_kpair] using And.intro hk hl
  obtain ⟨c, hc, hC⟩ := exists_bairePoint_of_prefixes
    (fun n hn ↦ by rw [hA n hn]; exact (hPrefix n hn).1) fun n hn ↦
      ⟨kpair.π₁ (r ‘ (b ‘ n)), (hDigits n hn).1, by
        rw [hA _ (ω_succ_closed hn), hA n hn, hStep n hn]
        simp only [inseparablePrefixNext, kpair.π₁_kpair, kpair.π₂_kpair, (hLen n hn).1]⟩
  obtain ⟨d, hd, hD⟩ := exists_bairePoint_of_prefixes
    (fun n hn ↦ by rw [hE n hn]; exact (hPrefix n hn).2) fun n hn ↦
      ⟨kpair.π₂ (r ‘ (b ‘ n)), (hDigits n hn).2, by
        rw [hE _ (ω_succ_closed hn), hE n hn, hStep n hn]
        simp only [inseparablePrefixNext, kpair.π₂_kpair, (hLen n hn).2]⟩
  refine ⟨c, hc, d, hd, fun n hn ↦ ?_⟩
  have hNot := (mem_sep_iff.mp (hState n hn)).2.2
  rw [(hLen n hn).1, (hLen n hn).2, ← hA n hn, ← hE n hn] at hNot
  rwa [bairePrefixNeighborhood_eq_of_values (hC n hn),
    bairePrefixNeighborhood_eq_of_values (hD n hn)]

/-- Lusin separation for disjoint continuous Baire images in Hausdorff spaces. -/
theorem borelSeparated_of_disjoint_baireImages (hCC : HasCountableChoice V)
    {T f g : V} (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hg : IsContinuousMap g (baireSpace : V) T)
    (hDisjoint : range f ∩ range g = ∅) : BorelSeparated T (range f) (range g) := by
  by_contra hNot
  have hfFun : f ∈ Topology.space T ^ ((ω : V) ^ (ω : V)) := by
    simpa only [space_baireSpace] using hf.1
  have hgFun : g ∈ Topology.space T ^ ((ω : V) ^ (ω : V)) := by
    simpa only [space_baireSpace] using hg.1
  have hImage : ∀ u ∈ Topology.space T ^ ((ω : V) ^ (ω : V)),
      image u (bairePrefixNeighborhood (∅ : V) 0) = range u := fun u hu ↦ by
    ext x
    constructor
    · intro hx
      obtain ⟨c, _, hcx⟩ := mem_image_iff.mp hx
      exact mem_range_iff.mpr ⟨c, hcx⟩
    · intro hx
      obtain ⟨c, hcx⟩ := mem_range_iff.mp hx
      exact mem_image_iff.mpr ⟨c, mem_bairePrefixNeighborhood.mpr
        ⟨(mem_of_mem_functions hu hcx).1,
          fun _ hi ↦ (not_mem_empty (zero_def (V := V) ▸ hi)).elim⟩, hcx⟩
  have hRoot : ⟨⟨(0 : V), ∅⟩ₖ, ⟨(0 : V), ∅⟩ₖ⟩ₖ ∈ inseparablePrefixStates T f g := by
    have hParam := baireSchemeRoot_mem (V := V)
    refine mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hParam, hParam⟩, ?_⟩
    simp only [kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨trivial, by rwa [hImage f hfFun, hImage g hgFun]⟩
  obtain ⟨r, hr, hSelect⟩ := exists_inseparablePrefixSelector hCC hfFun hgFun
  obtain ⟨b, hb, hb0, hStep⟩ := exists_inseparablePrefixIteration hRoot hr hSelect
  obtain ⟨c, hc, d, hd, hPrefixes⟩ :=
    exists_bairePoints_of_inseparablePrefixIteration hb hr hb0 hStep
  have hEq := values_eq_of_inseparable_prefix_images hT hHaus hf hg
    (by simpa only [space_baireSpace] using hc)
    (by simpa only [space_baireSpace] using hd) hPrefixes
  have hBoth : f ‘ c ∈ range f ∩ range g := mem_inter_iff.mpr
    ⟨value_mem_range hfFun hc, by rw [hEq]; exact value_mem_range hgFun hd⟩
  rw [hDisjoint] at hBoth
  exact not_mem_empty hBoth

theorem BorelSeparated.mem_borelSets_of_complement {T A : V}
    (h : BorelSeparated T A (Topology.space T \ A)) : A ∈ borelSets T := by
  obtain ⟨C, hC, hAC, hComplement⟩ := h
  have hCX := (borelSets_isSigmaAlgebra T).1.subset_space C hC
  have hCA : C ⊆ A := fun x hx ↦ by
    by_contra hxA
    exact (mem_sdiff_iff.mp (hComplement x (mem_sdiff_iff.mpr ⟨hCX x hx, hxA⟩))).2 hx
  rwa [subset_antisymm hAC hCA]

/-- Suslin's theorem: if a set and its complement are continuous Baire images in a Hausdorff
space, the set is Borel. -/
theorem mem_borelSets_of_complementary_baireImages (hCC : HasCountableChoice V)
    {T A f g : V} (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hf : IsContinuousMap f (baireSpace : V) T)
    (hg : IsContinuousMap g (baireSpace : V) T)
    (hfRange : range f = A) (hgRange : range g = Topology.space T \ A) :
    A ∈ borelSets T := by
  have hDisjoint : range f ∩ range g = ∅ := by
    rw [hfRange, hgRange]
    ext x
    simp only [mem_inter_iff, mem_sdiff_iff, not_mem_empty, iff_false]
    tauto
  have hSep := borelSeparated_of_disjoint_baireImages hCC hT hHaus hf hg hDisjoint
  rw [hfRange, hgRange] at hSep
  exact hSep.mem_borelSets_of_complement

theorem mem_borelSets_of_exists_complementary_baireImages (hCC : HasCountableChoice V)
    {T A : V} (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hA : ∃ f, IsContinuousMap f (baireSpace : V) T ∧ range f = A)
    (hComplement : ∃ g, IsContinuousMap g (baireSpace : V) T ∧
      range g = Topology.space T \ A) : A ∈ borelSets T := by
  obtain ⟨f, hf, hfRange⟩ := hA
  obtain ⟨g, hg, hgRange⟩ := hComplement
  exact mem_borelSets_of_complementary_baireImages hCC hT hHaus hf hg hfRange hgRange

end FFL.FirstOrder.SetTheory
