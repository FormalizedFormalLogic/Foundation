module

public import Foundation.FirstOrder.SetTheory.Filter.Uniform

/-!
# P-points, partition filters, and Ramsey ultrafilters under CH

This file develops internal partition theory on `ω`, non-P-point ultrafilters, pseudointersections,
and Ramsey ultrafilters under the continuum hypothesis over `Z` / `ZF` / `ZFC`:
- Partitions (`IsPartitionOn`, `IsOmegaPartition`), P-points (`IsPPoint`), and Ramsey ultrafilters
  (`IsRamseyUltrafilter`, `IsRamseyUltrafilter.isPPoint`),
- Partition-cofinite filters (`partitionCofiniteFilter`) and existence of a nonprincipal
  ultrafilter on `ω` that is not a P-point (`exists_nonprincipal_ultrafilter_not_pPoint`),
- Partial and complete selectors (`IsPartialSelector`, `completePartitionSelector`,
  `isRamseyUltrafilter_iff_partial_selectors`), partition coding
  (`partitionsOn_omega_cardLE_omegaOne_of_CH`), and partition thinning
  (`exists_infinite_partition_thinning`),
- Almost-subset filters (`AlmostSubset`, `almostGeneratedFilter`), countable pseudointersections
  (`exists_infinite_pseudointersection`, `exists_pseudointersection_of_almostDirected`), and the
  construction of a Ramsey ultrafilter (hence a P-point) under CH
  (`exists_ramseyUltrafilter_of_CH`, `exists_pPoint_of_CH`,
  `exists_ramseyUltrafilter_of_binary_CH`).

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 7]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Partitions, P-points, Ramsey ultrafilters, and selectors -/

section PartitionsZ

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- A partition of `X`: nonempty, pairwise disjoint subsets whose union is `X`. -/
def IsPartitionOn (P X : V) : Prop :=
  (∀ B ∈ P, B ⊆ X ∧ IsNonempty B) ∧ ⋃ˢ P = X ∧
    ∀ B ∈ P, ∀ C ∈ P, B ≠ C → B ∩ C = ∅

instance IsPartitionOn.definable : ℒₛₑₜ-relation[V] IsPartitionOn := by
  unfold IsPartitionOn; zdef

/-- A countably infinite partition of `ω`. -/
def IsOmegaPartition (P : V) : Prop := IsPartitionOn P ω ∧ P ≋ (ω : V)

instance IsOmegaPartition.definable : ℒₛₑₜ-predicate[V] IsOmegaPartition := by
  unfold IsOmegaPartition; zdef

/-- A nonprincipal ultrafilter on `ω` is a P-point if every `ω`-partition avoiding `U` admits a
set in `U` meeting every block finitely. -/
def IsPPoint (U : V) : Prop :=
  IsUltrafilterOn U ω ∧ ¬ IsPrincipalFilterOn U ω ∧
    ∀ P : V, IsOmegaPartition P → (∀ B ∈ P, B ∉ U) → ∃ A ∈ U, ∀ B ∈ P, IsFinite (A ∩ B)

/-- A nonprincipal ultrafilter on `ω` is Ramsey (selective) if every `ω`-partition avoiding `U`
admits a selector in `U`. -/
def IsRamseyUltrafilter (U : V) : Prop :=
  IsUltrafilterOn U ω ∧ ¬ IsPrincipalFilterOn U ω ∧
    ∀ P : V, IsOmegaPartition P → (∀ B ∈ P, B ∉ U) → ∃ A ∈ U, ∀ B ∈ P, ∃ x : V, A ∩ B = {x}

instance IsPPoint.definable : ℒₛₑₜ-predicate[V] IsPPoint := by
  unfold IsPPoint; zdef

instance IsRamseyUltrafilter.definable : ℒₛₑₜ-predicate[V] IsRamseyUltrafilter := by
  unfold IsRamseyUltrafilter; zdef

lemma IsPartitionOn.eq_of_common_mem {P X B C x : V} (hP : IsPartitionOn P X)
    (hB : B ∈ P) (hC : C ∈ P) (hxB : x ∈ B) (hxC : x ∈ C) : B = C := by
  by_contra hBC
  exact not_mem_empty (hP.2.2 B hB C hC hBC ▸ mem_inter_iff.mpr ⟨hxB, hxC⟩)

lemma IsPartitionOn.block_of_point {P X x : V} (hP : IsPartitionOn P X) (hx : x ∈ X) :
    ∃ B ∈ P, x ∈ B := mem_sUnion_iff.mp (hP.2.1.symm ▸ hx)

theorem IsPartitionOn.pullback {P X Y f : V} (hP : IsPartitionOn P Y) (hf : Bijective f X Y) :
    IsPartitionOn (pullbackFamily f X P) X := by
  refine ⟨fun A hA ↦ ?_, ?_, fun A hA B hB hAB ↦ ?_⟩
  · obtain ⟨B, hB, rfl⟩ := mem_pullbackFamily.mp hA
    obtain ⟨y, hy⟩ := (hP.1 B hB).2
    obtain ⟨x, hxy⟩ := mem_range_iff.mp (hf.2.2.symm ▸ (hP.1 B hB).1 y hy)
    exact ⟨sep_subset, x, mem_setPullback.mpr
      ⟨(mem_of_mem_functions hf.1 hxy).1, (value_eq_of_kpair_mem hf.1 hxy).symm ▸ hy⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨B, _, rfl⟩ := mem_pullbackFamily.mp hA
      exact (mem_setPullback.mp hxA).1
    · intro hx
      have hvY : f ‘ x ∈ Y := hf.2.2 ▸ value_mem_range hf.1 hx
      obtain ⟨B, hB, hvB⟩ := mem_sUnion_iff.mp (hP.2.1.symm ▸ hvY)
      exact mem_sUnion_iff.mpr ⟨setPullback f X B, mem_pullbackFamily.mpr ⟨B, hB, rfl⟩,
        mem_setPullback.mpr ⟨hx, hvB⟩⟩
  · obtain ⟨C, hC, rfl⟩ := mem_pullbackFamily.mp hA
    obtain ⟨D, hD, rfl⟩ := mem_pullbackFamily.mp hB
    have hCD : C ≠ D := fun h ↦ hAB (congrArg (setPullback f X) h)
    refine subset_empty_iff_eq_empty.mp fun x hx ↦ ?_
    obtain ⟨hxC, hxD⟩ := mem_inter_iff.mp hx
    exact (not_mem_empty (hP.2.2 C hC D hD hCD ▸
      mem_inter_iff.mpr ⟨(mem_setPullback.mp hxC).2, (mem_setPullback.mp hxD).2⟩)).elim

/-- At most one point in each block of `P`. -/
def IsPartialSelector (A P : V) : Prop :=
  ∀ B ∈ P, ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x = y

instance IsPartialSelector.definable : ℒₛₑₜ-relation[V] IsPartialSelector := by
  unfold IsPartialSelector; zdef

/-- Complete a partial selector `A` on `ω` by adding the least element of each missed block. -/
noncomputable def completePartitionSelector (P A : V) : V :=
  A ∪ {x ∈ (ω : V) ; ∃ B ∈ P, A ∩ B = ∅ ∧ x = ⋂ˢ B}

@[simp] lemma mem_completePartitionSelector {P A x : V} :
    x ∈ completePartitionSelector P A ↔
      x ∈ A ∨ x ∈ (ω : V) ∧ ∃ B ∈ P, A ∩ B = ∅ ∧ x = ⋂ˢ B := by
  simp only [completePartitionSelector, mem_union_iff, mem_sep_iff]

instance completePartitionSelector.definable : ℒₛₑₜ-function₂[V] completePartitionSelector := by
  have hd : ℒₛₑₜ-relation₃[V] (fun C P A ↦ ∀ x, x ∈ C ↔ x ∈ A ∨
      x ∈ (ω : V) ∧ ∃ B ∈ P, A ∩ B = ∅ ∧ x = ⋂ˢ B) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = completePartitionSelector (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_completePartitionSelector]

theorem completePartitionSelector_spec {P A : V} (hP : IsPartitionOn P ω)
    (hAω : A ⊆ (ω : V)) (hSel : IsPartialSelector A P) :
    A ⊆ completePartitionSelector P A ∧ completePartitionSelector P A ⊆ (ω : V) ∧
      ∀ B ∈ P, ∃ x : V, completePartitionSelector P A ∩ B = {x} := by
  have hMin : ∀ B ∈ P, ⋂ˢ B ∈ B := fun B hB ↦ by
    have : IsNonempty B := (hP.1 B hB).2
    exact IsOrdinal.sInter_mem fun n hn ↦ IsOrdinal.nat ((hP.1 B hB).1 n hn)
  refine ⟨fun _ hx ↦ mem_completePartitionSelector.mpr (Or.inl hx),
    fun x hx ↦ (mem_completePartitionSelector.mp hx).elim (hAω x) And.left, fun B hB ↦ ?_⟩
  rcases eq_empty_or_isNonempty (A ∩ B) with he | ⟨x, hx⟩
  · refine ⟨⋂ˢ B, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxS, hxB⟩
      rcases mem_completePartitionSelector.mp hxS with hxA | ⟨_, C, hC, _, hxC⟩
      · exact (not_mem_empty (he ▸ mem_inter_iff.mpr ⟨hxA, hxB⟩)).elim
      · exact hxC.trans (congrArg sInter (hP.eq_of_common_mem hC hB (hxC.symm ▸ hMin C hC) hxB))
    · rintro rfl
      exact ⟨mem_completePartitionSelector.mpr
        (Or.inr ⟨(hP.1 B hB).1 _ (hMin B hB), B, hB, he, rfl⟩), hMin B hB⟩
  · obtain ⟨hxA, hxB⟩ := mem_inter_iff.mp hx
    refine ⟨x, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hyS, hyB⟩
      rcases mem_completePartitionSelector.mp hyS with hyA | ⟨_, C, hC, heC, hyC⟩
      · exact hSel B hB y (mem_inter_iff.mpr ⟨hyA, hyB⟩) x (mem_inter_iff.mpr ⟨hxA, hxB⟩)
      · have hCB := hP.eq_of_common_mem hC hB (hyC.symm ▸ hMin C hC) hyB
        exact (not_mem_empty (heC ▸ mem_inter_iff.mpr ⟨hxA, hCB.symm ▸ hxB⟩)).elim
    · rintro rfl
      exact ⟨mem_completePartitionSelector.mpr (Or.inl hxA), hxB⟩

theorem isRamseyUltrafilter_iff_partial_selectors {U : V} :
    IsRamseyUltrafilter U ↔ IsUltrafilterOn U ω ∧ ¬ IsPrincipalFilterOn U ω ∧
      ∀ P : V, IsOmegaPartition P → (∀ B ∈ P, B ∉ U) → ∃ A ∈ U, IsPartialSelector A P := by
  refine ⟨fun ⟨hU, hNP, hRam⟩ ↦ ⟨hU, hNP, fun P hP hAvoid ↦ ?_⟩,
    fun ⟨hU, hNP, hRam⟩ ↦ ⟨hU, hNP, fun P hP hAvoid ↦ ?_⟩⟩
  · obtain ⟨A, hAU, hA⟩ := hRam P hP hAvoid
    refine ⟨A, hAU, fun B hB x hx y hy ↦ ?_⟩
    obtain ⟨z, he⟩ := hA B hB
    exact (mem_singleton_iff.mp (he ▸ hx)).trans (mem_singleton_iff.mp (he ▸ hy)).symm
  · obtain ⟨A, hAU, hA⟩ := hRam P hP hAvoid
    obtain ⟨hSub, hω, hSel⟩ := completePartitionSelector_spec hP.1 (hU.1.subset_space A hAU) hA
    exact ⟨completePartitionSelector P A, hU.1.upward A hAU _ hSub hω, hSel⟩

/-- All partitions of `X`. -/
noncomputable def partitionsOn (X : V) : V := {P ∈ ℘ (℘ X) ; IsPartitionOn P X}

@[simp] lemma mem_partitionsOn {X P : V} : P ∈ partitionsOn X ↔ IsPartitionOn P X := by
  simp only [partitionsOn, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun h ↦ ⟨fun B hB ↦ mem_power_iff.mpr (h.1 B hB).1, h⟩⟩

/-- The equivalence relation induced by a partition `P` of `X`. -/
noncomputable def partitionRelation (P X : V) : V :=
  {p ∈ X ×ˢ X ; ∃ B ∈ P, kpair.π₁ p ∈ B ∧ kpair.π₂ p ∈ B}

@[simp] lemma kpair_mem_partitionRelation {P X x y : V} :
    ⟨x, y⟩ₖ ∈ partitionRelation P X ↔ x ∈ X ∧ y ∈ X ∧ ∃ B ∈ P, x ∈ B ∧ y ∈ B := by
  simp only [partitionRelation, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

instance partitionRelation.definable : ℒₛₑₜ-function₂[V] partitionRelation := by
  have hd : ℒₛₑₜ-relation₃[V] (fun R P X ↦ ∀ p, p ∈ R ↔ p ∈ X ×ˢ X ∧
      ∃ B ∈ P, kpair.π₁ p ∈ B ∧ kpair.π₂ p ∈ B) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = partitionRelation (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, partitionRelation, mem_sep_iff]

theorem partitionRelation_injective {P Q X : V} (hP : IsPartitionOn P X) (hQ : IsPartitionOn Q X)
    (heq : partitionRelation P X = partitionRelation Q X) : P = Q := by
  have hSub : ∀ S T : V, IsPartitionOn S X → IsPartitionOn T X →
      partitionRelation S X = partitionRelation T X → S ⊆ T := by
    intro S T hS hT hEq B hB
    obtain ⟨x, hxB⟩ := (hS.1 B hB).2
    have hxX := (hS.1 B hB).1 x hxB
    obtain ⟨C, hC, hxC⟩ := hT.block_of_point hxX
    have hBC : B = C := subset_antisymm (fun y hyB ↦ by
      have hxy : ⟨x, y⟩ₖ ∈ partitionRelation S X :=
        kpair_mem_partitionRelation.mpr ⟨hxX, (hS.1 B hB).1 y hyB, B, hB, hxB, hyB⟩
      obtain ⟨_, _, D, hD, hxD, hyD⟩ := kpair_mem_partitionRelation.mp (hEq ▸ hxy)
      exact (hT.eq_of_common_mem hD hC hxD hxC) ▸ hyD) (fun y hyC ↦ by
      have hxy : ⟨x, y⟩ₖ ∈ partitionRelation T X :=
        kpair_mem_partitionRelation.mpr ⟨hxX, (hT.1 C hC).1 y hyC, C, hC, hxC, hyC⟩
      obtain ⟨_, _, D, hD, hxD, hyD⟩ := kpair_mem_partitionRelation.mp (hEq.symm ▸ hxy)
      exact (hS.eq_of_common_mem hD hB hxD hxB) ▸ hyD)
    exact hBC.symm ▸ hC
  exact subset_antisymm (hSub P Q hP hQ heq) (hSub Q P hQ hP heq.symm)

theorem partitionsOn_cardLE_power_prod (X : V) : partitionsOn X ≤# ℘ (X ×ˢ X) := by
  have hFdef : ℒₛₑₜ-function₁[V] (fun P : V ↦ partitionRelation P X) := by zdef
  refine ⟨graphOfDefinable (partitionsOn X) (℘ (X ×ˢ X)) (fun P ↦ partitionRelation P X) hFdef,
    graphOfDefinable_mem_function hFdef fun _ _ ↦ mem_power_iff.mpr sep_subset,
    fun P Q R hPR hQR ↦ ?_⟩
  have hP := kpair_mem_graphOfDefinable_iff.mp hPR
  have hQ := kpair_mem_graphOfDefinable_iff.mp hQR
  exact partitionRelation_injective (mem_partitionsOn.mp hP.1) (mem_partitionsOn.mp hQ.1)
    (hP.2.2.symm.trans hQ.2.2)

/-- Blocks of `P` in which `A` fails to be cofinite. -/
noncomputable def badPartitionBlocks (P A : V) : V := {B ∈ P ; ¬ IsFinite (B \ A)}

@[simp] lemma mem_badPartitionBlocks {P A B : V} :
    B ∈ badPartitionBlocks P A ↔ B ∈ P ∧ ¬ IsFinite (B \ A) := mem_sep_iff

instance badPartitionBlocks.definable : ℒₛₑₜ-function₂[V] badPartitionBlocks := by
  have hd : ℒₛₑₜ-relation₃[V] (fun D P A ↦ ∀ B, B ∈ D ↔ B ∈ P ∧ ¬ IsFinite (B \ A)) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = badPartitionBlocks (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_badPartitionBlocks]

/-- Subsets of `X` cofinite in all but finitely many blocks of `P`. -/
noncomputable def partitionCofiniteFilter (P X : V) : V :=
  {A ∈ ℘ X ; IsFinite (badPartitionBlocks P A)}

@[simp] lemma mem_partitionCofiniteFilter {P X A : V} :
    A ∈ partitionCofiniteFilter P X ↔ A ⊆ X ∧ IsFinite (badPartitionBlocks P A) := by
  simp only [partitionCofiniteFilter, mem_sep_iff, mem_power_iff]

instance partitionCofiniteFilter.definable : ℒₛₑₜ-function₂[V] partitionCofiniteFilter := by
  have hd : ℒₛₑₜ-relation₃[V] (fun F P X ↦ ∀ A, A ∈ F ↔
      A ⊆ X ∧ IsFinite (badPartitionBlocks P A)) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = partitionCofiniteFilter (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_partitionCofiniteFilter]

lemma sdiff_relative_complement_eq_inter {B X A : V} (hBX : B ⊆ X) : B \ (X \ A) = B ∩ A := by
  ext x
  simp only [mem_sdiff_iff, mem_inter_iff]
  exact ⟨fun ⟨hxB, hNot⟩ ↦ ⟨hxB, by_contra fun hxA ↦ hNot ⟨hBX x hxB, hxA⟩⟩,
    fun ⟨hxB, hxA⟩ ↦ ⟨hxB, by tauto⟩⟩

theorem finite_intersections_complement_mem_partitionCofiniteFilter {P X A : V}
    (hP : IsPartitionOn P X) (hFin : ∀ B ∈ P, IsFinite (A ∩ B)) :
    X \ A ∈ partitionCofiniteFilter P X := by
  refine mem_partitionCofiniteFilter.mpr ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
  have he : badPartitionBlocks P (X \ A) = ∅ := subset_empty_iff_eq_empty.mp fun B hB ↦ by
    obtain ⟨hBP, hBad⟩ := mem_badPartitionBlocks.mp hB
    refine (hBad ?_).elim
    rw [sdiff_relative_complement_eq_inter (hP.1 B hBP).1, inter_comm]
    exact hFin B hBP
  rw [he]
  exact IsFinite.empty

/-- Inclusion modulo a finite set (`A \ B` is finite). -/
def AlmostSubset (A B : V) : Prop := IsFinite (A \ B)

instance AlmostSubset.definable : ℒₛₑₜ-relation[V] AlmostSubset := by
  unfold AlmostSubset; zdef

lemma AlmostSubset.of_subset {A B : V} (h : A ⊆ B) : AlmostSubset A B := by
  have he : A \ B = ∅ := subset_empty_iff_eq_empty.mp fun x hx ↦
    ((mem_sdiff_iff.mp hx).2 (h x (mem_sdiff_iff.mp hx).1)).elim
  unfold AlmostSubset
  rw [he]
  exact IsFinite.empty

lemma AlmostSubset.refl (A : V) : AlmostSubset A A := .of_subset (subset_refl A)

/-- Filter of subsets of `X` almost-containing some member of `S`. -/
noncomputable def almostGeneratedFilter (S X : V) : V :=
  {A ∈ ℘ X ; ∃ B ∈ S, AlmostSubset B A}

@[simp] lemma mem_almostGeneratedFilter {S X A : V} :
    A ∈ almostGeneratedFilter S X ↔ A ⊆ X ∧ ∃ B ∈ S, AlmostSubset B A := by
  simp only [almostGeneratedFilter, mem_sep_iff, mem_power_iff]

instance almostGeneratedFilter.definable : ℒₛₑₜ-function₂[V] almostGeneratedFilter := by
  have hd : ℒₛₑₜ-relation₃[V] (fun F S X ↦ ∀ A, A ∈ F ↔
      A ⊆ X ∧ ∃ B ∈ S, AlmostSubset B A) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = almostGeneratedFilter (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_almostGeneratedFilter]

noncomputable def codedInitialFamily (e H n : V) : V := {B ∈ H ; e ‘ B ∈ n}

@[simp] lemma mem_codedInitialFamily {e H n B : V} :
    B ∈ codedInitialFamily e H n ↔ B ∈ H ∧ e ‘ B ∈ n := mem_sep_iff

instance codedInitialFamily.definable : ℒₛₑₜ-function₃[V] codedInitialFamily := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K e H n ↦ ∀ B, B ∈ K ↔ B ∈ H ∧ e ‘ B ∈ n) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = codedInitialFamily (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_codedInitialFamily]

/-- Candidate extensions at a stage of the `ω₁`-recursion for a Ramsey ultrafilter. -/
noncomputable def ramseyStageCandidates (H A P : V) : V :=
  {B ∈ ℘ (ω : V) ; ¬ IsFinite B ∧ (∀ C ∈ H, AlmostSubset B C) ∧
    (B ⊆ A ∨ B ⊆ ω \ A) ∧
    (IsPartitionOn P ω → (∃ C ∈ P, B ⊆ C) ∨ IsPartialSelector B P)}

@[simp] lemma mem_ramseyStageCandidates {H A P B : V} : B ∈ ramseyStageCandidates H A P ↔
    B ⊆ (ω : V) ∧ ¬ IsFinite B ∧ (∀ C ∈ H, AlmostSubset B C) ∧
    (B ⊆ A ∨ B ⊆ ω \ A) ∧
    (IsPartitionOn P ω → (∃ C ∈ P, B ⊆ C) ∨ IsPartialSelector B P) := by
  simp only [ramseyStageCandidates, mem_sep_iff, mem_power_iff]

instance ramseyStageCandidates.definable : ℒₛₑₜ-function₃[V] ramseyStageCandidates := by
  have hd : ℒₛₑₜ-relation₄[V] (fun D H A P ↦ ∀ B, B ∈ D ↔ B ⊆ (ω : V) ∧ ¬ IsFinite B ∧
      (∀ C ∈ H, AlmostSubset B C) ∧ (B ⊆ A ∨ B ⊆ ω \ A) ∧
      (IsPartitionOn P ω → (∃ C ∈ P, B ⊆ C) ∨ IsPartialSelector B P)) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = ramseyStageCandidates (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_ramseyStageCandidates]

/-- Choose the member of `D` with least ordinal code under `e`. -/
noncomputable def leastCodedSubset (e D : V) : V := (inverse e) ‘ (⋂ˢ (image e D))

instance leastCodedSubset.definable : ℒₛₑₜ-function₂[V] leastCodedSubset := by
  unfold leastCodedSubset; zdef

noncomputable def ramseyRecursionStep (e q r : V) : V :=
  leastCodedSubset e (ramseyStageCandidates (range r)
    ((inverse e) ‘ (domain r)) ((inverse q) ‘ (domain r)))

instance ramseyRecursionStep.definable : ℒₛₑₜ-function₃[V] ramseyRecursionStep := by
  unfold ramseyRecursionStep; zdef

def IsRamseyStage (e q α B : V) : Prop :=
  B ⊆ (ω : V) ∧ ¬ IsFinite B ∧
    (B ⊆ (inverse e) ‘ α ∨ B ⊆ ω \ ((inverse e) ‘ α)) ∧
    (IsPartitionOn ((inverse q) ‘ α) ω →
      (∃ C ∈ (inverse q) ‘ α, B ⊆ C) ∨ IsPartialSelector B ((inverse q) ‘ α))

instance IsRamseyStage.definable : ℒₛₑₜ-relation₄[V] IsRamseyStage := by
  unfold IsRamseyStage; zdef

end PartitionsZ

/-! ### Non-P-points, pseudointersections, thinning, and Ramsey ultrafilters under CH -/

section RamseyZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem IsRamseyUltrafilter.isPPoint {U : V} (hU : IsRamseyUltrafilter U) : IsPPoint U := by
  refine ⟨hU.1, hU.2.1, fun P hP hAvoid ↦ ?_⟩
  obtain ⟨A, hAU, hA⟩ := hU.2.2 P hP hAvoid
  refine ⟨A, hAU, fun B hB ↦ ?_⟩
  obtain ⟨x, he⟩ := hA B hB
  rw [he]
  exact IsFinite.singleton x

theorem partitionsOn_omega_cardLE_power : partitionsOn (ω : V) ≤# ℘ (ω : V) :=
  (partitionsOn_cardLE_power_prod ω).trans
    (prod_cardEQ_self_of_isCardinal_of_ω_subset isCardinal_ω (subset_refl _)).le.power

theorem partitionsOn_omega_cardLE_omegaOne_of_CH (hCH : ℘ (ω : V) ≋ hartogs (ω : V)) :
    partitionsOn (ω : V) ≤# hartogs (ω : V) :=
  partitionsOn_omega_cardLE_power.trans hCH.le

theorem partitionCofiniteFilter_isFilter {P X : V} (hP : IsPartitionOn P X)
    (hPInf : ¬ IsFinite P) (hBlocks : ∀ B ∈ P, ¬ IsFinite B) :
    IsFilterOn (partitionCofiniteFilter P X) X where
  subset_space _ hA := (mem_partitionCofiniteFilter.mp hA).1
  space_mem := mem_partitionCofiniteFilter.mpr ⟨subset_refl _, by
    have he : badPartitionBlocks P X = ∅ := subset_empty_iff_eq_empty.mp fun B hB ↦ by
      obtain ⟨hBP, hBad⟩ := mem_badPartitionBlocks.mp hB
      have hb : B \ X = ∅ := subset_empty_iff_eq_empty.mp fun x hx ↦
        ((mem_sdiff_iff.mp hx).2 ((hP.1 B hBP).1 x (mem_sdiff_iff.mp hx).1)).elim
      exact (hBad (hb ▸ IsFinite.empty)).elim
    rw [he]; exact IsFinite.empty⟩
  empty_not_mem h := by
    have hFin := (mem_partitionCofiniteFilter.mp h).2
    have he : badPartitionBlocks P ∅ = P := by
      ext B
      simp only [mem_badPartitionBlocks]
      refine ⟨And.left, fun hB ↦ ⟨hB, ?_⟩⟩
      have hb : B \ (∅ : V) = B := by ext x; simp
      rw [hb]; exact hBlocks B hB
    exact hPInf (he ▸ hFin)
  inter_mem A hA C hC := by
    have ha := mem_partitionCofiniteFilter.mp hA
    have hc := mem_partitionCofiniteFilter.mp hC
    refine mem_partitionCofiniteFilter.mpr ⟨fun x hx ↦ ha.1 x (mem_inter_iff.mp hx).1,
      (ha.2.union hc.2).of_subset fun B hB ↦ ?_⟩
    obtain ⟨hBP, hBad⟩ := mem_badPartitionBlocks.mp hB
    by_cases hBA : IsFinite (B \ A)
    · have hBC : ¬ IsFinite (B \ C) := fun hBC ↦ by
        have he : B \ (A ∩ C) = (B \ A) ∪ (B \ C) := by
          ext x; simp only [mem_sdiff_iff, mem_inter_iff, mem_union_iff]; tauto
        exact hBad (he ▸ hBA.union hBC)
      exact mem_union_iff.mpr (Or.inr (mem_badPartitionBlocks.mpr ⟨hBP, hBC⟩))
    · exact mem_union_iff.mpr (Or.inl (mem_badPartitionBlocks.mpr ⟨hBP, hBA⟩))
  upward A hA C hAC hCX := mem_partitionCofiniteFilter.mpr
    ⟨hCX, (mem_partitionCofiniteFilter.mp hA).2.of_subset fun B hB ↦ by
      obtain ⟨hBP, hBad⟩ := mem_badPartitionBlocks.mp hB
      exact mem_badPartitionBlocks.mpr ⟨hBP, fun hFin ↦ hBad (hFin.of_subset fun x hx ↦
        mem_sdiff_iff.mpr
          ⟨(mem_sdiff_iff.mp hx).1, fun hxA ↦ (mem_sdiff_iff.mp hx).2 (hAC x hxA)⟩)⟩⟩

theorem cofinite_mem_partitionCofiniteFilter {P X A : V} (hP : IsPartitionOn P X)
    (hAX : A ⊆ X) (hFin : IsFinite (X \ A)) : A ∈ partitionCofiniteFilter P X := by
  refine mem_partitionCofiniteFilter.mpr ⟨hAX, ?_⟩
  have he : badPartitionBlocks P A = ∅ := subset_empty_iff_eq_empty.mp fun B hB ↦ by
    obtain ⟨hBP, hBad⟩ := mem_badPartitionBlocks.mp hB
    exact (hBad (hFin.of_subset fun x hx ↦
      mem_sdiff_iff.mpr ⟨(hP.1 B hBP).1 x (mem_sdiff_iff.mp hx).1, (mem_sdiff_iff.mp hx).2⟩)).elim
  rw [he]; exact IsFinite.empty

theorem partitionCofiniteFilter_not_principal {P X : V} (hP : IsPartitionOn P X) :
    ¬ IsPrincipalFilterOn (partitionCofiniteFilter P X) X :=
  not_isPrincipalFilterOn_of_omits_points fun x _ ↦
    ⟨X \ {x}, cofinite_mem_partitionCofiniteFilter hP (fun _ hy ↦ (mem_sdiff_iff.mp hy).1)
      ((IsFinite.singleton x).of_subset fun y hy ↦ by
        obtain ⟨hyX, hyNot⟩ := mem_sdiff_iff.mp hy
        by_contra hyx; exact hyNot (mem_sdiff_iff.mpr ⟨hyX, hyx⟩)), by simp⟩

theorem block_complement_mem_partitionCofiniteFilter {P X B : V}
    (hP : IsPartitionOn P X) (hB : B ∈ P) : X \ B ∈ partitionCofiniteFilter P X := by
  refine mem_partitionCofiniteFilter.mpr ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1,
    (IsFinite.singleton B).of_subset fun C hC ↦ mem_singleton_iff.mpr ?_⟩
  obtain ⟨hCP, hBad⟩ := mem_badPartitionBlocks.mp hC
  by_contra hCB
  have he : C \ (X \ B) = ∅ :=
    (sdiff_relative_complement_eq_inter (hP.1 C hCP).1).trans (hP.2.2 C hCP B hB hCB)
  exact hBad (he ▸ IsFinite.empty)

theorem ultrafilter_extension_partitionCofiniteFilter_not_pPoint {P U : V}
    (hP : IsOmegaPartition P) (hSub : partitionCofiniteFilter P ω ⊆ U) : ¬ IsPPoint U := by
  intro hp
  have hAvoid : ∀ B ∈ P, B ∉ U := fun B hB hBU ↦
    hp.1.1.complement_not_mem hBU (hSub _ (block_complement_mem_partitionCofiniteFilter hP.1 hB))
  obtain ⟨A, hAU, hA⟩ := hp.2.2 P hP hAvoid
  exact hp.1.1.complement_not_mem hAU
    (hSub _ (finite_intersections_complement_mem_partitionCofiniteFilter hP.1 hA))

theorem HasChoice.exists_nonprincipal_ultrafilter_not_pPoint_of_partition (hAC : HasChoice V)
    {P : V} (hP : IsOmegaPartition P) (hBlocks : ∀ B ∈ P, B ≋ (ω : V)) :
    ∃ U : V, IsUltrafilterOn U ω ∧ ¬ IsPrincipalFilterOn U ω ∧ ¬ IsPPoint U := by
  have hPInf : ¬ IsFinite P := fun h ↦ h.not_cardLE_of_omega_subset (subset_refl _) hP.2.ge
  have hBInf : ∀ B ∈ P, ¬ IsFinite B := fun B hB h ↦
    h.not_cardLE_of_omega_subset (subset_refl _) (hBlocks B hB).ge
  obtain ⟨U, hU, hSub⟩ :=
    hAC.exists_ultrafilter_extension (partitionCofiniteFilter_isFilter hP.1 hPInf hBInf)
  refine ⟨U, hU, not_isPrincipalFilterOn_of_omits_points fun x _ ↦ ?_,
    ultrafilter_extension_partitionCofiniteFilter_not_pPoint hP hSub⟩
  exact ⟨ω \ {x}, hSub _ (cofinite_mem_partitionCofiniteFilter hP.1
    (fun _ hy ↦ (mem_sdiff_iff.mp hy).1) ((IsFinite.singleton x).of_subset fun y hy ↦ by
      obtain ⟨hyω, hyNot⟩ := mem_sdiff_iff.mp hy
      by_contra hyx; exact hyNot (mem_sdiff_iff.mpr ⟨hyω, hyx⟩))), by simp⟩

/-- A concrete `ω`-partition of `ω` into infinite blocks (in `ZF`). -/
theorem exists_omegaPartition_infinite_pieces :
    ∃ P : V, IsOmegaPartition P ∧ ∀ B ∈ P, B ≋ (ω : V) := by
  let W : V := ω
  let C : V := {B ∈ ℘ (W ×ˢ W) ; ∃ n ∈ W, B = W ×ˢ ({n} : V)}
  have hCmem : ∀ B : V, B ∈ C ↔ ∃ n ∈ W, B = W ×ˢ ({n} : V) := fun B ↦ by
    simp only [C, mem_sep_iff, mem_power_iff]
    exact ⟨And.right, fun ⟨n, hn, heq⟩ ↦ ⟨heq ▸ prod_subset_prod_of_subset (subset_refl _)
      (fun _ hm ↦ (mem_singleton_iff.mp hm) ▸ hn), n, hn, heq⟩⟩
  have hC : IsPartitionOn C (W ×ˢ W) := by
    refine ⟨fun B hB ↦ ?_, ?_, fun B hB D hD hBD ↦ ?_⟩
    · obtain ⟨n, hn, rfl⟩ := (hCmem B).mp hB
      exact ⟨prod_subset_prod_of_subset (subset_refl _) fun _ hm ↦ (mem_singleton_iff.mp hm) ▸ hn,
        ⟨0, n⟩ₖ, kpair_mem_iff.mpr ⟨zero_mem_ω, by simp⟩⟩
    · ext p
      constructor
      · intro hp
        obtain ⟨B, hB, hpB⟩ := mem_sUnion_iff.mp hp
        exact mem_power_iff.mp (mem_sep_iff.mp hB).1 p hpB
      · intro hp
        obtain ⟨m, hm, n, hn, rfl⟩ := mem_prod_iff.mp hp
        exact mem_sUnion_iff.mpr ⟨W ×ˢ ({n} : V), (hCmem _).mpr ⟨n, hn, rfl⟩,
          kpair_mem_iff.mpr ⟨hm, by simp⟩⟩
    · obtain ⟨n, hn, rfl⟩ := (hCmem B).mp hB
      obtain ⟨m, hm, rfl⟩ := (hCmem D).mp hD
      refine subset_empty_iff_eq_empty.mp fun p hp ↦ ?_
      obtain ⟨hpN, hpM⟩ := mem_inter_iff.mp hp
      obtain ⟨_, _, b, hb, rfl⟩ := mem_prod_iff.mp hpN
      have hbN := mem_singleton_iff.mp hb
      have hbM := mem_singleton_iff.mp (kpair_mem_iff.mp hpM).2
      exact (hBD (congrArg (fun k ↦ W ×ˢ ({k} : V)) (hbN.symm.trans hbM))).elim
  have hCard : C ≋ W := by
    have hFdef : ℒₛₑₜ-function₁[V] (fun n : V ↦ W ×ˢ ({n} : V)) := by zdef
    let g := graphOfDefinable W C (fun n ↦ W ×ˢ ({n} : V)) hFdef
    have hg : g ∈ C ^ W := graphOfDefinable_mem_function hFdef fun n hn ↦ (hCmem _).mpr ⟨n, hn, rfl⟩
    have hInj : Injective g := fun n m B hn hm ↦ by
      have hn' := kpair_mem_graphOfDefinable_iff.mp hn
      have hm' := kpair_mem_graphOfDefinable_iff.mp hm
      have hp : ⟨(0 : V), n⟩ₖ ∈ W ×ˢ ({m} : V) :=
        (hn'.2.2.symm.trans hm'.2.2) ▸ kpair_mem_iff.mpr ⟨zero_mem_ω, by simp⟩
      exact mem_singleton_iff.mp (kpair_mem_iff.mp hp).2
    have hRange : range g = C := subset_antisymm (range_subset_of_mem_function hg) fun B hB ↦ by
      obtain ⟨n, hn, rfl⟩ := (hCmem B).mp hB
      exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hn, hB, rfl⟩)
    exact (CardEQ.of_bijective ⟨hg, hInj, hRange⟩).symm
  obtain ⟨f, hf⟩ := (prod_cardEQ_self_of_isCardinal_of_ω_subset
    (V := V) isCardinal_ω (subset_refl _)).symm.exists_bijective
  refine ⟨pullbackFamily f W C, ⟨hC.pullback hf,
    (pullbackFamily_cardEQ hf fun B hB ↦ (hC.1 B hB).1).trans hCard⟩, fun B hB ↦ ?_⟩
  obtain ⟨D, hD, rfl⟩ := mem_pullbackFamily.mp hB
  have hDsub := (hC.1 D hD).1
  obtain ⟨n, _, rfl⟩ := (hCmem D).mp hD
  exact (setPullback_cardEQ hf hDsub).trans (CardEQ.tagProd W n).symm

/-- Existence of a nonprincipal ultrafilter on `ω` that is not a P-point (under AC). -/
theorem exists_nonprincipal_ultrafilter_not_pPoint [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖] :
    ∃ U : V, IsUltrafilterOn U ω ∧ ¬ IsPrincipalFilterOn U ω ∧ ¬ IsPPoint U := by
  obtain ⟨P, hP, hBlocks⟩ := exists_omegaPartition_infinite_pieces (V := V)
  exact hasChoice_of_models_ac.exists_nonprincipal_ultrafilter_not_pPoint_of_partition hP hBlocks

lemma AlmostSubset.trans {A B C : V} (hAB : AlmostSubset A B) (hBC : AlmostSubset B C) :
    AlmostSubset A C :=
  (hAB.union hBC).of_subset fun x hx ↦ by
    obtain ⟨hxA, hxC⟩ := mem_sdiff_iff.mp hx
    by_cases hxB : x ∈ B
    · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hxB, hxC⟩))
    · exact mem_union_iff.mpr (Or.inl (mem_sdiff_iff.mpr ⟨hxA, hxB⟩))

lemma AlmostSubset.inter {A B C : V} (hAB : AlmostSubset A B) (hAC : AlmostSubset A C) :
    AlmostSubset A (B ∩ C) := by
  have he : A \ (B ∩ C) = (A \ B) ∪ (A \ C) := by
    ext x; simp only [mem_sdiff_iff, mem_inter_iff, mem_union_iff]; tauto
  change IsFinite (A \ (B ∩ C))
  rw [he]
  exact hAB.union hAC

lemma AlmostSubset.infinite_of_infinite_left {A B : V} (hAB : AlmostSubset A B)
    (hA : ¬ IsFinite A) : ¬ IsFinite B := fun hB ↦
  hA ((hAB.union hB).of_subset fun x hx ↦ by
    by_cases hxB : x ∈ B
    · exact mem_union_iff.mpr (Or.inr hxB)
    · exact mem_union_iff.mpr (Or.inl (mem_sdiff_iff.mpr ⟨hx, hxB⟩)))

theorem almostGeneratedFilter_isFilter {S X : V} (hS : IsNonempty S)
    (hSX : ∀ B ∈ S, B ⊆ X) (hInf : ∀ B ∈ S, ¬ IsFinite B)
    (hDir : ∀ B ∈ S, ∀ C ∈ S, ∃ D ∈ S, AlmostSubset D B ∧ AlmostSubset D C) :
    IsFilterOn (almostGeneratedFilter S X) X where
  subset_space _ hA := (mem_almostGeneratedFilter.mp hA).1
  space_mem := by
    obtain ⟨B, hB⟩ := hS
    exact mem_almostGeneratedFilter.mpr ⟨subset_refl _, B, hB, AlmostSubset.of_subset (hSX B hB)⟩
  empty_not_mem h := by
    obtain ⟨_, B, hB, hFin⟩ := mem_almostGeneratedFilter.mp h
    have he : B \ (∅ : V) = B := by ext x; simp
    exact hInf B hB (he ▸ hFin)
  inter_mem A hA C hC := by
    obtain ⟨hAX, B, hB, hBA⟩ := mem_almostGeneratedFilter.mp hA
    obtain ⟨_, D, hD, hDC⟩ := mem_almostGeneratedFilter.mp hC
    obtain ⟨E, hE, hEB, hED⟩ := hDir B hB D hD
    exact mem_almostGeneratedFilter.mpr ⟨fun x hx ↦ hAX x (mem_inter_iff.mp hx).1,
      E, hE, (hEB.trans hBA).inter (hED.trans hDC)⟩
  upward _ hA _ hAC hCX := by
    obtain ⟨_, B, hB, hBA⟩ := mem_almostGeneratedFilter.mp hA
    exact mem_almostGeneratedFilter.mpr ⟨hCX, B, hB, hBA.trans (AlmostSubset.of_subset hAC)⟩

theorem almostGeneratedFilter_not_principal {S X : V} (hS : IsNonempty S)
    (hSX : ∀ B ∈ S, B ⊆ X) : ¬ IsPrincipalFilterOn (almostGeneratedFilter S X) X :=
  not_isPrincipalFilterOn_of_omits_points fun x _ ↦ by
    obtain ⟨B, hB⟩ := hS
    refine ⟨X \ {x}, mem_almostGeneratedFilter.mpr
      ⟨fun _ hy ↦ (mem_sdiff_iff.mp hy).1, B, hB, (IsFinite.singleton x).of_subset fun y hy ↦ ?_⟩,
      by simp⟩
    obtain ⟨hyB, hyNot⟩ := mem_sdiff_iff.mp hy
    by_contra hyx
    exact hyNot (mem_sdiff_iff.mpr ⟨hSX B hB y hyB, hyx⟩)

theorem ramseyUltrafilter_of_almostDirected_family {S : V} (hS : IsNonempty S)
    (hSω : ∀ B ∈ S, B ⊆ (ω : V)) (hInf : ∀ B ∈ S, ¬ IsFinite B)
    (hDir : ∀ B ∈ S, ∀ C ∈ S, ∃ D ∈ S, AlmostSubset D B ∧ AlmostSubset D C)
    (hDecide : ∀ A : V, A ⊆ (ω : V) → ∃ B ∈ S, AlmostSubset B A ∨ AlmostSubset B (ω \ A))
    (hPartitions : ∀ P : V, IsOmegaPartition P →
      (∃ A ∈ P, ∃ B ∈ S, AlmostSubset B A) ∨ ∃ B ∈ S, IsPartialSelector B P) :
    IsRamseyUltrafilter (almostGeneratedFilter S ω) := by
  have hF := almostGeneratedFilter_isFilter hS hSω hInf hDir
  have hUltra : IsUltrafilterOn (almostGeneratedFilter S ω) ω := ⟨hF, fun A hA ↦ by
    obtain ⟨B, hB, hBA | hBA⟩ := hDecide A hA
    · exact Or.inl (mem_almostGeneratedFilter.mpr ⟨hA, B, hB, hBA⟩)
    · exact Or.inr (mem_almostGeneratedFilter.mpr ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, B, hB, hBA⟩)⟩
  refine isRamseyUltrafilter_iff_partial_selectors.mpr
    ⟨hUltra, almostGeneratedFilter_not_principal hS hSω, fun P hP hAvoid ↦ ?_⟩
  rcases hPartitions P hP with ⟨A, hA, B, hB, hBA⟩ | ⟨B, hB, hSel⟩
  · exact (hAvoid A hA (mem_almostGeneratedFilter.mpr ⟨(hP.1.1 A hA).1, B, hB, hBA⟩)).elim
  · exact ⟨B, mem_almostGeneratedFilter.mpr ⟨hSω B hB, B, hB, AlmostSubset.refl B⟩, hSel⟩

lemma codedInitialFamily_finite {e H n : V} (he : e ∈ (ω : V) ^ H) (hInj : Injective e)
    (hn : n ∈ (ω : V)) : IsFinite (codedInitialFamily e H n) := by
  have hFdef : ℒₛₑₜ-function₁[V] (fun B : V ↦ e ‘ B) := by zdef
  refine IsFinite.of_cardLE_mem_ω hn
    ⟨graphOfDefinable (codedInitialFamily e H n) n (fun B ↦ e ‘ B) hFdef,
    graphOfDefinable_mem_function hFdef fun _ hB ↦ (mem_codedInitialFamily.mp hB).2,
    fun A B k hA hB ↦ ?_⟩
  have hA' := kpair_mem_graphOfDefinable_iff.mp hA
  have hB' := kpair_mem_graphOfDefinable_iff.mp hB
  obtain ⟨a, _, hAa⟩ := exists_of_mem_function he A (mem_codedInitialFamily.mp hA'.1).1
  obtain ⟨b, _, hBb⟩ := exists_of_mem_function he B (mem_codedInitialFamily.mp hB'.1).1
  have hab : a = b := by
    rw [← value_eq_of_kpair_mem he hAa, ← value_eq_of_kpair_mem he hBb]
    exact hA'.2.2.symm.trans hB'.2.2
  exact hInj A B a hAa (hab.symm ▸ hBb)

/-- Every countable family of subsets of `ω` with the strong finite intersection property has an
infinite pseudointersection (in `ZF`). -/
theorem exists_infinite_pseudointersection {H : V} (hCount : H ≤# (ω : V))
    (hStrong : ∀ K : V, K ⊆ H → IsFinite K → ¬ IsFinite (intersectionWithin ω K)) :
    ∃ A : V, A ⊆ (ω : V) ∧ ¬ IsFinite A ∧ ∀ B ∈ H, AlmostSubset A B := by
  obtain ⟨e, he, heInj⟩ := hCount
  let D : V → V := fun n ↦ intersectionWithin ω (codedInitialFamily e H n) \ n
  let a : V → V := fun n ↦ ⋂ˢ D n
  have haDef : ℒₛₑₜ-function₁[V] a := by zdef
  have hD : ∀ n ∈ (ω : V), IsNonempty (D n) := fun n hn ↦
    ne_empty_iff_isNonempty.mp fun hz ↦
      hStrong (codedInitialFamily e H n) sep_subset (codedInitialFamily_finite he heInj hn)
        ((IsFinite.of_mem_ω hn).of_subset fun x hx ↦ by
          by_contra hxn
          have hxD : x ∈ D n := mem_sdiff_iff.mpr ⟨hx, hxn⟩
          exact not_mem_empty (hz ▸ hxD))
  have ha : ∀ n ∈ (ω : V), a n ∈ D n := fun n hn ↦ by
    have : IsNonempty (D n) := hD n hn
    exact IsOrdinal.sInter_mem fun x hx ↦
      IsOrdinal.nat (mem_intersectionWithin.mp (mem_sdiff_iff.mp hx).1).1
  have haω : ∀ n ∈ (ω : V), a n ∈ (ω : V) := fun n hn ↦
    (mem_intersectionWithin.mp (mem_sdiff_iff.mp (ha n hn)).1).1
  let g := graphOfDefinable ω ω a haDef
  have hg : g ∈ (ω : V) ^ (ω : V) := graphOfDefinable_mem_function haDef haω
  have hValue : ∀ n ∈ (ω : V), g ‘ n = a n := fun n hn ↦
    value_eq_of_kpair_mem hg (kpair_mem_graphOfDefinable_iff.mpr ⟨hn, haω n hn, rfl⟩)
  refine ⟨range g, range_subset_of_mem_function hg, fun hFin ↦ ?_, fun B hBH ↦ ?_⟩
  · obtain ⟨n, hn, hRn⟩ := hFin.bounded_in_omega (range_subset_of_mem_function hg)
    exact (mem_sdiff_iff.mp (ha n hn)).2 (hValue n hn ▸ hRn _ (value_mem_range hg hn))
  · have hkω : e ‘ B ∈ (ω : V) := range_subset_of_mem_function he _ (value_mem_range he hBH)
    have hBoundFin : IsFinite (image g (succ (e ‘ B))) :=
      (IsFinite.of_mem_ω (ω_succ_closed hkω)).image_of_mem_function hg
        (isCardinal_ω.1.transitive _ (ω_succ_closed hkω))
    refine hBoundFin.of_subset fun x hx ↦ ?_
    obtain ⟨hxR, hxB⟩ := mem_sdiff_iff.mp hx
    obtain ⟨n, hnx⟩ := mem_range_iff.mp hxR
    have hnx' := kpair_mem_graphOfDefinable_iff.mp hnx
    have hkNot : e ‘ B ∉ n := fun hk ↦ hxB (hnx'.2.2.symm ▸
      (mem_intersectionWithin.mp (mem_sdiff_iff.mp (ha n hnx'.1)).1).2 B
        (mem_codedInitialFamily.mpr ⟨hBH, hk⟩))
    have : IsOrdinal (e ‘ B) := IsOrdinal.nat hkω
    have : IsOrdinal n := IsOrdinal.nat hnx'.1
    have hnBound : n ∈ succ (e ‘ B) := by
      rcases IsOrdinal.mem_trichotomy (e ‘ B) n with hkn | heq | hnk
      · exact (hkNot hkn).elim
      · exact heq ▸ mem_succ_self (e ‘ B)
      · exact mem_succ_iff.mpr (Or.inr hnk)
    exact mem_image_iff.mpr ⟨n, hnBound, hnx⟩

theorem exists_pseudointersection_of_almostDirected {H : V} (hH : IsNonempty H)
    (hCount : H ≤# (ω : V)) (hHω : ∀ B ∈ H, B ⊆ (ω : V))
    (hInf : ∀ B ∈ H, ¬ IsFinite B)
    (hDir : ∀ B ∈ H, ∀ C ∈ H, ∃ D ∈ H, AlmostSubset D B ∧ AlmostSubset D C) :
    ∃ A : V, A ⊆ (ω : V) ∧ ¬ IsFinite A ∧ ∀ B ∈ H, AlmostSubset A B := by
  have hF := almostGeneratedFilter_isFilter hH hHω hInf hDir
  refine exists_infinite_pseudointersection hCount fun K hKH hKF hFin ↦ ?_
  have hK : K ⊆ almostGeneratedFilter H ω := fun B hB ↦
    mem_almostGeneratedFilter.mpr ⟨hHω B (hKH B hB), B, hKH B hB, AlmostSubset.refl B⟩
  obtain ⟨U, hU, hUK⟩ := hF.finite_lower_bound hK hKF
  obtain ⟨hUω, B, hBH, hBU⟩ := mem_almostGeneratedFilter.mp hU
  exact (hBU.infinite_of_infinite_left (hInf B hBH))
    (hFin.of_subset fun x hx ↦ mem_intersectionWithin.mpr ⟨hUω x hx, fun C hC ↦ hUK C hC x hx⟩)

lemma finite_inter_sUnion {A H : V} (hH : IsFinite H) (hEach : ∀ B ∈ H, IsFinite (A ∩ B)) :
    IsFinite (A ∩ ⋃ˢ H) := by
  have h := finiteSet_induction
    (P := fun H : V ↦ (∀ B ∈ H, IsFinite (A ∩ B)) → IsFinite (A ∩ ⋃ˢ H)) (by zdef)
    (fun _ ↦ by simpa using IsFinite.empty) (fun B H ih hEach ↦ by
      have hb := hEach B (mem_insert.mpr (Or.inl rfl))
      have hu := ih fun C hC ↦ hEach C (mem_insert.mpr (Or.inr hC))
      have he : A ∩ ⋃ˢ insert B H = (A ∩ B) ∪ (A ∩ ⋃ˢ H) := by
        ext x; simp only [mem_inter_iff, mem_sUnion_iff, mem_insert, mem_union_iff]; grind
      rw [he]; exact hb.union hu) hH
  exact h hEach

/-- Partition thinning dichotomy: an infinite subset of `ω` either meets some block of `P`
infinitely, or contains an infinite partial selector for `P`. -/
theorem exists_infinite_partition_thinning {P A : V} (hP : IsPartitionOn P ω)
    (hAω : A ⊆ (ω : V)) (hAInf : ¬ IsFinite A) :
    ∃ B : V, B ⊆ A ∧ ¬ IsFinite B ∧ ((∃ C ∈ P, B ⊆ C) ∨ IsPartialSelector B P) := by
  by_cases hLarge : ∃ C ∈ P, ¬ IsFinite (A ∩ C)
  · obtain ⟨C, hC, hInf⟩ := hLarge
    exact ⟨A ∩ C, fun _ hx ↦ (mem_inter_iff.mp hx).1, hInf,
      Or.inl ⟨C, hC, fun _ hx ↦ (mem_inter_iff.mp hx).2⟩⟩
  have hFinite : ∀ C ∈ P, IsFinite (A ∩ C) := fun C hC ↦ by_contra fun h ↦ hLarge ⟨C, hC, h⟩
  let H : V := {C ∈ P ; IsNonempty (A ∩ C)}
  let D : V := {x ∈ A ; ∃ C ∈ H, x = ⋂ˢ (A ∩ C)}
  have hMin : ∀ C ∈ H, ⋂ˢ (A ∩ C) ∈ A ∩ C := fun C hC ↦ by
    have : IsNonempty (A ∩ C) := (mem_sep_iff.mp hC).2
    exact IsOrdinal.sInter_mem fun n hn ↦ IsOrdinal.nat (hAω n (mem_inter_iff.mp hn).1)
  have hSel : IsPartialSelector D P := fun B hB x hx y hy ↦ by
    obtain ⟨hxD, hxB⟩ := mem_inter_iff.mp hx
    obtain ⟨hyD, hyB⟩ := mem_inter_iff.mp hy
    obtain ⟨_, C, hC, hx⟩ := mem_sep_iff.mp hxD
    obtain ⟨_, E, hE, hy⟩ := mem_sep_iff.mp hyD
    have hCB := hP.eq_of_common_mem (mem_sep_iff.mp hC).1 hB
      (hx.symm ▸ (mem_inter_iff.mp (hMin C hC)).2) hxB
    have hEB := hP.eq_of_common_mem (mem_sep_iff.mp hE).1 hB
      (hy.symm ▸ (mem_inter_iff.mp (hMin E hE)).2) hyB
    exact (hx.trans (congrArg (fun C ↦ ⋂ˢ (A ∩ C)) hCB)).trans
      (hy.trans (congrArg (fun E ↦ ⋂ˢ (A ∩ E)) hEB)).symm
  refine ⟨D, sep_subset, fun hDFin ↦ ?_, Or.inr hSel⟩
  have hHF : IsFinite H := by
    have hFdef : ℒₛₑₜ-function₁[V] (fun C : V ↦ ⋂ˢ (A ∩ C)) := by zdef
    refine hDFin.of_cardLE ⟨graphOfDefinable H D (fun C ↦ ⋂ˢ (A ∩ C)) hFdef,
      graphOfDefinable_mem_function hFdef fun C hC ↦
        mem_sep_iff.mpr ⟨(mem_inter_iff.mp (hMin C hC)).1, C, hC, rfl⟩,
      fun C E x hxC hxE ↦ ?_⟩
    have hC' := kpair_mem_graphOfDefinable_iff.mp hxC
    have hE' := kpair_mem_graphOfDefinable_iff.mp hxE
    exact hP.eq_of_common_mem (mem_sep_iff.mp hC'.1).1 (mem_sep_iff.mp hE'.1).1
      (hC'.2.2.symm ▸ (mem_inter_iff.mp (hMin C hC'.1)).2)
      (hE'.2.2.symm ▸ (mem_inter_iff.mp (hMin E hE'.1)).2)
  exact hAInf ((finite_inter_sUnion hHF fun C hC ↦ hFinite C (mem_sep_iff.mp hC).1).of_subset
    fun x hxA ↦ by
      obtain ⟨C, hCP, hxC⟩ := mem_sUnion_iff.mp (hP.2.1.symm ▸ hAω x hxA)
      exact mem_inter_iff.mpr ⟨hxA, mem_sUnion_iff.mpr
        ⟨C, mem_sep_iff.mpr ⟨hCP, ⟨x, mem_inter_iff.mpr ⟨hxA, hxC⟩⟩⟩, hxC⟩⟩)

lemma leastCodedSubset_mem {e D : V} (he : Bijective e (℘ (ω : V)) (hartogs (ω : V)))
    (hD : D ⊆ ℘ (ω : V)) (hNe : IsNonempty D) : leastCodedSubset e D ∈ D := by
  have hImageNe : IsNonempty (image e D) := by
    obtain ⟨A, hA⟩ := hNe
    obtain ⟨a, _, hAa⟩ := exists_of_mem_function he.1 A (hD A hA)
    exact ⟨a, mem_image_iff.mpr ⟨A, hA, hAa⟩⟩
  have hMin : ⋂ˢ (image e D) ∈ image e D := IsOrdinal.sInter_mem fun a ha ↦
    (hartogs_isOrdinal (ω : V)).of_mem (image_subset_of_mem_function he.1 a ha)
  obtain ⟨A, hA, hAa⟩ := mem_image_iff.mp hMin
  have hv : leastCodedSubset e D = A :=
    value_eq_of_kpair_mem he.symm.1 (kpair_mem_inverse_iff.mpr hAa)
  exact hv.symm ▸ hA

lemma ramseyStageCandidates_nonempty {H A P : V} (hCount : H ≤# (ω : V))
    (hHω : ∀ B ∈ H, B ⊆ (ω : V)) (hInf : ∀ B ∈ H, ¬ IsFinite B)
    (hDir : ∀ B ∈ H, ∀ C ∈ H, ∃ D ∈ H, AlmostSubset D B ∧ AlmostSubset D C) :
    IsNonempty (ramseyStageCandidates H A P) := by
  have hPseudo : ∃ B : V, B ⊆ (ω : V) ∧ ¬ IsFinite B ∧ ∀ C ∈ H, AlmostSubset B C := by
    rcases eq_empty_or_isNonempty H with rfl | hNe
    · exact ⟨ω, subset_refl _, fun h ↦ h.not_cardLE_of_omega_subset (subset_refl _) (CardLE.refl _),
        by simp⟩
    · exact exists_pseudointersection_of_almostDirected hNe hCount hHω hInf hDir
  obtain ⟨B, hBω, hBInf, hBH⟩ := hPseudo
  have hDecide : ∃ C : V, C ⊆ B ∧ ¬ IsFinite C ∧ (C ⊆ A ∨ C ⊆ ω \ A) := by
    by_cases h : IsFinite (B ∩ A)
    · have hDiff : ¬ IsFinite (B \ A) := fun hd ↦
        hBInf ((h.union hd).of_subset fun x hx ↦ by
          by_cases hxA : x ∈ A
          · exact mem_union_iff.mpr (Or.inl (mem_inter_iff.mpr ⟨hx, hxA⟩))
          · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hx, hxA⟩)))
      exact ⟨B \ A, fun _ hx ↦ (mem_sdiff_iff.mp hx).1, hDiff, Or.inr fun x hx ↦
        mem_sdiff_iff.mpr ⟨hBω x (mem_sdiff_iff.mp hx).1, (mem_sdiff_iff.mp hx).2⟩⟩
    · exact ⟨B ∩ A, fun _ hx ↦ (mem_inter_iff.mp hx).1, h,
        Or.inl fun _ hx ↦ (mem_inter_iff.mp hx).2⟩
  obtain ⟨C, hCB, hCInf, hCDec⟩ := hDecide
  have hCω := subset_trans hCB hBω
  have hThin : ∃ D : V, D ⊆ C ∧ ¬ IsFinite D ∧
      (IsPartitionOn P ω → (∃ E ∈ P, D ⊆ E) ∨ IsPartialSelector D P) := by
    by_cases hP : IsPartitionOn P ω
    · obtain ⟨D, hDC, hDInf, hD⟩ := exists_infinite_partition_thinning hP hCω hCInf
      exact ⟨D, hDC, hDInf, fun _ ↦ hD⟩
    · exact ⟨C, subset_refl _, hCInf, fun h ↦ (hP h).elim⟩
  obtain ⟨D, hDC, hDInf, hDP⟩ := hThin
  exact ⟨D, mem_ramseyStageCandidates.mpr ⟨subset_trans hDC hCω, hDInf,
    fun E hE ↦ (AlmostSubset.of_subset (subset_trans hDC hCB)).trans (hBH E hE),
    hCDec.elim (fun h ↦ Or.inl (subset_trans hDC h)) (fun h ↦ Or.inr (subset_trans hDC h)), hDP⟩⟩

/-- Internal `ω₁`-recursion constructing a Ramsey ultrafilter from CH codes of `℘ ω` and
`partitionsOn ω`. -/
theorem exists_ramseyUltrafilter_of_codes {e q : V}
    (he : Bijective e (℘ (ω : V)) (hartogs (ω : V)))
    (hq : q ∈ (hartogs (ω : V)) ^ (partitionsOn (ω : V))) (hqInj : Injective q) :
    ∃ U : V, IsRamseyUltrafilter U := by
  let θ : V := hartogs ω
  have hθ : IsOrdinal θ := hartogs_isOrdinal _
  let F : V → V := ramseyRecursionStep e q
  have hF : ℒₛₑₜ-function₁[V] F := by zdef
  let a : V → V := Replacement.transfiniteRec F hF
  have haDef : ℒₛₑₜ-function₁[V] a := by unfold a; exact inferInstance
  have hGood : ∀ α : Ordinal V, α.val ∈ θ → IsRamseyStage e q α.val (a α.val) ∧
      ∀ β ∈ α.val, AlmostSubset (a α.val) (a β) := by
    apply transfinite_induction (fun α : V ↦ α ∈ θ → IsRamseyStage e q α (a α) ∧
      ∀ β ∈ α, AlmostSubset (a α) (a β)) (by zdef)
    intro α ih hαθ
    have hPrev : ∀ β ∈ α.val, IsRamseyStage e q β (a β) ∧ ∀ γ ∈ β, AlmostSubset (a β) (a γ) :=
      fun β hβα ↦ ih ⟨β, α.ordinal.of_mem hβα⟩ hβα (hθ.transitive _ hαθ _ hβα)
    let r := Replacement.replAttemptOrEmpty F hF α.val
    have hrSpec := replAttemptOrEmpty_spec F hF α.ordinal
    change IsFunction r ∧ domain r = α.val ∧ ∀ β ∈ α.val, ∀ y, ⟨β, y⟩ₖ ∈ r ↔ y = a β at hrSpec
    have : IsFunction r := hrSpec.1
    have hr : r ∈ (range r) ^ α.val := by
      have h := IsFunction.mem_function r; rwa [hrSpec.2.1] at h
    have hValues : ∀ B ∈ range r, ∃ β ∈ α.val, B = a β := fun B hB ↦ by
      obtain ⟨β, hβB⟩ := mem_range_iff.mp hB
      have hβα := (mem_of_mem_functions hr hβB).1
      exact ⟨β, hβα, (hrSpec.2.2 β hβα B).mp hβB⟩
    have hCount : range r ≤# (ω : V) :=
      range_cardLE_omega_of_mem_function_of_cardLE_omega hr (cardLE_of_mem_hartogs hαθ)
    have hRω : ∀ B ∈ range r, B ⊆ (ω : V) := fun B hB ↦ by
      obtain ⟨β, hβ, rfl⟩ := hValues B hB; exact (hPrev β hβ).1.1
    have hRInf : ∀ B ∈ range r, ¬ IsFinite B := fun B hB ↦ by
      obtain ⟨β, hβ, rfl⟩ := hValues B hB; exact (hPrev β hβ).1.2.1
    have hDir : ∀ B ∈ range r, ∀ C ∈ range r,
        ∃ D ∈ range r, AlmostSubset D B ∧ AlmostSubset D C := by
      intro B hB C hC
      obtain ⟨β, hβ, rfl⟩ := hValues B hB
      obtain ⟨γ, hγ, rfl⟩ := hValues C hC
      have : IsOrdinal β := α.ordinal.of_mem hβ
      have : IsOrdinal γ := α.ordinal.of_mem hγ
      rcases IsOrdinal.mem_trichotomy β γ with hβγ | rfl | hγβ
      · exact ⟨a γ, hC, (hPrev γ hγ).2 β hβγ, AlmostSubset.refl _⟩
      · exact ⟨a β, hB, AlmostSubset.refl _, AlmostSubset.refl _⟩
      · exact ⟨a β, hB, AlmostSubset.refl _, (hPrev β hβ).2 γ hγβ⟩
    have hNonempty := ramseyStageCandidates_nonempty (A := (inverse e) ‘ α.val)
      (P := (inverse q) ‘ α.val) hCount hRω hRInf hDir
    have hSelected := leastCodedSubset_mem he (show ramseyStageCandidates (range r)
      ((inverse e) ‘ α.val) ((inverse q) ‘ α.val) ⊆ ℘ (ω : V) from sep_subset) hNonempty
    have hEq : a α.val = F r := transfiniteRec_eq_of_isOrdinal F hF α.ordinal
    have hMem : a α.val ∈ ramseyStageCandidates (range r)
        ((inverse e) ‘ α.val) ((inverse q) ‘ α.val) := by
      rw [hEq]
      simpa only [F, ramseyRecursionStep, hrSpec.2.1] using hSelected
    obtain ⟨hAω, hAInf, hHist, hDec, hPart⟩ := mem_ramseyStageCandidates.mp hMem
    exact ⟨⟨hAω, hAInf, hDec, hPart⟩, fun β hβ ↦
      hHist _ (mem_range_of_kpair_mem ((hrSpec.2.2 β hβ _).mpr rfl))⟩
  have hStage : ∀ α ∈ θ, IsRamseyStage e q α (a α) ∧ ∀ β ∈ α, AlmostSubset (a α) (a β) :=
    fun α hα ↦ hGood ⟨α, hθ.of_mem hα⟩ hα
  let r := Replacement.replAttemptOrEmpty F hF θ
  have hrSpec := replAttemptOrEmpty_spec F hF hθ
  change IsFunction r ∧ domain r = θ ∧ ∀ α ∈ θ, ∀ B, ⟨α, B⟩ₖ ∈ r ↔ B = a α at hrSpec
  have : IsFunction r := hrSpec.1
  have hr : r ∈ (range r) ^ θ := by
    have h := IsFunction.mem_function r; rwa [hrSpec.2.1] at h
  have hValues : ∀ B ∈ range r, ∃ α ∈ θ, B = a α := fun B hB ↦ by
    obtain ⟨α, hαB⟩ := mem_range_iff.mp hB
    have hα := (mem_of_mem_functions hr hαB).1
    exact ⟨α, hα, (hrSpec.2.2 α hα B).mp hαB⟩
  have hMember : ∀ α ∈ θ, a α ∈ range r := fun α hα ↦
    mem_range_of_kpair_mem ((hrSpec.2.2 α hα _).mpr rfl)
  have h0θ : (0 : V) ∈ θ :=
    hθ.transitive _ (self_mem_hartogs_of_isOrdinal isCardinal_ω.1) _ zero_mem_ω
  have hRω : ∀ B ∈ range r, B ⊆ (ω : V) := fun B hB ↦ by
    obtain ⟨α, hα, rfl⟩ := hValues B hB; exact (hStage α hα).1.1
  have hRInf : ∀ B ∈ range r, ¬ IsFinite B := fun B hB ↦ by
    obtain ⟨α, hα, rfl⟩ := hValues B hB; exact (hStage α hα).1.2.1
  refine ⟨almostGeneratedFilter (range r) ω, ramseyUltrafilter_of_almostDirected_family
    ⟨a 0, hMember 0 h0θ⟩ hRω hRInf ?_ ?_ ?_⟩
  · intro B hB C hC
    obtain ⟨β, hβ, rfl⟩ := hValues B hB
    obtain ⟨γ, hγ, rfl⟩ := hValues C hC
    have : IsOrdinal β := hθ.of_mem hβ
    have : IsOrdinal γ := hθ.of_mem hγ
    rcases IsOrdinal.mem_trichotomy β γ with hβγ | rfl | hγβ
    · exact ⟨a γ, hC, (hStage γ hγ).2 β hβγ, AlmostSubset.refl _⟩
    · exact ⟨a β, hB, AlmostSubset.refl _, AlmostSubset.refl _⟩
    · exact ⟨a β, hB, AlmostSubset.refl _, (hStage β hβ).2 γ hγβ⟩
  · intro A hA
    obtain ⟨α, hα, hAα⟩ := exists_of_mem_function he.1 A (mem_power_iff.mpr hA)
    have hInv : (inverse e) ‘ α = A :=
      value_eq_of_kpair_mem he.symm.1 (kpair_mem_inverse_iff.mpr hAα)
    have hDec := (hStage α hα).1.2.2.1
    rw [hInv] at hDec
    exact ⟨a α, hMember α hα, hDec.elim
      (fun h ↦ Or.inl (AlmostSubset.of_subset h)) (fun h ↦ Or.inr (AlmostSubset.of_subset h))⟩
  · intro P hP
    obtain ⟨α, hα, hPα⟩ := exists_of_mem_function hq P (mem_partitionsOn.mpr hP.1)
    have hInv : (inverse q) ‘ α = P :=
      value_eq_of_kpair_mem (inverse_mem_function hq hqInj) (kpair_mem_inverse_iff.mpr hPα)
    have hPart := (hStage α hα).1.2.2.2
    rw [hInv] at hPart
    rcases hPart hP.1 with ⟨C, hC, hAC⟩ | hSel
    · exact Or.inl ⟨C, hC, a α, hMember α hα, AlmostSubset.of_subset hAC⟩
    · exact Or.inr ⟨a α, hMember α hα, hSel⟩

/-- Under CH (`℘ ω ≋ ω₁`), there exists a Ramsey ultrafilter on `ω` (without full AC). -/
theorem exists_ramseyUltrafilter_of_CH (hCH : ℘ (ω : V) ≋ hartogs (ω : V)) :
    ∃ U : V, IsRamseyUltrafilter U := by
  obtain ⟨e, he⟩ := hCH.exists_bijective
  obtain ⟨q, hq, hqInj⟩ := partitionsOn_omega_cardLE_omegaOne_of_CH hCH
  exact exists_ramseyUltrafilter_of_codes he hq hqInj

/-- Under CH (`℘ ω ≋ ω₁`), there exists a P-point ultrafilter on `ω`. -/
theorem exists_pPoint_of_CH (hCH : ℘ (ω : V) ≋ hartogs (ω : V)) :
    ∃ U : V, IsPPoint U := by
  obtain ⟨U, hU⟩ := exists_ramseyUltrafilter_of_CH hCH
  exact ⟨U, hU.isPPoint⟩

theorem exists_ramseyUltrafilter_of_binary_CH (hCH : (2 : V) ^ (ω : V) ≋ hartogs (ω : V)) :
    ∃ U : V, IsRamseyUltrafilter U :=
  exists_ramseyUltrafilter_of_CH ((two_pow_cardEQ_power (ω : V)).symm.trans hCH)

end RamseyZF

end FFL.FirstOrder.SetTheory
