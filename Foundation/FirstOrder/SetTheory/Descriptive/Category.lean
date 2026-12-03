module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Topology.Compact
public import Foundation.FirstOrder.SetTheory.Descriptive.Continuous
public import Foundation.FirstOrder.SetTheory.Topology.BaireCategory

/-!
# Baire Category, the Baire Property, and the Kuratowski–Ulam Theorem

This file develops Baire category theory for set-coded topological spaces in
$\mathrm{ZF}$ (with countable choice `HasCountableChoice V` made explicit
whenever countable unions of meager sets are formed):

- nowhere-dense sets (`IsNowhereDense`, `nowhereDenseSets`) and their closure
  and finite-union properties;
- meager sets (`IsMeager`, `meagerSets`), showing that a nonempty Baire space
  is not meager (`IsBaireSpace.space_not_meager`) and that meager sets form a
  proper $\sigma$-complete ideal on any nonempty Baire space under countable
  choice (`meagerSets_isSigmaCompleteIdealOn`);
- local nonmeagerness kernels (`baireCategoryKernel`) and Baire-property
  envelopes (`IsBaireEnvelope`, `IsSecondCountable.exists_baireEnvelope`);
- the $\sigma$-algebra of sets with the Baire property (`HasBaireProperty`,
  `bairePropertySets`, `IsTopologicalSpace.borel_hasBaireProperty`) and basis
  refinements (`HasBaireProperty.exists_nonmeager_basis_refinement`);
- vertical sections in binary products (`productVerticalSection`,
  `productSectionAvoidanceSet`, `productOpenHorizontalCore`,
  `nonmeagerProductSections`) and the Kuratowski–Ulam category Fubini theorem
  (`HasBaireProperty.meager_iff_nonmeager_sections_meager`).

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

/-! ### Nowhere-dense sets -/

/-- A carrier-contained set is nowhere dense when every nonempty open set admits a nonempty open
refinement disjoint from it. -/
def IsNowhereDense (T A : V) : Prop :=
  A ⊆ Topology.space T ∧
    ∀ U ∈ Topology.topology T, IsNonempty U →
      ∃ W ∈ Topology.topology T, IsNonempty W ∧ W ⊆ U ∧ W ∩ A = ∅

instance IsNowhereDense.definable : ℒₛₑₜ-relation[V] IsNowhereDense := by
  unfold IsNowhereDense; zdef

/-- The internal family of all nowhere-dense subsets of a space. -/
noncomputable def nowhereDenseSets (T : V) : V :=
  sep (℘ (Topology.space T)) (fun A ↦ IsNowhereDense T A) (by zdef)

@[simp] theorem mem_nowhereDenseSets {T A : V} :
    A ∈ nowhereDenseSets T ↔ IsNowhereDense T A := by
  simp only [nowhereDenseSets, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

instance nowhereDenseSets.definable : ℒₛₑₜ-function₁[V] nowhereDenseSets := by
  have hd : ℒₛₑₜ-relation[V] (fun z T ↦ ∀ A, A ∈ z ↔ IsNowhereDense T A) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = nowhereDenseSets (v 1) ↔ _
  simp only [mem_ext_iff, mem_nowhereDenseSets]

theorem IsNowhereDense.empty (T : V) : IsNowhereDense T (∅ : V) :=
  ⟨empty_subset _, fun U hU hNonempty ↦ ⟨U, hU, hNonempty, subset_refl U, inter_empty U⟩⟩

theorem IsNowhereDense.mono {T A B : V} (hA : IsNowhereDense T A)
    (hBA : B ⊆ A) : IsNowhereDense T B := by
  refine ⟨subset_trans hBA hA.1, fun U hU hNonempty ↦ ?_⟩
  obtain ⟨W, hW, hWNonempty, hWU, hWA⟩ := hA.2 U hU hNonempty
  refine ⟨W, hW, hWNonempty, hWU, ?_⟩
  ext x
  simp only [not_mem_empty, iff_false]
  intro hx
  have hxA := mem_inter_iff.mpr ⟨(mem_inter_iff.mp hx).1, hBA x (mem_inter_iff.mp hx).2⟩
  rw [hWA] at hxA
  exact not_mem_empty hxA

/-- Two successive open refinements avoid a binary union. -/
theorem IsNowhereDense.union {T A B : V} (hA : IsNowhereDense T A)
    (hB : IsNowhereDense T B) : IsNowhereDense T (A ∪ B) := by
  refine ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hA.1 x) (hB.1 x), fun U hU hNonempty ↦ ?_⟩
  obtain ⟨W, hW, hWNonempty, hWU, hWA⟩ := hA.2 U hU hNonempty
  obtain ⟨Z, hZ, hZNonempty, hZW, hZB⟩ := hB.2 W hW hWNonempty
  refine ⟨Z, hZ, hZNonempty, subset_trans hZW hWU, ?_⟩
  ext x
  simp only [not_mem_empty, iff_false]
  intro hx
  obtain ⟨hxZ, hxAB⟩ := mem_inter_iff.mp hx
  rcases mem_union_iff.mp hxAB with hxA | hxB
  · have hBad := mem_inter_iff.mpr ⟨hZW x hxZ, hxA⟩
    rw [hWA] at hBad
    exact not_mem_empty hBad
  · have hBad := mem_inter_iff.mpr ⟨hxZ, hxB⟩
    rw [hZB] at hBad
    exact not_mem_empty hBad

/-- Any internally finite family of nowhere-dense sets has nowhere-dense union. -/
theorem isNowhereDense_sUnion_of_finite {T H : V}
    (hH : IsFinite H) (hEach : ∀ A ∈ H, IsNowhereDense T A) :
    IsNowhereDense T (⋃ˢ H) := by
  have h := finiteSet_induction
    (P := fun H : V ↦ (∀ A ∈ H, IsNowhereDense T A) → IsNowhereDense T (⋃ˢ H))
    (by zdef) ?_ ?_ hH
  · exact h hEach
  · intro _
    have hEmpty : ⋃ˢ (∅ : V) = ∅ := by ext x; simp
    rw [hEmpty]
    exact IsNowhereDense.empty (V := V) T
  · intro A H ih hAll
    have hA := hAll A (mem_insert.mpr (Or.inl rfl))
    have hUnion := ih fun B hB ↦ hAll B (mem_insert.mpr (Or.inr hB))
    have hStep : ⋃ˢ insert A H = A ∪ ⋃ˢ H := by
      ext x
      simp only [mem_sUnion_iff, mem_insert, mem_union_iff]
      constructor
      · rintro ⟨B, rfl | hB, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨B, hB, hx⟩
      · rintro (hx | ⟨B, hB, hx⟩)
        · exact ⟨A, Or.inl rfl, hx⟩
        · exact ⟨B, Or.inr hB, hx⟩
    rw [hStep]
    exact hA.union hUnion

/-- An open set disjoint from `A` is also disjoint from the closure of `A`. -/
theorem IsTopologicalSpace.open_inter_closure_eq_empty_of_inter_eq_empty
    {T W A : V} (hT : IsTopologicalSpace T) (hW : W ∈ Topology.topology T)
    (hWA : W ∩ A = ∅) : W ∩ closure T A = ∅ := by
  ext x
  simp only [not_mem_empty, iff_false]
  intro hx
  obtain ⟨hxW, hxClosure⟩ := mem_inter_iff.mp hx
  obtain ⟨y, hy⟩ := ((mem_closure_iff hT).mp hxClosure).2 W hW hxW
  rw [hWA] at hy
  exact not_mem_empty hy

theorem IsNowhereDense.closure {T A : V} (hA : IsNowhereDense T A)
    (hT : IsTopologicalSpace T) : IsNowhereDense T (closure T A) := by
  refine ⟨(closure_isClosed hT).1, fun U hU hNonempty ↦ ?_⟩
  obtain ⟨W, hW, hWNonempty, hWU, hWA⟩ := hA.2 U hU hNonempty
  exact ⟨W, hW, hWNonempty, hWU, hT.open_inter_closure_eq_empty_of_inter_eq_empty hW hWA⟩

/-- The complement of the closure of a nowhere-dense set is dense and open. -/
theorem IsNowhereDense.complement_closure_dense_open {T A : V}
    (hA : IsNowhereDense T A) (hT : IsTopologicalSpace T) :
    Topology.space T \ FFL.FirstOrder.SetTheory.closure T A ∈ Topology.topology T ∧
      IsDense T (Topology.space T \ FFL.FirstOrder.SetTheory.closure T A) := by
  refine ⟨(closure_isClosed hT).2, fun x hx ↦ (mem_sdiff_iff.mp hx).1, fun x _ U hU ↦ ?_⟩
  obtain ⟨O, hO, hxO, hOU⟩ := hU.2
  obtain ⟨W, hW, hWNonempty, hWO, hDisjoint⟩ := (hA.closure hT).2 O hO ⟨x, hxO⟩
  obtain ⟨y, hyW⟩ := hWNonempty
  refine ⟨y, mem_inter_iff.mpr ⟨hOU y (hWO y hyW), mem_sdiff_iff.mpr
    ⟨hT.isTopologyOn.member_subset_space hW y hyW, fun hyClosure ↦ ?_⟩⟩⟩
  have hBad := mem_inter_iff.mpr ⟨hyW, hyClosure⟩
  rw [hDisjoint] at hBad
  exact not_mem_empty hBad

/-- The boundary left over from the closure of an open set is nowhere dense in any topological
space. -/
theorem IsTopologicalSpace.isNowhereDense_closure_sdiff_of_open {T U : V}
    (hT : IsTopologicalSpace T) (hU : U ∈ Topology.topology T) :
    IsNowhereDense T (closure T U \ U) := by
  refine ⟨fun x hx ↦ (closure_isClosed hT).1 x (mem_sdiff_iff.mp hx).1, fun O hO hNonempty ↦ ?_⟩
  by_cases hMeet : IsNonempty (O ∩ U)
  · refine ⟨O ∩ U, hT.isTopologyOn.inter_mem hO hU, hMeet,
      fun x hx ↦ (mem_inter_iff.mp hx).1, ?_⟩
    ext x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨hxOU, hxBoundary⟩ := mem_inter_iff.mp hx
    exact (mem_sdiff_iff.mp hxBoundary).2 (mem_inter_iff.mp hxOU).2
  · have hOU : O ∩ U = ∅ := by
      ext x
      simp only [not_mem_empty, iff_false]
      exact fun hx ↦ hMeet ⟨x, hx⟩
    have hOClosure := hT.open_inter_closure_eq_empty_of_inter_eq_empty hO hOU
    refine ⟨O, hO, hNonempty, subset_refl O, ?_⟩
    ext x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨hxO, hxBoundary⟩ := mem_inter_iff.mp hx
    have hBad := mem_inter_iff.mpr ⟨hxO, (mem_sdiff_iff.mp hxBoundary).1⟩
    rw [hOClosure] at hBad
    exact not_mem_empty hBad

/-! ### Meager sets and the meager ideal -/

/-- A carrier-contained set is meager when it is covered by an at-most-countable family of
nowhere-dense sets. -/
def IsMeager (T A : V) : Prop :=
  A ⊆ Topology.space T ∧ ∃ H, H ⊆ nowhereDenseSets T ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H

instance IsMeager.definable : ℒₛₑₜ-relation[V] IsMeager := by
  unfold IsMeager; zdef

/-- The internal family of all meager subsets of a space. -/
noncomputable def meagerSets (T : V) : V :=
  sep (℘ (Topology.space T)) (fun A ↦ IsMeager T A) (by zdef)

@[simp] theorem mem_meagerSets {T A : V} : A ∈ meagerSets T ↔ IsMeager T A := by
  simp only [meagerSets, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

instance meagerSets.definable : ℒₛₑₜ-function₁[V] meagerSets := by
  have hd : ℒₛₑₜ-relation[V] (fun z T ↦ ∀ A, A ∈ z ↔ IsMeager T A) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = meagerSets (v 1) ↔ _
  simp only [mem_ext_iff, mem_meagerSets]

theorem IsMeager.empty (T : V) : IsMeager T (∅ : V) :=
  ⟨empty_subset _, ∅, empty_subset _, cardLE_empty _, by simp⟩

theorem IsMeager.of_subset {T A B : V} (hA : IsMeager T A) (hBA : B ⊆ A) : IsMeager T B := by
  obtain ⟨hAX, H, hH, hCount, hCover⟩ := hA
  exact ⟨subset_trans hBA hAX, H, hH, hCount, subset_trans hBA hCover⟩

/-- A meager cover admits a nowhere-dense sequence with empty padding. -/
theorem IsMeager.exists_nowhereDense_sequence_cover {T A : V} (hA : IsMeager T A) :
    ∃ f ∈ nowhereDenseSets T ^ (ω : V), A ⊆ ⋃ˢ range f := by
  obtain ⟨_, H, hH, hCount, hCover⟩ := hA
  obtain ⟨f, hf, _, hUnion, _⟩ := exists_countable_empty_padded_enumeration hCount
  have hSub : insert (∅ : V) H ⊆ nowhereDenseSets T := fun C hC ↦
    (mem_insert.mp hC).elim (fun he ↦ he ▸ mem_nowhereDenseSets.mpr (IsNowhereDense.empty T)) (hH C)
  exact ⟨f, mem_function_of_mem_function_of_subset hf hSub, hUnion.symm ▸ hCover⟩

/-- A nonempty Baire space is not meager in itself. -/
theorem IsBaireSpace.space_not_meager {T : V} (hBaire : IsBaireSpace T)
    (hT : IsTopologicalSpace T) (hNonempty : IsNonempty (Topology.space T)) :
    ¬ IsMeager T (Topology.space T) := by
  intro hMeager
  obtain ⟨f, hf, hCover⟩ := hMeager.exists_nowhereDense_sequence_cover
  have hND (n : V) (hn : n ∈ (ω : V)) : IsNowhereDense T (f ‘ n) :=
    mem_nowhereDenseSets.mp (range_subset_of_mem_function hf _ (value_mem_range hf hn))
  have hGDef : ℒₛₑₜ-function₁[V] (fun n ↦ Topology.space T \ closure T (f ‘ n)) := by zdef
  have hGMap : ∀ n ∈ (ω : V), Topology.space T \ closure T (f ‘ n) ∈ Topology.topology T :=
    fun n hn ↦ ((hND n hn).complement_closure_dense_open hT).1
  let G := graphOfDefinable (ω : V) (Topology.topology T)
    (fun n ↦ Topology.space T \ closure T (f ‘ n)) hGDef
  have hG : G ∈ Topology.topology T ^ (ω : V) := graphOfDefinable_mem_function hGDef hGMap
  have hGVal (n : V) (hn : n ∈ (ω : V)) : G ‘ n = Topology.space T \ closure T (f ‘ n) :=
    value_graphOfDefinable hGDef hGMap hn
  have hDense := hBaire G ⟨hG, fun n hn ↦ by
    rw [hGVal n hn]
    exact ((hND n hn).complement_closure_dense_open hT).2⟩
  obtain ⟨x, hx⟩ := hNonempty
  obtain ⟨y, hy⟩ := hDense.2 x hx (Topology.space T)
    (IsNeighborhood.of_open hT hT.isTopologyOn.space_mem hx)
  have hyAll := mem_countableIntersection.mp (mem_inter_iff.mp hy).2
  obtain ⟨C, hC, hyC⟩ := mem_sUnion_iff.mp (hCover y hyAll.1)
  obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
  have hn := (mem_of_mem_functions hf hnC).1
  have hyFn : y ∈ f ‘ n := (value_eq_of_kpair_mem hf hnC).symm ▸ hyC
  have hyClosure : y ∈ closure T (f ‘ n) :=
    subset_closure hT (hND n hn).1 y hyFn
  have hyG := hyAll.2 n hn
  rw [hGVal n hn] at hyG
  exact (mem_sdiff_iff.mp hyG).2 hyClosure

theorem IsNowhereDense.meager {T A : V} (hA : IsNowhereDense T A) : IsMeager T A :=
  ⟨hA.1, {A}, fun _ hC ↦ mem_nowhereDenseSets.mpr ((mem_singleton_iff.mp hC).symm ▸ hA),
    (IsFinite.singleton A).cardLE_of_omega_subset (subset_refl _),
    fun _ hx ↦ mem_sUnion_iff.mpr ⟨A, by simp, hx⟩⟩

/-- The cover definition is equivalent to an exact countable union of nowhere-dense sets. -/
theorem IsMeager.exists_countable_nowhereDense_union {T A : V} (hA : IsMeager T A) :
    ∃ H, H ⊆ nowhereDenseSets T ∧ H ≤# (ω : V) ∧ A = ⋃ˢ H := by
  obtain ⟨_, H, hH, hCount, hCover⟩ := hA
  have hgDef : ℒₛₑₜ-function₁[V] (fun C ↦ A ∩ C) := by zdef
  have hgMap : ∀ C ∈ H, A ∩ C ∈ nowhereDenseSets T := fun C hC ↦
    mem_nowhereDenseSets.mpr
      ((mem_nowhereDenseSets.mp (hH C hC)).mono fun _ hx ↦ (mem_inter_iff.mp hx).2)
  let g := graphOfDefinable H (nowhereDenseSets T) (fun C ↦ A ∩ C) hgDef
  have hg : g ∈ nowhereDenseSets T ^ H := graphOfDefinable_mem_function hgDef hgMap
  have hVal (C : V) (hC : C ∈ H) : g ‘ C = A ∩ C := value_graphOfDefinable hgDef hgMap hC
  refine ⟨range g, range_subset_of_mem_function hg,
    range_cardLE_omega_of_mem_function_of_cardLE_omega hg hCount, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp (hCover x hx)
    refine mem_sUnion_iff.mpr ⟨g ‘ C, value_mem_range hg hC, ?_⟩
    rw [hVal C hC]
    exact mem_inter_iff.mpr ⟨hx, hxC⟩
  · intro hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
    have hC := (mem_of_mem_functions hg hCD).1
    have hxG : x ∈ g ‘ C := (value_eq_of_kpair_mem hg hCD).symm ▸ hxD
    rw [hVal C hC] at hxG
    exact (mem_inter_iff.mp hxG).1

theorem isMeager_iff_countable_nowhereDense_union {T A : V} :
    IsMeager T A ↔ ∃ H, H ⊆ nowhereDenseSets T ∧ H ≤# (ω : V) ∧ A = ⋃ˢ H := by
  constructor
  · exact IsMeager.exists_countable_nowhereDense_union
  · rintro ⟨H, hH, hCount, hEq⟩
    refine ⟨fun x hx ↦ ?_, H, hH, hCount, fun _ hx ↦ hEq ▸ hx⟩
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp (hEq ▸ hx)
    exact (mem_nowhereDenseSets.mp (hH C hC)).1 x hxC

/-- A nowhere-dense sequence cover gives the family-based meager predicate. -/
theorem IsMeager.of_sequence_cover {T A f : V}
    (hf : f ∈ nowhereDenseSets T ^ (ω : V)) (hCover : A ⊆ ⋃ˢ range f) : IsMeager T A := by
  refine ⟨fun x hx ↦ ?_, range f, range_subset_of_mem_function hf,
    range_cardLE_omega_of_mem_function_of_cardLE_omega hf (CardLE.refl _), hCover⟩
  obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp (hCover x hx)
  exact (mem_nowhereDenseSets.mp (range_subset_of_mem_function hf C hC)).1 x hxC

/-- Binary meager union is choice-free. -/
theorem IsMeager.union {T A B : V} (hA : IsMeager T A) (hB : IsMeager T B) :
    IsMeager T (A ∪ B) := by
  obtain ⟨f, hf, hCoverA⟩ := hA.exists_nowhereDense_sequence_cover
  obtain ⟨g, hg, hCoverB⟩ := hB.exists_nowhereDense_sequence_cover
  have hkDef : ℒₛₑₜ-function₁[V] (fun n ↦ (f ‘ n) ∪ (g ‘ n)) := by zdef
  have hkMap : ∀ n ∈ (ω : V), (f ‘ n) ∪ (g ‘ n) ∈ nowhereDenseSets T := fun n hn ↦
    mem_nowhereDenseSets.mpr
      ((mem_nowhereDenseSets.mp (range_subset_of_mem_function hf _ (value_mem_range hf hn))).union
        (mem_nowhereDenseSets.mp (range_subset_of_mem_function hg _ (value_mem_range hg hn))))
  let k := graphOfDefinable (ω : V) (nowhereDenseSets T) (fun n ↦ (f ‘ n) ∪ (g ‘ n)) hkDef
  have hk : k ∈ nowhereDenseSets T ^ (ω : V) := graphOfDefinable_mem_function hkDef hkMap
  have hKVal (n : V) (hn : n ∈ (ω : V)) : k ‘ n = (f ‘ n) ∪ (g ‘ n) :=
    value_graphOfDefinable hkDef hkMap hn
  refine IsMeager.of_sequence_cover hk fun x hx ↦ ?_
  rcases mem_union_iff.mp hx with hxA | hxB
  · obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp (hCoverA x hxA)
    obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
    have hn := (mem_of_mem_functions hf hnC).1
    refine mem_sUnion_iff.mpr ⟨k ‘ n, value_mem_range hk hn, ?_⟩
    rw [hKVal n hn]
    exact mem_union_iff.mpr (Or.inl ((value_eq_of_kpair_mem hf hnC).symm ▸ hxC))
  · obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp (hCoverB x hxB)
    obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
    have hn := (mem_of_mem_functions hg hnC).1
    refine mem_sUnion_iff.mpr ⟨k ‘ n, value_mem_range hk hn, ?_⟩
    rw [hKVal n hn]
    exact mem_union_iff.mpr (Or.inr ((value_eq_of_kpair_mem hg hnC).symm ▸ hxC))

/-- Countable unions of meager sets are meager under explicit countable choice. -/
theorem isMeager_sUnion (hCC : HasCountableChoice V) {T H : V}
    (hCount : H ≤# (ω : V)) (hEach : ∀ A ∈ H, IsMeager T A) : IsMeager T (⋃ˢ H) := by
  let R : V → V → Prop := fun A J ↦ J ≤# (ω : V) ∧ A ⊆ ⋃ˢ J
  have hR : ℒₛₑₜ-relation[V] R := by unfold R; zdef
  obtain ⟨g, hg, hChosen⟩ := hCC.select_definable_relation
    (Y := ℘ (nowhereDenseSets T)) hCount R hR fun A hA ↦ by
      obtain ⟨_, J, hJ, hJCount, hCover⟩ := hEach A hA
      exact ⟨J, mem_power_iff.mpr hJ, hJCount, hCover⟩
  let K : V := ⋃ˢ range g
  have hKND : K ⊆ nowhereDenseSets T := fun C hC ↦ by
    obtain ⟨J, hJ, hCJ⟩ := mem_sUnion_iff.mp hC
    exact mem_power_iff.mp (range_subset_of_mem_function hg J hJ) C hCJ
  have hKCount : K ≤# (ω : V) := hCC.sUnion_countable
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hg hCount) fun J hJ ↦ by
      obtain ⟨A, hAJ⟩ := mem_range_iff.mp hJ
      have hA := (mem_of_mem_functions hg hAJ).1
      exact value_eq_of_kpair_mem hg hAJ ▸ (hChosen A hA).1
  refine ⟨fun x hx ↦ ?_, K, hKND, hKCount, fun x hx ↦ ?_⟩
  · obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (hEach A hA).1 x hxA
  · obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp ((hChosen A hA).2 x hxA)
    exact mem_sUnion_iff.mpr ⟨C, mem_sUnion_iff.mpr ⟨g ‘ A, value_mem_range hg hA, hC⟩, hxC⟩

theorem IsMeager.sUnion (hCC : HasCountableChoice V) {T H : V}
    (hCount : H ≤# (ω : V)) (hEach : ∀ A ∈ H, IsMeager T A) : IsMeager T (⋃ˢ H) :=
  isMeager_sUnion hCC hCount hEach

theorem meagerSets_sUnion_mem (hCC : HasCountableChoice V) {T H : V}
    (hH : H ⊆ meagerSets T) (hCount : H ≤# (ω : V)) : ⋃ˢ H ∈ meagerSets T :=
  mem_meagerSets.mpr (isMeager_sUnion hCC hCount fun A hA ↦ mem_meagerSets.mp (hH A hA))

/-- Meager sets form a proper ideal on a nonempty Baire space. -/
theorem meagerSets_isIdealOn {T : V} (hT : IsTopologicalSpace T)
    (hBaire : IsBaireSpace T) (hNonempty : IsNonempty (Topology.space T)) :
    IsIdealOn (meagerSets T) (Topology.space T) :=
  ⟨fun _ hA ↦ (mem_meagerSets.mp hA).1,
    mem_meagerSets.mpr (IsMeager.empty T),
    fun hSpace ↦ hBaire.space_not_meager hT hNonempty (mem_meagerSets.mp hSpace),
    fun _ hA _ hB ↦ mem_meagerSets.mpr ((mem_meagerSets.mp hA).union (mem_meagerSets.mp hB)),
    fun _ hA _ hBA ↦ mem_meagerSets.mpr ((mem_meagerSets.mp hA).of_subset hBA)⟩

/-- In a nonempty Baire space, countable choice makes the proper meager ideal `σ`-complete. -/
theorem meagerSets_isSigmaCompleteIdealOn (hCC : HasCountableChoice V) {T : V}
    (hT : IsTopologicalSpace T) (hBaire : IsBaireSpace T)
    (hNonempty : IsNonempty (Topology.space T)) :
    IsSigmaCompleteIdealOn (meagerSets T) (Topology.space T) :=
  ⟨meagerSets_isIdealOn hT hBaire hNonempty, fun _ hH hCount ↦ meagerSets_sUnion_mem hCC hH hCount⟩

/-! ### Local category kernels and the Baire property -/

/-- Basis neighborhoods on which the original set is meager. -/
noncomputable def meagerBasisNeighborhoods (T B A : V) : V :=
  sep B (fun U ↦ IsMeager T (A ∩ U)) (by zdef)

@[simp] theorem mem_meagerBasisNeighborhoods {T B A U : V} :
    U ∈ meagerBasisNeighborhoods T B A ↔ U ∈ B ∧ IsMeager T (A ∩ U) := mem_sep_iff

instance meagerBasisNeighborhoods.definable : ℒₛₑₜ-function₃[V] meagerBasisNeighborhoods := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H T B A ↦
      ∀ U, U ∈ H ↔ U ∈ B ∧ IsMeager T (A ∩ U)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = meagerBasisNeighborhoods (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_meagerBasisNeighborhoods]

/-- The carrier-relative kernel obtained by deleting all basis neighborhoods on which `A` is
meager. -/
noncomputable def baireCategoryKernel (T B A : V) : V :=
  Topology.space T \ ⋃ˢ meagerBasisNeighborhoods T B A

instance baireCategoryKernel.definable : ℒₛₑₜ-function₃[V] baireCategoryKernel := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K T B A ↦
      ∀ x, x ∈ K ↔ x ∈ Topology.space T ∧ x ∉ ⋃ˢ meagerBasisNeighborhoods T B A) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = baireCategoryKernel (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, baireCategoryKernel, mem_sdiff_iff]

theorem baireCategoryKernel_subset_space (T B A : V) :
    baireCategoryKernel T B A ⊆ Topology.space T :=
  fun _ hx ↦ (mem_sdiff_iff.mp hx).1

@[simp] theorem mem_baireCategoryKernel {T B A x : V} :
    x ∈ baireCategoryKernel T B A ↔ x ∈ Topology.space T ∧
      ∀ U ∈ B, x ∈ U → ¬ IsMeager T (A ∩ U) := by
  constructor
  · intro hx
    obtain ⟨hxT, hxNot⟩ := mem_sdiff_iff.mp hx
    refine ⟨hxT, fun U hUB hxU hMeager ↦ hxNot ?_⟩
    exact mem_sUnion_iff.mpr ⟨U, mem_meagerBasisNeighborhoods.mpr ⟨hUB, hMeager⟩, hxU⟩
  · rintro ⟨hxT, hAll⟩
    refine mem_sdiff_iff.mpr ⟨hxT, fun hxUnion ↦ ?_⟩
    obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hxUnion
    obtain ⟨hUB, hMeager⟩ := mem_meagerBasisNeighborhoods.mp hU
    exact hAll U hUB hxU hMeager

theorem baireCategoryKernel_isClosed_of_open_family {T B A : V}
    (hT : IsTopologicalSpace T) (hOpen : B ⊆ Topology.topology T) :
    IsClosed T (baireCategoryKernel T B A) :=
  hT.sdiff_isClosed (hT.sUnion_mem fun U hU ↦ hOpen U (mem_meagerBasisNeighborhoods.mp hU).1)

theorem baireCategoryKernel_isClosed {T B A : V}
    (hT : IsTopologicalSpace T) (hBasis : IsBasisFor T B) :
    IsClosed T (baireCategoryKernel T B A) :=
  baireCategoryKernel_isClosed_of_open_family hT fun _ hU ↦ hBasis.mem_topology hU

theorem mem_baireCategoryKernel_iff_open {T B A x : V} (hBasis : IsBasisFor T B) :
    x ∈ baireCategoryKernel T B A ↔ x ∈ Topology.space T ∧
      ∀ U ∈ Topology.topology T, x ∈ U → ¬ IsMeager T (A ∩ U) := by
  constructor
  · intro hx
    obtain ⟨hxT, hAll⟩ := mem_baireCategoryKernel.mp hx
    refine ⟨hxT, fun U hU hxU hMeager ↦ ?_⟩
    obtain ⟨W, hWB, hxW, hWU⟩ := hBasis.exists_subset_of_open hU hxU
    exact hAll W hWB hxW (hMeager.of_subset fun y hy ↦
      mem_inter_iff.mpr ⟨(mem_inter_iff.mp hy).1, hWU y (mem_inter_iff.mp hy).2⟩)
  · rintro ⟨hxT, hAll⟩
    exact mem_baireCategoryKernel.mpr
      ⟨hxT, fun U hUB hxU ↦ hAll U (hBasis.mem_topology hUB) hxU⟩

/-- For any countable neighborhood family, `A` outside its kernel is meager. -/
theorem baireCategoryKernel_residual_meager_of_countable {T B A : V}
    (hCC : HasCountableChoice V) (hCount : B ≤# (ω : V))
    (hAX : A ⊆ Topology.space T) :
    IsMeager T (A \ baireCategoryKernel T B A) := by
  let H : V := meagerBasisNeighborhoods T B A
  have hHCount : H ≤# (ω : V) := (cardLE_of_subset (show H ⊆ B from sep_subset)).trans hCount
  have hdDef : ℒₛₑₜ-function₁[V] (fun U ↦ A ∩ U) := by zdef
  have hdMap : ∀ U ∈ H, A ∩ U ∈ meagerSets T :=
    fun U hU ↦ mem_meagerSets.mpr (mem_meagerBasisNeighborhoods.mp hU).2
  let d := graphOfDefinable H (meagerSets T) (fun U ↦ A ∩ U) hdDef
  have hd : d ∈ meagerSets T ^ H := graphOfDefinable_mem_function hdDef hdMap
  have hVal (U : V) (hU : U ∈ H) : d ‘ U = A ∩ U := value_graphOfDefinable hdDef hdMap hU
  have hUnionMeager := isMeager_sUnion hCC
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hd hHCount)
    fun D hD ↦ mem_meagerSets.mp (range_subset_of_mem_function hd D hD)
  refine hUnionMeager.of_subset fun x hx ↦ ?_
  obtain ⟨hxA, hxNotKernel⟩ := mem_sdiff_iff.mp hx
  have hxUnion : x ∈ ⋃ˢ H := by
    by_contra hxNotUnion
    exact hxNotKernel (mem_sdiff_iff.mpr ⟨hAX x hxA, hxNotUnion⟩)
  obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hxUnion
  refine mem_sUnion_iff.mpr ⟨d ‘ U, value_mem_range hd hU, ?_⟩
  rw [hVal U hU]
  exact mem_inter_iff.mpr ⟨hxA, hxU⟩

theorem baireCategoryKernel_residual_meager {T B A : V}
    (hCC : HasCountableChoice V) (_hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V))
    (hAX : A ⊆ Topology.space T) :
    IsMeager T (A \ baireCategoryKernel T B A) :=
  baireCategoryKernel_residual_meager_of_countable hCC hCount hAX

/-- The Baire property of a subset: it agrees with an open set modulo a meager symmetric
difference. -/
def HasBaireProperty (T A : V) : Prop :=
  A ⊆ Topology.space T ∧ ∃ U ∈ Topology.topology T,
    IsMeager T (setSymmetricDifference A U)

instance HasBaireProperty.definable : ℒₛₑₜ-relation[V] HasBaireProperty := by
  unfold HasBaireProperty; zdef

noncomputable def bairePropertySets (T : V) : V :=
  sep (℘ (Topology.space T)) (fun A ↦ HasBaireProperty T A) (by zdef)

@[simp] theorem mem_bairePropertySets {T A : V} :
    A ∈ bairePropertySets T ↔ HasBaireProperty T A := by
  simp only [bairePropertySets, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

instance bairePropertySets.definable : ℒₛₑₜ-function₁[V] bairePropertySets := by
  have hd : ℒₛₑₜ-relation[V] (fun B T ↦ ∀ A, A ∈ B ↔ HasBaireProperty T A) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = bairePropertySets (v 1) ↔ _
  simp only [mem_ext_iff, mem_bairePropertySets]

theorem IsTopologicalSpace.open_hasBaireProperty {T U : V}
    (hT : IsTopologicalSpace T) (hU : U ∈ Topology.topology T) : HasBaireProperty T U := by
  refine ⟨hT.isTopologyOn.member_subset_space hU, U, hU, ?_⟩
  rw [setSymmetricDifference_self]
  exact IsMeager.empty T

theorem IsMeager.hasBaireProperty {T A : V} (hA : IsMeager T A)
    (hT : IsTopologicalSpace T) : HasBaireProperty T A :=
  ⟨hA.1, ∅, hT.empty_mem_topology, by simpa only [setSymmetricDifference_empty_right] using hA⟩

/-- Replacing the open representative by its closure only adds its nowhere-dense boundary. -/
theorem HasBaireProperty.exists_closed_meager_difference {T A : V}
    (hA : HasBaireProperty T A) (hT : IsTopologicalSpace T) :
    ∃ C, IsClosed T C ∧ IsMeager T (setSymmetricDifference A C) := by
  obtain ⟨U, hU, hDiff⟩ := hA.2
  have hUCl : U ⊆ closure T U := subset_closure hT (hT.isTopologyOn.member_subset_space hU)
  have hFringe : IsMeager T (setSymmetricDifference U (closure T U)) := by
    rw [setSymmetricDifference_eq_sdiff_of_subset hUCl]
    exact (hT.isNowhereDense_closure_sdiff_of_open hU).meager
  exact ⟨closure T U, closure_isClosed hT,
    (hDiff.union hFringe).of_subset (setSymmetricDifference_triangle_subset A U (closure T U))⟩

theorem HasBaireProperty.complement {T A : V} (hA : HasBaireProperty T A)
    (hT : IsTopologicalSpace T) : HasBaireProperty T (Topology.space T \ A) := by
  obtain ⟨C, hC, hDiff⟩ := hA.exists_closed_meager_difference hT
  refine ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, Topology.space T \ C, hC.2, ?_⟩
  rw [setSymmetricDifference_relative_complements hA.1 hC.1]
  exact hDiff

theorem IsClosed.hasBaireProperty {T C : V} (hC : IsClosed T C)
    (hT : IsTopologicalSpace T) : HasBaireProperty T C := by
  have hDouble := (hT.open_hasBaireProperty hC.2).complement hT
  have hEq : Topology.space T \ (Topology.space T \ C) = C := by
    ext x
    have hxC : x ∈ C → x ∈ Topology.space T := hC.1 x
    simp only [mem_sdiff_iff]
    tauto
  exact hEq ▸ hDouble

theorem HasBaireProperty.union {T A B : V} (hA : HasBaireProperty T A)
    (hT : IsTopologicalSpace T) (hB : HasBaireProperty T B) : HasBaireProperty T (A ∪ B) := by
  obtain ⟨U, hU, hADiff⟩ := hA.2
  obtain ⟨W, hW, hBDiff⟩ := hB.2
  have hOpen : U ∪ W ∈ Topology.topology T := by
    have hFamily : insert U ({W} : V) ⊆ Topology.topology T := fun _ hO ↦
      (mem_insert.mp hO).elim (fun he ↦ he ▸ hU) (fun he ↦ (mem_singleton_iff.mp he).symm ▸ hW)
    simpa only [sUnion_insert, sUnion_singleton_eq] using hT.isTopologyOn.sUnion_mem hFamily
  have hSub : setSymmetricDifference (A ∪ B) (U ∪ W) ⊆
      setSymmetricDifference A U ∪ setSymmetricDifference B W := fun x hx ↦ by
    simp only [mem_setSymmetricDifference, mem_union_iff] at hx ⊢
    tauto
  exact ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hA.1 x) (hB.1 x),
    U ∪ W, hOpen, (hADiff.union hBDiff).of_subset hSub⟩

theorem HasBaireProperty.inter {T A B : V} (hA : HasBaireProperty T A)
    (hT : IsTopologicalSpace T) (hB : HasBaireProperty T B) : HasBaireProperty T (A ∩ B) := by
  have h := ((hA.complement hT).union hT (hB.complement hT)).complement hT
  have hEq : Topology.space T \ ((Topology.space T \ A) ∪ (Topology.space T \ B)) = A ∩ B := by
    ext x
    have hxA : x ∈ A → x ∈ Topology.space T := hA.1 x
    have hxB : x ∈ B → x ∈ Topology.space T := hB.1 x
    simp only [mem_sdiff_iff, mem_union_iff, mem_inter_iff]
    tauto
  simpa only [hEq] using h

theorem HasBaireProperty.diff {T A B : V} (hA : HasBaireProperty T A)
    (hT : IsTopologicalSpace T) (hB : HasBaireProperty T B) :
    HasBaireProperty T (A \ B) := by
  have hInter := hA.inter hT (hB.complement hT)
  have hEq : A ∩ (Topology.space T \ B) = A \ B := by
    ext x
    have hxSpace := hA.1 x
    simp only [mem_inter_iff, mem_sdiff_iff]
    tauto
  exact hEq ▸ hInter

/-- A set sandwiched between a Baire-property lower set and an upper set with meager gap has the
Baire property. -/
theorem HasBaireProperty.of_meager_sandwich {T L A H : V}
    (hL : HasBaireProperty T L) (hT : IsTopologicalSpace T)
    (hHSpace : H ⊆ Topology.space T) (hBelow : L ⊆ A) (hAbove : A ⊆ H)
    (hGap : IsMeager T (H \ L)) : HasBaireProperty T A := by
  have hDiff : IsMeager T (A \ L) := hGap.of_subset fun x hx ↦
    mem_sdiff_iff.mpr ⟨hAbove x (mem_sdiff_iff.mp hx).1, (mem_sdiff_iff.mp hx).2⟩
  have hUnion := hL.union hT (hDiff.hasBaireProperty hT)
  have hEq : L ∪ (A \ L) = A := by
    ext x
    have hxBelow := hBelow x
    simp only [mem_union_iff, mem_sdiff_iff]
    tauto
  rw [hEq] at hUnion
  exact ⟨subset_trans hAbove hHSpace, hUnion.2⟩

/-- Countable unions of Baire-property sets have the Baire property under countable choice. -/
theorem hasBaireProperty_sUnion {T H : V} (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hCount : H ≤# (ω : V))
    (hEach : ∀ A ∈ H, HasBaireProperty T A) : HasBaireProperty T (⋃ˢ H) := by
  let R : V → V → Prop := fun A U ↦ IsMeager T (setSymmetricDifference A U)
  have hR : ℒₛₑₜ-relation[V] R := by unfold R; zdef
  obtain ⟨f, hf, hChosen⟩ := hCC.select_definable_relation
    (Y := Topology.topology T) hCount R hR fun A hA ↦ (hEach A hA).2
  have hDiffDef : ℒₛₑₜ-function₁[V] (fun A ↦ setSymmetricDifference A (f ‘ A)) := by zdef
  have hdMap : ∀ A ∈ H, setSymmetricDifference A (f ‘ A) ∈ meagerSets T :=
    fun A hA ↦ mem_meagerSets.mpr (hChosen A hA)
  let d := graphOfDefinable H (meagerSets T) (fun A ↦ setSymmetricDifference A (f ‘ A)) hDiffDef
  have hd : d ∈ meagerSets T ^ H := graphOfDefinable_mem_function hDiffDef hdMap
  have hDiffVal : ∀ A ∈ H, d ‘ A = setSymmetricDifference A (f ‘ A) :=
    fun A hA ↦ value_graphOfDefinable hDiffDef hdMap hA
  have hError := isMeager_sUnion hCC
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hd hCount)
    fun C hC ↦ mem_meagerSets.mp (range_subset_of_mem_function hd C hC)
  refine ⟨fun x hx ↦ ?_, ⋃ˢ range f,
    hT.isTopologyOn.sUnion_mem (range_subset_of_mem_function hf),
    hError.of_subset (setSymmetricDifference_sUnion_range_subset hf hd hDiffVal)⟩
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
  exact (hEach A hA).1 x hxA

theorem IsTopologicalSpace.bairePropertySets_isAlgebra {T : V} (hT : IsTopologicalSpace T) :
    IsAlgebraOfSubsetsOn (bairePropertySets T) (Topology.space T) where
  subset_space := fun _ hA ↦ (mem_bairePropertySets.mp hA).1
  empty_mem := mem_bairePropertySets.mpr (hT.open_hasBaireProperty hT.empty_mem_topology)
  space_mem := mem_bairePropertySets.mpr (hT.open_hasBaireProperty hT.space_mem_topology)
  union_mem := fun _ hA _ hB ↦ mem_bairePropertySets.mpr
    ((mem_bairePropertySets.mp hA).union hT (mem_bairePropertySets.mp hB))
  inter_mem := fun _ hA _ hB ↦ mem_bairePropertySets.mpr
    ((mem_bairePropertySets.mp hA).inter hT (mem_bairePropertySets.mp hB))
  compl_mem := fun _ hA ↦ mem_bairePropertySets.mpr ((mem_bairePropertySets.mp hA).complement hT)

theorem IsTopologicalSpace.bairePropertySets_isSigmaAlgebra {T : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V) :
    IsSigmaAlgebraOfSubsetsOn (bairePropertySets T) (Topology.space T) :=
  ⟨hT.bairePropertySets_isAlgebra, fun _ hH hCount ↦
    mem_bairePropertySets.mpr (hasBaireProperty_sUnion hT hCC hCount
      fun A hA ↦ mem_bairePropertySets.mp (hH A hA))⟩

theorem IsTopologicalSpace.borelSets_subset_bairePropertySets {T : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V) :
    borelSets T ⊆ bairePropertySets T :=
  generatedSigmaAlgebra_least (hT.bairePropertySets_isSigmaAlgebra hCC)
    fun _ hU ↦ mem_bairePropertySets.mpr (hT.open_hasBaireProperty hU)

theorem IsTopologicalSpace.borel_hasBaireProperty {T A : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V) (hA : A ∈ borelSets T) :
    HasBaireProperty T A :=
  mem_bairePropertySets.mp (hT.borelSets_subset_bairePropertySets hCC A hA)

/-! ### Basis refinements and Baire envelopes -/

/-- Every open set is the union of the basis elements contained in it. -/
theorem IsBasisFor.sUnion_subfamily_eq_of_open {T B O : V}
    (hBasis : IsBasisFor T B) (hO : O ∈ Topology.topology T) :
    ⋃ˢ sep B (fun U ↦ U ⊆ O) (by zdef) = O := by
  ext x
  constructor
  · intro hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hx
    exact (mem_sep_iff.mp hU).2 x hxU
  · intro hx
    obtain ⟨U, hUB, hxU, hUO⟩ := hBasis.exists_subset_of_open hO hx
    exact mem_sUnion_iff.mpr ⟨U, mem_sep_iff.mpr ⟨hUB, hUO⟩, hxU⟩

/-- A nonmeager open set contains a nonmeager member of a countable basis. -/
theorem IsBasisFor.exists_nonmeager_subset_of_open {T B O : V}
    (hBasis : IsBasisFor T B) (hCC : HasCountableChoice V)
    (hCount : B ≤# (ω : V)) (hO : O ∈ Topology.topology T)
    (hNotO : ¬ IsMeager T O) :
    ∃ U ∈ B, U ⊆ O ∧ ¬ IsMeager T U := by
  let H : V := sep B (fun U ↦ U ⊆ O) (by zdef)
  have hHCount : H ≤# (ω : V) := (cardLE_of_subset (show H ⊆ B from sep_subset)).trans hCount
  have hCover : ⋃ˢ H = O := hBasis.sUnion_subfamily_eq_of_open hO
  by_contra hNo
  have hEach : ∀ U ∈ H, IsMeager T U := fun U hU ↦ by
    by_contra hNotU
    obtain ⟨hUB, hUO⟩ := mem_sep_iff.mp hU
    exact hNo ⟨U, hUB, hUO, hNotU⟩
  exact hNotO (hCover ▸ isMeager_sUnion hCC hHCount hEach)

/-- Every nonmeager set with the Baire property is comeager on a nonmeager basis element. -/
theorem HasBaireProperty.exists_nonmeager_basis_refinement {T B A : V}
    (hA : HasBaireProperty T A) (_hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hBasis : IsBasisFor T B)
    (hCount : B ≤# (ω : V)) (hNotA : ¬ IsMeager T A) :
    ∃ U ∈ B, ¬ IsMeager T U ∧ IsMeager T (U \ A) := by
  obtain ⟨O, hO, hDiff⟩ := hA.2
  have hNotO : ¬ IsMeager T O := fun hMeagerO ↦
    hNotA ((hMeagerO.union hDiff).of_subset fun x hxA ↦ by
      by_cases hxO : x ∈ O
      · exact mem_union_iff.mpr (Or.inl hxO)
      · exact mem_union_iff.mpr (Or.inr (mem_setSymmetricDifference.mpr (Or.inl ⟨hxA, hxO⟩))))
  obtain ⟨U, hUB, hUO, hNotU⟩ := hBasis.exists_nonmeager_subset_of_open hCC hCount hO hNotO
  refine ⟨U, hUB, hNotU, hDiff.of_subset fun x hx ↦ ?_⟩
  obtain ⟨hxU, hxNotA⟩ := mem_sdiff_iff.mp hx
  exact mem_setSymmetricDifference.mpr (Or.inr ⟨hUO x hxU, hxNotA⟩)

theorem IsSecondCountable.exists_countable_nonmeager_refinement_basis {T : V}
    (hSecond : IsSecondCountable T) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) :
    ∃ B, B ≤# (ω : V) ∧ IsBasisFor T B ∧
      ∀ A, HasBaireProperty T A → ¬ IsMeager T A →
        ∃ U ∈ B, ¬ IsMeager T U ∧ IsMeager T (U \ A) := by
  obtain ⟨B, hCount, hBasis⟩ := hSecond
  exact ⟨B, hCount, hBasis, fun _ hA hNotA ↦
    hA.exists_nonmeager_basis_refinement hT hCC hBasis hCount hNotA⟩

/-- A Baire-property envelope contains `A` and has no nonmeager Baire-property subset in its
excess over `A`. -/
def IsBaireEnvelope (T A H : V) : Prop :=
  A ⊆ H ∧ HasBaireProperty T H ∧
    ∀ D, D ⊆ H \ A → HasBaireProperty T D → IsMeager T D

instance IsBaireEnvelope.definable : ℒₛₑₜ-relation₃[V] IsBaireEnvelope := by
  unfold IsBaireEnvelope; zdef

/-- A canonical envelope relative to a basis: add the closed set of points whose every basis
neighborhood meets `A` in a nonmeager set. -/
noncomputable def baireEnvelope (T B A : V) : V := A ∪ baireCategoryKernel T B A

instance baireEnvelope.definable : ℒₛₑₜ-function₃[V] baireEnvelope := by
  unfold baireEnvelope; zdef

theorem subset_baireEnvelope (T B A : V) : A ⊆ baireEnvelope T B A :=
  fun _ hx ↦ mem_union_iff.mpr (Or.inl hx)

theorem baireEnvelope_hasBaireProperty {T B A : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V))
    (hAX : A ⊆ Topology.space T) : HasBaireProperty T (baireEnvelope T B A) := by
  have hClosed := baireCategoryKernel_isClosed (A := A) hT hBasis
  have hResidual := baireCategoryKernel_residual_meager hCC hBasis hCount hAX
  have hUnion := (hClosed.hasBaireProperty hT).union hT (hResidual.hasBaireProperty hT)
  have hEq : baireCategoryKernel T B A ∪ (A \ baireCategoryKernel T B A) =
      baireEnvelope T B A := by
    ext x
    simp only [baireEnvelope, mem_union_iff, mem_sdiff_iff]
    tauto
  exact hEq ▸ hUnion

theorem baireEnvelope_isBaireEnvelope {T B A : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V))
    (hAX : A ⊆ Topology.space T) : IsBaireEnvelope T A (baireEnvelope T B A) := by
  refine ⟨subset_baireEnvelope T B A,
    baireEnvelope_hasBaireProperty hT hCC hBasis hCount hAX, fun D hD hDBP ↦ ?_⟩
  by_contra hNotD
  obtain ⟨U, hUB, hNotU, hUD⟩ :=
    hDBP.exists_nonmeager_basis_refinement hT hCC hBasis hCount hNotD
  have hDKernel : D ⊆ baireCategoryKernel T B A := fun x hx ↦ by
    obtain ⟨hxEnvelope, hxNotA⟩ := mem_sdiff_iff.mp (hD x hx)
    exact (mem_union_iff.mp hxEnvelope).resolve_left hxNotA
  have hAU : IsMeager T (A ∩ U) := hUD.of_subset fun x hx ↦ by
    obtain ⟨hxA, hxU⟩ := mem_inter_iff.mp hx
    exact mem_sdiff_iff.mpr ⟨hxU, fun hxD ↦ (mem_sdiff_iff.mp (hD x hxD)).2 hxA⟩
  apply hNotU
  refine hUD.of_subset fun x hxU ↦ mem_sdiff_iff.mpr ⟨hxU, fun hxD ↦ ?_⟩
  exact (mem_baireCategoryKernel.mp (hDKernel x hxD)).2 U hUB hxU hAU

/-- Every subset of a second-countable space has a Baire-property envelope. -/
theorem IsSecondCountable.exists_baireEnvelope {T A : V}
    (hSecond : IsSecondCountable T) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hAX : A ⊆ Topology.space T) :
    ∃ H, IsBaireEnvelope T A H := by
  obtain ⟨B, hCount, hBasis⟩ := hSecond
  exact ⟨baireEnvelope T B A, baireEnvelope_isBaireEnvelope hT hCC hBasis hCount hAX⟩

theorem IsSecondCountable.exists_baireProperty_superset {T A : V}
    (hSecond : IsSecondCountable T) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hAX : A ⊆ Topology.space T) :
    ∃ H, A ⊆ H ∧ HasBaireProperty T H ∧
      ∀ D, D ⊆ H \ A → HasBaireProperty T D → IsMeager T D :=
  hSecond.exists_baireEnvelope hT hCC hAX

/-! ### Vertical product sections and the Kuratowski–Ulam theorem -/

/-- The vertical section of an ordered-pair set, relative to the second factor's carrier. -/
noncomputable def productVerticalSection (T A x : V) : V :=
  sep (Topology.space T) (fun y ↦ ⟨x, y⟩ₖ ∈ A) (by zdef)

@[simp] theorem mem_productVerticalSection {T A x y : V} :
    y ∈ productVerticalSection T A x ↔ y ∈ Topology.space T ∧ ⟨x, y⟩ₖ ∈ A := mem_sep_iff

instance productVerticalSection.definable : ℒₛₑₜ-function₃[V] productVerticalSection := by
  have hd : ℒₛₑₜ-relation₄[V] (fun D T A x ↦
      ∀ y, y ∈ D ↔ y ∈ Topology.space T ∧ ⟨x, y⟩ₖ ∈ A) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = productVerticalSection (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_productVerticalSection]

theorem productVerticalSection_subset_space (T A x : V) :
    productVerticalSection T A x ⊆ Topology.space T := sep_subset

theorem mem_productVerticalSection_of_subset {S T A x y : V}
    (hA : A ⊆ Topology.space S ×ˢ Topology.space T) :
    y ∈ productVerticalSection T A x ↔ ⟨x, y⟩ₖ ∈ A :=
  ⟨fun hy ↦ (mem_productVerticalSection.mp hy).2,
    fun hy ↦ mem_productVerticalSection.mpr ⟨(kpair_mem_iff.mp (hA _ hy)).2, hy⟩⟩

theorem productVerticalSection_mono {T A B x : V} (hAB : A ⊆ B) :
    productVerticalSection T A x ⊆ productVerticalSection T B x := fun _ hy ↦
  mem_productVerticalSection.mpr
    ⟨(mem_productVerticalSection.mp hy).1, hAB _ (mem_productVerticalSection.mp hy).2⟩

@[simp] theorem productVerticalSection_empty (T x : V) :
    productVerticalSection T (∅ : V) x = ∅ := by
  ext y; simp only [mem_productVerticalSection, not_mem_empty, and_false]

theorem productVerticalSection_union (T A B x : V) :
    productVerticalSection T (A ∪ B) x =
      productVerticalSection T A x ∪ productVerticalSection T B x := by
  ext y; simp only [mem_productVerticalSection, mem_union_iff]; tauto

theorem productVerticalSection_inter (T A B x : V) :
    productVerticalSection T (A ∩ B) x =
      productVerticalSection T A x ∩ productVerticalSection T B x := by
  ext y; simp only [mem_productVerticalSection, mem_inter_iff]; tauto

theorem productVerticalSection_sdiff (T A B x : V) :
    productVerticalSection T (A \ B) x =
      productVerticalSection T A x \ productVerticalSection T B x := by
  ext y; simp only [mem_productVerticalSection, mem_sdiff_iff]; tauto

theorem productVerticalSection_symmDiff (T A B x : V) :
    productVerticalSection T (setSymmetricDifference A B) x =
      setSymmetricDifference (productVerticalSection T A x) (productVerticalSection T B x) := by
  ext y; simp only [mem_productVerticalSection, mem_setSymmetricDifference]; tauto

theorem productVerticalSection_complement {S T A x : V} (hx : x ∈ Topology.space S) :
    productVerticalSection T ((Topology.space S ×ˢ Topology.space T) \ A) x =
      Topology.space T \ productVerticalSection T A x := by
  ext y
  simp only [mem_productVerticalSection, mem_sdiff_iff, kpair_mem_iff, hx, true_and]
  tauto

theorem productVerticalSection_prod_of_mem {T U W x : V}
    (hx : x ∈ U) (hW : W ⊆ Topology.space T) :
    productVerticalSection T (U ×ˢ W) x = W := by
  ext y
  simp only [mem_productVerticalSection, kpair_mem_iff, hx, true_and]
  exact ⟨fun hy ↦ hy.2, fun hy ↦ ⟨hW y hy, hy⟩⟩

theorem productVerticalSection_prod_of_not_mem {T U W x : V} (hx : x ∉ U) :
    productVerticalSection T (U ×ˢ W) x = ∅ := by
  ext y
  simp only [mem_productVerticalSection, kpair_mem_iff, hx, false_and, and_false, not_mem_empty]

theorem exists_productVerticalSection_family (T H x : V) :
    ∃ g ∈ (℘ (Topology.space T)) ^ H,
      (∀ A ∈ H, g ‘ A = productVerticalSection T A x) ∧
      productVerticalSection T (⋃ˢ H) x = ⋃ˢ range g := by
  have hgDef : ℒₛₑₜ-function₁[V] (fun A ↦ productVerticalSection T A x) := by zdef
  have hgMap : ∀ A ∈ H, productVerticalSection T A x ∈ ℘ (Topology.space T) :=
    fun A _ ↦ mem_power_iff.mpr (productVerticalSection_subset_space T A x)
  let g := graphOfDefinable H (℘ (Topology.space T))
    (fun A ↦ productVerticalSection T A x) hgDef
  have hg : g ∈ (℘ (Topology.space T)) ^ H := graphOfDefinable_mem_function hgDef hgMap
  have hVal (A : V) (hA : A ∈ H) : g ‘ A = productVerticalSection T A x :=
    value_graphOfDefinable hgDef hgMap hA
  refine ⟨g, hg, hVal, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨hyT, hPair⟩ := mem_productVerticalSection.mp hy
    obtain ⟨A, hA, hPairA⟩ := mem_sUnion_iff.mp hPair
    exact mem_sUnion_iff.mpr ⟨g ‘ A, value_mem_range hg hA,
      (hVal A hA).symm ▸ mem_productVerticalSection.mpr ⟨hyT, hPairA⟩⟩
  · intro hy
    obtain ⟨D, hD, hyD⟩ := mem_sUnion_iff.mp hy
    obtain ⟨A, hAD⟩ := mem_range_iff.mp hD
    have hA := (mem_of_mem_functions hg hAD).1
    have hySection : y ∈ productVerticalSection T A x :=
      ((value_eq_of_kpair_mem hg hAD).symm.trans (hVal A hA)) ▸ hyD
    obtain ⟨hyT, hPairA⟩ := mem_productVerticalSection.mp hySection
    exact mem_productVerticalSection.mpr ⟨hyT, mem_sUnion_iff.mpr ⟨A, hA, hPairA⟩⟩

theorem rectangle_open_binaryProductSpace {S T U W : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hU : U ∈ Topology.topology S) (hW : W ∈ Topology.topology T) :
    U ×ˢ W ∈ Topology.topology (binaryProductSpace S T) := by
  rw [topology_binaryProductSpace]
  exact (binaryProductBasis_isBasis hS hT).mem_basisTopology
    (rectangle_mem_binaryProductBasis hS hT hU hW)

theorem exists_open_rectangle_of_mem_binaryProductSpace {S T O x y : V}
    (hO : O ∈ Topology.topology (binaryProductSpace S T)) (hxy : ⟨x, y⟩ₖ ∈ O) :
    ∃ U ∈ Topology.topology S, ∃ W ∈ Topology.topology T,
      x ∈ U ∧ y ∈ W ∧ U ×ˢ W ⊆ O := by
  rw [topology_binaryProductSpace] at hO
  obtain ⟨R, hR, hPairR, hRO⟩ := (mem_basisTopology_iff.mp hO).2 _ hxy
  obtain ⟨_, U, hU, W, hW, rfl⟩ := mem_sep_iff.mp hR
  obtain ⟨hxU, hyW⟩ := kpair_mem_iff.mp hPairR
  exact ⟨U, hU, W, hW, hxU, hyW, hRO⟩

theorem productVerticalSection_open {S T O x : V}
    (_hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hO : O ∈ Topology.topology (binaryProductSpace S T)) (_hx : x ∈ Topology.space S) :
    productVerticalSection T O x ∈ Topology.topology T := by
  let H : V := sep (Topology.topology T) (fun W ↦ W ⊆ productVerticalSection T O x) (by zdef)
  have hEq : productVerticalSection T O x = ⋃ˢ H := by
    ext y
    constructor
    · intro hy
      obtain ⟨_, hPair⟩ := mem_productVerticalSection.mp hy
      obtain ⟨_, _, W, hW, hxU, hyW, hRectangle⟩ :=
        exists_open_rectangle_of_mem_binaryProductSpace hO hPair
      have hWSub : W ⊆ productVerticalSection T O x := fun z hz ↦
        mem_productVerticalSection.mpr ⟨hT.member_subset_space hW z hz,
          hRectangle _ (kpair_mem_iff.mpr ⟨hxU, hz⟩)⟩
      exact mem_sUnion_iff.mpr ⟨W, mem_sep_iff.mpr ⟨hW, hWSub⟩, hyW⟩
    · intro hy
      obtain ⟨W, hW, hyW⟩ := mem_sUnion_iff.mp hy
      exact (mem_sep_iff.mp hW).2 y hyW
  rw [hEq]
  exact hT.sUnion_mem (show H ⊆ Topology.topology T from sep_subset)

theorem IsClosed.productVerticalSection {S T F x : V}
    (hF : IsClosed (binaryProductSpace S T) F)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) (hx : x ∈ Topology.space S) :
    IsClosed T (productVerticalSection T F x) :=
  ⟨productVerticalSection_subset_space T F x,
    by simpa only [space_binaryProductSpace, productVerticalSection_complement hx] using
      productVerticalSection_open hS hT hF.2 hx⟩

theorem IsNowhereDense.prod_space {S T A : V} (hA : IsNowhereDense S A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsNowhereDense (binaryProductSpace S T) (A ×ˢ Topology.space T) := by
  have hP := binaryProductSpace_isTopologicalSpace hS hT
  refine ⟨by simpa only [space_binaryProductSpace] using
    prod_subset_prod_of_subset hA.1 (subset_refl (Topology.space T)), fun O hO hNonempty ↦ ?_⟩
  obtain ⟨p, hp⟩ := hNonempty
  have hpSpace : p ∈ Topology.space S ×ˢ Topology.space T := by
    simpa only [space_binaryProductSpace] using hP.member_subset_space hO p hp
  obtain ⟨x, _, y, _, rfl⟩ := mem_prod_iff.mp hpSpace
  obtain ⟨U, hU, W, hW, hxU, hyW, hRectangle⟩ :=
    exists_open_rectangle_of_mem_binaryProductSpace hO hp
  obtain ⟨Z, hZ, hZNonempty, hZU, hZA⟩ := hA.2 U hU ⟨x, hxU⟩
  obtain ⟨z, hzZ⟩ := hZNonempty
  refine ⟨Z ×ˢ W, rectangle_open_binaryProductSpace hS hT hZ hW,
    ⟨⟨z, y⟩ₖ, kpair_mem_iff.mpr ⟨hzZ, hyW⟩⟩,
    subset_trans (prod_subset_prod_of_subset hZU (subset_refl W)) hRectangle, ?_⟩
  ext q
  simp only [not_mem_empty, iff_false]
  intro hq
  obtain ⟨hqZW, hqAT⟩ := mem_inter_iff.mp hq
  obtain ⟨a, haZ, _, _, rfl⟩ := mem_prod_iff.mp hqZW
  have hBad := mem_inter_iff.mpr ⟨haZ, (kpair_mem_iff.mp hqAT).1⟩
  rw [hZA] at hBad
  exact not_mem_empty hBad

theorem IsNowhereDense.space_prod {S T A : V} (hA : IsNowhereDense T A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsNowhereDense (binaryProductSpace S T) (Topology.space S ×ˢ A) := by
  have hP := binaryProductSpace_isTopologicalSpace hS hT
  refine ⟨by simpa only [space_binaryProductSpace] using
    prod_subset_prod_of_subset (subset_refl (Topology.space S)) hA.1, fun O hO hNonempty ↦ ?_⟩
  obtain ⟨p, hp⟩ := hNonempty
  have hpSpace : p ∈ Topology.space S ×ˢ Topology.space T := by
    simpa only [space_binaryProductSpace] using hP.member_subset_space hO p hp
  obtain ⟨x, _, y, _, rfl⟩ := mem_prod_iff.mp hpSpace
  obtain ⟨U, hU, W, hW, hxU, hyW, hRectangle⟩ :=
    exists_open_rectangle_of_mem_binaryProductSpace hO hp
  obtain ⟨Z, hZ, hZNonempty, hZW, hZA⟩ := hA.2 W hW ⟨y, hyW⟩
  obtain ⟨z, hzZ⟩ := hZNonempty
  refine ⟨U ×ˢ Z, rectangle_open_binaryProductSpace hS hT hU hZ,
    ⟨⟨x, z⟩ₖ, kpair_mem_iff.mpr ⟨hxU, hzZ⟩⟩,
    subset_trans (prod_subset_prod_of_subset (subset_refl U) hZW) hRectangle, ?_⟩
  ext q
  simp only [not_mem_empty, iff_false]
  intro hq
  obtain ⟨hqUZ, hqSA⟩ := mem_inter_iff.mp hq
  obtain ⟨_, _, b, hbZ, rfl⟩ := mem_prod_iff.mp hqUZ
  have hBad := mem_inter_iff.mpr ⟨hbZ, (kpair_mem_iff.mp hqSA).2⟩
  rw [hZA] at hBad
  exact not_mem_empty hBad

theorem IsMeager.prod_space {S T A : V} (hA : IsMeager S A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsMeager (binaryProductSpace S T) (A ×ˢ Topology.space T) := by
  obtain ⟨hAX, H, hH, hCount, hCover⟩ := hA
  have hgDef : ℒₛₑₜ-function₁[V] (fun D ↦ D ×ˢ Topology.space T) := by zdef
  have hgMap : ∀ D ∈ H, D ×ˢ Topology.space T ∈ nowhereDenseSets (binaryProductSpace S T) :=
    fun D hD ↦ mem_nowhereDenseSets.mpr ((mem_nowhereDenseSets.mp (hH D hD)).prod_space hS hT)
  let g := graphOfDefinable H (nowhereDenseSets (binaryProductSpace S T))
    (fun D ↦ D ×ˢ Topology.space T) hgDef
  have hg : g ∈ nowhereDenseSets (binaryProductSpace S T) ^ H :=
    graphOfDefinable_mem_function hgDef hgMap
  have hVal (D : V) (hD : D ∈ H) : g ‘ D = D ×ˢ Topology.space T :=
    value_graphOfDefinable hgDef hgMap hD
  refine ⟨by simpa only [space_binaryProductSpace] using
    prod_subset_prod_of_subset hAX (subset_refl (Topology.space T)),
    range g, range_subset_of_mem_function hg,
    range_cardLE_omega_of_mem_function_of_cardLE_omega hg hCount, fun p hp ↦ ?_⟩
  obtain ⟨x, hxA, y, hyT, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (hCover x hxA)
  refine mem_sUnion_iff.mpr ⟨g ‘ D, value_mem_range hg hD, ?_⟩
  rw [hVal D hD]
  exact kpair_mem_iff.mpr ⟨hxD, hyT⟩

theorem IsMeager.space_prod {S T A : V} (hA : IsMeager T A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) :
    IsMeager (binaryProductSpace S T) (Topology.space S ×ˢ A) := by
  obtain ⟨hAT, H, hH, hCount, hCover⟩ := hA
  have hgDef : ℒₛₑₜ-function₁[V] (fun D ↦ Topology.space S ×ˢ D) := by zdef
  have hgMap : ∀ D ∈ H, Topology.space S ×ˢ D ∈ nowhereDenseSets (binaryProductSpace S T) :=
    fun D hD ↦ mem_nowhereDenseSets.mpr ((mem_nowhereDenseSets.mp (hH D hD)).space_prod hS hT)
  let g := graphOfDefinable H (nowhereDenseSets (binaryProductSpace S T))
    (fun D ↦ Topology.space S ×ˢ D) hgDef
  have hg : g ∈ nowhereDenseSets (binaryProductSpace S T) ^ H :=
    graphOfDefinable_mem_function hgDef hgMap
  have hVal (D : V) (hD : D ∈ H) : g ‘ D = Topology.space S ×ˢ D :=
    value_graphOfDefinable hgDef hgMap hD
  refine ⟨by simpa only [space_binaryProductSpace] using
    prod_subset_prod_of_subset (subset_refl (Topology.space S)) hAT,
    range g, range_subset_of_mem_function hg,
    range_cardLE_omega_of_mem_function_of_cardLE_omega hg hCount, fun p hp ↦ ?_⟩
  obtain ⟨x, hxS, y, hyA, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨D, hD, hyD⟩ := mem_sUnion_iff.mp (hCover y hyA)
  refine mem_sUnion_iff.mpr ⟨g ‘ D, value_mem_range hg hD, ?_⟩
  rw [hVal D hD]
  exact kpair_mem_iff.mpr ⟨hxS, hyD⟩

theorem IsMeager.prod {S T A B : V} (hA : IsMeager S A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) (hB : B ⊆ Topology.space T) :
    IsMeager (binaryProductSpace S T) (A ×ˢ B) :=
  (hA.prod_space hS hT).of_subset (prod_subset_prod_of_subset (subset_refl A) hB)

theorem IsMeager.prod_left {S T A B : V} (hB : IsMeager T B)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T) (hA : A ⊆ Topology.space S) :
    IsMeager (binaryProductSpace S T) (A ×ˢ B) :=
  (hB.space_prod hS hT).of_subset (prod_subset_prod_of_subset hA (subset_refl B))

/-- Coordinates whose vertical section misses some point of `U`. -/
noncomputable def productSectionAvoidanceSet (S F U : V) : V :=
  sep (Topology.space S) (fun x ↦ ∃ y ∈ U, ⟨x, y⟩ₖ ∉ F) (by zdef)

@[simp] theorem mem_productSectionAvoidanceSet {S F U x : V} :
    x ∈ productSectionAvoidanceSet S F U ↔
      x ∈ Topology.space S ∧ ∃ y ∈ U, ⟨x, y⟩ₖ ∉ F := mem_sep_iff

instance productSectionAvoidanceSet.definable :
    ℒₛₑₜ-function₃[V] productSectionAvoidanceSet := by
  have hd : ℒₛₑₜ-relation₄[V] (fun D S F U ↦
      ∀ x, x ∈ D ↔ x ∈ Topology.space S ∧ ∃ y ∈ U, ⟨x, y⟩ₖ ∉ F) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = productSectionAvoidanceSet (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_productSectionAvoidanceSet]

theorem IsClosed.productSectionAvoidanceSet_open {S T F U : V}
    (hF : IsClosed (binaryProductSpace S T) F) (hS : IsTopologicalSpace S)
    (hU : U ⊆ Topology.space T) : productSectionAvoidanceSet S F U ∈ Topology.topology S := by
  let H : V := sep (Topology.topology S) (fun O ↦ O ⊆ productSectionAvoidanceSet S F U) (by zdef)
  have hUnion : ⋃ˢ H = productSectionAvoidanceSet S F U := by
    ext x
    constructor
    · intro hx
      obtain ⟨O, hO, hxO⟩ := mem_sUnion_iff.mp hx
      exact (mem_sep_iff.mp hO).2 x hxO
    · intro hx
      obtain ⟨hxS, y, hyU, hxyNot⟩ := mem_productSectionAvoidanceSet.mp hx
      have hPairSpace : ⟨x, y⟩ₖ ∈ Topology.space (binaryProductSpace S T) := by
        rw [space_binaryProductSpace]
        exact kpair_mem_iff.mpr ⟨hxS, hU y hyU⟩
      have hxy : ⟨x, y⟩ₖ ∈ Topology.space (binaryProductSpace S T) \ F :=
        mem_sdiff_iff.mpr ⟨hPairSpace, hxyNot⟩
      obtain ⟨O, hO, W, _, hxO, hyW, hRect⟩ :=
        exists_open_rectangle_of_mem_binaryProductSpace hF.2 hxy
      refine mem_sUnion_iff.mpr ⟨O, mem_sep_iff.mpr ⟨hO, fun z hz ↦ ?_⟩, hxO⟩
      exact mem_productSectionAvoidanceSet.mpr
        ⟨hS.member_subset_space hO z hz, y, hyU,
          (mem_sdiff_iff.mp (hRect _ (kpair_mem_iff.mpr ⟨hz, hyW⟩))).2⟩
  rw [← hUnion]
  exact hS.isTopologyOn.sUnion_mem sep_subset

theorem IsNowhereDense.productSectionAvoidanceSet_dense {S T F U : V}
    (hF : IsNowhereDense (binaryProductSpace S T) F)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hU : U ∈ Topology.topology T) (hNonempty : IsNonempty U) :
    IsDense S (productSectionAvoidanceSet S F U) := by
  refine ⟨sep_subset, fun x _ N hN ↦ ?_⟩
  obtain ⟨O, hO, hxO, hON⟩ := hN.2
  obtain ⟨y, hyU⟩ := hNonempty
  obtain ⟨W, _, hWNonempty, hWRect, hWF⟩ := hF.2 (O ×ˢ U)
    (rectangle_open_binaryProductSpace hS hT hO hU)
    ⟨⟨x, y⟩ₖ, kpair_mem_iff.mpr ⟨hxO, hyU⟩⟩
  obtain ⟨p, hpW⟩ := hWNonempty
  obtain ⟨a, haO, b, hbU, rfl⟩ := mem_prod_iff.mp (hWRect p hpW)
  refine ⟨a, mem_inter_iff.mpr ⟨hON a haO, mem_productSectionAvoidanceSet.mpr
    ⟨hS.member_subset_space hO a haO, b, hbU, fun habF ↦ ?_⟩⟩⟩
  have hBad := mem_inter_iff.mpr ⟨hpW, habF⟩
  rw [hWF] at hBad
  exact not_mem_empty hBad

theorem IsDense.complement_nowhereDense_of_open {S D : V}
    (hD : IsDense S D) (hS : IsTopologicalSpace S) (hOpen : D ∈ Topology.topology S) :
    IsNowhereDense S (Topology.space S \ D) := by
  refine ⟨fun x hx ↦ (mem_sdiff_iff.mp hx).1, fun U hU hNonempty ↦ ?_⟩
  obtain ⟨x, hxU⟩ := hNonempty
  have hMeet := hD.2 x (hS.member_subset_space hU x hxU) U (IsNeighborhood.of_open hS hU hxU)
  refine ⟨U ∩ D, hS.inter_mem hU hOpen, hMeet, fun x hx ↦ (mem_inter_iff.mp hx).1, ?_⟩
  ext x
  simp only [not_mem_empty, iff_false]
  intro hx
  exact (mem_sdiff_iff.mp (mem_inter_iff.mp hx).2).2 (mem_inter_iff.mp (mem_inter_iff.mp hx).1).2

theorem IsClosed.productVerticalSection_nowhereDense_iff_avoidance {S T F B x : V}
    (hF : IsClosed (binaryProductSpace S T) F)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hBasis : IsBasisFor T B) (hx : x ∈ Topology.space S) :
    IsNowhereDense T (FFL.FirstOrder.SetTheory.productVerticalSection T F x) ↔
      ∀ U ∈ nonemptyBasis B, x ∈ productSectionAvoidanceSet S F U := by
  constructor
  · intro hSection U hU
    obtain ⟨hUB, hUNonempty⟩ := mem_nonemptyBasis.mp hU
    obtain ⟨W, hW, hWNonempty, hWU, hDisjoint⟩ :=
      hSection.2 U (hBasis.mem_topology hUB) hUNonempty
    obtain ⟨y, hyW⟩ := hWNonempty
    refine mem_productSectionAvoidanceSet.mpr ⟨hx, y, hWU y hyW, fun hxyF ↦ ?_⟩
    have hySection := mem_productVerticalSection.mpr ⟨hT.member_subset_space hW y hyW, hxyF⟩
    have hBad := mem_inter_iff.mpr ⟨hyW, hySection⟩
    rw [hDisjoint] at hBad
    exact not_mem_empty hBad
  · intro hAll
    have hClosed := hF.productVerticalSection hS hT hx
    refine ⟨productVerticalSection_subset_space T F x, fun O hO hONonempty ↦ ?_⟩
    obtain ⟨z, hzO⟩ := hONonempty
    obtain ⟨U, hUB, hzU, hUO⟩ := hBasis.exists_subset_of_open hO hzO
    obtain ⟨_, y, hyU, hxyNot⟩ := mem_productSectionAvoidanceSet.mp
      (hAll U (mem_nonemptyBasis.mpr ⟨hUB, ⟨z, hzU⟩⟩))
    refine ⟨O ∩ (Topology.space T \ FFL.FirstOrder.SetTheory.productVerticalSection T F x),
      hT.inter_mem hO hClosed.2,
      ⟨y, mem_inter_iff.mpr ⟨hUO y hyU, mem_sdiff_iff.mpr
        ⟨hT.member_subset_space hO y (hUO y hyU),
          fun hyF ↦ hxyNot (mem_productVerticalSection.mp hyF).2⟩⟩⟩,
      fun y hy ↦ (mem_inter_iff.mp hy).1, ?_⟩
    ext y
    simp only [not_mem_empty, iff_false]
    intro hy
    exact (mem_sdiff_iff.mp (mem_inter_iff.mp (mem_inter_iff.mp hy).1).2).2
      (mem_inter_iff.mp hy).2

theorem IsNowhereDense.exists_countable_dense_open_family_sections_of_closed {S T F B : V}
    (hF : IsNowhereDense (binaryProductSpace S T) F)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hClosed : IsClosed (binaryProductSpace S T) F)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V)) :
    ∃ H, H ⊆ Topology.topology S ∧ H ≤# (ω : V) ∧
      (∀ D ∈ H, IsDense S D) ∧
      sep (Topology.space S) (fun x ↦ IsNowhereDense T (productVerticalSection T F x)) (by zdef) =
        intersectionWithin (Topology.space S) H := by
  have hBCount : nonemptyBasis B ≤# (ω : V) :=
    (cardLE_of_subset (show nonemptyBasis B ⊆ B from sep_subset)).trans hCount
  have hgDef : ℒₛₑₜ-function₁[V] (productSectionAvoidanceSet S F) := by zdef
  have hgMap : ∀ U ∈ nonemptyBasis B, productSectionAvoidanceSet S F U ∈ Topology.topology S :=
    fun U hU ↦ hClosed.productSectionAvoidanceSet_open hS
      (hT.member_subset_space (hBasis.mem_topology (mem_nonemptyBasis.mp hU).1))
  let g := graphOfDefinable (nonemptyBasis B) (Topology.topology S)
    (productSectionAvoidanceSet S F) hgDef
  have hg : g ∈ Topology.topology S ^ nonemptyBasis B := graphOfDefinable_mem_function hgDef hgMap
  have hVal (U : V) (hU : U ∈ nonemptyBasis B) : g ‘ U = productSectionAvoidanceSet S F U :=
    value_graphOfDefinable hgDef hgMap hU
  refine ⟨range g, range_subset_of_mem_function hg,
    range_cardLE_omega_of_mem_function_of_cardLE_omega hg hBCount, fun D hD ↦ ?_, ?_⟩
  · obtain ⟨U, hUD⟩ := mem_range_iff.mp hD
    have hU := (mem_of_mem_functions hg hUD).1
    have hEq : D = productSectionAvoidanceSet S F U :=
      (value_eq_of_kpair_mem hg hUD).symm.trans (hVal U hU)
    exact hEq.symm ▸ hF.productSectionAvoidanceSet_dense hS hT
      (hBasis.mem_topology (mem_nonemptyBasis.mp hU).1) (mem_nonemptyBasis.mp hU).2
  · ext x
    constructor
    · intro hx
      obtain ⟨hxS, hSection⟩ := mem_sep_iff.mp hx
      refine mem_intersectionWithin.mpr ⟨hxS, fun D hD ↦ ?_⟩
      obtain ⟨U, hUD⟩ := mem_range_iff.mp hD
      have hU := (mem_of_mem_functions hg hUD).1
      have hxAvoid := (hClosed.productVerticalSection_nowhereDense_iff_avoidance
        hS hT hBasis hxS).mp hSection U hU
      have hEq : D = productSectionAvoidanceSet S F U :=
        (value_eq_of_kpair_mem hg hUD).symm.trans (hVal U hU)
      exact hEq.symm ▸ hxAvoid
    · intro hx
      obtain ⟨hxS, hxAll⟩ := mem_intersectionWithin.mp hx
      refine mem_sep_iff.mpr ⟨hxS,
        (hClosed.productVerticalSection_nowhereDense_iff_avoidance hS hT hBasis hxS).mpr
          fun U hU ↦ ?_⟩
      have hxG := hxAll _ (value_mem_range hg hU)
      rwa [hVal U hU] at hxG

theorem IsNowhereDense.exists_meager_exceptional_sections_of_closed {S T F B : V}
    (hF : IsNowhereDense (binaryProductSpace S T) F)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hClosed : IsClosed (binaryProductSpace S T) F)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V)) :
    ∃ E, IsMeager S E ∧ ∀ x ∈ Topology.space S, x ∉ E →
      IsNowhereDense T (productVerticalSection T F x) := by
  obtain ⟨H, hH, hHCount, hDense, hGood⟩ :=
    hF.exists_countable_dense_open_family_sections_of_closed hS hT hClosed hBasis hCount
  have hcDef : ℒₛₑₜ-function₁[V] (fun D ↦ Topology.space S \ D) := by zdef
  have hcMap : ∀ D ∈ H, Topology.space S \ D ∈ nowhereDenseSets S :=
    fun D hD ↦ mem_nowhereDenseSets.mpr ((hDense D hD).complement_nowhereDense_of_open hS (hH D hD))
  let c := graphOfDefinable H (nowhereDenseSets S) (fun D ↦ Topology.space S \ D) hcDef
  have hc : c ∈ nowhereDenseSets S ^ H := graphOfDefinable_mem_function hcDef hcMap
  have hVal (D : V) (hD : D ∈ H) : c ‘ D = Topology.space S \ D :=
    value_graphOfDefinable hcDef hcMap hD
  let E : V := ⋃ˢ range c
  have hE : IsMeager S E := by
    refine ⟨fun x hx ↦ ?_, range c, range_subset_of_mem_function hc,
      range_cardLE_omega_of_mem_function_of_cardLE_omega hc hHCount, subset_refl E⟩
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact (mem_nowhereDenseSets.mp (range_subset_of_mem_function hc D hD)).1 x hxD
  refine ⟨E, hE, fun x hx hxNot ↦ ?_⟩
  have hxGood : x ∈ intersectionWithin (Topology.space S) H := by
    refine mem_intersectionWithin.mpr ⟨hx, fun D hD ↦ ?_⟩
    by_contra hxD
    apply hxNot
    refine mem_sUnion_iff.mpr ⟨c ‘ D, value_mem_range hc hD, ?_⟩
    rw [hVal D hD]
    exact mem_sdiff_iff.mpr ⟨hx, hxD⟩
  have hxSection : x ∈ sep (Topology.space S)
      (fun z ↦ IsNowhereDense T (productVerticalSection T F z)) (by zdef) := hGood.symm ▸ hxGood
  exact (mem_sep_iff.mp hxSection).2

theorem IsNowhereDense.exists_meager_exceptional_sections {S T F B : V}
    (hF : IsNowhereDense (binaryProductSpace S T) F)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V)) :
    ∃ E, IsMeager S E ∧ ∀ x ∈ Topology.space S, x ∉ E →
      IsNowhereDense T (productVerticalSection T F x) := by
  have hP := binaryProductSpace_isTopologicalSpace hS hT
  obtain ⟨E, hE, hGood⟩ := (hF.closure hP).exists_meager_exceptional_sections_of_closed
    hS hT (closure_isClosed hP) hBasis hCount
  exact ⟨E, hE, fun x hx hxNot ↦
    (hGood x hx hxNot).mono (productVerticalSection_mono (subset_closure hP hF.1))⟩

/-- The open horizontal core of `O` at a vertical set `U`. -/
noncomputable def productOpenHorizontalCore (S O U : V) : V :=
  ⋃ˢ sep (Topology.topology S) (fun W ↦ W ×ˢ U ⊆ O) (by zdef)

@[simp] theorem mem_productOpenHorizontalCore {S O U x : V} :
    x ∈ productOpenHorizontalCore S O U ↔
      ∃ W ∈ Topology.topology S, W ×ˢ U ⊆ O ∧ x ∈ W := by
  simp only [productOpenHorizontalCore, mem_sUnion_iff, mem_sep_iff]
  exact ⟨fun ⟨W, hW, hx⟩ ↦ ⟨W, hW.1, hW.2, hx⟩, fun ⟨W, hW, hSub, hx⟩ ↦ ⟨W, ⟨hW, hSub⟩, hx⟩⟩

instance productOpenHorizontalCore.definable :
    ℒₛₑₜ-function₃[V] productOpenHorizontalCore := by
  have hd : ℒₛₑₜ-relation₄[V] (fun D S O U ↦
      ∀ x, x ∈ D ↔ ∃ W ∈ Topology.topology S, W ×ˢ U ⊆ O ∧ x ∈ W) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = productOpenHorizontalCore (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_productOpenHorizontalCore]

theorem productOpenHorizontalCore_open {S O U : V} (hS : IsTopologicalSpace S) :
    productOpenHorizontalCore S O U ∈ Topology.topology S :=
  hS.sUnion_mem sep_subset

theorem productOpenHorizontalCore_subset_space {S O U : V} (hS : IsTopologicalSpace S) :
    productOpenHorizontalCore S O U ⊆ Topology.space S :=
  hS.member_subset_space (productOpenHorizontalCore_open hS)

theorem productOpenHorizontalCore_prod_subset (S O U : V) :
    productOpenHorizontalCore S O U ×ˢ U ⊆ O := fun _ hp ↦ by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨W, _, hSub, hxW⟩ := mem_productOpenHorizontalCore.mp hx
  exact hSub _ (kpair_mem_iff.mpr ⟨hxW, hy⟩)

theorem exists_productOpenHorizontalCore_rectangle_family {S T B O : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hBasis : IsBasisFor T B) (hO : O ∈ Topology.topology (binaryProductSpace S T)) :
    ∃ f ∈ (℘ (Topology.space (binaryProductSpace S T))) ^ B,
      (∀ U ∈ B, f ‘ U = productOpenHorizontalCore S O U ×ˢ U) ∧
      ⋃ˢ range f = O := by
  have hfDef : ℒₛₑₜ-function₁[V] (fun U ↦ productOpenHorizontalCore S O U ×ˢ U) := by zdef
  have hfMap : ∀ U ∈ B, productOpenHorizontalCore S O U ×ˢ U ∈
      ℘ (Topology.space (binaryProductSpace S T)) := fun U hU ↦ by
    apply mem_power_iff.mpr
    rw [space_binaryProductSpace]
    exact prod_subset_prod_of_subset (productOpenHorizontalCore_subset_space hS)
      (hT.member_subset_space (hBasis.mem_topology hU))
  let f := graphOfDefinable B (℘ (Topology.space (binaryProductSpace S T)))
    (fun U ↦ productOpenHorizontalCore S O U ×ˢ U) hfDef
  have hf : f ∈ (℘ (Topology.space (binaryProductSpace S T))) ^ B :=
    graphOfDefinable_mem_function hfDef hfMap
  have hValue (U : V) (hU : U ∈ B) : f ‘ U = productOpenHorizontalCore S O U ×ˢ U :=
    value_graphOfDefinable hfDef hfMap hU
  refine ⟨f, hf, hValue, ?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨R, hR, hpR⟩ := mem_sUnion_iff.mp hp
    obtain ⟨U, hUR⟩ := mem_range_iff.mp hR
    have hU := (mem_of_mem_functions hf hUR).1
    have hpU : p ∈ f ‘ U := (value_eq_of_kpair_mem hf hUR).symm ▸ hpR
    rw [hValue U hU] at hpU
    exact productOpenHorizontalCore_prod_subset S O U p hpU
  · intro hp
    have hpSpace := (binaryProductSpace_isTopologicalSpace hS hT).member_subset_space hO p hp
    rw [space_binaryProductSpace] at hpSpace
    obtain ⟨x, _, y, _, rfl⟩ := mem_prod_iff.mp hpSpace
    obtain ⟨W, hW, Z, hZ, hxW, hyZ, hWZ⟩ := exists_open_rectangle_of_mem_binaryProductSpace hO hp
    obtain ⟨U, hUB, hyU, hUZ⟩ := hBasis.exists_subset_of_open hZ hyZ
    have hWU : W ×ˢ U ⊆ O := subset_trans (prod_subset_prod_of_subset (subset_refl W) hUZ) hWZ
    have hxCore : x ∈ productOpenHorizontalCore S O U :=
      mem_productOpenHorizontalCore.mpr ⟨W, hW, hWU, hxW⟩
    exact mem_sUnion_iff.mpr ⟨f ‘ U, value_mem_range hf hUB,
      (hValue U hUB).symm ▸ kpair_mem_iff.mpr ⟨hxCore, hyU⟩⟩

/-- A product-open set whose vertical sections are meager away from a meager exceptional set is
itself meager when the vertical factor has a countable basis. -/
theorem open_meager_of_sections_meager_off {S T B O E : V}
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V))
    (hO : O ∈ Topology.topology (binaryProductSpace S T)) (hE : IsMeager S E)
    (hOff : ∀ x ∈ Topology.space S, x ∉ E →
      IsMeager T (productVerticalSection T O x)) :
    IsMeager (binaryProductSpace S T) O := by
  obtain ⟨f, hf, hValue, hUnion⟩ :=
    exists_productOpenHorizontalCore_rectangle_family hS hT hBasis hO
  have hEach : ∀ R ∈ range f, IsMeager (binaryProductSpace S T) R := fun R hR ↦ by
    obtain ⟨U, hUR⟩ := mem_range_iff.mp hR
    have hUB := (mem_of_mem_functions hf hUR).1
    rw [← value_eq_of_kpair_mem hf hUR, hValue U hUB]
    have hUSpace := hT.member_subset_space (hBasis.mem_topology hUB)
    have hCoreSpace : productOpenHorizontalCore S O U ⊆ Topology.space S :=
      productOpenHorizontalCore_subset_space hS
    by_cases hUMeager : IsMeager T U
    · exact (hUMeager.space_prod hS hT).of_subset
        (prod_subset_prod_of_subset hCoreSpace (subset_refl U))
    · have hCoreE : productOpenHorizontalCore S O U ⊆ E := fun x hx ↦ by
        by_contra hxNotE
        apply hUMeager
        refine (hOff x (hCoreSpace x hx) hxNotE).of_subset fun y hy ↦ ?_
        exact mem_productVerticalSection.mpr ⟨hUSpace y hy,
          productOpenHorizontalCore_prod_subset S O U _ (kpair_mem_iff.mpr ⟨hx, hy⟩)⟩
      exact ((hE.of_subset hCoreE).prod_space hS hT).of_subset
        (prod_subset_prod_of_subset (subset_refl _) hUSpace)
  have hUnionMeager := isMeager_sUnion hCC
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hf hCount) hEach
  simpa only [hUnion] using hUnionMeager

/-- The first coordinates whose vertical sections are not meager. -/
noncomputable def nonmeagerProductSections (S T A : V) : V :=
  sep (Topology.space S) (fun x ↦ ¬ IsMeager T (productVerticalSection T A x)) (by zdef)

@[simp] theorem mem_nonmeagerProductSections {S T A x : V} :
    x ∈ nonmeagerProductSections S T A ↔
      x ∈ Topology.space S ∧ ¬ IsMeager T (productVerticalSection T A x) := mem_sep_iff

instance nonmeagerProductSections.definable :
    ℒₛₑₜ-function₃[V] nonmeagerProductSections := by
  have hd : ℒₛₑₜ-relation₄[V] (fun E S T A ↦ ∀ x,
      x ∈ E ↔ x ∈ Topology.space S ∧ ¬ IsMeager T (productVerticalSection T A x)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = nonmeagerProductSections (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_nonmeagerProductSections]

/-- A meager subset of a product has meager sections outside one meager exceptional set when the
second factor has a countable basis. -/
theorem IsMeager.exists_meager_exceptional_sections {S T A B : V}
    (hA : IsMeager (binaryProductSpace S T) A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hBasis : IsBasisFor T B)
    (hCount : B ≤# (ω : V)) :
    ∃ E, IsMeager S E ∧ ∀ x ∈ Topology.space S, x ∉ E →
      IsMeager T (productVerticalSection T A x) := by
  obtain ⟨_, H, hH, hHCount, hCover⟩ := hA
  have hBadCover (N : V) (hN : N ∈ H) : IsMeager S (nonmeagerProductSections S T N) := by
    obtain ⟨E, hE, hOff⟩ :=
      (mem_nowhereDenseSets.mp (hH N hN)).exists_meager_exceptional_sections hS hT hBasis hCount
    refine hE.of_subset fun x hx ↦ ?_
    obtain ⟨hxS, hNot⟩ := mem_nonmeagerProductSections.mp hx
    by_contra hxE
    exact hNot (hOff x hxS hxE).meager
  have hgDef : ℒₛₑₜ-function₁[V] (nonmeagerProductSections S T) := by zdef
  have hgMap : ∀ N ∈ H, nonmeagerProductSections S T N ∈ meagerSets S :=
    fun N hN ↦ mem_meagerSets.mpr (hBadCover N hN)
  let g := graphOfDefinable H (meagerSets S) (nonmeagerProductSections S T) hgDef
  have hg : g ∈ meagerSets S ^ H := graphOfDefinable_mem_function hgDef hgMap
  have hGValue (N : V) (hN : N ∈ H) : g ‘ N = nonmeagerProductSections S T N :=
    value_graphOfDefinable hgDef hgMap hN
  have hE : IsMeager S (⋃ˢ range g) := isMeager_sUnion hCC
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hg hHCount)
    fun E hE ↦ mem_meagerSets.mp (range_subset_of_mem_function hg E hE)
  refine ⟨⋃ˢ range g, hE, fun x hx hxE ↦ ?_⟩
  have hEach (N : V) (hN : N ∈ H) : IsMeager T (productVerticalSection T N x) := by
    by_contra hNot
    have hxG : x ∈ g ‘ N := (hGValue N hN).symm ▸ mem_nonmeagerProductSections.mpr ⟨hx, hNot⟩
    exact hxE (mem_sUnion_iff.mpr ⟨g ‘ N, value_mem_range hg hN, hxG⟩)
  have hfDef : ℒₛₑₜ-function₁[V] (fun N ↦ productVerticalSection T N x) := by zdef
  have hfMap : ∀ N ∈ H, productVerticalSection T N x ∈ meagerSets T :=
    fun N hN ↦ mem_meagerSets.mpr (hEach N hN)
  let f := graphOfDefinable H (meagerSets T) (fun N ↦ productVerticalSection T N x) hfDef
  have hf : f ∈ meagerSets T ^ H := graphOfDefinable_mem_function hfDef hfMap
  have hValue (N : V) (hN : N ∈ H) : f ‘ N = productVerticalSection T N x :=
    value_graphOfDefinable hfDef hfMap hN
  have hSectionsMeager : IsMeager T (⋃ˢ range f) := isMeager_sUnion hCC
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hf hHCount)
    fun N hN ↦ mem_meagerSets.mp (range_subset_of_mem_function hf N hN)
  refine hSectionsMeager.of_subset fun y hy ↦ ?_
  obtain ⟨hyT, hxy⟩ := mem_productVerticalSection.mp hy
  obtain ⟨N, hN, hxyN⟩ := mem_sUnion_iff.mp (hCover _ hxy)
  exact mem_sUnion_iff.mpr ⟨f ‘ N, value_mem_range hf hN,
    (hValue N hN).symm ▸ mem_productVerticalSection.mpr ⟨hyT, hxyN⟩⟩

theorem IsMeager.nonmeagerProductSections {S T A B : V}
    (hA : IsMeager (binaryProductSpace S T) A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hBasis : IsBasisFor T B)
    (hCount : B ≤# (ω : V)) : IsMeager S (nonmeagerProductSections S T A) := by
  obtain ⟨E, hE, hOff⟩ := hA.exists_meager_exceptional_sections hS hT hCC hBasis hCount
  refine hE.of_subset fun x hx ↦ ?_
  obtain ⟨hxS, hNot⟩ := mem_nonmeagerProductSections.mp hx
  by_contra hxE
  exact hNot (hOff x hxS hxE)

/-- Kuratowski–Ulam in its meager-section form, with a supplied countable basis for the second
factor. -/
theorem HasBaireProperty.meager_iff_nonmeager_sections_meager_of_basis
    {S T A B : V} (hA : HasBaireProperty (binaryProductSpace S T) A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hCC : HasCountableChoice V) (hBasis : IsBasisFor T B)
    (hCount : B ≤# (ω : V)) :
    IsMeager (binaryProductSpace S T) A ↔
      IsMeager S (nonmeagerProductSections S T A) := by
  constructor
  · exact fun hMeager ↦ hMeager.nonmeagerProductSections hS hT hCC hBasis hCount
  · intro hBad
    obtain ⟨O, hO, hError⟩ := hA.2
    have hBadError := hError.nonmeagerProductSections hS hT hCC hBasis hCount
    have hExceptional := hBad.union hBadError
    have hOpenMeager : IsMeager (binaryProductSpace S T) O := by
      refine open_meager_of_sections_meager_off hS hT hCC hBasis hCount hO hExceptional
        fun x hx hxE ↦ ?_
      have hNotA : x ∉ nonmeagerProductSections S T A :=
        fun h ↦ hxE (mem_union_iff.mpr (Or.inl h))
      have hNotError : x ∉ nonmeagerProductSections S T (setSymmetricDifference A O) :=
        fun h ↦ hxE (mem_union_iff.mpr (Or.inr h))
      have hSectionA : IsMeager T (productVerticalSection T A x) := by
        by_contra hNot
        exact hNotA (mem_nonmeagerProductSections.mpr ⟨hx, hNot⟩)
      have hSectionError :
          IsMeager T (productVerticalSection T (setSymmetricDifference A O) x) := by
        by_contra hNot
        exact hNotError (mem_nonmeagerProductSections.mpr ⟨hx, hNot⟩)
      refine (hSectionA.union hSectionError).of_subset fun y hy ↦ ?_
      obtain ⟨hyT, hxyO⟩ := mem_productVerticalSection.mp hy
      by_cases hxyA : ⟨x, y⟩ₖ ∈ A
      · exact mem_union_iff.mpr (Or.inl (mem_productVerticalSection.mpr ⟨hyT, hxyA⟩))
      · exact mem_union_iff.mpr (Or.inr (mem_productVerticalSection.mpr
          ⟨hyT, mem_setSymmetricDifference.mpr (Or.inr ⟨hxyO, hxyA⟩)⟩))
    refine (hOpenMeager.union hError).of_subset fun p hpA ↦ ?_
    by_cases hpO : p ∈ O
    · exact mem_union_iff.mpr (Or.inl hpO)
    · exact mem_union_iff.mpr (Or.inr (mem_setSymmetricDifference.mpr (Or.inl ⟨hpA, hpO⟩)))

/-- Kuratowski–Ulam theorem: a Baire-property subset of a product is meager iff the first
coordinates with nonmeager vertical sections form a meager set, provided the second factor is
second-countable. -/
theorem HasBaireProperty.meager_iff_nonmeager_sections_meager
    {S T A : V} (hA : HasBaireProperty (binaryProductSpace S T) A)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hSecond : IsSecondCountable T) (hCC : HasCountableChoice V) :
    IsMeager (binaryProductSpace S T) A ↔
      IsMeager S (nonmeagerProductSections S T A) := by
  obtain ⟨B, hCount, hBasis⟩ := hSecond
  exact hA.meager_iff_nonmeager_sections_meager_of_basis hS hT hCC hBasis hCount

end FFL.FirstOrder.SetTheory
