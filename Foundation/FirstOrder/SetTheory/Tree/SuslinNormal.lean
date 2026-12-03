module

public import Foundation.FirstOrder.SetTheory.Club.Normal
public import Foundation.FirstOrder.SetTheory.Tree.Aronszajn
public import Foundation.FirstOrder.SetTheory.Tree.Cut

/-!
# Normal Suslin Trees, Level Thinning, and Rational Successor Orders

This file develops the normality theory of Suslin trees in `ZFC`:
- branch cones in Suslin trees (`IsSetTree.branchCones_disjoint_iff`,
  `IsSuslinTree.countable_disjoint_branchCone_indices`,
  `IsSuslinTree.exists_branchCone_avoiding_countable`);
- eventual and uniform infinite branching above levels (`treeLevelAbove`,
  `IsSuslinTree.eventually_infinite_levelAbove`, `IsSuslinTree.uniform_infinite_levelAbove`);
- extendible branch continuation (`IsSuslinTree.exists_strict_extension`,
  `IsMaximalChainOn.exists_higher_in_branch`);
- normal level-thinning sequences with infinite gaps (`HasInfiniteTreeLevelGaps`,
  `IsSuslinTree.exists_infinite_splitting_sequence`);
- level selection (`treeSelectedLevels`), height reindexing (`IsSetTree.selected_nodeHeight`),
  preservation of Suslinity, level extensions, unique root, infinite immediate splitting, and
  limit separation (`IsSuslinTree.exists_normal`, `exists_normal_suslinTree_iff`);
- sibling structure and rational orderings of immediate-successor sets
  (`IsNormalTree.exists_sibling_branch_divergence`, `IsSetTree.immediate_parent_unique`,
  `HasRationalSuccessorLabels`, `treeSuccessorOrder`).

## References
- [Jec03], Chapter 9 (Combinatorial Set Theory: Suslin's Problem and Normal Suslin Trees).
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

attribute [local aesop 5 (rule_sets := [Definability]) safe] Language.DefinableFunction₄.comp

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Branch cones and nonseparability obstruction -/

theorem IsSetTree.branchCones_disjoint_iff {R T x y : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hx : x ∈ T) (hy : y ∈ T) :
    treeBranchCone R T x ∩ treeBranchCone R T y = ∅ ↔
      ⟨x, y⟩ₖ ∉ R ∧ ⟨y, x⟩ₖ ∉ R := by
  constructor
  · intro he
    constructor
    · intro hxy
      obtain ⟨B, hB⟩ := h.branchCone_nonempty hAC hy
      have hxB := h.branchCone_antitone hx hxy B hB
      exact not_mem_empty (he ▸ mem_inter_iff.mpr ⟨hxB, hB⟩)
    · intro hyx
      obtain ⟨B, hB⟩ := h.branchCone_nonempty hAC hx
      have hyB := h.branchCone_antitone hy hyx B hB
      exact not_mem_empty (he ▸ mem_inter_iff.mpr ⟨hB, hyB⟩)
  · rintro ⟨hxy, hyx⟩
    exact treeBranchCones_disjoint_of_incomparable hxy hyx

theorem IsSuslinTree.countable_disjoint_branchCone_indices {R T A : V}
    (h : IsSuslinTree R T) (hAC : HasChoice V) (hA : A ⊆ T)
    (hDisj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      treeBranchCone R T x ∩ treeBranchCone R T y = ∅) : A ≤# (ω : V) := by
  apply h.antichain_countable
  refine ⟨hA, fun x hx y hy hne ↦ ?_⟩
  exact (h.1.branchCones_disjoint_iff hAC (hA _ hx) (hA _ hy)).mp (hDisj x hx y hy hne)

/-- Countably many countable branches use only countably many nodes. -/
theorem IsSuslinTree.countable_branch_union {R T D : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hD : D ⊆ treeBranches R T) (hc : D ≤# (ω : V)) :
    ⋃ˢ D ≤# (ω : V) :=
  hAC.sUnion_cardLE_of_bound isCardinal_ω (subset_refl _) hc
    fun _B hB ↦ h.chain_countable (mem_treeBranches.mp (hD _ hB)).1

/-- A node above the heights of a countable family of branches gives a nonempty branch cone
avoiding the entire family. -/
theorem IsSuslinTree.exists_branchCone_avoiding_countable {R T D : V}
    (h : IsSuslinTree R T) (hAC : HasChoice V)
    (hD : D ⊆ treeBranches R T) (hc : D ≤# (ω : V)) :
    ∃ x ∈ T, IsNonempty (treeBranchCone R T x) ∧ treeBranchCone R T x ∩ D = ∅ := by
  have hUT : ⋃ˢ D ⊆ T := by
    intro x hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
    exact (mem_treeBranches.mp (hD _ hB)).1.1 x hxB
  obtain ⟨β, hβ, hCount, hBound⟩ := h.countable_height_bound hAC hUT
    (h.countable_branch_union hAC hD hc)
  have : IsOrdinal β := hβ
  have hs : succ β ∈ hartogs (ω : V) :=
    mem_hartogs_of_isOrdinal (IsOrdinal.succ (α := β)) (hAC.succ_countable hCount)
  have hsH : succ β ∈ treeHeightSpectrum R T := h.heightSpectrum_eq_hartogs.symm ▸ hs
  obtain ⟨x, hx, hxHeight⟩ := mem_treeHeightSpectrum.mp hsH
  have hxU : x ∉ ⋃ˢ D := by
    intro hxD
    have hb := hBound x hxD
    rw [← hxHeight] at hb
    exact mem_irrefl β (hb β (mem_succ_iff.mpr (Or.inl rfl)))
  refine ⟨x, hx, h.1.branchCone_nonempty hAC hx, ?_⟩
  ext B
  constructor
  · intro hB
    have hh := mem_inter_iff.mp hB
    exact (hxU (mem_sUnion_iff.mpr ⟨B, hh.2, (mem_treeBranchCone.mp hh.1).2⟩)).elim
  · intro hB
    exact (not_mem_empty hB).elim

/-! ### Branching levels and extendible branch continuation -/

/-- The nodes of a specified level above a given node, in the reflexive order. -/
noncomputable def treeLevelAbove (R T x α : V) : V := treeUpperCone R T x ∩ treeLevel R T α

instance treeLevelAbove.definable : ℒₛₑₜ-function₄[V] treeLevelAbove := by
  unfold treeLevelAbove
  zdef

@[simp] lemma mem_treeLevelAbove {R T x α y : V} :
    y ∈ treeLevelAbove R T x α ↔ y ∈ T ∧ ⟨x, y⟩ₖ ∈ R ∧ treeNodeHeight R T y = α := by
  simp only [treeLevelAbove, mem_inter_iff, mem_treeUpperCone, mem_treeLevel]
  tauto

/-- Distinct members of an antichain remain distinct after extension to one level. -/
theorem IsSetTree.antichain_cardLE_levelAbove {R T x A β : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T) (hx : x ∈ T)
    (hA : IsTreeAntichain R T A) (hAbove : A ⊆ treeUpperCone R T x)
    (hβ : β ∈ treeHeightSpectrum R T) (hlt : ∀ a ∈ A, treeNodeHeight R T a ∈ β) :
    A ≤# treeLevelAbove R T x β := by
  obtain ⟨f, hf, hs⟩ := hAC.select_definable_relation A (treeLevelAbove R T x β)
    (fun a y ↦ a ∈ treePredecessors R T y) (by zdef) fun a ha ↦ by
      obtain ⟨y, hy, hay⟩ := hext a (hA.1 _ ha) β hβ (hlt a ha)
      have hy' := mem_treeLevel.mp hy
      have hxa := (mem_treeUpperCone.mp (hAbove _ ha)).2
      exact ⟨y, mem_treeLevelAbove.mpr ⟨hy'.1,
        h.1.2.2.2 x hx a (hA.1 _ ha) y hy'.1 hxa (mem_treePredecessors.mp hay).2.1, hy'.2⟩, hay⟩
  refine ⟨f, hf, ?_⟩
  intro a b y hay hby
  have ha := (mem_of_mem_functions hf hay).1
  have hb := (mem_of_mem_functions hf hby).1
  have hy := (mem_treeLevelAbove.mp (mem_of_mem_functions hf hay).2).1
  have haP := hs a ha
  have hbP := hs b hb
  rw [value_eq_of_kpair_mem hf hay] at haP
  rw [value_eq_of_kpair_mem hf hby] at hbP
  by_contra hne
  have hn := hA.2 a ha b hb hne
  exact ((h.predecessors_chain hy).2 a haP b hbP).elim hn.1 hn.2

/-- Every node eventually has infinitely many extensions on every sufficiently high level. -/
theorem IsSuslinTree.eventually_infinite_levelAbove {R T x : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T) (hx : x ∈ T) :
    ∃ β ∈ hartogs (ω : V), treeNodeHeight R T x ∈ β ∧
      ∀ γ ∈ hartogs (ω : V), β ⊆ γ → (ω : V) ≤# treeLevelAbove R T x γ := by
  obtain ⟨A, hA, hSize, hAnti⟩ := h.exists_omega_antichain hAC
    (fun _ hy ↦ (mem_treeUpperCone.mp hy).1)
    (h.upperCone_uncountable_of_levelExtensions hAC hext hx)
  have hAx : insert x A ⊆ T := fun _ hy ↦
    (mem_insert.mp hy).elim (fun he ↦ he.symm ▸ hx) (hAnti.1 _)
  have hCount : insert x A ≤# (ω : V) := hAC.union_cardLE_of_bound isCardinal_ω
    (subset_refl _) ((IsFinite.singleton x).cardLE_of_omega_subset (subset_refl _)) hSize.le
  obtain ⟨δ, hδ, hδc, hBound⟩ := h.countable_height_bound hAC hAx hCount
  have : IsOrdinal δ := hδ
  have hβκ := mem_hartogs_of_isOrdinal (IsOrdinal.succ (α := δ)) (hAC.succ_countable hδc)
  have hBelow (a : V) (ha : a ∈ insert x A) : treeNodeHeight R T a ∈ succ δ := by
    have : IsOrdinal (treeNodeHeight R T a) := (h.1.nodeHeight_spec (hAx _ ha)).1
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (hBound a ha))
  refine ⟨succ δ, hβκ, hBelow x (by simp), fun γ hγκ hβγ ↦ ?_⟩
  have hSpec : γ ∈ treeHeightSpectrum R T := h.heightSpectrum_eq_hartogs.symm ▸ hγκ
  exact hSize.ge.trans (h.1.antichain_cardLE_levelAbove hAC hext hx hAnti hA hSpec
    fun a ha ↦ hβγ _ (hBelow a (mem_insert.mpr (Or.inr ha))))

/-- A countable level has one common bound for infinite branching at all its nodes. -/
theorem IsSuslinTree.uniform_infinite_levelAbove {R T α : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T) (hα : α ∈ hartogs (ω : V)) :
    ∃ β ∈ hartogs (ω : V), α ∈ β ∧ ∀ x ∈ treeLevel R T α,
      ∀ γ ∈ hartogs (ω : V), β ⊆ γ → (ω : V) ≤# treeLevelAbove R T x γ := by
  let κ := hartogs (ω : V)
  obtain ⟨q, hq, hs⟩ := hAC.select_definable_relation (treeLevel R T α) κ
    (fun x β ↦ treeNodeHeight R T x ∈ β ∧ ∀ γ ∈ κ, β ⊆ γ →
      (ω : V) ≤# treeLevelAbove R T x γ) (by zdef)
    fun x hx ↦ h.eventually_infinite_levelAbove hAC hext (mem_treeLevel.mp hx).1
  have hRange : range q ≤# (ω : V) := (hAC.range_cardLE hq).trans (h.countable_levels α)
  have hEach (β : V) (hβ : β ∈ range q) : β ∈ κ := range_subset_of_mem_function hq β hβ
  let δ := ⋃ˢ range q
  have hδ : IsOrdinal δ := IsOrdinal.sUnion fun β hβ ↦ (hartogs_isOrdinal _).of_mem (hEach β hβ)
  have hδc : δ ≤# (ω : V) := hAC.sUnion_cardLE_of_bound isCardinal_ω (subset_refl _)
    hRange fun β hβ ↦ cardLE_of_mem_hartogs (hEach β hβ)
  let ε := δ ∪ α
  have hε : IsOrdinal ε := by
    have : IsOrdinal δ := hδ
    have : IsOrdinal α := (hartogs_isOrdinal _).of_mem hα
    rcases IsOrdinal.subset_or_supset δ α with hh | hh
    · have he : δ ∪ α = α := union_eq_iff_left.mpr hh
      simpa only [ε, he] using (inferInstance : IsOrdinal α)
    · have he : δ ∪ α = δ := union_eq_iff_right.mpr hh
      simpa only [ε, he] using (inferInstance : IsOrdinal δ)
  have hεc : ε ≤# (ω : V) := hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
    hδc (cardLE_of_mem_hartogs hα)
  have : IsOrdinal ε := hε
  have hβκ := mem_hartogs_of_isOrdinal (IsOrdinal.succ (α := ε)) (hAC.succ_countable hεc)
  have hαβ : α ∈ succ ε := by
    have : IsOrdinal α := (hartogs_isOrdinal _).of_mem hα
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_union_right δ α))
  refine ⟨succ ε, hβκ, hαβ, fun x hx γ hγκ hβγ ↦ ?_⟩
  apply (hs x hx).2 γ hγκ
  apply subset_trans (subset_sUnion_of_mem (value_mem_range hq hx))
  apply subset_trans (subset_union_left δ α)
  exact subset_trans (fun _ hz ↦ mem_succ_iff.mpr (Or.inr hz)) hβγ

theorem IsSuslinTree.exists_strict_extension {R T x : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T) (hx : x ∈ T) :
    ∃ y ∈ T, x ∈ treePredecessors R T y := by
  let α := treeNodeHeight R T x
  have : IsOrdinal α := (h.1.nodeHeight_spec hx).1
  have hs : succ α ∈ hartogs (ω : V) := mem_hartogs_of_isOrdinal
    (IsOrdinal.succ (α := α)) (hAC.succ_countable (h.nodeHeight_countable hx))
  obtain ⟨y, hy, hxy⟩ := hext x hx (succ α) (h.heightSpectrum_eq_hartogs.symm ▸ hs)
    (mem_succ_iff.mpr (Or.inl rfl))
  exact ⟨y, (mem_treeLevel.mp hy).1, hxy⟩

/-- In an extendible Suslin tree a maximal branch has no last node. -/
theorem IsMaximalChainOn.exists_higher_in_branch {R T B x : V}
    (hB : IsMaximalChainOn R T B) (hT : IsSuslinTree R T) (hAC : HasChoice V)
    (hext : HasTreeLevelExtensions R T) (hx : x ∈ B) :
    ∃ y ∈ B, x ∈ treePredecessors R T y := by
  by_contra hn
  have hBelow : ∀ y ∈ B, ⟨y, x⟩ₖ ∈ R := by
    intro y hy
    rcases hB.1.2 x hx y hy with hxy | hyx
    · by_cases he : x = y
      · simpa only [he] using hxy
      · exact (hn ⟨y, hy, mem_treePredecessors.mpr ⟨hB.1.1 _ hx, hxy, he⟩⟩).elim
    · exact hyx
  obtain ⟨z, hz, hxz⟩ := hT.exists_strict_extension hAC hext (hB.1.1 _ hx)
  have hzB : z ∈ B := hB.mem_of_comparable hT.1.1 hz fun y hy ↦
    Or.inr (hT.1.1.2.2.2 y (hB.1.1 _ hy) x (hB.1.1 _ hx) z hz
      (hBelow y hy) (mem_treePredecessors.mp hxz).2.1)
  exact hn ⟨z, hzB, hxz⟩

/-! ### Normal splitting sequences and level selection -/

/-- A level-selection function leaves infinitely many extensions between any two selected levels. -/
def HasInfiniteTreeLevelGaps (R T f κ : V) : Prop :=
  ∀ i ∈ κ, ∀ j ∈ κ, i ∈ j → ∀ x ∈ treeLevel R T (f ‘ i),
    (ω : V) ≤# treeLevelAbove R T x (f ‘ j)

instance HasInfiniteTreeLevelGaps.definable : ℒₛₑₜ-relation₄[V] HasInfiniteTreeLevelGaps := by
  unfold HasInfiniteTreeLevelGaps
  zdef

/-- A normal cofinal choice of levels, starting at zero, with infinite gaps. -/
theorem IsSuslinTree.exists_infinite_splitting_sequence {R T : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T) :
    ∃ f : V, IsNormalOnCardinal f (hartogs (ω : V)) ∧ f ‘ (∅ : V) = ∅ ∧
      HasInfiniteTreeLevelGaps R T f (hartogs (ω : V)) := by
  let κ := hartogs (ω : V)
  have hκ : IsCardinal κ := hartogs_isCardinal _
  have hω : (ω : V) ∈ κ := self_mem_hartogs_of_isOrdinal isCardinal_ω.1
  have hr : IsRegular κ := hAC.hartogs_isRegular isCardinal_ω (subset_refl _)
  obtain ⟨b, hb, hs⟩ := hAC.select_definable_relation κ κ
    (fun α β ↦ α ∈ β ∧ ∀ x ∈ treeLevel R T α, ∀ γ ∈ κ,
      β ⊆ γ → (ω : V) ≤# treeLevelAbove R T x γ) (by zdef)
    fun α hα ↦ h.uniform_infinite_levelAbove hAC hext hα
  have hClub := ordinalFunctionClosurePoints_club hAC hκ hr hω hb
  obtain ⟨f, hn, hi⟩ := hClub.exists_normal_enumeration hκ hr (hκ.1.transitive _ hω)
  have hStrict := hn.2.2.2.1
  have hval (i : V) (hi : i ∈ κ) : f ‘ i ∈ κ :=
    range_subset_of_mem_function hStrict.1 _ (value_mem_range hStrict.1 hi)
  have h0κ : (∅ : V) ∈ κ := hκ.1.transitive _ hω _ zero_mem_ω
  have h0C : (∅ : V) ∈ ordinalFunctionClosurePoints b κ :=
    mem_ordinalFunctionClosurePoints.mpr ⟨h0κ, by simp⟩
  have h0R : (∅ : V) ∈ range f := hi.range_eq.symm ▸ h0C
  obtain ⟨i, hi0⟩ := mem_range_iff.mp h0R
  have hiκ := (mem_of_mem_functions hi.mem_function hi0).1
  have hiv := value_eq_of_kpair_mem hi.mem_function hi0
  have hiSub := hStrict.index_subset_value hκ.1 hκ.1 hiκ
  rw [hiv] at hiSub
  have hiEq : i = ∅ := subset_empty_iff_eq_empty.mp hiSub
  have hf0 : f ‘ (∅ : V) = ∅ := hiEq ▸ hiv
  refine ⟨f, hn, hf0, fun i hiκ j hjκ hij x hx ↦ ?_⟩
  have hfi := hval i hiκ
  have hfj := hval j hjκ
  have hjC : f ‘ j ∈ ordinalFunctionClosurePoints b κ :=
    hi.range_eq ▸ value_mem_range hi.mem_function hjκ
  have hBound : b ‘ (f ‘ i) ∈ f ‘ j :=
    (mem_ordinalFunctionClosurePoints.mp hjC).2 _ (hStrict.2 i hiκ j hjκ hij)
  exact (hs _ hfi).2 x hx _ hfj ((hκ.1.of_mem hfj).transitive _ hBound)

theorem IsStrictIncreasingFunction.value_mem_iff {f κ L i j : V}
    (hf : IsStrictIncreasingFunction f κ L) (hκ : IsOrdinal κ) (hi : i ∈ κ) (hj : j ∈ κ) :
    f ‘ i ∈ f ‘ j ↔ i ∈ j := by
  constructor
  · intro hh
    have : IsOrdinal i := hκ.of_mem hi
    have : IsOrdinal j := hκ.of_mem hj
    rcases IsOrdinal.mem_trichotomy i j with hm | he | hm
    · exact hm
    · exact (mem_irrefl _ (he ▸ hh)).elim
    · exact (mem_asymm hh (hf.2 j hj i hi hm)).elim
  · exact hf.2 i hi j hj

theorem IsStrictIncreasingFunction.value_injective {f κ L i j : V}
    (hf : IsStrictIncreasingFunction f κ L) (hκ : IsOrdinal κ) (hi : i ∈ κ) (hj : j ∈ κ)
    (he : f ‘ i = f ‘ j) : i = j := by
  have : IsOrdinal i := hκ.of_mem hi
  have : IsOrdinal j := hκ.of_mem hj
  rcases IsOrdinal.mem_trichotomy i j with hm | heq | hm
  · exact (mem_irrefl _ (he ▸ hf.2 i hi j hj hm)).elim
  · exact heq
  · exact (mem_irrefl _ (he ▸ hf.2 j hj i hi hm)).elim

/-- The subtree consisting of nodes whose heights lie in `range f`. -/
noncomputable def treeSelectedLevels (R T f : V) : V :=
  sep T (fun x ↦ treeNodeHeight R T x ∈ range f) (by zdef)

@[simp] lemma mem_treeSelectedLevels {R T f x : V} :
    x ∈ treeSelectedLevels R T f ↔ x ∈ T ∧ treeNodeHeight R T x ∈ range f := mem_sep_iff

instance treeSelectedLevels.definable : ℒₛₑₜ-function₃[V] treeSelectedLevels := by
  have hd : ℒₛₑₜ-relation₄[V] (fun S R T f ↦ ∀ x,
    x ∈ S ↔ x ∈ T ∧ treeNodeHeight R T x ∈ range f) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = treeSelectedLevels (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_treeSelectedLevels]

lemma treeSelectedLevels_subset (R T f : V) : treeSelectedLevels R T f ⊆ T := sep_subset

lemma mem_treeSelectedLevels_of_height {R T f κ L x i : V} (hf : f ∈ L ^ κ)
    (hx : x ∈ T) (hi : i ∈ κ) (he : treeNodeHeight R T x = f ‘ i) :
    x ∈ treeSelectedLevels R T f :=
  mem_treeSelectedLevels.mpr ⟨hx, he.symm ▸ value_mem_range hf hi⟩

lemma selected_node_index {R T f κ L x : V} (hf : f ∈ L ^ κ)
    (hx : x ∈ treeSelectedLevels R T f) : ∃ i ∈ κ, treeNodeHeight R T x = f ‘ i := by
  obtain ⟨i, hix⟩ := mem_range_iff.mp (mem_treeSelectedLevels.mp hx).2
  exact ⟨i, (mem_of_mem_functions hf hix).1, (value_eq_of_kpair_mem hf hix).symm⟩

/-- Selecting increasing levels reindexes the height of a retained node. -/
theorem IsSetTree.selected_nodeHeight {R T f κ L x i : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hκ : IsOrdinal κ) (hf : IsStrictIncreasingFunction f κ L)
    (hx : x ∈ T) (hi : i ∈ κ) (he : treeNodeHeight R T x = f ‘ i) :
    treeNodeHeight (treeRestrictedOrder R (treeSelectedLevels R T f))
      (treeSelectedLevels R T f) x = i := by
  let S := treeSelectedLevels R T f
  let Q := treeRestrictedOrder R S
  have hs : S ⊆ T := treeSelectedLevels_subset R T f
  have hxS : x ∈ S := mem_treeSelectedLevels_of_height hf.1 hx hi he
  have hTree := h.restriction hs
  let P := treePredecessors Q S x
  have hPE : P = treePredecessors R T x ∩ S := treePredecessors_restriction (R := R) hs hxS
  obtain ⟨q, hq, hqSpec⟩ := hAC.select_definable_relation i P
    (fun j y ↦ treeNodeHeight R T y = f ‘ j) (by zdef) fun j hj ↦ by
      have hjκ := hκ.transitive _ hi _ hj
      have hh : f ‘ j ∈ treeNodeHeight R T x := he.symm ▸ hf.2 j hjκ i hi hj
      obtain ⟨y, ⟨hy, hyh⟩, _⟩ := h.existsUnique_predecessor_at_height hx hh
      have hyS := mem_treeSelectedLevels_of_height hf.1 (mem_treePredecessors.mp hy).1 hjκ hyh
      exact ⟨y, hPE.symm ▸ mem_inter_iff.mpr ⟨hy, hyS⟩, hyh⟩
  have hqP (j : V) (hj : j ∈ i) : q ‘ j ∈ P :=
    range_subset_of_mem_function hq _ (value_mem_range hq hj)
  have hOldP (j : V) (hj : j ∈ i) : q ‘ j ∈ treePredecessors R T x := by
    have hh := hqP j hj
    rw [hPE] at hh
    exact (mem_inter_iff.mp hh).1
  have hIso : IsOrderIso (memRelOn i) i (treePredecessorOrder Q S x) P q := by
    refine ⟨hq, ?_, ?_, ?_⟩
    · intro j k y hjy hky
      have hj := (mem_of_mem_functions hq hjy).1
      have hk := (mem_of_mem_functions hq hky).1
      have hjh := hqSpec j hj
      have hkh := hqSpec k hk
      rw [value_eq_of_kpair_mem hq hjy] at hjh
      rw [value_eq_of_kpair_mem hq hky] at hkh
      exact hf.value_injective hκ (hκ.transitive _ hi _ hj) (hκ.transitive _ hi _ hk)
        (hjh.symm.trans hkh)
    · apply subset_antisymm (range_subset_of_mem_function hq)
      intro y hy
      have hy' := hy
      rw [hPE] at hy'
      have hyP := (mem_inter_iff.mp hy').1
      have hyS := (mem_inter_iff.mp hy').2
      obtain ⟨j, hj, hjh⟩ := selected_node_index hf.1 hyS
      have hLt := h.nodeHeight_mem hx hyP
      rw [hjh, he] at hLt
      have hji := (hf.value_mem_iff hκ hj hi).mp hLt
      obtain ⟨z, hz, hjz⟩ := exists_of_mem_function hq j hji
      have hzh := hqSpec j hji
      rw [value_eq_of_kpair_mem hq hjz] at hzh
      have hzP := hz
      rw [hPE] at hzP
      have hh : f ‘ j ∈ treeNodeHeight R T x := hjh ▸ h.nodeHeight_mem hx hyP
      have hu := h.existsUnique_predecessor_at_height hx hh
      have hzy : z = y := hu.unique ⟨(mem_inter_iff.mp hzP).1, hzh⟩ ⟨hyP, hjh⟩
      exact mem_range_iff.mpr ⟨j, hzy ▸ hjz⟩
    · intro j hj k hk
      have hjκ := hκ.transitive _ hi _ hj
      have hkκ := hκ.transitive _ hi _ hk
      constructor
      · intro hjk
        have hjk' := (kpair_mem_memRelOn_iff.mp hjk).2.2
        have hh : treeNodeHeight R T (q ‘ j) ∈ treeNodeHeight R T (q ‘ k) := by
          rw [hqSpec j hj, hqSpec k hk]
          exact hf.2 j hjκ k hkκ hjk'
        have hp := h.predecessor_of_height_mem_on_chain (h.predecessors_chain hx)
          (hOldP j hj) (hOldP k hk) hh
        have hp' := mem_treePredecessors.mp hp
        have hjS := (mem_treePredecessors.mp (hqP j hj)).1
        have hkS := (mem_treePredecessors.mp (hqP k hk)).1
        exact kpair_mem_treePredecessorOrder.mpr ⟨hqP j hj, hqP k hk,
          kpair_mem_treeRestrictedOrder.mpr ⟨hp'.2.1, hjS, hkS⟩, hp'.2.2⟩
      · intro hr
        have hr' := kpair_mem_treePredecessorOrder.mp hr
        have hp : q ‘ j ∈ treePredecessors R T (q ‘ k) := mem_treePredecessors.mpr
          ⟨(mem_treePredecessors.mp (hOldP j hj)).1,
            (kpair_mem_treeRestrictedOrder.mp hr'.2.2.1).1, hr'.2.2.2⟩
        have hh := h.nodeHeight_mem (mem_treePredecessors.mp (hOldP k hk)).1 hp
        rw [hqSpec j hj, hqSpec k hk] at hh
        exact kpair_mem_memRelOn_iff.mpr ⟨hj, hk, (hf.value_mem_iff hκ hjκ hkκ).mp hh⟩
  have hw := hTree.2 x hxS
  have heq := (wellOrderTypeVal_eq_iff_isOrderIso hw).mpr ⟨hκ.of_mem hi, q, hIso⟩
  change wellOrderTypeValTotal (treePredecessorOrder Q S x) P = i
  rw [wellOrderTypeValTotal_of_wellOrderOn hw]
  exact heq.symm

theorem IsSetTree.nodeHeight_zero_iff {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    treeNodeHeight R T x = ∅ ↔ treePredecessors R T x = ∅ := by
  obtain ⟨_, f, hf⟩ := h.nodeHeight_spec hx
  constructor
  · intro he
    apply subset_empty_iff_eq_empty.mp
    intro y hy
    have hyR : y ∈ range f := hf.range_eq.symm ▸ hy
    obtain ⟨i, hiy⟩ := mem_range_iff.mp hyR
    have hi := (mem_of_mem_functions hf.mem_function hiy).1
    rw [he] at hi
    exact (not_mem_empty hi).elim
  · intro he
    apply subset_empty_iff_eq_empty.mp
    intro i hi
    have hy := range_subset_of_mem_function hf.mem_function _ (value_mem_range hf.mem_function hi)
    rw [he] at hy
    exact (not_mem_empty hy).elim

theorem omegaOne_isLimit : IsLimitOrdinal (hartogs (ω : V)) := by
  have hc := hartogs_isCardinal (ω : V)
  exact isLimitOrdinal_of_isCardinal_of_ω_subset hc
    (hc.1.transitive _ (self_mem_hartogs_of_isOrdinal isCardinal_ω.1))

theorem IsSuslinTree.selected_isSuslinTree {R T f : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V)
    (hf : IsStrictIncreasingFunction f (hartogs (ω : V)) (hartogs (ω : V))) :
    IsSuslinTree (treeRestrictedOrder R (treeSelectedLevels R T f))
      (treeSelectedLevels R T f) := by
  let κ := hartogs (ω : V)
  have hκ := hartogs_isOrdinal (ω : V)
  have hs := treeSelectedLevels_subset R T f
  apply h.restriction_of_heightSup hs
  apply subset_antisymm
  · intro α hα
    obtain ⟨β, hβ, hαβ⟩ := mem_sUnion_iff.mp hα
    obtain ⟨x, hx, rfl⟩ := mem_treeHeightSpectrum.mp hβ
    obtain ⟨i, hi, he⟩ := selected_node_index hf.1 hx
    rw [h.1.selected_nodeHeight hAC hκ hf (hs _ hx) hi he] at hαβ
    exact hκ.transitive _ hi _ hαβ
  · intro α hα
    have hi : succ α ∈ κ := omegaOne_isLimit.succ_mem hα
    have hfi := range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hi)
    have hSpec : f ‘ (succ α) ∈ treeHeightSpectrum R T := h.heightSpectrum_eq_hartogs.symm ▸ hfi
    obtain ⟨x, hx, he⟩ := mem_treeHeightSpectrum.mp hSpec
    have hxS := mem_treeSelectedLevels_of_height hf.1 hx hi he.symm
    have hxH := h.1.selected_nodeHeight hAC hκ hf hx hi he.symm
    exact mem_sUnion_iff.mpr ⟨_, mem_treeHeightSpectrum.mpr ⟨x, hxS, rfl⟩,
      hxH.symm ▸ mem_succ_self α⟩

theorem IsSuslinTree.selected_levelExtensions {R T f : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T)
    (hf : IsStrictIncreasingFunction f (hartogs (ω : V)) (hartogs (ω : V))) :
    HasTreeLevelExtensions (treeRestrictedOrder R (treeSelectedLevels R T f))
      (treeSelectedLevels R T f) := by
  have hκ := hartogs_isOrdinal (ω : V)
  have hNew := h.selected_isSuslinTree hAC hf
  have hs := treeSelectedLevels_subset R T f
  intro x hx α hα hlt
  have hακ : α ∈ hartogs (ω : V) := hNew.heightSpectrum_eq_hartogs ▸ hα
  obtain ⟨i, hi, he⟩ := selected_node_index hf.1 hx
  rw [h.1.selected_nodeHeight hAC hκ hf (hs _ hx) hi he] at hlt
  have hfa := range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hακ)
  have hSpec : f ‘ α ∈ treeHeightSpectrum R T := h.heightSpectrum_eq_hartogs.symm ▸ hfa
  have hxLt : treeNodeHeight R T x ∈ f ‘ α := he.symm ▸ hf.2 i hi α hακ hlt
  obtain ⟨y, hy, hxy⟩ := hext x (hs _ hx) _ hSpec hxLt
  have hy' := mem_treeLevel.mp hy
  have hyS := mem_treeSelectedLevels_of_height hf.1 hy'.1 hακ hy'.2
  refine ⟨y, mem_treeLevel.mpr ⟨hyS, h.1.selected_nodeHeight hAC hκ hf hy'.1 hακ hy'.2⟩, ?_⟩
  have hp := mem_treePredecessors.mp hxy
  exact mem_treePredecessors.mpr ⟨hx, kpair_mem_treeRestrictedOrder.mpr ⟨hp.2.1, hx, hyS⟩, hp.2.2⟩

theorem IsSuslinTree.selected_uniqueRoot {R T f : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hroot : HasUniqueTreeRoot R T)
    (hf : IsStrictIncreasingFunction f (hartogs (ω : V)) (hartogs (ω : V)))
    (hf0 : f ‘ (∅ : V) = ∅) :
    HasUniqueTreeRoot (treeRestrictedOrder R (treeSelectedLevels R T f))
      (treeSelectedLevels R T f) := by
  have hκ := hartogs_isOrdinal (ω : V)
  have hω : (ω : V) ∈ hartogs (ω : V) := self_mem_hartogs_of_isOrdinal isCardinal_ω.1
  have h0 : (∅ : V) ∈ hartogs (ω : V) := hκ.transitive _ hω _ zero_mem_ω
  have hs := treeSelectedLevels_subset R T f
  have hTree := h.1.restriction hs
  obtain ⟨r, hr, hrP, hrUnique⟩ := hroot
  have hrH := (h.1.nodeHeight_zero_iff hr).mpr hrP
  have hrEq : treeNodeHeight R T r = f ‘ (∅ : V) := hrH.trans hf0.symm
  have hrS := mem_treeSelectedLevels_of_height hf.1 hr h0 hrEq
  have hrNew := h.1.selected_nodeHeight hAC hκ hf hr h0 hrEq
  refine ⟨r, hrS, (hTree.nodeHeight_zero_iff hrS).mp hrNew, ?_⟩
  intro s hsS hsP
  obtain ⟨i, hi, he⟩ := selected_node_index hf.1 hsS
  have hsi := h.1.selected_nodeHeight hAC hκ hf (hs _ hsS) hi he
  have hs0 := (hTree.nodeHeight_zero_iff hsS).mpr hsP
  have hi0 : i = ∅ := hsi.symm.trans hs0
  rw [hi0, hf0] at he
  exact hrUnique s (hs _ hsS) ((h.1.nodeHeight_zero_iff (hs _ hsS)).mp he)

/-- Infinite gaps become infinite immediate splitting in the restricted tree. -/
theorem IsSuslinTree.selected_infiniteSplitting {R T f : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V)
    (hf : IsStrictIncreasingFunction f (hartogs (ω : V)) (hartogs (ω : V)))
    (hgap : HasInfiniteTreeLevelGaps R T f (hartogs (ω : V))) :
    HasInfiniteTreeSplitting (treeRestrictedOrder R (treeSelectedLevels R T f))
      (treeSelectedLevels R T f) := by
  let S := treeSelectedLevels R T f
  let Q := treeRestrictedOrder R S
  have hs : S ⊆ T := treeSelectedLevels_subset R T f
  have hTree := h.1.restriction hs
  have hκ := hartogs_isOrdinal (ω : V)
  intro x hx _
  obtain ⟨i, hi, he⟩ := selected_node_index hf.1 hx
  have hsi := omegaOne_isLimit.succ_mem hi
  have hGap := hgap i hi (succ i) hsi (mem_succ_self i) x (mem_treeLevel.mpr ⟨hs _ hx, he⟩)
  apply hGap.trans (cardLE_of_subset ?_)
  intro y hy
  have hy' := mem_treeLevelAbove.mp hy
  have hyS := mem_treeSelectedLevels_of_height hf.1 hy'.1 hsi hy'.2.2
  have hxH := h.1.selected_nodeHeight hAC hκ hf (hs _ hx) hi he
  have hyH := h.1.selected_nodeHeight hAC hκ hf hy'.1 hsi hy'.2.2
  have hne : x ≠ y := by
    intro heq
    have hh := congrArg (treeNodeHeight Q S) heq
    rw [hxH, hyH] at hh
    have hm : i ∈ succ i := mem_succ_self i
    rw [← hh] at hm
    exact mem_irrefl i hm
  refine mem_treeImmediateSuccessors.mpr ⟨hyS, hx, hyS,
    mem_treePredecessors.mpr ⟨hx, kpair_mem_treeRestrictedOrder.mpr ⟨hy'.2.1, hx, hyS⟩, hne⟩, ?_⟩
  rintro ⟨z, hz, hxz, hzy⟩
  have h1 := hTree.nodeHeight_mem hz hxz
  have h2 := hTree.nodeHeight_mem hyS hzy
  rw [hxH] at h1
  rw [hyH] at h2
  rcases mem_succ_iff.mp h2 with heq | hm
  · exact mem_irrefl i (heq ▸ h1)
  · exact mem_asymm h1 hm

theorem IsNormalOrdinalFunction.value_isLimit {f κ L i : V}
    (hf : IsNormalOrdinalFunction f κ L) (hi : i ∈ κ) (hl : IsLimitOrdinal i) :
    IsLimitOrdinal (f ‘ i) := by
  have hs := hf.2.2.1
  have hval := range_subset_of_mem_function hs.1 _ (value_mem_range hs.1 hi)
  have hc := hf.2.2.2 i hi hl
  refine ⟨hf.2.1.of_mem hval, ?_, ?_⟩
  · intro he
    have hn : i ≠ ∅ := by simpa only [zero_def] using hl.2.1
    obtain ⟨j, hj⟩ := ne_empty_iff_isNonempty.mp hn
    have hh := hs.2 j (hf.1.transitive _ hi _ hj) i hi hj
    rw [he] at hh
    exact not_mem_empty (show f ‘ j ∈ (∅ : V) by simpa only [zero_def] using hh)
  · intro δ hδ
    rw [hc] at hδ ⊢
    obtain ⟨γ, hγ, hδγ⟩ := mem_sUnion_iff.mp hδ
    obtain ⟨j, hj, hjγ⟩ := mem_image_iff.mp hγ
    have heval := value_eq_of_kpair_mem hs.1 hjγ
    have hjκ := hf.1.transitive _ hi _ hj
    have hsj : succ j ∈ i := hl.succ_mem hj
    have hsjκ := hf.1.transitive _ hi _ hsj
    have hstep := hs.2 j hjκ (succ j) hsjκ (mem_succ_self j)
    have hOrdJ : IsOrdinal (f ‘ j) :=
      hf.2.1.of_mem (range_subset_of_mem_function hs.1 _ (value_mem_range hs.1 hjκ))
    have : IsOrdinal (f ‘ j) := hOrdJ
    have hOrdS : IsOrdinal (f ‘ (succ j)) :=
      hf.2.1.of_mem (range_subset_of_mem_function hs.1 _ (value_mem_range hs.1 hsjκ))
    have hδj : δ ∈ f ‘ j := heval.symm ▸ hδγ
    have : IsOrdinal δ := hOrdJ.of_mem hδj
    have : IsOrdinal (succ δ) := IsOrdinal.succ
    have hsuccSub : succ δ ⊆ f ‘ j := fun z hz ↦
      (mem_succ_iff.mp hz).elim (fun h ↦ h ▸ hδj) (fun hm ↦ hOrdJ.transitive _ hδj _ hm)
    have hsuccMem : succ δ ∈ f ‘ (succ j) :=
      (IsOrdinal.subset_iff.mp hsuccSub).elim (fun h ↦ h ▸ hstep) (hOrdS.transitive _ hstep _)
    obtain ⟨y, _, hjy⟩ := exists_of_mem_function hs.1 (succ j) hsjκ
    exact mem_sUnion_iff.mpr ⟨y, mem_image_of_kpair_mem hsj hjy,
      value_eq_of_kpair_mem hs.1 hjy ▸ hsuccMem⟩

/-- At a continuous limit level, the retained predecessors recover every original predecessor. -/
theorem IsSetTree.predecessors_eq_of_selected_eq_at_limit {R T f κ L x y i : V}
    (h : IsSetTree R T) (hf : IsNormalOrdinalFunction f κ L)
    (hi : i ∈ κ) (hl : IsLimitOrdinal i)
    (hx : x ∈ T) (hy : y ∈ T)
    (hxH : treeNodeHeight R T x = f ‘ i) (hyH : treeNodeHeight R T y = f ‘ i)
    (he : treePredecessors (treeRestrictedOrder R (treeSelectedLevels R T f))
        (treeSelectedLevels R T f) x =
      treePredecessors (treeRestrictedOrder R (treeSelectedLevels R T f))
        (treeSelectedLevels R T f) y) :
    treePredecessors R T x = treePredecessors R T y := by
  let S := treeSelectedLevels R T f
  let Q := treeRestrictedOrder R S
  have hs := hf.2.2.1
  have hSub : S ⊆ T := treeSelectedLevels_subset R T f
  have hIncl (u v : V) (hu : u ∈ T) (hv : v ∈ T)
      (huH : treeNodeHeight R T u = f ‘ i) (_hvH : treeNodeHeight R T v = f ‘ i)
      (hUV : treePredecessors Q S u ⊆ treePredecessors Q S v) :
      treePredecessors R T u ⊆ treePredecessors R T v := by
    have huS : u ∈ S := mem_treeSelectedLevels_of_height hs.1 hu hi huH
    have hvS : v ∈ S := mem_treeSelectedLevels_of_height hs.1 hv hi _hvH
    intro z hz
    have hzH := h.nodeHeight_mem hu hz
    rw [huH, hf.2.2.2 i hi hl] at hzH
    obtain ⟨γ, hγ, hzγ⟩ := mem_sUnion_iff.mp hzH
    obtain ⟨j, hji, hjγ⟩ := mem_image_iff.mp hγ
    have hjκ := hf.1.transitive _ hi _ hji
    have hjVal := value_eq_of_kpair_mem hs.1 hjγ
    have hjLt : f ‘ j ∈ treeNodeHeight R T u := huH.symm ▸ hs.2 j hjκ i hi hji
    obtain ⟨w, ⟨hwP, hwH⟩, _⟩ := h.existsUnique_predecessor_at_height hu hjLt
    have hwS : w ∈ S := mem_treeSelectedLevels_of_height hs.1
      (mem_treePredecessors.mp hwP).1 hjκ hwH
    have hwPu : w ∈ treePredecessors Q S u := by
      have hp := mem_treePredecessors.mp hwP
      exact mem_treePredecessors.mpr ⟨hwS,
        kpair_mem_treeRestrictedOrder.mpr ⟨hp.2.1, hwS, huS⟩, hp.2.2⟩
    have hwPv := hUV w hwPu
    have hwPvOld : w ∈ treePredecessors R T v := by
      have hh := (treePredecessors_restriction (R := R) hSub hvS) ▸ hwPv
      exact (mem_inter_iff.mp hh).1
    have hzwH : treeNodeHeight R T z ∈ treeNodeHeight R T w := by
      rw [hwH, hjVal]
      exact hzγ
    have hzw := h.predecessor_of_height_mem_on_chain (h.predecessors_chain hu) hz hwP hzwH
    exact h.predecessors_subset hv hwPvOld z hzw
  exact subset_antisymm (hIncl x y hx hy hxH hyH (he ▸ subset_refl _))
    (hIncl y x hy hx hyH hxH (he ▸ subset_refl _))

theorem IsSuslinTree.selected_limitSeparation {R T f : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hsep : HasTreeLimitSeparation R T)
    (hf : IsNormalOnCardinal f (hartogs (ω : V))) :
    HasTreeLimitSeparation (treeRestrictedOrder R (treeSelectedLevels R T f))
      (treeSelectedLevels R T f) := by
  have hs := hf.2.2.2.1
  have hκ := hf.1.1
  have hSub := treeSelectedLevels_subset R T f
  intro x hx y hy hl he
  obtain ⟨i, hi, hxH⟩ := selected_node_index hs.1 hx
  obtain ⟨j, hj, hyH⟩ := selected_node_index hs.1 hy
  have hxNew := h.1.selected_nodeHeight hAC hκ hs (hSub _ hx) hi hxH
  have hyNew := h.1.selected_nodeHeight hAC hκ hs (hSub _ hy) hj hyH
  have hij := treeNodeHeight_eq_of_predecessors_eq he
  rw [hxNew, hyNew] at hij
  rw [← hij] at hyH
  rw [hxNew] at hl
  have hOldLimit : IsLimitOrdinal (treeNodeHeight R T x) := hxH.symm ▸ hf.2.value_isLimit hi hl
  exact hsep x (hSub _ hx) y (hSub _ hy) hOldLimit
    (h.1.predecessors_eq_of_selected_eq_at_limit hf.2 hi hl (hSub _ hx) (hSub _ hy) hxH hyH he)

/-- Under `AC`, every Suslin tree has a normal Suslin replacement. -/
theorem IsSuslinTree.exists_normal {R T : V} (h : IsSuslinTree R T) (hAC : HasChoice V) :
    ∃ S U : V, IsSuslinTree S U ∧ IsNormalTree S U := by
  obtain ⟨R₀, T₀, h₀, hRoot, _hLevels, hExt, hSep⟩ := h.exists_rooted_separated_substitute hAC
  obtain ⟨f, hf, hf0, hGap⟩ := h₀.exists_infinite_splitting_sequence hAC hExt
  have hs := hf.2.2.2.1
  have hNew := h₀.selected_isSuslinTree hAC hs
  exact ⟨_, _, hNew, hNew.1, h₀.selected_uniqueRoot hAC hRoot hs hf0, hNew.countable_levels,
    h₀.selected_infiniteSplitting hAC hs hGap, h₀.selected_levelExtensions hAC hExt hs,
    h₀.selected_limitSeparation hAC hSep hf⟩

theorem exists_normal_suslinTree_iff (hAC : HasChoice V) :
    (∃ R T : V, IsSuslinTree R T ∧ IsNormalTree R T) ↔ ∃ R T : V, IsSuslinTree R T :=
  ⟨fun ⟨R, T, h, _⟩ ↦ ⟨R, T, h⟩, fun ⟨_R, _T, h⟩ ↦ h.exists_normal hAC⟩

/-! ### Sibling structure and rational successor orders -/

theorem IsSetTree.immediate_of_height_succ {R T x y : V} (h : IsSetTree R T)
    (hy : y ∈ T) (hxy : x ∈ treePredecessors R T y)
    (he : treeNodeHeight R T y = succ (treeNodeHeight R T x)) :
    IsImmediateTreeSuccessor R T x y := by
  refine ⟨(mem_treePredecessors.mp hxy).1, hy, hxy, ?_⟩
  rintro ⟨z, hz, hxz, hzy⟩
  have hlt := h.nodeHeight_mem hz hxz
  have hgt := h.nodeHeight_mem hy hzy
  rw [he] at hgt
  rcases mem_succ_iff.mp hgt with heq | hrev
  · rw [heq] at hlt
    exact mem_irrefl _ hlt
  · exact mem_asymm hlt hrev

/-- Limit separation and the unique root rule out a first disagreement at height zero or at a
limit height. -/
theorem IsNormalTree.branch_divergence_successor {R T B C : V} (h : IsNormalTree R T)
    (hB : IsMaximalChainOn R T B) (hC : IsMaximalChainOn R T C) (hne : B ≠ C) :
    ∃ α x, x ∈ B ∧ ∃ y ∈ C, x ≠ y ∧ treeNodeHeight R T x = succ α ∧
      treePredecessors R T x = treePredecessors R T y := by
  obtain ⟨x, hx, y, hy, hxy, hp⟩ := hB.exists_first_divergence hC h.1 hne
  have hxT := hB.1.1 _ hx
  have hyT := hC.1.1 _ hy
  have hZero : treeNodeHeight R T x ≠ ∅ := by
    intro hz
    have hxP := (h.1.nodeHeight_zero_iff hxT).mp hz
    have hyP := hp.symm.trans hxP
    obtain ⟨r, _hr, _hrP, hUnique⟩ := h.2.1
    exact hxy ((hUnique x hxT hxP).trans (hUnique y hyT hyP).symm)
  have hLim : ¬ IsLimitOrdinal (treeNodeHeight R T x) :=
    fun hl ↦ hxy (h.limit_separation hxT hyT hl hp)
  have hs : ∃ α, treeNodeHeight R T x = succ α := by
    by_contra hn
    apply hLim
    have hOrd : IsOrdinal (treeNodeHeight R T x) := (h.1.nodeHeight_spec hxT).1
    have : IsOrdinal (treeNodeHeight R T x) := hOrd
    refine ⟨hOrd, hZero, fun β hβ ↦ ?_⟩
    have : IsOrdinal β := hOrd.of_mem hβ
    have : IsOrdinal (succ β) := IsOrdinal.succ
    have hsub : succ β ⊆ treeNodeHeight R T x := fun z hz ↦
      (mem_succ_iff.mp hz).elim (fun h ↦ h ▸ hβ) (fun hm ↦ hOrd.transitive _ hβ _ hm)
    exact (IsOrdinal.subset_iff.mp hsub).resolve_left fun heq ↦ hn ⟨β, heq.symm⟩
  obtain ⟨α, hα⟩ := hs
  exact ⟨α, x, hx, y, hy, hxy, hα, hp⟩

/-- Distinct maximal branches of a normal tree first split at two distinct immediate successors
of the same node. -/
theorem IsNormalTree.exists_sibling_branch_divergence {R T B C : V}
    (h : IsNormalTree R T) (hB : IsMaximalChainOn R T B)
    (hC : IsMaximalChainOn R T C) (hne : B ≠ C) :
    ∃ p ∈ T, ∃ x ∈ B, ∃ y ∈ C, x ≠ y ∧
      IsImmediateTreeSuccessor R T p x ∧ IsImmediateTreeSuccessor R T p y ∧
      treePredecessors R T x = treePredecessors R T y := by
  obtain ⟨α, x, hx, y, hy, hxy, hxH, hp⟩ := h.branch_divergence_successor hB hC hne
  have hxT := hB.1.1 _ hx
  have hyT := hC.1.1 _ hy
  have hα : α ∈ treeNodeHeight R T x := hxH.symm ▸ mem_succ_self α
  obtain ⟨p, ⟨hpx, hpH⟩, _⟩ := h.1.existsUnique_predecessor_at_height hxT hα
  have hpy : p ∈ treePredecessors R T y := hp ▸ hpx
  have hxSucc : treeNodeHeight R T x = succ (treeNodeHeight R T p) := by rw [hpH, hxH]
  have hySucc : treeNodeHeight R T y = succ (treeNodeHeight R T p) :=
    (treeNodeHeight_eq_of_predecessors_eq hp).symm.trans hxSucc
  exact ⟨p, (mem_treePredecessors.mp hpx).1, x, hx, y, hy, hxy,
    h.1.immediate_of_height_succ hxT hpx hxSucc,
    h.1.immediate_of_height_succ hyT hpy hySucc, hp⟩

theorem IsSetTree.height_succ_of_immediate {R T x y : V} (h : IsSetTree R T)
    (hi : IsImmediateTreeSuccessor R T x y) :
    treeNodeHeight R T y = succ (treeNodeHeight R T x) := by
  let α := treeNodeHeight R T x
  let β := treeNodeHeight R T y
  have : IsOrdinal α := (h.nodeHeight_spec hi.1).1
  have : IsOrdinal β := (h.nodeHeight_spec hi.2.1).1
  have : IsOrdinal (succ α) := IsOrdinal.succ
  have hlt : α ∈ β := h.nodeHeight_mem hi.2.1 hi.2.2.1
  have hsub : succ α ⊆ β := fun z hz ↦ (mem_succ_iff.mp hz).elim (fun hh ↦ hh ▸ hlt)
    (fun hm ↦ (h.nodeHeight_spec hi.2.1).1.transitive _ hlt _ hm)
  rcases IsOrdinal.subset_iff.mp hsub with he | hm
  · exact he.symm
  · obtain ⟨z, ⟨hz, hzH⟩, _⟩ := h.existsUnique_predecessor_at_height hi.2.1 hm
    have hxzH : treeNodeHeight R T x ∈ treeNodeHeight R T z := by
      rw [hzH]
      exact mem_succ_self α
    have hxz := h.predecessor_of_height_mem_on_chain (h.predecessors_chain hi.2.1)
      hi.2.2.1 hz hxzH
    exact (hi.2.2.2 ⟨z, (mem_treePredecessors.mp hz).1, hxz, hz⟩).elim

theorem IsSetTree.immediateSuccessors_subset_level {R T x : V} (h : IsSetTree R T) :
    treeImmediateSuccessors R T x ⊆ treeLevel R T (succ (treeNodeHeight R T x)) := by
  intro y hy
  have hh := mem_treeImmediateSuccessors.mp hy
  exact mem_treeLevel.mpr ⟨hh.1, h.height_succ_of_immediate hh.2⟩

/-- Every successor set of a normal Suslin tree is countably infinite. -/
theorem IsSuslinTree.immediateSuccessors_cardEQ_omega {R T x : V}
    (h : IsSuslinTree R T) (hN : IsNormalTree R T) (hAC : HasChoice V) (hx : x ∈ T) :
    treeImmediateSuccessors R T x ≋ (ω : V) := by
  have hn : ¬ IsMaximalOn R T x := by
    intro hm
    obtain ⟨y, hy, hxy⟩ := h.exists_strict_extension hAC hN.2.2.2.2.1 hx
    have he := hm.2 y hy (mem_treePredecessors.mp hxy).2.1
    exact (mem_treePredecessors.mp hxy).2.2 he.symm
  exact ⟨(cardLE_of_subset h.1.immediateSuccessors_subset_level).trans (hN.countable_level _),
    hN.infinite_immediate_successors hx hn⟩

theorem IsSetTree.immediate_parent_unique {R T p q x : V} (h : IsSetTree R T)
    (hp : IsImmediateTreeSuccessor R T p x) (hq : IsImmediateTreeSuccessor R T q x) : p = q := by
  by_contra hn
  rcases (h.predecessors_chain hp.2.1).2 p hp.2.2.1 q hq.2.2.1 with hpq | hqp
  · exact hp.2.2.2 ⟨q, hq.1, mem_treePredecessors.mpr ⟨hp.1, hpq, hn⟩, hq.2.2.1⟩
  · exact hq.2.2.2 ⟨p, hp.1, mem_treePredecessors.mpr ⟨hq.1, hqp, Ne.symm hn⟩, hp.2.2.1⟩

theorem IsSetTree.predecessors_of_immediate {R T p x : V} (h : IsSetTree R T)
    (hp : IsImmediateTreeSuccessor R T p x) :
    treePredecessors R T x = treeClosedPredecessors R T p := by
  apply subset_antisymm
  · intro z hz
    have hzH := h.nodeHeight_mem hp.2.1 hz
    rw [h.height_succ_of_immediate hp] at hzH
    rcases mem_succ_iff.mp hzH with he | hlt
    · exact mem_insert.mpr (Or.inl (h.eq_of_height_eq_on_chain (h.predecessors_chain hp.2.1)
        hz hp.2.2.1 he))
    · exact mem_insert.mpr (Or.inr (h.predecessor_of_height_mem_on_chain
        (h.predecessors_chain hp.2.1) hz hp.2.2.1 hlt))
  · intro z hz
    rcases mem_insert.mp hz with he | hzP
    · exact he ▸ hp.2.2.1
    · exact h.predecessors_subset hp.2.1 hp.2.2.1 z hzP

theorem IsSetTree.siblings_predecessors_eq {R T p x y : V} (h : IsSetTree R T)
    (hx : IsImmediateTreeSuccessor R T p x) (hy : IsImmediateTreeSuccessor R T p y) :
    treePredecessors R T x = treePredecessors R T y :=
  (h.predecessors_of_immediate hx).trans (h.predecessors_of_immediate hy).symm

theorem IsSetTree.siblings_height_eq {R T p x y : V} (h : IsSetTree R T)
    (hx : IsImmediateTreeSuccessor R T p x) (hy : IsImmediateTreeSuccessor R T p y) :
    treeNodeHeight R T x = treeNodeHeight R T y :=
  (h.height_succ_of_immediate hx).trans (h.height_succ_of_immediate hy).symm

/-- One internal rational labeling for every immediate-successor set. -/
def HasRationalSuccessorLabels (R T L : V) : Prop :=
  L ∈ (℘ (T ×ˢ (rationals : V))) ^ T ∧
    ∀ p ∈ T, Bijective (L ‘ p) (treeImmediateSuccessors R T p) (rationals : V)

instance HasRationalSuccessorLabels.definable :
    ℒₛₑₜ-relation₃[V] HasRationalSuccessorLabels := by
  unfold HasRationalSuccessorLabels
  zdef

theorem IsSuslinTree.exists_rational_successor_labels {R T : V}
    (h : IsSuslinTree R T) (hN : IsNormalTree R T) (hAC : HasChoice V) :
    ∃ L, HasRationalSuccessorLabels R T L := by
  obtain ⟨L, hL, hs⟩ := hAC.select_definable_relation T (℘ (T ×ˢ (rationals : V)))
    (fun p e ↦ Bijective e (treeImmediateSuccessors R T p) (rationals : V)) (by zdef)
    fun p hp ↦ by
      obtain ⟨e, he⟩ := ((h.immediateSuccessors_cardEQ_omega hN hAC hp).trans
        rationals_cardEQ_omega.symm).exists_bijective
      refine ⟨e, mem_power_iff.mpr ?_, he⟩
      intro q hq
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp
        (subset_prod_of_mem_function he.mem_function q hq)
      exact kpair_mem_iff.mpr ⟨(mem_treeImmediateSuccessors.mp hx).1, hy⟩
  exact ⟨L, hL, hs⟩

/-- The induced dense linear order on the immediate successors of `p`. -/
noncomputable def treeSuccessorOrder (R T L p : V) : V :=
  rationalOrderCopy (L ‘ p) (treeImmediateSuccessors R T p)

instance treeSuccessorOrder.definable : ℒₛₑₜ-function₄[V] treeSuccessorOrder := by
  have hd : ℒₛₑₜ-relation₅[V] (fun S R T L p ↦ ∀ q, q ∈ S ↔
    q ∈ treeImmediateSuccessors R T p ×ˢ treeImmediateSuccessors R T p ∧
      rationalLT ((L ‘ p) ‘ (kpair.π₁ q)) ((L ‘ p) ‘ (kpair.π₂ q))) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = treeSuccessorOrder (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, treeSuccessorOrder, rationalOrderCopy, mem_sep_iff]

@[simp] theorem kpair_mem_treeSuccessorOrder {R T L p x y : V} :
    ⟨x, y⟩ₖ ∈ treeSuccessorOrder R T L p ↔
      x ∈ treeImmediateSuccessors R T p ∧ y ∈ treeImmediateSuccessors R T p ∧
      rationalLT ((L ‘ p) ‘ x) ((L ‘ p) ‘ y) := kpair_mem_rationalOrderCopy

theorem HasRationalSuccessorLabels.dense {R T L p : V}
    (h : HasRationalSuccessorLabels R T L) (hp : p ∈ T) :
    IsDenselyOrderedOn (treeSuccessorOrder R T L p) (treeImmediateSuccessors R T p) :=
  (h.2 p hp).rationalOrderCopy_dense

theorem HasRationalSuccessorLabels.noEndpoints {R T L p : V}
    (h : HasRationalSuccessorLabels R T L) (hp : p ∈ T) :
    HasNoOrderEndpoints (treeSuccessorOrder R T L p) (treeImmediateSuccessors R T p) :=
  (h.2 p hp).rationalOrderCopy_noEndpoints

end FFL.FirstOrder.SetTheory
