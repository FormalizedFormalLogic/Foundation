module

public import Foundation.FirstOrder.SetTheory.Partition.DushnikMiller
public import Foundation.FirstOrder.SetTheory.Tree.Basic

/-!
# Tree Cuts, Suslin Pruning, and Infinite Antichains

This file develops the cut-tree construction, Suslin tree pruning and normalization stages,
and the Dushnik–Miller infinite-antichain theorem for Suslin trees:
- the cut-tree order `treeCutOrder` on bounded downward-closed chains (`IsSetTree.cut_isSetTree`,
  `IsSetTree.cut_uniqueRoot`, `IsSetTree.cut_limitSeparation`,
  `IsSetTree.exists_rooted_limitSeparated_tree`);
- preservation of countable chains and antichains under passage to cuts
  (`IsSuslinTree.cut_chain_countable`, `IsSuslinTree.cut_antichain_countable`);
- first normalization stage: pruning to the uncountable core
  (`IsSuslinTree.uncountableCore_isSuslinTree`, `IsSuslinTree.uncountableCore_levelExtensions`,
  `IsSuslinTree.exists_pruned_subtree`);
- second normalization stage: rooted, limit-separated Suslin tree with level extensions
  (`IsSuslinTree.cut_isSuslinTree`, `IsSuslinTree.cut_levelExtensions`,
  `IsSuslinTree.exists_rooted_separated_substitute`);
- the uncountable Suslin criterion (`IsSetTree.isSuslinTree_of_uncountable`) and Dushnik–Miller
  infinite antichains in uncountable subsets of Suslin trees
  (`IsSuslinTree.exists_omega_antichain`, `IsSuslinTree.upperCone_uncountable_of_levelExtensions`).

## References
- [Jec03], Chapter 9 (Combinatorial Set Theory: Suslin Trees).
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Cut tree order and limit separation -/

instance inclusionOrder.definable : ℒₛₑₜ-function₁[V] inclusionOrder := by
  have hd : ℒₛₑₜ-relation[V] (fun O P ↦ ∀ p,
    p ∈ O ↔ p ∈ P ×ˢ P ∧ kpair.π₁ p ⊆ kpair.π₂ p) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = inclusionOrder (v 1) ↔ _
  simp only [inclusionOrder, mem_ext_iff, mem_sep_iff]

/-- Inclusion order on bounded downward-closed cuts of `(T, R)`. -/
noncomputable def treeCutOrder (R T : V) : V := inclusionOrder (treeCutCarrier R T)

instance treeCutOrder.definable : ℒₛₑₜ-function₂[V] treeCutOrder := by
  unfold treeCutOrder
  zdef

@[simp] lemma kpair_mem_treeCutOrder {R T B C : V} :
    ⟨B, C⟩ₖ ∈ treeCutOrder R T ↔ B ∈ treeCutCarrier R T ∧ C ∈ treeCutCarrier R T ∧ B ⊆ C :=
  mem_inclusionOrder

theorem treeCutOrder_isPartialOrderOn (R T : V) :
    IsPartialOrderOn (treeCutOrder R T) (treeCutCarrier R T) :=
  inclusionOrder_isPartialOrderOn _

lemma mem_treeCutPredecessors {R T B C : V} (hC : C ∈ treeCutCarrier R T) :
    B ∈ treePredecessors (treeCutOrder R T) (treeCutCarrier R T) C ↔
      B ∈ treeCutCarrier R T ∧ B ⊆ C ∧ B ≠ C := by
  simp only [mem_treePredecessors, kpair_mem_treeCutOrder, hC]
  tauto

theorem IsSetTree.cut_predecessors_iff {R T B C : V} (h : IsSetTree R T)
    (hC : C ∈ treeCutCarrier R T) :
    B ∈ treePredecessors (treeCutOrder R T) (treeCutCarrier R T) C ↔
      ∃ y ∈ C, B = treePredecessors R T y := by
  constructor
  · intro hB
    have hh := (mem_treeCutPredecessors hC).mp hB
    exact h.proper_downwardClosed_eq_predecessors (h.cut_chain hC)
      (mem_treeCutCarrier.mp hC).1 (mem_treeCutCarrier.mp hh.1).1 hh.2.1 hh.2.2
  · rintro ⟨y, hy, rfl⟩
    have hd := (mem_treeCutCarrier.mp hC).1
    refine (mem_treeCutPredecessors hC).mpr ⟨h.predecessors_mem_cuts (hd.1 _ hy), hd.2 y hy, ?_⟩
    intro he
    have hyP : y ∈ treePredecessors R T y := he.symm ▸ hy
    exact (mem_treePredecessors.mp hyP).2.2 rfl

theorem IsSetTree.predecessors_injective_on_chain {R T C x y : V} (_h : IsSetTree R T)
    (hC : IsChainOn R T C) (hx : x ∈ C) (hy : y ∈ C)
    (he : treePredecessors R T x = treePredecessors R T y) : x = y := by
  by_contra hn
  rcases hC.2 x hx y hy with hr | hr
  · have hp : x ∈ treePredecessors R T y := mem_treePredecessors.mpr ⟨hC.1 _ hx, hr, hn⟩
    rw [← he] at hp
    exact (mem_treePredecessors.mp hp).2.2 rfl
  · have hp : y ∈ treePredecessors R T x := mem_treePredecessors.mpr ⟨hC.1 _ hy, hr, Ne.symm hn⟩
    rw [he] at hp
    exact (mem_treePredecessors.mp hp).2.2 rfl

theorem IsSetTree.cut_predecessor_relation {R T C x y : V} (h : IsSetTree R T)
    (hC : C ∈ treeCutCarrier R T) (hx : x ∈ C) (hy : y ∈ C) :
    ⟨treePredecessors R T x, treePredecessors R T y⟩ₖ ∈
      treePredecessorOrder (treeCutOrder R T) (treeCutCarrier R T) C ↔
        ⟨x, y⟩ₖ ∈ treeChainOrder R T C := by
  have hc := h.cut_chain hC
  have hxP := (h.cut_predecessors_iff hC).mpr ⟨x, hx, rfl⟩
  have hyP := (h.cut_predecessors_iff hC).mpr ⟨y, hy, rfl⟩
  constructor
  · intro hr
    have hr' := kpair_mem_treePredecessorOrder.mp hr
    have hSub := (kpair_mem_treeCutOrder.mp hr'.2.2.1).2.2
    have hne : x ≠ y := fun he ↦ hr'.2.2.2 (he ▸ rfl)
    refine (kpair_mem_treeChainOrder hc.1).mpr ⟨hx, hy, ?_, hne⟩
    rcases hc.2 x hx y hy with hr | hr
    · exact hr
    · have hyp : y ∈ treePredecessors R T y :=
        hSub y (mem_treePredecessors.mpr ⟨hc.1 _ hy, hr, hne.symm⟩)
      exact ((mem_treePredecessors.mp hyp).2.2 rfl).elim
  · intro hr
    have hr' := (kpair_mem_treeChainOrder hc.1).mp hr
    have hxy := mem_treePredecessors.mpr ⟨hc.1 _ hx, hr'.2.2.1, hr'.2.2.2⟩
    refine kpair_mem_treePredecessorOrder.mpr ⟨hxP, hyP,
      kpair_mem_treeCutOrder.mpr ⟨h.predecessors_mem_cuts (hc.1 _ hx),
        h.predecessors_mem_cuts (hc.1 _ hy), h.predecessors_subset (hc.1 _ hy) hxy⟩, ?_⟩
    intro he
    exact hr'.2.2.2 (h.predecessors_injective_on_chain hc hx hy he)

/-- A cut's predecessors are order-isomorphic to its elements via `y ↦ ↓<y`. -/
theorem IsSetTree.cut_predecessor_iso {R T C : V} (h : IsSetTree R T)
    (hC : C ∈ treeCutCarrier R T) :
    ∃ f, IsOrderIso (treeChainOrder R T C) C
      (treePredecessorOrder (treeCutOrder R T) (treeCutCarrier R T) C)
      (treePredecessors (treeCutOrder R T) (treeCutCarrier R T) C) f := by
  let P := treePredecessors (treeCutOrder R T) (treeCutCarrier R T) C
  have hDef : ℒₛₑₜ-function₁[V] (fun y : V ↦ treePredecessors R T y) :=
    Language.DefinableFunction₃.comp (F := treePredecessors)
      inferInstance inferInstance inferInstance
  have hMap : ∀ y ∈ C, treePredecessors R T y ∈ P :=
    fun y hy ↦ (h.cut_predecessors_iff hC).mpr ⟨y, hy, rfl⟩
  let f := graphOfDefinable C P (fun y ↦ treePredecessors R T y) hDef
  have hf : f ∈ P ^ C := graphOfDefinable_mem_function hDef hMap
  have hv (y : V) (hy : y ∈ C) : f ‘ y = treePredecessors R T y :=
    value_graphOfDefinable hDef hMap hy
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · intro x y B hxB hyB
    obtain ⟨hx, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hxB
    obtain ⟨hy, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hyB
    exact h.predecessors_injective_on_chain (h.cut_chain hC) hx hy (he₁.symm.trans he₂)
  · apply subset_antisymm (range_subset_of_mem_function hf)
    intro B hB
    obtain ⟨y, hy, rfl⟩ := (h.cut_predecessors_iff hC).mp hB
    exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hy, hMap y hy, rfl⟩)
  · intro x hx y hy
    rw [hv x hx, hv y hy]
    exact (h.cut_predecessor_relation hC hx hy).symm

/-- Passing to bounded downward-closed cuts produces a set tree in `ZF`. -/
theorem IsSetTree.cut_isSetTree {R T : V} (h : IsSetTree R T) :
    IsSetTree (treeCutOrder R T) (treeCutCarrier R T) := by
  refine ⟨treeCutOrder_isPartialOrderOn R T, fun C hC ↦ ?_⟩
  obtain ⟨f, hf⟩ := h.cut_predecessor_iso hC
  exact hf.wellOrderOn (h.chain_wellOrder (h.cut_chain hC)) fun _ hp ↦ (mem_inter_iff.mp hp).2

theorem IsSetTree.cut_uniqueRoot {R T : V} (h : IsSetTree R T) (hn : T ≠ ∅) :
    HasUniqueTreeRoot (treeCutOrder R T) (treeCutCarrier R T) := by
  obtain ⟨x, hx⟩ := ne_empty_iff_isNonempty.mp hn
  have he : (∅ : V) ∈ treeCutCarrier R T := mem_treeCutCarrier.mpr
    ⟨⟨by simp, by simp⟩, x, hx, by simp⟩
  refine ⟨∅, he, ?_, ?_⟩
  · ext B
    constructor
    · intro hB
      obtain ⟨y, hy, _⟩ := (h.cut_predecessors_iff he).mp hB
      simp at hy
    · simp
  · intro C hC hp
    ext y
    constructor
    · intro hy
      have hP := (h.cut_predecessors_iff hC).mpr ⟨y, hy, rfl⟩
      rw [hp] at hP
      simp at hP
    · simp

theorem IsSetTree.cut_closed_immediate {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    IsImmediateTreeSuccessor (treeCutOrder R T) (treeCutCarrier R T)
      (treePredecessors R T x) (treeClosedPredecessors R T x) := by
  have hp := h.predecessors_mem_cuts hx
  have hc := h.closedPredecessors_mem_cuts hx
  have hxC : x ∈ treeClosedPredecessors R T x := mem_insert.mpr (Or.inl rfl)
  refine ⟨hp, hc, (h.cut_predecessors_iff hc).mpr ⟨x, hxC, rfl⟩, ?_⟩
  rintro ⟨B, hB, hpB, hBC⟩
  have hpB' := (mem_treeCutPredecessors hB).mp hpB
  have hBC' := (mem_treeCutPredecessors hc).mp hBC
  by_cases hxB : x ∈ B
  · apply hBC'.2.2
    apply subset_antisymm hBC'.2.1
    intro y hy
    rcases mem_insert.mp hy with he | hyP
    · exact he.symm ▸ hxB
    · exact hpB'.2.1 _ hyP
  · apply hpB'.2.2
    apply subset_antisymm hpB'.2.1
    intro y hy
    rcases mem_insert.mp (hBC'.2.1 _ hy) with he | hyP
    · exact (hxB (he ▸ hy)).elim
    · exact hyP

theorem IsSetTree.cut_eq_union_predecessors_of_limit {R T C : V} (h : IsSetTree R T)
    (hC : C ∈ treeCutCarrier R T)
    (hl : IsLimitOrdinal (treeNodeHeight (treeCutOrder R T) (treeCutCarrier R T) C)) :
    C = ⋃ˢ treePredecessors (treeCutOrder R T) (treeCutCarrier R T) C := by
  have hd := (mem_treeCutCarrier.mp hC).1
  apply subset_antisymm
  · intro y hy
    have hyT := hd.1 _ hy
    have hD := h.closedPredecessors_mem_cuts hyT
    have hSub : treeClosedPredecessors R T y ⊆ C := fun z hz ↦
      (mem_insert.mp hz).elim (fun he ↦ he.symm ▸ hy) (hd.2 y hy z)
    have hNe : treeClosedPredecessors R T y ≠ C := fun he ↦
      h.cut_isSetTree.not_limitHeight_of_immediate (h.cut_closed_immediate hyT) (he.symm ▸ hl)
    exact mem_sUnion_iff.mpr ⟨treeClosedPredecessors R T y,
      (mem_treeCutPredecessors hC).mpr ⟨hD, hSub, hNe⟩, mem_insert.mpr (Or.inl rfl)⟩
  · intro y hy
    obtain ⟨B, hB, hyB⟩ := mem_sUnion_iff.mp hy
    exact ((mem_treeCutPredecessors hC).mp hB).2.1 y hyB

theorem IsSetTree.cut_limitSeparation {R T : V} (h : IsSetTree R T) :
    HasTreeLimitSeparation (treeCutOrder R T) (treeCutCarrier R T) := by
  intro C hC D hD hl he
  have hh := treeNodeHeight_eq_of_predecessors_eq he
  have hlD := hh ▸ hl
  rw [h.cut_eq_union_predecessors_of_limit hC hl,
    h.cut_eq_union_predecessors_of_limit hD hlD, he]

/-- Every nonempty tree embeds order-isomorphically into a rooted, limit-separated tree. -/
theorem IsSetTree.exists_rooted_limitSeparated_tree {R T : V} (h : IsSetTree R T)
    (hn : T ≠ ∅) :
    ∃ S U : V, IsSetTree S U ∧ HasUniqueTreeRoot S U ∧ HasTreeLimitSeparation S U ∧
      ∃ f ∈ U ^ T, Injective f ∧ ∀ x ∈ T, ∀ y ∈ T,
        (⟨x, y⟩ₖ ∈ R ↔ ⟨f ‘ x, f ‘ y⟩ₖ ∈ S) := by
  have hDef : ℒₛₑₜ-function₁[V] (fun x : V ↦ treeClosedPredecessors R T x) :=
    Language.DefinableFunction₃.comp (F := treeClosedPredecessors)
      inferInstance inferInstance inferInstance
  have hMap : ∀ x ∈ T, treeClosedPredecessors R T x ∈ treeCutCarrier R T :=
    fun _ hx ↦ h.closedPredecessors_mem_cuts hx
  let f := graphOfDefinable T (treeCutCarrier R T) (fun x ↦ treeClosedPredecessors R T x) hDef
  have hf : f ∈ (treeCutCarrier R T) ^ T := graphOfDefinable_mem_function hDef hMap
  have hv (x : V) (hx : x ∈ T) : f ‘ x = treeClosedPredecessors R T x :=
    value_graphOfDefinable hDef hMap hx
  refine ⟨treeCutOrder R T, treeCutCarrier R T, h.cut_isSetTree, h.cut_uniqueRoot hn,
    h.cut_limitSeparation, f, hf, ?_, ?_⟩
  · intro x y B hxB hyB
    obtain ⟨hx, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hxB
    obtain ⟨hy, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hyB
    exact h.closedPredecessors_injective hx hy (he₁.symm.trans he₂)
  · intro x hx y hy
    rw [hv x hx, hv y hy, kpair_mem_treeCutOrder]
    simp only [h.closedPredecessors_mem_cuts hx, h.closedPredecessors_mem_cuts hy, true_and]
    exact (h.closedPredecessors_subset_iff hx hy).symm

/-! ### Countability of cut chains and antichains -/

theorem IsSetTree.cut_chain_union {R T A : V} (h : IsSetTree R T)
    (hA : IsChainOn (treeCutOrder R T) (treeCutCarrier R T) A) : IsChainOn R T (⋃ˢ A) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact (mem_treeCutCarrier.mp (hA.1 _ hC)).1.1 _ hxC
  · intro x hx y hy
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    obtain ⟨D, hD, hyD⟩ := mem_sUnion_iff.mp hy
    rcases hA.2 C hC D hD with hr | hr
    · exact (h.cut_chain (hA.1 _ hD)).2 x ((kpair_mem_treeCutOrder.mp hr).2.2 _ hxC) y hyD
    · exact (h.cut_chain (hA.1 _ hC)).2 x hxC y ((kpair_mem_treeCutOrder.mp hr).2.2 _ hyD)

theorem cut_union_downwardClosed {R T A : V} (hA : A ⊆ treeCutCarrier R T) :
    IsDownwardClosedTreeSubset R T (⋃ˢ A) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact (mem_treeCutCarrier.mp (hA _ hC)).1.1 _ hxC
  · intro x hx y hy
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact mem_sUnion_iff.mpr ⟨C, hC, (mem_treeCutCarrier.mp (hA _ hC)).1.2 x hxC y hy⟩

theorem IsSuslinTree.cut_chain_countable {R T A : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hA : IsChainOn (treeCutOrder R T) (treeCutCarrier R T) A) :
    A ≤# (ω : V) := by
  have hU := h.1.cut_chain_union hA
  have hUd := cut_union_downwardClosed hA.1
  have hUc := h.chain_countable hU
  have hDef : ℒₛₑₜ-function₁[V] (fun y : V ↦ treePredecessors R T y) :=
    Language.DefinableFunction₃.comp (F := treePredecessors)
      inferInstance inferInstance inferInstance
  have hMap : ∀ y ∈ ⋃ˢ A, treePredecessors R T y ∈ ℘ T :=
    fun _ _ ↦ mem_power_iff.mpr fun _ hx ↦ (mem_treePredecessors.mp hx).1
  let q := graphOfDefinable (⋃ˢ A) (℘ T) (fun y ↦ treePredecessors R T y) hDef
  have hq : q ∈ (℘ T) ^ (⋃ˢ A) := graphOfDefinable_mem_function hDef hMap
  have hRange := (hAC.range_cardLE hq).trans hUc
  have hBound : {⋃ˢ A} ∪ range q ≤# (ω : V) := hAC.union_cardLE_of_bound isCardinal_ω
    (subset_refl _) ((IsFinite.singleton _).cardLE_of_omega_subset (subset_refl _)) hRange
  apply (cardLE_of_subset (Y := {⋃ˢ A} ∪ range q) ?_).trans hBound
  intro C hC
  by_cases he : C = ⋃ˢ A
  · exact mem_union_iff.mpr (Or.inl (mem_singleton_iff.mpr he))
  obtain ⟨y, hy, rfl⟩ := h.1.proper_downwardClosed_eq_predecessors hU hUd
    (mem_treeCutCarrier.mp (hA.1 _ hC)).1 (subset_sUnion_of_mem hC) he
  exact mem_union_iff.mpr (Or.inr (mem_range_of_kpair_mem
    (kpair_mem_graphOfDefinable_iff.mpr ⟨hy, hMap y hy, rfl⟩)))

private lemma cut_code_bounds {R T C x : V}
    (hc : C = treePredecessors R T x ∨ C = treeClosedPredecessors R T x) :
    treePredecessors R T x ⊆ C ∧ C ⊆ treeClosedPredecessors R T x := by
  have hi : treePredecessors R T x ⊆ treeClosedPredecessors R T x :=
    fun _ hy ↦ mem_insert.mpr (Or.inr hy)
  rcases hc with rfl | rfl
  · exact ⟨subset_refl _, hi⟩
  · exact ⟨hi, subset_refl _⟩

private lemma cut_code_strict_mono {R T C D x y : V} (h : IsSetTree R T)
    (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) (hr : ⟨x, y⟩ₖ ∈ R)
    (hc : C = treePredecessors R T x ∨ C = treeClosedPredecessors R T x)
    (hd : D = treePredecessors R T y ∨ D = treeClosedPredecessors R T y) : C ⊆ D := by
  have hxy := mem_treePredecessors.mpr ⟨hx, hr, hne⟩
  have hSub : treeClosedPredecessors R T x ⊆ treePredecessors R T y := fun z hz ↦
    (mem_insert.mp hz).elim (fun he ↦ he.symm ▸ hxy) (h.predecessors_subset hy hxy z)
  exact subset_trans (cut_code_bounds hc).2 (subset_trans hSub (cut_code_bounds hd).1)

theorem IsSuslinTree.cut_antichain_countable {R T A : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hA : IsTreeAntichain (treeCutOrder R T) (treeCutCarrier R T) A) :
    A ≤# (ω : V) := by
  obtain ⟨f, hf, hs⟩ := hAC.select_definable_relation A T
    (fun C x ↦ C = treePredecessors R T x ∨ C = treeClosedPredecessors R T x)
    (by zdef) fun _ hC ↦ h.1.cut_cases (hA.1 _ hC)
  have hinj : Injective f := by
    intro C D x hCx hDx
    have hC := (mem_of_mem_functions hf hCx).1
    have hD := (mem_of_mem_functions hf hDx).1
    have hc := hs C hC
    have hd := hs D hD
    rw [value_eq_of_kpair_mem hf hCx] at hc
    rw [value_eq_of_kpair_mem hf hDx] at hd
    by_contra hn
    have ha := hA.2 C hC D hD hn
    rcases hc with hc | hc <;> rcases hd with hd | hd
    · exact hn (hc.trans hd.symm)
    · exact ha.1 (kpair_mem_treeCutOrder.mpr ⟨hA.1 _ hC, hA.1 _ hD,
        hc.symm ▸ hd.symm ▸ (cut_code_bounds (Or.inl rfl)).2⟩)
    · exact ha.2 (kpair_mem_treeCutOrder.mpr ⟨hA.1 _ hD, hA.1 _ hC,
        hd.symm ▸ hc.symm ▸ (cut_code_bounds (Or.inl rfl)).2⟩)
    · exact hn (hc.trans hd.symm)
  have hRange : IsTreeAntichain R T (range f) := by
    refine ⟨range_subset_of_mem_function hf, ?_⟩
    intro x hx y hy hne
    obtain ⟨C, hCx⟩ := mem_range_iff.mp hx
    obtain ⟨D, hDy⟩ := mem_range_iff.mp hy
    have hC := (mem_of_mem_functions hf hCx).1
    have hD := (mem_of_mem_functions hf hDy).1
    have hxT := (mem_of_mem_functions hf hCx).2
    have hyT := (mem_of_mem_functions hf hDy).2
    have hc := hs C hC
    have hd := hs D hD
    rw [value_eq_of_kpair_mem hf hCx] at hc
    rw [value_eq_of_kpair_mem hf hDy] at hd
    have hCD : C ≠ D := fun he ↦ by subst D; exact hne ((IsFunction.of_mem hf).unique hCx hDy)
    have ha := hA.2 C hC D hD hCD
    exact ⟨fun hr ↦ ha.1 (kpair_mem_treeCutOrder.mpr ⟨hA.1 _ hC, hA.1 _ hD,
      cut_code_strict_mono h.1 hxT hyT hne hr hc hd⟩),
      fun hr ↦ ha.2 (kpair_mem_treeCutOrder.mpr ⟨hA.1 _ hD, hA.1 _ hC,
        cut_code_strict_mono h.1 hyT hxT hne.symm hr hd hc⟩)⟩
  exact (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hf, hinj, rfl⟩).le.trans
    (h.antichain_countable hRange)

/-! ### Suslin pruning and normalization stages -/

theorem IsSuslinTree.restriction_of_countable_complement {R T S : V}
    (h : IsSuslinTree R T) (hAC : HasChoice V)
    (hS : IsDownwardClosedTreeSubset R T S) (hc : T \ S ≤# (ω : V)) :
    IsSuslinTree (treeRestrictedOrder R S) S := by
  apply h.restriction_of_heightSup hS.1
  let γ := treePredecessorHeightSup (treeRestrictedOrder R S) S
  have : IsOrdinal γ := (h.1.restriction hS.1).predecessorHeightSup_isOrdinal
  have : IsOrdinal (hartogs (ω : V)) := hartogs_isOrdinal _
  have hγκ : γ ⊆ hartogs (ω : V) := by
    rw [← h.2.1]
    intro α hα
    obtain ⟨δ, hδ, hαδ⟩ := mem_sUnion_iff.mp hα
    obtain ⟨x, hx, rfl⟩ := mem_treeHeightSpectrum.mp hδ
    rw [hS.nodeHeight_eq hx] at hαδ
    exact mem_sUnion_iff.mpr ⟨treeNodeHeight R T x,
      mem_treeHeightSpectrum.mpr ⟨x, hS.1 _ hx, rfl⟩, hαδ⟩
  rcases IsOrdinal.subset_iff.mp hγκ with he | hm
  · exact he
  exfalso
  obtain ⟨β, _, hβc, hBound⟩ := h.countable_height_bound hAC
    (fun _ hx ↦ (mem_sdiff_iff.mp hx).1) hc
  have hU : γ ∪ β ≤# (ω : V) := hAC.union_cardLE_of_bound isCardinal_ω
    (subset_refl _) (cardLE_of_mem_hartogs hm) hβc
  apply hartogs_not_cardLE (ω : V)
  apply (cardLE_of_subset (Y := γ ∪ β) ?_).trans hU
  rw [← h.2.1]
  intro α hα
  obtain ⟨δ, hδ, hαδ⟩ := mem_sUnion_iff.mp hα
  obtain ⟨x, hx, rfl⟩ := mem_treeHeightSpectrum.mp hδ
  by_cases hxS : x ∈ S
  · exact mem_union_iff.mpr (Or.inl (mem_sUnion_iff.mpr
      ⟨treeNodeHeight (treeRestrictedOrder R S) S x,
        mem_treeHeightSpectrum.mpr ⟨x, hxS, rfl⟩, (hS.nodeHeight_eq hxS).symm ▸ hαδ⟩))
  · exact mem_union_iff.mpr (Or.inr (hBound x (mem_sdiff_iff.mpr ⟨hx, hxS⟩) α hαδ))

theorem IsSuslinTree.uncountableCore_isSuslinTree {R T : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) :
    IsSuslinTree (treeRestrictedOrder R (treeUncountableCore R T)) (treeUncountableCore R T) :=
  h.restriction_of_countable_complement hAC h.1.uncountableCore_downwardClosed
    (h.outside_uncountableCore_countable hAC)

theorem HasCountableTreeLevels.countable_of_bounded_height_range {R T A I : V}
    (h : HasCountableTreeLevels R T) (hAC : HasChoice V) (hA : A ⊆ T)
    (hI : I ≤# (ω : V)) (hRange : ∀ x ∈ A, treeNodeHeight R T x ∈ I) :
    A ≤# (ω : V) := by
  have hDef : ℒₛₑₜ-function₁[V] (fun α : V ↦ treeLevel R T α) :=
    Language.DefinableFunction₃.comp (F := treeLevel) inferInstance inferInstance inferInstance
  have hMap : ∀ α ∈ I, treeLevel R T α ∈ ℘ T := fun _ _ ↦ mem_power_iff.mpr sep_subset
  let q := graphOfDefinable I (℘ T) (fun α ↦ treeLevel R T α) hDef
  have hq : q ∈ (℘ T) ^ I := graphOfDefinable_mem_function hDef hMap
  have hv (α : V) (hα : α ∈ I) : q ‘ α = treeLevel R T α := value_graphOfDefinable hDef hMap hα
  have hU : ⋃ˢ range q ≤# (ω : V) := hAC.sUnion_cardLE_of_bound isCardinal_ω
    (subset_refl _) ((hAC.range_cardLE hq).trans hI) fun U hU ↦ by
      obtain ⟨α, hαU⟩ := mem_range_iff.mp hU
      obtain ⟨_, _, rfl⟩ := kpair_mem_graphOfDefinable_iff.mp hαU
      exact h α
  apply (cardLE_of_subset (Y := ⋃ˢ range q) ?_).trans hU
  intro x hx
  have hi := hRange x hx
  exact mem_sUnion_iff.mpr ⟨q ‘ (treeNodeHeight R T x), value_mem_range hq hi,
    (hv _ hi).symm ▸ mem_treeLevel.mpr ⟨hA _ hx, rfl⟩⟩

theorem IsSuslinTree.countable_of_height_range {R T A I : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hA : A ⊆ T) (hI : I ≤# (ω : V))
    (hRange : ∀ x ∈ A, treeNodeHeight R T x ∈ I) : A ≤# (ω : V) :=
  h.countable_levels.countable_of_bounded_height_range hAC hA hI hRange

theorem HasChoice.succ_countable (hAC : HasChoice V) {α : V} (hc : α ≤# (ω : V)) :
    succ α ≤# (ω : V) := by
  have he : succ α = {α} ∪ α := by ext z; simp [mem_succ_iff]
  rw [he]
  exact hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
    ((IsFinite.singleton α).cardLE_of_omega_subset (subset_refl _)) hc

theorem IsSuslinTree.exists_node_above_height {R T A α : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hA : A ⊆ T) (hn : ¬ A ≤# (ω : V))
    (hα : IsOrdinal α) (hc : α ≤# (ω : V)) :
    ∃ x ∈ A, α ∈ treeNodeHeight R T x := by
  by_contra hh
  push Not at hh
  apply hn
  apply h.countable_of_height_range hAC hA (hAC.succ_countable hc)
  intro x hx
  have : IsOrdinal α := hα
  have : IsOrdinal (treeNodeHeight R T x) := (h.1.nodeHeight_spec (hA _ hx)).1
  rcases IsOrdinal.mem_trichotomy (treeNodeHeight R T x) α with hm | he | hm
  · exact mem_succ_iff.mpr (Or.inr hm)
  · exact mem_succ_iff.mpr (Or.inl he)
  · exact (hh x hx hm).elim

theorem IsSuslinTree.core_upperCone_uncountable {R T x : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hx : x ∈ treeUncountableCore R T) :
    ¬ treeUpperCone R T x ∩ treeUncountableCore R T ≤# (ω : V) := by
  intro hc
  apply (mem_treeUncountableCore.mp hx).2
  have hb := h.outside_uncountableCore_countable hAC
  have hU := hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _) hc hb
  apply (cardLE_of_subset (Y := (treeUpperCone R T x ∩ treeUncountableCore R T) ∪
    (T \ treeUncountableCore R T)) ?_).trans hU
  intro y hy
  by_cases hyS : y ∈ treeUncountableCore R T
  · exact mem_union_iff.mpr (Or.inl (mem_inter_iff.mpr ⟨hy, hyS⟩))
  · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨(mem_treeUpperCone.mp hy).1, hyS⟩))

theorem IsSuslinTree.uncountableCore_levelExtensions {R T : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) :
    HasTreeLevelExtensions (treeRestrictedOrder R (treeUncountableCore R T))
      (treeUncountableCore R T) := by
  have hd := h.1.uncountableCore_downwardClosed
  intro x hx α hα hlt
  obtain ⟨v, hv, hαeq⟩ := mem_treeHeightSpectrum.mp hα
  rw [hd.nodeHeight_eq hv] at hαeq
  rw [hd.nodeHeight_eq hx] at hlt
  have hαord : IsOrdinal α := hαeq ▸ (h.1.nodeHeight_spec (hd.1 _ hv)).1
  have hαc : α ≤# (ω : V) := hαeq ▸ h.nodeHeight_countable (hd.1 _ hv)
  obtain ⟨z, hz, hαz⟩ := h.exists_node_above_height hAC
    (fun _ hy ↦ (mem_treeUpperCone.mp (mem_inter_iff.mp hy).1).1)
    (h.core_upperCone_uncountable hAC hx) hαord hαc
  have hz' := mem_inter_iff.mp hz
  have hzT := (mem_treeUpperCone.mp hz'.1).1
  have hxzR := (mem_treeUpperCone.mp hz'.1).2
  have hxzNe : x ≠ z := fun he ↦ by subst z; exact mem_asymm hlt hαz
  have hxz := mem_treePredecessors.mpr ⟨hd.1 _ hx, hxzR, hxzNe⟩
  obtain ⟨y, ⟨hyz, hyHeight⟩, _⟩ := h.1.existsUnique_predecessor_at_height hzT hαz
  have hyS := hd.2 z hz'.2 y hyz
  have hyT := hd.1 y hyS
  have hxyNe : x ≠ y := fun he ↦ by subst y; rw [hyHeight] at hlt; exact mem_irrefl α hlt
  have hxyR : ⟨x, y⟩ₖ ∈ R := by
    rcases (h.1.predecessors_chain hzT).2 x hxz y hyz with hr | hr
    · exact hr
    · have hh := h.1.nodeHeight_mem (hd.1 _ hx)
        (mem_treePredecessors.mpr ⟨hyT, hr, hxyNe.symm⟩)
      rw [hyHeight] at hh
      exact (mem_asymm hlt hh).elim
  exact ⟨y, mem_treeLevel.mpr ⟨hyS, (hd.nodeHeight_eq hyS).trans hyHeight⟩,
    mem_treePredecessors.mpr ⟨hx, kpair_mem_treeRestrictedOrder.mpr ⟨hxyR, hx, hyS⟩, hxyNe⟩⟩

theorem IsSuslinTree.uncountableCore_incomparableExtensions {R T x : V}
    (h : IsSuslinTree R T) (hAC : HasChoice V) (hx : x ∈ treeUncountableCore R T) :
    ∃ y ∈ treeUncountableCore R T, ∃ z ∈ treeUncountableCore R T,
      ⟨x, y⟩ₖ ∈ R ∧ ⟨x, z⟩ₖ ∈ R ∧ ⟨y, z⟩ₖ ∉ R ∧ ⟨z, y⟩ₖ ∉ R := by
  by_contra hn
  apply h.core_upperCone_uncountable hAC hx
  apply h.chain_countable
  refine ⟨fun _ hy ↦ (mem_treeUpperCone.mp (mem_inter_iff.mp hy).1).1, ?_⟩
  intro y hy z hz
  have hy' := mem_inter_iff.mp hy
  have hz' := mem_inter_iff.mp hz
  by_cases hyz : ⟨y, z⟩ₖ ∈ R
  · exact Or.inl hyz
  · right
    by_contra hzy
    exact hn ⟨y, hy'.2, z, hz'.2, (mem_treeUpperCone.mp hy'.1).2,
      (mem_treeUpperCone.mp hz'.1).2, hyz, hzy⟩

/-- First normalization stage: a downward-closed Suslin subtree with level extensions. -/
theorem IsSuslinTree.exists_pruned_subtree {R T : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) :
    ∃ S, IsDownwardClosedTreeSubset R T S ∧ T \ S ≤# (ω : V) ∧
      IsSuslinTree (treeRestrictedOrder R S) S ∧
      HasCountableTreeLevels (treeRestrictedOrder R S) S ∧
      HasTreeLevelExtensions (treeRestrictedOrder R S) S := by
  have hp := h.uncountableCore_isSuslinTree hAC
  exact ⟨treeUncountableCore R T, h.1.uncountableCore_downwardClosed,
    h.outside_uncountableCore_countable hAC, hp, hp.countable_levels,
    h.uncountableCore_levelExtensions hAC⟩

theorem IsSuslinTree.heightSpectrum_eq_hartogs {R T : V} (h : IsSuslinTree R T) :
    treeHeightSpectrum R T = hartogs (ω : V) := by
  ext α
  constructor
  · intro hα
    obtain ⟨x, hx, rfl⟩ := mem_treeHeightSpectrum.mp hα
    exact mem_hartogs_of_isOrdinal (h.1.nodeHeight_spec hx).1 (h.nodeHeight_countable hx)
  · intro hα
    rw [← h.2.1] at hα
    obtain ⟨β, hβ, hαβ⟩ := mem_sUnion_iff.mp hα
    obtain ⟨x, hx, rfl⟩ := mem_treeHeightSpectrum.mp hβ
    obtain ⟨y, ⟨hy, he⟩, _⟩ := h.1.existsUnique_predecessor_at_height hx hαβ
    exact mem_treeHeightSpectrum.mpr ⟨y, (mem_treePredecessors.mp hy).1, he.symm⟩

theorem IsSuslinTree.carrier_nonempty {R T : V} (h : IsSuslinTree R T) : T ≠ ∅ := by
  intro he
  apply hartogs_not_cardLE (ω : V)
  apply cardLE_of_subset
  rw [← h.2.1]
  intro α hα
  obtain ⟨β, hβ, _⟩ := mem_sUnion_iff.mp hα
  obtain ⟨x, hx, _⟩ := mem_treeHeightSpectrum.mp hβ
  rw [he] at hx
  simp at hx

theorem IsSetTree.cut_open_height {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    treeNodeHeight (treeCutOrder R T) (treeCutCarrier R T) (treePredecessors R T x) =
      treeNodeHeight R T x := by
  obtain ⟨ho, f, hf⟩ := h.nodeHeight_spec hx
  have hp := h.predecessors_mem_cuts hx
  obtain ⟨g, hg⟩ := h.cut_predecessor_iso hp
  have hi : IsOrderIso (memRelOn (treeNodeHeight R T x)) (treeNodeHeight R T x)
      (treePredecessorOrder (treeCutOrder R T) (treeCutCarrier R T) (treePredecessors R T x))
      (treePredecessors (treeCutOrder R T) (treeCutCarrier R T) (treePredecessors R T x))
      (compose f g) := hf.comp hg
  have hw := h.cut_isSetTree.2 _ hp
  have he := (wellOrderTypeVal_eq_iff_isOrderIso hw).mpr ⟨ho, _, hi⟩
  simpa only [treeNodeHeight, wellOrderTypeValTotal_of_wellOrderOn hw] using he.symm

theorem IsSuslinTree.cut_isSuslinTree {R T : V} (h : IsSuslinTree R T) (hAC : HasChoice V) :
    IsSuslinTree (treeCutOrder R T) (treeCutCarrier R T) := by
  refine ⟨h.1.cut_isSetTree, ?_, fun _ hc ↦ h.cut_chain_countable hAC hc,
    fun _ ha ↦ h.cut_antichain_countable hAC ha⟩
  apply subset_antisymm
  · intro α hα
    obtain ⟨β, hβ, hαβ⟩ := mem_sUnion_iff.mp hα
    obtain ⟨C, hC, rfl⟩ := mem_treeHeightSpectrum.mp hβ
    obtain ⟨ho, _, hf⟩ := h.1.cut_isSetTree.nodeHeight_spec hC
    have hc := h.cut_chain_countable hAC (h.1.cut_isSetTree.predecessors_chain hC)
    have hh := mem_hartogs_of_isOrdinal ho ((CardEQ.of_bijective hf.bijective).le.trans hc)
    exact (hartogs_isOrdinal (ω : V)).transitive _ hh _ hαβ
  · rw [← h.2.1]
    intro α hα
    obtain ⟨β, hβ, hαβ⟩ := mem_sUnion_iff.mp hα
    obtain ⟨x, hx, rfl⟩ := mem_treeHeightSpectrum.mp hβ
    exact mem_sUnion_iff.mpr ⟨treeNodeHeight (treeCutOrder R T) (treeCutCarrier R T)
      (treePredecessors R T x), mem_treeHeightSpectrum.mpr
        ⟨treePredecessors R T x, h.1.predecessors_mem_cuts hx, rfl⟩,
      (h.1.cut_open_height hx).symm ▸ hαβ⟩

theorem IsSuslinTree.cut_levelExtensions {R T : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T) :
    HasTreeLevelExtensions (treeCutOrder R T) (treeCutCarrier R T) := by
  have hNew := h.cut_isSuslinTree hAC
  intro C hC α hα hlt
  have hακ : α ∈ hartogs (ω : V) := hNew.heightSpectrum_eq_hartogs ▸ hα
  have hαord := (hartogs_isOrdinal (ω : V)).of_mem hακ
  have hαOld : α ∈ treeHeightSpectrum R T := h.heightSpectrum_eq_hartogs.symm ▸ hακ
  obtain ⟨x, hx, hCode⟩ := h.1.cut_cases hC
  have hxα : treeNodeHeight R T x ∈ α := by
    rcases hCode with he | he
    · rw [he, h.1.cut_open_height hx] at hlt
      exact hlt
    · have hh := hNew.1.nodeHeight_mem (h.1.closedPredecessors_mem_cuts hx)
        (h.1.cut_closed_immediate hx).2.2.1
      rw [h.1.cut_open_height hx, ← he] at hh
      exact hαord.transitive _ hlt _ hh
  obtain ⟨y, hy, hxy⟩ := hext x hx α hαOld hxα
  have hy' := mem_treeLevel.mp hy
  have hP := h.1.predecessors_mem_cuts hy'.1
  have hPHeight : treeNodeHeight (treeCutOrder R T) (treeCutCarrier R T)
      (treePredecessors R T y) = α := (h.1.cut_open_height hy'.1).trans hy'.2
  have hSub : C ⊆ treePredecessors R T y := by
    rcases hCode with rfl | rfl
    · exact h.1.predecessors_subset hy'.1 hxy
    · intro z hz
      exact (mem_insert.mp hz).elim (fun he ↦ he.symm ▸ hxy) (h.1.predecessors_subset hy'.1 hxy z)
  have hNe : C ≠ treePredecessors R T y := fun he ↦ by
    rw [he, hPHeight] at hlt
    exact mem_irrefl α hlt
  exact ⟨treePredecessors R T y, mem_treeLevel.mpr ⟨hP, hPHeight⟩,
    (mem_treeCutPredecessors hP).mpr ⟨hC, hSub, hNe⟩⟩

/-- Second normalization stage: a rooted, limit-separated Suslin tree with level extensions. -/
theorem IsSuslinTree.exists_rooted_separated_substitute {R T : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) :
    ∃ S U : V, IsSuslinTree S U ∧ HasUniqueTreeRoot S U ∧ HasCountableTreeLevels S U ∧
      HasTreeLevelExtensions S U ∧ HasTreeLimitSeparation S U := by
  have hp := h.uncountableCore_isSuslinTree hAC
  have hn := hp.cut_isSuslinTree hAC
  exact ⟨_, _, hn, hp.1.cut_uniqueRoot hp.carrier_nonempty, hn.countable_levels,
    hp.cut_levelExtensions hAC (h.uncountableCore_levelExtensions hAC), hp.1.cut_limitSeparation⟩

/-! ### Uncountable Suslin criterion and Dushnik–Miller infinite antichains -/

/-- An uncountable tree with countable chains and antichains has height `ω₁` and is Suslin. -/
theorem IsSetTree.isSuslinTree_of_uncountable {R T : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hn : ¬ T ≤# (ω : V))
    (hChains : ∀ C, IsChainOn R T C → C ≤# (ω : V))
    (hAntichains : ∀ A, IsTreeAntichain R T A → A ≤# (ω : V)) : IsSuslinTree R T := by
  have hLevels : HasCountableTreeLevels R T := fun α ↦ hAntichains _ (h.level_antichain α)
  have hSmall : ∀ x ∈ T, treeNodeHeight R T x ∈ hartogs (ω : V) := fun x hx ↦ by
    obtain ⟨ho, _, hf⟩ := h.nodeHeight_spec hx
    exact mem_hartogs_of_isOrdinal ho
      ((CardEQ.of_bijective hf.bijective).le.trans (hChains _ (h.predecessors_chain hx)))
  let γ := treePredecessorHeightSup R T
  have : IsOrdinal γ := h.predecessorHeightSup_isOrdinal
  have : IsOrdinal (hartogs (ω : V)) := hartogs_isOrdinal _
  have hBound : γ ⊆ hartogs (ω : V) := by
    intro α hα
    obtain ⟨β, hβ, hαβ⟩ := mem_sUnion_iff.mp hα
    obtain ⟨x, hx, rfl⟩ := mem_treeHeightSpectrum.mp hβ
    exact (hartogs_isOrdinal (ω : V)).transitive _ (hSmall x hx) _ hαβ
  have hHeight : γ = hartogs (ω : V) := by
    rcases IsOrdinal.subset_iff.mp hBound with heq | hlt
    · exact heq
    exfalso
    apply hn
    apply hLevels.countable_of_bounded_height_range hAC (subset_refl _)
      (hAC.succ_countable (cardLE_of_mem_hartogs hlt))
    intro x hx
    have : IsOrdinal (treeNodeHeight R T x) := (h.nodeHeight_spec hx).1
    have hh : treeNodeHeight R T x ⊆ γ := fun α hα ↦
      mem_sUnion_iff.mpr ⟨treeNodeHeight R T x, mem_treeHeightSpectrum.mpr ⟨x, hx, rfl⟩, hα⟩
    rcases IsOrdinal.subset_iff.mp hh with heq | hlt
    · exact mem_succ_iff.mpr (Or.inl heq)
    · exact mem_succ_iff.mpr (Or.inr hlt)
  exact ⟨h, hHeight, hChains, hAntichains⟩

theorem IsPartialOrderOn.pair_chain_iff {R T x y : V} (h : IsPartialOrderOn R T)
    (hx : x ∈ T) (hy : y ∈ T) :
    IsChainOn R T (insert x ({y} : V)) ↔ ⟨x, y⟩ₖ ∈ R ∨ ⟨y, x⟩ₖ ∈ R := by
  constructor
  · exact fun hc ↦ hc.2 x (by simp) y (by simp)
  · intro hr
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases (show z = x ∨ z = y by simpa only [mem_insert, mem_singleton_iff] using hz)
        with rfl | rfl
      · exact hx
      · exact hy
    · intro u hu v hv
      have hu' : u = x ∨ u = y := by simpa only [mem_insert, mem_singleton_iff] using hu
      have hv' : v = x ∨ v = y := by simpa only [mem_insert, mem_singleton_iff] using hv
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact Or.inl (h.2.1 _ hx)
      · exact hr
      · exact hr.symm
      · exact Or.inl (h.2.1 _ hy)

/-- By Erdős–Dushnik–Miller, every uncountable subset of a Suslin tree contains a countably
infinite antichain. -/
theorem IsSuslinTree.exists_omega_antichain {R T A : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hA : A ⊆ T) (hn : ¬ A ≤# (ω : V)) :
    ∃ H, H ⊆ A ∧ H ≋ (ω : V) ∧ IsTreeAntichain R T H := by
  have hInf : ¬ IsFinite A := fun hf ↦ hn (hf.cardLE_of_omega_subset (subset_refl _))
  let C := sep (subsetsOfCardinality A 2) (fun p ↦ IsChainOn R T p) (by zdef)
  have hp : IsTwoColorPairPartition A C (subsetsOfCardinality A 2 \ C) :=
    IsTwoColorPairPartition.of_subset sep_subset
  rcases hAC.asymmetric_pair_partition_of_infinite hInf C (subsetsOfCardinality A 2 \ C) hp with
    ⟨H, hH, hSize, hHom⟩ | ⟨H, hH, hSize, hHom⟩
  · have hc : IsChainOn R T H := by
      refine ⟨subset_trans hH hA, ?_⟩
      intro x hx y hy
      by_cases he : x = y
      · subst y
        exact Or.inl (h.1.1.2.1 x (hA _ (hH _ hx)))
      have hpair := hHom _ (pair_mem_subsetsOfCardinality_two hx hy he)
      exact (h.1.1.pair_chain_iff (hA _ (hH _ hx)) (hA _ (hH _ hy))).mp
        (mem_sep_iff.mp hpair).2
    exact (hn (hSize.ge.trans (h.chain_countable hc))).elim
  · refine ⟨H, hH, hSize, subset_trans hH hA, ?_⟩
    intro x hx y hy hne
    have hpH := pair_mem_subsetsOfCardinality_two hx hy hne
    have hnot := (mem_sdiff_iff.mp (hHom _ hpH)).2
    have hnotChain : ¬ IsChainOn R T (insert x ({y} : V)) := fun hc ↦
      hnot (mem_sep_iff.mpr ⟨pair_mem_subsetsOfCardinality_two (hH _ hx) (hH _ hy) hne, hc⟩)
    have hi := h.1.1.pair_chain_iff (hA _ (hH _ hx)) (hA _ (hH _ hy))
    exact ⟨fun hr ↦ hnotChain (hi.mpr (Or.inl hr)), fun hr ↦ hnotChain (hi.mpr (Or.inr hr))⟩

theorem IsSuslinTree.upperCone_uncountable_of_levelExtensions {R T x : V}
    (h : IsSuslinTree R T) (hAC : HasChoice V) (hext : HasTreeLevelExtensions R T)
    (hx : x ∈ T) : ¬ treeUpperCone R T x ≤# (ω : V) := by
  intro hc
  obtain ⟨β, hβ, hβc, hBound⟩ := h.countable_height_bound hAC
    (fun _ hy ↦ (mem_treeUpperCone.mp hy).1) hc
  have : IsOrdinal β := hβ
  have : IsOrdinal (treeNodeHeight R T x) := (h.1.nodeHeight_spec hx).1
  have hsκ := mem_hartogs_of_isOrdinal (IsOrdinal.succ (α := β)) (hAC.succ_countable hβc)
  have hSpec : succ β ∈ treeHeightSpectrum R T := h.heightSpectrum_eq_hartogs.symm ▸ hsκ
  have hxβ := hBound x (mem_treeUpperCone.mpr ⟨hx, h.1.1.2.1 x hx⟩)
  have hxs : treeNodeHeight R T x ∈ succ β := mem_succ_iff.mpr (IsOrdinal.subset_iff.mp hxβ)
  obtain ⟨y, hy, hxy⟩ := hext x hx _ hSpec hxs
  have hy' := mem_treeLevel.mp hy
  have hyB := hBound y (mem_treeUpperCone.mpr ⟨hy'.1, (mem_treePredecessors.mp hxy).2.1⟩)
  rw [hy'.2] at hyB
  exact mem_irrefl β (hyB _ (mem_succ_self β))

end FFL.FirstOrder.SetTheory
