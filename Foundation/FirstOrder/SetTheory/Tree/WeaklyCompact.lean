module

public import Foundation.FirstOrder.SetTheory.Club.SmallSubset
public import Foundation.FirstOrder.SetTheory.Partition.DeltaSystem
public import Foundation.FirstOrder.SetTheory.Partition.ErdosRado
public import Foundation.FirstOrder.SetTheory.Tree.Aronszajn

/-!
# Weakly Compact Cardinals and the Tree Property

This file proves the tree-property characterization of weakly compact cardinals in `ZFC`:
- `κ`-trees (`IsCardinalTree`), bounded-height slices (`treeBelowHeight`), and large-cone nodes
  (`treeConeWithin`, `largeTreeCones`, `IsCardinalTree.largeCones_cardEQ`);
- the tree property (`HasTreeProperty`) and its deduction from weak compactness via the
  lexicographic cone-agreement pair coloring (`TreeConeLT`, `treeConeAgreementPairs`,
  `IsWeaklyCompact.hasTreeProperty`);
- the converse for inaccessible cardinals with the tree property: pair-color profile trees
  (`pairColorNodes_isCardinalTree`), full profile branches
  (`HasTreeProperty.exists_realized_pairProfile`), homogeneous sets for `< κ`-many colors
  (`IsInaccessible.partitionRelation_pairs_of_treeProperty`), and the equivalence
  `isWeaklyCompact_iff_inaccessible_treeProperty`.

## References
- [Jec03], Theorem 9.21 (Weakly Compact Cardinals and the Tree Property).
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

/-! ### Cardinal trees and large cones -/

/-- A `κ`-tree has levels indexed by `κ`, each of cardinality strictly below `κ`. -/
def IsCardinalTree (R T κ : V) : Prop :=
  IsCardinal κ ∧ IsSetTree R T ∧ treeHeightSpectrum R T = κ ∧
    ∀ α ∈ κ, treeLevel R T α <# κ

instance IsCardinalTree.definable : ℒₛₑₜ-relation₃[V] IsCardinalTree := by
  unfold IsCardinalTree
  zdef

theorem IsCardinalTree.height_mem {R T κ x : V} (h : IsCardinalTree R T κ) (hx : x ∈ T) :
    treeNodeHeight R T x ∈ κ :=
  h.2.2.1 ▸ mem_treeHeightSpectrum.mpr ⟨x, hx, rfl⟩

theorem IsCardinalTree.level_nonempty {R T κ α : V} (h : IsCardinalTree R T κ) (hα : α ∈ κ) :
    IsNonempty (treeLevel R T α) := by
  obtain ⟨x, hx, he⟩ := mem_treeHeightSpectrum.mp (h.2.2.1.symm ▸ hα)
  exact ⟨x, mem_treeLevel.mpr ⟨hx, he.symm⟩⟩

/-- The carrier of a `κ`-tree has cardinality `κ` (without requiring regularity). -/
theorem IsCardinalTree.carrier_cardEQ {R T κ : V} (h : IsCardinalTree R T κ)
    (hAC : HasChoice V) (hω : (ω : V) ⊆ κ) : T ≋ κ := by
  have hqDef : ℒₛₑₜ-function₁[V] (fun α ↦ treeLevel R T α) := by zdef
  have hqMap : ∀ α ∈ κ, treeLevel R T α ∈ ℘ T := fun _ _ ↦ mem_power_iff.mpr sep_subset
  let q := graphOfDefinable κ (℘ T) (fun α ↦ treeLevel R T α) hqDef
  have hq : q ∈ (℘ T) ^ κ := graphOfDefinable_mem_function hqDef hqMap
  have hv (α : V) (hα : α ∈ κ) : q ‘ α = treeLevel R T α := value_graphOfDefinable hqDef hqMap hα
  have hU : ⋃ˢ range q ≤# κ := hAC.sUnion_cardLE_of_bound h.1 hω (hAC.range_cardLE hq) fun A hA ↦ by
    obtain ⟨α, hαA⟩ := mem_range_iff.mp hA
    obtain ⟨hα, _, hEq⟩ := kpair_mem_graphOfDefinable_iff.mp hαA
    exact hEq ▸ (h.2.2.2 α hα).1
  have hUpper : T ≤# κ := (cardLE_of_subset (Y := ⋃ˢ range q) fun x hx ↦ by
    have hm := h.height_mem hx
    exact mem_sUnion_iff.mpr ⟨q ‘ (treeNodeHeight R T x), value_mem_range hq hm,
      (hv _ hm).symm ▸ mem_treeLevel.mpr ⟨hx, rfl⟩⟩).trans hU
  have heDef : ℒₛₑₜ-function₁[V] (fun x ↦ treeNodeHeight R T x) := by zdef
  have heMap : ∀ x ∈ T, treeNodeHeight R T x ∈ κ := fun _ hx ↦ h.height_mem hx
  let e := graphOfDefinable T κ (fun x ↦ treeNodeHeight R T x) heDef
  have he : e ∈ κ ^ T := graphOfDefinable_mem_function heDef heMap
  have hr : range e = κ := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro α hα
    obtain ⟨x, hx⟩ := h.level_nonempty hα
    have hh := mem_treeLevel.mp hx
    exact mem_range_of_kpair_mem
      (kpair_mem_graphOfDefinable_iff.mpr ⟨hh.1, hα, hh.2.symm⟩)
  exact ⟨hUpper, hAC.cardLE_of_surjective he hr⟩

/-- Nodes of `(T, R)` of height strictly below `α`. -/
noncomputable def treeBelowHeight (R T α : V) : V :=
  sep T (fun x ↦ treeNodeHeight R T x ∈ α) (by zdef)

@[simp] theorem mem_treeBelowHeight {R T α x : V} :
    x ∈ treeBelowHeight R T α ↔ x ∈ T ∧ treeNodeHeight R T x ∈ α := mem_sep_iff

instance treeBelowHeight.definable : ℒₛₑₜ-function₃[V] treeBelowHeight := by
  have hd : ℒₛₑₜ-relation₄[V] (fun B R T α ↦ ∀ x,
    x ∈ B ↔ x ∈ T ∧ treeNodeHeight R T x ∈ α) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = treeBelowHeight (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_treeBelowHeight]

theorem IsCardinalTree.belowHeight_small {R T κ α : V} (h : IsCardinalTree R T κ)
    (hAC : HasChoice V) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) (hα : α ∈ κ) :
    treeBelowHeight R T α <# κ := by
  have hαs : α <# κ := ⟨cardLE_of_subset (h.1.1.transitive _ hα),
    fun hc ↦ h.1.2 α hα ⟨cardLE_of_subset (h.1.1.transitive _ hα), hc⟩⟩
  have hqDef : ℒₛₑₜ-function₁[V] (fun β ↦ treeLevel R T β) := by zdef
  have hqMap : ∀ β ∈ α, treeLevel R T β ∈ ℘ T := fun _ _ ↦ mem_power_iff.mpr sep_subset
  let q := graphOfDefinable α (℘ T) (fun β ↦ treeLevel R T β) hqDef
  have hq : q ∈ (℘ T) ^ α := graphOfDefinable_mem_function hqDef hqMap
  have hqc := hAC.range_cardLE hq
  have hU := hAC.sUnion_cardLT_of_regular h.1 hr hω
    (H := range q) ⟨hqc.trans hαs.1, fun hc ↦ hαs.2 (hc.trans hqc)⟩ fun A hA ↦ by
      obtain ⟨β, hβA⟩ := mem_range_iff.mp hA
      obtain ⟨hβ, _, hEq⟩ := kpair_mem_graphOfDefinable_iff.mp hβA
      exact hEq ▸ h.2.2.2 β (h.1.1.transitive _ hα _ hβ)
  have hs : treeBelowHeight R T α ⊆ ⋃ˢ range q := fun x hx ↦ by
    obtain ⟨hx, hh⟩ := mem_treeBelowHeight.mp hx
    exact mem_sUnion_iff.mpr ⟨treeLevel R T (treeNodeHeight R T x),
      mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hh, hqMap _ hh, rfl⟩),
      mem_treeLevel.mpr ⟨hx, rfl⟩⟩
  exact ⟨(cardLE_of_subset hs).trans hU.1, fun hc ↦ hU.2 (hc.trans (cardLE_of_subset hs))⟩

/-- Weak compactness transfers its pair partition property to the tree carrier. -/
theorem IsWeaklyCompact.tree_partition_relation {κ R T : V} (hw : IsWeaklyCompact κ)
    (h : IsCardinalTree R T κ) (hAC : HasChoice V) :
    HasAsymmetricPairPartitionRelation T κ κ :=
  hw.2.2.of_cardLE (h.carrier_cardEQ hAC (hw.1.1.transitive _ hw.2.1)).ge

/-- The members of `H` extending `x` in the reflexive order `R`. -/
noncomputable def treeConeWithin (R H x : V) : V := sep H (fun y ↦ ⟨x, y⟩ₖ ∈ R) (by zdef)

@[simp] theorem mem_treeConeWithin {R H x y : V} :
    y ∈ treeConeWithin R H x ↔ y ∈ H ∧ ⟨x, y⟩ₖ ∈ R := mem_sep_iff

instance treeConeWithin.definable : ℒₛₑₜ-function₃[V] treeConeWithin := by
  have hd : ℒₛₑₜ-relation₄[V] (fun C R H x ↦ ∀ y, y ∈ C ↔ y ∈ H ∧ ⟨x, y⟩ₖ ∈ R) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = treeConeWithin (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_treeConeWithin]

/-- Nodes whose cones within `H` have cardinality at least `κ`. -/
noncomputable def largeTreeCones (R T H κ : V) : V :=
  sep T (fun x ↦ κ ≤# treeConeWithin R H x) (by zdef)

@[simp] theorem mem_largeTreeCones {R T H κ x : V} :
    x ∈ largeTreeCones R T H κ ↔ x ∈ T ∧ κ ≤# treeConeWithin R H x := mem_sep_iff

instance largeTreeCones.definable : ℒₛₑₜ-function₄[V] largeTreeCones := by
  have hd : ℒₛₑₜ-relation₅[V] (fun D R T H κ ↦ ∀ x,
    x ∈ D ↔ x ∈ T ∧ κ ≤# treeConeWithin R H x) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = largeTreeCones (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_largeTreeCones]

theorem IsCardinalTree.largeCone_at_level {R T H κ α : V} (h : IsCardinalTree R T κ)
    (hAC : HasChoice V) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hH : H ⊆ T) (hSize : H ≋ κ) (hα : α ∈ κ) :
    ∃ x ∈ treeLevel R T α, κ ≤# treeConeWithin R H x := by
  by_contra hn
  have hqDef : ℒₛₑₜ-function₁[V] (fun x ↦ treeConeWithin R H x) := by zdef
  have hqMap : ∀ x ∈ treeLevel R T α, treeConeWithin R H x ∈ ℘ H :=
    fun _ _ ↦ mem_power_iff.mpr sep_subset
  let q := graphOfDefinable (treeLevel R T α) (℘ H) (fun x ↦ treeConeWithin R H x) hqDef
  have hq : q ∈ (℘ H) ^ treeLevel R T α := graphOfDefinable_mem_function hqDef hqMap
  have hL := h.2.2.2 α hα
  have hqc := hAC.range_cardLE hq
  have hU := hAC.sUnion_cardLT_of_regular h.1 hr hω (H := range q)
    ⟨hqc.trans hL.1, fun hc ↦ hL.2 (hc.trans hqc)⟩ fun A hA ↦ by
      obtain ⟨x, hxA⟩ := mem_range_iff.mp hA
      obtain ⟨hx, _, hEq⟩ := kpair_mem_graphOfDefinable_iff.mp hxA
      rw [hEq]
      exact ⟨(cardLE_of_subset (show treeConeWithin R H x ⊆ H from sep_subset)).trans hSize.le,
        fun hc ↦ hn ⟨x, hx, hc⟩⟩
  have hSmall := hAC.union_cardLT (h.1.1.transitive _ hω)
    (h.belowHeight_small hAC hr hω hα) hU
  have hCover : H ⊆ treeBelowHeight R T α ∪ ⋃ˢ range q := by
    intro y hy
    have : IsOrdinal (treeNodeHeight R T y) := (h.2.1.nodeHeight_spec (hH y hy)).1
    have : IsOrdinal α := h.1.1.of_mem hα
    rcases IsOrdinal.mem_trichotomy (treeNodeHeight R T y) α with hlt | he | hgt
    · exact mem_union_iff.mpr (Or.inl (mem_treeBelowHeight.mpr ⟨hH y hy, hlt⟩))
    · have hyL := mem_treeLevel.mpr ⟨hH y hy, he⟩
      exact mem_union_iff.mpr (Or.inr (mem_sUnion_iff.mpr ⟨treeConeWithin R H y,
        mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hyL, hqMap _ hyL, rfl⟩),
        mem_treeConeWithin.mpr ⟨hy, h.2.1.1.2.1 y (hH y hy)⟩⟩))
    · obtain ⟨x, hx, _⟩ := h.2.1.existsUnique_predecessor_at_height (hH y hy) hgt
      have hxP := mem_treePredecessors.mp hx.1
      have hxL := mem_treeLevel.mpr ⟨hxP.1, hx.2⟩
      exact mem_union_iff.mpr (Or.inr (mem_sUnion_iff.mpr ⟨treeConeWithin R H x,
        mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hxL, hqMap _ hxL, rfl⟩),
        mem_treeConeWithin.mpr ⟨hy, hxP.2.1⟩⟩))
  exact hSmall.2 (hSize.ge.trans (cardLE_of_subset hCover))

theorem IsCardinalTree.largeCones_cardEQ {R T H κ : V} (h : IsCardinalTree R T κ)
    (hAC : HasChoice V) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hH : H ⊆ T) (hSize : H ≋ κ) : largeTreeCones R T H κ ≋ κ := by
  let D := largeTreeCones R T H κ
  have hD : D ⊆ T := sep_subset
  have hqDef : ℒₛₑₜ-function₁[V] (fun x ↦ treeNodeHeight R T x) := by zdef
  have hqMap : ∀ x ∈ D, treeNodeHeight R T x ∈ κ := fun x hx ↦ h.height_mem (hD x hx)
  let q := graphOfDefinable D κ (fun x ↦ treeNodeHeight R T x) hqDef
  have hq : q ∈ κ ^ D := graphOfDefinable_mem_function hqDef hqMap
  have hrange : range q = κ := by
    apply subset_antisymm (range_subset_of_mem_function hq)
    intro α hα
    obtain ⟨x, hx, hc⟩ := h.largeCone_at_level hAC hr hω hH hSize hα
    have hx' := mem_treeLevel.mp hx
    have hxD : x ∈ D := mem_largeTreeCones.mpr ⟨hx'.1, hc⟩
    exact mem_range_of_kpair_mem
      (kpair_mem_graphOfDefinable_iff.mpr ⟨hxD, hα, hx'.2.symm⟩)
  exact ⟨(cardLE_of_subset hD).trans (h.carrier_cardEQ hAC (h.1.1.transitive _ hω)).le,
    hAC.cardLE_of_surjective hq hrange⟩

theorem IsCardinalTree.chain_of_largeCones_comparable {R T H κ : V} (h : IsCardinalTree R T κ)
    (hAC : HasChoice V) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hH : H ⊆ T) (hSize : H ≋ κ)
    (hComp : ∀ x ∈ largeTreeCones R T H κ, ∀ y ∈ largeTreeCones R T H κ,
      ⟨x, y⟩ₖ ∈ R ∨ ⟨y, x⟩ₖ ∈ R) :
    ∃ C, IsChainOn R T C ∧ C ≋ κ :=
  ⟨largeTreeCones R T H κ, ⟨sep_subset, hComp⟩, h.largeCones_cardEQ hAC hr hω hH hSize⟩

/-- A cardinal `κ` has the tree property if every `κ`-tree has a chain of cardinality `κ`. -/
def HasTreeProperty (κ : V) : Prop :=
  ∀ R T, IsCardinalTree R T κ → ∃ C, IsChainOn R T C ∧ C ≋ κ

instance HasTreeProperty.definable : ℒₛₑₜ-predicate[V] HasTreeProperty := by
  unfold HasTreeProperty
  zdef

theorem IsWeaklyCompact.tree_chain_of_largeCones_comparable {κ R T H : V}
    (hw : IsWeaklyCompact κ) (hAC : HasChoice V) (hT : IsCardinalTree R T κ)
    (hH : H ⊆ T) (hSize : H ≋ κ)
    (hComp : ∀ x ∈ largeTreeCones R T H κ, ∀ y ∈ largeTreeCones R T H κ,
      ⟨x, y⟩ₖ ∈ R ∨ ⟨y, x⟩ₖ ∈ R) :
    ∃ C, IsChainOn R T C ∧ C ≋ κ :=
  hT.chain_of_largeCones_comparable hAC (hw.isRegular hAC) hw.2.1 hH hSize hComp

/-! ### Weakly compact cardinals have the tree property -/

theorem IsSetTree.samePredecessors_incomparable {R T u v : V} (_h : IsSetTree R T)
    (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v)
    (he : treePredecessors R T u = treePredecessors R T v) :
    ⟨u, v⟩ₖ ∉ R ∧ ⟨v, u⟩ₖ ∉ R := by
  constructor
  · intro hr
    have hm := he.symm ▸ mem_treePredecessors.mpr ⟨hu, hr, hne⟩
    exact (mem_treePredecessors.mp hm).2.2 rfl
  · intro hr
    have hm := he ▸ mem_treePredecessors.mpr ⟨hv, hr, hne.symm⟩
    exact (mem_treePredecessors.mp hm).2.2 rfl

/-- First splitting nodes exist without normality or limit separation. -/
theorem IsSetTree.incomparable_split {R T x y : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hx : x ∈ T) (hy : y ∈ T)
    (hxy : ⟨x, y⟩ₖ ∉ R) (hyx : ⟨y, x⟩ₖ ∉ R) :
    ∃ u ∈ T, ∃ v ∈ T, ⟨u, x⟩ₖ ∈ R ∧ ⟨v, y⟩ₖ ∈ R ∧ u ≠ v ∧
      treePredecessors R T u = treePredecessors R T v := by
  obtain ⟨B, hB, hxB⟩ := h.exists_branch_through hAC hx
  obtain ⟨C, hC, hyC⟩ := h.exists_branch_through hAC hy
  have hb := mem_treeBranches.mp hB
  have hc := mem_treeBranches.mp hC
  have hn : B ≠ C := fun he ↦ ((he ▸ hb).1.2 x (he ▸ hxB) y hyC).elim hxy hyx
  obtain ⟨u, hu, v, hv, huv, he⟩ := hb.exists_first_divergence hc h hn
  have hux : ⟨u, x⟩ₖ ∈ R := by
    rcases hb.1.2 u hu x hxB with hr | hr
    · exact hr
    · by_cases hxu : x = u
      · exact hxu ▸ h.1.2.1 u (hb.1.1 u hu)
      have hxp : x ∈ treePredecessors R T v := he ▸ mem_treePredecessors.mpr ⟨hx, hr, hxu⟩
      have hxC := (hc.downwardClosed h).2 v hv x hxp
      exact (hc.1.2 x hxC y hyC).elim (fun hh ↦ (hxy hh).elim) (fun hh ↦ (hyx hh).elim)
  have hvy : ⟨v, y⟩ₖ ∈ R := by
    rcases hc.1.2 v hv y hyC with hr | hr
    · exact hr
    · by_cases hyv : y = v
      · exact hyv ▸ h.1.2.1 v (hc.1.1 v hv)
      have hyp : y ∈ treePredecessors R T u := he.symm ▸ mem_treePredecessors.mpr ⟨hy, hr, hyv⟩
      have hyB := (hb.downwardClosed h).2 u hu y hyp
      exact (hb.1.2 x hxB y hyB).elim (fun hh ↦ (hxy hh).elim) (fun hh ↦ (hyx hh).elim)
  exact ⟨u, hb.1.1 u hu, v, hc.1.1 v hv, hux, hvy, huv, he⟩

/-- A pair of paths can have only one first splitting pair. -/
theorem IsSetTree.split_unique {R T x y u v p q : V} (h : IsSetTree R T)
    (hx : x ∈ T) (hy : y ∈ T) (hu : u ∈ T) (hv : v ∈ T) (hp : p ∈ T) (hq : q ∈ T)
    (hux : ⟨u, x⟩ₖ ∈ R) (hvy : ⟨v, y⟩ₖ ∈ R) (hpx : ⟨p, x⟩ₖ ∈ R) (hqy : ⟨q, y⟩ₖ ∈ R)
    (huv : u ≠ v) (hpq : p ≠ q)
    (he : treePredecessors R T u = treePredecessors R T v)
    (hf : treePredecessors R T p = treePredecessors R T q) : u = p ∧ v = q := by
  have hleft : ∀ a b c d, a ∈ T → b ∈ T → c ∈ T → d ∈ T →
      ⟨a, x⟩ₖ ∈ R → ⟨b, y⟩ₖ ∈ R → ⟨c, x⟩ₖ ∈ R → ⟨d, y⟩ₖ ∈ R →
      a ≠ b → treePredecessors R T a = treePredecessors R T b →
      treePredecessors R T c = treePredecessors R T d →
      ⟨a, c⟩ₖ ∈ R → a = c := by
    intro a b c d ha hb _ hd _ hby _ hdy hab habp hcdp hac
    by_contra hn
    have had : a ∈ treePredecessors R T d := hcdp ▸ mem_treePredecessors.mpr ⟨ha, hac, hn⟩
    have hay := h.1.2.2.2 a ha d hd y hy (mem_treePredecessors.mp had).2.1 hdy
    have hinc := h.samePredecessors_incomparable ha hb hab habp
    exact ((h.closedPredecessors_chain hy).2 a
      ((mem_treeClosedPredecessors h hy).mpr ⟨ha, hay⟩) b
      ((mem_treeClosedPredecessors h hy).mpr ⟨hb, hby⟩)).elim hinc.1 hinc.2
  have hup : u = p := by
    rcases (h.closedPredecessors_chain hx).2 u ((mem_treeClosedPredecessors h hx).mpr ⟨hu, hux⟩)
      p ((mem_treeClosedPredecessors h hx).mpr ⟨hp, hpx⟩) with hr | hr
    · exact hleft u v p q hu hv hp hq hux hvy hpx hqy huv he hf hr
    · exact (hleft p q u v hp hq hu hv hpx hqy hux hvy hpq hf he hr).symm
  refine ⟨hup, ?_⟩
  have hvq : treePredecessors R T v = treePredecessors R T q := he.symm.trans (hup ▸ hf)
  by_contra hn
  have hinc := h.samePredecessors_incomparable hv hq hn hvq
  exact ((h.closedPredecessors_chain hy).2 v ((mem_treeClosedPredecessors h hy).mpr ⟨hv, hvy⟩)
    q ((mem_treeClosedPredecessors h hy).mpr ⟨hq, hqy⟩)).elim hinc.1 hinc.2

/-- Compare the first distinct nodes of two paths by their ordinal codes. -/
def TreeConeLT (R T e x y : V) : Prop :=
  ∃ u ∈ T, ∃ v ∈ T, ⟨u, x⟩ₖ ∈ R ∧ ⟨v, y⟩ₖ ∈ R ∧ u ≠ v ∧
    treePredecessors R T u = treePredecessors R T v ∧ e ‘ u ∈ e ‘ v

instance TreeConeLT.definable : ℒₛₑₜ-relation₅[V] TreeConeLT := by
  unfold TreeConeLT
  zdef

theorem TreeConeLT.extend {R T e x y a b : V} (h : TreeConeLT R T e x y)
    (hT : IsSetTree R T) (hx : x ∈ T) (hy : y ∈ T) (ha : a ∈ T) (hb : b ∈ T)
    (hxa : ⟨x, a⟩ₖ ∈ R) (hyb : ⟨y, b⟩ₖ ∈ R) : TreeConeLT R T e a b := by
  obtain ⟨u, hu, v, hv, hux, hvy, hn, he, hl⟩ := h
  exact ⟨u, hu, v, hv, hT.1.2.2.2 u hu x hx a ha hux hxa,
    hT.1.2.2.2 v hv y hy b hb hvy hyb, hn, he, hl⟩

theorem TreeConeLT.asymm {R T e κ x y : V} (h : TreeConeLT R T e x y)
    (hT : IsSetTree R T) (hκ : IsOrdinal κ) (he : e ∈ κ ^ T)
    (hx : x ∈ T) (hy : y ∈ T) : ¬ TreeConeLT R T e y x := by
  obtain ⟨u, hu, v, hv, hux, hvy, hn, huv, hl⟩ := h
  rintro ⟨p, hp, q, hq, hpy, hqx, hpq, hepq, hl'⟩
  obtain ⟨huq, hvp⟩ := hT.split_unique hx hy hu hv hq hp hux hvy hqx hpy hn hpq.symm huv hepq.symm
  rw [← huq, ← hvp] at hl'
  have hvκ := range_subset_of_mem_function he _ (value_mem_range he hv)
  exact mem_irrefl _ ((hκ.of_mem hvκ).transitive _ hl _ hl')

theorem IsSetTree.coneLT_or_coneLT {R T e κ x y : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hκ : IsOrdinal κ) (he : e ∈ κ ^ T) (hi : Injective e)
    (hx : x ∈ T) (hy : y ∈ T) (hxy : ⟨x, y⟩ₖ ∉ R) (hyx : ⟨y, x⟩ₖ ∉ R) :
    TreeConeLT R T e x y ∨ TreeConeLT R T e y x := by
  obtain ⟨u, hu, v, hv, hux, hvy, hn, hp⟩ := h.incomparable_split hAC hx hy hxy hyx
  have : IsOrdinal (e ‘ u) := hκ.of_mem (range_subset_of_mem_function he _ (value_mem_range he hu))
  have : IsOrdinal (e ‘ v) := hκ.of_mem (range_subset_of_mem_function he _ (value_mem_range he hv))
  rcases IsOrdinal.mem_trichotomy (e ‘ u) (e ‘ v) with hl | hh | hl
  · exact Or.inl ⟨u, hu, v, hv, hux, hvy, hn, hp, hl⟩
  · obtain ⟨a, _, hua⟩ := exists_of_mem_function he u hu
    obtain ⟨b, _, hvb⟩ := exists_of_mem_function he v hv
    have hab := (value_eq_of_kpair_mem he hua).symm.trans (hh.trans (value_eq_of_kpair_mem he hvb))
    subst b
    exact (hn (hi u v a hua hvb)).elim
  · exact Or.inr ⟨v, hv, u, hu, hvy, hux, hn.symm, hp.symm, hl⟩

/-- Any `κ`-sized cone has nodes above any prescribed ordinal code. -/
theorem exists_largeCone_above_code {R T H κ e x δ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (he : e ∈ κ ^ T) (hi : Injective e)
    (hH : H ⊆ T) (hc : κ ≤# treeConeWithin R H x) (hδ : δ ∈ κ) :
    ∃ a ∈ treeConeWithin R H x, δ ∈ e ‘ a := by
  let C := treeConeWithin R H x
  have hCT : C ⊆ T := fun a ha ↦ hH a (mem_treeConeWithin.mp ha).1
  have hIm := image_cardEQ_of_injective he hi hCT
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  have hs := hl.succ_mem hδ
  by_contra hn
  have hSub : (e “ C) ⊆ succ δ := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := mem_image_iff.mp hb
    have hbκ := (mem_of_mem_functions he hab).2
    have : IsOrdinal b := hκ.1.of_mem hbκ
    have : IsOrdinal δ := hκ.1.of_mem hδ
    rcases IsOrdinal.mem_trichotomy b δ with hh | hh | hh
    · exact mem_succ_iff.mpr (Or.inr hh)
    · exact mem_succ_iff.mpr (Or.inl hh)
    · exact (hn ⟨a, ha, (value_eq_of_kpair_mem he hab).symm ▸ hh⟩).elim
  exact hκ.2 (succ δ) hs ⟨cardLE_of_subset (hκ.1.transitive _ hs),
    hc.trans (hIm.ge.trans (cardLE_of_subset hSub))⟩

/-- Pairs of nodes whose ordinal-code ordering agrees with the lexicographic tree ordering. -/
noncomputable def treeConeAgreementPairs (R T e : V) : V :=
  sep (subsetsOfCardinality T 2)
    (fun s ↦ ∃ x ∈ s, ∃ y ∈ s, e ‘ x ∈ e ‘ y ∧ TreeConeLT R T e x y) (by zdef)

instance treeConeAgreementPairs.definable : ℒₛₑₜ-function₃[V] treeConeAgreementPairs := by
  have hd : ℒₛₑₜ-relation₄[V] (fun P R T e ↦ ∀ s, s ∈ P ↔ s ∈ subsetsOfCardinality T 2 ∧
    ∃ x ∈ s, ∃ y ∈ s, e ‘ x ∈ e ‘ y ∧ TreeConeLT R T e x y) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = treeConeAgreementPairs (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, treeConeAgreementPairs, mem_sep_iff]

theorem pair_mem_treeConeAgreementPairs {R T e κ x y : V}
    (hκ : IsOrdinal κ) (he : e ∈ κ ^ T) (hx : x ∈ T) (hy : y ∈ T)
    (hxy : e ‘ x ∈ e ‘ y) :
    insert x ({y} : V) ∈ treeConeAgreementPairs R T e ↔ TreeConeLT R T e x y := by
  have hn : x ≠ y := fun hh ↦ mem_irrefl _ (hh ▸ hxy)
  have hyκ := range_subset_of_mem_function he _ (value_mem_range he hy)
  constructor
  · intro hh
    obtain ⟨_, a, ha, b, hb, hab, hlex⟩ := mem_sep_iff.mp hh
    simp only [mem_insert, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (mem_irrefl _ hab).elim
    · exact hlex
    · exact (mem_irrefl _ ((hκ.of_mem hyκ).transitive _ hxy _ hab)).elim
    · exact (mem_irrefl _ hab).elim
  · intro hh
    exact mem_sep_iff.mpr ⟨pair_mem_subsetsOfCardinality_two hx hy hn,
      x, by simp, y, by simp, hxy, hh⟩

/-- Two incomparable large cones force both colors on `H`. -/
theorem treeConeAgreementPairs_splits {R T H κ e x y : V}
    (hT : IsSetTree R T) (hAC : HasChoice V) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (he : e ∈ κ ^ T) (hi : Injective e) (hH : H ⊆ T)
    (hx : x ∈ largeTreeCones R T H κ) (hy : y ∈ largeTreeCones R T H κ)
    (hxy : ⟨x, y⟩ₖ ∉ R) (hyx : ⟨y, x⟩ₖ ∉ R) :
    (∃ p ∈ subsetsOfCardinality H 2, p ∈ treeConeAgreementPairs R T e) ∧
    (∃ p ∈ subsetsOfCardinality H 2, p ∉ treeConeAgreementPairs R T e) := by
  have hOriented : ∀ u v, u ∈ largeTreeCones R T H κ → v ∈ largeTreeCones R T H κ →
      TreeConeLT R T e u v →
      (∃ p ∈ subsetsOfCardinality H 2, p ∈ treeConeAgreementPairs R T e) ∧
      (∃ p ∈ subsetsOfCardinality H 2, p ∉ treeConeAgreementPairs R T e) := by
    intro u v hu hv hlt
    obtain ⟨huT, huc⟩ := mem_largeTreeCones.mp hu
    obtain ⟨hvT, hvc⟩ := mem_largeTreeCones.mp hv
    obtain ⟨a, ha, _⟩ := exists_largeCone_above_code hκ hω he hi hH huc (hω _ zero_mem_ω)
    have ha' := mem_treeConeWithin.mp ha
    have haT := hH a ha'.1
    have haκ := range_subset_of_mem_function he _ (value_mem_range he haT)
    obtain ⟨b, hb, hab⟩ := exists_largeCone_above_code hκ hω he hi hH hvc haκ
    have hb' := mem_treeConeWithin.mp hb
    have hbT := hH b hb'.1
    have hbκ := range_subset_of_mem_function he _ (value_mem_range he hbT)
    obtain ⟨c, hc, hbc⟩ := exists_largeCone_above_code hκ hω he hi hH huc hbκ
    have hc' := mem_treeConeWithin.mp hc
    have hcT := hH c hc'.1
    have hneab : a ≠ b := fun hh ↦ mem_irrefl _ (hh ▸ hab)
    have hnebc : b ≠ c := fun hh ↦ mem_irrefl _ (hh ▸ hbc)
    have hlexab := hlt.extend hT huT hvT haT hbT ha'.2 hb'.2
    have hlexcb := hlt.extend hT huT hvT hcT hbT hc'.2 hb'.2
    refine ⟨⟨insert a ({b} : V), pair_mem_subsetsOfCardinality_two ha'.1 hb'.1 hneab,
      (pair_mem_treeConeAgreementPairs hκ.1 he haT hbT hab).mpr hlexab⟩,
      ⟨insert b ({c} : V), pair_mem_subsetsOfCardinality_two hb'.1 hc'.1 hnebc, fun hp ↦ ?_⟩⟩
    exact hlexcb.asymm hT hκ.1 he hcT hbT
      ((pair_mem_treeConeAgreementPairs hκ.1 he hbT hcT hbc).mp hp)
  rcases hT.coneLT_or_coneLT hAC hκ.1 he hi (mem_largeTreeCones.mp hx).1
      (mem_largeTreeCones.mp hy).1 hxy hyx with hl | hl
  · exact hOriented x y hx hy hl
  · exact hOriented y x hy hx hl

/-- In `ZF + AC`, every weakly compact cardinal has the tree property. -/
theorem IsWeaklyCompact.hasTreeProperty {κ : V} (hw : IsWeaklyCompact κ)
    (hAC : HasChoice V) : HasTreeProperty κ := by
  intro R T hT
  have hω := hw.1.1.transitive _ hw.2.1
  obtain ⟨e, he, hi⟩ := (hT.carrier_cardEQ hAC hω).le
  let A := treeConeAgreementPairs R T e
  let B := subsetsOfCardinality T 2 \ A
  have hp : IsTwoColorPairPartition T A B := IsTwoColorPairPartition.of_subset sep_subset
  have hFinish : ∀ H, H ⊆ T → H ≋ κ →
      (subsetsOfCardinality H 2 ⊆ A ∨ subsetsOfCardinality H 2 ⊆ B) →
      ∃ C, IsChainOn R T C ∧ C ≋ κ := by
    intro H hH hSize hHom
    apply hw.tree_chain_of_largeCones_comparable hAC hT hH hSize
    intro x hx y hy
    by_cases hxy : ⟨x, y⟩ₖ ∈ R
    · exact Or.inl hxy
    right
    by_contra hyx
    obtain ⟨⟨p, hpH, hpA⟩, ⟨q, hqH, hqA⟩⟩ :=
      treeConeAgreementPairs_splits hT.2.1 hAC hw.1 hω he hi hH hx hy hxy hyx
    rcases hHom with hh | hh
    · exact hqA (hh q hqH)
    · exact (mem_sdiff_iff.mp (hh p hpH)).2 hpA
  rcases hw.tree_partition_relation hT hAC A B hp with ⟨H, hH, hs, hh⟩ | ⟨H, hH, hs, hh⟩
  · exact hFinish H hH hs (Or.inl hh)
  · exact hFinish H hH hs (Or.inr hh)

theorem IsWeaklyCompact.exists_large_tree_chain {κ R T : V} (hw : IsWeaklyCompact κ)
    (hAC : HasChoice V) (hT : IsCardinalTree R T κ) :
    ∃ C, IsChainOn R T C ∧ C ≋ κ := hw.hasTreeProperty hAC R T hT

/-! ### Inaccessible cardinals with the tree property are weakly compact -/

theorem pairColorNodes_prefixClosed {c C κ : V} (hκ : IsOrdinal κ) :
    IsPrefixClosedFunctionFamily (pairColorNodes c C κ) C := fun f hf ↦ by
  have hn := pairColorNode_spec hκ hf
  exact ⟨hκ.of_mem hn.1, (mem_pairColorLevel.mp hn.2).1,
    fun α hα ↦ pairColorNode_restrict hκ hf hα⟩

theorem pairColorNodes_treeLevel {c C κ α : V} (hκ : IsOrdinal κ) (hα : α ∈ κ) :
    treeLevel (inclusionOrder (pairColorNodes c C κ)) (pairColorNodes c C κ) α =
      pairColorLevel c C κ α := by
  ext f
  constructor
  · intro hf
    obtain ⟨hf, hh⟩ := mem_treeLevel.mp hf
    rw [(pairColorNodes_prefixClosed hκ).nodeHeight_eq hf] at hh
    exact hh ▸ (pairColorNode_spec hκ hf).2
  · intro hf
    have hn := (mem_pairColorNodes hκ).mpr ⟨α, hα, hf⟩
    exact mem_treeLevel.mpr ⟨hn, ((pairColorNodes_prefixClosed hκ).nodeHeight_eq hn).trans
      (domain_eq_of_mem_function (mem_pairColorLevel.mp hf).1)⟩

theorem pairColorNodes_heightSpectrum {c C κ : V} (hκ : IsOrdinal κ)
    (hc : c ∈ C ^ subsetsOfCardinality κ 2) :
    treeHeightSpectrum (inclusionOrder (pairColorNodes c C κ)) (pairColorNodes c C κ) = κ := by
  ext α
  constructor
  · intro hα
    obtain ⟨f, hf, rfl⟩ := mem_treeHeightSpectrum.mp hα
    rw [(pairColorNodes_prefixClosed hκ).nodeHeight_eq hf]
    exact (pairColorNode_spec hκ hf).1
  · intro hα
    obtain ⟨f, hf⟩ := pairColorLevel_nonempty hκ hc hα
    have hn := (mem_pairColorNodes hκ).mpr ⟨α, hα, hf⟩
    refine mem_treeHeightSpectrum.mpr ⟨f, hn, ?_⟩
    rw [(pairColorNodes_prefixClosed hκ).nodeHeight_eq hn,
      domain_eq_of_mem_function (mem_pairColorLevel.mp hf).1]

/-- A small-color pair coloring on a strong limit produces a `κ`-tree of color profiles. -/
theorem pairColorNodes_isCardinalTree {c C κ : V} (hκ : IsStrongLimitCardinal κ)
    (hAC : HasChoice V) (hC : C <# κ) (hc : c ∈ C ^ subsetsOfCardinality κ 2) :
    IsCardinalTree (inclusionOrder (pairColorNodes c C κ)) (pairColorNodes c C κ) κ := by
  refine ⟨hκ.1, (pairColorNodes_prefixClosed hκ.1.1).isSetTree,
    pairColorNodes_heightSpectrum hκ.1.1 hc, fun α hα ↦ ?_⟩
  rw [pairColorNodes_treeLevel hκ.1.1 hα]
  exact pairColorLevel_small hκ hAC hC hα

theorem HasTreeProperty.pairColor_chain {κ c C : V} (hTP : HasTreeProperty κ)
    (hκ : IsStrongLimitCardinal κ) (hAC : HasChoice V)
    (hC : C <# κ) (hc : c ∈ C ^ subsetsOfCardinality κ 2) :
    ∃ B, IsChainOn (inclusionOrder (pairColorNodes c C κ)) (pairColorNodes c C κ) B ∧ B ≋ κ :=
  hTP _ _ (pairColorNodes_isCardinalTree hκ hAC hC hc)

/-- A full-sized profile chain has domains unbounded in `κ`. -/
theorem pairColorChain_unbounded {c C κ B : V} (hκ : IsStrongLimitCardinal κ)
    (hAC : HasChoice V) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hC : C <# κ) (hc : c ∈ C ^ subsetsOfCardinality κ 2)
    (hB : IsChainOn (inclusionOrder (pairColorNodes c C κ)) (pairColorNodes c C κ) B)
    (hs : B ≋ κ) {α : V} (hα : α ∈ κ) : ∃ f ∈ B, α ∈ domain f := by
  have hT := pairColorNodes_isCardinalTree hκ hAC hC hc
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  have hsmall := hT.belowHeight_small hAC hr hω (hl.succ_mem hα)
  by_contra hn
  apply hsmall.2
  apply hs.ge.trans (cardLE_of_subset ?_)
  intro f hf
  have hp := pairColorNode_spec hκ.1.1 (hB.1 f hf)
  have : IsOrdinal (domain f) := hκ.1.1.of_mem hp.1
  have : IsOrdinal α := hκ.1.1.of_mem hα
  have hd : domain f ∈ succ α := by
    rcases IsOrdinal.mem_trichotomy (domain f) α with hm | he | hm
    · exact mem_succ_iff.mpr (Or.inr hm)
    · exact mem_succ_iff.mpr (Or.inl he)
    · exact (hn ⟨f, hf, hm⟩).elim
  exact mem_treeBelowHeight.mpr ⟨hB.1 f hf,
    ((pairColorNodes_prefixClosed hκ.1.1).nodeHeight_eq (hB.1 f hf)).symm ▸ hd⟩

/-- The union of a full profile chain is a total profile on `κ`. -/
theorem pairColorChain_union_function {c C κ B : V} (hκ : IsOrdinal κ)
    (hB : IsChainOn (inclusionOrder (pairColorNodes c C κ)) (pairColorNodes c C κ) B)
    (hUn : ∀ α ∈ κ, ∃ f ∈ B, α ∈ domain f) : ⋃ˢ B ∈ C ^ κ := by
  have hfun (f : V) (hf : f ∈ B) : f ∈ C ^ domain f :=
    (mem_pairColorLevel.mp (pairColorNode_spec hκ (hB.1 f hf)).2).1
  have hcoh : ∀ f ∈ B, ∀ g ∈ B, ∀ x a b, ⟨x, a⟩ₖ ∈ f → ⟨x, b⟩ₖ ∈ g → a = b := by
    intro f hf g hg x a b hxa hxb
    rcases hB.2 f hf g hg with hr | hr
    · have : IsFunction g := IsFunction.of_mem (hfun g hg)
      exact IsFunction.unique ((mem_inclusionOrder.mp hr).2.2 _ hxa) hxb
    · have : IsFunction f := IsFunction.of_mem (hfun f hf)
      exact IsFunction.unique hxa ((mem_inclusionOrder.mp hr).2.2 _ hxb)
  apply mem_function.intro
  · intro p hp
    obtain ⟨f, hf, hp⟩ := mem_sUnion_iff.mp hp
    obtain ⟨x, hx, a, ha, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function (hfun f hf) p hp)
    exact kpair_mem_iff.mpr ⟨hκ.transitive _ (pairColorNode_spec hκ (hB.1 f hf)).1 _ hx, ha⟩
  · intro x hx
    obtain ⟨f, hf, hxf⟩ := hUn x hx
    obtain ⟨a, _, hxa⟩ := exists_of_mem_function (hfun f hf) x hxf
    refine ⟨a, mem_sUnion_iff.mpr ⟨f, hf, hxa⟩, fun b hb ↦ ?_⟩
    obtain ⟨g, hg, hxb⟩ := mem_sUnion_iff.mp hb
    exact hcoh g hg f hf x b a hxb hxa

/-- Each initial part of the union is realized by some later point of the coloring. -/
theorem pairColorChain_union_realized {c C κ B : V} (hκ : IsOrdinal κ)
    (hB : IsChainOn (inclusionOrder (pairColorNodes c C κ)) (pairColorNodes c C κ) B)
    (hUn : ∀ α ∈ κ, ∃ f ∈ B, α ∈ domain f) {α : V} (hα : α ∈ κ) :
    ∃ β ∈ κ, α ⊆ β ∧ ∀ γ ∈ α, (⋃ˢ B) ‘ γ = c ‘ (insert γ ({β} : V)) := by
  obtain ⟨f, hf, hαf⟩ := hUn α hα
  have hn := pairColorNode_spec hκ (hB.1 f hf)
  obtain ⟨hff, β, hβ, hdfβ, hv⟩ := mem_pairColorLevel.mp hn.2
  have hsub := (hκ.of_mem hn.1).transitive _ hαf
  refine ⟨β, hβ, subset_trans hsub hdfβ, fun γ hγ ↦ ?_⟩
  obtain ⟨a, _, hγa⟩ := exists_of_mem_function hff γ (hsub γ hγ)
  exact (value_eq_of_kpair_mem (pairColorChain_union_function hκ hB hUn)
    (mem_sUnion_iff.mpr ⟨f, hf, hγa⟩)).trans
      ((value_eq_of_kpair_mem hff hγa).symm.trans (hv γ (hsub γ hγ)))

theorem HasTreeProperty.exists_realized_pairProfile {κ c C : V} (hTP : HasTreeProperty κ)
    (hκ : IsStrongLimitCardinal κ) (hAC : HasChoice V) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hC : C <# κ) (hc : c ∈ C ^ subsetsOfCardinality κ 2) :
    ∃ b ∈ C ^ κ, ∀ α ∈ κ, ∃ β ∈ κ, α ⊆ β ∧
      ∀ γ ∈ α, b ‘ γ = c ‘ (insert γ ({β} : V)) := by
  obtain ⟨B, hB, hs⟩ := hTP.pairColor_chain hκ hAC hC hc
  have hu : ∀ α ∈ κ, ∃ f ∈ B, α ∈ domain f :=
    fun α hα ↦ pairColorChain_unbounded hκ hAC hr hω hC hc hB hs hα
  exact ⟨⋃ˢ B, pairColorChain_union_function hκ.1.1 hB hu,
    fun α hα ↦ pairColorChain_union_realized hκ.1.1 hB hu hα⟩

theorem realized_pairProfile_extension {κ c b A : V} (hκ : IsCardinal κ)
    (hr : IsRegular κ) (hω : (ω : V) ⊆ κ)
    (hReal : ∀ α ∈ κ, ∃ β ∈ κ, α ⊆ β ∧ ∀ γ ∈ α, b ‘ γ = c ‘ (insert γ ({β} : V)))
    (hA : A ⊆ κ) (hSmall : A <# κ) :
    ∃ β ∈ κ, β ∉ A ∧ ∀ γ ∈ A, c ‘ (insert γ ({β} : V)) = b ‘ γ := by
  obtain ⟨μ, hμ, e, he⟩ := exists_small_ordinal_enumeration hκ.1 hSmall
  have hf := mem_function_of_mem_function_of_subset he.mem_function hA
  obtain ⟨α, hα, hbound⟩ := function_mem_smaller_base_of_lt_cofinality hκ hω (hr.symm ▸ hμ) hf
  have hSub : A ⊆ α := he.range_eq ▸ range_subset_of_mem_function hbound
  obtain ⟨β, hβ, hab, hv⟩ := hReal α hα
  exact ⟨β, hβ, fun hb ↦ mem_irrefl β (hab _ (hSub _ hb)),
    fun γ hγ ↦ (hv γ (hSub _ hγ)).symm⟩

theorem realized_pairProfile_sequence {κ c b : V} (hκ : IsCardinal κ)
    (hAC : HasChoice V) (hr : IsRegular κ) (hω : (ω : V) ⊆ κ)
    (hReal : ∀ α ∈ κ, ∃ β ∈ κ, α ⊆ β ∧ ∀ γ ∈ α, b ‘ γ = c ‘ (insert γ ({β} : V))) :
    ∃ F ∈ κ ^ κ, Injective F ∧ ∀ i ∈ κ, ∀ j ∈ κ, i ∈ j →
      c ‘ (insert (F ‘ i) ({F ‘ j} : V)) = b ‘ (F ‘ i) := by
  let D := subsetsBelowCardinality κ κ
  let Next : V → V → Prop := fun A β ↦
    β ∉ A ∧ ∀ γ ∈ A, c ‘ (insert γ ({β} : V)) = (b ‘ γ)
  obtain ⟨g, hg, hgs⟩ := hAC.select_definable_relation D κ Next (by unfold Next; zdef) fun A hA ↦ by
    obtain ⟨hSub, hSmall⟩ := (hAC.mem_subsetsBelowCardinality_iff hκ).mp hA
    exact realized_pairProfile_extension hκ hr hω hReal hSub hSmall
  obtain ⟨F, hF, hi, hstep⟩ := exists_fresh_cardinal_sequence hAC hκ hg fun A hA ↦ (hgs A hA).1
  refine ⟨F, hF, hi, fun i hiκ j hjκ hij ↦ ?_⟩
  have hh := (hgs (F “ j) (hstep j hjκ).1).2
  have hmem : F ‘ i ∈ F “ j := by
    obtain ⟨x, _, hix⟩ := exists_of_mem_function hF i hiκ
    exact (value_eq_of_kpair_mem hF hix).symm ▸ mem_image_of_kpair_mem hij hix
  rw [(hstep j hjκ).2]
  exact hh _ hmem

theorem realized_pairProfile_homogeneous {κ C c b : V} (hκ : IsCardinal κ)
    (hAC : HasChoice V) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hC : C <# κ) (hb : b ∈ C ^ κ)
    (hReal : ∀ α ∈ κ, ∃ β ∈ κ, α ⊆ β ∧ ∀ γ ∈ α, b ‘ γ = c ‘ (insert γ ({β} : V))) :
    ∃ H, H ⊆ κ ∧ H ≋ κ ∧ IsHomogeneousFor c H 2 := by
  obtain ⟨F, hF, hi, hEdges⟩ := realized_pairProfile_sequence hκ hAC hr
    (hκ.1.transitive _ hω) hReal
  obtain ⟨I, hI, hSize, a, _, hConst⟩ := hAC.exists_large_constant_subset hκ hr hω hC
    (compose_function hF hb)
  have hVal (i : V) (hi : i ∈ I) : b ‘ (F ‘ i) = a :=
    (value_compose_eq hF hb (hI i hi)).symm.trans (hConst i hi)
  refine ⟨F “ I, image_subset_of_mem_function hF,
    (image_cardEQ_of_injective hF hi hI).trans hSize, a, fun s hs ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_subsetsOfCardinality_two_iff.mp hs
  obtain ⟨i, hiI, hix⟩ := mem_image_iff.mp hx
  obtain ⟨j, hjI, hjy⟩ := mem_image_iff.mp hy
  have hxi := value_eq_of_kpair_mem hF hix
  have hyj := value_eq_of_kpair_mem hF hjy
  have : IsOrdinal i := hκ.1.of_mem (hI i hiI)
  have : IsOrdinal j := hκ.1.of_mem (hI j hjI)
  rcases IsOrdinal.mem_trichotomy i j with hij | he | hji
  · rw [← hxi, ← hyj]
    exact (hEdges i (hI i hiI) j (hI j hjI) hij).trans (hVal i hiI)
  · have hxx : x = y := hxi.symm.trans ((congrArg (fun z : V ↦ F ‘ z) he).trans hyj)
    exact (hxy hxx).elim
  · rw [unordered_pair_comm, ← hxi, ← hyj]
    exact (hEdges j (hI j hjI) i (hI i hiI) hji).trans (hVal j hjI)

theorem IsInaccessible.omega_mem {κ : V} (h : IsInaccessible κ) : (ω : V) ∈ κ := by
  have : IsOrdinal κ := h.1.1.1
  rcases IsOrdinal.subset_iff.mp h.1.2.1 with he | hm
  · exact (h.2.2 he.symm).elim
  · exact hm

theorem IsInaccessible.homogeneous_pairs_of_treeProperty {κ C c : V}
    (h : IsInaccessible κ) (hAC : HasChoice V) (hTP : HasTreeProperty κ)
    (hC : C <# κ) (hc : c ∈ C ^ subsetsOfCardinality κ 2) :
    ∃ H, H ⊆ κ ∧ H ≋ κ ∧ IsHomogeneousFor c H 2 := by
  obtain ⟨b, hb, hReal⟩ := hTP.exists_realized_pairProfile h.1 hAC h.2.1 h.omega_mem hC hc
  exact realized_pairProfile_homogeneous h.1.1 hAC h.2.1 h.omega_mem hC hb hReal

/-- The inaccessible tree property implies the pair partition relation for every small color set. -/
theorem IsInaccessible.partitionRelation_pairs_of_treeProperty {κ ν : V}
    (h : IsInaccessible κ) (hAC : HasChoice V) (hTP : HasTreeProperty κ) (hν : ν <# κ) :
    HasPartitionRelation κ κ 2 ν := fun _ hC _ hc ↦
  h.homogeneous_pairs_of_treeProperty hAC hTP ⟨hC.trans hν.1, fun hh ↦ hν.2 (hh.trans hC)⟩ hc

/-- The literal partition formulation, with fewer than `κ` nonempty blocks. -/
theorem IsInaccessible.homogeneous_pair_block_of_treeProperty {κ P : V}
    (h : IsInaccessible κ) (hAC : HasChoice V) (hTP : HasTreeProperty κ)
    (hP : IsPartitionOn P (subsetsOfCardinality κ 2)) (hSmall : P <# κ) :
    ∃ H, H ⊆ κ ∧ H ≋ κ ∧ ∃ B ∈ P, subsetsOfCardinality H 2 ⊆ B :=
  (h.partitionRelation_pairs_of_treeProperty hAC hTP hSmall).homogeneous_block hP
    (CardLE.refl P) (cardLE_of_subset (subset_trans (IsOrdinal.ω.transitive _ two_mem_ω) h.1.2.1))

theorem HasPartitionRelation.symmetric_pairs (hAC : HasChoice V) {κ : V}
    (h : HasPartitionRelation κ κ 2 (2 : V)) : HasAsymmetricPairPartitionRelation κ κ κ := by
  intro R B hp
  obtain ⟨c, hc, hcs⟩ := hAC.select_definable_relation (subsetsOfCardinality κ 2) (2 : V)
    (fun s i ↦ (s ∈ R ∧ i = 0) ∨ (s ∉ R ∧ i = 1)) (by zdef) fun s _ ↦ by
      by_cases hh : s ∈ R
      · exact ⟨0, by simp, Or.inl ⟨hh, rfl⟩⟩
      · exact ⟨1, by simp, Or.inr ⟨hh, rfl⟩⟩
  obtain ⟨H, hH, hSize, a, hConst⟩ := h (2 : V) (CardLE.refl _) c hc
  by_cases ha : a = 0
  · refine Or.inl ⟨H, hH, hSize, fun s hs ↦ ?_⟩
    have hv := hConst s hs
    rcases hcs s (subsetsOfCardinality_mono hH s hs) with ⟨hm, _⟩ | ⟨_, hv1⟩
    · exact hm
    · exact (one_ne_zero (hv1.symm.trans (hv.trans ha))).elim
  · refine Or.inr ⟨H, hH, hSize, fun s hs ↦ ?_⟩
    have hsq := subsetsOfCardinality_mono hH s hs
    have hn : s ∉ R := by
      rcases hcs s hsq with ⟨_, hv0⟩ | ⟨hn, _⟩
      · exact (ha ((hConst s hs).symm.trans hv0)).elim
      · exact hn
    exact (mem_union_iff.mp (hp.1.symm ▸ hsq)).resolve_left hn

theorem IsInaccessible.isWeaklyCompact_of_treeProperty {κ : V} (h : IsInaccessible κ)
    (hAC : HasChoice V) (hTP : HasTreeProperty κ) : IsWeaklyCompact κ := by
  have hTwo : (2 : V) <# κ := (IsFinite.of_mem_ω two_mem_ω).cardLT_of_omega_subset h.1.2.1
  exact ⟨h.1.1, h.omega_mem,
    (h.partitionRelation_pairs_of_treeProperty hAC hTP hTwo).symmetric_pairs hAC⟩

/-- Under `AC`, a cardinal is weakly compact if and only if it is inaccessible and has the tree
property. -/
theorem isWeaklyCompact_iff_inaccessible_treeProperty (hAC : HasChoice V) {κ : V} :
    IsWeaklyCompact κ ↔ IsInaccessible κ ∧ HasTreeProperty κ :=
  ⟨fun h ↦ ⟨h.isInaccessible hAC, h.hasTreeProperty hAC⟩,
    fun h ↦ h.1.isWeaklyCompact_of_treeProperty hAC h.2⟩

end FFL.FirstOrder.SetTheory
