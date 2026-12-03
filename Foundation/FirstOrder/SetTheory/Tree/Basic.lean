module

public import Foundation.FirstOrder.SetTheory.Choice.Basic
public import Foundation.FirstOrder.SetTheory.Partition.Relation

/-!
# Set Trees, Heights, Pruning, Cuts, and Branches

This file develops the general theory of set-coded trees in `ZF` and `ZFC`:
- transport of well-orders along order isomorphisms (`IsOrderIso.wellOrderOn`);
- maximal chains and Zorn's extension theorem (`IsMaximalChainOn`,
  `IsChainOn.exists_maximal_extension`);
- set trees (`IsSetTree`), node heights (`treeNodeHeight`), levels (`treeLevel`), height spectra
  (`treeHeightSpectrum`, `treePredecessorHeightSup`), antichains (`IsTreeAntichain`), immediate
  successors (`IsImmediateTreeSuccessor`), Suslin trees (`IsSuslinTree`), Aronszajn trees
  (`IsAronszajnTree`), and normal trees (`IsNormalTree`);
- tree restrictions (`treeRestrictedOrder`), downward-closed subtrees
  (`IsDownwardClosedTreeSubset`), height monotonicity and unique predecessors at lower heights
  (`IsSetTree.existsUnique_predecessor_at_height`), and ordinal-indexed trees
  (`IsPartialOrderOn.isSetTree_of_ordinal_indices`);
- upper cones (`treeUpperCone`), uncountable core pruning (`treeUncountableCore`), minimal
  elements (`treeMinimalElements`), and Suslin countability lemmas;
- well-ordering of arbitrary tree chains (`IsSetTree.chain_wellOrder`), bounded downward-closed
  cuts (`treeCutCarrier`), maximal-chain branches (`treeBranches`), branch cones
  (`treeBranchCone`), and first branch divergence (`IsMaximalChainOn.exists_first_divergence`).

## References
- [Jec03], Chapter 9 (Combinatorial Set Theory: Trees, Aronszajn, and Suslin Trees).
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Transporting well-orders and maximal chains -/

/-- Transport a well-order along an order isomorphism onto a relation supported on `Y ×ˢ Y`. -/
theorem IsOrderIso.wellOrderOn {R X S Y f : V} (hf : IsOrderIso R X S Y f)
    (hR : IsWellOrderOn R X) (hS : S ⊆ Y ×ˢ Y) : IsWellOrderOn S Y := by
  have hi := hf.symm
  have hv (y : V) (hy : y ∈ Y) : (inverse f) ‘ y ∈ X :=
    range_subset_of_mem_function hi.1 _ (value_mem_range hi.1 hy)
  have hpair (y : V) (hy : y ∈ Y) : ⟨y, (inverse f) ‘ y⟩ₖ ∈ inverse f := by
    obtain ⟨_, _, hyx⟩ := exists_of_mem_function hi.1 y hy
    exact (value_eq_of_kpair_mem hi.1 hyx).symm ▸ hyx
  have hinj (u v : V) (hu : u ∈ Y) (hv' : v ∈ Y)
      (he : (inverse f) ‘ u = (inverse f) ‘ v) : u = v :=
    hi.2.1 u v _ (hpair u hu) (he.symm ▸ hpair v hv')
  refine ⟨⟨hS, ?_, ?_, ?_⟩, ?_⟩
  · intro y hy hh
    exact hR.1.irrefl (hv y hy) ((hi.rel_iff hy hy).mp hh)
  · intro u hu v hv' w hw huv hvw
    exact (hi.rel_iff hu hw).mpr (hR.1.trans (hv u hu) (hv v hv') (hv w hw)
      ((hi.rel_iff hu hv').mp huv) ((hi.rel_iff hv' hw).mp hvw))
  · intro u hu v hv'
    rcases hR.1.trichotomy (hv u hu) (hv v hv') with hr | he | hr
    · exact Or.inl ((hi.rel_iff hu hv').mpr hr)
    · exact Or.inr (Or.inl (hinj u v hu hv' he))
    · exact Or.inr (Or.inr ((hi.rel_iff hv' hu).mpr hr))
  · intro A hA hn
    have hB : ((inverse f) “ A) ⊆ X := image_subset_of_mem_function hi.1
    have hBn : IsNonempty ((inverse f) “ A) := by
      obtain ⟨a, ha⟩ := hn
      exact ⟨(inverse f) ‘ a, mem_image_iff.mpr ⟨a, ha, hpair a (hA _ ha)⟩⟩
    obtain ⟨m, hm, hleast⟩ := hR.2 _ hB hBn
    obtain ⟨y, hy, hym⟩ := mem_image_iff.mp hm
    have he := value_eq_of_kpair_mem hi.1 hym
    refine ⟨y, hy, fun a ha ↦ ?_⟩
    have haB : (inverse f) ‘ a ∈ ((inverse f) “ A) :=
      mem_image_iff.mpr ⟨a, ha, hpair a (hA _ ha)⟩
    rcases hleast _ haB with heq | hr
    · exact Or.inl (hinj a y (hA _ ha) (hA _ hy) (heq.trans he.symm))
    · exact Or.inr ((hi.rel_iff (hA _ hy) (hA _ ha)).mpr (he.symm ▸ hr))

/-- Inclusion-maximal chains in a partial order `(T, R)`. -/
def IsMaximalChainOn (R T C : V) : Prop :=
  IsChainOn R T C ∧ ∀ D, IsChainOn R T D → C ⊆ D → D = C

instance IsMaximalChainOn.definable : ℒₛₑₜ-relation₃[V] IsMaximalChainOn := by
  unfold IsMaximalChainOn
  zdef

theorem IsChainOn.insert_of_comparable {R T C x : V}
    (hC : IsChainOn R T C) (hR : IsPartialOrderOn R T) (hx : x ∈ T)
    (hComp : ∀ y ∈ C, ⟨x, y⟩ₖ ∈ R ∨ ⟨y, x⟩ₖ ∈ R) : IsChainOn R T (insert x C) := by
  refine ⟨fun y hy ↦ (mem_insert.mp hy).elim (fun he ↦ he ▸ hx) (hC.1 y), ?_⟩
  intro a haInsert b hbInsert
  rcases mem_insert.mp haInsert with rfl | haC
  · rcases mem_insert.mp hbInsert with rfl | hbC
    · exact Or.inl (hR.2.1 _ hx)
    · exact hComp b hbC
  · rcases mem_insert.mp hbInsert with rfl | hbC
    · exact (hComp a haC).symm
    · exact hC.2 a haC b hbC

theorem IsMaximalChainOn.mem_of_comparable {R T C x : V}
    (h : IsMaximalChainOn R T C) (hR : IsPartialOrderOn R T) (hx : x ∈ T)
    (hComp : ∀ y ∈ C, ⟨x, y⟩ₖ ∈ R ∨ ⟨y, x⟩ₖ ∈ R) : x ∈ C := by
  have he := h.2 (insert x C) (h.1.insert_of_comparable hR hx hComp)
    fun _ hy ↦ mem_insert.mpr (Or.inr hy)
  exact he ▸ (show x ∈ insert x C from mem_insert.mpr (Or.inl rfl))

theorem IsChainOn.sUnion_of_inclusion_chain {R T H : V}
    (hEach : ∀ C ∈ H, IsChainOn R T C)
    (hComp : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C) : IsChainOn R T (⋃ˢ H) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact (hEach C hC).1 x hxC
  · intro x hx y hy
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    obtain ⟨D, hD, hyD⟩ := mem_sUnion_iff.mp hy
    rcases hComp C hC D hD with hCD | hDC
    · exact (hEach D hD).2 x (hCD x hxC) y hyD
    · exact (hEach C hC).2 x hxC y (hDC y hyD)

/-- Zorn's lemma extends any chain (including the empty chain) to a maximal chain. -/
theorem IsChainOn.exists_maximal_extension {R T C : V} (h : IsChainOn R T C)
    (hAC : HasChoice V) : ∃ B, IsMaximalChainOn R T B ∧ C ⊆ B := by
  let P := sep (℘ T) (fun D ↦ IsChainOn R T D ∧ C ⊆ D) (by zdef)
  have hC : C ∈ P := mem_sep_iff.mpr ⟨mem_power_iff.mpr h.1, h, subset_refl _⟩
  have hBound : ∀ H, IsChainOn (inclusionOrder P) P H →
      ∃ U ∈ P, ∀ D ∈ H, ⟨D, U⟩ₖ ∈ inclusionOrder P := by
    intro H hH
    have hIns := hH.insert_of_comparable (inclusionOrder_isPartialOrderOn P) hC fun D hD ↦
      Or.inl (mem_inclusionOrder.mpr ⟨hC, hH.1 _ hD, (mem_sep_iff.mp (hH.1 _ hD)).2.2⟩)
    have hUnion : IsChainOn R T (⋃ˢ insert C H) :=
      IsChainOn.sUnion_of_inclusion_chain
        (fun D hD ↦ (mem_sep_iff.mp (hIns.1 _ hD)).2.1)
        (fun D hD E hE ↦ (hIns.2 D hD E hE).imp
          (fun hh ↦ (mem_inclusionOrder.mp hh).2.2)
          (fun hh ↦ (mem_inclusionOrder.mp hh).2.2))
    have hCU : C ⊆ ⋃ˢ insert C H := subset_sUnion_of_mem (mem_insert.mpr (Or.inl rfl))
    have hU : ⋃ˢ insert C H ∈ P := mem_sep_iff.mpr ⟨mem_power_iff.mpr hUnion.1, hUnion, hCU⟩
    exact ⟨_, hU, fun D hD ↦ mem_inclusionOrder.mpr ⟨hH.1 _ hD, hU,
      subset_sUnion_of_mem (mem_insert.mpr (Or.inr hD))⟩⟩
  obtain ⟨B, hB, hMax⟩ :=
    hAC.hasZorn P (inclusionOrder P) (inclusionOrder_isPartialOrderOn P) hBound
  have hb := (mem_sep_iff.mp hB).2
  refine ⟨B, ⟨hb.1, ?_⟩, hb.2⟩
  intro D hD hBD
  have hd : D ∈ P := mem_sep_iff.mpr ⟨mem_power_iff.mpr hD.1, hD, subset_trans hb.2 hBD⟩
  exact hMax D hd (mem_inclusionOrder.mpr ⟨hB, hd, hBD⟩)

/-! ### Set trees, heights, levels, and tree properties -/

/-- The strict part of a reflexive set-coded order. -/
noncomputable def treeStrictOrder (R T : V) : V := R \ identity T

instance treeStrictOrder.definable : ℒₛₑₜ-function₂[V] treeStrictOrder := by
  unfold treeStrictOrder
  zdef

/-- Strict predecessors of `x` in `(T, R)`. -/
noncomputable def treePredecessors (R T x : V) : V := initialSegment (treeStrictOrder R T) T x

instance treePredecessors.definable : ℒₛₑₜ-function₃[V] treePredecessors := by
  unfold treePredecessors
  zdef

@[simp] lemma mem_treePredecessors {R T x y : V} :
    y ∈ treePredecessors R T x ↔ y ∈ T ∧ ⟨y, x⟩ₖ ∈ R ∧ y ≠ x := by
  unfold treePredecessors
  rw [mem_initialSegment_iff]
  simp only [treeStrictOrder, mem_sdiff_iff, kpair_mem_identity_iff]
  constructor
  · rintro ⟨hy, hr, hn⟩
    exact ⟨hy, hr, fun he ↦ hn ⟨hy, he⟩⟩
  · rintro ⟨hy, hr, hn⟩
    exact ⟨hy, hr, fun hh ↦ hn hh.2⟩

/-- The induced strict order on `treePredecessors R T x`. -/
noncomputable def treePredecessorOrder (R T x : V) : V :=
  treeStrictOrder R T ∩ (treePredecessors R T x ×ˢ treePredecessors R T x)

instance treePredecessorOrder.definable : ℒₛₑₜ-function₃[V] treePredecessorOrder := by
  unfold treePredecessorOrder
  zdef

/-- A set tree: a reflexive partial order whose strict predecessor sets are well-ordered. -/
def IsSetTree (R T : V) : Prop :=
  IsPartialOrderOn R T ∧ ∀ x ∈ T,
    IsWellOrderOn (treePredecessorOrder R T x) (treePredecessors R T x)

instance IsSetTree.definable : ℒₛₑₜ-relation[V] IsSetTree := by
  unfold IsSetTree
  zdef

/-- Predecessor order type of a tree node. -/
noncomputable def treeNodeHeight (R T x : V) : V :=
  wellOrderTypeValTotal (treePredecessorOrder R T x) (treePredecessors R T x)

instance treeNodeHeight.definable : ℒₛₑₜ-function₃[V] treeNodeHeight := by
  unfold treeNodeHeight
  zdef

theorem IsSetTree.nodeHeight_spec {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    IsOrdinal (treeNodeHeight R T x) ∧ ∃ f,
      IsOrderIso (memRelOn (treeNodeHeight R T x)) (treeNodeHeight R T x)
        (treePredecessorOrder R T x) (treePredecessors R T x) f := by
  simpa only [treeNodeHeight, wellOrderTypeValTotal_of_wellOrderOn (h.2 x hx)] using
    wellOrderTypeVal_spec _ _ (h.2 x hx)

/-- Level `α` of a tree `(T, R)`. -/
noncomputable def treeLevel (R T α : V) : V := sep T (fun x ↦ treeNodeHeight R T x = α) (by zdef)

@[simp] lemma mem_treeLevel {R T α x : V} :
    x ∈ treeLevel R T α ↔ x ∈ T ∧ treeNodeHeight R T x = α := mem_sep_iff

instance treeLevel.definable : ℒₛₑₜ-function₃[V] treeLevel := by
  have hd : ℒₛₑₜ-relation₄[V] (fun L R T α ↦ ∀ x,
    x ∈ L ↔ x ∈ T ∧ treeNodeHeight R T x = α) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = treeLevel (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_treeLevel]

/-- The set of predecessor order types realized in `(T, R)`. -/
noncomputable def treeHeightSpectrum (R T : V) : V :=
  repl (fun x ↦ treeNodeHeight R T x)
    (Language.DefinableFunction₃.comp (F := treeNodeHeight)
      inferInstance inferInstance inferInstance) T

@[simp] lemma mem_treeHeightSpectrum {R T α : V} :
    α ∈ treeHeightSpectrum R T ↔ ∃ x ∈ T, α = treeNodeHeight R T x := by
  simp only [treeHeightSpectrum, repl_spec]

instance treeHeightSpectrum.definable : ℒₛₑₜ-function₂[V] treeHeightSpectrum := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H R T ↦ ∀ α,
    α ∈ H ↔ ∃ x ∈ T, α = treeNodeHeight R T x) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = treeHeightSpectrum (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_treeHeightSpectrum]

/-- Supremum of the predecessor order types of nodes in `(T, R)`. -/
noncomputable def treePredecessorHeightSup (R T : V) : V := ⋃ˢ treeHeightSpectrum R T

instance treePredecessorHeightSup.definable : ℒₛₑₜ-function₂[V] treePredecessorHeightSup := by
  unfold treePredecessorHeightSup
  zdef

theorem IsSetTree.predecessorHeightSup_isOrdinal {R T : V} (h : IsSetTree R T) :
    IsOrdinal (treePredecessorHeightSup R T) := by
  apply IsOrdinal.sUnion
  intro α hα
  obtain ⟨x, hx, rfl⟩ := mem_treeHeightSpectrum.mp hα
  exact (h.nodeHeight_spec hx).1

/-- A pairwise incomparable subset of a tree `(T, R)`. -/
def IsTreeAntichain (R T A : V) : Prop :=
  A ⊆ T ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ⟨x, y⟩ₖ ∉ R ∧ ⟨y, x⟩ₖ ∉ R

instance IsTreeAntichain.definable : ℒₛₑₜ-relation₃[V] IsTreeAntichain := by
  unfold IsTreeAntichain
  zdef

/-- A Suslin tree: height `ω₁` with no uncountable chains and no uncountable antichains. -/
def IsSuslinTree (R T : V) : Prop :=
  IsSetTree R T ∧ treePredecessorHeightSup R T = hartogs (ω : V) ∧
    (∀ C, IsChainOn R T C → C ≤# (ω : V)) ∧
    ∀ A, IsTreeAntichain R T A → A ≤# (ω : V)

instance IsSuslinTree.definable : ℒₛₑₜ-relation[V] IsSuslinTree := by
  unfold IsSuslinTree
  zdef

/-- `y` is an immediate successor of `x` in `(T, R)`. -/
def IsImmediateTreeSuccessor (R T x y : V) : Prop :=
  x ∈ T ∧ y ∈ T ∧ x ∈ treePredecessors R T y ∧
    ¬ ∃ z ∈ T, x ∈ treePredecessors R T z ∧ z ∈ treePredecessors R T y

instance IsImmediateTreeSuccessor.definable : ℒₛₑₜ-relation₄[V] IsImmediateTreeSuccessor := by
  unfold IsImmediateTreeSuccessor
  zdef

noncomputable def treeImmediateSuccessors (R T x : V) : V :=
  sep T (fun y ↦ IsImmediateTreeSuccessor R T x y) (by zdef)

@[simp] lemma mem_treeImmediateSuccessors {R T x y : V} :
    y ∈ treeImmediateSuccessors R T x ↔ y ∈ T ∧ IsImmediateTreeSuccessor R T x y := mem_sep_iff

instance treeImmediateSuccessors.definable : ℒₛₑₜ-function₃[V] treeImmediateSuccessors := by
  have hd : ℒₛₑₜ-relation₄[V] (fun S R T x ↦ ∀ y,
    y ∈ S ↔ y ∈ T ∧ IsImmediateTreeSuccessor R T x y) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = treeImmediateSuccessors (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_treeImmediateSuccessors]

def HasUniqueTreeRoot (R T : V) : Prop :=
  ∃ r ∈ T, treePredecessors R T r = ∅ ∧
    ∀ s ∈ T, treePredecessors R T s = ∅ → s = r

instance HasUniqueTreeRoot.definable : ℒₛₑₜ-relation[V] HasUniqueTreeRoot := by
  unfold HasUniqueTreeRoot; zdef

def HasCountableTreeLevels (R T : V) : Prop := ∀ α, treeLevel R T α ≤# (ω : V)

instance HasCountableTreeLevels.definable : ℒₛₑₜ-relation[V] HasCountableTreeLevels := by
  unfold HasCountableTreeLevels; zdef

def HasInfiniteTreeSplitting (R T : V) : Prop :=
  ∀ x ∈ T, ¬ IsMaximalOn R T x → (ω : V) ≤# treeImmediateSuccessors R T x

instance HasInfiniteTreeSplitting.definable : ℒₛₑₜ-relation[V] HasInfiniteTreeSplitting := by
  unfold HasInfiniteTreeSplitting; zdef

def HasTreeLevelExtensions (R T : V) : Prop :=
  ∀ x ∈ T, ∀ α ∈ treeHeightSpectrum R T, treeNodeHeight R T x ∈ α →
    ∃ y ∈ treeLevel R T α, x ∈ treePredecessors R T y

instance HasTreeLevelExtensions.definable : ℒₛₑₜ-relation[V] HasTreeLevelExtensions := by
  unfold HasTreeLevelExtensions; zdef

def HasTreeLimitSeparation (R T : V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, IsLimitOrdinal (treeNodeHeight R T x) →
    treePredecessors R T x = treePredecessors R T y → x = y

instance HasTreeLimitSeparation.definable : ℒₛₑₜ-relation[V] HasTreeLimitSeparation := by
  unfold HasTreeLimitSeparation; zdef

/-- A normal tree: unique root, countable levels, infinite splitting at non-maximal nodes,
level extensions, and unique limits. -/
def IsNormalTree (R T : V) : Prop :=
  IsSetTree R T ∧ HasUniqueTreeRoot R T ∧ HasCountableTreeLevels R T ∧
    HasInfiniteTreeSplitting R T ∧ HasTreeLevelExtensions R T ∧ HasTreeLimitSeparation R T

instance IsNormalTree.definable : ℒₛₑₜ-relation[V] IsNormalTree := by
  unfold IsNormalTree
  zdef

theorem IsSuslinTree.isSetTree {R T : V} (h : IsSuslinTree R T) : IsSetTree R T := h.1

theorem IsNormalTree.isSetTree {R T : V} (h : IsNormalTree R T) : IsSetTree R T := h.1

theorem IsSuslinTree.chain_countable {R T C : V} (h : IsSuslinTree R T)
    (hC : IsChainOn R T C) : C ≤# (ω : V) := h.2.2.1 C hC

theorem IsSuslinTree.antichain_countable {R T A : V} (h : IsSuslinTree R T)
    (hA : IsTreeAntichain R T A) : A ≤# (ω : V) := h.2.2.2 A hA

theorem IsNormalTree.countable_level {R T : V} (h : IsNormalTree R T) (α : V) :
    treeLevel R T α ≤# (ω : V) := h.2.2.1 α

theorem IsNormalTree.infinite_immediate_successors {R T x : V} (h : IsNormalTree R T)
    (hx : x ∈ T) (hn : ¬ IsMaximalOn R T x) :
    (ω : V) ≤# treeImmediateSuccessors R T x := h.2.2.2.1 x hx hn

theorem IsNormalTree.extend_to_level {R T x α : V} (h : IsNormalTree R T)
    (hx : x ∈ T) (hα : α ∈ treeHeightSpectrum R T) (hlt : treeNodeHeight R T x ∈ α) :
    ∃ y ∈ treeLevel R T α, x ∈ treePredecessors R T y := h.2.2.2.2.1 x hx α hα hlt

theorem IsNormalTree.limit_separation {R T x y : V} (h : IsNormalTree R T)
    (hx : x ∈ T) (hy : y ∈ T) (hl : IsLimitOrdinal (treeNodeHeight R T x))
    (he : treePredecessors R T x = treePredecessors R T y) : x = y :=
  h.2.2.2.2.2 x hx y hy hl he

/-- An Aronszajn tree: an `ω₁`-tree with countable levels and no uncountable chains. -/
def IsAronszajnTree (R T : V) : Prop :=
  IsSetTree R T ∧ treePredecessorHeightSup R T = hartogs (ω : V) ∧
    HasCountableTreeLevels R T ∧ ∀ C, IsChainOn R T C → C ≤# (ω : V)

instance IsAronszajnTree.definable : ℒₛₑₜ-relation[V] IsAronszajnTree := by
  unfold IsAronszajnTree HasCountableTreeLevels
  zdef

/-! ### Tree restrictions and downward-closed subtrees -/

/-- The induced reflexive order on a smaller carrier `S`. -/
noncomputable def treeRestrictedOrder (R S : V) : V := R ∩ (S ×ˢ S)

instance treeRestrictedOrder.definable : ℒₛₑₜ-function₂[V] treeRestrictedOrder := by
  unfold treeRestrictedOrder
  zdef

@[simp] lemma kpair_mem_treeRestrictedOrder {R S x y : V} :
    ⟨x, y⟩ₖ ∈ treeRestrictedOrder R S ↔ ⟨x, y⟩ₖ ∈ R ∧ x ∈ S ∧ y ∈ S := by
  simp [treeRestrictedOrder]

theorem IsPartialOrderOn.treeRestriction {R T S : V} (h : IsPartialOrderOn R T)
    (hS : S ⊆ T) : IsPartialOrderOn (treeRestrictedOrder R S) S := by
  refine ⟨fun _ hp ↦ (mem_inter_iff.mp hp).2, ?_, ?_, ?_⟩
  · intro x hx
    exact kpair_mem_treeRestrictedOrder.mpr ⟨h.2.1 x (hS _ hx), hx, hx⟩
  · intro x hx y hy hxy hyx
    exact h.2.2.1 x (hS _ hx) y (hS _ hy)
      (kpair_mem_treeRestrictedOrder.mp hxy).1 (kpair_mem_treeRestrictedOrder.mp hyx).1
  · intro x hx y hy z hz hxy hyz
    exact kpair_mem_treeRestrictedOrder.mpr ⟨h.2.2.2 x (hS _ hx) y (hS _ hy)
      z (hS _ hz) (kpair_mem_treeRestrictedOrder.mp hxy).1
        (kpair_mem_treeRestrictedOrder.mp hyz).1, hx, hz⟩

theorem treePredecessors_restriction {R T S x : V} (hS : S ⊆ T) (hx : x ∈ S) :
    treePredecessors (treeRestrictedOrder R S) S x = treePredecessors R T x ∩ S := by
  ext y
  simp only [mem_treePredecessors, kpair_mem_treeRestrictedOrder, mem_inter_iff]
  constructor
  · rintro ⟨hy, ⟨hr, _, _⟩, hne⟩
    exact ⟨⟨hS _ hy, hr, hne⟩, hy⟩
  · rintro ⟨⟨_, hr, hne⟩, hy⟩
    exact ⟨hy, ⟨hr, hy, hx⟩, hne⟩

theorem treePredecessorOrder_restriction {R T S x : V} (hS : S ⊆ T) (hx : x ∈ S) :
    treePredecessorOrder (treeRestrictedOrder R S) S x =
      treePredecessorOrder R T x ∩
        ((treePredecessors R T x ∩ S) ×ˢ (treePredecessors R T x ∩ S)) := by
  rw [treePredecessorOrder, treePredecessors_restriction hS hx]
  ext p
  constructor
  · intro hp
    obtain ⟨hs, hp⟩ := mem_inter_iff.mp hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    have ha' := mem_inter_iff.mp ha
    have hb' := mem_inter_iff.mp hb
    have hr := (mem_inter_iff.mp (mem_sdiff_iff.mp hs).1).1
    have hn : a ≠ b := fun he ↦
      (mem_sdiff_iff.mp hs).2 (kpair_mem_identity_iff.mpr ⟨ha'.2, he⟩)
    apply mem_inter_iff.mpr
    refine ⟨mem_inter_iff.mpr ⟨?_, by simp [ha'.1, hb'.1]⟩, by simp [ha, hb]⟩
    exact mem_sdiff_iff.mpr ⟨hr, by simp [hn]⟩
  · intro hp
    obtain ⟨ho, hp⟩ := mem_inter_iff.mp hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    have ha' := mem_inter_iff.mp ha
    have hb' := mem_inter_iff.mp hb
    have hs := mem_sdiff_iff.mp (mem_inter_iff.mp ho).1
    refine mem_inter_iff.mpr ⟨mem_sdiff_iff.mpr ⟨?_, ?_⟩, by simp [ha, hb]⟩
    · exact kpair_mem_treeRestrictedOrder.mpr ⟨hs.1, ha'.2, hb'.2⟩
    · intro hi
      have he := (kpair_mem_identity_iff.mp hi).2
      exact hs.2 (kpair_mem_identity_iff.mpr ⟨hS _ ha'.2, he⟩)

/-- Arbitrary induced suborders of trees are trees. -/
theorem IsSetTree.restriction {R T S : V} (h : IsSetTree R T) (hS : S ⊆ T) :
    IsSetTree (treeRestrictedOrder R S) S := by
  refine ⟨h.1.treeRestriction hS, fun x hx ↦ ?_⟩
  rw [treePredecessorOrder_restriction hS hx, treePredecessors_restriction hS hx]
  exact (h.2 x (hS _ hx)).restrict_subset fun _ hp ↦ (mem_inter_iff.mp hp).1

theorem IsChainOn.of_treeRestriction {R T S C : V} (hS : S ⊆ T)
    (h : IsChainOn (treeRestrictedOrder R S) S C) : IsChainOn R T C :=
  ⟨subset_trans h.1 hS, fun x hx y hy ↦ (h.2 x hx y hy).imp
    (fun hr ↦ (kpair_mem_treeRestrictedOrder.mp hr).1)
    (fun hr ↦ (kpair_mem_treeRestrictedOrder.mp hr).1)⟩

theorem IsTreeAntichain.of_treeRestriction {R T S A : V} (hS : S ⊆ T)
    (h : IsTreeAntichain (treeRestrictedOrder R S) S A) : IsTreeAntichain R T A := by
  refine ⟨subset_trans h.1 hS, fun x hx y hy hne ↦ ?_⟩
  have hh := h.2 x hx y hy hne
  exact ⟨fun hr ↦ hh.1 (kpair_mem_treeRestrictedOrder.mpr ⟨hr, h.1 _ hx, h.1 _ hy⟩),
    fun hr ↦ hh.2 (kpair_mem_treeRestrictedOrder.mpr ⟨hr, h.1 _ hy, h.1 _ hx⟩)⟩

/-- Downward closure in a tree preserves predecessor sets and node heights. -/
def IsDownwardClosedTreeSubset (R T S : V) : Prop :=
  S ⊆ T ∧ ∀ x ∈ S, treePredecessors R T x ⊆ S

instance IsDownwardClosedTreeSubset.definable :
    ℒₛₑₜ-relation₃[V] IsDownwardClosedTreeSubset := by
  unfold IsDownwardClosedTreeSubset
  zdef

theorem IsDownwardClosedTreeSubset.predecessors_eq {R T S x : V}
    (h : IsDownwardClosedTreeSubset R T S) (hx : x ∈ S) :
    treePredecessors (treeRestrictedOrder R S) S x = treePredecessors R T x := by
  rw [treePredecessors_restriction h.1 hx]
  ext y
  exact ⟨fun hp ↦ (mem_inter_iff.mp hp).1, fun hp ↦ mem_inter_iff.mpr ⟨hp, h.2 x hx y hp⟩⟩

theorem IsDownwardClosedTreeSubset.predecessorOrder_eq {R T S x : V}
    (h : IsDownwardClosedTreeSubset R T S) (hx : x ∈ S) :
    treePredecessorOrder (treeRestrictedOrder R S) S x = treePredecessorOrder R T x := by
  rw [treePredecessorOrder_restriction h.1 hx]
  have he : treePredecessors R T x ∩ S = treePredecessors R T x := by
    rw [← treePredecessors_restriction h.1 hx, h.predecessors_eq hx]
  rw [he]
  ext p
  exact ⟨fun hp ↦ (mem_inter_iff.mp hp).1, fun hp ↦ mem_inter_iff.mpr ⟨hp, (mem_inter_iff.mp hp).2⟩⟩

theorem IsDownwardClosedTreeSubset.nodeHeight_eq {R T S x : V}
    (h : IsDownwardClosedTreeSubset R T S) (hx : x ∈ S) :
    treeNodeHeight (treeRestrictedOrder R S) S x = treeNodeHeight R T x := by
  simp only [treeNodeHeight, h.predecessorOrder_eq hx, h.predecessors_eq hx]

theorem IsSuslinTree.restriction_of_heightSup {R T S : V} (h : IsSuslinTree R T)
    (hS : S ⊆ T)
    (hHeight : treePredecessorHeightSup (treeRestrictedOrder R S) S = hartogs (ω : V)) :
    IsSuslinTree (treeRestrictedOrder R S) S :=
  ⟨h.1.restriction hS, hHeight,
    fun _ hC ↦ h.chain_countable (hC.of_treeRestriction hS),
    fun _ hA ↦ h.antichain_countable (hA.of_treeRestriction hS)⟩

/-! ### Heights, predecessors, ordinal-indexed trees, and immediate heights -/

@[simp] lemma kpair_mem_treePredecessorOrder {R T x u v : V} :
    ⟨u, v⟩ₖ ∈ treePredecessorOrder R T x ↔
      u ∈ treePredecessors R T x ∧ v ∈ treePredecessors R T x ∧
        ⟨u, v⟩ₖ ∈ R ∧ u ≠ v := by
  simp only [treePredecessorOrder, treeStrictOrder, mem_inter_iff, mem_sdiff_iff,
    kpair_mem_identity_iff, kpair_mem_iff]
  constructor
  · rintro ⟨⟨hr, hn⟩, hu, hv⟩
    exact ⟨hu, hv, hr, fun he ↦ hn ⟨(mem_treePredecessors.mp hu).1, he⟩⟩
  · rintro ⟨hu, hv, hr, hn⟩
    exact ⟨⟨hr, fun hh ↦ hn hh.2⟩, hu, hv⟩

theorem IsSetTree.predecessors_chain {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    IsChainOn R T (treePredecessors R T x) := by
  refine ⟨fun _ hy ↦ (mem_treePredecessors.mp hy).1, ?_⟩
  intro u hu v hv
  rcases (h.2 x hx).1.trichotomy hu hv with hr | he | hr
  · exact Or.inl (kpair_mem_treePredecessorOrder.mp hr).2.2.1
  · subst v
    exact Or.inl (h.1.2.1 u (mem_treePredecessors.mp hu).1)
  · exact Or.inr (kpair_mem_treePredecessorOrder.mp hr).2.2.1

theorem IsSetTree.predecessors_subset {R T x y : V} (h : IsSetTree R T)
    (hy : y ∈ T) (hxy : x ∈ treePredecessors R T y) :
    treePredecessors R T x ⊆ treePredecessors R T y := by
  have hx := mem_treePredecessors.mp hxy
  intro z hz
  have hz' := mem_treePredecessors.mp hz
  refine mem_treePredecessors.mpr ⟨hz'.1,
    h.1.2.2.2 z hz'.1 x hx.1 y hy hz'.2.1 hx.2.1, ?_⟩
  intro he
  subst z
  exact hx.2.2 (h.1.2.2.1 x hx.1 y hy hx.2.1 hz'.2.1)

theorem IsSetTree.predecessors_initialSegment {R T x y : V} (h : IsSetTree R T)
    (hy : y ∈ T) (hxy : x ∈ treePredecessors R T y) :
    initialSegment (treePredecessorOrder R T y) (treePredecessors R T y) x =
      treePredecessors R T x := by
  ext z
  rw [mem_initialSegment_iff, kpair_mem_treePredecessorOrder]
  constructor
  · rintro ⟨hz, _, _, hr, hn⟩
    exact mem_treePredecessors.mpr ⟨(mem_treePredecessors.mp hz).1, hr, hn⟩
  · intro hz
    have hz' := h.predecessors_subset hy hxy z hz
    have hs := mem_treePredecessors.mp hz
    exact ⟨hz', hz', hxy, hs.2.1, hs.2.2⟩

/-- A predecessor enumerated at index `α` has height `α`. -/
theorem IsSetTree.nodeHeight_of_enumeration {R T y f α x : V} (h : IsSetTree R T)
    (hy : y ∈ T)
    (hf : IsOrderIso (memRelOn (treeNodeHeight R T y)) (treeNodeHeight R T y)
      (treePredecessorOrder R T y) (treePredecessors R T y) f)
    (hα : α ∈ treeNodeHeight R T y) (hαx : ⟨α, x⟩ₖ ∈ f) :
    treeNodeHeight R T x = α := by
  have hOrd := (h.nodeHeight_spec hy).1
  have : IsOrdinal (treeNodeHeight R T y) := hOrd
  have hxP := (mem_of_mem_functions hf.1 hαx).2
  have hx := (mem_treePredecessors.mp hxP).1
  have hs := hf.restrict_initialSegment hαx
  rw [initialSegment_memRelOn_eq hα, h.predecessors_initialSegment hy hxP] at hs
  have hi : IsOrderIso (memRelOn α) α
      (treePredecessorOrder R T x) (treePredecessors R T x) (f ↾ α) := by
    refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
    intro u hu v hv
    have huH := hOrd.transitive _ hα _ hu
    have hvH := hOrd.transitive _ hα _ hv
    have huP := range_subset_of_mem_function hs.1 _ (value_mem_range hs.1 hu)
    have hvP := range_subset_of_mem_function hs.1 _ (value_mem_range hs.1 hv)
    have huY := h.predecessors_subset hy hxP _ huP
    have hvY := h.predecessors_subset hy hxP _ hvP
    have hr := hs.2.2.2 u hu v hv
    simpa only [kpair_mem_memRelOn_iff, kpair_mem_treePredecessorOrder,
      hu, hv, huH, hvH, huP, hvP, huY, hvY, true_and] using hr
  have he := (wellOrderTypeVal_eq_iff_isOrderIso (h.2 x hx)).mpr ⟨hOrd.of_mem hα, _, hi⟩
  simpa only [treeNodeHeight, wellOrderTypeValTotal_of_wellOrderOn (h.2 x hx)] using he.symm

theorem IsSetTree.nodeHeight_mem {R T x y : V} (h : IsSetTree R T)
    (hy : y ∈ T) (hxy : x ∈ treePredecessors R T y) :
    treeNodeHeight R T x ∈ treeNodeHeight R T y := by
  obtain ⟨_, f, hf⟩ := h.nodeHeight_spec hy
  have hxR : x ∈ range f := hf.2.2.1.symm ▸ hxy
  obtain ⟨α, hαx⟩ := mem_range_iff.mp hxR
  have hα := (mem_of_mem_functions hf.1 hαx).1
  rw [h.nodeHeight_of_enumeration hy hf hα hαx]
  exact hα

/-- Every smaller height occurs uniquely below a node. -/
theorem IsSetTree.existsUnique_predecessor_at_height {R T y α : V} (h : IsSetTree R T)
    (hy : y ∈ T) (hα : α ∈ treeNodeHeight R T y) :
    ∃! x, x ∈ treePredecessors R T y ∧ treeNodeHeight R T x = α := by
  obtain ⟨_, f, hf⟩ := h.nodeHeight_spec hy
  obtain ⟨x, hxP, hαx⟩ := exists_of_mem_function hf.1 α hα
  refine ⟨x, ⟨hxP, h.nodeHeight_of_enumeration hy hf hα hαx⟩, ?_⟩
  intro z hz
  have hzR : z ∈ range f := hf.2.2.1.symm ▸ hz.1
  obtain ⟨β, hβz⟩ := mem_range_iff.mp hzR
  have hβ := (mem_of_mem_functions hf.1 hβz).1
  have he : β = α := (h.nodeHeight_of_enumeration hy hf hβ hβz).symm.trans hz.2
  subst β
  exact (IsFunction.of_mem hf.1).unique hβz hαx

theorem IsSetTree.level_antichain {R T : V} (h : IsSetTree R T) (α : V) :
    IsTreeAntichain R T (treeLevel R T α) := by
  refine ⟨fun _ hx ↦ (mem_treeLevel.mp hx).1, ?_⟩
  intro x hx y hy hne
  have hx' := mem_treeLevel.mp hx
  have hy' := mem_treeLevel.mp hy
  have hn (u v : V) (hu : u ∈ T) (hv : v ∈ T)
      (heu : treeNodeHeight R T u = α) (hev : treeNodeHeight R T v = α)
      (hne : u ≠ v) (hr : ⟨u, v⟩ₖ ∈ R) : False := by
    have hh := h.nodeHeight_mem hv (mem_treePredecessors.mpr ⟨hu, hr, hne⟩)
    rw [heu, hev] at hh
    exact mem_irrefl α hh
  exact ⟨hn x y hx'.1 hy'.1 hx'.2 hy'.2 hne, hn y x hy'.1 hx'.1 hy'.2 hx'.2 hne.symm⟩

theorem IsSuslinTree.countable_levels {R T : V} (h : IsSuslinTree R T) :
    HasCountableTreeLevels R T := fun α ↦ h.antichain_countable (h.1.level_antichain α)

theorem IsSuslinTree.isAronszajnTree {R T : V} (h : IsSuslinTree R T) : IsAronszajnTree R T :=
  ⟨h.1, h.2.1, h.countable_levels, h.2.2.1⟩

theorem IsSuslinTree.predecessors_countable {R T x : V} (h : IsSuslinTree R T)
    (hx : x ∈ T) : treePredecessors R T x ≤# (ω : V) :=
  h.chain_countable (h.1.predecessors_chain hx)

theorem IsSuslinTree.nodeHeight_countable {R T x : V} (h : IsSuslinTree R T)
    (hx : x ∈ T) : treeNodeHeight R T x ≤# (ω : V) := by
  obtain ⟨_, _, hf⟩ := h.1.nodeHeight_spec hx
  exact (CardEQ.of_bijective hf.bijective).le.trans (h.predecessors_countable hx)

/-- A partial order on an ordinal is a tree if predecessors form chains and strict comparisons
advance the ordinal index. -/
theorem IsPartialOrderOn.isSetTree_of_ordinal_indices {S θ : V}
    (h : IsPartialOrderOn S θ) (hθ : IsOrdinal θ)
    (hAdvance : ∀ i ∈ θ, ∀ j ∈ θ, ⟨i, j⟩ₖ ∈ S → i ≠ j → i ∈ j)
    (hPred : ∀ k ∈ θ, IsChainOn S θ (treePredecessors S θ k)) : IsSetTree S θ := by
  refine ⟨h, fun k hk ↦ ?_⟩
  have hp := hPred k hk
  have hEq : treePredecessorOrder S θ k = memRelOn (treePredecessors S θ k) := by
    ext p
    constructor
    · intro hmem
      obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod_iff.mp (mem_inter_iff.mp hmem).2
      have hs := kpair_mem_treePredecessorOrder.mp hmem
      exact kpair_mem_memRelOn_iff.mpr
        ⟨hi, hj, hAdvance i (hp.1 _ hi) j (hp.1 _ hj) hs.2.2.1 hs.2.2.2⟩
    · intro hmem
      obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod_iff.mp (mem_sep_iff.mp hmem).1
      have hij := (kpair_mem_memRelOn_iff.mp hmem).2.2
      have hne : i ≠ j := fun he ↦ mem_irrefl j (he ▸ hij)
      refine kpair_mem_treePredecessorOrder.mpr ⟨hi, hj, ?_, hne⟩
      rcases hp.2 i hi j hj with hs | hs
      · exact hs
      · have hji := hAdvance j (hp.1 _ hj) i (hp.1 _ hi) hs (Ne.symm hne)
        exact (mem_irrefl j ((hθ.of_mem (hp.1 _ hj)).transitive _ hij _ hji)).elim
  rw [hEq]
  have : IsOrdinal θ := hθ
  exact wellOrderOn_memRelOn_subset hp.1

theorem IsSetTree.predecessor_of_height_mem_on_chain {R T C x y : V} (h : IsSetTree R T)
    (hC : IsChainOn R T C) (hx : x ∈ C) (hy : y ∈ C)
    (hlt : treeNodeHeight R T x ∈ treeNodeHeight R T y) : x ∈ treePredecessors R T y := by
  have hn : x ≠ y := fun he ↦ by subst y; exact mem_irrefl _ hlt
  rcases hC.2 x hx y hy with hr | hr
  · exact mem_treePredecessors.mpr ⟨hC.1 _ hx, hr, hn⟩
  · exact (mem_asymm hlt (h.nodeHeight_mem (hC.1 _ hx)
      (mem_treePredecessors.mpr ⟨hC.1 _ hy, hr, hn.symm⟩))).elim

theorem IsSetTree.not_limitHeight_of_immediate {R T x y : V} (h : IsSetTree R T)
    (hi : IsImmediateTreeSuccessor R T x y) : ¬ IsLimitOrdinal (treeNodeHeight R T y) := by
  intro hl
  have hxP := hi.2.2.1
  have hlt := h.nodeHeight_mem hi.2.1 hxP
  have hs := hl.succ_mem hlt
  obtain ⟨z, ⟨hzP, hzHeight⟩, _⟩ := h.existsUnique_predecessor_at_height hi.2.1 hs
  have hxzHeight : treeNodeHeight R T x ∈ treeNodeHeight R T z := by
    rw [hzHeight]
    exact mem_succ_self _
  have hxz := h.predecessor_of_height_mem_on_chain (h.predecessors_chain hi.2.1)
    hxP hzP hxzHeight
  exact hi.2.2.2 ⟨z, (mem_treePredecessors.mp hzP).1, hxz, hzP⟩

theorem treeNodeHeight_eq_of_predecessors_eq {R T x y : V}
    (he : treePredecessors R T x = treePredecessors R T y) :
    treeNodeHeight R T x = treeNodeHeight R T y := by
  simp only [treeNodeHeight, treePredecessorOrder, he]

/-! ### Upper cones, uncountable cores, and Suslin pruning -/

/-- The upper cone of `x` in `(T, R)`, including `x`. -/
noncomputable def treeUpperCone (R T x : V) : V := {y ∈ T ; ⟨x, y⟩ₖ ∈ R}

@[simp] lemma mem_treeUpperCone {R T x y : V} :
    y ∈ treeUpperCone R T x ↔ y ∈ T ∧ ⟨x, y⟩ₖ ∈ R := mem_sep_iff

instance treeUpperCone.definable : ℒₛₑₜ-function₃[V] treeUpperCone := by
  have hd : ℒₛₑₜ-relation₄[V] (fun U R T x ↦ ∀ y,
    y ∈ U ↔ y ∈ T ∧ ⟨x, y⟩ₖ ∈ R) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = treeUpperCone (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_treeUpperCone]

/-- Nodes with uncountable upper cones. -/
noncomputable def treeUncountableCore (R T : V) : V :=
  sep T (fun x ↦ ¬ treeUpperCone R T x ≤# (ω : V)) (by zdef)

@[simp] lemma mem_treeUncountableCore {R T x : V} :
    x ∈ treeUncountableCore R T ↔ x ∈ T ∧ ¬ treeUpperCone R T x ≤# (ω : V) := mem_sep_iff

instance treeUncountableCore.definable : ℒₛₑₜ-function₂[V] treeUncountableCore := by
  have hd : ℒₛₑₜ-relation₃[V] (fun U R T ↦ ∀ x,
    x ∈ U ↔ x ∈ T ∧ ¬ treeUpperCone R T x ≤# (ω : V)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = treeUncountableCore (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_treeUncountableCore]

theorem IsPartialOrderOn.upperCone_antitone {R T x y : V} (h : IsPartialOrderOn R T)
    (hx : x ∈ T) (hy : y ∈ T) (hxy : ⟨x, y⟩ₖ ∈ R) :
    treeUpperCone R T y ⊆ treeUpperCone R T x := fun z hz ↦ by
  have hz' := mem_treeUpperCone.mp hz
  exact mem_treeUpperCone.mpr ⟨hz'.1, h.2.2.2 x hx y hy z hz'.1 hxy hz'.2⟩

theorem IsSetTree.uncountableCore_downwardClosed {R T : V} (h : IsSetTree R T) :
    IsDownwardClosedTreeSubset R T (treeUncountableCore R T) := by
  refine ⟨fun _ hx ↦ (mem_treeUncountableCore.mp hx).1, ?_⟩
  intro x hx y hy
  have hx' := mem_treeUncountableCore.mp hx
  have hy' := mem_treePredecessors.mp hy
  refine mem_treeUncountableCore.mpr ⟨hy'.1, fun hc ↦ hx'.2 ?_⟩
  exact (cardLE_of_subset (h.1.upperCone_antitone hy'.1 hx'.1 hy'.2.1)).trans hc

theorem IsSetTree.uncountableCore_isSetTree {R T : V} (h : IsSetTree R T) :
    IsSetTree (treeRestrictedOrder R (treeUncountableCore R T)) (treeUncountableCore R T) :=
  h.restriction h.uncountableCore_downwardClosed.1

theorem IsSetTree.uncountableCore_nodeHeight {R T x : V} (h : IsSetTree R T)
    (hx : x ∈ treeUncountableCore R T) :
    treeNodeHeight (treeRestrictedOrder R (treeUncountableCore R T))
      (treeUncountableCore R T) x = treeNodeHeight R T x :=
  h.uncountableCore_downwardClosed.nodeHeight_eq hx

theorem IsSuslinTree.uncountableCore_chain_countable {R T C : V} (h : IsSuslinTree R T)
    (hC : IsChainOn (treeRestrictedOrder R (treeUncountableCore R T))
      (treeUncountableCore R T) C) : C ≤# (ω : V) :=
  h.chain_countable (hC.of_treeRestriction h.1.uncountableCore_downwardClosed.1)

theorem IsSuslinTree.uncountableCore_antichain_countable {R T A : V} (h : IsSuslinTree R T)
    (hA : IsTreeAntichain (treeRestrictedOrder R (treeUncountableCore R T))
      (treeUncountableCore R T) A) : A ≤# (ω : V) :=
  h.antichain_countable (hA.of_treeRestriction h.1.uncountableCore_downwardClosed.1)

theorem IsSetTree.upperCone_uniqueRoot {R T r : V} (h : IsSetTree R T) (hr : r ∈ T) :
    HasUniqueTreeRoot (treeRestrictedOrder R (treeUpperCone R T r)) (treeUpperCone R T r) := by
  have hrU : r ∈ treeUpperCone R T r := mem_treeUpperCone.mpr ⟨hr, h.1.2.1 r hr⟩
  refine ⟨r, hrU, ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      have hh := mem_treePredecessors.mp hy
      have hyU := mem_treeUpperCone.mp hh.1
      have hyr := (kpair_mem_treeRestrictedOrder.mp hh.2.1).1
      exact False.elim (hh.2.2 (h.1.2.2.1 y hyU.1 r hr hyr hyU.2))
    · simp
  · intro s hs he
    by_contra hne
    have hsU := mem_treeUpperCone.mp hs
    have hp : r ∈ treePredecessors (treeRestrictedOrder R (treeUpperCone R T r))
        (treeUpperCone R T r) s := mem_treePredecessors.mpr
      ⟨hrU, kpair_mem_treeRestrictedOrder.mpr ⟨hsU.2, hrU, hs⟩, Ne.symm hne⟩
    rw [he] at hp
    simp at hp

theorem IsSetTree.upperCone_isSetTree {R T r : V} (h : IsSetTree R T) :
    IsSetTree (treeRestrictedOrder R (treeUpperCone R T r)) (treeUpperCone R T r) :=
  h.restriction fun _ hx ↦ (mem_treeUpperCone.mp hx).1

/-- The minimal elements of `A` in `(T, R)`. -/
noncomputable def treeMinimalElements (R T A : V) : V :=
  sep A (fun x ↦ ∀ y ∈ treePredecessors R T x, y ∉ A) (by zdef)

@[simp] lemma mem_treeMinimalElements {R T A x : V} :
    x ∈ treeMinimalElements R T A ↔ x ∈ A ∧ ∀ y ∈ treePredecessors R T x, y ∉ A := mem_sep_iff

instance treeMinimalElements.definable : ℒₛₑₜ-function₃[V] treeMinimalElements := by
  have hd : ℒₛₑₜ-relation₄[V] (fun M R T A ↦ ∀ x,
    x ∈ M ↔ x ∈ A ∧ ∀ y ∈ treePredecessors R T x, y ∉ A) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = treeMinimalElements (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_treeMinimalElements]

theorem treeMinimalElements_antichain {R T A : V} (hA : A ⊆ T) :
    IsTreeAntichain R T (treeMinimalElements R T A) := by
  refine ⟨fun _ hx ↦ hA _ (mem_treeMinimalElements.mp hx).1, ?_⟩
  intro x hx y hy hne
  have hx' := mem_treeMinimalElements.mp hx
  have hy' := mem_treeMinimalElements.mp hy
  exact ⟨fun hr ↦ hy'.2 x (mem_treePredecessors.mpr ⟨hA _ hx'.1, hr, hne⟩) hx'.1,
    fun hr ↦ hx'.2 y (mem_treePredecessors.mpr ⟨hA _ hy'.1, hr, hne.symm⟩) hy'.1⟩

theorem IsSetTree.exists_minimal_ancestor {R T A x : V} (h : IsSetTree R T)
    (hA : A ⊆ T) (hx : x ∈ A) :
    ∃ m ∈ treeMinimalElements R T A, ⟨m, x⟩ₖ ∈ R := by
  by_cases hn : ∀ y ∈ treePredecessors R T x, y ∉ A
  · exact ⟨x, mem_treeMinimalElements.mpr ⟨hx, hn⟩, h.1.2.1 x (hA _ hx)⟩
  push Not at hn
  obtain ⟨y, hyP, hyA⟩ := hn
  let B := treePredecessors R T x ∩ A
  have hBP : B ⊆ treePredecessors R T x := fun _ hb ↦ (mem_inter_iff.mp hb).1
  have hBn : IsNonempty B := ⟨y, mem_inter_iff.mpr ⟨hyP, hyA⟩⟩
  obtain ⟨m, hm⟩ := (h.2 x (hA _ hx)).2 B hBP hBn
  have hm' := mem_inter_iff.mp hm.1
  refine ⟨m, mem_treeMinimalElements.mpr ⟨hm'.2, ?_⟩, (mem_treePredecessors.mp hm'.1).2.1⟩
  intro z hzP hzA
  have hzX := h.predecessors_subset (hA _ hx) hm'.1 z hzP
  rcases hm.2 z (mem_inter_iff.mpr ⟨hzX, hzA⟩) with he | hr
  · exact (mem_treePredecessors.mp hzP).2.2 he
  · have hzm : ⟨z, m⟩ₖ ∈ treePredecessorOrder R T x :=
      kpair_mem_treePredecessorOrder.mpr
        ⟨hzX, hm'.1, (mem_treePredecessors.mp hzP).2.1, (mem_treePredecessors.mp hzP).2.2⟩
    exact (h.2 x (hA _ hx)).1.asymm hm'.1 hzX hr hzm

/-- In a Suslin tree, a set of nodes with countable upper cones is countable. -/
theorem IsSuslinTree.countable_of_countable_upperCones {R T A : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hA : A ⊆ T)
    (hc : ∀ x ∈ A, treeUpperCone R T x ≤# (ω : V)) : A ≤# (ω : V) := by
  let M := treeMinimalElements R T A
  have hDef : ℒₛₑₜ-function₁[V] (fun x : V ↦ treeUpperCone R T x) :=
    Language.DefinableFunction₃.comp (F := treeUpperCone) inferInstance inferInstance inferInstance
  have hMap : ∀ x ∈ M, treeUpperCone R T x ∈ ℘ T := fun _ _ ↦ mem_power_iff.mpr sep_subset
  let q := graphOfDefinable M (℘ T) (fun x ↦ treeUpperCone R T x) hDef
  have hq : q ∈ (℘ T) ^ M := graphOfDefinable_mem_function hDef hMap
  have hv (x : V) (hx : x ∈ M) : q ‘ x = treeUpperCone R T x :=
    value_graphOfDefinable hDef hMap hx
  have hUnion : ⋃ˢ range q ≤# (ω : V) := hAC.sUnion_cardLE_of_bound isCardinal_ω
    (subset_refl _) ((hAC.range_cardLE hq).trans (h.antichain_countable
      (treeMinimalElements_antichain hA))) fun U hU ↦ by
        obtain ⟨x, hxU⟩ := mem_range_iff.mp hU
        obtain ⟨hx, _, rfl⟩ := kpair_mem_graphOfDefinable_iff.mp hxU
        exact hc x (mem_treeMinimalElements.mp hx).1
  apply (cardLE_of_subset (Y := ⋃ˢ range q) ?_).trans hUnion
  intro x hx
  obtain ⟨m, hm, hmx⟩ := h.1.exists_minimal_ancestor hA hx
  exact mem_sUnion_iff.mpr ⟨q ‘ m, value_mem_range hq hm,
    (hv m hm).symm ▸ mem_treeUpperCone.mpr ⟨hA _ hx, hmx⟩⟩

theorem IsSuslinTree.outside_uncountableCore_countable {R T : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) : T \ treeUncountableCore R T ≤# (ω : V) := by
  apply h.countable_of_countable_upperCones hAC fun _ hx ↦ (mem_sdiff_iff.mp hx).1
  intro x hx
  have hx' := mem_sdiff_iff.mp hx
  by_contra hn
  exact hx'.2 (mem_treeUncountableCore.mpr ⟨hx'.1, hn⟩)

theorem IsSuslinTree.countable_height_bound {R T A : V} (h : IsSuslinTree R T)
    (hAC : HasChoice V) (hA : A ⊆ T) (hc : A ≤# (ω : V)) :
    ∃ β, IsOrdinal β ∧ β ≤# (ω : V) ∧ ∀ x ∈ A, treeNodeHeight R T x ⊆ β := by
  have hDef : ℒₛₑₜ-function₁[V] (fun x : V ↦ treeNodeHeight R T x) :=
    Language.DefinableFunction₃.comp (F := treeNodeHeight)
      inferInstance inferInstance inferInstance
  have hMap : ∀ x ∈ A, treeNodeHeight R T x ∈ treeHeightSpectrum R T :=
    fun x hx ↦ mem_treeHeightSpectrum.mpr ⟨x, hA _ hx, rfl⟩
  let q := graphOfDefinable A (treeHeightSpectrum R T) (fun x ↦ treeNodeHeight R T x) hDef
  have hq : q ∈ (treeHeightSpectrum R T) ^ A := graphOfDefinable_mem_function hDef hMap
  have hv (x : V) (hx : x ∈ A) : q ‘ x = treeNodeHeight R T x :=
    value_graphOfDefinable hDef hMap hx
  have hSpec (α : V) (hα : α ∈ range q) : ∃ x ∈ A, α = treeNodeHeight R T x := by
    obtain ⟨x, hxα⟩ := mem_range_iff.mp hα
    obtain ⟨hx, _, rfl⟩ := kpair_mem_graphOfDefinable_iff.mp hxα
    exact ⟨x, hx, rfl⟩
  refine ⟨⋃ˢ range q, IsOrdinal.sUnion fun α hα ↦ ?_, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hSpec α hα
    exact (h.1.nodeHeight_spec (hA _ hx)).1
  · apply hAC.sUnion_cardLE_of_bound isCardinal_ω (subset_refl _) ((hAC.range_cardLE hq).trans hc)
    intro α hα
    obtain ⟨x, hx, rfl⟩ := hSpec α hα
    exact h.nodeHeight_countable (hA _ hx)
  · intro x hx
    rw [← hv x hx]
    exact subset_sUnion_of_mem (value_mem_range hq hx)

/-! ### Chain well-ordering, bounded cuts, branches, and branch divergence -/

/-- The strict tree order induced on a chain `C`. -/
noncomputable def treeChainOrder (R T C : V) : V :=
  treeRestrictedOrder (treeStrictOrder R T) C

instance treeChainOrder.definable : ℒₛₑₜ-function₃[V] treeChainOrder := by
  unfold treeChainOrder
  zdef

lemma kpair_mem_treeChainOrder {R T C x y : V} (hC : C ⊆ T) :
    ⟨x, y⟩ₖ ∈ treeChainOrder R T C ↔ x ∈ C ∧ y ∈ C ∧ ⟨x, y⟩ₖ ∈ R ∧ x ≠ y := by
  simp only [treeChainOrder, kpair_mem_treeRestrictedOrder, treeStrictOrder,
    mem_sdiff_iff, kpair_mem_identity_iff]
  constructor
  · rintro ⟨⟨hr, hn⟩, hx, hy⟩
    exact ⟨hx, hy, hr, fun he ↦ hn ⟨hC _ hx, he⟩⟩
  · rintro ⟨hx, hy, hr, hn⟩
    exact ⟨⟨hr, fun he ↦ hn he.2⟩, hx, hy⟩

/-- Every chain in a set tree is well-ordered. -/
theorem IsSetTree.chain_wellOrder {R T C : V} (h : IsSetTree R T)
    (hC : IsChainOn R T C) : IsWellOrderOn (treeChainOrder R T C) C := by
  refine ⟨⟨fun _ hp ↦ (mem_inter_iff.mp hp).2, ?_, ?_, ?_⟩, ?_⟩
  · intro x _ hh
    exact ((kpair_mem_treeChainOrder hC.1).mp hh).2.2.2 rfl
  · intro x hx y hy z hz hxy hyz
    have hxy' := (kpair_mem_treeChainOrder hC.1).mp hxy
    have hyz' := (kpair_mem_treeChainOrder hC.1).mp hyz
    refine (kpair_mem_treeChainOrder hC.1).mpr ⟨hx, hz,
      h.1.2.2.2 x (hC.1 _ hx) y (hC.1 _ hy) z (hC.1 _ hz) hxy'.2.2.1 hyz'.2.2.1, ?_⟩
    intro he
    subst z
    exact hxy'.2.2.2 (h.1.2.2.1 x (hC.1 _ hx) y (hC.1 _ hy) hxy'.2.2.1 hyz'.2.2.1)
  · intro x hx y hy
    by_cases he : x = y
    · exact Or.inr (Or.inl he)
    rcases hC.2 x hx y hy with hr | hr
    · exact Or.inl ((kpair_mem_treeChainOrder hC.1).mpr ⟨hx, hy, hr, he⟩)
    · exact Or.inr (Or.inr ((kpair_mem_treeChainOrder hC.1).mpr ⟨hy, hx, hr, Ne.symm he⟩))
  · intro A hA hn
    obtain ⟨x, hx⟩ := hn
    obtain ⟨m, hm, _⟩ := h.exists_minimal_ancestor (subset_trans hA hC.1) hx
    have hm' := mem_treeMinimalElements.mp hm
    refine ⟨m, hm'.1, fun a ha ↦ ?_⟩
    by_cases he : a = m
    · exact Or.inl he
    right
    rcases hC.2 m (hA _ hm'.1) a (hA _ ha) with hr | hr
    · exact (kpair_mem_treeChainOrder hC.1).mpr ⟨hA _ hm'.1, hA _ ha, hr, Ne.symm he⟩
    · exact (hm'.2 a (mem_treePredecessors.mpr ⟨hC.1 _ (hA _ ha), hr, he⟩) ha).elim

/-- The closed predecessor chain `↓x = {y ∈ T ; y ≤ x}`. -/
noncomputable def treeClosedPredecessors (R T x : V) : V := insert x (treePredecessors R T x)

instance treeClosedPredecessors.definable : ℒₛₑₜ-function₃[V] treeClosedPredecessors := by
  unfold treeClosedPredecessors
  zdef

lemma mem_treeClosedPredecessors {R T x y : V} (h : IsSetTree R T) (hx : x ∈ T) :
    y ∈ treeClosedPredecessors R T x ↔ y ∈ T ∧ ⟨y, x⟩ₖ ∈ R := by
  simp only [treeClosedPredecessors, mem_insert, mem_treePredecessors]
  constructor
  · rintro (rfl | ⟨hy, hr, _⟩)
    · exact ⟨hx, h.1.2.1 _ hx⟩
    · exact ⟨hy, hr⟩
  · rintro ⟨hy, hr⟩
    by_cases he : y = x
    · exact Or.inl he
    · exact Or.inr ⟨hy, hr, he⟩

theorem IsSetTree.closedPredecessors_chain {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    IsChainOn R T (treeClosedPredecessors R T x) := by
  refine ⟨fun _ hy ↦ ((mem_treeClosedPredecessors h hx).mp hy).1, ?_⟩
  intro u hu v hv
  rcases mem_insert.mp hu with he | huP
  · subst u
    exact Or.inr ((mem_treeClosedPredecessors h hx).mp hv).2
  rcases mem_insert.mp hv with he | hvP
  · subst v
    exact Or.inl ((mem_treeClosedPredecessors h hx).mp hu).2
  exact (h.predecessors_chain hx).2 u huP v hvP

theorem IsSetTree.closedPredecessors_downwardClosed {R T x : V}
    (h : IsSetTree R T) (hx : x ∈ T) :
    IsDownwardClosedTreeSubset R T (treeClosedPredecessors R T x) := by
  refine ⟨fun _ hy ↦ ((mem_treeClosedPredecessors h hx).mp hy).1, ?_⟩
  intro y hy z hz
  have hy' := (mem_treeClosedPredecessors h hx).mp hy
  have hz' := mem_treePredecessors.mp hz
  exact (mem_treeClosedPredecessors h hx).mpr ⟨hz'.1,
    h.1.2.2.2 z hz'.1 y hy'.1 x hx hz'.2.1 hy'.2⟩

theorem IsSetTree.predecessors_downwardClosed {R T x : V}
    (h : IsSetTree R T) (hx : x ∈ T) :
    IsDownwardClosedTreeSubset R T (treePredecessors R T x) :=
  ⟨fun _ hy ↦ (mem_treePredecessors.mp hy).1, fun _ hy ↦ h.predecessors_subset hx hy⟩

/-- Bounded downward-closed chains (cuts) of a tree `(T, R)`. -/
noncomputable def treeCutCarrier (R T : V) : V :=
  sep (℘ T) (fun C ↦ IsDownwardClosedTreeSubset R T C ∧
    ∃ x ∈ T, C ⊆ treeClosedPredecessors R T x) (by zdef)

@[simp] lemma mem_treeCutCarrier {R T C : V} :
    C ∈ treeCutCarrier R T ↔ IsDownwardClosedTreeSubset R T C ∧
      ∃ x ∈ T, C ⊆ treeClosedPredecessors R T x := by
  simp only [treeCutCarrier, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩

instance treeCutCarrier.definable : ℒₛₑₜ-function₂[V] treeCutCarrier := by
  have hd : ℒₛₑₜ-relation₃[V] (fun K R T ↦ ∀ C,
    C ∈ K ↔ IsDownwardClosedTreeSubset R T C ∧
      ∃ x ∈ T, C ⊆ treeClosedPredecessors R T x) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = treeCutCarrier (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_treeCutCarrier]

theorem IsSetTree.cut_chain {R T C : V} (h : IsSetTree R T) (hC : C ∈ treeCutCarrier R T) :
    IsChainOn R T C := by
  obtain ⟨hd, x, hx, hb⟩ := mem_treeCutCarrier.mp hC
  exact ⟨hd.1, fun u hu v hv ↦ (h.closedPredecessors_chain hx).2 u (hb _ hu) v (hb _ hv)⟩

theorem IsSetTree.closedPredecessors_mem_cuts {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    treeClosedPredecessors R T x ∈ treeCutCarrier R T :=
  mem_treeCutCarrier.mpr ⟨h.closedPredecessors_downwardClosed hx, x, hx, subset_refl _⟩

theorem IsSetTree.predecessors_mem_cuts {R T x : V} (h : IsSetTree R T) (hx : x ∈ T) :
    treePredecessors R T x ∈ treeCutCarrier R T :=
  mem_treeCutCarrier.mpr ⟨h.predecessors_downwardClosed hx, x, hx,
    fun _ hy ↦ mem_insert.mpr (Or.inr hy)⟩

theorem IsSetTree.proper_downwardClosed_eq_predecessors {R T B C : V}
    (h : IsSetTree R T) (hC : IsChainOn R T C)
    (hdC : IsDownwardClosedTreeSubset R T C) (hdB : IsDownwardClosedTreeSubset R T B)
    (hBC : B ⊆ C) (hne : B ≠ C) :
    ∃ y ∈ C, B = treePredecessors R T y := by
  have hn : IsNonempty (C \ B) := by
    by_contra hh
    apply hne
    apply subset_antisymm hBC
    intro y hy
    by_contra hyB
    exact hh ⟨y, mem_sdiff_iff.mpr ⟨hy, hyB⟩⟩
  have hSub : C \ B ⊆ C := fun _ hy ↦ (mem_sdiff_iff.mp hy).1
  obtain ⟨y, hy, hleast⟩ := (h.chain_wellOrder hC).2 (C \ B) hSub hn
  have hy' := mem_sdiff_iff.mp hy
  refine ⟨y, hy'.1, subset_antisymm ?_ ?_⟩
  · intro z hz
    have hneZY : z ≠ y := fun he ↦ hy'.2 (he ▸ hz)
    rcases hC.2 z (hBC _ hz) y hy'.1 with hr | hr
    · exact mem_treePredecessors.mpr ⟨hdB.1 _ hz, hr, hneZY⟩
    · exact (hy'.2 (hdB.2 z hz y (mem_treePredecessors.mpr
        ⟨hC.1 _ hy'.1, hr, hneZY.symm⟩))).elim
  · intro z hz
    by_contra hzB
    have hzC := hdC.2 y hy'.1 z hz
    rcases hleast z (mem_sdiff_iff.mpr ⟨hzC, hzB⟩) with he | hr
    · exact (mem_treePredecessors.mp hz).2.2 he
    · have hyz := (kpair_mem_treeChainOrder hC.1).mp hr
      exact hyz.2.2.2 (h.1.2.2.1 y (hC.1 _ hy'.1) z (hC.1 _ hzC)
        hyz.2.2.1 (mem_treePredecessors.mp hz).2.1)

theorem IsSetTree.cut_cases {R T C : V} (h : IsSetTree R T) (hC : C ∈ treeCutCarrier R T) :
    ∃ x ∈ T, C = treePredecessors R T x ∨ C = treeClosedPredecessors R T x := by
  obtain ⟨hd, x, hx, hb⟩ := mem_treeCutCarrier.mp hC
  by_cases he : C = treeClosedPredecessors R T x
  · exact ⟨x, hx, Or.inr he⟩
  obtain ⟨y, hy, he⟩ := h.proper_downwardClosed_eq_predecessors (h.closedPredecessors_chain hx)
    (h.closedPredecessors_downwardClosed hx) hd hb he
  exact ⟨y, ((mem_treeClosedPredecessors h hx).mp hy).1, Or.inl he⟩

theorem IsSetTree.closedPredecessors_subset_iff {R T x y : V} (h : IsSetTree R T)
    (hx : x ∈ T) (hy : y ∈ T) :
    treeClosedPredecessors R T x ⊆ treeClosedPredecessors R T y ↔ ⟨x, y⟩ₖ ∈ R := by
  constructor
  · intro hs
    exact ((mem_treeClosedPredecessors h hy).mp (hs x (mem_insert.mpr (Or.inl rfl)))).2
  · intro hr z hz
    have hz' := (mem_treeClosedPredecessors h hx).mp hz
    exact (mem_treeClosedPredecessors h hy).mpr ⟨hz'.1, h.1.2.2.2 z hz'.1 x hx y hy hz'.2 hr⟩

theorem IsSetTree.closedPredecessors_injective {R T x y : V} (h : IsSetTree R T)
    (hx : x ∈ T) (hy : y ∈ T)
    (he : treeClosedPredecessors R T x = treeClosedPredecessors R T y) : x = y :=
  h.1.2.2.1 x hx y hy ((h.closedPredecessors_subset_iff hx hy).mp (he ▸ subset_refl _))
    ((h.closedPredecessors_subset_iff hy hx).mp (he ▸ subset_refl _))

/-- The set of inclusion-maximal chains (branches) of `(T, R)`. -/
noncomputable def treeBranches (R T : V) : V :=
  sep (℘ T) (fun B ↦ IsMaximalChainOn R T B) (by zdef)

@[simp] theorem mem_treeBranches {R T B : V} :
    B ∈ treeBranches R T ↔ IsMaximalChainOn R T B := by
  simp only [treeBranches, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩

instance treeBranches.definable : ℒₛₑₜ-function₂[V] treeBranches := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S R T ↦ ∀ B, B ∈ S ↔ IsMaximalChainOn R T B) := by
    zdef
  apply hd.of_iff
  intro v
  change v 0 = treeBranches (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_treeBranches]

theorem IsMaximalChainOn.downwardClosed {R T B : V}
    (h : IsMaximalChainOn R T B) (hT : IsSetTree R T) : IsDownwardClosedTreeSubset R T B := by
  refine ⟨h.1.1, ?_⟩
  intro x hx y hy
  have hy' := mem_treePredecessors.mp hy
  apply h.mem_of_comparable hT.1 hy'.1
  intro z hz
  rcases h.1.2 x hx z hz with hxz | hzx
  · exact Or.inl (hT.1.2.2.2 y hy'.1 x (h.1.1 _ hx) z (h.1.1 _ hz) hy'.2.1 hxz)
  · exact (hT.closedPredecessors_chain (h.1.1 _ hx)).2 y
      ((mem_treeClosedPredecessors hT (h.1.1 _ hx)).mpr ⟨hy'.1, hy'.2.1⟩) z
      ((mem_treeClosedPredecessors hT (h.1.1 _ hx)).mpr ⟨h.1.1 _ hz, hzx⟩)

theorem IsMaximalChainOn.mem_of_below {R T B x y : V}
    (h : IsMaximalChainOn R T B) (hT : IsSetTree R T)
    (hy : y ∈ B) (hx : x ∈ T) (hxy : ⟨x, y⟩ₖ ∈ R) : x ∈ B := by
  by_cases he : x = y
  · exact he ▸ hy
  · exact (h.downwardClosed hT).2 y hy x (mem_treePredecessors.mpr ⟨hx, hxy, he⟩)

theorem IsSetTree.exists_branch_through {R T x : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hx : x ∈ T) : ∃ B ∈ treeBranches R T, x ∈ B := by
  obtain ⟨B, hB, hSub⟩ := (h.closedPredecessors_chain hx).exists_maximal_extension hAC
  exact ⟨B, mem_treeBranches.mpr hB, hSub x (mem_insert.mpr (Or.inl rfl))⟩

theorem IsMaximalChainOn.exists_incompatible {R T B C : V}
    (hB : IsMaximalChainOn R T B) (hC : IsMaximalChainOn R T C)
    (hT : IsPartialOrderOn R T) (hne : B ≠ C) :
    ∃ x ∈ B, ∃ y ∈ C, ⟨x, y⟩ₖ ∉ R ∧ ⟨y, x⟩ₖ ∉ R := by
  classical
  have hx : ∃ x ∈ B, x ∉ C := by
    by_contra hn
    have hBC : B ⊆ C := fun x hxB ↦ by
      by_contra hxC
      exact hn ⟨x, hxB, hxC⟩
    exact hne (hB.2 C hC.1 hBC).symm
  obtain ⟨x, hxB, hxC⟩ := hx
  refine ⟨x, hxB, ?_⟩
  by_contra hn
  apply hxC
  apply hC.mem_of_comparable hT (hB.1.1 _ hxB)
  intro y hy
  by_cases hxy : ⟨x, y⟩ₖ ∈ R
  · exact Or.inl hxy
  · right
    by_contra hyx
    exact hn ⟨y, hy, hxy, hyx⟩

/-- The cone of branches passing through `x`. -/
noncomputable def treeBranchCone (R T x : V) : V := {B ∈ treeBranches R T ; x ∈ B}

@[simp] theorem mem_treeBranchCone {R T x B : V} :
    B ∈ treeBranchCone R T x ↔ IsMaximalChainOn R T B ∧ x ∈ B := by
  simp only [treeBranchCone, mem_sep_iff, mem_treeBranches]

instance treeBranchCone.definable : ℒₛₑₜ-function₃[V] treeBranchCone := by
  have hd : ℒₛₑₜ-relation₄[V] (fun U R T x ↦ ∀ B,
    B ∈ U ↔ IsMaximalChainOn R T B ∧ x ∈ B) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = treeBranchCone (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_treeBranchCone]

theorem IsSetTree.branchCone_nonempty {R T x : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hx : x ∈ T) : IsNonempty (treeBranchCone R T x) := by
  obtain ⟨B, hB, hxB⟩ := h.exists_branch_through hAC hx
  exact ⟨B, mem_treeBranchCone.mpr ⟨mem_treeBranches.mp hB, hxB⟩⟩

theorem IsSetTree.branchCone_antitone {R T x y : V} (h : IsSetTree R T)
    (hx : x ∈ T) (hxy : ⟨x, y⟩ₖ ∈ R) : treeBranchCone R T y ⊆ treeBranchCone R T x := fun _ hB ↦ by
  have hb := mem_treeBranchCone.mp hB
  exact mem_treeBranchCone.mpr ⟨hb.1, hb.1.mem_of_below h hb.2 hx hxy⟩

theorem treeBranchCones_disjoint_of_incomparable {R T x y : V}
    (hxy : ⟨x, y⟩ₖ ∉ R) (hyx : ⟨y, x⟩ₖ ∉ R) :
    treeBranchCone R T x ∩ treeBranchCone R T y = ∅ := by
  ext B
  constructor
  · intro hB
    have hx := mem_treeBranchCone.mp (mem_inter_iff.mp hB).1
    have hy := mem_treeBranchCone.mp (mem_inter_iff.mp hB).2
    exact ((hx.1.1.2 x hx.2 y hy.2).elim hxy hyx).elim
  · intro hB
    exact (not_mem_empty hB).elim

theorem IsSetTree.eq_of_height_eq_on_chain {R T C x y : V} (h : IsSetTree R T)
    (hC : IsChainOn R T C) (hx : x ∈ C) (hy : y ∈ C)
    (he : treeNodeHeight R T x = treeNodeHeight R T y) : x = y := by
  by_contra hn
  rcases hC.2 x hx y hy with hxy | hyx
  · have hm := h.nodeHeight_mem (hC.1 _ hy) (mem_treePredecessors.mpr ⟨hC.1 _ hx, hxy, hn⟩)
    rw [he] at hm
    exact mem_irrefl _ hm
  · have hm := h.nodeHeight_mem (hC.1 _ hx) (mem_treePredecessors.mpr ⟨hC.1 _ hy, hyx, Ne.symm hn⟩)
    rw [he] at hm
    exact mem_irrefl _ hm

theorem IsMaximalChainOn.exists_incomparable_node {R T C x : V}
    (h : IsMaximalChainOn R T C) (hT : IsPartialOrderOn R T)
    (hx : x ∈ T) (hn : x ∉ C) : ∃ y ∈ C, ⟨x, y⟩ₖ ∉ R ∧ ⟨y, x⟩ₖ ∉ R := by
  classical
  by_contra hh
  apply hn
  apply h.mem_of_comparable hT hx
  intro y hy
  by_cases hxy : ⟨x, y⟩ₖ ∈ R
  · exact Or.inl hxy
  · right
    by_contra hyx
    exact hh ⟨y, hy, hxy, hyx⟩

/-- If a branch contains every predecessor of a missing node `x`, it has a different node at the
same height. -/
theorem IsMaximalChainOn.exists_at_first_missing_height {R T C x : V}
    (h : IsMaximalChainOn R T C) (hT : IsSetTree R T) (hx : x ∈ T)
    (hn : x ∉ C) (hPred : treePredecessors R T x ⊆ C) :
    ∃ y ∈ C, y ≠ x ∧ treeNodeHeight R T y = treeNodeHeight R T x := by
  obtain ⟨y, hy, _, hyx⟩ := h.exists_incomparable_node hT.1 hx hn
  have : IsOrdinal (treeNodeHeight R T x) := (hT.nodeHeight_spec hx).1
  have : IsOrdinal (treeNodeHeight R T y) := (hT.nodeHeight_spec (h.1.1 _ hy)).1
  rcases IsOrdinal.mem_trichotomy (treeNodeHeight R T y) (treeNodeHeight R T x) with hlt | he | hgt
  · obtain ⟨z, ⟨hz, hzH⟩, _⟩ := hT.existsUnique_predecessor_at_height hx hlt
    have hzy := hT.eq_of_height_eq_on_chain h.1 (hPred _ hz) hy hzH
    exact (hyx (hzy ▸ (mem_treePredecessors.mp hz).2.1)).elim
  · exact ⟨y, hy, fun heq ↦ hn (heq ▸ hy), he⟩
  · obtain ⟨z, ⟨hz, hzH⟩, _⟩ := hT.existsUnique_predecessor_at_height (h.1.1 _ hy) hgt
    have hzC := (h.downwardClosed hT).2 y hy z hz
    exact ⟨z, hzC, fun heq ↦ hn (heq ▸ hzC), hzH⟩

theorem IsSetTree.predecessors_eq_of_branch_height_eq {R T C x y : V}
    (hT : IsSetTree R T) (hC : IsMaximalChainOn R T C) (hx : x ∈ T) (hy : y ∈ C)
    (hPred : treePredecessors R T x ⊆ C)
    (he : treeNodeHeight R T y = treeNodeHeight R T x) :
    treePredecessors R T x = treePredecessors R T y := by
  apply subset_antisymm
  · intro z hz
    have hlt := hT.nodeHeight_mem hx hz
    rw [← he] at hlt
    exact hT.predecessor_of_height_mem_on_chain hC.1 (hPred _ hz) hy hlt
  · intro z hz
    have hzC := (hC.downwardClosed hT).2 y hy z hz
    have hlt := hT.nodeHeight_mem (hC.1.1 _ hy) hz
    rw [he] at hlt
    obtain ⟨w, ⟨hw, hwH⟩, _⟩ := hT.existsUnique_predecessor_at_height hx hlt
    have hwz := hT.eq_of_height_eq_on_chain hC.1 (hPred _ hw) hzC hwH
    exact hwz ▸ hw

/-- Distinct branches have a first divergence: distinct nodes with identical predecessor sets. -/
theorem IsMaximalChainOn.exists_first_divergence {R T B C : V}
    (hB : IsMaximalChainOn R T B) (hC : IsMaximalChainOn R T C)
    (hT : IsSetTree R T) (hne : B ≠ C) :
    ∃ x ∈ B, ∃ y ∈ C, x ≠ y ∧
      treePredecessors R T x = treePredecessors R T y := by
  classical
  let E := B \ C
  have hEB : E ⊆ B := fun _ hx ↦ (mem_sdiff_iff.mp hx).1
  have hEn : IsNonempty E := by
    obtain ⟨x, hx, y, hy, hxy, hyx⟩ := hB.exists_incompatible hC hT.1 hne
    have hxC : x ∉ C := fun hxC ↦ (hC.1.2 x hxC y hy).elim hxy hyx
    exact ⟨x, mem_sdiff_iff.mpr ⟨hx, hxC⟩⟩
  obtain ⟨x, hxE, hLeast⟩ := (hT.chain_wellOrder hB.1).2 E hEB hEn
  have hxB := (mem_sdiff_iff.mp hxE).1
  have hxC := (mem_sdiff_iff.mp hxE).2
  have hPred : treePredecessors R T x ⊆ C := by
    intro z hz
    have hzB := (hB.downwardClosed hT).2 x hxB z hz
    by_contra hzC
    have hzE : z ∈ E := mem_sdiff_iff.mpr ⟨hzB, hzC⟩
    have hz' := mem_treePredecessors.mp hz
    rcases hLeast z hzE with he | hr
    · exact hz'.2.2 he
    · exact hz'.2.2 (hT.1.2.2.1 z hz'.1 x (hB.1.1 _ hxB) hz'.2.1
        ((kpair_mem_treeChainOrder hB.1.1).mp hr).2.2.1)
  obtain ⟨y, hy, hyx, he⟩ := hC.exists_at_first_missing_height hT (hB.1.1 _ hxB) hxC hPred
  exact ⟨x, hxB, y, hy, Ne.symm hyx,
    hT.predecessors_eq_of_branch_height_eq hC (hB.1.1 _ hxB) hy hPred he⟩

end FFL.FirstOrder.SetTheory
