module

public import Foundation.FirstOrder.SetTheory.Tree.Cut

/-!
# Kurepa Trees and Kurepa Families

This file formalizes Kurepa trees and Kurepa trace families and proves their equivalence in `ZFC`:
- ordinal traces `ordinalTraces`, Kurepa families (`IsKurepaFamily`), uncountable tree branches
  (`uncountableTreeBranches`), and Kurepa trees (`IsKurepaTree`);
- the ordinal trace tree (`ordinalTraceNodes`, `ordinalTraceOrder`, `ordinalTrace_isSetTree`,
  `ordinalTrace_nodeHeight`), trace branches (`ordinalTraceBranch`), and the `ZF` direction
  from a Kurepa family to a Kurepa tree (`IsKurepaFamily.isKurepaTree`);
- properties of uncountable branches in trees with countable levels
  (`IsMaximalChainOn.meets_countable_height`, `IsMaximalChainOn.trace_below_node`);
- cardinality bounds and branch-trace countability for Kurepa trees
  (`IsKurepaTree.carrier_cardLE`, `IsKurepaTree.branchTraces_countable`) and the `ZFC` direction
  from a Kurepa tree to a Kurepa family (`IsKurepaTree.exists_kurepaFamily`);
- the full equivalence (`exists_kurepaTree_iff_exists_kurepaFamily`,
  `exists_strict_kurepaTree_iff_exists_kurepaFamily`).

## References
- [Jec03], Chapter 9 (Combinatorial Set Theory: Kurepa Trees and Kurepa Families).
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Kurepa families and Kurepa trees -/

/-- The family of traces `{A ∩ α | A ∈ F}` on an ordinal `α`. -/
noncomputable def ordinalTraces (F α : V) : V :=
  {a ∈ ℘ α ; ∃ A ∈ F, a = A ∩ α}

@[simp] theorem mem_ordinalTraces {F α a : V} :
    a ∈ ordinalTraces F α ↔ ∃ A ∈ F, a = A ∩ α := by
  constructor
  · exact fun h ↦ (mem_sep_iff.mp h).2
  · rintro ⟨A, hA, rfl⟩
    exact mem_sep_iff.mpr ⟨mem_power_iff.mpr fun _ hx ↦ (mem_inter_iff.mp hx).2, A, hA, rfl⟩

instance ordinalTraces.definable : ℒₛₑₜ-function₂[V] ordinalTraces := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B F α ↦ ∀ a, a ∈ B ↔ ∃ A ∈ F, a = A ∩ α) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = ordinalTraces (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_ordinalTraces]

theorem ordinalTraces_subset {F α a : V} (ha : a ∈ ordinalTraces F α) : a ⊆ α :=
  mem_power_iff.mp (mem_sep_iff.mp ha).1

/-- A Kurepa family: a family of `≥ ℵ₂` subsets of `ω₁` with countable traces on every `α < ω₁`. -/
def IsKurepaFamily (F : V) : Prop :=
  F ⊆ ℘ (hartogs (ω : V)) ∧ hartogs (hartogs (ω : V)) ≤# F ∧
    ∀ α ∈ hartogs (ω : V), ordinalTraces F α ≤# (ω : V)

instance IsKurepaFamily.definable : ℒₛₑₜ-predicate[V] IsKurepaFamily := by
  unfold IsKurepaFamily
  zdef

/-- The set of uncountable maximal chains (branches) of `(T, R)`. -/
noncomputable def uncountableTreeBranches (R T : V) : V :=
  sep (treeBranches R T) (fun B ↦ ¬ B ≤# (ω : V)) (by zdef)

@[simp] theorem mem_uncountableTreeBranches {R T B : V} :
    B ∈ uncountableTreeBranches R T ↔ IsMaximalChainOn R T B ∧ ¬ B ≤# (ω : V) := by
  simp only [uncountableTreeBranches, mem_sep_iff, mem_treeBranches]

instance uncountableTreeBranches.definable : ℒₛₑₜ-function₂[V] uncountableTreeBranches := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H R T ↦ ∀ B, B ∈ H ↔
    IsMaximalChainOn R T B ∧ ¬ B ≤# (ω : V)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = uncountableTreeBranches (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_uncountableTreeBranches]

/-- A Kurepa tree: an `ω₁`-tree with countable levels and at least `ℵ₂` uncountable branches. -/
def IsKurepaTree (R T : V) : Prop :=
  IsSetTree R T ∧ treePredecessorHeightSup R T = hartogs (ω : V) ∧
    HasCountableTreeLevels R T ∧
    hartogs (hartogs (ω : V)) ≤# uncountableTreeBranches R T

instance IsKurepaTree.definable : ℒₛₑₜ-relation[V] IsKurepaTree := by
  unfold IsKurepaTree HasCountableTreeLevels
  zdef

/-! ### From a Kurepa family to a Kurepa tree (in `ZF`) -/

theorem trace_inter_eq_self {a α : V} (h : a ⊆ α) : a ∩ α = a := by
  ext x
  simp only [mem_inter_iff]
  exact ⟨And.left, fun hx ↦ ⟨hx, h x hx⟩⟩

theorem trace_inter_restrict {A α β : V} (h : α ⊆ β) : (A ∩ β) ∩ α = A ∩ α := by
  ext x
  simp only [mem_inter_iff]
  exact ⟨fun hh ↦ ⟨hh.1.1, hh.2⟩, fun hh ↦ ⟨⟨hh.1, h x hh.2⟩, hh.2⟩⟩

noncomputable def ordinalTraceNodes (F θ : V) : V :=
  sep (θ ×ˢ ℘ θ) (fun p ↦ kpair.π₂ p ∈ ordinalTraces F (kpair.π₁ p)) (by zdef)

theorem kpair_mem_ordinalTraceNodes {F θ α a : V} (hθ : IsOrdinal θ) :
    ⟨α, a⟩ₖ ∈ ordinalTraceNodes F θ ↔ α ∈ θ ∧ a ∈ ordinalTraces F α := by
  constructor
  · intro h
    obtain ⟨hp, ht⟩ := mem_sep_iff.mp h
    exact ⟨(kpair_mem_iff.mp hp).1, by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using ht⟩
  · rintro ⟨hα, ha⟩
    exact mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hα,
      mem_power_iff.mpr (subset_trans (ordinalTraces_subset ha) (hθ.transitive _ hα))⟩,
      by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using ha⟩

theorem ordinalTraceNode_components {F θ p : V} (hp : p ∈ ordinalTraceNodes F θ) :
    ∃ α ∈ θ, ∃ a ∈ ordinalTraces F α, p = ⟨α, a⟩ₖ := by
  obtain ⟨hp, ht⟩ := mem_sep_iff.mp hp
  obtain ⟨α, hα, a, _, rfl⟩ := mem_prod_iff.mp hp
  exact ⟨α, hα, a, by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using ht, rfl⟩

instance ordinalTraceNodes.definable : ℒₛₑₜ-function₂[V] ordinalTraceNodes := by
  have hd : ℒₛₑₜ-relation₃[V] (fun T F θ ↦ ∀ p, p ∈ T ↔
    p ∈ θ ×ˢ ℘ θ ∧ kpair.π₂ p ∈ ordinalTraces F (kpair.π₁ p)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = ordinalTraceNodes (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, ordinalTraceNodes, mem_sep_iff]

noncomputable def ordinalTraceOrder (F θ : V) : V :=
  {p ∈ ordinalTraceNodes F θ ×ˢ ordinalTraceNodes F θ ;
    kpair.π₁ (kpair.π₁ p) ⊆ kpair.π₁ (kpair.π₂ p) ∧
    kpair.π₂ (kpair.π₁ p) = kpair.π₂ (kpair.π₂ p) ∩ kpair.π₁ (kpair.π₁ p)}

@[simp] theorem kpair_mem_ordinalTraceOrder {F θ p q : V} :
    ⟨p, q⟩ₖ ∈ ordinalTraceOrder F θ ↔ p ∈ ordinalTraceNodes F θ ∧ q ∈ ordinalTraceNodes F θ ∧
      kpair.π₁ p ⊆ kpair.π₁ q ∧ kpair.π₂ p = kpair.π₂ q ∩ kpair.π₁ p := by
  simp only [ordinalTraceOrder, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair,
    and_assoc]

instance ordinalTraceOrder.definable : ℒₛₑₜ-function₂[V] ordinalTraceOrder := by
  have hd : ℒₛₑₜ-relation₃[V] (fun R F θ ↦ ∀ p, p ∈ R ↔
    p ∈ ordinalTraceNodes F θ ×ˢ ordinalTraceNodes F θ ∧
    kpair.π₁ (kpair.π₁ p) ⊆ kpair.π₁ (kpair.π₂ p) ∧
    kpair.π₂ (kpair.π₁ p) = kpair.π₂ (kpair.π₂ p) ∩ kpair.π₁ (kpair.π₁ p)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = ordinalTraceOrder (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, ordinalTraceOrder, mem_sep_iff]

theorem ordinalTraceOrder_isPartialOrderOn (F θ : V) :
    IsPartialOrderOn (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨_, _, _, ha, rfl⟩ := ordinalTraceNode_components hp
    apply kpair_mem_ordinalTraceOrder.mpr
    refine ⟨hp, hp, subset_refl _, ?_⟩
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
      (trace_inter_eq_self (ordinalTraces_subset ha)).symm
  · intro p hp q hq hpq hqp
    obtain ⟨_, _, _, _, rfl⟩ := ordinalTraceNode_components hp
    obtain ⟨_, _, _, hb, rfl⟩ := ordinalTraceNode_components hq
    have h1 := (kpair_mem_ordinalTraceOrder.mp hpq).2.2
    have h2 := (kpair_mem_ordinalTraceOrder.mp hqp).2.2
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at h1 h2
    have he := subset_antisymm h1.1 h2.1
    subst he
    rw [h1.2.trans (trace_inter_eq_self (ordinalTraces_subset hb))]
  · intro p hp q _ r hr hpq hqr
    have h1 := (kpair_mem_ordinalTraceOrder.mp hpq).2.2
    have h2 := (kpair_mem_ordinalTraceOrder.mp hqr).2.2
    exact kpair_mem_ordinalTraceOrder.mpr ⟨hp, hr, subset_trans h1.1 h2.1,
      h1.2.trans ((congrArg (fun a : V ↦ a ∩ kpair.π₁ p) h2.2).trans (trace_inter_restrict h1.1))⟩

theorem ordinalTraceOrder_eq_of_same_height {F θ p q : V}
    (hpq : ⟨p, q⟩ₖ ∈ ordinalTraceOrder F θ) (he : kpair.π₁ p = kpair.π₁ q) : p = q := by
  obtain ⟨hp, hq, _, hres⟩ := kpair_mem_ordinalTraceOrder.mp hpq
  obtain ⟨_, _, _, _, rfl⟩ := ordinalTraceNode_components hp
  obtain ⟨_, _, _, hb, rfl⟩ := ordinalTraceNode_components hq
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at he hres
  subst he
  rw [hres, trace_inter_eq_self (ordinalTraces_subset hb)]

noncomputable def ordinalTraceBranch (F θ A : V) : V :=
  {p ∈ ordinalTraceNodes F θ ; kpair.π₂ p = A ∩ kpair.π₁ p}

instance ordinalTraceBranch.definable : ℒₛₑₜ-function₃[V] ordinalTraceBranch := by
  have hd : ℒₛₑₜ-relation₄[V] (fun B F θ A ↦ ∀ p, p ∈ B ↔
    p ∈ ordinalTraceNodes F θ ∧ kpair.π₂ p = A ∩ kpair.π₁ p) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = ordinalTraceBranch (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, ordinalTraceBranch, mem_sep_iff]

theorem ordinalTraceBranch_node {F θ A α : V} (hθ : IsOrdinal θ) (hA : A ∈ F) (hα : α ∈ θ) :
    ⟨α, A ∩ α⟩ₖ ∈ ordinalTraceBranch F θ A :=
  mem_sep_iff.mpr ⟨(kpair_mem_ordinalTraceNodes hθ).mpr
    ⟨hα, mem_ordinalTraces.mpr ⟨A, hA, rfl⟩⟩, by simp⟩

theorem mem_ordinalTraceBranch {F θ A p : V} (hθ : IsOrdinal θ) (hA : A ∈ F) :
    p ∈ ordinalTraceBranch F θ A ↔ ∃ α ∈ θ, p = ⟨α, A ∩ α⟩ₖ := by
  constructor
  · intro hp
    obtain ⟨hp, he⟩ := mem_sep_iff.mp hp
    obtain ⟨α, hα, _, _, rfl⟩ := ordinalTraceNode_components hp
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at he
    exact ⟨α, hα, by rw [he]⟩
  · rintro ⟨α, hα, rfl⟩
    exact ordinalTraceBranch_node hθ hA hα

theorem ordinalTraceBranch_cardEQ {F θ A : V} (hθ : IsOrdinal θ) (hA : A ∈ F) :
    ordinalTraceBranch F θ A ≋ θ := by
  have hDef : ℒₛₑₜ-function₁[V] (fun α : V ↦ ⟨α, A ∩ α⟩ₖ) := by zdef
  have hMap : ∀ α ∈ θ, ⟨α, A ∩ α⟩ₖ ∈ ordinalTraceBranch F θ A :=
    fun α hα ↦ ordinalTraceBranch_node hθ hA hα
  let e := graphOfDefinable θ (ordinalTraceBranch F θ A) (fun α ↦ ⟨α, A ∩ α⟩ₖ) hDef
  have he : e ∈ (ordinalTraceBranch F θ A) ^ θ := graphOfDefinable_mem_function hDef hMap
  have hi : Injective e := by
    intro α β p hαp hβp
    obtain ⟨_, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hαp
    obtain ⟨_, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hβp
    have hh := congrArg kpair.π₁ (he₁.symm.trans he₂)
    simpa only [kpair.π₁_kpair] using hh
  have hr : range e = ordinalTraceBranch F θ A := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro p hp
    obtain ⟨α, hα, rfl⟩ := (mem_ordinalTraceBranch hθ hA).mp hp
    exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hα, hMap α hα, rfl⟩)
  exact (CardEQ.of_bijective ⟨he, hi, hr⟩).symm

theorem ordinalTraceBranch_isChain {F θ A : V} (hθ : IsOrdinal θ) (hA : A ∈ F) :
    IsChainOn (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) (ordinalTraceBranch F θ A) := by
  refine ⟨sep_subset, ?_⟩
  intro p hp q hq
  have hpT := (mem_sep_iff.mp hp).1
  have hqT := (mem_sep_iff.mp hq).1
  obtain ⟨α, hα, rfl⟩ := (mem_ordinalTraceBranch hθ hA).mp hp
  obtain ⟨β, hβ, rfl⟩ := (mem_ordinalTraceBranch hθ hA).mp hq
  have : IsOrdinal α := hθ.of_mem hα
  have : IsOrdinal β := hθ.of_mem hβ
  rcases IsOrdinal.subset_or_supset (α := α) (β := β) with hh | hh
  · exact Or.inl (kpair_mem_ordinalTraceOrder.mpr ⟨hpT, hqT, by
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
        And.intro hh (trace_inter_restrict (A := A) hh).symm⟩)
  · exact Or.inr (kpair_mem_ordinalTraceOrder.mpr ⟨hqT, hpT, by
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
        And.intro hh (trace_inter_restrict (A := A) hh).symm⟩)

theorem ordinalTraceBranch_isMaximalChain {F θ A : V} (hθ : IsOrdinal θ) (hA : A ∈ F) :
    IsMaximalChainOn (ordinalTraceOrder F θ) (ordinalTraceNodes F θ)
      (ordinalTraceBranch F θ A) := by
  refine ⟨ordinalTraceBranch_isChain hθ hA, fun D hD hsub ↦ subset_antisymm ?_ hsub⟩
  intro p hp
  obtain ⟨α, hα, _, _, he⟩ := ordinalTraceNode_components (hD.1 p hp)
  have hc := ordinalTraceBranch_node hθ hA hα
  have hpHeight : kpair.π₁ p = kpair.π₁ ⟨α, A ∩ α⟩ₖ := by rw [he]; simp
  rcases hD.2 p hp _ (hsub _ hc) with hr | hr
  · exact (ordinalTraceOrder_eq_of_same_height hr hpHeight).symm ▸ hc
  · exact (ordinalTraceOrder_eq_of_same_height hr hpHeight.symm) ▸ hc

theorem ordinalTraceBranch_injective {F θ A B : V} (hθ : IsLimitOrdinal θ)
    (hA : A ∈ F) (hB : B ∈ F) (hAθ : A ⊆ θ) (hBθ : B ⊆ θ)
    (he : ordinalTraceBranch F θ A = ordinalTraceBranch F θ B) : A = B := by
  have hSub : ∀ C ∈ F, ∀ D ∈ F, C ⊆ θ →
      ordinalTraceBranch F θ C = ordinalTraceBranch F θ D → C ⊆ D := by
    intro C hC D hD hCθ hEq x hx
    have hs := hθ.succ_mem (hCθ x hx)
    have hp := hEq ▸ ordinalTraceBranch_node hθ.1 hC hs
    obtain ⟨_, _, hh⟩ := (mem_ordinalTraceBranch hθ.1 hD).mp hp
    have hTag := congrArg kpair.π₁ hh
    have hTrace := congrArg kpair.π₂ hh
    simp only [kpair.π₁_kpair] at hTag
    simp only [kpair.π₂_kpair, ← hTag] at hTrace
    exact (mem_inter_iff.mp (hTrace ▸ mem_inter_iff.mpr ⟨hx, mem_succ_self x⟩)).1
  exact subset_antisymm (hSub A hA B hB hAθ he) (hSub B hB A hA hBθ he.symm)

noncomputable def ordinalTraceSlice (F θ α : V) : V :=
  {p ∈ ordinalTraceNodes F θ ; kpair.π₁ p = α}

theorem ordinalTraceSlice_cardEQ {F θ α : V} (hθ : IsOrdinal θ) (hα : α ∈ θ) :
    ordinalTraceSlice F θ α ≋ ordinalTraces F α := by
  have hDef : ℒₛₑₜ-function₁[V] (fun a : V ↦ ⟨α, a⟩ₖ) := by zdef
  have hMap : ∀ a ∈ ordinalTraces F α, ⟨α, a⟩ₖ ∈ ordinalTraceSlice F θ α := fun a ha ↦
    mem_sep_iff.mpr ⟨(kpair_mem_ordinalTraceNodes hθ).mpr ⟨hα, ha⟩, by simp⟩
  let e := graphOfDefinable (ordinalTraces F α) (ordinalTraceSlice F θ α) (fun a ↦ ⟨α, a⟩ₖ) hDef
  have he : e ∈ (ordinalTraceSlice F θ α) ^ (ordinalTraces F α) :=
    graphOfDefinable_mem_function hDef hMap
  have hi : Injective e := by
    intro a b p hap hbp
    obtain ⟨_, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hap
    obtain ⟨_, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hbp
    have hh := congrArg kpair.π₂ (he₁.symm.trans he₂)
    simpa only [kpair.π₂_kpair] using hh
  have hr : range e = ordinalTraceSlice F θ α := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro p hp
    obtain ⟨hp, ht⟩ := mem_sep_iff.mp hp
    obtain ⟨β, _, a, ha, rfl⟩ := ordinalTraceNode_components hp
    simp only [kpair.π₁_kpair] at ht
    subst β
    exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨ha, hMap a ha, rfl⟩)
  exact (CardEQ.of_bijective ⟨he, hi, hr⟩).symm

theorem IsKurepaFamily.traceSlices_countable {F : V} (h : IsKurepaFamily F)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    ordinalTraceSlice F (hartogs (ω : V)) α ≤# (ω : V) :=
  (ordinalTraceSlice_cardEQ (hartogs_isCardinal _).1 hα).le.trans (h.2.2 α hα)

theorem IsKurepaFamily.many_traceBranches {F : V} (h : IsKurepaFamily F) :
    hartogs (hartogs (ω : V)) ≤#
      uncountableTreeBranches (ordinalTraceOrder F (hartogs (ω : V)))
        (ordinalTraceNodes F (hartogs (ω : V))) := by
  let θ := hartogs (ω : V)
  have hθ : IsCardinal θ := hartogs_isCardinal _
  have hω : (ω : V) ∈ θ := self_mem_hartogs_of_isOrdinal isCardinal_ω.1
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hθ (hθ.1.transitive _ hω)
  let B := uncountableTreeBranches (ordinalTraceOrder F θ) (ordinalTraceNodes F θ)
  have hm (A : V) (hA : A ∈ F) : ordinalTraceBranch F θ A ∈ B :=
    mem_uncountableTreeBranches.mpr ⟨ordinalTraceBranch_isMaximalChain hθ.1 hA,
      fun hc ↦ hartogs_not_cardLE (ω : V) ((ordinalTraceBranch_cardEQ hθ.1 hA).ge.trans hc)⟩
  have hDef : ℒₛₑₜ-function₁[V] (fun A : V ↦ ordinalTraceBranch F θ A) :=
    Language.DefinableFunction₃.comp (F := ordinalTraceBranch)
      inferInstance inferInstance inferInstance
  let e := graphOfDefinable F B (fun A ↦ ordinalTraceBranch F θ A) hDef
  have he : e ∈ B ^ F := graphOfDefinable_mem_function hDef hm
  have hi : Injective e := by
    intro A C b hAb hCb
    obtain ⟨hA, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hAb
    obtain ⟨hC, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hCb
    exact ordinalTraceBranch_injective hl hA hC (mem_power_iff.mp (h.1 A hA))
      (mem_power_iff.mp (h.1 C hC)) (he₁.symm.trans he₂)
  exact h.2.1.trans ⟨e, he, hi⟩

theorem ordinalTrace_predecessor_iff {F θ α a p : V} (hθ : IsOrdinal θ)
    (hα : α ∈ θ) (ha : a ∈ ordinalTraces F α) :
    p ∈ treePredecessors (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) ⟨α, a⟩ₖ ↔
      ∃ β ∈ α, p = ⟨β, a ∩ β⟩ₖ := by
  have : IsOrdinal α := hθ.of_mem hα
  constructor
  · intro hp
    obtain ⟨hpT, hr, hn⟩ := mem_treePredecessors.mp hp
    obtain ⟨β, hβ, _, _, rfl⟩ := ordinalTraceNode_components hpT
    have hh := (kpair_mem_ordinalTraceOrder.mp hr).2.2
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hh
    have : IsOrdinal β := hθ.of_mem hβ
    have hlt : β ∈ α := by
      rcases IsOrdinal.subset_iff.mp hh.1 with he | hlt
      · exact (hn (ordinalTraceOrder_eq_of_same_height hr (by simpa using he))).elim
      · exact hlt
    exact ⟨β, hlt, by rw [hh.2]⟩
  · rintro ⟨β, hβ, rfl⟩
    have hbθ := hθ.transitive _ hα _ hβ
    have hab : β ⊆ α := (hθ.of_mem hα).transitive _ hβ
    have hb : a ∩ β ∈ ordinalTraces F β := by
      obtain ⟨A, hA, rfl⟩ := mem_ordinalTraces.mp ha
      exact mem_ordinalTraces.mpr ⟨A, hA, trace_inter_restrict hab⟩
    have hp := (kpair_mem_ordinalTraceNodes hθ).mpr ⟨hbθ, hb⟩
    have hq := (kpair_mem_ordinalTraceNodes hθ).mpr ⟨hα, ha⟩
    refine mem_treePredecessors.mpr ⟨hp, ?_, ?_⟩
    · exact kpair_mem_ordinalTraceOrder.mpr
        ⟨hp, hq, by simpa only [kpair.π₁_kpair] using hab, by simp⟩
    · intro he
      have ht := congrArg kpair.π₁ he
      simp only [kpair.π₁_kpair] at ht
      exact mem_irrefl α (ht ▸ hβ)

theorem ordinalTrace_predecessor_orderIso {F θ α a : V} (hθ : IsOrdinal θ)
    (hα : α ∈ θ) (ha : a ∈ ordinalTraces F α) :
    ∃ e, IsOrderIso (memRelOn α) α
      (treePredecessorOrder (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) ⟨α, a⟩ₖ)
      (treePredecessors (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) ⟨α, a⟩ₖ) e := by
  let P := treePredecessors (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) ⟨α, a⟩ₖ
  have : IsOrdinal α := hθ.of_mem hα
  have hm (β : V) (hβ : β ∈ α) : ⟨β, a ∩ β⟩ₖ ∈ P :=
    (ordinalTrace_predecessor_iff hθ hα ha).mpr ⟨β, hβ, rfl⟩
  have hDef : ℒₛₑₜ-function₁[V] (fun β : V ↦ ⟨β, a ∩ β⟩ₖ) := by zdef
  let e := graphOfDefinable α P (fun β ↦ ⟨β, a ∩ β⟩ₖ) hDef
  have he : e ∈ P ^ α := graphOfDefinable_mem_function hDef hm
  have hv (β : V) (hβ : β ∈ α) : e ‘ β = ⟨β, a ∩ β⟩ₖ := value_graphOfDefinable hDef hm hβ
  have hi : Injective e := by
    intro β γ p hβp hγp
    obtain ⟨_, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hβp
    obtain ⟨_, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hγp
    have hh := congrArg kpair.π₁ (he₁.symm.trans he₂)
    simpa only [kpair.π₁_kpair] using hh
  have hr : range e = P := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro p hp
    obtain ⟨β, hβ, rfl⟩ := (ordinalTrace_predecessor_iff hθ hα ha).mp hp
    exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hβ, hm β hβ, rfl⟩)
  refine ⟨e, he, hi, hr, ?_⟩
  intro β hβ γ hγ
  rw [hv β hβ, hv γ hγ, kpair_mem_memRelOn_iff, kpair_mem_treePredecessorOrder]
  have : IsOrdinal β := (hθ.of_mem hα).of_mem hβ
  have : IsOrdinal γ := (hθ.of_mem hα).of_mem hγ
  constructor
  · rintro ⟨_, _, hlt⟩
    have hs : β ⊆ γ := ((hθ.of_mem hα).of_mem hγ).transitive _ hlt
    refine ⟨hm β hβ, hm γ hγ, ?_, ?_⟩
    · apply kpair_mem_ordinalTraceOrder.mpr
      refine ⟨(mem_treePredecessors.mp (hm β hβ)).1, (mem_treePredecessors.mp (hm γ hγ)).1, ?_⟩
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
        And.intro hs (trace_inter_restrict (A := a) hs).symm
    · intro hh
      have ht := congrArg kpair.π₁ hh
      simp only [kpair.π₁_kpair] at ht
      exact mem_irrefl γ (ht ▸ hlt)
  · rintro ⟨_, _, hrel, hne⟩
    have hs := (kpair_mem_ordinalTraceOrder.mp hrel).2.2.1
    simp only [kpair.π₁_kpair] at hs
    refine ⟨hβ, hγ, ?_⟩
    rcases IsOrdinal.subset_iff.mp hs with heq | hlt
    · exact (hne (heq ▸ rfl)).elim
    · exact hlt

theorem ordinalTrace_isSetTree {F θ : V} (hθ : IsOrdinal θ) :
    IsSetTree (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) := by
  refine ⟨ordinalTraceOrder_isPartialOrderOn F θ, fun p hp ↦ ?_⟩
  obtain ⟨α, hα, a, ha, rfl⟩ := ordinalTraceNode_components hp
  obtain ⟨e, he⟩ := ordinalTrace_predecessor_orderIso hθ hα ha
  have : IsOrdinal α := hθ.of_mem hα
  exact he.wellOrderOn (wellOrderOn_memRelOn_subset (subset_refl _))
    fun _ hp ↦ (mem_inter_iff.mp hp).2

theorem ordinalTrace_nodeHeight {F θ p : V} (hθ : IsOrdinal θ)
    (hp : p ∈ ordinalTraceNodes F θ) :
    treeNodeHeight (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) p = kpair.π₁ p := by
  obtain ⟨α, hα, a, ha, rfl⟩ := ordinalTraceNode_components hp
  obtain ⟨e, he⟩ := ordinalTrace_predecessor_orderIso hθ hα ha
  have hw := (ordinalTrace_isSetTree hθ).2 _ hp
  have hh := (wellOrderTypeVal_eq_iff_isOrderIso hw).mpr ⟨hθ.of_mem hα, e, he⟩
  simpa only [treeNodeHeight, wellOrderTypeValTotal_of_wellOrderOn hw, kpair.π₁_kpair] using hh.symm

theorem ordinalTrace_treeLevel_eq {F θ α : V} (hθ : IsOrdinal θ) :
    treeLevel (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) α = ordinalTraceSlice F θ α := by
  ext p
  simp only [mem_treeLevel, ordinalTraceSlice, mem_sep_iff]
  exact ⟨fun h ↦ ⟨h.1, (ordinalTrace_nodeHeight hθ h.1).symm.trans h.2⟩,
    fun h ↦ ⟨h.1, (ordinalTrace_nodeHeight hθ h.1).trans h.2⟩⟩

theorem ordinalTrace_heightSpectrum {F θ : V} (hθ : IsOrdinal θ) (hF : IsNonempty F) :
    treeHeightSpectrum (ordinalTraceOrder F θ) (ordinalTraceNodes F θ) = θ := by
  ext α
  constructor
  · intro hα
    obtain ⟨p, hp, rfl⟩ := mem_treeHeightSpectrum.mp hα
    rw [ordinalTrace_nodeHeight hθ hp]
    obtain ⟨β, hβ, _, _, rfl⟩ := ordinalTraceNode_components hp
    simpa only [kpair.π₁_kpair] using hβ
  · intro hα
    obtain ⟨A, hA⟩ := hF
    have hp := (kpair_mem_ordinalTraceNodes hθ).mpr ⟨hα, mem_ordinalTraces.mpr ⟨A, hA, rfl⟩⟩
    refine mem_treeHeightSpectrum.mpr ⟨⟨α, A ∩ α⟩ₖ, hp, ?_⟩
    simp only [ordinalTrace_nodeHeight hθ hp, kpair.π₁_kpair]

/-- A Kurepa trace family yields a Kurepa tree in `ZF`. -/
theorem IsKurepaFamily.isKurepaTree {F : V} (h : IsKurepaFamily F) :
    IsKurepaTree (ordinalTraceOrder F (hartogs (ω : V)))
      (ordinalTraceNodes F (hartogs (ω : V))) := by
  have hκ := hartogs_isCardinal (ω : V)
  have hω : (ω : V) ∈ hartogs (ω : V) := self_mem_hartogs_of_isOrdinal isCardinal_ω.1
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  have hF : IsNonempty F := by
    obtain ⟨e, he, _⟩ := h.2.1
    have hm := self_mem_hartogs_of_isOrdinal hκ.1
    exact ⟨e ‘ (hartogs (ω : V)), range_subset_of_mem_function he _ (value_mem_range he hm)⟩
  refine ⟨ordinalTrace_isSetTree hκ.1, ?_, ?_, h.many_traceBranches⟩
  · rw [treePredecessorHeightSup, ordinalTrace_heightSpectrum hκ.1 hF, hl.sUnion_eq]
  · intro α
    by_cases hα : α ∈ hartogs (ω : V)
    · rw [ordinalTrace_treeLevel_eq hκ.1]
      exact h.traceSlices_countable hα
    · apply cardLE_of_subset
      intro p hp
      obtain ⟨hp, hh⟩ := mem_treeLevel.mp hp
      rw [ordinalTrace_nodeHeight hκ.1 hp] at hh
      obtain ⟨β, hβ, _, _, rfl⟩ := ordinalTraceNode_components hp
      simp only [kpair.π₁_kpair] at hh
      exact (hα (hh ▸ hβ)).elim

theorem exists_kurepaTree_of_exists_kurepaFamily (h : ∃ F : V, IsKurepaFamily F) :
    ∃ R T : V, IsKurepaTree R T := by
  obtain ⟨F, hF⟩ := h
  exact ⟨_, _, hF.isKurepaTree⟩

/-! ### From a Kurepa tree to a Kurepa family (under `AC`) -/

theorem IsMaximalChainOn.meets_countable_height {R T B α : V}
    (hB : IsMaximalChainOn R T B) (hT : IsSetTree R T)
    (hL : HasCountableTreeLevels R T) (hAC : HasChoice V)
    (hUn : ¬ B ≤# (ω : V)) (hα : α ∈ hartogs (ω : V)) :
    ∃ x ∈ B, treeNodeHeight R T x = α := by
  have hκ := hartogs_isCardinal (ω : V)
  have : IsOrdinal α := hκ.1.of_mem hα
  have hω : (ω : V) ∈ hartogs (ω : V) := self_mem_hartogs_of_isOrdinal isCardinal_ω.1
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  have hHigh : ∃ y ∈ B, ¬ treeNodeHeight R T y ⊆ α := by
    by_contra hn
    apply hUn
    apply hL.countable_of_bounded_height_range hAC hB.1.1 (cardLE_of_mem_hartogs (hl.succ_mem hα))
    intro y hy
    have : IsOrdinal (treeNodeHeight R T y) := (hT.nodeHeight_spec (hB.1.1 y hy)).1
    have hs : treeNodeHeight R T y ⊆ α := by
      by_contra hh
      exact hn ⟨y, hy, hh⟩
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp hs)
  obtain ⟨y, hy, hn⟩ := hHigh
  have : IsOrdinal (treeNodeHeight R T y) := (hT.nodeHeight_spec (hB.1.1 y hy)).1
  have hm : α ∈ treeNodeHeight R T y := by
    rcases IsOrdinal.mem_trichotomy α (treeNodeHeight R T y) with hm | he | hgt
    · exact hm
    · exact (hn (he ▸ subset_refl _)).elim
    · exact (hn ((hκ.1.of_mem hα).transitive _ hgt)).elim
  obtain ⟨x, hx, _⟩ := hT.existsUnique_predecessor_at_height (hB.1.1 y hy) hm
  exact ⟨x, (hB.downwardClosed hT).2 y hy x hx.1, hx.2⟩

theorem IsMaximalChainOn.trace_below_node {R T B X y : V}
    (hB : IsMaximalChainOn R T B) (hT : IsSetTree R T) (hy : y ∈ B)
    (hX : ∀ x ∈ X, treeNodeHeight R T x ∈ treeNodeHeight R T y) :
    B ∩ X = treePredecessors R T y ∩ X := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxB, hxX⟩ := mem_inter_iff.mp hx
    have hn : x ≠ y := fun he ↦ by subst x; exact mem_irrefl _ (hX y hxX)
    have hr : ⟨x, y⟩ₖ ∈ R := by
      rcases hB.1.2 x hxB y hy with hr | hr
      · exact hr
      · have hh := hT.nodeHeight_mem (hB.1.1 x hxB)
          (mem_treePredecessors.mpr ⟨hB.1.1 y hy, hr, hn.symm⟩)
        have ho := (hT.nodeHeight_spec (hB.1.1 y hy)).1
        exact (mem_irrefl _ (ho.transitive _ (hX x hxX) _ hh)).elim
    exact mem_inter_iff.mpr ⟨mem_treePredecessors.mpr ⟨hB.1.1 x hxB, hr, hn⟩, hxX⟩
  · intro hx
    obtain ⟨hxP, hxX⟩ := mem_inter_iff.mp hx
    exact mem_inter_iff.mpr ⟨(hB.downwardClosed hT).2 y hy x hxP, hxX⟩

theorem IsKurepaTree.nodeHeight_subset {R T x : V} (h : IsKurepaTree R T) (hx : x ∈ T) :
    treeNodeHeight R T x ⊆ hartogs (ω : V) := by
  rw [← h.2.1]
  exact subset_sUnion_of_mem (mem_treeHeightSpectrum.mpr ⟨x, hx, rfl⟩)

theorem IsKurepaTree.carrier_cardLE (hAC : HasChoice V) {R T : V} (h : IsKurepaTree R T) :
    T ≤# hartogs (ω : V) := by
  let κ := hartogs (ω : V)
  have : IsOrdinal κ := hartogs_isOrdinal _
  have hκ : IsCardinal κ := hartogs_isCardinal _
  have hω : (ω : V) ⊆ κ := hκ.1.transitive _ (self_mem_hartogs_of_isOrdinal isCardinal_ω.1)
  have hDef : ℒₛₑₜ-function₁[V] (fun α : V ↦ treeLevel R T α) :=
    Language.DefinableFunction₃.comp (F := treeLevel) inferInstance inferInstance inferInstance
  have hMap : ∀ α ∈ succ κ, treeLevel R T α ∈ ℘ T := fun _ _ ↦ mem_power_iff.mpr sep_subset
  let q := graphOfDefinable (succ κ) (℘ T) (fun α ↦ treeLevel R T α) hDef
  have hq : q ∈ (℘ T) ^ succ κ := graphOfDefinable_mem_function hDef hMap
  have hv (α : V) (hα : α ∈ succ κ) : q ‘ α = treeLevel R T α :=
    value_graphOfDefinable hDef hMap hα
  have hc : ⋃ˢ range q ≤# κ := hAC.sUnion_cardLE_of_bound hκ hω
    ((hAC.range_cardLE hq).trans (succ_cardEQ_self_of_ω_subset hω).le) fun A hA ↦ by
      obtain ⟨α, hαA⟩ := mem_range_iff.mp hA
      obtain ⟨_, _, rfl⟩ := kpair_mem_graphOfDefinable_iff.mp hαA
      exact (h.2.2.1 α).trans (cardLE_of_subset hω)
  apply (cardLE_of_subset (Y := ⋃ˢ range q) ?_).trans hc
  intro x hx
  have : IsOrdinal (treeNodeHeight R T x) := (h.1.nodeHeight_spec hx).1
  have hm : treeNodeHeight R T x ∈ succ κ :=
    mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (h.nodeHeight_subset hx))
  exact mem_sUnion_iff.mpr ⟨q ‘ (treeNodeHeight R T x), value_mem_range hq hm,
    (hv _ hm).symm ▸ mem_treeLevel.mpr ⟨hx, rfl⟩⟩

theorem IsSetTree.countable_strict_height_bound {R T X : V} (h : IsSetTree R T)
    (hAC : HasChoice V) (hX : X ⊆ T) (hc : X ≤# (ω : V))
    (hSmall : ∀ x ∈ X, treeNodeHeight R T x ∈ hartogs (ω : V)) :
    ∃ β ∈ hartogs (ω : V), ∀ x ∈ X, treeNodeHeight R T x ∈ β := by
  have hDef : ℒₛₑₜ-function₁[V] (fun x : V ↦ treeNodeHeight R T x) :=
    Language.DefinableFunction₃.comp (F := treeNodeHeight)
      inferInstance inferInstance inferInstance
  have hMap : ∀ x ∈ X, treeNodeHeight R T x ∈ treeHeightSpectrum R T :=
    fun x hx ↦ mem_treeHeightSpectrum.mpr ⟨x, hX x hx, rfl⟩
  let q := graphOfDefinable X (treeHeightSpectrum R T) (fun x ↦ treeNodeHeight R T x) hDef
  have hq : q ∈ (treeHeightSpectrum R T) ^ X := graphOfDefinable_mem_function hDef hMap
  have hv (x : V) (hx : x ∈ X) : q ‘ x = treeNodeHeight R T x := value_graphOfDefinable hDef hMap hx
  have hSpec (α : V) (hα : α ∈ range q) : ∃ x ∈ X, α = treeNodeHeight R T x := by
    obtain ⟨x, hxα⟩ := mem_range_iff.mp hα
    obtain ⟨hx, _, rfl⟩ := kpair_mem_graphOfDefinable_iff.mp hxα
    exact ⟨x, hx, rfl⟩
  have ho : IsOrdinal (⋃ˢ range q) := IsOrdinal.sUnion fun α hα ↦ by
    obtain ⟨x, hx, rfl⟩ := hSpec α hα
    exact (h.nodeHeight_spec (hX x hx)).1
  have hu : ⋃ˢ range q ≤# (ω : V) := hAC.sUnion_cardLE_of_bound isCardinal_ω
    (subset_refl _) ((hAC.range_cardLE hq).trans hc) fun α hα ↦ by
      obtain ⟨x, hx, rfl⟩ := hSpec α hα
      exact cardLE_of_mem_hartogs (hSmall x hx)
  have hκ := hartogs_isCardinal (ω : V)
  have hω : (ω : V) ∈ hartogs (ω : V) := self_mem_hartogs_of_isOrdinal isCardinal_ω.1
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  refine ⟨succ (⋃ˢ range q), hl.succ_mem (mem_hartogs_of_isOrdinal ho hu), fun x hx ↦ ?_⟩
  have : IsOrdinal (⋃ˢ range q) := ho
  have : IsOrdinal (treeNodeHeight R T x) := (h.nodeHeight_spec (hX x hx)).1
  apply mem_succ_iff.mpr
  apply IsOrdinal.subset_iff.mp
  rw [← hv x hx]
  exact subset_sUnion_of_mem (value_mem_range hq hx)

theorem IsKurepaTree.branch_eq_closedPredecessors {R T B y : V} (h : IsKurepaTree R T)
    (hB : IsMaximalChainOn R T B) (hy : y ∈ B)
    (hh : treeNodeHeight R T y = hartogs (ω : V)) :
    B = treeClosedPredecessors R T y := by
  ext x
  rw [mem_treeClosedPredecessors h.1 (hB.1.1 y hy)]
  constructor
  · intro hx
    refine ⟨hB.1.1 x hx, ?_⟩
    rcases hB.1.2 x hx y hy with hr | hr
    · exact hr
    · by_cases he : y = x
      · exact he ▸ h.1.1.2.1 y (hB.1.1 y hy)
      have hm := h.1.nodeHeight_mem (hB.1.1 x hx)
        (mem_treePredecessors.mpr ⟨hB.1.1 y hy, hr, he⟩)
      rw [hh] at hm
      exact (mem_irrefl _ (h.nodeHeight_subset (hB.1.1 x hx) _ hm)).elim
  · rintro ⟨hx, hr⟩
    exact hB.mem_of_below h.1 hy hx hr

noncomputable def treeBranchTraces (R T X : V) : V :=
  sep (℘ X) (fun a ↦ ∃ B ∈ uncountableTreeBranches R T, a = B ∩ X) (by zdef)

@[simp] theorem mem_treeBranchTraces {R T X a : V} :
    a ∈ treeBranchTraces R T X ↔ ∃ B ∈ uncountableTreeBranches R T, a = B ∩ X := by
  constructor
  · exact fun h ↦ (mem_sep_iff.mp h).2
  · rintro ⟨B, hB, rfl⟩
    exact mem_sep_iff.mpr ⟨mem_power_iff.mpr fun _ hx ↦ (mem_inter_iff.mp hx).2, B, hB, rfl⟩

instance treeBranchTraces.definable : ℒₛₑₜ-function₃[V] treeBranchTraces := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H R T X ↦ ∀ a, a ∈ H ↔
    ∃ B ∈ uncountableTreeBranches R T, a = B ∩ X) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = treeBranchTraces (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_treeBranchTraces]

theorem IsKurepaTree.branch_trace_candidate {R T X B β : V} (h : IsKurepaTree R T)
    (hAC : HasChoice V) (hB : B ∈ uncountableTreeBranches R T)
    (hβ : β ∈ hartogs (ω : V))
    (hBound : ∀ x ∈ X, treeNodeHeight R T x ∈ hartogs (ω : V) → treeNodeHeight R T x ∈ β) :
    (∃ y ∈ treeLevel R T β, B ∩ X = treePredecessors R T y ∩ X) ∨
    (∃ y ∈ treeLevel R T (hartogs (ω : V)), B ∩ X = treeClosedPredecessors R T y ∩ X) := by
  obtain ⟨hB, hUn⟩ := mem_uncountableTreeBranches.mp hB
  by_cases ht : ∃ y ∈ B, treeNodeHeight R T y = hartogs (ω : V)
  · obtain ⟨y, hy, hh⟩ := ht
    exact Or.inr ⟨y, mem_treeLevel.mpr ⟨hB.1.1 y hy, hh⟩,
      congrArg (fun C : V ↦ C ∩ X) (h.branch_eq_closedPredecessors hB hy hh)⟩
  · obtain ⟨y, hy, hh⟩ := hB.meets_countable_height h.1 h.2.2.1 hAC hUn hβ
    refine Or.inl ⟨y, mem_treeLevel.mpr ⟨hB.1.1 y hy, hh⟩, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨hxB, hxX⟩ := mem_inter_iff.mp hx
      have : IsOrdinal (treeNodeHeight R T x) := (h.1.nodeHeight_spec (hB.1.1 x hxB)).1
      have : IsOrdinal (hartogs (ω : V)) := hartogs_isOrdinal (ω : V)
      have hs : treeNodeHeight R T x ∈ hartogs (ω : V) := by
        rcases IsOrdinal.subset_iff.mp (h.nodeHeight_subset (hB.1.1 x hxB)) with he | hm
        · exact (ht ⟨x, hxB, he⟩).elim
        · exact hm
      have hl : treeNodeHeight R T x ∈ treeNodeHeight R T y := hh.symm ▸ hBound x hxX hs
      have hn : x ≠ y := fun he ↦ mem_irrefl _ (he ▸ hl)
      have hr : ⟨x, y⟩ₖ ∈ R := by
        rcases hB.1.2 x hxB y hy with hr | hr
        · exact hr
        · have hrh := h.1.nodeHeight_mem (hB.1.1 x hxB)
            (mem_treePredecessors.mpr ⟨hB.1.1 y hy, hr, hn.symm⟩)
          exact (mem_irrefl _ ((h.1.nodeHeight_spec (hB.1.1 y hy)).1.transitive _ hl _ hrh)).elim
      exact mem_inter_iff.mpr ⟨mem_treePredecessors.mpr ⟨hB.1.1 x hxB, hr, hn⟩, hxX⟩
    · intro hx
      obtain ⟨hxP, hxX⟩ := mem_inter_iff.mp hx
      exact mem_inter_iff.mpr ⟨(hB.downwardClosed h.1).2 y hy x hxP, hxX⟩

theorem IsKurepaTree.branchTraces_countable {R T X : V} (h : IsKurepaTree R T)
    (hAC : HasChoice V) (hX : X ⊆ T) (hc : X ≤# (ω : V)) :
    treeBranchTraces R T X ≤# (ω : V) := by
  let L := sep X (fun x ↦ treeNodeHeight R T x ∈ hartogs (ω : V)) (by zdef)
  have hLX : L ⊆ X := sep_subset
  obtain ⟨β, hβ, hb⟩ := h.1.countable_strict_height_bound hAC (subset_trans hLX hX)
    ((cardLE_of_subset hLX).trans hc) fun _ hx ↦ (mem_sep_iff.mp hx).2
  have hBound (x : V) (hx : x ∈ X) (hh : treeNodeHeight R T x ∈ hartogs (ω : V)) :
      treeNodeHeight R T x ∈ β := hb x (mem_sep_iff.mpr ⟨hx, hh⟩)
  have hqDef : ℒₛₑₜ-function₁[V] (fun y : V ↦ treePredecessors R T y ∩ X) := by zdef
  have hqMap : ∀ y ∈ treeLevel R T β, treePredecessors R T y ∩ X ∈ ℘ X :=
    fun _ _ ↦ mem_power_iff.mpr fun _ hx ↦ (mem_inter_iff.mp hx).2
  let q := graphOfDefinable (treeLevel R T β) (℘ X) (fun y ↦ treePredecessors R T y ∩ X) hqDef
  have hq : q ∈ (℘ X) ^ treeLevel R T β := graphOfDefinable_mem_function hqDef hqMap
  have hrDef : ℒₛₑₜ-function₁[V] (fun y : V ↦ treeClosedPredecessors R T y ∩ X) := by zdef
  have hrMap : ∀ y ∈ treeLevel R T (hartogs (ω : V)), treeClosedPredecessors R T y ∩ X ∈ ℘ X :=
    fun _ _ ↦ mem_power_iff.mpr fun _ hx ↦ (mem_inter_iff.mp hx).2
  let r := graphOfDefinable (treeLevel R T (hartogs (ω : V))) (℘ X)
    (fun y ↦ treeClosedPredecessors R T y ∩ X) hrDef
  have hr : r ∈ (℘ X) ^ treeLevel R T (hartogs (ω : V)) := graphOfDefinable_mem_function hrDef hrMap
  have hCount := hAC.union_cardLE_of_bound isCardinal_ω (subset_refl (ω : V))
    ((hAC.range_cardLE hq).trans (h.2.2.1 β))
    ((hAC.range_cardLE hr).trans (h.2.2.1 (hartogs (ω : V))))
  apply (cardLE_of_subset (Y := range q ∪ range r) ?_).trans hCount
  intro a ha
  obtain ⟨B, hB, rfl⟩ := mem_treeBranchTraces.mp ha
  rcases h.branch_trace_candidate hAC hB hβ hBound with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
  · exact mem_union_iff.mpr (Or.inl (mem_range_of_kpair_mem
      (kpair_mem_graphOfDefinable_iff.mpr ⟨hy, he ▸ hqMap y hy, he⟩)))
  · exact mem_union_iff.mpr (Or.inr (mem_range_of_kpair_mem
      (kpair_mem_graphOfDefinable_iff.mpr ⟨hy, he ▸ hrMap y hy, he⟩)))

theorem injection_image_eq_iff {e T K A B : V} (he : e ∈ K ^ T) (hi : Injective e)
    (hA : A ⊆ T) (hB : B ⊆ T) : (e “ A) = (e “ B) ↔ A = B := by
  refine ⟨fun hh ↦ ?_, fun hh ↦ hh ▸ rfl⟩
  have hs : ∀ C D, C ⊆ T → D ⊆ T → (e “ C) = (e “ D) → C ⊆ D := by
    intro C D hC _ hCD x hx
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function he x (hC x hx)
    have hym : y ∈ e “ D := hCD ▸ mem_image_iff.mpr ⟨x, hx, hxy⟩
    obtain ⟨z, hz, hzy⟩ := mem_image_iff.mp hym
    exact (hi x z y hxy hzy).symm ▸ hz
  exact subset_antisymm (hs A B hA hB hh) (hs B A hB hA hh.symm)

theorem injection_preimage_cardLE {e T K α : V} (he : e ∈ K ^ T) (hi : Injective e) :
    {x ∈ T ; e ‘ x ∈ α} ≤# α := by
  let X := {x ∈ T ; e ‘ x ∈ α}
  have hDef : ℒₛₑₜ-function₁[V] (fun x : V ↦ e ‘ x) :=
    Language.DefinableFunction₂.comp (F := value) inferInstance inferInstance
  have hMap : ∀ x ∈ X, e ‘ x ∈ α := fun _ hx ↦ (mem_sep_iff.mp hx).2
  let q := graphOfDefinable X α (fun x ↦ e ‘ x) hDef
  have hq : q ∈ α ^ X := graphOfDefinable_mem_function hDef hMap
  refine ⟨q, hq, ?_⟩
  intro x y z hxz hyz
  obtain ⟨hx, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hxz
  obtain ⟨hy, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hyz
  have hv := he₁.symm.trans he₂
  obtain ⟨u, _, hxu⟩ := exists_of_mem_function he x (mem_sep_iff.mp hx).1
  obtain ⟨v, _, hyv⟩ := exists_of_mem_function he y (mem_sep_iff.mp hy).1
  have huv := (value_eq_of_kpair_mem he hxu).symm.trans (hv.trans (value_eq_of_kpair_mem he hyv))
  subst v
  exact hi x y u hxu hyv

theorem image_inter_preimage {e T K A α : V} (he : e ∈ K ^ T) :
    e “ (A ∩ {x ∈ T ; e ‘ x ∈ α}) = (e “ A) ∩ α := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    obtain ⟨hxA, hxP⟩ := mem_inter_iff.mp hx
    exact mem_inter_iff.mpr ⟨mem_image_iff.mpr ⟨x, hxA, hxy⟩,
      (value_eq_of_kpair_mem he hxy) ▸ (mem_sep_iff.mp hxP).2⟩
  · intro hy
    obtain ⟨hyA, hyα⟩ := mem_inter_iff.mp hy
    obtain ⟨x, hxA, hxy⟩ := mem_image_iff.mp hyA
    exact mem_image_iff.mpr ⟨x, mem_inter_iff.mpr ⟨hxA, mem_sep_iff.mpr
      ⟨(mem_of_mem_functions he hxy).1, (value_eq_of_kpair_mem he hxy).symm ▸ hyα⟩⟩, hxy⟩

/-- Under `AC`, every Kurepa tree yields a Kurepa family. -/
theorem IsKurepaTree.exists_kurepaFamily {R T : V} (h : IsKurepaTree R T)
    (hAC : HasChoice V) : ∃ F : V, IsKurepaFamily F := by
  let κ := hartogs (ω : V)
  obtain ⟨e, he, hi⟩ := h.carrier_cardLE hAC
  let B := uncountableTreeBranches R T
  have hqDef : ℒₛₑₜ-function₁[V] (fun C : V ↦ e “ C) := by zdef
  have hqMap : ∀ C ∈ B, (e “ C) ∈ ℘ κ :=
    fun _ _ ↦ mem_power_iff.mpr (image_subset_of_mem_function he)
  let q := graphOfDefinable B (℘ κ) (fun C ↦ e “ C) hqDef
  have hq : q ∈ (℘ κ) ^ B := graphOfDefinable_mem_function hqDef hqMap
  have hqi : Injective q := by
    intro C D a hCa hDa
    obtain ⟨hC, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hCa
    obtain ⟨hD, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hDa
    exact (injection_image_eq_iff he hi
      (mem_uncountableTreeBranches.mp hC).1.1.1
      (mem_uncountableTreeBranches.mp hD).1.1.1).mp (he₁.symm.trans he₂)
  refine ⟨range q, range_subset_of_mem_function hq,
    h.2.2.2.trans ⟨q, mem_function_range_of_mem_function hq, hqi⟩, ?_⟩
  intro α hα
  let X := {x ∈ T ; e ‘ x ∈ α}
  have hX : X ⊆ T := sep_subset
  have hXc : X ≤# (ω : V) := (injection_preimage_cardLE he hi).trans (cardLE_of_mem_hartogs hα)
  have htc := h.branchTraces_countable hAC hX hXc
  have hrMap : ∀ a ∈ treeBranchTraces R T X, (e “ a) ∈ ℘ κ :=
    fun _ _ ↦ mem_power_iff.mpr (image_subset_of_mem_function he)
  let r := graphOfDefinable (treeBranchTraces R T X) (℘ κ) (fun a ↦ e “ a) hqDef
  have hr : r ∈ (℘ κ) ^ treeBranchTraces R T X := graphOfDefinable_mem_function hqDef hrMap
  apply (cardLE_of_subset (Y := range r) ?_).trans ((hAC.range_cardLE hr).trans htc)
  intro a ha
  obtain ⟨A, hA, rfl⟩ := mem_ordinalTraces.mp ha
  obtain ⟨C, hCA⟩ := mem_range_iff.mp hA
  obtain ⟨hC, _, heA⟩ := kpair_mem_graphOfDefinable_iff.mp hCA
  have hTrace : C ∩ X ∈ treeBranchTraces R T X := mem_treeBranchTraces.mpr ⟨C, hC, rfl⟩
  have hEq : A ∩ α = e “ (C ∩ X) := by rw [heA]; exact (image_inter_preimage he).symm
  exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr
    ⟨hTrace, hEq ▸ hrMap _ hTrace, hEq⟩)

/-! ### Equivalence of Kurepa trees and Kurepa families -/

/-- Under `AC`, Kurepa trees exist if and only if Kurepa families exist. -/
theorem exists_kurepaTree_iff_exists_kurepaFamily (hAC : HasChoice V) :
    (∃ R T : V, IsKurepaTree R T) ↔ ∃ F : V, IsKurepaFamily F :=
  ⟨fun ⟨_, _, h⟩ ↦ h.exists_kurepaFamily hAC, exists_kurepaTree_of_exists_kurepaFamily⟩

/-- Equivalence with the strict `ω₁`-height Kurepa tree formulation. -/
theorem exists_strict_kurepaTree_iff_exists_kurepaFamily (hAC : HasChoice V) :
    (∃ R T : V, IsKurepaTree R T ∧
      ∀ x ∈ T, treeNodeHeight R T x ∈ hartogs (ω : V)) ↔
      ∃ F : V, IsKurepaFamily F := by
  constructor
  · rintro ⟨_, _, h, _⟩
    exact h.exists_kurepaFamily hAC
  · rintro ⟨F, hF⟩
    refine ⟨ordinalTraceOrder F (hartogs (ω : V)), ordinalTraceNodes F (hartogs (ω : V)),
      hF.isKurepaTree, fun x hx ↦ ?_⟩
    rw [ordinalTrace_nodeHeight (hartogs_isOrdinal _) hx]
    obtain ⟨α, hα, _, _, rfl⟩ := ordinalTraceNode_components hx
    simpa only [kpair.π₁_kpair] using hα

end FFL.FirstOrder.SetTheory
