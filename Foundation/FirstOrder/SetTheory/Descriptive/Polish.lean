module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Descriptive.Borel
public import Foundation.FirstOrder.SetTheory.Descriptive.Continuous
public import Foundation.FirstOrder.SetTheory.Descriptive.Universal
public import Foundation.FirstOrder.SetTheory.Topology.CantorBendixson

/-!
# Polish Metric Spaces as Continuous Images of Baire Space

This file constructs choice-free Baire-space parameterizations of nonempty
closed subsets of Polish metric spaces and develops the Baire prefix machinery
used for analytic sets and Lusin separation:

- countably branching neighborhood schemes (`baireSchemeStep`,
  `baireSchemeState`, `baireSchemeNode`, `exists_baireSchemeBranch`),
  branch-limit continuity (`baireScheme_limitMap_continuous`), and limit-map
  assembly (`exists_baireSchemeLimitMap`);
- finite-prefix neighborhoods in Baire space (`bairePrefixNeighborhood`,
  `bairePrefixChild`, `bairePrefixAppend`, `exists_bairePoint_of_prefixes`,
  `exists_inseparable_bairePrefixChildren`);
- product parameterization (`IsContinuousMap.exists_baire_product_parameterization`);
- choice-free surjections from Baire space onto every nonempty closed subset
  of a Polish metric space (`IsPolishMetricOn.exists_continuous_baireMap_closed`,
  `IsPolishMetricOn.exists_continuous_baire_surjection`,
  `IsPolishMetricSpace.exists_continuous_baire_surjection`).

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

/-! ### Countably branching neighborhood schemes -/

/-- One step of a countably branching neighborhood scheme indexed by depth, current
neighborhood, and the next Baire digit. -/
noncomputable def baireSchemeStep (f c s : V) : V :=
  ⟨succ (kpair.π₁ s), f ‘ ⟨⟨kpair.π₁ s, kpair.π₂ s⟩ₖ, c ‘ (kpair.π₁ s)⟩ₖ⟩ₖ

instance baireSchemeStep.definable : ℒₛₑₜ-function₃[V] baireSchemeStep := by
  unfold baireSchemeStep; zdef

theorem baireSchemeStep_fixed_definable (f c : V) :
    ℒₛₑₜ-function₁[V] (baireSchemeStep f c) := by zdef

theorem emptyConst_definable : ℒₛₑₜ-function₁[V] (fun _ : V ↦ (∅ : V)) := by zdef

/-- Recursion state for a countably branching neighborhood scheme. -/
noncomputable def baireSchemeState (f U c n : V) : V :=
  succLimitRec ⟨(0 : V), U⟩ₖ (baireSchemeStep f c) (baireSchemeStep_fixed_definable f c)
    (fun _ ↦ ∅) emptyConst_definable n

private noncomputable def baireSchemeRecStep (f U c r : V) : V :=
  succLimitStep ⟨(0 : V), U⟩ₖ (baireSchemeStep f c) (fun _ ↦ ∅) r

private instance baireSchemeRecStep.definable (f U : V) :
    ℒₛₑₜ-function₂[V] (baireSchemeRecStep f U) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun y c r ↦
      (lh r = ∅ ∧ y = ⟨(0 : V), U⟩ₖ) ∨
      (∃ β, lh r = succ β ∧ y = baireSchemeStep f c (znth r β)) ∨
      (lh r ≠ ∅ ∧ (∀ β, lh r ≠ succ β) ∧ y = ∅)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = baireSchemeRecStep f U (v 1) (v 2) ↔ _
  classical
  unfold baireSchemeRecStep
  by_cases h0 : lh (v 2) = ∅
  · simp only [succLimitStep, h0, ite_true, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    constructor
    · exact Or.inl
    · rintro (hy | ⟨β, hβ, _⟩)
      · exact hy
      · exact (not_mem_empty (hβ.symm ▸ mem_succ_self β)).elim
  · by_cases hs : ∃ β, lh (v 2) = succ β
    · simp only [succLimitStep, h0, hs, ite_false, dite_true, false_and, false_or]
      constructor
      · intro hy
        exact Or.inl ⟨hs.choose, hs.choose_spec, hy⟩
      · rintro (⟨β, hβ, hy⟩ | ⟨_, hns, _⟩)
        · have hβEq : hs.choose = β := succ_inj.mp (hs.choose_spec.symm.trans hβ)
          exact hβEq.symm ▸ hy
        · exact (hns hs.choose hs.choose_spec).elim
    · have hns : ∀ β, lh (v 2) ≠ succ β := fun β hβ ↦ hs ⟨β, hβ⟩
      simp only [succLimitStep, h0, hs, ite_false, dite_false, false_and, false_or]
      constructor
      · intro hy; exact Or.inr ⟨h0, hns, hy⟩
      · rintro (⟨β, hβ, _⟩ | ⟨_, _, hy⟩)
        · exact (hs ⟨β, hβ⟩).elim
        · exact hy

instance baireSchemeState_definable (f U : V) :
    ℒₛₑₜ-function₂[V] (baireSchemeState f U) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun y c α ↦
      (IsOrdinal α ∧ ∃ g, Seq g ∧ lh g = α ∧
        (∀ β ∈ lh g, ∀ z, ⟨β, z⟩ₖ ∈ g ↔ z = baireSchemeRecStep f U c (g ↾ β)) ∧
        y = baireSchemeRecStep f U c g) ∨
      (¬ IsOrdinal α ∧ y = ∅)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = baireSchemeState f U (v 1) (v 2) ↔ _
  by_cases hα : IsOrdinal (v 2)
  · simp only [hα, true_and, not_true_eq_false, false_and, or_false]
    let α : Ordinal V := ⟨v 2, hα⟩
    have hStepDef := succLimitStep_definable ⟨(0 : V), U⟩ₖ
      (baireSchemeStep_fixed_definable f (v 1)) emptyConst_definable
    have hAtt := Replacement.isAttempt_attemptOrEmpty (baireSchemeRecStep f U (v 1)) hStepDef α
    have hLh := Replacement.lh_attemptOrEmpty_eq (baireSchemeRecStep f U (v 1)) hStepDef α
    have hEq : attemptOrEmpty (baireSchemeRecStep f U (v 1)) α =
        Replacement.replAttemptOrEmpty (baireSchemeRecStep f U (v 1)) hStepDef α :=
      Replacement.attemptOrEmpty_eq_replAttemptOrEmpty _ _ α
    constructor
    · intro hy
      refine ⟨attemptOrEmpty (baireSchemeRecStep f U (v 1)) α, hAtt.1, hLh, hAtt.2, ?_⟩
      rw [baireSchemeState, succLimitRec, Replacement.transfiniteRec] at hy
      simp only [hα, ite_true] at hy
      rw [hy]
      exact congrArg (baireSchemeRecStep f U (v 1)) hEq.symm
    · rintro ⟨g, hSeq, hGLh, hGRec, hy⟩
      have hGAtt : IsAttempt (baireSchemeRecStep f U (v 1)) g := ⟨hSeq, hGRec⟩
      have : IsFunction g := hSeq.IsFunction
      have : IsFunction (attemptOrEmpty (baireSchemeRecStep f U (v 1)) α) := hAtt.1.IsFunction
      have hgEq : g = attemptOrEmpty (baireSchemeRecStep f U (v 1)) α :=
        IsAttempt.isAttempt_unique hGAtt hAtt hGLh hLh
      rw [hy, baireSchemeState, succLimitRec, Replacement.transfiniteRec]
      simp only [hα, ite_true, hgEq]
      exact congrArg (baireSchemeRecStep f U (v 1)) hEq
  · simp only [baireSchemeState, succLimitRec, Replacement.transfiniteRec, hα, ite_false,
      false_and, not_false_eq_true, true_and, false_or]

theorem baireSchemeState_zero (f U c : V) :
    baireSchemeState f U c 0 = ⟨(0 : V), U⟩ₖ :=
  succLimitRec_zero _ _ _

theorem baireSchemeState_succ (f U c : V) {n : V} (hn : n ∈ (ω : V)) :
    baireSchemeState f U c (succ n) = baireSchemeStep f c (baireSchemeState f U c n) := by
  have : IsOrdinal n := IsOrdinal.nat hn
  exact succLimitRec_succ _ _ _

theorem baireSchemeState_fst (f U c : V) {n : V} (hn : n ∈ (ω : V)) :
    kpair.π₁ (baireSchemeState f U c n) = n := by
  have : ℒₛₑₜ-function₂[V] (baireSchemeState f U) := baireSchemeState_definable f U
  let P : V → Prop := fun n ↦ kpair.π₁ (baireSchemeState f U c n) = n
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  apply naturalNumber_induction (P := P) hP ?_ ?_ n hn
  · simp [P, baireSchemeState_zero]
  · intro m hm ih
    simp [P, baireSchemeState_succ f U c hm, baireSchemeStep, ih]

/-- The `n`-th neighborhood along Baire branch `c` in the scheme `(f, U)`. -/
noncomputable def baireSchemeNode (f U c n : V) : V :=
  kpair.π₂ (baireSchemeState f U c n)

instance baireSchemeNode_definable (f U : V) :
    ℒₛₑₜ-function₂[V] (baireSchemeNode f U) := by
  unfold baireSchemeNode; zdef

@[simp] theorem baireSchemeNode_zero (f U c : V) : baireSchemeNode f U c 0 = U := by
  simp [baireSchemeNode, baireSchemeState_zero]

theorem baireSchemeNode_succ (f U c : V) {n : V} (hn : n ∈ (ω : V)) :
    baireSchemeNode f U c (succ n) = f ‘ ⟨⟨n, baireSchemeNode f U c n⟩ₖ, c ‘ n⟩ₖ := by
  simp [baireSchemeNode, baireSchemeState_succ f U c hn,
    baireSchemeStep, baireSchemeState_fst f U c hn]

theorem baireSchemeNode_eq_of_prefix (f U : V) {c b n : V} (hn : n ∈ (ω : V))
    (hcb : ∀ i ∈ n, c ‘ i = b ‘ i) :
    baireSchemeNode f U c n = baireSchemeNode f U b n := by
  let P : V → Prop := fun n ↦ ∀ c b : V,
    (∀ i ∈ n, c ‘ i = b ‘ i) → baireSchemeNode f U c n = baireSchemeNode f U b n
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  have hall : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction (P := P) hP
    · intro c b _; simp
    · intro m hm ih c b h
      rw [baireSchemeNode_succ f U c hm, baireSchemeNode_succ f U b hm,
        ih c b (fun i hi ↦ h i (mem_succ_iff.mpr (Or.inr hi))), h m (mem_succ_self m)]
  exact hall n hn c b hcb

theorem baireSchemeNode_mem {f U H c n : V} (hU : U ∈ H)
    (hc : c ∈ (ω : V) ^ (ω : V))
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ H, ∀ k ∈ (ω : V), f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ ∈ H)
    (hn : n ∈ (ω : V)) : baireSchemeNode f U c n ∈ H := by
  have : ℒₛₑₜ-function₂[V] (baireSchemeNode f U) := baireSchemeNode_definable f U
  let P : V → Prop := fun n ↦ baireSchemeNode f U c n ∈ H
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  apply naturalNumber_induction (P := P) hP ?_ ?_ n hn
  · simpa [P] using hU
  · intro m hm ih
    change baireSchemeNode f U c (succ m) ∈ H
    rw [baireSchemeNode_succ f U c hm]
    exact hf m hm _ ih _ (range_subset_of_mem_function hc _ (value_mem_range hc hm))

theorem exists_baireSchemeBranch {f U H c : V} (hU : U ∈ H)
    (hc : c ∈ (ω : V) ^ (ω : V))
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ H, ∀ k ∈ (ω : V), f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ ∈ H) :
    ∃ b ∈ H ^ (ω : V), ∀ n ∈ (ω : V), b ‘ n = baireSchemeNode f U c n := by
  have : ℒₛₑₜ-function₂[V] (baireSchemeNode f U) := baireSchemeNode_definable f U
  have hbDef : ℒₛₑₜ-function₁[V] (baireSchemeNode f U c) := by zdef
  have hbMap : ∀ n ∈ (ω : V), baireSchemeNode f U c n ∈ H :=
    fun n hn ↦ baireSchemeNode_mem hU hc hf hn
  let b := graphOfDefinable (ω : V) H (baireSchemeNode f U c) hbDef
  exact ⟨b, graphOfDefinable_mem_function hbDef hbMap,
    fun n hn ↦ value_graphOfDefinable hbDef hbMap hn⟩

/-! ### Finite-prefix neighborhoods in Baire space -/

/-- A finite-prefix neighborhood in Baire space. -/
noncomputable def bairePrefixNeighborhood (c n : V) : V :=
  sep ((ω : V) ^ (ω : V)) (fun b ↦ ∀ i ∈ n, b ‘ i = c ‘ i) (by zdef)

@[simp] theorem mem_bairePrefixNeighborhood {b c n : V} :
    b ∈ bairePrefixNeighborhood c n ↔
      b ∈ (ω : V) ^ (ω : V) ∧ ∀ i ∈ n, b ‘ i = c ‘ i := mem_sep_iff

instance bairePrefixNeighborhood.definable : ℒₛₑₜ-function₂[V] bairePrefixNeighborhood := by
  have hd : ℒₛₑₜ-relation₃[V] (fun U c n ↦
      ∀ b, b ∈ U ↔ b ∈ (ω : V) ^ (ω : V) ∧ ∀ i ∈ n, b ‘ i = c ‘ i) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = bairePrefixNeighborhood (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, bairePrefixNeighborhood, mem_sep_iff]

theorem bairePrefixNeighborhood_open {c n : V}
    (hc : c ∈ (ω : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
    bairePrefixNeighborhood c n ∈ Topology.topology (baireSpace : V) := by
  let P : V → Prop := fun n ↦ bairePrefixNeighborhood c n ∈ Topology.topology (baireSpace : V)
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  apply naturalNumber_induction (P := P) hP ?_ ?_ n hn
  · have heq : bairePrefixNeighborhood c (∅ : V) = Topology.space (baireSpace : V) := by
      rw [space_baireSpace]
      ext b
      simp
    simpa only [P, zero_def, heq] using baireSpace_isTopologicalSpace.space_mem_topology (V := V)
  · intro m hm ih
    have hcm := range_subset_of_mem_function hc _ (value_mem_range hc hm)
    have heq : bairePrefixNeighborhood c (succ m) = bairePrefixNeighborhood c m ∩
        productCylinder (baireFamily : V) (ω : V) m {c ‘ m} := by
      ext b
      have hSpace : b ∈ productSpace (baireFamily : V) (ω : V) ↔ b ∈ (ω : V) ^ (ω : V) := by
        rw [← space_baireSpace, baireSpace, space_productTopologicalSpace]
      simp only [mem_bairePrefixNeighborhood, mem_inter_iff, mem_productCylinder_iff,
        hSpace, mem_singleton_iff]
      constructor
      · rintro ⟨hb, h⟩
        exact ⟨⟨hb, fun i hi ↦ h i (mem_succ_iff.mpr (Or.inr hi))⟩,
          hb, h m (mem_succ_self m)⟩
      · rintro ⟨⟨hb, h⟩, _, hbm⟩
        refine ⟨hb, fun i hi ↦ ?_⟩
        rcases mem_succ_iff.mp hi with rfl | hi
        · exact hbm
        · exact h i hi
    change bairePrefixNeighborhood c (succ m) ∈ Topology.topology (baireSpace : V)
    rw [heq]
    exact baireSpace_isTopologicalSpace.inter_mem ih (baire_coordinate_cylinder_open hm hcm)

/-- Two arbitrary Baire points can be placed in two specified rows of one parameter. -/
theorem baire_two_rows_surjective {b u v : V}
    (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V))
    (hu : u ∈ (ω : V) ^ (ω : V)) (hv : v ∈ (ω : V) ^ (ω : V)) :
    ∃ c ∈ (ω : V) ^ (ω : V), baireRow b ∅ c = u ∧ baireRow b (succ ∅) c = v := by
  let sel : V → V := fun i ↦ by classical exact if i = ∅ then u else v
  have hIf : ℒₛₑₜ-function₁[V] sel := by
    have hd : ℒₛₑₜ-relation[V] (fun r i ↦ (i = ∅ ∧ r = u) ∨ (i ≠ ∅ ∧ r = v)) := by zdef
    apply hd.of_iff
    intro w
    change w 0 = sel (w 1) ↔ _
    classical
    dsimp only [sel]
    by_cases hi : w 1 = ∅ <;> simp [hi]
  have hpMap : ∀ i ∈ (ω : V), sel i ∈ (ω : V) ^ (ω : V) := fun i _ ↦ by
    classical
    dsimp only [sel]
    split_ifs <;> assumption
  let p := graphOfDefinable (ω : V) ((ω : V) ^ (ω : V)) sel hIf
  have hp : p ∈ ((ω : V) ^ (ω : V)) ^ (ω : V) := graphOfDefinable_mem_function hIf hpMap
  obtain ⟨c, hc, hRows⟩ := baireRow_simultaneously_surjective hb hp
  have h0ω : (∅ : V) ∈ (ω : V) := zero_def (V := V) ▸ zero_mem_ω
  have h1ω : succ (∅ : V) ∈ (ω : V) := ω_succ_closed h0ω
  refine ⟨c, hc, ?_, ?_⟩
  · rw [hRows ∅ h0ω, value_graphOfDefinable hIf hpMap h0ω]
    classical
    simp only [sel, ite_true]
  · rw [hRows (succ ∅) h1ω, value_graphOfDefinable hIf hpMap h1ω]
    have hne : succ (∅ : V) ≠ ∅ := fun he ↦ not_mem_empty (he ▸ mem_succ_self ∅)
    classical
    simp only [sel, hne, ite_false]

/-- If a space is a continuous Baire image, so is its binary product with Baire space. -/
theorem IsContinuousMap.exists_baire_product_parameterization {f T : V}
    (hf : IsContinuousMap f (baireSpace : V) T) (hRange : range f = Topology.space T) :
    ∃ L M, IsContinuousMap L (baireSpace : V) T ∧
      IsContinuousMap M (baireSpace : V) baireSpace ∧
      range (binaryPairMap (Topology.space (baireSpace : V)) (Topology.space T)
        (Topology.space (baireSpace : V)) L M) =
          Topology.space T ×ˢ Topology.space (baireSpace : V) := by
  obtain ⟨b, hb, hCont, _⟩ := exists_baire_sequence_coding (V := V)
  have h0ω : (∅ : V) ∈ (ω : V) := zero_def (V := V) ▸ zero_mem_ω
  have h1ω : succ (∅ : V) ∈ (ω : V) := ω_succ_closed h0ω
  let L := compose (baireRowMap b ∅) f
  let M := baireRowMap b (succ ∅)
  have hL : IsContinuousMap L (baireSpace : V) T := (hCont ∅ h0ω).comp hf
  have hM : IsContinuousMap M (baireSpace : V) baireSpace := hCont (succ ∅) h1ω
  let G := binaryPairMap (Topology.space (baireSpace : V)) (Topology.space T)
    (Topology.space (baireSpace : V)) L M
  have hG := binaryPairMap_mem hL.1 hM.1
  refine ⟨L, M, hL, hM, subset_antisymm (range_subset_of_mem_function hG) fun p hp ↦ ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
  have hxr : x ∈ range f := by rwa [hRange]
  obtain ⟨u, hux⟩ := mem_range_iff.mp hxr
  have hu := (mem_of_mem_functions hf.1 hux).1
  have huFun : u ∈ (ω : V) ^ (ω : V) := by rwa [← space_baireSpace]
  have hyFun : y ∈ (ω : V) ^ (ω : V) := by rwa [← space_baireSpace]
  obtain ⟨c, hc, hc0, hc1⟩ := baire_two_rows_surjective hb huFun hyFun
  have hcS : c ∈ Topology.space (baireSpace : V) := by rwa [space_baireSpace]
  have hLc : L ‘ c = x := by
    rw [value_compose_eq (hCont ∅ h0ω).1 hf.1 hcS, baireRowMap_value hb.1 h0ω hc, hc0]
    exact value_eq_of_kpair_mem hf.1 hux
  have hMc : M ‘ c = y := by
    rw [baireRowMap_value hb.1 h1ω hc, hc1]
  have hGc : G ‘ c = ⟨x, y⟩ₖ := by
    rw [binaryPairMap_value hL.1 hM.1 hcS, hLc, hMc]
  rw [← hGc]
  exact value_mem_range hG hcS

/-- The child cylinder obtained by specifying one further coordinate. -/
noncomputable def bairePrefixChild (c n k : V) : V :=
  sep (bairePrefixNeighborhood c n) (fun b ↦ b ‘ n = k) (by zdef)

@[simp] theorem mem_bairePrefixChild {b c n k : V} :
    b ∈ bairePrefixChild c n k ↔ b ∈ bairePrefixNeighborhood c n ∧ b ‘ n = k := mem_sep_iff

instance bairePrefixChild.definable : ℒₛₑₜ-function₃[V] bairePrefixChild := by
  have hd : ℒₛₑₜ-relation₄[V] (fun C c n k ↦ ∀ b,
      b ∈ C ↔ b ∈ bairePrefixNeighborhood c n ∧ b ‘ n = k) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = bairePrefixChild (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_bairePrefixChild]

theorem exists_bairePrefixChild_image_family {f X c n : V}
    (hf : f ∈ X ^ ((ω : V) ^ (ω : V))) (hn : n ∈ (ω : V)) :
    ∃ H, H ≤# (ω : V) ∧ ⋃ˢ H = image f (bairePrefixNeighborhood c n) ∧
      (∀ C ∈ H, C ⊆ X) ∧
      ∀ C ∈ H, ∃ k ∈ (ω : V), C = image f (bairePrefixChild c n k) := by
  have hgDef : ℒₛₑₜ-function₁[V] (fun k ↦ image f (bairePrefixChild c n k)) := by zdef
  have hgMap : ∀ k ∈ (ω : V), image f (bairePrefixChild c n k) ∈ ℘ X := fun _ _ ↦
    mem_power_iff.mpr fun _ hx ↦ by
      obtain ⟨_, _, hbx⟩ := mem_image_iff.mp hx
      exact (mem_of_mem_functions hf hbx).2
  let g := graphOfDefinable (ω : V) (℘ X) (fun k ↦ image f (bairePrefixChild c n k)) hgDef
  have hg : g ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hgDef hgMap
  have hVal : ∀ k ∈ (ω : V), g ‘ k = image f (bairePrefixChild c n k) :=
    fun k hk ↦ value_graphOfDefinable hgDef hgMap hk
  refine ⟨range g, range_cardLE_omega_of_mem_function_of_cardLE_omega hg (CardLE.refl _),
    ?_, fun _ hC ↦ mem_power_iff.mp (range_subset_of_mem_function hg _ hC), fun C hC ↦ ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
      obtain ⟨k, hkC⟩ := mem_range_iff.mp hC
      have hk := (mem_of_mem_functions hg hkC).1
      have he := value_eq_of_kpair_mem hg hkC
      rw [← he, hVal k hk] at hxC
      obtain ⟨b, hb, hbx⟩ := mem_image_iff.mp hxC
      exact mem_image_iff.mpr ⟨b, (mem_bairePrefixChild.mp hb).1, hbx⟩
    · intro hx
      obtain ⟨b, hb, hbx⟩ := mem_image_iff.mp hx
      have hbFun := (mem_bairePrefixNeighborhood.mp hb).1
      have hk := range_subset_of_mem_function hbFun _ (value_mem_range hbFun hn)
      refine mem_sUnion_iff.mpr ⟨g ‘ (b ‘ n), value_mem_range hg hk, ?_⟩
      rw [hVal _ hk]
      exact mem_image_iff.mpr ⟨b, mem_bairePrefixChild.mpr ⟨hb, rfl⟩, hbx⟩
  · obtain ⟨k, hkC⟩ := mem_range_iff.mp hC
    have hk := (mem_of_mem_functions hg hkC).1
    exact ⟨k, hk, (value_eq_of_kpair_mem hg hkC).symm.trans (hVal k hk)⟩

theorem exists_inseparable_bairePrefixChildren (hCC : HasCountableChoice V)
    {T f g c d n : V}
    (hf : f ∈ Topology.space T ^ ((ω : V) ^ (ω : V)))
    (hg : g ∈ Topology.space T ^ ((ω : V) ^ (ω : V))) (hn : n ∈ (ω : V))
    (hNot : ¬ BorelSeparated T (image f (bairePrefixNeighborhood c n))
      (image g (bairePrefixNeighborhood d n))) :
    ∃ k ∈ (ω : V), ∃ l ∈ (ω : V),
      ¬ BorelSeparated T (image f (bairePrefixChild c n k))
        (image g (bairePrefixChild d n l)) := by
  obtain ⟨H, hH, heH, hHX, hPiecesH⟩ := exists_bairePrefixChild_image_family (c := c) hf hn
  obtain ⟨K, hK, heK, hKX, hPiecesK⟩ := exists_bairePrefixChild_image_family (c := d) hg hn
  have hUnions : ¬ BorelSeparated T (⋃ˢ H) (⋃ˢ K) := by rwa [heH, heK]
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_not_borelSeparated_of_sUnions hCC hH hK hHX hKX hUnions
  obtain ⟨k, hk, rfl⟩ := hPiecesH A hA
  obtain ⟨l, hl, rfl⟩ := hPiecesK B hB
  exact ⟨k, hk, l, hl, hAB⟩

/-- Append one digit to a finite Baire prefix. -/
noncomputable def bairePrefixAppend (c n k : V) : V := c ∪ {⟨n, k⟩ₖ}

instance bairePrefixAppend.definable : ℒₛₑₜ-function₃[V] bairePrefixAppend := by
  unfold bairePrefixAppend; zdef

theorem bairePrefixAppend_mem {c n k : V} (hc : c ∈ (ω : V) ^ n)
    (hk : k ∈ (ω : V)) : bairePrefixAppend c n k ∈ (ω : V) ^ succ n := by
  apply mem_function.intro
  · intro p hp
    rcases mem_union_iff.mp hp with hp | hp
    · obtain ⟨i, hi, v, hv, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hc p hp)
      exact kpair_mem_iff.mpr ⟨mem_succ_iff.mpr (Or.inr hi), hv⟩
    · have he := mem_singleton_iff.mp hp
      subst p
      exact kpair_mem_iff.mpr ⟨mem_succ_self n, hk⟩
  · intro i hi
    rcases mem_succ_iff.mp hi with rfl | hi
    · refine ⟨k, mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)), fun v hv ↦ ?_⟩
      rcases mem_union_iff.mp hv with hv | hv
      · exact (mem_irrefl i (mem_of_mem_functions hc hv).1).elim
      · exact (kpair_iff.mp (mem_singleton_iff.mp hv)).2
    · obtain ⟨v, hv, hu⟩ := exists_unique_of_mem_function hc i hi
      refine ⟨v, mem_union_iff.mpr (Or.inl hv), fun w hw ↦ ?_⟩
      rcases mem_union_iff.mp hw with hw | hw
      · exact hu w hw
      · have he := (kpair_iff.mp (mem_singleton_iff.mp hw)).1
        subst i
        exact (mem_irrefl n hi).elim

theorem bairePrefixAppend_value_old {c n k i : V} (hc : c ∈ (ω : V) ^ n)
    (hk : k ∈ (ω : V)) (hi : i ∈ n) :
    (bairePrefixAppend c n k) ‘ i = c ‘ i := by
  obtain ⟨v, _, hv⟩ := exists_of_mem_function hc i hi
  exact (value_eq_of_kpair_mem (bairePrefixAppend_mem hc hk)
    (mem_union_iff.mpr (Or.inl hv))).trans (value_eq_of_kpair_mem hc hv).symm

theorem bairePrefixAppend_value_new {c n k : V} (hc : c ∈ (ω : V) ^ n)
    (hk : k ∈ (ω : V)) : (bairePrefixAppend c n k) ‘ n = k :=
  value_eq_of_kpair_mem (bairePrefixAppend_mem hc hk)
    (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))

theorem bairePrefixNeighborhood_append {c n k : V} (hc : c ∈ (ω : V) ^ n)
    (hk : k ∈ (ω : V)) :
    bairePrefixNeighborhood (bairePrefixAppend c n k) (succ n) = bairePrefixChild c n k := by
  ext b
  simp only [mem_bairePrefixNeighborhood, mem_bairePrefixChild]
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨⟨hb, fun i hi ↦ (h i (mem_succ_iff.mpr (Or.inr hi))).trans
      (bairePrefixAppend_value_old hc hk hi)⟩, ?_⟩
    exact (h n (mem_succ_self n)).trans (bairePrefixAppend_value_new hc hk)
  · rintro ⟨⟨hb, h⟩, hn⟩
    refine ⟨hb, fun i hi ↦ ?_⟩
    rcases mem_succ_iff.mp hi with rfl | hi
    · exact hn.trans (bairePrefixAppend_value_new hc hk).symm
    · exact (h i hi).trans (bairePrefixAppend_value_old hc hk hi).symm

theorem exists_bairePoint_of_prefixes {a : V}
    (hPrefixes : ∀ n ∈ (ω : V), a ‘ n ∈ (ω : V) ^ n)
    (hStep : ∀ n ∈ (ω : V), ∃ k ∈ (ω : V), a ‘ (succ n) = bairePrefixAppend (a ‘ n) n k) :
    ∃ c ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V), ∀ i ∈ n, c ‘ i = (a ‘ n) ‘ i := by
  have hcDef : ℒₛₑₜ-function₁[V] (fun i ↦ (a ‘ (succ i)) ‘ i) := by zdef
  have hcMap : ∀ i ∈ (ω : V), (a ‘ (succ i)) ‘ i ∈ (ω : V) := fun i hi ↦
    range_subset_of_mem_function (hPrefixes _ (ω_succ_closed hi)) _
      (value_mem_range (hPrefixes _ (ω_succ_closed hi)) (mem_succ_self i))
  let c := graphOfDefinable (ω : V) (ω : V) (fun i ↦ (a ‘ (succ i)) ‘ i) hcDef
  have hc : c ∈ (ω : V) ^ (ω : V) := graphOfDefinable_mem_function hcDef hcMap
  have hVal : ∀ i ∈ (ω : V), c ‘ i = (a ‘ (succ i)) ‘ i :=
    fun i hi ↦ value_graphOfDefinable hcDef hcMap hi
  refine ⟨c, hc, ?_⟩
  let P : V → Prop := fun n ↦ ∀ i ∈ n, c ‘ i = (a ‘ n) ‘ i
  have hDef : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  apply naturalNumber_induction (P := P) hDef ?_ ?_
  · intro i hi
    exact (not_mem_empty (zero_def (V := V) ▸ hi)).elim
  · intro n hn ih i hi
    obtain ⟨k, hk, he⟩ := hStep n hn
    rcases mem_succ_iff.mp hi with rfl | hi
    · exact hVal i hn
    · rw [he, bairePrefixAppend_value_old (hPrefixes n hn) hk hi]
      exact ih i hi

theorem bairePrefixNeighborhood_eq_of_values {c d n : V}
    (h : ∀ i ∈ n, c ‘ i = d ‘ i) :
    bairePrefixNeighborhood c n = bairePrefixNeighborhood d n := by
  ext b
  simp only [mem_bairePrefixNeighborhood]
  exact ⟨fun ⟨hb, hv⟩ ↦ ⟨hb, fun i hi ↦ (hv i hi).trans (h i hi)⟩,
    fun ⟨hb, hv⟩ ↦ ⟨hb, fun i hi ↦ (hv i hi).trans (h i hi).symm⟩⟩

/-! ### Branch limits and Polish surjections -/

private theorem existsUnique_point_in_nested_closures {d X A b s : V}
    (hd : IsCompleteMetricOn d X) (hA : IsClosed (metricTopologicalSpace d X) A)
    (hs : IsSequenceIn (metricTopologicalSpace d X) s)
    (hPts : ∀ n ∈ (ω : V), s ‘ n ∈ b ‘ n)
    (hStep : ∀ n ∈ (ω : V), b ‘ (succ n) ⊆ b ‘ n)
    (hMeet : ∀ n ∈ (ω : V), IsNonempty (b ‘ n ∩ A))
    (hSmall : ∀ δ : V, realLT realZero δ → ∃ n ∈ (ω : V),
      HasSmallMetricDiameter d δ (closure (metricTopologicalSpace d X) (b ‘ n))) :
    ∃! x : V, x ∈ A ∧ ∀ n ∈ (ω : V), x ∈ closure (metricTopologicalSpace d X) (b ‘ n) := by
  have hT := hd.1.metricTopologicalSpace_isTopologicalSpace
  have hCauchy := points_in_nestedSequence_isCauchy hd.1 hs hPts hStep hSmall
  obtain ⟨x, hxLim⟩ := hd.2 s hCauchy
  have hxCl := hxLim.mem_closures_of_nestedSequence hT hPts hStep
  have hxA : x ∈ A := by
    rw [← closure_eq_self_of_isClosed hT hA]
    have hxSpace : x ∈ Topology.space (metricTopologicalSpace d X) :=
      (closure_isClosed hT (A := b ‘ 0)).1 x (hxCl 0 zero_mem_ω)
    have hxX : x ∈ X := by simpa using hxSpace
    refine (mem_closure_iff hT).mpr ⟨hxSpace, fun U hU hxU ↦ ?_⟩
    have hU' : U ∈ metricTopology d X := by simpa using hU
    obtain ⟨B₀, hB₀, hxB₀, hB₀U⟩ := (mem_basisTopology_iff.mp hU').2 x hxU
    obtain ⟨_, a, ha, r₀, hr₀, rfl⟩ := mem_sep_iff.mp hB₀
    obtain ⟨_, hax⟩ := mem_metricBall_iff.mp hxB₀
    let R₀ : RealSet V := ⟨r₀, hr₀.2.1⟩
    let δ : RealSet V := R₀ - hd.1.dist ha hxX
    have hδPos : (0 : RealSet V) < δ := sub_pos.mpr hax
    obtain ⟨n, hn, hDiam⟩ := hSmall δ.val hδPos
    obtain ⟨y, hy⟩ := hMeet n hn
    obtain ⟨hyb, hyA⟩ := mem_inter_iff.mp hy
    have hyX : y ∈ X := by simpa using hA.1 y hyA
    have hyCl : y ∈ closure (metricTopologicalSpace d X) (b ‘ n) :=
      (mem_closure_iff hT).mpr ⟨by simpa using hyX, fun W _ hyW ↦
        ⟨y, mem_inter_iff.mpr ⟨hyW, hyb⟩⟩⟩
    have hxy := hDiam x (hxCl n hn) y hyCl
    have hyBall : y ∈ metricBall d X x δ.val := mem_metricBall_iff.mpr ⟨hyX, hxy⟩
    exact ⟨y, mem_inter_iff.mpr ⟨hB₀U y (hd.1.metricBall_subset_of_radius_le_sub ha hxX
      R₀.mem δ.mem (le_refl δ) y hyBall), hyA⟩⟩
  exact ExistsUnique.intro x ⟨hxA, hxCl⟩ fun y hy ↦
    eq_of_mem_shrinking_closures hd.1 hy.2 hxCl hSmall

/-- Completeness and shrinking closures give a unique point for each Baire branch. -/
theorem existsUnique_baireSchemePoint {d X A H f U ε D g c : V}
    (hd : IsCompleteMetricOn d X) (hA : IsClosed (metricTopologicalSpace d X) A)
    (hU : U ∈ H) (hc : c ∈ (ω : V) ^ (ω : V))
    (hH : ∀ W ∈ H, W ⊆ X ∧ IsNonempty (W ∩ A))
    (hD : D ⊆ X) (hg : g ∈ D ^ H) (hSelect : ∀ W ∈ H, g ‘ W ∈ W)
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ H, ∀ k ∈ (ω : V),
      f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ ∈ H ∧
      closure (metricTopologicalSpace d X) (f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ) ⊆ W ∧
      HasSmallMetricDiameter d (ε ‘ n)
        (closure (metricTopologicalSpace d X) (f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ)))
    (hScale : ∀ δ : V, realLT realZero δ → ∃ n ∈ (ω : V), realLT (ε ‘ n) δ) :
    ∃! x : V, x ∈ A ∧ ∀ n ∈ (ω : V),
      x ∈ closure (metricTopologicalSpace d X) (baireSchemeNode f U c n) := by
  have hMem := fun n hn W hW k hk ↦ (hf n hn W hW k hk).1
  obtain ⟨b, hb, hVal⟩ := exists_baireSchemeBranch hU hc hMem
  obtain ⟨s, hs, hPoint⟩ := exists_points_in_neighborhoodSequence
    (T := metricTopologicalSpace d X)
    (by simpa only [space_metricTopologicalSpace] using hD) hg hSelect hb
  have hbMem : ∀ n ∈ (ω : V), b ‘ n ∈ H := fun n hn ↦
    range_subset_of_mem_function hb _ (value_mem_range hb hn)
  have hControl : ∀ n ∈ (ω : V),
      closure (metricTopologicalSpace d X) (b ‘ (succ n)) ⊆ b ‘ n ∧
      HasSmallMetricDiameter d (ε ‘ n) (closure (metricTopologicalSpace d X) (b ‘ (succ n))) := by
    intro n hn
    have h := (hf n hn _ (hbMem n hn) _
      (range_subset_of_mem_function hc _ (value_mem_range hc hn))).2
    rw [hVal (succ n) (ω_succ_closed hn), baireSchemeNode_succ f U c hn, ← hVal n hn]
    exact h
  have hT := hd.1.metricTopologicalSpace_isTopologicalSpace
  have hStep : ∀ n ∈ (ω : V), b ‘ (succ n) ⊆ b ‘ n := fun n hn x hx ↦
    (hControl n hn).1 x (subset_closure hT (by simpa only [space_metricTopologicalSpace] using
      (hH _ (hbMem _ (ω_succ_closed hn))).1) x hx)
  have hSmall : ∀ δ : V, realLT realZero δ → ∃ n ∈ (ω : V),
      HasSmallMetricDiameter d δ (closure (metricTopologicalSpace d X) (b ‘ n)) := fun δ hδ ↦ by
    obtain ⟨n, hn, hlt⟩ := hScale δ hδ
    exact ⟨succ n, ω_succ_closed hn, fun x hx y hy ↦
      realLT_trans ((hControl n hn).2 x hx y hy) hlt⟩
  obtain ⟨x, hx, hUnique⟩ := existsUnique_point_in_nested_closures hd hA hs hPoint hStep
    (fun n hn ↦ (hH _ (hbMem n hn)).2) hSmall
  exact ⟨x, ⟨hx.1, fun n hn ↦ by simpa only [hVal n hn] using hx.2 n hn⟩,
    fun y hy ↦ hUnique y ⟨hy.1, fun n hn ↦ by simpa only [hVal n hn] using hy.2 n hn⟩⟩

/-- A uniformly shrinking scheme makes its branch-limit function continuous. -/
theorem baireScheme_limitMap_continuous {d X f U F : V}
    (hd : IsMetricOn d X) (hF : F ∈ X ^ ((ω : V) ^ (ω : V)))
    (hPoints : ∀ c ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V),
      F ‘ c ∈ closure (metricTopologicalSpace d X) (baireSchemeNode f U c n))
    (hSmall : ∀ δ : V, realLT realZero δ → ∃ n ∈ (ω : V),
      ∀ c ∈ (ω : V) ^ (ω : V), HasSmallMetricDiameter d δ
        (closure (metricTopologicalSpace d X) (baireSchemeNode f U c n))) :
    IsContinuousMap F (baireSpace : V) (metricTopologicalSpace d X) := by
  refine ⟨by simpa only [space_metricTopologicalSpace, space_baireSpace] using hF, fun O hO ↦ ?_⟩
  apply baireSpace_isTopologicalSpace.basisTopology_subset
    (B := Topology.topology (baireSpace : V)) (subset_refl _)
  refine mem_basisTopology_iff.mpr ⟨fun c hc ↦ (mem_filterPreimage.mp hc).1, fun c hc ↦ ?_⟩
  obtain ⟨hcS, hcO⟩ := mem_filterPreimage.mp hc
  have hcFun : c ∈ (ω : V) ^ (ω : V) := by rwa [← space_baireSpace]
  have hcx := range_subset_of_mem_function hF _ (value_mem_range hF hcFun)
  have hO' : O ∈ basisTopology (metricBasis d X) X := by
    simpa only [topology_metricTopologicalSpace, metricTopology] using hO
  obtain ⟨_, hLocal⟩ := mem_basisTopology_iff.mp hO'
  obtain ⟨B, hB, hcB, hBO⟩ := hLocal _ hcO
  obtain ⟨_, a, ha, R, hR, rfl⟩ := mem_sep_iff.mp hB
  obtain ⟨_, hac⟩ := mem_metricBall_iff.mp hcB
  let R' : RealSet V := ⟨R, hR.2.1⟩
  let δ : RealSet V := R' - hd.dist ha hcx
  have hδ : (0 : RealSet V) < δ := sub_pos.mpr hac
  obtain ⟨n, hn, hDiam⟩ := hSmall δ.val hδ
  refine ⟨bairePrefixNeighborhood c n, bairePrefixNeighborhood_open hcFun hn,
    mem_bairePrefixNeighborhood.mpr ⟨hcFun, fun _ _ ↦ rfl⟩, fun b hb ↦ ?_⟩
  obtain ⟨hbFun, hPrefix⟩ := mem_bairePrefixNeighborhood.mp hb
  have hbx := range_subset_of_mem_function hF _ (value_mem_range hF hbFun)
  refine mem_filterPreimage.mpr ⟨by simpa only [space_baireSpace] using hbFun, ?_⟩
  apply hBO
  apply hd.metricBall_subset_of_radius_le_sub ha hcx R'.mem δ.mem (le_refl δ)
  refine mem_metricBall_iff.mpr ⟨hbx, (hDiam c hcFun) _ (hPoints c hcFun n hn) _ ?_⟩
  rw [← baireSchemeNode_eq_of_prefix f U hn hPrefix]
  exact hPoints b hbFun n hn

/-- Separation assembles all branch limits into a single continuous function. -/
theorem exists_baireSchemeLimitMap {d X A H f U ε D g : V}
    (hd : IsCompleteMetricOn d X) (hA : IsClosed (metricTopologicalSpace d X) A)
    (hU : U ∈ H) (hH : ∀ W ∈ H, W ⊆ X ∧ IsNonempty (W ∩ A))
    (hD : D ⊆ X) (hg : g ∈ D ^ H) (hSelect : ∀ W ∈ H, g ‘ W ∈ W)
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ H, ∀ k ∈ (ω : V),
      f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ ∈ H ∧
      closure (metricTopologicalSpace d X) (f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ) ⊆ W ∧
      HasSmallMetricDiameter d (ε ‘ n)
        (closure (metricTopologicalSpace d X) (f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ)))
    (hScale : ∀ δ : V, realLT realZero δ → ∃ n ∈ (ω : V), realLT (ε ‘ n) δ) :
    ∃ F, IsContinuousMap F (baireSpace : V) (metricTopologicalSpace d X) ∧
      (∀ c ∈ (ω : V) ^ (ω : V), F ‘ c ∈ A) ∧
      ∀ c ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V),
        F ‘ c ∈ closure (metricTopologicalSpace d X) (baireSchemeNode f U c n) := by
  have : ℒₛₑₜ-function₂[V] (baireSchemeNode f U) := baireSchemeNode_definable f U
  let R : V → V → Prop := fun c x ↦ x ∈ A ∧ ∀ n ∈ (ω : V),
    x ∈ closure (metricTopologicalSpace d X) (baireSchemeNode f U c n)
  have : ℒₛₑₜ-relation[V] R := by unfold R; zdef
  have hUnique : ∀ c ∈ (ω : V) ^ (ω : V), ∃! x, R c x :=
    fun c hc ↦ existsUnique_baireSchemePoint hd hA hU hc hH hD hg hSelect hf hScale
  let F : V := sep (((ω : V) ^ (ω : V)) ×ˢ X) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p))
    (Language.DefinableRel.comp (P := R) (by zdef) (by zdef))
  have hPair (c x : V) : ⟨c, x⟩ₖ ∈ F ↔ c ∈ (ω : V) ^ (ω : V) ∧ x ∈ X ∧ R c x := by
    simp only [F, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, and_assoc]
  have hFun : F ∈ X ^ ((ω : V) ^ (ω : V)) := mem_function.intro sep_subset fun c hc ↦ by
    obtain ⟨x, hx, huniq⟩ := hUnique c hc
    have hxX : x ∈ X := by simpa only [space_metricTopologicalSpace] using hA.1 x hx.1
    exact ⟨x, (hPair c x).mpr ⟨hc, hxX, hx⟩, fun y hy ↦ huniq y ((hPair c y).mp hy).2.2⟩
  have hValues : ∀ c ∈ (ω : V) ^ (ω : V), R c (F ‘ c) := fun c hc ↦ by
    obtain ⟨x, _, hcx⟩ := exists_of_mem_function hFun c hc
    rw [value_eq_of_kpair_mem hFun hcx]
    exact ((hPair c x).mp hcx).2.2
  refine ⟨F, baireScheme_limitMap_continuous hd.1 hFun (fun c hc ↦ (hValues c hc).2) ?_,
    fun c hc ↦ (hValues c hc).1, fun c hc ↦ (hValues c hc).2⟩
  intro δ hδ
  obtain ⟨n, hn, hlt⟩ := hScale δ hδ
  refine ⟨succ n, ω_succ_closed hn, fun c hc ↦ ?_⟩
  have hNode := baireSchemeNode_mem hU hc (fun n hn W hW k hk ↦ (hf n hn W hW k hk).1) hn
  have h := (hf n hn _ hNode _
    (range_subset_of_mem_function hc _ (value_mem_range hc hn))).2.2
  rw [baireSchemeNode_succ f U c hn]
  exact fun x hx y hy ↦ realLT_trans (h x hx y hy) hlt

/-- Covering children give a branch through any point of the root, choice-free. -/
theorem exists_baireSchemeBranch_through {f U H x : V} (hU : U ∈ H) (hxU : x ∈ U)
    (hMem : ∀ n ∈ (ω : V), ∀ W ∈ H, ∀ k ∈ (ω : V), f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ ∈ H)
    (hCover : ∀ n ∈ (ω : V), ∀ W ∈ H, x ∈ W → ∃ k ∈ (ω : V), x ∈ f ‘ ⟨⟨n, W⟩ₖ, k⟩ₖ) :
    ∃ c ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V), x ∈ baireSchemeNode f U c n := by
  let Hx := sep H (fun W ↦ x ∈ W) (by zdef)
  have hUx : U ∈ Hx := mem_sep_iff.mpr ⟨hU, hxU⟩
  obtain ⟨r, hr, hDigits⟩ := exists_leastCodeSelector
    (I := (ω : V) ×ˢ Hx) (identity_mem_function (ω : V)) (identity_injective (ω : V))
    (R := fun p k ↦ x ∈ f ‘ ⟨p, k⟩ₖ) (by zdef) fun p hp ↦ by
      obtain ⟨n, hn, W, hW, rfl⟩ := mem_prod_iff.mp hp
      obtain ⟨hWH, hxW⟩ := mem_sep_iff.mp hW
      exact hCover n hn W hWH hxW
  have hNext : ∀ p ∈ (ω : V) ×ˢ Hx, f ‘ ⟨p, r ‘ p⟩ₖ ∈ Hx := fun p hp ↦ by
    obtain ⟨n, hn, W, hW, rfl⟩ := mem_prod_iff.mp hp
    have hp' := kpair_mem_iff.mpr ⟨hn, hW⟩
    exact mem_sep_iff.mpr ⟨hMem n hn W (mem_sep_iff.mp hW).1 _
      (range_subset_of_mem_function hr _ (value_mem_range hr hp')), hDigits _ hp'⟩
  have hjDef : ℒₛₑₜ-function₁[V] (fun p ↦ f ‘ ⟨p, r ‘ p⟩ₖ) := by zdef
  let j := graphOfDefinable ((ω : V) ×ˢ Hx) Hx (fun p ↦ f ‘ ⟨p, r ‘ p⟩ₖ) hjDef
  have hj : j ∈ Hx ^ ((ω : V) ×ˢ Hx) := graphOfDefinable_mem_function hjDef hNext
  have hjVal : ∀ n ∈ (ω : V), ∀ W ∈ Hx, j ‘ ⟨n, W⟩ₖ = f ‘ ⟨⟨n, W⟩ₖ, r ‘ ⟨n, W⟩ₖ⟩ₖ :=
    fun n hn W hW ↦ value_graphOfDefinable hjDef hNext (kpair_mem_iff.mpr ⟨hn, hW⟩)
  obtain ⟨b, hb, hb0, hbStep⟩ := exists_indexedIteration hUx fun n hn W hW ↦
    range_subset_of_mem_function hj _ (value_mem_range hj (kpair_mem_iff.mpr ⟨hn, hW⟩))
  have hbMem : ∀ n ∈ (ω : V), b ‘ n ∈ Hx := fun n hn ↦
    range_subset_of_mem_function hb _ (value_mem_range hb hn)
  have hcDef : ℒₛₑₜ-function₁[V] (fun n ↦ r ‘ ⟨n, b ‘ n⟩ₖ) := by zdef
  have hcMap : ∀ n ∈ (ω : V), r ‘ ⟨n, b ‘ n⟩ₖ ∈ (ω : V) := fun n hn ↦
    range_subset_of_mem_function hr _ (value_mem_range hr (kpair_mem_iff.mpr ⟨hn, hbMem n hn⟩))
  let c := graphOfDefinable (ω : V) (ω : V) (fun n ↦ r ‘ ⟨n, b ‘ n⟩ₖ) hcDef
  have hc : c ∈ (ω : V) ^ (ω : V) := graphOfDefinable_mem_function hcDef hcMap
  have hcVal : ∀ n ∈ (ω : V), c ‘ n = r ‘ ⟨n, b ‘ n⟩ₖ :=
    fun n hn ↦ value_graphOfDefinable hcDef hcMap hn
  have hEq : ∀ n ∈ (ω : V), baireSchemeNode f U c n = b ‘ n := by
    have : ℒₛₑₜ-function₂[V] (baireSchemeNode f U) := baireSchemeNode_definable f U
    let P : V → Prop := fun n ↦ baireSchemeNode f U c n = b ‘ n
    have hP : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
    apply naturalNumber_induction (P := P) hP
    · simpa [P] using hb0.symm
    · intro n hn ih
      change baireSchemeNode f U c (succ n) = b ‘ (succ n)
      rw [baireSchemeNode_succ f U c hn, ih, hcVal n hn, hbStep n hn,
        hjVal n hn _ (hbMem n hn)]
  exact ⟨c, hc, fun n hn ↦ by rw [hEq n hn]; exact (mem_sep_iff.mp (hbMem n hn)).2⟩

/-- Countably many small basis neighborhoods cover each active open set, with closures inside the
parent. -/
theorem exists_metricBaireCoverSelector {d X A B e ε : V}
    (hd : IsMetricOn d X) (hB : IsBasisFor (metricTopologicalSpace d X) B)
    (he : e ∈ (ω : V) ^ B) (hei : Injective e)
    (hε : ∀ n ∈ (ω : V), realLT realZero (ε ‘ n)) :
    ∃ f, (∀ n ∈ (ω : V),
      ∀ U ∈ perfectActiveBasis A (Topology.topology (metricTopologicalSpace d X)),
      ∀ k ∈ (ω : V),
        f ‘ ⟨⟨n, U⟩ₖ, k⟩ₖ ∈ perfectActiveBasis A (Topology.topology (metricTopologicalSpace d X)) ∧
        closure (metricTopologicalSpace d X) (f ‘ ⟨⟨n, U⟩ₖ, k⟩ₖ) ⊆ U ∧
        HasSmallMetricDiameter d (ε ‘ n)
          (closure (metricTopologicalSpace d X) (f ‘ ⟨⟨n, U⟩ₖ, k⟩ₖ))) ∧
      ∀ n ∈ (ω : V),
      ∀ U ∈ perfectActiveBasis A (Topology.topology (metricTopologicalSpace d X)),
      ∀ x ∈ U ∩ A, ∃ k ∈ (ω : V), x ∈ f ‘ ⟨⟨n, U⟩ₖ, k⟩ₖ := by
  let T := metricTopologicalSpace d X
  let H := perfectActiveBasis A (Topology.topology T)
  let R : V → V → Prop := fun p W ↦ IsNonempty (W ∩ A) ∧
    closure T W ⊆ kpair.π₂ p ∧ HasSmallMetricDiameter d (ε ‘ (kpair.π₁ p)) (closure T W)
  have hR : ℒₛₑₜ-relation[V] R := by unfold R T; zdef
  have hTotal : ∀ p ∈ (ω : V) ×ˢ H, ∃ W ∈ B, R p W := fun p hp ↦ by
    obtain ⟨n, hn, U, hU, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨hUopen, x, hx⟩ := mem_perfectActiveBasis.mp hU
    obtain ⟨W, hWB, hxW, hSub, hSmall⟩ :=
      hd.exists_basis_refinement_closure_small hB hUopen (mem_inter_iff.mp hx).1 (hε n hn)
    refine ⟨W, hWB, ?_⟩
    simpa only [R, kpair.π₁_kpair, kpair.π₂_kpair] using
      (show IsNonempty (W ∩ A) ∧ closure T W ⊆ U ∧ HasSmallMetricDiameter d (ε ‘ n) (closure T W)
        from ⟨⟨x, mem_inter_iff.mpr ⟨hxW, (mem_inter_iff.mp hx).2⟩⟩, hSub, hSmall⟩)
  obtain ⟨f, hf, hGood, hEnum⟩ := exists_countableCoverSelector he hei hR hTotal
  refine ⟨f, fun n hn U hU k hk ↦ ?_, fun n hn U hU x hx ↦ ?_⟩
  · have hp := kpair_mem_iff.mpr ⟨hn, hU⟩
    have h := hGood _ hp k hk
    have hWB := range_subset_of_mem_function hf _ (value_mem_range hf (kpair_mem_iff.mpr ⟨hp, hk⟩))
    have h' : IsNonempty ((f ‘ ⟨⟨n, U⟩ₖ, k⟩ₖ) ∩ A) ∧
        closure T (f ‘ ⟨⟨n, U⟩ₖ, k⟩ₖ) ⊆ U ∧
        HasSmallMetricDiameter d (ε ‘ n) (closure T (f ‘ ⟨⟨n, U⟩ₖ, k⟩ₖ)) := by
      simpa only [R, kpair.π₁_kpair, kpair.π₂_kpair] using h
    exact ⟨mem_perfectActiveBasis.mpr ⟨hB.mem_topology hWB, h'.1⟩, h'.2⟩
  · obtain ⟨W, hWB, hxW, hSub, hSmall⟩ := hd.exists_basis_refinement_closure_small
      hB (mem_perfectActiveBasis.mp hU).1 (mem_inter_iff.mp hx).1 (hε n hn)
    have hRW : R ⟨n, U⟩ₖ W := by
      simpa only [R, kpair.π₁_kpair, kpair.π₂_kpair] using
        (show IsNonempty (W ∩ A) ∧ closure T W ⊆ U ∧ HasSmallMetricDiameter d (ε ‘ n) (closure T W)
          from ⟨⟨x, mem_inter_iff.mpr ⟨hxW, (mem_inter_iff.mp hx).2⟩⟩, hSub, hSmall⟩)
    obtain ⟨k, hk, hEq⟩ := hEnum _ (kpair_mem_iff.mpr ⟨hn, hU⟩) W hWB hRW
    exact ⟨k, hk, by simpa only [hEq] using hxW⟩

/-- Every nonempty closed subset of a Polish metric space is a continuous Baire image, in `ZF`. -/
theorem IsPolishMetricOn.exists_continuous_baireMap_closed {d X A : V}
    (hd : IsPolishMetricOn d X) (hA : IsClosed (metricTopologicalSpace d X) A)
    (hNe : IsNonempty A) :
    ∃ F, IsContinuousMap F (baireSpace : V) (metricTopologicalSpace d X) ∧ range F = A := by
  let T := metricTopologicalSpace d X
  let H := perfectActiveBasis A (Topology.topology T)
  have hT := hd.1.1.metricTopologicalSpace_isTopologicalSpace
  obtain ⟨B, ⟨e, he, hei⟩, hB⟩ := hd.1.1.secondCountable_of_separable hd.2
  obtain ⟨D, ⟨k, hk, hki⟩, hDense⟩ := hd.2
  have hH : ∀ W ∈ H, W ⊆ X ∧ IsNonempty (W ∩ A) := fun W hW ↦ by
    obtain ⟨hWopen, hMeet⟩ := mem_perfectActiveBasis.mp hW
    exact ⟨by simpa only [space_metricTopologicalSpace] using hT.member_subset_space hWopen, hMeet⟩
  have hU : X ∈ H := by
    refine mem_perfectActiveBasis.mpr ⟨by simpa only [space_metricTopologicalSpace] using
      hT.space_mem_topology, ?_⟩
    obtain ⟨a, ha⟩ := hNe
    exact ⟨a, mem_inter_iff.mpr ⟨by simpa only [space_metricTopologicalSpace] using hA.1 a ha, ha⟩⟩
  obtain ⟨g, hg, hSelect⟩ := exists_densePointSelector hT hDense hk hki (H := H) fun W hW ↦ by
    obtain ⟨hWopen, x, hx⟩ := mem_perfectActiveBasis.mp hW
    exact ⟨hWopen, x, (mem_inter_iff.mp hx).1⟩
  obtain ⟨ε, hPositive, hScale⟩ := exists_positive_shrinking_scale (V := V)
  obtain ⟨f, hf, hCover⟩ := exists_metricBaireCoverSelector (A := A) hd.1.1 hB he hei hPositive
  have hD : D ⊆ X := by simpa only [space_metricTopologicalSpace] using hDense.1
  obtain ⟨F, hF, hFA, hPoints⟩ :=
    exists_baireSchemeLimitMap hd.1 hA hU hH hD hg hSelect hf hScale
  have hFun : F ∈ X ^ ((ω : V) ^ (ω : V)) := by
    simpa only [space_baireSpace, space_metricTopologicalSpace] using hF.1
  refine ⟨F, hF, subset_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · obtain ⟨c, hcx⟩ := mem_range_iff.mp hx
    have hc := (mem_of_mem_functions hFun hcx).1
    simpa only [value_eq_of_kpair_mem hFun hcx] using hFA c hc
  · have hxX : x ∈ X := by simpa only [space_metricTopologicalSpace] using hA.1 x hx
    obtain ⟨c, hc, hThrough⟩ := exists_baireSchemeBranch_through hU hxX
      (fun n hn W hW k hk ↦ (hf n hn W hW k hk).1)
      (fun n hn W hW hxW ↦ hCover n hn W hW x (mem_inter_iff.mpr ⟨hxW, hx⟩))
    have hUnique := existsUnique_baireSchemePoint hd.1 hA hU hc hH hD hg hSelect hf hScale
    have hxC : ∀ n ∈ (ω : V), x ∈ closure T (baireSchemeNode f X c n) := fun n hn ↦
      subset_closure hT (by simpa only [space_metricTopologicalSpace] using
        (hH _ (baireSchemeNode_mem hU hc (fun m hm W hW k hk ↦ (hf m hm W hW k hk).1) hn)).1)
        x (hThrough n hn)
    have hEq : F ‘ c = x := hUnique.unique ⟨hFA c hc, hPoints c hc⟩ ⟨hx, hxC⟩
    rw [← hEq]
    exact value_mem_range hFun hc

/-- Every nonempty Polish metric space is a continuous surjective image of Baire space, in `ZF`. -/
theorem IsPolishMetricOn.exists_continuous_baire_surjection {d X : V}
    (hd : IsPolishMetricOn d X) (hNe : IsNonempty X) :
    ∃ F, IsContinuousMap F (baireSpace : V) (metricTopologicalSpace d X) ∧ range F = X := by
  have hT := hd.1.1.metricTopologicalSpace_isTopologicalSpace
  apply hd.exists_continuous_baireMap_closed (A := X) ?_ hNe
  refine ⟨by simp only [space_metricTopologicalSpace, subset_refl], ?_⟩
  have heq : X \ X = (∅ : V) := by ext x; simp [mem_sdiff_iff]
  simpa only [space_metricTopologicalSpace, heq] using hT.empty_mem_topology

theorem IsPolishMetricSpace.exists_continuous_baire_surjection {M : V}
    (hM : IsPolishMetricSpace M) (hNe : IsNonempty (Metric.space M)) :
    ∃ F, IsContinuousMap F (baireSpace : V) (Metric.topologicalSpace M) ∧
      range F = Metric.space M :=
  IsPolishMetricOn.exists_continuous_baire_surjection hM hNe

theorem IsPolishMetricSpace.exists_continuous_baireMap_closed {M A : V}
    (hM : IsPolishMetricSpace M) (hA : IsClosed (Metric.topologicalSpace M) A)
    (hNe : IsNonempty A) :
    ∃ F, IsContinuousMap F (baireSpace : V) (Metric.topologicalSpace M) ∧ range F = A :=
  IsPolishMetricOn.exists_continuous_baireMap_closed hM hA hNe

end FFL.FirstOrder.SetTheory
