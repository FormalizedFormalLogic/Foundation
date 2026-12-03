module

public import Foundation.FirstOrder.LK.Completeness
public import Foundation.FirstOrder.SetTheory.Constructible.ElementaryCollapse
public import Foundation.FirstOrder.SetTheory.Constructible.GodelOperations
public import Foundation.FirstOrder.SetTheory.Constructible.Hierarchy
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelClosure
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelEval
public import Foundation.FirstOrder.SetTheory.Constructible.LevyRecursion
public import Foundation.FirstOrder.SetTheory.Constructible.OrderBasics
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Model.Transitive
public import Foundation.FirstOrder.SetTheory.Tree.Cut

/-!
# Constructible Self-Model, Choice, and Condensation Lemma

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### ConstructibleSelfModel -/

namespace FFL.FirstOrder.SetTheory
section

universe v
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

section TransitiveZFModels
variable {U : Set V} [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The ordinal-guarded constructible hierarchy graph is absolute between
a ZF model and a transitive induced ZF submodel. The model hypotheses are
essential: no arbitrary limit constructible stage is treated as a ZF model. -/
theorem constructibleHierarchy_graph_absolute
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 2 → U) :
    (IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1)) ↔
      (IsOrdinal (e 1).val ∧ (e 0).val = constructibleHierarchy (e 1).val) := by
  have hAbs := constructibleHierarchyFormula_deltaOne.1.delta_one_absolute hU
    constructibleHierarchyFormula_deltaOne.2 e (Empty.elim : Empty → U)
  exact (eval_constructibleHierarchyFormula e Empty.elim).symm.trans
    (hAbs.trans (eval_constructibleHierarchyFormula _ _))

/-- At every ordinal of the transitive ZF submodel, its native L stage
has exactly the ambient stage as its underlying set. -/
theorem constructibleHierarchy_values_agree
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (α : U) (hα : IsOrdinal α.val) :
    (constructibleHierarchy α).val = constructibleHierarchy α.val := by
  have hαSmall : IsOrdinal α := (isOrdinal_subtype_iff hU α).mpr hα
  exact ((constructibleHierarchy_graph_absolute hU ![constructibleHierarchy α, α]).mp
    ⟨hαSmall, rfl⟩).2

/-- Stage membership agrees as well, provided the common index is an
ordinal. Off-ordinal defaults are deliberately not compared. -/
theorem constructibleStageMembership_absolute
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x α : U) (hα : IsOrdinal α.val) :
    x ∈ constructibleHierarchy α ↔ x.val ∈ constructibleHierarchy α.val := by
  change x.val ∈ (constructibleHierarchy α).val ↔ _
  rw [constructibleHierarchy_values_agree hU α hα]

end TransitiveZFModels

/-- The fixed set-language sentence V=L. Its constituent unbounded
constructibility predicate is Sigma-one, not asserted Delta-one. -/
def axiomOfConstructibility : Sentence ℒₛₑₜ := ∀¹ isConstructibleFormula

theorem eval_axiomOfConstructibility :
    (V↓[ℒₛₑₜ] ⊧ axiomOfConstructibility) ↔ ∀ x : V, IsConstructible x := by
  simp only [models_iff, axiomOfConstructibility, Semiformula.eval_all,
    eval_isConstructibleFormula, Matrix.cons_val_zero]

section ConstructibleModel
attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- Global L computes the same hierarchy at each of its ordinals. This
uses the already proved ZF class model, not a local-stage reflection claim. -/
theorem constructibleHierarchy_in_constructible (α : Constructible V)
    (hα : IsOrdinal α.val) :
    (constructibleHierarchy α).val = constructibleHierarchy α.val := by
  let : Nonempty (constructibleClass (V := V)) := constructibleNonempty
  let : (constructibleClass (V := V))↓[ℒₛₑₜ] ⊧* 𝗭 := constructible_modelsZermelo
  let : (constructibleClass (V := V))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructible_modelsZF
  exact constructibleHierarchy_values_agree (U := constructibleClass (V := V))
    constructibleClass_isTransitive α hα

/-- Every member of the ambient constructible class is constructible
also according to that class's own native hierarchy. No choice is used. -/
theorem constructible_isInternallyConstructible (x : Constructible V) :
    IsConstructible x := by
  obtain ⟨α, hα, hx⟩ := x.property
  let αL : Constructible V := ⟨α, isConstructible_of_isOrdinal hα⟩
  refine ⟨αL, (isOrdinal_subtype_iff (U := constructibleClass)
    (fun a ha b hb ↦ constructibleClass_isTransitive a ha b hb) αL).mpr hα, ?_⟩
  change x.val ∈ (constructibleHierarchy αL).val
  rw [constructibleHierarchy_in_constructible αL hα]
  exact hx

/-- The induced global constructible model satisfies the actual fixed
sentence V=L, in addition to the previously established ZF axioms. -/
theorem constructible_modelsAxiomOfConstructibility :
    (Constructible V)↓[ℒₛₑₜ] ⊧ axiomOfConstructibility :=
  eval_axiomOfConstructibility.mpr constructible_isInternallyConstructible

/-- Equivalent fixed-formula relativization of L's V=L theorem. -/
theorem constructible_evalInClass_axiomOfConstructibility :
    evalInClass (IsConstructible (V := V)) ![] axiomOfConstructibility :=
  (constructible_modelsSentence_iff axiomOfConstructibility).mp
    constructible_modelsAxiomOfConstructibility

end ConstructibleModel
end
end FFL.FirstOrder.SetTheory

/-! ### GodelLocalClosure -/

namespace FFL.FirstOrder.SetTheory
section

/-- One fixed primitive-closure sentence. Its matrix is genuinely bounded. -/
def godelBinaryClosureSentence (i : Fin 5) : Sentence ℒₛₑₜ :=
  ∀¹ (∀¹ (∃¹ (boundedGodelBinaryGraph i #0 #2 #1)))

def godelUnaryClosureSentence (i : Fin 5) : Sentence ℒₛₑₜ :=
  ∀¹ (∃¹ (boundedGodelUnaryGraph i #0 #1))

/-- A finite fixed sentence expressing empty-set existence and closure
under the ten rudimentary primitives. This is not a local ZF assertion. -/
def godelLocalClosureSentence : Sentence ℒₛₑₜ :=
  (∃¹ boundedIsEmpty) ⋏
    (Matrix.conj godelBinaryClosureSentence ⋏ Matrix.conj godelUnaryClosureSentence)

variable {V : Type*} [SetStructure V]

private theorem evalInSet_closureConj {ξ : Type*} {n k : ℕ} (M : V) (e : Fin n → V) (ε : ξ → V)
    (p : Fin k → Semiformula ℒₛₑₜ ξ n) :
    evalInSet M e ε (Matrix.conj p) ↔ ∀ i, evalInSet M e ε (p i) := by
  induction k with
  | zero => simp [Matrix.conj, evalInSet_verum_iff]
  | succ k ih =>
    simp only [Matrix.conj, evalInSet_and_iff, ih, Fin.forall_fin_succ, Matrix.vecTail,
      Function.comp_def]

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem binaryGraph_local {M x y z : V} (hM : IsTransitive M)
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) (i : Fin 5) :
    evalInSet M ![z, y, x] Empty.elim (boundedGodelBinaryGraph i #0 #2 #1) ↔
      z = godelBinaryOperation i x y := by
  have hBound := (boundedGodelBinaryGraph_membershipBounded i
    (#0 : Semiterm ℒₛₑₜ Empty 3) #2 #1).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) ![z, y, x] Empty.elim
      (Fin.cases hz (Fin.cases hy (Fin.cases hx (fun j ↦ Fin.elim0 j))))
      (fun j ↦ nomatch j)
  exact hBound.trans (eval_boundedGodelBinaryGraph i #0 #2 #1 ![z, y, x] Empty.elim)

private theorem unaryGraph_local {M x z : V} (hM : IsTransitive M)
    (hx : x ∈ M) (hz : z ∈ M) (i : Fin 5) :
    evalInSet M ![z, x] Empty.elim (boundedGodelUnaryGraph i #0 #1) ↔
      z = godelUnaryOperation i x := by
  have hBound := (boundedGodelUnaryGraph_membershipBounded i
    (#0 : Semiterm ℒₛₑₜ Empty 2) #1).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) ![z, x] Empty.elim
      (Fin.cases hz (Fin.cases hx (fun j ↦ Fin.elim0 j))) (fun j ↦ nomatch j)
  exact hBound.trans (eval_boundedGodelUnaryGraph i #0 #1 ![z, x] Empty.elim)

/-- For a transitive carrier, the fixed binary sentence means actual
ambient closure. Only the ambient Zermelo axioms are used. -/
theorem evalInSet_godelBinaryClosureSentence {M : V} (hM : IsTransitive M) (i : Fin 5) :
    setModelsSentence M (godelBinaryClosureSentence i) ↔
      ∀ x ∈ M, ∀ y ∈ M, godelBinaryOperation i x y ∈ M := by
  have hRaw : setModelsSentence M (godelBinaryClosureSentence i) ↔
      ∀ x ∈ M, ∀ y ∈ M, ∃ z ∈ M,
        evalInSet M ![z, y, x] Empty.elim (boundedGodelBinaryGraph i #0 #2 #1) := by
    simp only [setModelsSentence, godelBinaryClosureSentence, evalInSet_all_iff, evalInSet_exs_iff]
  rw [hRaw]
  constructor
  · intro h x hx y hy
    obtain ⟨z, hz, hGraph⟩ := h x hx y hy
    exact (binaryGraph_local hM hx hy hz i).mp hGraph ▸ hz
  · intro h x hx y hy
    have hz := h x hx y hy
    exact ⟨_, hz, (binaryGraph_local hM hx hy hz i).mpr rfl⟩

theorem evalInSet_godelUnaryClosureSentence {M : V} (hM : IsTransitive M) (i : Fin 5) :
    setModelsSentence M (godelUnaryClosureSentence i) ↔
      ∀ x ∈ M, godelUnaryOperation i x ∈ M := by
  have hRaw : setModelsSentence M (godelUnaryClosureSentence i) ↔
      ∀ x ∈ M, ∃ z ∈ M,
        evalInSet M ![z, x] Empty.elim (boundedGodelUnaryGraph i #0 #1) := by
    simp only [setModelsSentence, godelUnaryClosureSentence, evalInSet_all_iff, evalInSet_exs_iff]
  rw [hRaw]
  constructor
  · intro h x hx
    obtain ⟨z, hz, hGraph⟩ := h x hx
    exact (unaryGraph_local hM hx hz i).mp hGraph ▸ hz
  · intro h x hx
    have hz := h x hx
    exact ⟨_, hz, (unaryGraph_local hM hx hz i).mpr rfl⟩

/-- Exact local meaning of the finite rudimentary-closure sentence.
The transitive carrier need not itself satisfy any axioms of set theory. -/
theorem evalInSet_godelLocalClosureSentence {M : V} (hM : IsTransitive M) :
    setModelsSentence M godelLocalClosureSentence ↔
      (∅ : V) ∈ M ∧ IsClosedUnderGodelOperations (fun x ↦ x ∈ M) := by
  have hEmpty : evalInSet M ![] Empty.elim (∃¹ boundedIsEmpty) ↔ (∅ : V) ∈ M := by
    rw [evalInSet_exs_iff]
    constructor
    · rintro ⟨z, hz, hGraph⟩
      have hAbs := boundedIsEmpty_membershipBounded.evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) ![z] Empty.elim
        (Fin.cases hz (fun j ↦ Fin.elim0 j)) (fun j ↦ nomatch j)
      have he : z = (∅ : V) := isEmpty_iff_eq_empty.mp
        ((eval_boundedIsEmpty_iff ![z]).mp (hAbs.mp hGraph))
      exact he ▸ hz
    · intro hEmpty
      refine ⟨∅, hEmpty, ?_⟩
      apply boundedIsEmpty_membershipBounded.evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) ![∅] Empty.elim
        (Fin.cases hEmpty (fun j ↦ Fin.elim0 j)) (fun j ↦ nomatch j) |>.mpr
      exact (eval_boundedIsEmpty_iff ![∅]).mpr (isEmpty_iff_eq_empty.mpr rfl)
  have hRaw : setModelsSentence M godelLocalClosureSentence ↔
      (∅ : V) ∈ M ∧
        (∀ i : Fin 5, ∀ x ∈ M, ∀ y ∈ M, godelBinaryOperation i x y ∈ M) ∧
        (∀ i : Fin 5, ∀ x ∈ M, godelUnaryOperation i x ∈ M) := by
    simp only [setModelsSentence, godelLocalClosureSentence, evalInSet_and_iff,
      evalInSet_closureConj, hEmpty]
    exact and_congr Iff.rfl (and_congr
      (forall_congr' (evalInSet_godelBinaryClosureSentence hM))
      (forall_congr' (evalInSet_godelUnaryClosureSentence hM)))
  rw [hRaw]
  constructor
  · rintro ⟨he, hb, hu⟩
    have hBinary (i : Fin 5) {x y : V} (hx : x ∈ M) (hy : y ∈ M) := hb i x hx y hy
    have hUnary (i : Fin 5) {x : V} (hx : x ∈ M) := hu i x hx
    exact ⟨he, ⟨hBinary 0, hBinary 1, hBinary 2, hBinary 3, hBinary 4,
      hUnary 0, hUnary 1, hUnary 2, hUnary 3, hUnary 4⟩⟩
  · rintro ⟨he, hClosed⟩
    exact ⟨he, fun i _ hx _ hy ↦ hClosed.binaryOperation i hx hy,
      fun i _ hx ↦ hClosed.unaryOperation i hx⟩


/-- Finite fixed-formula transport gives rudimentary closure of an
elementary collapse without asserting that either carrier models ZF. -/
theorem IsInternalSetElementarySubset.collapse_godelClosed {X A : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A)
    (hEmpty : (∅ : V) ∈ A) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ A)) :
    (∅ : V) ∈ setMembershipCollapse X ∧
      IsClosedUnderGodelOperations (fun x ↦ x ∈ setMembershipCollapse X) :=
  (evalInSet_godelLocalClosureSentence (setMembershipCollapse_isTransitive X)).mp
    ((hX.collapse_setModelsSentence_iff hA godelLocalClosureSentence).mp
      ((evalInSet_godelLocalClosureSentence hA).mpr ⟨hEmpty, hClosed⟩))

theorem setModels_godelLocalClosureSentence_constructibleHierarchy_limit {δ : V}
    (hδ : IsLimitOrdinal δ) :
    setModelsSentence (constructibleHierarchy δ) godelLocalClosureSentence := by
  apply (evalInSet_godelLocalClosureSentence (constructibleHierarchy_isTransitive hδ.1)).mpr
  refine ⟨?_, constructibleHierarchy_limit_godelClosed hδ⟩
  have hZero : (0 : V) ∈ δ := hδ.omega_subset 0 zero_mem_ω
  simpa only [zero_def] using
    (ordinal_mem_constructibleHierarchy_iff hδ.1 IsOrdinal.zero).mpr hZero

theorem IsInternalSetElementarySubset.collapse_godelClosed_of_constructibleHierarchy_limit
    {X δ : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) :
    (∅ : V) ∈ setMembershipCollapse X ∧
      IsClosedUnderGodelOperations (fun x ↦ x ∈ setMembershipCollapse X) :=
  (evalInSet_godelLocalClosureSentence (setMembershipCollapse_isTransitive X)).mp
    ((hX.collapse_setModelsSentence_iff (constructibleHierarchy_isTransitive hδ.1)
      godelLocalClosureSentence).mp
      (setModels_godelLocalClosureSentence_constructibleHierarchy_limit hδ))

theorem IsInternalSetElementarySubset.collapse_hf_subset {X A : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A)
    (hEmpty : (∅ : V) ∈ A) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ A)) :
    cumulativeHierarchy (ω : V) ⊆ setMembershipCollapse X := by
  obtain ⟨he, hc⟩ := hX.collapse_godelClosed hA hEmpty hClosed
  exact hc.hf_subset he

theorem IsInternalSetElementarySubset.collapse_finite_subset_mem {X A s : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A)
    (hEmpty : (∅ : V) ∈ A) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ A))
    (hs : IsFinite s) (hSub : s ⊆ setMembershipCollapse X) : s ∈ setMembershipCollapse X := by
  obtain ⟨he, hc⟩ := hX.collapse_godelClosed hA hEmpty hClosed
  exact hc.finite_subset_mem he hs hSub

theorem IsInternalSetElementarySubset.collapse_hf_subset_of_constructibleHierarchy_limit
    {X δ : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) : cumulativeHierarchy (ω : V) ⊆ setMembershipCollapse X := by
  obtain ⟨he, hc⟩ := hX.collapse_godelClosed_of_constructibleHierarchy_limit hδ
  exact hc.hf_subset he

theorem IsInternalSetElementarySubset.collapse_finite_subset_mem_of_constructibleHierarchy_limit
    {X δ s : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) (hs : IsFinite s) (hSub : s ⊆ setMembershipCollapse X) :
    s ∈ setMembershipCollapse X := by
  obtain ⟨he, hc⟩ := hX.collapse_godelClosed_of_constructibleHierarchy_limit hδ
  exact hc.finite_subset_mem he hs hSub

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleChoice -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An ambient well-order remains a well-order in a transitive induced
Zermelo submodel containing its relation and carrier. Only downward
well-foundedness is claimed; the converse is false in general. -/
theorem isWellOrderOn_transitiveSubtype_of_ambient {U : Set V}
    [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (R X : U) (hR : IsWellOrderOn R.val X.val) : IsWellOrderOn R X := by
  have hp (x y : U) : (⟨x, y⟩ₖ : U) ∈ R ↔
      (⟨x.val, y.val⟩ₖ : V) ∈ R.val := by
    change (⟨x, y⟩ₖ : U).val ∈ R.val ↔ _
    rw [transitiveSubtype_kpair_val hU]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hpR
    change p.val ∈ (X ×ˢ X : U).val
    rw [transitiveSubtype_prod_val hU]
    exact hR.1.subset_prod p.val hpR
  · intro x hx hxx
    exact hR.1.irrefl hx ((hp x x).mp hxx)
  · intro x hx y hy z hz hxy hyz
    exact (hp x z).mpr (hR.1.trans hx hy hz ((hp x y).mp hxy) ((hp y z).mp hyz))
  · intro x hx y hy
    rcases hR.1.trichotomy hx hy with h | h | h
    · exact Or.inl ((hp x y).mpr h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr ((hp y x).mpr h))
  · intro A hAX hn
    have hnVal : IsNonempty A.val := by
      obtain ⟨x, hx⟩ := hn.nonempty
      exact ⟨⟨x.val, hx⟩⟩
    obtain ⟨m, hm, hLeast⟩ := hR.2 A.val ((subset_subtype_iff hU A X).mp hAX) hnVal
    let mU : U := ⟨m, hU A.val A.property m hm⟩
    refine ⟨mU, hm, fun a ha ↦ ?_⟩
    rcases hLeast a.val ha with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr ((hp mU a).mpr h)


attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- A stage-wise well-ordering hypothesis implies well-ordering of all
sets in a universe satisfying V=L. This implication assumes no AC. -/
theorem hasWellOrdering_of_constructibleStages
    (hVL : ∀ X : V, IsConstructible X)
    (hStages : ∀ α : V, IsOrdinal α → IsWellOrderable (constructibleHierarchy α)) :
    HasWellOrdering V := by
  intro X
  obtain ⟨α, hα, hX⟩ := hVL X
  apply (hStages α hα).of_subset
  intro x hx
  exact (constructibleHierarchy_isTransitive hα).transitive X hX x hx

/-- Explicit construction obligation for choice in L: each ambient L
stage has an ambient well-order whose relation itself belongs to L.
This is not assumed to follow merely from ambient well-orderability. -/
def HasConstructibleStageWellOrders (V : Type*) [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : Prop :=
  ∀ α : V, IsOrdinal α → ∃ R : V,
    IsConstructible R ∧ IsWellOrderOn R (constructibleHierarchy α)

theorem constructible_stage_isWellOrderable_of_constructibleStageWellOrders
    (hStages : HasConstructibleStageWellOrders V) (α : Constructible V)
    (hα : IsOrdinal α) :
    IsWellOrderable (constructibleHierarchy α) := by
  let : Nonempty (constructibleClass (V := V)) := constructibleNonempty
  let : (constructibleClass (V := V))↓[ℒₛₑₜ] ⊧* 𝗭 := constructible_modelsZermelo
  let : (constructibleClass (V := V))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructible_modelsZF
  have hαVal : IsOrdinal α.val :=
    (isOrdinal_subtype_iff (U := constructibleClass)
      (fun a ha b hb ↦ constructibleClass_isTransitive a ha b hb) α).mp hα
  obtain ⟨R, hRL, hR⟩ := hStages α.val hαVal
  let RL : Constructible V := ⟨R, hRL⟩
  refine ⟨RL, isWellOrderOn_transitiveSubtype_of_ambient
    (U := constructibleClass (V := V)) constructibleClass_isTransitive
    RL (constructibleHierarchy α) ?_⟩
  change IsWellOrderOn R (constructibleHierarchy α).val
  rwa [constructibleHierarchy_in_constructible α hαVal]

theorem constructible_hasWellOrdering_of_constructibleStageWellOrders
    (hStages : HasConstructibleStageWellOrders V) : HasWellOrdering (Constructible V) := by
  let := constructible_modelsZermelo (V := V)
  let := constructible_modelsZF (V := V)
  exact hasWellOrdering_of_constructibleStages constructible_isInternallyConstructible
    (constructible_stage_isWellOrderable_of_constructibleStageWellOrders hStages)

theorem constructible_hasChoice_of_constructibleStageWellOrders
    (hStages : HasConstructibleStageWellOrders V) : HasChoice (Constructible V) := by
  let := constructible_modelsZermelo (V := V)
  exact (constructible_hasWellOrdering_of_constructibleStageWellOrders hStages).hasChoice

/-- Conditional choice-in-L theorem. The substantive canonical-stage
well-order construction is retained as the explicit hypothesis. -/
theorem constructible_modelsZFC_of_constructibleStageWellOrders
    (hStages : HasConstructibleStageWellOrders V) : (Constructible V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := by
  let := constructible_modelsZermelo (V := V)
  exact Semantics.ModelsSet.union_iff.mpr ⟨constructible_modelsZF,
    models_AC_iff.mpr (constructible_hasChoice_of_constructibleStageWellOrders hStages)⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleLocalDef -/

namespace FFL.FirstOrder.SetTheory
section

/-- A fixed local Def graph, with output-first order (D,A). Generation
is certified by individual native finite computations, not a whole hull. -/
def localDefinablePowerSetFormula : Semisentence ℒₛₑₜ 2 :=
  ∀¹ ((.rel Language.Set.Rel.mem ![#0, #1]) 🡘
    (membershipBall #0 (.rel Language.Set.Rel.mem ![#0, #3]) ⋏
      internalGodelGenerationFormula.subst ![#0, #2]))

/-- The same local graph with its transitive-input domain made explicit.
This guarded variant supports sound composition in recursion checkers. -/
def localTransitiveDefinablePowerSetFormula : Semisentence ℒₛₑₜ 2 :=
  boundedDefCarrier #1 ⋏ localDefinablePowerSetFormula

/-- A total typed local graph: actual Def on transitive inputs, with the
empty-set default otherwise. No whole operation hull is a witness. -/
def localTotalDefinablePowerSetFormula : Semisentence ℒₛₑₜ 2 :=
  localTransitiveDefinablePowerSetFormula ⋎
    (∼ boundedDefCarrier #1 ⋏ membershipBall #0 ⊥)

variable {V : Type*} [SetStructure V]

private theorem localDef_iffConnective {M : V} {n : ℕ}
    (φ ψ : Semisentence ℒₛₑₜ n) (e : Fin n → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (φ 🡘 ψ) ↔
      (evalInSet M e Empty.elim φ ↔ evalInSet M e Empty.elim ψ) := by
  let : SetStructure {x : V // x ∈ M} := submodel {x : V | x ∈ M}
  let eM : Fin n → {x : V // x ∈ M} := fun i ↦ ⟨e i, he i⟩
  have hBridge (θ : Semisentence ℒₛₑₜ n) :
      Semiformula.Eval (M := {x : V // x ∈ M}) eM Empty.elim θ ↔
        evalInSet M e Empty.elim θ := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      evalInSet_iff_subtype M θ eM Empty.elim
  rw [← hBridge φ, ← hBridge ψ, ← hBridge (φ 🡘 ψ)]
  simp only [LogicalConnective.HomClass.map_iff, LogicalConnective.Prop.iff_eq]

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Each generated object lies in an operation-closed carrier containing
the seed. This is an ambient subset argument, not membership of a whole
omega-operation hull in the carrier. -/
theorem IsInternalGodelGenerated.mem_of_godelClosed {M A B : V}
    (hB : IsInternalGodelGenerated A B)
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hA : A ∈ M) (hSub : A ⊆ M) : B ∈ M := by
  apply godelClosure_minimal (X := A ∪ ({A} : V)) (T := M) ?_ hM B hB.mem_godelClosure
  intro x hx
  rcases mem_union_iff.mp hx with hx | hx
  · exact hSub x hx
  · exact (mem_singleton_iff.mp hx) ▸ hA

/-- Exact ambient semantics of the fixed formula on transitive inputs.
No graph totality or assertion on nontransitive inputs is needed. -/
theorem eval_localDefinablePowerSetFormula (w : Fin 2 → V) (ε : Empty → V)
    (hA : IsTransitive (w 1)) :
    Semiformula.Eval (M := V) w ε localDefinablePowerSetFormula ↔
      w 0 = definablePowerSet (w 1) := by
  have hGen (B : V) : Semiformula.Eval (M := V) (B :> w) ε
      (internalGodelGenerationFormula.subst ![#0, #2]) ↔
        IsInternalGodelGenerated (w 1) B := by
    rw [Semiformula.eval_substs]
    exact eval_internalGodelGenerationFormula _ ε
  have hRaw : Semiformula.Eval (M := V) w ε localDefinablePowerSetFormula ↔
      ∀ B : V, B ∈ w 0 ↔ B ⊆ w 1 ∧ IsInternalGodelGenerated (w 1) B := by
    simp only [localDefinablePowerSetFormula, Semiformula.eval_all,
      LogicalConnective.HomClass.map_iff, LogicalConnective.HomClass.map_and, hGen,
      eval_membershipBall, Semiformula.eval_rel₂, Semiterm.val_bvar]
    simp only [LogicalConnective.Prop.iff_eq, LogicalConnective.Prop.and_eq,
      rel_mem_iff, Matrix.cons_val_zero, subset_def]
    rfl
  rw [hRaw]
  constructor
  · intro h
    apply mem_ext
    intro B
    exact (h B).trans (mem_definablePowerSet_iff_internallyGodelGenerated hA).symm
  · intro h B
    rw [h]
    exact mem_definablePowerSet_iff_internallyGodelGenerated hA

/-- Local Def graph correctness for arbitrary output candidates D in M.
The ambient primitive-closed transitive carrier need not model ZF, and
Def(A) is not assumed to belong to it for every A. -/
theorem evalInSet_localDefinablePowerSetFormula {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (w : Fin 2 → V) (hw : ∀ i, w i ∈ M)
    (hA : IsTransitive (w 1)) :
    evalInSet M w Empty.elim localDefinablePowerSetFormula ↔
      w 0 = definablePowerSet (w 1) := by
  have hSub (B : V) (hB : B ∈ M) : evalInSet M (B :> w) Empty.elim
      (membershipBall #0 (.rel Language.Set.Rel.mem ![#0, #3])) ↔ B ⊆ w 1 := by
    have hBound : IsMembershipBounded
        (membershipBall (#0 : Semiterm ℒₛₑₜ Empty 3) (.rel Language.Set.Rel.mem ![#0, #3])) :=
      .ball #0 (.rel _ _)
    have hAbs := hBound.evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) (B :> w) Empty.elim
      (Fin.cases hB hw) (fun i ↦ nomatch i)
    exact hAbs.trans ((eval_membershipBall (B :> w) Empty.elim
      (#0 : Semiterm ℒₛₑₜ Empty 3) (.rel Language.Set.Rel.mem ![#0, #3])).trans (by rfl))
  have hGen (B : V) (hB : B ∈ M) : evalInSet M (B :> w) Empty.elim
      (internalGodelGenerationFormula.subst ![#0, #2]) ↔
        IsInternalGodelGenerated (w 1) B := by
    rw [evalInSet_closed_subst M _ _ _ (Fin.cases hB hw)]
    exact evalInSet_internalGodelGenerationFormula hTrans hClosed hEmpty _
      (Fin.cases hB (Fin.cases (hw 1) (fun i ↦ Fin.elim0 i)))
  have hRaw : evalInSet M w Empty.elim localDefinablePowerSetFormula ↔
      ∀ B ∈ M, B ∈ w 0 ↔ B ⊆ w 1 ∧ IsInternalGodelGenerated (w 1) B := by
    rw [localDefinablePowerSetFormula, evalInSet_all_iff]
    apply forall_congr' (fun B ↦ imp_congr_right (fun hB ↦ ?_))
    rw [localDef_iffConnective _ _ _ (Fin.cases hB hw), evalInSet_and_iff,
      hSub B hB, hGen B hB, evalInSet_rel_iff]
    rfl
  rw [hRaw]
  constructor
  · intro h
    apply mem_ext
    intro B
    constructor
    · intro hBD
      have hBM := hTrans.transitive (w 0) (hw 0) B hBD
      exact (mem_definablePowerSet_iff_internallyGodelGenerated hA).mpr ((h B hBM).mp hBD)
    · intro hBD
      have hBG := (mem_definablePowerSet_iff_internallyGodelGenerated hA).mp hBD
      have hBM := hBG.2.mem_of_godelClosed hClosed (hw 1) (hTrans.transitive _ (hw 1))
      exact (h B hBM).mpr hBG
  · intro h B _hBM
    rw [h]
    exact mem_definablePowerSet_iff_internallyGodelGenerated hA

theorem eval_localTransitiveDefinablePowerSetFormula (w : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) w ε localTransitiveDefinablePowerSetFormula ↔
      IsTransitive (w 1) ∧ w 0 = definablePowerSet (w 1) := by
  have hGuard : Semiformula.Eval (M := V) w ε (boundedDefCarrier #1) ↔
      IsTransitive (w 1) := eval_boundedDefCarrier #1 w ε
  simp only [localTransitiveDefinablePowerSetFormula, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, hGuard]
  exact and_congr_right (fun hA ↦ eval_localDefinablePowerSetFormula w ε hA)

/-- Guarded local graph semantics is unconditional in the input and
output candidates. It still does not assert that every Def value lies in M. -/
theorem evalInSet_localTransitiveDefinablePowerSetFormula {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (w : Fin 2 → V) (hw : ∀ i, w i ∈ M) :
    evalInSet M w Empty.elim localTransitiveDefinablePowerSetFormula ↔
      IsTransitive (w 1) ∧ w 0 = definablePowerSet (w 1) := by
  have hGuard : evalInSet M w Empty.elim (boundedDefCarrier #1) ↔
      IsTransitive (w 1) := by
    exact ((boundedDefCarrier_membershipBounded #1).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) w Empty.elim hw
      (fun j ↦ nomatch j)).trans (eval_boundedDefCarrier #1 w Empty.elim)
  rw [localTransitiveDefinablePowerSetFormula, evalInSet_and_iff, hGuard]
  exact and_congr_right (fun hA ↦
    evalInSet_localDefinablePowerSetFormula hTrans hClosed hEmpty w hw hA)

theorem eval_localTotalDefinablePowerSetFormula (w : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) w ε localTotalDefinablePowerSetFormula ↔
      w 0 = transitiveDefinablePowerSet (w 1) := by
  have hEmpty : Semiformula.Eval (M := V) w ε (membershipBall #0 ⊥) ↔ w 0 = ∅ := by
    simp [mem_ext_iff]
  classical
  simp only [localTotalDefinablePowerSetFormula, LogicalConnective.HomClass.map_or,
    LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_neg,
    LogicalConnective.Prop.or_eq, LogicalConnective.Prop.and_eq, LogicalConnective.Prop.neg_eq,
    eval_localTransitiveDefinablePowerSetFormula, eval_boundedDefCarrier, Semiterm.val_bvar, hEmpty]
  by_cases hA : IsTransitive (w 1) <;> simp [transitiveDefinablePowerSet, hA]

/-- Local total-graph correctness for arbitrary candidates in the carrier.
This is a graph equivalence, not a local totality assertion: the actual
typed Def value is not presumed to be a member of the carrier. -/
theorem evalInSet_localTotalDefinablePowerSetFormula {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (w : Fin 2 → V) (hw : ∀ i, w i ∈ M) :
    evalInSet M w Empty.elim localTotalDefinablePowerSetFormula ↔
      w 0 = transitiveDefinablePowerSet (w 1) := by
  have hDefaultBound : IsMembershipBounded
      (∼ boundedDefCarrier (#1 : Semiterm ℒₛₑₜ Empty 2) ⋏ membershipBall #0 ⊥) :=
    .and (boundedDefCarrier_membershipBounded _).neg (.ball #0 .falsum)
  have hDefaultAbs := hDefaultBound.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) w Empty.elim hw (fun j ↦ nomatch j)
  have hEmptyEval : Semiformula.Eval (M := V) w Empty.elim (membershipBall #0 ⊥) ↔ w 0 = ∅ := by
    simp [mem_ext_iff]
  rw [localTotalDefinablePowerSetFormula, evalInSet_or_iff,
    evalInSet_localTransitiveDefinablePowerSetFormula hTrans hClosed hEmpty w hw, hDefaultAbs]
  classical
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_neg,
    LogicalConnective.Prop.and_eq, LogicalConnective.Prop.neg_eq,
    eval_boundedDefCarrier, Semiterm.val_bvar, hEmptyEval]
  by_cases hA : IsTransitive (w 1) <;> simp [transitiveDefinablePowerSet, hA]

theorem evalInSet_localDefinablePowerSetFormula_constructibleHierarchy_limit
    {δ : V} (hδ : IsLimitOrdinal δ) (w : Fin 2 → V)
    (hw : ∀ i, w i ∈ constructibleHierarchy δ) (hA : IsTransitive (w 1)) :
    evalInSet (constructibleHierarchy δ) w Empty.elim localDefinablePowerSetFormula ↔
      w 0 = definablePowerSet (w 1) := by
  obtain ⟨he, hc⟩ :=
    (evalInSet_godelLocalClosureSentence (constructibleHierarchy_isTransitive hδ.1)).mp
      (setModels_godelLocalClosureSentence_constructibleHierarchy_limit hδ)
  exact evalInSet_localDefinablePowerSetFormula
    (constructibleHierarchy_isTransitive hδ.1) hc he w hw hA

theorem IsInternalSetElementarySubset.collapse_evalInSet_localDefinablePowerSetFormula
    {X T : V} (hX : IsInternalSetElementarySubset X T) (hT : IsTransitive T)
    (hEmpty : (∅ : V) ∈ T) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ T))
    (w : Fin 2 → V) (hw : ∀ i, w i ∈ setMembershipCollapse X) (hA : IsTransitive (w 1)) :
    evalInSet (setMembershipCollapse X) w Empty.elim localDefinablePowerSetFormula ↔
      w 0 = definablePowerSet (w 1) := by
  obtain ⟨he, hc⟩ := hX.collapse_godelClosed hT hEmpty hClosed
  exact evalInSet_localDefinablePowerSetFormula (setMembershipCollapse_isTransitive X)
    hc he w hw hA

theorem IsInternalSetElementarySubset.collapse_evalInSet_localDefinablePowerSetFormula_of_limit
    {X δ : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) (w : Fin 2 → V)
    (hw : ∀ i, w i ∈ setMembershipCollapse X) (hA : IsTransitive (w 1)) :
    evalInSet (setMembershipCollapse X) w Empty.elim localDefinablePowerSetFormula ↔
      w 0 = definablePowerSet (w 1) := by
  obtain ⟨he, hc⟩ := hX.collapse_godelClosed_of_constructibleHierarchy_limit hδ
  exact evalInSet_localDefinablePowerSetFormula (setMembershipCollapse_isTransitive X)
    hc he w hw hA

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleLocalEvaluation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The actual fixed finite-evaluation formula is absolute for every
transitive primitive-closed carrier containing the empty set. The carrier
need not be a model of ZF. -/
theorem evalInSet_internalGodelEvaluationFormula_iff_eval {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (w : Fin 4 → V) (hw : ∀ i, w i ∈ M)
    (hInputs : ∀ i ∈ w 2, (w 1) ‘ i ∈ M) :
    evalInSet M w Empty.elim internalGodelEvaluationFormula ↔
      Semiformula.Eval (M := V) w Empty.elim internalGodelEvaluationFormula :=
  (evalInSet_internalGodelEvaluationFormula hTrans hM hEmpty w hw hInputs).trans
    (eval_internalGodelEvaluationFormula w Empty.elim).symm

/-- Finite native computations are locally correct at every limit L
stage, including L_omega. No whole omega-stage hull is assumed to belong
to the stage. -/
theorem evalInSet_internalGodelEvaluationFormula_constructibleHierarchy_limit
    {δ : V} (hδ : IsLimitOrdinal δ) (w : Fin 4 → V)
    (hw : ∀ i, w i ∈ constructibleHierarchy δ)
    (hInputs : ∀ i ∈ w 2, (w 1) ‘ i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) w Empty.elim internalGodelEvaluationFormula ↔
      IsInternalGodelExpression (w 2) (w 3) ∧ w 0 = internalGodelEval (w 1) (w 3) := by
  obtain ⟨he, hc⟩ :=
    (evalInSet_godelLocalClosureSentence (constructibleHierarchy_isTransitive hδ.1)).mp
      (setModels_godelLocalClosureSentence_constructibleHierarchy_limit hδ)
  exact evalInSet_internalGodelEvaluationFormula
    (constructibleHierarchy_isTransitive hδ.1) hc he w hw hInputs

/-- Actual local evaluator correctness transfers to the canonical
collapse of an elementary subset of a transitive primitive-closed set. -/
theorem IsInternalSetElementarySubset.collapse_evalInSet_internalGodelEvaluationFormula
    {X A : V} (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A)
    (hEmpty : (∅ : V) ∈ A) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ A))
    (w : Fin 4 → V) (hw : ∀ i, w i ∈ setMembershipCollapse X)
    (hInputs : ∀ i ∈ w 2, (w 1) ‘ i ∈ setMembershipCollapse X) :
    evalInSet (setMembershipCollapse X) w Empty.elim internalGodelEvaluationFormula ↔
      IsInternalGodelExpression (w 2) (w 3) ∧ w 0 = internalGodelEval (w 1) (w 3) := by
  obtain ⟨he, hc⟩ := hX.collapse_godelClosed hA hEmpty hClosed
  exact evalInSet_internalGodelEvaluationFormula
    (setMembershipCollapse_isTransitive X) hc he w hw hInputs

/-- In particular, elementary collapses of arbitrary limit L stages
compute genuine native finite expressions correctly. This is finite
evaluation adequacy, not yet local hierarchy recognition or condensation. -/
theorem IsInternalSetElementarySubset.collapse_evalInSet_internalGodelEvaluationFormula_of_limit
    {X δ : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) (w : Fin 4 → V)
    (hw : ∀ i, w i ∈ setMembershipCollapse X)
    (hInputs : ∀ i ∈ w 2, (w 1) ‘ i ∈ setMembershipCollapse X) :
    evalInSet (setMembershipCollapse X) w Empty.elim internalGodelEvaluationFormula ↔
      IsInternalGodelExpression (w 2) (w 3) ∧ w 0 = internalGodelEval (w 1) (w 3) := by
  obtain ⟨he, hc⟩ := hX.collapse_godelClosed_of_constructibleHierarchy_limit hδ
  exact evalInSet_internalGodelEvaluationFormula
    (setMembershipCollapse_isTransitive X) hc he w hw hInputs

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleChoiceConsistency -/

namespace FFL.FirstOrder.SetTheory
section

/-- A uniform construction from native equality-normalized set models
transfers external consistency. Quotient normalization is essential:
completeness initially supplies a model with a language equality relation.
This theorem does not construct an internal arithmetized Con sentence. -/
theorem consistent_of_native_set_model_transfer
    {T U : Theory ℒₛₑₜ} [𝗘𝗤 ℒₛₑₜ ⪯ T] (hT : Entailment.Consistent T)
    (hModels : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* T],
      Entailment.Consistent U) : Entailment.Consistent U := by
  obtain ⟨M, _, s, hM⟩ := satisfiable_iff.mp (Theory.small_satisfiable_of_consistent hT)
  let : M↓[ℒₛₑₜ] ⊧* (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ) := ModelsTheory.of_provably_subtheory M (𝗘𝗤 ℒₛₑₜ) T hM
  let N := QuotNormalize M
  let : N↓[ℒₛₑₜ] ⊧* T :=
    (QuotNormalize.elementary_equiv (M := M)).modelsTheory.mpr hM
  exact hModels N

/-- A constructible ZFC class model supplies external consistency of ZFC.
Its model hypothesis is explicit and is not an assumption of ambient AC. -/
theorem consistent_zfc_of_constructible_modelsZFC
    (V : Type*) [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hL : (Constructible V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖) : Entailment.Consistent 𝗭𝗙𝗖 := by
  let := hL
  exact consistent_of_model 𝗭𝗙𝗖 (Constructible V)

/-- The remaining canonical-stage-wellorder construction suffices for
external ZFC consistency from any native ZF model. -/
theorem consistent_zfc_of_model_of_constructibleStageWellOrders
    (V : Type*) [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hStages : HasConstructibleStageWellOrders V) : Entailment.Consistent 𝗭𝗙𝗖 :=
  consistent_zfc_of_constructible_modelsZFC V
    (constructible_modelsZFC_of_constructibleStageWellOrders hStages)

/-- Conditional external relative consistency, uniformly over all native
ZF models. The hypothesis must be supplied for every model obtained from
completeness, not just for a single chosen ambient universe. -/
theorem consistent_zfc_of_consistent_zf_of_constructibleModelsZFC
    (hZF : Entailment.Consistent 𝗭𝗙)
    (hL : ∀ (V : Type) [SetStructure V] [Nonempty V]
      [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙], (Constructible V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖) :
    Entailment.Consistent 𝗭𝗙𝗖 := by
  apply consistent_of_native_set_model_transfer hZF
  intro V _ _ _
  exact consistent_zfc_of_constructible_modelsZFC V (hL V)

/-- Conditional external Con(ZF) implies Con(ZFC), with the precise
stage-wellorder obligation left explicit. This is not a claim that ZF
proves an internal consistency implication without a formalization. -/
theorem consistent_zfc_of_consistent_zf_of_constructibleStageWellOrders
    (hZF : Entailment.Consistent 𝗭𝗙)
    (hStages : ∀ (V : Type) [SetStructure V] [Nonempty V]
      [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙], HasConstructibleStageWellOrders V) :
    Entailment.Consistent 𝗭𝗙𝗖 := by
  apply consistent_zfc_of_consistent_zf_of_constructibleModelsZFC hZF
  intro V _ _ _
  exact constructible_modelsZFC_of_constructibleStageWellOrders (hStages V)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleLocalHierarchy -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The canonical graph of all earlier constructible stages.  Its domain
is exactly the supplied set; ordinal assumptions enter only its recursion laws. -/
noncomputable def constructibleHistory (α : V) : V :=
  classFunctionRestriction constructibleHierarchy constructibleHierarchy.definable α

instance constructibleHistory.definable : ℒₛₑₜ-function₁[V] (constructibleHistory : V → V) :=
  classFunctionRestriction.definable constructibleHierarchy constructibleHierarchy.definable

theorem mem_constructibleHistory {α p : V} :
    p ∈ constructibleHistory α ↔ ∃ β ∈ α, p = ⟨β, constructibleHierarchy β⟩ₖ :=
  mem_classFunctionRestriction

@[simp] theorem kpair_mem_constructibleHistory {α β Y : V} :
    ⟨β, Y⟩ₖ ∈ constructibleHistory α ↔ β ∈ α ∧ Y = constructibleHierarchy β :=
  kpair_mem_classFunctionRestriction

instance constructibleHistory.isFunction (α : V) : IsFunction (constructibleHistory α) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem domain_constructibleHistory (α : V) : domain (constructibleHistory α) = α :=
  domain_classFunctionRestriction _ _ _

/-- The local graph uses only earlier histories (domain alpha), never a
history through alpha whose existence at a limit carrier would be circular. -/
def localConstructibleStepFormula : Semisentence ℒₛₑₜ 2 :=
  levySuccLimitStepFormula (membershipBall #0 ⊥) localTotalDefinablePowerSetFormula

def localConstructibleHierarchyFormula : Semisentence ℒₛₑₜ 2 :=
  levyOrdinalRecursionFormula localConstructibleStepFormula


namespace IsClosedUnderGodelOperations

/-- Range and restriction witnesses already lie in a primitively closed carrier. -/
theorem localRange {M f : V} (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hf : f ∈ M) : range f ∈ M := by
  simpa only [domain_inverse] using hM.domain (hM.inverse hf)

theorem localRestriction {M f A : V} (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hf : f ∈ M) (hA : A ∈ M) : f ↾ A ∈ M :=
  hM.inter hf (hM.prod hA (hM.localRange hf))

theorem localValue {M f i : V} (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hTrans : IsTransitive M) (hf : f ∈ M) [IsFunction f] (hi : i ∈ SetTheory.domain f) :
    value f i ∈ M :=
  hTrans.transitive _ (hM.localRange hf) _ (value_mem_range (IsFunction.mem_function f) hi)

end IsClosedUnderGodelOperations

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem localBounded {M : V} (hM : IsTransitive M) {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ)
    (e : Fin n → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim φ ↔ Semiformula.Eval (M := V) e Empty.elim φ :=
  hφ.evalInSet_iff (fun a ha b hb ↦ hM.transitive a ha b hb)
    e Empty.elim he (fun i ↦ nomatch i)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem localBall {M : V} (hM : IsTransitive M) {n : ℕ}
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (t : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n + 1)) :
    evalInSet M e Empty.elim (membershipBall t φ) ↔
      ∀ x ∈ t.val e Empty.elim, evalInSet M (x :> e) Empty.elim φ := by
  have ht : t.val e Empty.elim ∈ M := by
    cases t with
    | bvar i => exact he i
    | fvar i => exact Empty.elim i
    | func f _ => exact Empty.elim f
  have hRaw : evalInSet M e Empty.elim (membershipBall t φ) ↔
      ∀ x ∈ M, x ∈ t.val e Empty.elim → evalInSet M (x :> e) Empty.elim φ := by
    cases t with
    | bvar i =>
      simp only [membershipBall, evalInSet_all_iff, evalInSet_or_iff, evalInSet_nrel_iff]
      simp [Semiformula.eval_nrel, rel_mem_iff, ← imp_iff_not_or]
    | fvar i => exact Empty.elim i
    | func f _ => exact Empty.elim f
  rw [hRaw]
  exact ⟨fun h x hx ↦ h x (hM.transitive _ ht x hx) hx, fun h x _ hx ↦ h x hx⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem localBex {M : V} (hM : IsTransitive M) {n : ℕ}
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (t : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n + 1)) :
    evalInSet M e Empty.elim (membershipBex t φ) ↔
      ∃ x ∈ t.val e Empty.elim, evalInSet M (x :> e) Empty.elim φ := by
  have ht : t.val e Empty.elim ∈ M := by
    cases t with
    | bvar i => exact he i
    | fvar i => exact Empty.elim i
    | func f _ => exact Empty.elim f
  have hRaw : evalInSet M e Empty.elim (membershipBex t φ) ↔
      ∃ x ∈ M, x ∈ t.val e Empty.elim ∧ evalInSet M (x :> e) Empty.elim φ := by
    cases t with
    | bvar i =>
      simp only [membershipBex, evalInSet_exs_iff, evalInSet_and_iff, evalInSet_rel_iff]
      simp [Semiformula.eval_rel, rel_mem_iff]
    | fvar i => exact Empty.elim i
    | func f _ => exact Empty.elim f
  rw [hRaw]
  exact ⟨fun ⟨x, _hx, hxt, hφ⟩ ↦ ⟨x, hxt, hφ⟩,
    fun ⟨x, hxt, hφ⟩ ↦ ⟨x, hM.transitive _ ht x hxt, hxt, hφ⟩⟩

/-- Local successor/limit step correctness for functional histories.
The ambient carrier need not satisfy ZF. -/
theorem evalInSet_localConstructibleStepFormula {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M)
    (hf : IsFunction (e 1)) :
    evalInSet M e Empty.elim localConstructibleStepFormula ↔
      e 0 = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet (e 1) := by
  let := hf
  have hDomain : domain (e 1) ∈ M := hClosed.domain (he 1)
  have hRange : range (e 1) ∈ M := hClosed.localRange (he 1)
  have hBody (D : V) (hD : D ∈ M) (hd : D = domain (e 1)) :
      evalInSet M (D :> e) Empty.elim
        ((levySuccLimitBodyFormula (membershipBall #0 ⊥)
          localTotalDefinablePowerSetFormula).subst ![#1, #2, #0]) ↔
        (D = ∅ ∧ e 0 = ∅) ∨
          (∃ β ∈ D, D = succ β ∧
            e 0 = transitiveDefinablePowerSet (value (e 1) β)) ∨
          (D ≠ ∅ ∧ (∀ β ∈ D, D ≠ succ β) ∧ e 0 = ⋃ˢ range (e 1)) := by
    have hEnv : ∀ i, (D :> e) i ∈ M := fun i ↦ Fin.cases hD he i
    rw [evalInSet_closed_subst M _ _ _ hEnv]
    have hSubst : (fun i : Fin 3 ↦
        ((![#1, #2, #0] : Fin 3 → Semiterm ℒₛₑₜ Empty 3) i).val (D :> e) Empty.elim) =
        ![e 0, e 1, D] := by funext i; fin_cases i <;> rfl
    rw [hSubst]
    have hw : ∀ i, (![e 0, e 1, D] : Fin 3 → V) i ∈ M := by
      intro i; fin_cases i <;> simp_all
    have hEmptyD : evalInSet M ![e 0, e 1, D] Empty.elim
        (membershipBall #2 ⊥) ↔ D = ∅ := by
      rw [localBounded hTrans (.ball #2 .falsum) _ hw, eval_membershipBall]
      exact isEmpty_iff_eq_empty
    have hInitial : evalInSet M ![e 0, e 1, D] Empty.elim
        ((membershipBall #0 ⊥ : Semisentence ℒₛₑₜ 1).subst ![#0]) ↔ e 0 = ∅ := by
      rw [localBounded hTrans ((IsMembershipBounded.ball #0 .falsum).rew _) _ hw]
      simp only [Semiformula.eval_substs, eval_membershipBall, Semiterm.val_bvar]
      exact isEmpty_iff_eq_empty
    have hNonempty : evalInSet M ![e 0, e 1, D] Empty.elim
        (∼ membershipBall #2 ⊥) ↔ D ≠ ∅ := by
      rw [localBounded hTrans ((IsMembershipBounded.ball #2 .falsum).neg) _ hw]
      simp only [LogicalConnective.HomClass.map_neg, eval_membershipBall]
      exact not_congr isEmpty_iff_eq_empty
    have hNoSucc : evalInSet M ![e 0, e 1, D] Empty.elim
        (membershipBall #2 (∼ boundedInsertGraph #3 #0 #0)) ↔
          ∀ β ∈ D, D ≠ succ β := by
      rw [localBounded hTrans (.ball #2 (boundedInsertGraph_membershipBounded _ _ _).neg) _ hw]
      simp only [eval_membershipBall, LogicalConnective.HomClass.map_neg,
        eval_boundedInsertGraph_iff, Semiterm.val_bvar, Matrix.cons_val_zero]
      rfl
    have hSucc : evalInSet M ![e 0, e 1, D] Empty.elim
        (levySuccLimitSuccessorFormula localTotalDefinablePowerSetFormula) ↔
          ∃ β ∈ D, D = succ β ∧
            e 0 = transitiveDefinablePowerSet (value (e 1) β) := by
      rw [levySuccLimitSuccessorFormula, localBex hTrans _ hw]
      apply exists_congr
      intro β
      apply and_congr_right
      intro hb
      have hβ : β ∈ M := hTrans.transitive D hD β hb
      have hval : value (e 1) β ∈ M := hClosed.localValue hTrans (he 1) (hd ▸ hb)
      have hβenv : ∀ i, (β :> ![e 0, e 1, D]) i ∈ M :=
        fun i ↦ Fin.cases hβ hw i
      have hIns : evalInSet M (β :> ![e 0, e 1, D]) Empty.elim
          (boundedInsertGraph #3 #0 #0) ↔ D = succ β := by
        rw [localBounded hTrans (boundedInsertGraph_membershipBounded _ _ _) _ hβenv,
          eval_boundedInsertGraph_iff]
        rfl
      rw [evalInSet_and_iff, hIns]
      apply and_congr_right
      intro _h
      rw [evalInSet_exs_iff]
      have hAt (z : V) (hz : z ∈ M) :
          evalInSet M (z :> β :> ![e 0, e 1, D]) Empty.elim
            (boundedValueGraph #0 #3 #1 ⋏ localTotalDefinablePowerSetFormula.subst ![#2, #0]) ↔
              z = value (e 1) β ∧ e 0 = transitiveDefinablePowerSet z := by
        have hze : ∀ i, (z :> β :> ![e 0, e 1, D]) i ∈ M :=
          fun i ↦ Fin.cases hz hβenv i
        rw [evalInSet_and_iff,
          localBounded hTrans (boundedValueGraph_membershipBounded _ _ _) _ hze,
          eval_boundedValueGraph_iff, evalInSet_closed_subst M _ _ _ hze,
          evalInSet_localTotalDefinablePowerSetFormula hTrans hClosed hEmpty _]
        · rfl
        · intro i; fin_cases i <;> simp_all
      constructor
      · rintro ⟨z, hz, h⟩
        obtain ⟨rfl, h⟩ := (hAt z hz).mp h
        exact h
      · intro h
        exact ⟨value (e 1) β, hval, (hAt _ hval).mpr ⟨rfl, h⟩⟩
    have hLimit : evalInSet M ![e 0, e 1, D] Empty.elim
        (∃¹ (boundedRangeGraph #0 #2 ⋏ boundedSUnionGraph #1 #0)) ↔
          e 0 = ⋃ˢ range (e 1) := by
      rw [evalInSet_exs_iff]
      have hAt (B : V) (hB : B ∈ M) :
          evalInSet M (B :> ![e 0, e 1, D]) Empty.elim
            (boundedRangeGraph #0 #2 ⋏ boundedSUnionGraph #1 #0) ↔
          B = range (e 1) ∧ e 0 = ⋃ˢ B := by
        have hb : ∀ i, (B :> ![e 0, e 1, D]) i ∈ M :=
          fun i ↦ Fin.cases hB hw i
        rw [evalInSet_and_iff,
          localBounded hTrans (boundedRangeGraph_membershipBounded _ _) _ hb,
          localBounded hTrans (boundedSUnionGraph_membershipBounded _ _) _ hb,
          eval_boundedRangeGraph_iff, eval_boundedSUnionGraph_iff]
        rfl
      constructor
      · rintro ⟨B, hB, h⟩
        obtain ⟨rfl, h⟩ := (hAt B hB).mp h
        exact h
      · intro h
        exact ⟨range (e 1), hRange, (hAt _ hRange).mpr ⟨rfl, h⟩⟩
    simp only [levySuccLimitBodyFormula, evalInSet_or_iff, evalInSet_and_iff,
      hEmptyD, hInitial, hSucc, hNonempty, hNoSucc, hLimit]
  have hEnv (D : V) (hD : D ∈ M) : ∀ i, (D :> e) i ∈ M :=
    fun i ↦ Fin.cases hD he i
  have hDom (D : V) (hD : D ∈ M) :
      evalInSet M (D :> e) Empty.elim (boundedDomainGraph #0 #2) ↔
        D = domain (e 1) := by
    rw [localBounded hTrans (boundedDomainGraph_membershipBounded _ _) _ (hEnv D hD),
      eval_boundedDomainGraph_iff]
    rfl
  rw [localConstructibleStepFormula, levySuccLimitStepFormula, evalInSet_exs_iff]
  have hRaw : (∃ D ∈ M, evalInSet M (D :> e) Empty.elim
      (boundedDomainGraph #0 #2 ⋏ (levySuccLimitBodyFormula (membershipBall #0 ⊥)
        localTotalDefinablePowerSetFormula).subst ![#1, #2, #0])) ↔
      (domain (e 1) = ∅ ∧ e 0 = ∅) ∨
        (∃ β ∈ domain (e 1), domain (e 1) = succ β ∧
          e 0 = transitiveDefinablePowerSet (value (e 1) β)) ∨
        (domain (e 1) ≠ ∅ ∧ (∀ β ∈ domain (e 1), domain (e 1) ≠ succ β) ∧
          e 0 = ⋃ˢ range (e 1)) := by
    constructor
    · rintro ⟨D, hD, hAnd⟩
      obtain ⟨hd, hb⟩ := (evalInSet_and_iff _ _ _ _ _).mp hAnd
      have hd := (hDom D hD).mp hd
      exact hd ▸ (hBody D hD hd).mp hb
    · intro hb
      exact ⟨domain (e 1), hDomain, (hDom _ hDomain).mpr rfl,
        (hBody _ hDomain rfl).mpr hb⟩
  rw [hRaw, IsOrdinal.succLimitRecursionStep_eq_iff]
  have hb (β : V) (h : domain (e 1) = succ β) : β ∈ domain (e 1) :=
    h.symm ▸ mem_succ_self β
  constructor
  · rintro (h | ⟨β, _hβ, hd, hy⟩ | ⟨hne, hn, hy⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨β, hd, hy⟩)
    · exact Or.inr (Or.inr ⟨hne, fun β hd ↦ hn β (hb β hd) hd, hy⟩)
  · rintro (h | ⟨β, hd, hy⟩ | ⟨hne, hn, hy⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨β, hb β hd, hd, hy⟩)
    · exact Or.inr (Or.inr ⟨hne, fun β _ ↦ hn β, hy⟩)


/-- Canonical histories agree with the actual recursion certificate for the
typed Def step at every native ordinal. -/
theorem constructibleHistory_eq_recursionFunction {α : V} (hα : IsOrdinal α) :
    constructibleHistory α = IsOrdinal.recursionFunctionOrDefault
      (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) α := by
  let G : V → V := IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet
  have hG := IsOrdinal.succLimitRecursionStep_definable (∅ : V)
    transitiveDefinablePowerSet transitiveDefinablePowerSet.definable
  have hf := IsOrdinal.recursionFunctionOrDefault_notDefaultBranch_on G hG ⟨α, hα⟩
  symm
  apply classFunctionRestriction_eq_of_graph constructibleHierarchy.definable hf.1 hf.2.1
  intro β hβ y
  exact (IsOrdinal.kpair_mem_recursionFunctionOrDefault_iff_eq_transfiniteRecursionValueFn_of_mem
    G hG hα hβ).trans (by rw [transitiveDefRecursion_eq_constructibleHierarchy (hα.of_mem hβ)])

theorem constructibleHistory_recursionGraph {α : V} (hα : IsOrdinal α) :
    IsOrdinal.IsRecursionFunctionGraph
      (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet)
      α (constructibleHistory α) := by
  rw [constructibleHistory_eq_recursionFunction hα]
  exact IsOrdinal.recursionFunctionOrDefault_notDefaultBranch_on _
    (IsOrdinal.succLimitRecursionStep_definable ∅ transitiveDefinablePowerSet
      transitiveDefinablePowerSet.definable) ⟨α, hα⟩

theorem constructibleHistory_step {α : V} (hα : IsOrdinal α) :
    constructibleHierarchy α = IsOrdinal.SuccLimitRecursionStep ∅
      transitiveDefinablePowerSet (constructibleHistory α) := by
  rw [constructibleHistory_eq_recursionFunction hα,
    ← transitiveDefRecursion_eq_constructibleHierarchy hα]
  rfl

private theorem localConstructibleStage {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M)
    (hf : IsFunction (e 1)) (hi : e 0 ∈ domain (e 1)) :
    evalInSet M e Empty.elim (levyRecursionStageFormula localConstructibleStepFormula) ↔
      value (e 1) (e 0) = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet
        ((e 1) ↾ (e 0)) := by
  let := hf
  have hv : value (e 1) (e 0) ∈ M := hClosed.localValue hTrans (he 1) hi
  have hr : (e 1) ↾ (e 0) ∈ M := hClosed.localRestriction (he 1) (he 0)
  have hEnv (z r : V) (hz : z ∈ M) (hr : r ∈ M) :
      ∀ i, (r :> z :> e) i ∈ M :=
    fun i ↦ Fin.cases hr (fun j ↦ Fin.cases hz he j) i
  have hValue (z r : V) (hz : z ∈ M) (hr : r ∈ M) :
      evalInSet M (r :> z :> e) Empty.elim (boundedValueGraph #1 #3 #2) ↔
        z = value (e 1) (e 0) := by
    rw [localBounded hTrans (boundedValueGraph_membershipBounded _ _ _) _ (hEnv z r hz hr),
      eval_boundedValueGraph_iff]
    rfl
  have hRestrict (z r : V) (hz : z ∈ M) (hr : r ∈ M) :
      evalInSet M (r :> z :> e) Empty.elim (boundedRestrictionGraph #0 #3 #2) ↔
        r = (e 1) ↾ (e 0) := by
    rw [localBounded hTrans (boundedRestrictionGraph_membershipBounded _ _ _) _ (hEnv z r hz hr),
      eval_boundedRestrictionGraph_iff]
    rfl
  have hStep (z r : V) (hz : z ∈ M) (hr : r ∈ M) (hfr : IsFunction r) :
      evalInSet M (r :> z :> e) Empty.elim (localConstructibleStepFormula.subst ![#1, #0]) ↔
        z = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet r := by
    rw [evalInSet_closed_subst M _ _ _ (hEnv z r hz hr)]
    exact evalInSet_localConstructibleStepFormula hTrans hClosed hEmpty _
      (by intro i; fin_cases i <;> assumption) hfr
  rw [levyRecursionStageFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨r, hr, h⟩ := (evalInSet_exs_iff _ _ _ _).mp h
    obtain ⟨hzv, hrr, hstep⟩ := h
    have hzeq := (hValue z r hz hr).mp hzv
    have hreq := (hRestrict z r hz hr).mp hrr
    have hfr : IsFunction r := hreq.symm ▸ IsFunction.restrict _ _
    have hs := (hStep z r hz hr hfr).mp hstep
    rw [hreq] at hs
    exact hzeq.symm.trans hs
  · intro h
    refine ⟨value (e 1) (e 0), hv, ?_⟩
    apply (evalInSet_exs_iff _ _ _ _).mpr
    refine ⟨(e 1) ↾ (e 0), hr, ?_⟩
    exact ⟨(hValue _ _ hv hr).mpr rfl, (hRestrict _ _ hv hr).mpr rfl,
      (hStep _ _ hv hr (IsFunction.restrict _ _)).mpr h⟩

/-- A fixed local history checker has exactly its ambient recursion meaning
on candidates in a transitive primitive-closed carrier. -/
theorem evalInSet_localConstructibleHistoryFormula {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (levyRecursionHistoryFormula localConstructibleStepFormula) ↔
      IsOrdinal.IsRecursionFunctionGraph
        (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 1) (e 0) := by
  have hEnv (B : V) (hB : B ∈ M) : ∀ i, (B :> e) i ∈ M :=
    fun i ↦ Fin.cases hB he i
  have hFunction (B : V) (hB : B ∈ M) :
      evalInSet M (B :> e) Empty.elim (boundedFunctionGraph #1 #2 #0) ↔
        e 0 ∈ B ^ e 1 := by
    rw [localBounded hTrans (boundedFunctionGraph_membershipBounded _ _ _) _ (hEnv B hB),
      eval_boundedFunctionGraph_iff]
    rfl
  have hStage (B β : V) (hB : B ∈ M) (hβ : β ∈ e 1)
      (hf : IsFunction (e 0)) (hd : domain (e 0) = e 1) :
      evalInSet M (β :> B :> e) Empty.elim
        ((levyRecursionStageFormula localConstructibleStepFormula).subst ![#0, #2]) ↔
        value (e 0) β = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet
          ((e 0) ↾ β) := by
    have hb : β ∈ M := hTrans.transitive _ (he 1) β hβ
    have henv : ∀ i, (β :> B :> e) i ∈ M :=
      fun i ↦ Fin.cases hb (hEnv B hB) i
    rw [evalInSet_closed_subst M _ _ _ henv]
    exact localConstructibleStage hTrans hClosed hEmpty _
      (Fin.cases hb (Fin.cases (he 0) (fun i ↦ Fin.elim0 i))) hf (hd ▸ hβ)
  rw [levyRecursionHistoryFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨B, hB, h⟩
    obtain ⟨hfun, hall⟩ := (evalInSet_and_iff _ _ _ _ _).mp h
    have hfunMem := (hFunction B hB).mp hfun
    have hf := IsFunction.of_mem hfunMem
    have hd := domain_eq_of_mem_function hfunMem
    apply (ordinalRecursionHistory_iff _ _ _).mp
    refine ⟨B, hfunMem, ?_⟩
    have hAll := (localBall hTrans _ (hEnv B hB) #2
      ((levyRecursionStageFormula localConstructibleStepFormula).subst ![#0, #2])).mp hall
    intro β hβ
    exact (hStage B β hB hβ hf hd).mp (hAll β hβ)
  · intro h
    have hf := h.1
    let := hf
    have hRange : range (e 0) ∈ M := hClosed.localRange (he 0)
    have hfun : e 0 ∈ range (e 0) ^ e 1 := by
      simpa only [h.2.1] using IsFunction.mem_function (e 0)
    have hsteps := (ordinalRecursionHistory_iff _ _ _).mpr h
    obtain ⟨B, _hB, hSteps⟩ := hsteps
    refine ⟨range (e 0), hRange, (hFunction _ hRange).mpr hfun, ?_⟩
    apply (localBall hTrans _ (hEnv _ hRange) #2
      ((levyRecursionStageFormula localConstructibleStepFormula).subst ![#0, #2])).mpr
    intro β hβ
    exact (hStage _ β hRange hβ hf h.2.1).mpr (hSteps β hβ)


/-- Exact ambient semantics of the fixed local step syntax. -/
theorem eval_localConstructibleStepFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε localConstructibleStepFormula ↔
      e 0 = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet (e 1) := by
  apply eval_levySuccLimitStepFormula _ _ (∅ : V) transitiveDefinablePowerSet ε
  · intro w
    simp [eval_membershipBall, mem_ext_iff]
  · exact fun w ↦ eval_localTotalDefinablePowerSetFormula w ε

/-- The local checker is a genuine fixed graph formula, with the same
ambient values as the pre-existing constructible hierarchy. -/
theorem eval_localConstructibleHierarchyFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε localConstructibleHierarchyFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1) := by
  rw [localConstructibleHierarchyFormula, eval_levyOrdinalRecursionFormula
    localConstructibleStepFormula
    (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) ε
    (fun w ↦ eval_localConstructibleStepFormula w ε) e]
  change (IsOrdinal (e 1) ∧ e 0 = IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 1)) ↔ _
  exact and_congr_right (fun hα ↦ by
    rw [transitiveDefRecursion_eq_constructibleHierarchy hα])

private theorem localConstructibleValue {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (levyRecursionValueFormula localConstructibleStepFormula) ↔
      ∃ f ∈ M, IsOrdinal.IsRecursionFunctionGraph
        (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 1) f ∧
        e 0 = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet f := by
  have hEnv (f : V) (hf : f ∈ M) : ∀ i, (f :> e) i ∈ M :=
    fun i ↦ Fin.cases hf he i
  have hHistory (f : V) (hf : f ∈ M) :
      evalInSet M (f :> e) Empty.elim
        ((levyRecursionHistoryFormula localConstructibleStepFormula).subst ![#0, #2]) ↔
      IsOrdinal.IsRecursionFunctionGraph
        (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 1) f := by
    rw [evalInSet_closed_subst M _ _ _ (hEnv f hf)]
    exact evalInSet_localConstructibleHistoryFormula hTrans hClosed hEmpty _
      (Fin.cases hf (Fin.cases (he 1) (fun i ↦ Fin.elim0 i)))
  have hStep (f : V) (hf : f ∈ M) (hfun : IsFunction f) :
      evalInSet M (f :> e) Empty.elim (localConstructibleStepFormula.subst ![#1, #0]) ↔
        e 0 = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet f := by
    rw [evalInSet_closed_subst M _ _ _ (hEnv f hf)]
    exact evalInSet_localConstructibleStepFormula hTrans hClosed hEmpty _
      (Fin.cases (he 0) (Fin.cases hf (fun i ↦ Fin.elim0 i))) hfun
  rw [levyRecursionValueFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨hh, hs⟩ := (evalInSet_and_iff _ _ _ _ _).mp h
    have hGraph := (hHistory f hf).mp hh
    exact ⟨f, hf, hGraph, (hStep f hf hGraph.1).mp hs⟩
  · rintro ⟨f, hf, hGraph, hs⟩
    exact ⟨f, hf, (hHistory f hf).mpr hGraph, (hStep f hf hGraph.1).mpr hs⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem localConstructibleOrdinal {M : V} (hTrans : IsTransitive M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim
      (Rew.map (fun _ : Fin 1 ↦ (1 : Fin 2)) (Empty.elim : Empty → Empty) ▹
        IsOrdinal.dfn) ↔ IsOrdinal (e 1) := by
  rw [localBounded hTrans (isOrdinal_membershipBounded.rew _) _ he,
    Semiformula.eval_map]
  exact Defined.eval_iff (M := V) (φ := IsOrdinal.dfn) (fun _ : Fin 1 ↦ e 1)

/-- Local hierarchy certificates are sound in every transitive carrier
closed under the ten primitives. No local ZF or history-existence premise
is used for this implication. -/
theorem evalInSet_localConstructibleHierarchyFormula_sound {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleHierarchyFormula →
      IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1) := by
  intro h
  obtain ⟨hord, hvalue⟩ := (evalInSet_and_iff _ _ _ _ _).mp h
  have hα := (localConstructibleOrdinal hTrans e he).mp hord
  obtain ⟨f, _hf, hGraph, hy⟩ := (localConstructibleValue hTrans hClosed hEmpty e he).mp hvalue
  have hEq := (IsOrdinal.isTransfiniteRecursionValueOfFunction_iff_eq_transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet)
    (IsOrdinal.succLimitRecursionStep_definable (∅ : V) transitiveDefinablePowerSet
      transitiveDefinablePowerSet.definable) hα).mp ⟨f, hGraph, hy⟩
  exact ⟨hα, hEq.trans (transitiveDefRecursion_eq_constructibleHierarchy hα)⟩

/-- Completeness requires only the canonical earlier history to be an
actual member of the carrier, not a whole operation hull or local ZF. -/
theorem evalInSet_localConstructibleHierarchyFormula {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M)
    (hHistory : constructibleHistory (e 1) ∈ M) :
    evalInSet M e Empty.elim localConstructibleHierarchyFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1) := by
  constructor
  · exact evalInSet_localConstructibleHierarchyFormula_sound hTrans hClosed hEmpty e he
  · rintro ⟨hα, hy⟩
    apply (evalInSet_and_iff _ _ _ _ _).mpr
    refine ⟨(localConstructibleOrdinal hTrans e he).mpr hα, ?_⟩
    apply (localConstructibleValue hTrans hClosed hEmpty e he).mpr
    exact ⟨constructibleHistory (e 1), hHistory, constructibleHistory_recursionGraph hα,
      hy.trans (constructibleHistory_step hα)⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ElementaryCollapseDef -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An elementary collapse preserves actual ambient truth of every fixed
membership-bounded formula. Neither the original transitive carrier nor
the collapse is required to satisfy ZF. -/
theorem IsInternalSetElementarySubset.collapse_membershipBounded_iff
    {X T : V} (hX : IsInternalSetElementarySubset X T) (hT : IsTransitive T)
    {n : ℕ} {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ)
    (e : Fin n → V) (he : ∀ i, e i ∈ X) :
    Semiformula.Eval (M := V) e Empty.elim φ ↔
      Semiformula.Eval (M := V) (setMembershipCollapseMap X ∘ e) Empty.elim φ := by
  have hIso := hX.collapse_isClassMembershipIso hT
  have hLeft := hφ.evalInSet_iff (fun a ha b hb ↦ hT.transitive a ha b hb)
    e Empty.elim (fun i ↦ hX.1 _ (he i)) (fun i ↦ nomatch i)
  have hRight := hφ.evalInSet_iff
    (fun a ha b hb ↦ (setMembershipCollapse_isTransitive X).transitive a ha b hb)
    (setMembershipCollapseMap X ∘ e) Empty.elim
    (fun i ↦ hIso.mapsTo _ (he i)) (fun i ↦ nomatch i)
  exact hLeft.symm.trans ((hX.collapse_evalInSet_iff hT φ e he).trans hRight)

/-- Transitivity of a member is preserved and reflected by an elementary
collapse, through the existing literal bounded transitivity formula. -/
theorem IsInternalSetElementarySubset.collapseMap_isTransitive_iff
    {X T A : V} (hX : IsInternalSetElementarySubset X T) (hT : IsTransitive T)
    (hA : A ∈ X) :
    IsTransitive (setMembershipCollapseMap X A) ↔ IsTransitive A := by
  have h := hX.collapse_membershipBounded_iff hT isTransitive_membershipBounded
    ![A] (fun i ↦ Fin.cases hA (fun j ↦ Fin.elim0 j) i)
  have hVec : setMembershipCollapseMap X ∘ ![A] = ![setMembershipCollapseMap X A] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rw [hVec] at h
  simpa only [Defined.eval_iff, Matrix.cons_val_zero] using h.symm


/-- Native Def graphs are preserved and reflected by elementary collapse.
Only the two displayed candidates must belong to the elementary subset;
there is no assumption that Def exists locally for every member. -/
theorem IsInternalSetElementarySubset.collapseMap_definablePowerSet_iff
    {X T A D : V} (hX : IsInternalSetElementarySubset X T) (hT : IsTransitive T)
    (hEmpty : (∅ : V) ∈ T) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ T))
    (hAX : A ∈ X) (hDX : D ∈ X) (hA : IsTransitive A) :
    setMembershipCollapseMap X D = definablePowerSet (setMembershipCollapseMap X A) ↔
      D = definablePowerSet A := by
  have hIso := hX.collapse_isClassMembershipIso hT
  have hParams : ∀ i : Fin 2, (![D, A] : Fin 2 → V) i ∈ X :=
    Fin.cases hDX (Fin.cases hAX (fun i ↦ Fin.elim0 i))
  have hImage : ∀ i, (setMembershipCollapseMap X ∘ ![D, A]) i ∈ setMembershipCollapse X :=
    fun i ↦ hIso.mapsTo _ (hParams i)
  have h := hX.collapse_evalInSet_iff hT localDefinablePowerSetFormula ![D, A] hParams
  rw [evalInSet_localDefinablePowerSetFormula hT hClosed hEmpty ![D, A]
    (fun i ↦ hX.1 _ (hParams i)) hA] at h
  have hCollapsedA : IsTransitive ((setMembershipCollapseMap X ∘ ![D, A]) 1) :=
    (hX.collapseMap_isTransitive_iff hT hAX).mpr hA
  rw [hX.collapse_evalInSet_localDefinablePowerSetFormula hT hEmpty hClosed _
    hImage hCollapsedA] at h
  exact h.symm

/-- When A and its native Def are both selected, the canonical collapse
commutes with Def. This is genuine native Def, not externally enumerated
standard syntax. -/
theorem IsInternalSetElementarySubset.collapseMap_definablePowerSet
    {X T A : V} (hX : IsInternalSetElementarySubset X T) (hT : IsTransitive T)
    (hEmpty : (∅ : V) ∈ T) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ T))
    (hAX : A ∈ X) (hA : IsTransitive A) (hDefX : definablePowerSet A ∈ X) :
    setMembershipCollapseMap X (definablePowerSet A) =
      definablePowerSet (setMembershipCollapseMap X A) :=
  (hX.collapseMap_definablePowerSet_iff hT hEmpty hClosed hAX hDefX hA).mpr rfl

/-- Def commutation for elementary subsets of arbitrary limit L stages.
The result does not yet assert that the collapse recognizes all L levels. -/
theorem IsInternalSetElementarySubset.collapseMap_definablePowerSet_of_limit
    {X δ A : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) (hAX : A ∈ X) (hA : IsTransitive A)
    (hDefX : definablePowerSet A ∈ X) :
    setMembershipCollapseMap X (definablePowerSet A) =
      definablePowerSet (setMembershipCollapseMap X A) := by
  obtain ⟨he, hc⟩ :=
    (evalInSet_godelLocalClosureSentence (constructibleHierarchy_isTransitive hδ.1)).mp
      (setModels_godelLocalClosureSentence_constructibleHierarchy_limit hδ)
  exact hX.collapseMap_definablePowerSet (constructibleHierarchy_isTransitive hδ.1)
    he hc hAX hA hDefX

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleLocalHistories -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem constructibleHistory_zero : constructibleHistory (0 : V) = ∅ := by
  apply mem_ext
  intro p
  simp only [mem_constructibleHistory, zero_def, not_mem_empty, false_and, exists_false]

theorem constructibleHistory_succ (α : V) :
    constructibleHistory (succ α) = insert ⟨α,
      constructibleHierarchy α⟩ₖ (constructibleHistory α) := by
  apply mem_ext
  intro p
  simp only [mem_constructibleHistory, mem_succ_iff, mem_insert]
  constructor
  · rintro ⟨β, (rfl | hβ), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨β, hβ, rfl⟩
  · rintro (rfl | ⟨β, hβ, rfl⟩)
    · exact ⟨α, Or.inl rfl, rfl⟩
    · exact ⟨β, Or.inr hβ, rfl⟩

/-- At a limit carrier the domain of the history is recovered from the
ordinals in that carrier. The current limit ordinal is not a parameter. -/
def localConstructibleHistoryRowFormula : Semisentence ℒₛₑₜ 1 :=
  ∃¹ (∃¹ (boundedKPairGraph #2 #1 #0 ⋏
    localConstructibleHierarchyFormula.subst ![#0, #1]))

theorem evalInSet_localConstructibleHistoryRowFormula {M p : V}
    (hM : IsTransitive M) (hp : p ∈ M) :
    evalInSet M ![p] Empty.elim localConstructibleHistoryRowFormula ↔
      ∃ β ∈ M, ∃ Y ∈ M, p = ⟨β, Y⟩ₖ ∧
        evalInSet M ![Y, β] Empty.elim localConstructibleHierarchyFormula := by
  have hPair (β Y : V) (hβ : β ∈ M) (hY : Y ∈ M) :
      evalInSet M (Y :> β :> ![p]) Empty.elim (boundedKPairGraph #2 #1 #0) ↔
        p = ⟨β, Y⟩ₖ := by
    have h := (boundedKPairGraph_membershipBounded
      (#2 : Semiterm ℒₛₑₜ Empty 3) #1 #0).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) (Y :> β :> ![p]) Empty.elim
      (Fin.cases hY (Fin.cases hβ (Fin.cases hp (fun i ↦ Fin.elim0 i))))
      (fun i ↦ nomatch i)
    exact h.trans (eval_boundedKPairGraph_iff #2 #1 #0 (Y :> β :> ![p]) Empty.elim)
  have hValue (β Y : V) (hβ : β ∈ M) (hY : Y ∈ M) :
      evalInSet M (Y :> β :> ![p]) Empty.elim
        (localConstructibleHierarchyFormula.subst ![#0, #1]) ↔
      evalInSet M ![Y, β] Empty.elim localConstructibleHierarchyFormula := by
    have h := evalInSet_closed_subst M localConstructibleHierarchyFormula
      (![#0, #1] : Fin 2 → Semiterm ℒₛₑₜ Empty 3)
      (Y :> β :> ![p])
      (Fin.cases hY (Fin.cases hβ (Fin.cases hp (fun i ↦ Fin.elim0 i))))
    have hVec : (fun i : Fin 2 ↦
        ((![#0, #1] : Fin 2 → Semiterm ℒₛₑₜ Empty 3) i).val (Y :> β :> ![p]) Empty.elim) = ![Y,
          β] := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
    rw [hVec] at h
    exact h
  rw [localConstructibleHistoryRowFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨β, hβ, h⟩
    rw [evalInSet_exs_iff] at h
    obtain ⟨Y, hY, h⟩ := h
    rw [evalInSet_and_iff] at h
    obtain ⟨hpV, hStage⟩ := h
    exact ⟨β, hβ, Y, hY, (hPair β Y hβ hY).mp hpV, (hValue β Y hβ hY).mp hStage⟩
  · rintro ⟨β, hβ, Y, hY, hpV, hStage⟩
    refine ⟨β, hβ, ?_⟩
    rw [evalInSet_exs_iff]
    refine ⟨Y, hY, ?_⟩
    rw [evalInSet_and_iff]
    exact ⟨(hPair β Y hβ hY).mpr hpV, (hValue β Y hβ hY).mpr hStage⟩


/-- The limit step defines the earlier graph over L_alpha without using
alpha as a parameter. The assumptions isolate the two local certificate
properties; the application below discharges them for the fixed formula. -/
private theorem history_mem_limit_from_local_correctness
    (hSound : ∀ δ : V, IsLimitOrdinal δ →
      ∀ Y ∈ constructibleHierarchy δ, ∀ β ∈ constructibleHierarchy δ,
        evalInSet (constructibleHierarchy δ) ![Y, β] Empty.elim localConstructibleHierarchyFormula →
          IsOrdinal β ∧ Y = constructibleHierarchy β)
    (hComplete : ∀ δ : V, IsLimitOrdinal δ → ∀ β ∈ δ,
      constructibleHistory β ∈ constructibleHierarchy δ →
        evalInSet (constructibleHierarchy δ) ![constructibleHierarchy β, β]
          Empty.elim localConstructibleHierarchyFormula) :
    ∀ α : V, IsOrdinal α → ∀ δ : V, IsLimitOrdinal δ → α ∈ δ →
      constructibleHistory α ∈ constructibleHierarchy δ := by
  have hP : ℒₛₑₜ-predicate[V] (fun α : V ↦ ∀ δ : V, IsLimitOrdinal δ →
      α ∈ δ → constructibleHistory α ∈ constructibleHierarchy δ) := by
    zdef
  have hAll : ∀ α : Ordinal V, ∀ δ : V, IsLimitOrdinal δ → α.val ∈ δ →
      constructibleHistory α.val ∈ constructibleHierarchy δ := by
    apply transfinite_induction
      (P := fun α : V ↦ ∀ δ : V, IsLimitOrdinal δ → α ∈ δ →
        constructibleHistory α ∈ constructibleHierarchy δ) hP
    intro α ih δ hδ hαδ
    let := α.ordinal
    let := hδ.1
    have hClosed := constructibleHierarchy_limit_godelClosed hδ
    by_cases hZero : α.val = 0
    · rw [hZero, constructibleHistory_zero]
      have hZeroδ := hδ.omega_subset 0 zero_mem_ω
      simpa only [zero_def] using
        (ordinal_mem_constructibleHierarchy_iff hδ.1 IsOrdinal.zero).mpr hZeroδ
    by_cases hSucc : ∃ β, α.val = succ β
    · obtain ⟨β, hEq⟩ := hSucc
      have hβα : β ∈ α.val := hEq.symm ▸ mem_succ_self β
      have hβOrd := α.ordinal.of_mem hβα
      have hβδ := hδ.1.transitive α.val hαδ β hβα
      have hHist := ih ⟨β, hβOrd⟩ (Ordinal.lt_def.mpr hβα) δ hδ hβδ
      rw [hEq, constructibleHistory_succ]
      exact hClosed.insert
        (hClosed.kpair (ordinal_subset_constructibleHierarchy hδ.1 β hβδ)
          (constructibleHierarchy_mem_of_mem hδ.1 hβδ)) hHist
    have hαLimit : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hZero, fun x hx ↦ by
          let := (α.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hSucc ⟨x, h.symm⟩).elim
          · exact h⟩
    have hEarlier : ∀ β ∈ α.val, constructibleHistory β ∈ constructibleHierarchy α.val :=
      fun β hβ ↦ ih ⟨β, α.ordinal.of_mem hβ⟩ (Ordinal.lt_def.mpr hβ) α.val hαLimit hβ
    have hLocalClosed := constructibleHierarchy_limit_godelClosed hαLimit
    have hSub : constructibleHistory α.val ⊆ constructibleHierarchy α.val := by
      intro p hp
      obtain ⟨β, hβ, rfl⟩ := mem_constructibleHistory.mp hp
      exact hLocalClosed.kpair
        (ordinal_subset_constructibleHierarchy α.ordinal β hβ)
        (constructibleHierarchy_mem_of_mem α.ordinal hβ)
    have hDef : constructibleHistory α.val ∈ definablePowerSet (constructibleHierarchy α.val) := by
      apply mem_definablePowerSet_of_evalInSet localConstructibleHistoryRowFormula ![]
        (fun i ↦ Fin.elim0 i) hSub
      intro p hp
      rw [evalInSet_localConstructibleHistoryRowFormula
        (constructibleHierarchy_isTransitive α.ordinal) hp]
      constructor
      · intro hHist
        obtain ⟨β, hβ, hPair⟩ := mem_constructibleHistory.mp hHist
        exact ⟨β, ordinal_subset_constructibleHierarchy α.ordinal β hβ,
          constructibleHierarchy β, constructibleHierarchy_mem_of_mem α.ordinal hβ, hPair,
          hComplete α.val hαLimit β hβ (hEarlier β hβ)⟩
      · rintro ⟨β, hβ, Y, hY, hPair, hStage⟩
        obtain ⟨hβOrd, hValue⟩ := hSound α.val hαLimit Y hY β hβ hStage
        have hβα := (ordinal_mem_constructibleHierarchy_iff α.ordinal hβOrd).mp hβ
        rw [hValue] at hPair
        exact mem_constructibleHistory.mpr ⟨β, hβα, hPair⟩
    have hNext : constructibleHistory α.val ∈ constructibleHierarchy (succ α.val) := by
      rw [constructibleHierarchy_succ α.ordinal]
      exact hDef
    exact constructibleHierarchy_mono (IsOrdinal.succ (α := α.val)) hδ.1
      (Ordinal.subset_succ_iff.mpr hαδ) _ hNext
  intro α hα δ hδ hαδ
  exact hAll ⟨α, hα⟩ δ hδ hαδ


/-- Every canonical earlier-stage history is a member of any later limit
constructible stage. This is native ordinal induction, including internal
nonstandard ordinals, not an external construction of finite histories. -/
theorem constructibleHistory_mem_constructibleHierarchy_limit {α δ : V}
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) :
    constructibleHistory α ∈ constructibleHierarchy δ := by
  apply history_mem_limit_from_local_correctness ?_ ?_ α (hδ.1.of_mem hαδ) δ hδ hαδ
  · intro γ hγ Y hY β hβ hEval
    obtain ⟨he, hc⟩ :=
      (evalInSet_godelLocalClosureSentence (constructibleHierarchy_isTransitive hγ.1)).mp
        (setModels_godelLocalClosureSentence_constructibleHierarchy_limit hγ)
    exact evalInSet_localConstructibleHierarchyFormula_sound
      (constructibleHierarchy_isTransitive hγ.1) hc he ![Y, β]
      (Fin.cases hY (Fin.cases hβ (fun i ↦ Fin.elim0 i))) hEval
  · intro γ hγ β hβ hHistory
    obtain ⟨he, hc⟩ :=
      (evalInSet_godelLocalClosureSentence (constructibleHierarchy_isTransitive hγ.1)).mp
        (setModels_godelLocalClosureSentence_constructibleHierarchy_limit hγ)
    exact (evalInSet_localConstructibleHierarchyFormula
      (constructibleHierarchy_isTransitive hγ.1) hc he ![constructibleHierarchy β, β]
      (Fin.cases (constructibleHierarchy_mem_of_mem hγ.1 hβ)
        (Fin.cases (ordinal_subset_constructibleHierarchy hγ.1 β hβ)
          (fun i ↦ Fin.elim0 i))) hHistory).mpr ⟨hγ.1.of_mem hβ, rfl⟩

/-- Explicit history closure is an adequate condition for exact local
hierarchy recognition. This theorem imposes no local ZF model structure. -/
theorem evalInSet_localConstructibleHierarchyFormula_of_historyClosed {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M)
    (hHistories : ∀ α ∈ M, IsOrdinal α → constructibleHistory α ∈ M)
    (w : Fin 2 → V) (hw : ∀ i, w i ∈ M) :
    evalInSet M w Empty.elim localConstructibleHierarchyFormula ↔
      IsOrdinal (w 1) ∧ w 0 = constructibleHierarchy (w 1) := by
  constructor
  · exact evalInSet_localConstructibleHierarchyFormula_sound hTrans hClosed hEmpty w hw
  · intro h
    exact (evalInSet_localConstructibleHierarchyFormula hTrans hClosed hEmpty w hw
      (hHistories (w 1) (hw 1) h.1)).mpr h

/-- A fixed actual hierarchy formula computes the original native L
stages correctly inside every limit L stage, including L_omega. No whole
omega hull, local ZF axioms, or object-level Choice is used. -/
theorem evalInSet_localConstructibleHierarchyFormula_constructibleHierarchy_limit
    {δ : V} (hδ : IsLimitOrdinal δ) (w : Fin 2 → V)
    (hw : ∀ i, w i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) w Empty.elim localConstructibleHierarchyFormula ↔
      IsOrdinal (w 1) ∧ w 0 = constructibleHierarchy (w 1) := by
  obtain ⟨he, hc⟩ :=
    (evalInSet_godelLocalClosureSentence (constructibleHierarchy_isTransitive hδ.1)).mp
      (setModels_godelLocalClosureSentence_constructibleHierarchy_limit hδ)
  apply evalInSet_localConstructibleHierarchyFormula_of_historyClosed
    (constructibleHierarchy_isTransitive hδ.1) hc he ?_ w hw
  intro α hαM hα
  exact constructibleHistory_mem_constructibleHierarchy_limit hδ
    ((ordinal_mem_constructibleHierarchy_iff hδ.1 hα).mp hαM)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleCondensation -/

namespace FFL.FirstOrder.SetTheory
section

/-- A finite fixed sentence asking for every local ordinal's L stage.
Its interpretation is local; soundness will identify its witnesses. -/
def localConstructibleStageClosureSentence : Sentence ℒₛₑₜ :=
  ∀¹ ((∼ IsOrdinal.dfn) ⋎ (∃¹ localConstructibleHierarchyFormula))

/-- A finite fixed sentence saying that local L stages cover the carrier. -/
def localConstructibleCoverageSentence : Sentence ℒₛₑₜ :=
  ∀¹ (∃¹ (∃¹ (.rel Language.Set.Rel.mem ![#2, #0] ⋏
    localConstructibleHierarchyFormula.subst ![#0, #1])))

variable {V : Type*} [SetStructure V]

private theorem condensation_notOrdinal {M α : V} (hM : IsTransitive M) (hα : α ∈ M) :
    evalInSet M ![α] Empty.elim (∼ IsOrdinal.dfn) ↔ ¬IsOrdinal α := by
  have h := isOrdinal_membershipBounded.neg.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) ![α] Empty.elim
    (Fin.cases hα (fun j ↦ Fin.elim0 j)) (fun j ↦ nomatch j)
  exact h.trans (by
    simp only [LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq,
      Defined.eval_iff, Matrix.cons_val_zero])

private theorem condensation_stageClosure_raw {M : V} (hM : IsTransitive M) :
    setModelsSentence M localConstructibleStageClosureSentence ↔
      ∀ α ∈ M, ¬IsOrdinal α ∨ ∃ Y ∈ M,
        evalInSet M ![Y, α] Empty.elim localConstructibleHierarchyFormula := by
  rw [setModelsSentence, localConstructibleStageClosureSentence, evalInSet_all_iff]
  apply forall_congr' (fun α ↦ imp_congr_right (fun hα ↦ ?_))
  rw [evalInSet_or_iff, condensation_notOrdinal hM hα]
  rfl

private theorem condensation_coverage_raw_aux (M : V) (ψ : Semisentence ℒₛₑₜ 2) :
    evalInSet M ![] Empty.elim
      (∀¹ (∃¹ (∃¹ (.rel Language.Set.Rel.mem ![#2, #0] ⋏ ψ.subst ![#0, #1])))) ↔
      ∀ x ∈ M, ∃ α ∈ M, ∃ Y ∈ M, x ∈ Y ∧
        evalInSet M ![Y, α] Empty.elim ψ := by
  simp only [evalInSet_all_iff, evalInSet_exs_iff]
  apply forall_congr' (fun x ↦ imp_congr_right (fun hx ↦ ?_))
  apply exists_congr (fun α ↦ and_congr_right (fun hα ↦ ?_))
  apply exists_congr (fun Y ↦ and_congr_right (fun hY ↦ ?_))
  rw [evalInSet_and_iff, evalInSet_rel_iff,
    evalInSet_closed_subst M _ _ _
      (Fin.cases hY (Fin.cases hα (Fin.cases hx (fun i ↦ Fin.elim0 i))))]
  have hValues : (fun i : Fin 2 ↦
      ((![#0, #1] : Fin 2 → Semiterm ℒₛₑₜ Empty 3) i).val ![Y, α, x] Empty.elim) =
        ![Y, α] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun j ↦ Fin.elim0 j)) i
  rw [hValues]
  rfl

private theorem condensation_coverage_raw {M : V} :
    setModelsSentence M localConstructibleCoverageSentence ↔
      ∀ x ∈ M, ∃ α ∈ M, ∃ Y ∈ M, x ∈ Y ∧
        evalInSet M ![Y, α] Empty.elim localConstructibleHierarchyFormula :=
  condensation_coverage_raw_aux M localConstructibleHierarchyFormula

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Sound local hierarchy witnesses suffice to recognize ambient stage
closure. Completeness of that checker inside M, or a ZF model structure
on M, is not assumed. -/
theorem isConstructibleStageClosed_of_localSentences {M : V}
    (hTrans : IsTransitive M) (hClosed : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M)
    (hStage : setModelsSentence M localConstructibleStageClosureSentence)
    (hCoverage : setModelsSentence M localConstructibleCoverageSentence) :
    IsConstructibleStageClosed M := by
  have hs := (condensation_stageClosure_raw hTrans).mp hStage
  have hc := condensation_coverage_raw.mp hCoverage
  constructor
  · intro α hαM hα
    rcases hs α hαM with hn | ⟨Y, hYM, hEval⟩
    · exact False.elim (hn hα)
    · have hSound := evalInSet_localConstructibleHierarchyFormula_sound
        hTrans hClosed hEmpty ![Y, α]
        (Fin.cases hYM (Fin.cases hαM (fun i ↦ Fin.elim0 i))) hEval
      change IsOrdinal α ∧ Y = constructibleHierarchy α at hSound
      exact hSound.2 ▸ hYM
  · intro x hx
    obtain ⟨α, hαM, Y, hYM, hxY, hEval⟩ := hc x hx
    have hSound := evalInSet_localConstructibleHierarchyFormula_sound
      hTrans hClosed hEmpty ![Y, α]
      (Fin.cases hYM (Fin.cases hαM (fun i ↦ Fin.elim0 i))) hEval
    change IsOrdinal α ∧ Y = constructibleHierarchy α at hSound
    exact ⟨α, hαM, hSound.1, hSound.2 ▸ hxY⟩

theorem setModels_localConstructibleStageClosureSentence_limit {δ : V}
    (hδ : IsLimitOrdinal δ) :
    setModelsSentence (constructibleHierarchy δ) localConstructibleStageClosureSentence := by
  apply (condensation_stageClosure_raw (constructibleHierarchy_isTransitive hδ.1)).mpr
  intro α hαM
  by_cases hα : IsOrdinal α
  · right
    have hY := (isConstructibleStageClosed_limit hδ).1 α hαM hα
    refine ⟨constructibleHierarchy α, hY, ?_⟩
    exact (evalInSet_localConstructibleHierarchyFormula_constructibleHierarchy_limit hδ
      ![constructibleHierarchy α, α]
      (Fin.cases hY (Fin.cases hαM (fun i ↦ Fin.elim0 i)))).mpr ⟨hα, rfl⟩
  · exact Or.inl hα

theorem setModels_localConstructibleCoverageSentence_limit {δ : V}
    (hδ : IsLimitOrdinal δ) :
    setModelsSentence (constructibleHierarchy δ) localConstructibleCoverageSentence := by
  apply condensation_coverage_raw.mpr
  intro x hx
  obtain ⟨α, hαM, hα, hxα⟩ := (isConstructibleStageClosed_limit hδ).2 x hx
  have hY := (isConstructibleStageClosed_limit hδ).1 α hαM hα
  refine ⟨α, hαM, constructibleHierarchy α, hY, hxα, ?_⟩
  exact (evalInSet_localConstructibleHierarchyFormula_constructibleHierarchy_limit hδ
    ![constructibleHierarchy α, α]
    (Fin.cases hY (Fin.cases hαM (fun i ↦ Fin.elim0 i)))).mpr ⟨hα, rfl⟩

/-- Transfer of two fixed actual sentences supplies the ambient stage
closure of the collapse. Only soundness, not local completeness, is used
on the target of the collapse. -/
theorem IsInternalSetElementarySubset.collapse_isConstructibleStageClosed
    {X δ : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) : IsConstructibleStageClosed (setMembershipCollapse X) := by
  have hA := constructibleHierarchy_isTransitive hδ.1
  obtain ⟨he, hc⟩ := hX.collapse_godelClosed_of_constructibleHierarchy_limit hδ
  apply isConstructibleStageClosed_of_localSentences (setMembershipCollapse_isTransitive X) hc he
  · exact (hX.collapse_setModelsSentence_iff hA localConstructibleStageClosureSentence).mp
      (setModels_localConstructibleStageClosureSentence_limit hδ)
  · exact (hX.collapse_setModelsSentence_iff hA localConstructibleCoverageSentence).mp
      (setModels_localConstructibleCoverageSentence_limit hδ)

theorem IsInternalSetElementarySubset.collapse_eq_constructibleHierarchy_ordinalPart
    {X δ : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) :
    setMembershipCollapse X = constructibleHierarchy (ordinalPart (setMembershipCollapse X)) :=
  (hX.collapse_isConstructibleStageClosed hδ).eq_constructibleHierarchy
    (setMembershipCollapse_isTransitive X)

/-- Set-sized condensation with the canonical collapse and the original
index bound. Both indices are genuine native ordinals, without Choice. -/
theorem IsInternalSetElementarySubset.collapse_exists_limit_constructibleHierarchy
    {X δ : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) :
    ∃ β : V, IsLimitOrdinal β ∧ β ⊆ δ ∧ setMembershipCollapse X = constructibleHierarchy β := by
  have hClosed := hX.collapse_isConstructibleStageClosed hδ
  have hTrans := setMembershipCollapse_isTransitive X
  have hEq := hX.collapse_eq_constructibleHierarchy_ordinalPart hδ
  have hNonzero : ordinalPart (setMembershipCollapse X) ≠ (0 : V) := by
    intro hz
    have he := (hX.collapse_godelClosed_of_constructibleHierarchy_limit hδ).1
    rw [hz, constructibleHierarchy_zero] at hEq
    exact not_mem_empty (hEq ▸ he)
  exact ⟨ordinalPart (setMembershipCollapse X),
    (hClosed.height_zero_or_limit hTrans).resolve_left hNonzero,
    hX.collapse_ordinalPart_subset_constructibleHierarchy hδ.1, hEq⟩

/-- Condensation for arbitrary limit constructible stages: every native
elementary subset is canonically membership-isomorphic to an earlier
limit stage. No local-stage ZF model or axiom of choice is assumed. -/
theorem constructible_condensation {X δ : V} (hδ : IsLimitOrdinal δ)
    (hX : IsInternalSetElementarySubset X (constructibleHierarchy δ)) :
    ∃ β : V, IsLimitOrdinal β ∧ β ⊆ δ ∧
      setMembershipCollapse X = constructibleHierarchy β ∧
      IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
        (fun y : V ↦ y ∈ constructibleHierarchy β) (setMembershipCollapseMap X) := by
  obtain ⟨β, hβ, hβδ, hEq⟩ := hX.collapse_exists_limit_constructibleHierarchy hδ
  refine ⟨β, hβ, hβδ, hEq, ?_⟩
  rw [← hEq]
  exact hX.collapse_isClassMembershipIso (constructibleHierarchy_isTransitive hδ.1)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleCondensationCaptureBounds -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A membership collapse fixes a named subset of a transitive part of its
source. The source itself need not be transitive, or even extensional. -/
theorem setMembershipCollapseMap_eq_self_of_subset_transitive {H T x : V}
    (hT : IsTransitive T) (hTH : T ⊆ H) (hx : x ∈ H) (hxT : x ⊆ T) :
    setMembershipCollapseMap H x = x := by
  have hFix (y : V) (hy : y ∈ T) : setMembershipCollapseMap H y = y :=
    transitiveCollapse_eq_self_on_transitive_subclass
      (fun z : V ↦ z ∈ H) (fun z : V ↦ z ∈ T) (by zdef) (by zdef)
      (fun a ha b hb ↦ hT.transitive a ha b hb) hTH y hy
  apply mem_ext
  intro z
  rw [mem_setMembershipCollapseMap hx]
  constructor
  · rintro ⟨y, _, hy, rfl⟩
    rwa [hFix y (hxT y hy)]
  · intro hz
    exact ⟨z, hTH z (hxT z hz), hz, (hFix z (hxT z hz)).symm⟩

/-- On an extensional set, the membership collapse preserves cardinality.
Its definable map restricts to an actual bijection, without choice. -/
theorem setMembershipCollapse_cardEQ {H : V}
    (hH : IsExtensionalClass (fun x : V ↦ x ∈ H)) : H ≋ setMembershipCollapse H := by
  let f := classFunctionRestriction (setMembershipCollapseMap H)
    (setMembershipCollapseMap.definable H) H
  have hf : f ∈ setMembershipCollapse H ^ H := by
    simpa only [f, domain_classFunctionRestriction, setMembershipCollapse] using
      (IsFunction.mem_function f)
  apply CardEQ.of_bijective (f := f)
  refine ⟨hf, ?_, rfl⟩
  intro a b z ha hb
  obtain ⟨haH, hza⟩ := kpair_mem_classFunctionRestriction.mp ha
  obtain ⟨hbH, hzb⟩ := kpair_mem_classFunctionRestriction.mp hb
  exact (setMembershipCollapse_isClassMembershipIso H hH).injective a haH b hbH
    (hza.symm.trans hzb)

/-- A small elementary subset of a limit constructible stage collapses to
a stage of index strictly below the Hartogs ordinal of its size bound. -/
theorem IsInternalSetElementarySubset.exists_collapse_stage_mem_hartogs
    {H δ K : V} (hH : IsInternalSetElementarySubset H (constructibleHierarchy δ))
    (hδ : IsLimitOrdinal δ) (hSize : H ≤# K) :
    ∃ β ∈ hartogs K, IsLimitOrdinal β ∧ setMembershipCollapse H = constructibleHierarchy β := by
  obtain ⟨β, hβ, _, he⟩ := hH.collapse_exists_limit_constructibleHierarchy hδ
  have hEq := setMembershipCollapse_cardEQ (hH.isExtensional (constructibleHierarchy_isTransitive
    hδ.1))
  rw [he] at hEq
  have hBound := (cardLE_of_subset (ordinal_subset_constructibleHierarchy hβ.1)).trans
    (hEq.ge.trans hSize)
  exact ⟨β, mem_hartogs_of_isOrdinal hβ.1 hBound, hβ, he⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleCondensationCapture -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every constructible subset of an infinite cardinal already appears
below its successor cardinal. Choice is used to obtain the small
elementary hull, not to collapse it or to bound the collapse height. -/
theorem HasChoice.constructibleSubset_mem_hartogsStage (hAC : HasChoice V)
    {κ x : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hxκ : x ⊆ κ) (hx : IsConstructible x) :
    x ∈ constructibleHierarchy (hartogs κ) := by
  obtain ⟨δ, H, hδ, hH, hκH, hxH, hSize⟩ :=
    exists_small_elementary_constructibleHierarchy_containing hAC hκ hω hx
  obtain ⟨β, hβ, _, he⟩ := hH.exists_collapse_stage_mem_hartogs hδ hSize
  apply constructibleHierarchy_subset_of_mem (hartogs_isOrdinal κ) hβ
  rw [← he]
  exact mem_setMembershipCollapse.mpr ⟨x, hxH,
    setMembershipCollapseMap_eq_self_of_subset_transitive hκ.1.toIsTransitive hκH hxH hxκ⟩

end
end FFL.FirstOrder.SetTheory
