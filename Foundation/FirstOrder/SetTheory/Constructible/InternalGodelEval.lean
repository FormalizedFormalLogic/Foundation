module

public import Foundation.FirstOrder.SetTheory.Constructible.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Constructible.GodelOperations
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelSyntax
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Mathlib.Tactic.FinCases

/-!
# Internal Gödel Satisfaction Compilation and Separation

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalGodelGenerationClosure -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem generation_opcode (i : Fin 5) : ((i : ℕ) : V) ∈ (5 : V) :=
  (SetSyntaxQuotation.natCode_mem_iff i 5).mpr i.isLt

/-- Native generated objects are closed under each binary opcode.
The two expressions are reindexed into a common native parameter context,
so no external bound on their arities or depths is assumed. -/
theorem IsInternalGodelGenerated.binary {A B C o : V}
    (hB : IsInternalGodelGenerated A B) (hC : IsInternalGodelGenerated A C)
    (ho : o ∈ (5 : V)) :
    IsInternalGodelGenerated A (internalGodelBinaryValue o B C) := by
  obtain ⟨n, v, c, hv, hc, rfl⟩ := hB
  obtain ⟨m, w, d, hw, hd, rfl⟩ := hC
  obtain ⟨k, u, ρ, χ, hu, hρ, hχ, hρValues, hχValues⟩ := hv.amalgamate_godelInputs hw
  refine ⟨k, u, internalGodelBinary o (internalGodelReindex ρ c) (internalGodelReindex χ d),
    hu, isInternalGodelExpression_binary_iff.mpr
      ⟨ho, hc.reindex (ω_succ_closed hu.1) hρ, hd.reindex (ω_succ_closed hu.1) hχ⟩, ?_⟩
  rw [internalGodelEval_binary,
    hc.eval_reindex (fun i hi ↦ (hρValues i hi).symm),
    hd.eval_reindex (fun i hi ↦ (hχValues i hi).symm)]

/-- Unary operations retain the same native parameter context. -/
theorem IsInternalGodelGenerated.unary {A B o : V}
    (hB : IsInternalGodelGenerated A B) (ho : o ∈ (5 : V)) :
    IsInternalGodelGenerated A (internalGodelUnaryValue o B) := by
  obtain ⟨n, v, c, hv, hc, rfl⟩ := hB
  exact ⟨n, v, internalGodelUnary o c, hv,
    isInternalGodelExpression_unary_iff.mpr ⟨ho, hc⟩,
    (internalGodelEval_unary _ _ _).symm⟩

theorem IsInternalGodelGenerated.doubleton {A B C : V}
    (hB : IsInternalGodelGenerated A B) (hC : IsInternalGodelGenerated A C) :
    IsInternalGodelGenerated A (SetTheory.doubleton B C) := by
  simpa using hB.binary hC (generation_opcode 0)

theorem IsInternalGodelGenerated.prod {A B C : V}
    (hB : IsInternalGodelGenerated A B) (hC : IsInternalGodelGenerated A C) :
    IsInternalGodelGenerated A (B ×ˢ C) := by
  simpa using hB.binary hC (generation_opcode 1)

theorem IsInternalGodelGenerated.membershipRestriction {A B C : V}
    (hB : IsInternalGodelGenerated A B) (hC : IsInternalGodelGenerated A C) :
    IsInternalGodelGenerated A (SetTheory.membershipRestriction B C) := by
  simpa using hB.binary hC (generation_opcode 2)

theorem IsInternalGodelGenerated.diff {A B C : V}
    (hB : IsInternalGodelGenerated A B) (hC : IsInternalGodelGenerated A C) :
    IsInternalGodelGenerated A (B \ C) := by
  simpa using hB.binary hC (generation_opcode 3)

theorem IsInternalGodelGenerated.inter {A B C : V}
    (hB : IsInternalGodelGenerated A B) (hC : IsInternalGodelGenerated A C) :
    IsInternalGodelGenerated A (B ∩ C) := by
  simpa using hB.binary hC (generation_opcode 4)

theorem IsInternalGodelGenerated.sUnion {A B : V}
    (hB : IsInternalGodelGenerated A B) :
    IsInternalGodelGenerated A (⋃ˢ B) := by
  simpa using hB.unary (generation_opcode 0)

theorem IsInternalGodelGenerated.domain {A B : V}
    (hB : IsInternalGodelGenerated A B) :
    IsInternalGodelGenerated A (SetTheory.domain B) := by
  simpa using hB.unary (generation_opcode 1)

theorem IsInternalGodelGenerated.inverse {A B : V}
    (hB : IsInternalGodelGenerated A B) :
    IsInternalGodelGenerated A (SetTheory.inverse B) := by
  simpa using hB.unary (generation_opcode 2)

theorem IsInternalGodelGenerated.tripleCycle {A B : V}
    (hB : IsInternalGodelGenerated A B) :
    IsInternalGodelGenerated A (SetTheory.tripleCycle B) := by
  simpa using hB.unary (generation_opcode 3)

theorem IsInternalGodelGenerated.tripleSwap {A B : V}
    (hB : IsInternalGodelGenerated A B) :
    IsInternalGodelGenerated A (SetTheory.tripleSwap B) := by
  simpa using hB.unary (generation_opcode 4)

/-- The complete native generated class is closed under exactly the ten
Gödel operations. This is not merely closure of externally quoted terms. -/
theorem internallyGodelGenerated_closed (A : V) :
    IsClosedUnderGodelOperations (IsInternalGodelGenerated A) :=
  ⟨IsInternalGodelGenerated.doubleton, IsInternalGodelGenerated.prod,
    IsInternalGodelGenerated.membershipRestriction, IsInternalGodelGenerated.diff,
    IsInternalGodelGenerated.inter, IsInternalGodelGenerated.sUnion,
    IsInternalGodelGenerated.domain, IsInternalGodelGenerated.inverse,
    IsInternalGodelGenerated.tripleCycle, IsInternalGodelGenerated.tripleSwap⟩

/-- Each individual parameter is a native generated value. -/
theorem internallyGodelGenerated_of_mem {A a : V} (ha : a ∈ A) :
    IsInternalGodelGenerated A a :=
  (externallyGodelGenerated_of_mem ha).internallyGenerated

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelInputTerms -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The distinguished input is the carrier free name; all other inputs
are the original parameter variables after the distinguished value variable.
No expression code or evaluation graph is introduced as a parameter. -/
noncomputable def internalGodelInputTerm (i : V) : V := by
  classical
  exact if i = (0 : V) then internalSetFvar (0 : V) else internalSetBvar i

instance internalGodelInputTerm.definable : ℒₛₑₜ-function₁[V] internalGodelInputTerm := by
  have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i = (0 : V) ∧ z = internalSetFvar (0 : V)) ∨
      (i ≠ (0 : V) ∧ z = internalSetBvar i)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = internalGodelInputTerm (v 1) ↔ _
  unfold internalGodelInputTerm
  split_ifs <;> simp_all

noncomputable def internalGodelInputTerms (n : V) : V :=
  classFunctionRestriction internalGodelInputTerm (by zdef) (succ n)

instance internalGodelInputTerms.definable : ℒₛₑₜ-function₁[V] internalGodelInputTerms := by
  have hd : ℒₛₑₜ-relation[V] (fun f n ↦
    ∀ p, p ∈ f ↔ ∃ i ∈ succ n, p = ⟨i, internalGodelInputTerm i⟩ₖ) := by zdef
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalGodelInputTerms, mem_classFunctionRestriction]
  rfl

theorem internalGodelInputTerms_value {n i : V} (hi : i ∈ succ n) :
    (internalGodelInputTerms n) ‘ i = internalGodelInputTerm i := by
  unfold internalGodelInputTerms
  exact value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩)

theorem internalGodelInputTerms_mem_function {n : V} (hn : n ∈ (ω : V)) :
    internalGodelInputTerms n ∈ internalSetTerms ({0} : V) (succ n) ^ succ n := by
  have hTerm (i : V) (hi : i ∈ succ n) :
      IsInternalSetTerm ({0} : V) (succ n) (internalGodelInputTerm i) := by
    unfold internalGodelInputTerm
    split_ifs
    · exact isInternalSetTerm_fvar_iff.mpr ⟨ω_succ_closed hn, mem_singleton_iff.mpr rfl⟩
    · exact isInternalSetTerm_bvar_iff.mpr ⟨ω_succ_closed hn, hi⟩
  apply mem_function.intro
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_classFunctionRestriction.mp hp
    exact kpair_mem_iff.mpr ⟨hi, mem_internalSetTerms.mpr (hTerm i hi)⟩
  · intro i hi
    refine ⟨internalGodelInputTerm i, kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩, ?_⟩
    intro y hy
    exact (kpair_mem_classFunctionRestriction.mp hy).2

/-- The input tuple lives in any larger carrier containing the original
carrier as an element and containing all its members. -/
theorem internalGodelInputAssignment_valid_in {A M n v : V}
    (hv : IsInternalAssignment A n v) (hA : A ∈ M) (hAM : A ⊆ M) :
    IsInternalAssignment M (succ n) (internalGodelInputAssignment A n v) := by
  apply (internalGodelInputAssignment_valid hv).mono_carrier
  intro x hx
  rcases mem_union_iff.mp hx with hx | hx
  · exact hAM x hx
  · exact (mem_singleton_iff.mp hx) ▸ hA

/-- Evaluating the carrier-hole input terms gives exactly the old native
input assignment, including internally nonstandard parameter arities. -/
theorem internalGodelInputTerms_values {A M n v x η : V}
    (hv : IsInternalAssignment A n v) (hx : x ∈ A) (hAM : A ⊆ M)
    (hη : η ∈ M ^ ({0} : V)) (hCarrier : η ‘ (0 : V) = A) :
    internalSetSubstitutionValues M η (assignmentPrepend A n x v) (internalGodelInputTerms n) =
      internalGodelInputAssignment A n v := by
  have hA : A ∈ M := hCarrier ▸
    range_subset_of_mem_function hη _ (value_mem_range hη (mem_singleton_iff.mpr rfl))
  have hw := (hv.prepend hx).mono_carrier hAM
  have ht := internalGodelInputTerms_mem_function hv.1
  apply nativeFunction_eq_of_values
    (internalSetSubstitutionValues_mem_function ht hη hw)
    (internalGodelInputAssignment_valid_in hv hA hAM).2
  intro i hi
  rw [internalSetSubstitutionValues_value ht hη hw hi, internalGodelInputTerms_value hi]
  rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j, hj, rfl⟩
  · simp only [internalGodelInputTerm, ite_true, internalSetTermValue_fvar,
      hCarrier, internalGodelInputAssignment_zero hv]
  · have hNonzero : succ j ≠ (0 : V) := by
      intro he
      have h := mem_succ_self j
      rw [he, zero_def] at h
      exact not_mem_empty h
    simp only [internalGodelInputTerm, ite_eq_right hNonzero, internalSetTermValue_bvar,
      assignmentPrepend_succ hv hx hj, internalGodelInputAssignment_succ hv hj]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelLocalEvaluation -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}

def boundedGodelVarConstructor (c i : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedPairComponents c (boundedNumeralGraph 0 #0 ⋏
    .rel Language.Set.Rel.eq ![#1, boundedLiftTerm 2 i])

def boundedGodelBinaryConstructor (j : Fin 5) (c p q : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedPairComponents c (boundedNumeralGraph 1 #0 ⋏
    boundedPairComponents #1 (boundedNumeralGraph j.val #0 ⋏
      boundedKPairGraph #1 (boundedLiftTerm 4 p) (boundedLiftTerm 4 q)))

def boundedGodelUnaryConstructor (j : Fin 5) (c p : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedPairComponents c (boundedNumeralGraph 2 #0 ⋏
    boundedPairComponents #1 (boundedNumeralGraph j.val #0 ⋏
      .rel Language.Set.Rel.eq ![#1, boundedLiftTerm 4 p]))

theorem boundedGodelVarConstructor_membershipBounded (c i : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelVarConstructor c i) :=
  boundedPairComponents_membershipBounded c
    (.and (boundedNumeralGraph_membershipBounded _ _) (.rel _ _))

theorem boundedGodelBinaryConstructor_membershipBounded (j : Fin 5)
    (c p q : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedGodelBinaryConstructor j c p q) :=
  boundedPairComponents_membershipBounded c
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedPairComponents_membershipBounded #1
        (.and (boundedNumeralGraph_membershipBounded _ _) (boundedKPairGraph_membershipBounded _
          _ _))))

theorem boundedGodelUnaryConstructor_membershipBounded (j : Fin 5)
    (c p : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedGodelUnaryConstructor j c p) :=
  boundedPairComponents_membershipBounded c
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedPairComponents_membershipBounded #1
        (.and (boundedNumeralGraph_membershipBounded _ _) (.rel _ _))))

section ConstructorSemantics
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedGodelVarConstructor (c i : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelVarConstructor c i) ↔
      c.val e ε = internalGodelVar (i.val e ε) := by
  have hLift (a b : V) : (boundedLiftTerm 2 i).val (a :> b :> e) ε = i.val e ε :=
    eval_boundedLiftTerm 2 ![a, b] e ε i
  simp only [boundedGodelVarConstructor, eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and, eval_boundedNumeralGraph_iff,
    Semiformula.eval_rel₂, Semiterm.val_bvar, Matrix.cons_val_zero, hLift]
  simp [internalGodelVar, rel_eq_iff]

theorem eval_boundedGodelBinaryConstructor (j : Fin 5) (c p q : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelBinaryConstructor j c p q) ↔
      c.val e ε = internalGodelBinary (j.val : V) (p.val e ε) (q.val e ε) := by
  have hLift (a b d r : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 4 t).val (a :> b :> d :> r :> e) ε = t.val e ε :=
    eval_boundedLiftTerm 4 ![a, b, d, r] e ε t
  simp only [boundedGodelBinaryConstructor, eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and, eval_boundedNumeralGraph_iff,
    eval_boundedKPairGraph_iff, Semiterm.val_bvar, Matrix.cons_val_zero, hLift]
  simp [internalGodelBinary]

theorem eval_boundedGodelUnaryConstructor (j : Fin 5) (c p : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelUnaryConstructor j c p) ↔
      c.val e ε = internalGodelUnary (j.val : V) (p.val e ε) := by
  have hLift (a b d r : V) :
      (boundedLiftTerm 4 p).val (a :> b :> d :> r :> e) ε = p.val e ε :=
    eval_boundedLiftTerm 4 ![a, b, d, r] e ε p
  simp only [boundedGodelUnaryConstructor, eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and, eval_boundedNumeralGraph_iff,
    Semiformula.eval_rel₂, Semiterm.val_bvar, Matrix.cons_val_zero, hLift]
  simp [internalGodelUnary, rel_eq_iff]

theorem internalGodelBinaryValue_fin (j : Fin 5) (x y : V) :
    internalGodelBinaryValue (j.val : V) x y = godelBinaryOperation j x y := by
  fin_cases j <;> simp [godelBinaryOperation]

theorem internalGodelUnaryValue_fin (j : Fin 5) (x : V) :
    internalGodelUnaryValue (j.val : V) x = godelUnaryOperation j x := by
  fin_cases j <;> simp [godelUnaryOperation]

end ConstructorSemantics

private theorem localEvaluationDisj_bounded {m : ℕ} (p : Fin m → Semiformula ℒₛₑₜ ξ n)
    (hp : ∀ i, IsMembershipBounded (p i)) : IsMembershipBounded (Matrix.disj p) := by
  induction m with
  | zero => exact .falsum
  | succ m ih => exact .or (hp 0) (ih (fun i ↦ p i.succ) (fun i ↦ hp i.succ))

/-- A literal bounded sparse evaluation row. The function rows supply
child values, while fixed finite label disjunctions choose the ten actual
primitive graph formulas. No rank, hierarchy, or grammar graph is called. -/
def boundedInternalGodelEvaluationRow (y c N e D f B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBex N (boundedGodelVarConstructor (Rew.bShift c) #0 ⋏
    boundedValueGraph (Rew.bShift y) (Rew.bShift e) #0) ⋎
  ((Matrix.disj fun j : Fin 5 ↦ membershipBex D (membershipBex (Rew.bShift D)
    (membershipBex (boundedLiftTerm 2 B) (membershipBex (boundedLiftTerm 3 B)
      (boundedGodelBinaryConstructor j (boundedLiftTerm 4 c) #3 #2 ⋏
        (boundedPairMemGraph (boundedLiftTerm 4 f) #3 #1 ⋏
          (boundedPairMemGraph (boundedLiftTerm 4 f) #2 #0 ⋏
            boundedGodelBinaryGraph j (boundedLiftTerm 4 y) #1 #0))))))) ⋎
  (Matrix.disj fun j : Fin 5 ↦ membershipBex D (membershipBex (Rew.bShift B)
    (boundedGodelUnaryConstructor j (boundedLiftTerm 2 c) #1 ⋏
      (boundedPairMemGraph (boundedLiftTerm 2 f) #1 #0 ⋏
        boundedGodelUnaryGraph j (boundedLiftTerm 2 y) #0)))))

theorem boundedInternalGodelEvaluationRow_membershipBounded
    (y c N e D f B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalGodelEvaluationRow y c N e D f B) :=
  .or (.bex N (.and (boundedGodelVarConstructor_membershipBounded _ _)
    (boundedValueGraph_membershipBounded _ _ _)))
    (.or (localEvaluationDisj_bounded _ (fun j ↦ .bex D (.bex _ (.bex _ (.bex _
      (.and (boundedGodelBinaryConstructor_membershipBounded j _ _ _)
        (.and (boundedPairMemGraph_membershipBounded _ _ _)
          (.and (boundedPairMemGraph_membershipBounded _ _ _)
            (boundedGodelBinaryGraph_membershipBounded j _ _ _)))))))))
      (localEvaluationDisj_bounded _ (fun j ↦ .bex D (.bex _
        (.and (boundedGodelUnaryConstructor_membershipBounded j _ _)
          (.and (boundedPairMemGraph_membershipBounded _ _ _)
            (boundedGodelUnaryGraph_membershipBounded j _ _)))))))

section RowSemantics
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem evaluationRow_fin (N e D f c y : V) :
    InternalGodelEvaluationRow N e D f c y ↔
      (∃ i ∈ N, c = internalGodelVar i ∧ y = e ‘ i) ∨
      (∃ j : Fin 5, ∃ p ∈ D, ∃ q ∈ D,
        c = internalGodelBinary (j.val : V) p q ∧
          y = godelBinaryOperation j (f ‘ p) (f ‘ q)) ∨
      (∃ j : Fin 5, ∃ p ∈ D, c = internalGodelUnary (j.val : V) p ∧
        y = godelUnaryOperation j (f ‘ p)) := by
  constructor
  · rintro (hv | ⟨o, ho, p, hp, q, hq, hc, hy⟩ | ⟨o, ho, p, hp, hc, hy⟩)
    · exact Or.inl hv
    · obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      exact Or.inr (Or.inl ⟨j, p, hp, q, hq, hc,
        by simpa only [internalGodelBinaryValue_fin] using hy⟩)
    · obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      exact Or.inr (Or.inr ⟨j, p, hp, hc, by simpa only [internalGodelUnaryValue_fin] using hy⟩)
  · rintro (hv | ⟨j, p, hp, q, hq, hc, hy⟩ | ⟨j, p, hp, hc, hy⟩)
    · exact Or.inl hv
    · exact Or.inr (Or.inl ⟨(j.val : V), (mem_natCast_iff_exists_fin 5 _).mpr ⟨j, rfl⟩,
        p, hp, q, hq, hc, by simpa only [internalGodelBinaryValue_fin] using hy⟩)
    · exact Or.inr (Or.inr ⟨(j.val : V), (mem_natCast_iff_exists_fin 5 _).mpr ⟨j, rfl⟩,
        p, hp, hc, by simpa only [internalGodelUnaryValue_fin] using hy⟩)

theorem eval_boundedInternalGodelEvaluationRow
    (y c N e D f B : Semiterm ℒₛₑₜ ξ n) (w : Fin n → V) (ε : ξ → V)
    (hf : f.val w ε ∈ B.val w ε ^ D.val w ε) :
    Semiformula.Eval (M := V) w ε (boundedInternalGodelEvaluationRow y c N e D f B) ↔
      InternalGodelEvaluationRow (N.val w ε) (e.val w ε) (D.val w ε)
        (f.val w ε) (c.val w ε) (y.val w ε) := by
  have hLift2 (a b : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 2 t).val (a :> b :> w) ε = t.val w ε :=
    eval_boundedLiftTerm 2 ![a, b] w ε t
  have hLift3 (a b d : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 3 t).val (a :> b :> d :> w) ε = t.val w ε :=
    eval_boundedLiftTerm 3 ![a, b, d] w ε t
  have hLift4 (a b d r : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 4 t).val (a :> b :> d :> r :> w) ε = t.val w ε :=
    eval_boundedLiftTerm 4 ![a, b, d, r] w ε t
  have hRaw : Semiformula.Eval (M := V) w ε (boundedInternalGodelEvaluationRow y c N e D f B) ↔
      (∃ i ∈ N.val w ε, c.val w ε = internalGodelVar i ∧ y.val w ε = (e.val w ε) ‘ i) ∨
      (∃ j : Fin 5, ∃ p ∈ D.val w ε, ∃ q ∈ D.val w ε,
        ∃ a ∈ B.val w ε, ∃ b ∈ B.val w ε,
          c.val w ε = internalGodelBinary (j.val : V) p q ∧
          ⟨p, a⟩ₖ ∈ f.val w ε ∧ ⟨q, b⟩ₖ ∈ f.val w ε ∧
          y.val w ε = godelBinaryOperation j a b) ∨
      (∃ j : Fin 5, ∃ p ∈ D.val w ε, ∃ a ∈ B.val w ε,
        c.val w ε = internalGodelUnary (j.val : V) p ∧
          ⟨p, a⟩ₖ ∈ f.val w ε ∧ y.val w ε = godelUnaryOperation j a) := by
    simp only [boundedInternalGodelEvaluationRow, LogicalConnective.HomClass.map_or,
      LogicalConnective.HomClass.map_and, Matrix.disj_hom_prop, eval_membershipBex,
      eval_boundedGodelVarConstructor, eval_boundedValueGraph_iff,
      eval_boundedGodelBinaryConstructor, eval_boundedGodelUnaryConstructor,
      eval_boundedPairMemGraph_iff, eval_boundedGodelBinaryGraph, eval_boundedGodelUnaryGraph,
      hLift2, hLift3, hLift4, Semiterm.val_bShift, Semiterm.val_bvar]
    rfl
  rw [hRaw, evaluationRow_fin]
  constructor
  · rintro (hv | ⟨j, p, hp, q, hq, a, _ha, b, _hb, hc, hpa, hqb, hy⟩ |
      ⟨j, p, hp, a, _ha, hc, hpa, hy⟩)
    · exact Or.inl hv
    · exact Or.inr (Or.inl ⟨j, p, hp, q, hq, hc, by
        rwa [value_eq_of_kpair_mem hf hpa, value_eq_of_kpair_mem hf hqb]⟩)
    · exact Or.inr (Or.inr ⟨j, p, hp, hc, by rwa [value_eq_of_kpair_mem hf hpa]⟩)
  · let := IsFunction.of_mem hf
    rintro (hv | ⟨j, p, hp, q, hq, hc, hy⟩ | ⟨j, p, hp, hc, hy⟩)
    · exact Or.inl hv
    · obtain ⟨a, ha, hpa⟩ := exists_of_mem_function hf p hp
      obtain ⟨b, hb, hqb⟩ := exists_of_mem_function hf q hq
      exact Or.inr (Or.inl ⟨j, p, hp, q, hq, a, ha, b, hb, hc, hpa, hqb, by
        simpa only [value_eq_of_kpair_mem hf hpa, value_eq_of_kpair_mem hf hqb] using hy⟩)
    · obtain ⟨a, ha, hpa⟩ := exists_of_mem_function hf p hp
      exact Or.inr (Or.inr ⟨j, p, hp, a, ha, hc, hpa, by
        simpa only [value_eq_of_kpair_mem hf hpa] using hy⟩)

end RowSemantics

def boundedInternalGodelEvaluationCertificate (N e D B f : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedNaturalGraph N ⋏ (boundedFunctionGraph f D B ⋏
    membershipBall D (membershipBall (Rew.bShift B)
      (boundedPairMemGraph (boundedLiftTerm 2 f) #1 #0 🡒
        boundedInternalGodelEvaluationRow #0 #1 (boundedLiftTerm 2 N)
          (boundedLiftTerm 2 e) (boundedLiftTerm 2 D) (boundedLiftTerm 2 f) (boundedLiftTerm 2 B))))

theorem boundedInternalGodelEvaluationCertificate_membershipBounded
    (N e D B f : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalGodelEvaluationCertificate N e D B f) :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.and (boundedFunctionGraph_membershipBounded _ _ _) (.ball D (.ball _
      ((boundedPairMemGraph_membershipBounded _ _ _).imp
        (boundedInternalGodelEvaluationRow_membershipBounded _ _ _ _ _ _ _)))))

def boundedInternalGodelEvaluationWitness (y e N c D B f : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  .rel Language.Set.Rel.mem ![c, D] ⋏
    (boundedInternalGodelEvaluationCertificate N e D B f ⋏ boundedPairMemGraph f c y)

theorem boundedInternalGodelEvaluationWitness_membershipBounded
    (y e N c D B f : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalGodelEvaluationWitness y e N c D B f) :=
  .and (.rel _ _) (.and (boundedInternalGodelEvaluationCertificate_membershipBounded _ _ _ _ _)
    (boundedPairMemGraph_membershipBounded _ _ _))

/-- The same fixed existential bounded-matrix graph is used in the
universe and in every local transitive carrier. Its inputs are output,
raw environment, native arity, and native expression code. -/
def internalGodelEvaluationFormula : Semisentence ℒₛₑₜ 4 :=
  ∃¹ (∃¹ (∃¹ (boundedInternalGodelEvaluationWitness #3 #4 #5 #6 #2 #1 #0)))

section CertificateSemantics
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalGodelEvaluationCertificate
    (N e D B f : Semiterm ℒₛₑₜ ξ n) (w : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) w ε (boundedInternalGodelEvaluationCertificate N e D B f) ↔
      f.val w ε ∈ B.val w ε ^ D.val w ε ∧
        IsInternalGodelEvaluationGraph (N.val w ε) (e.val w ε) (f.val w ε) := by
  have hLift (c y : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 2 t).val (y :> c :> w) ε = t.val w ε :=
    eval_boundedLiftTerm 2 ![y, c] w ε t
  have hRow (c y : V) (hf : f.val w ε ∈ B.val w ε ^ D.val w ε) :
      Semiformula.Eval (M := V) (y :> c :> w) ε
        (boundedInternalGodelEvaluationRow #0 #1 (boundedLiftTerm 2 N)
          (boundedLiftTerm 2 e) (boundedLiftTerm 2 D) (boundedLiftTerm 2 f) (boundedLiftTerm 2 B)) ↔
        InternalGodelEvaluationRow (N.val w ε) (e.val w ε) (D.val w ε)
          (f.val w ε) c y := by
    have hf' : (boundedLiftTerm 2 f).val (y :> c :> w) ε ∈
        (boundedLiftTerm 2 B).val (y :> c :> w) ε ^
          (boundedLiftTerm 2 D).val (y :> c :> w) ε := by simpa only [hLift] using hf
    simpa only [hLift, Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one] using
      eval_boundedInternalGodelEvaluationRow #0 #1 (boundedLiftTerm 2 N)
        (boundedLiftTerm 2 e) (boundedLiftTerm 2 D) (boundedLiftTerm 2 f) (boundedLiftTerm 2 B)
        (y :> c :> w) ε hf'
  simp only [boundedInternalGodelEvaluationCertificate, LogicalConnective.HomClass.map_and,
    eval_boundedNaturalGraph_iff, eval_boundedFunctionGraph_iff, eval_membershipBall,
    LogicalConnective.HomClass.map_imply, eval_boundedPairMemGraph_iff, hLift,
    Semiterm.val_bShift, Semiterm.val_bvar]
  constructor
  · rintro ⟨hN, hf, hRows⟩
    refine ⟨hf, hN, IsFunction.of_mem hf, ?_⟩
    intro c hc
    have hcD : c ∈ D.val w ε := (domain_eq_of_mem_function hf) ▸ hc
    obtain ⟨y, hy, hcy⟩ := exists_of_mem_function hf c hcD
    have h := (hRow c y hf).mp (hRows c hcD y hy hcy)
    simpa only [domain_eq_of_mem_function hf, value_eq_of_kpair_mem hf hcy] using h
  · rintro ⟨hf, hN, _hFunction, hRows⟩
    refine ⟨hN, hf, ?_⟩
    intro c hc y _hy hcy
    change ⟨c, y⟩ₖ ∈ f.val w ε at hcy
    apply (hRow c y hf).mpr
    have hcDom : c ∈ domain (f.val w ε) := (domain_eq_of_mem_function hf).symm ▸ hc
    have h := hRows c hcDom
    rw [domain_eq_of_mem_function hf, value_eq_of_kpair_mem hf hcy] at h
    exact h

theorem eval_boundedInternalGodelEvaluationWitness
    (y e N c D B f : Semiterm ℒₛₑₜ ξ n) (w : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) w ε (boundedInternalGodelEvaluationWitness y e N c D B f) ↔
      c.val w ε ∈ D.val w ε ∧
        f.val w ε ∈ B.val w ε ^ D.val w ε ∧
        IsInternalGodelEvaluationGraph (N.val w ε) (e.val w ε) (f.val w ε) ∧
        ⟨c.val w ε, y.val w ε⟩ₖ ∈ f.val w ε := by
  rw [boundedInternalGodelEvaluationWitness, LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_and, eval_boundedInternalGodelEvaluationCertificate,
    eval_boundedPairMemGraph_iff]
  change (_ ∧ (_ ∧ _) ∧ _) ↔ _
  tauto

theorem boundedInternalGodelEvaluationWitness_sound
    (y e N c D B f : Semiterm ℒₛₑₜ ξ n) (w : Fin n → V) (ε : ξ → V)
    (h : Semiformula.Eval (M := V) w ε (boundedInternalGodelEvaluationWitness y e N c D B f)) :
    IsInternalGodelExpression (N.val w ε) (c.val w ε) ∧
      y.val w ε = internalGodelEval (e.val w ε) (c.val w ε) := by
  obtain ⟨_hc, _hf, hGraph, hPair⟩ :=
    (eval_boundedInternalGodelEvaluationWitness y e N c D B f w ε).mp h
  exact hGraph.pair_correct hPair

theorem eval_internalGodelEvaluationFormula (w : Fin 4 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) w ε internalGodelEvaluationFormula ↔
      IsInternalGodelExpression (w 2) (w 3) ∧ w 0 = internalGodelEval (w 1) (w 3) := by
  simp only [internalGodelEvaluationFormula, Semiformula.eval_ex,
    eval_boundedInternalGodelEvaluationWitness, Semiterm.val_bvar]
  change (∃ D B f : V, w 3 ∈ D ∧ f ∈ B ^ D ∧
    IsInternalGodelEvaluationGraph (w 2) (w 1) f ∧ ⟨w 3, w 0⟩ₖ ∈ f) ↔ _
  constructor
  · rintro ⟨D, B, f, _hc, _hf, hGraph, hPair⟩
    exact hGraph.pair_correct hPair
  · rintro ⟨hc, hY⟩
    let D := internalGodelEvaluationSupport (w 2) (w 3)
    let f := classFunctionRestriction (internalGodelEval (w 1)) (by zdef) D
    have hPair : ⟨w 3, w 0⟩ₖ ∈ f := kpair_mem_classFunctionRestriction.mpr
      ⟨mem_internalGodelEvaluationSupport.mpr ⟨mem_cumulativeHierarchy_succ_rank _, hc⟩, hY⟩
    refine ⟨domain f, range f, f, mem_domain_of_kpair_mem hPair,
      IsFunction.mem_function f, internalGodelEvaluationSupport_graph hc (w 1), hPair⟩

/-- The fixed existential checker is locally adequate in any transitive
operation-closed set containing zero. Only finite computation graphs
are collected; the local set is not assumed to be a model of ZF. -/
theorem evalInSet_internalGodelEvaluationFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (w : Fin 4 → V) (hw : ∀ i, w i ∈ M)
    (hInputs : ∀ i ∈ w 2, (w 1) ‘ i ∈ M) :
    evalInSet M w Empty.elim internalGodelEvaluationFormula ↔
      IsInternalGodelExpression (w 2) (w 3) ∧ w 0 = internalGodelEval (w 1) (w 3) := by
  have hMatrix (D B f : V) (hD : D ∈ M) (hB : B ∈ M) (hf : f ∈ M) :
      evalInSet M (f :> B :> D :> w) Empty.elim
        (boundedInternalGodelEvaluationWitness #3 #4 #5 #6 #2 #1 #0) ↔
        Semiformula.Eval (M := V) (f :> B :> D :> w) Empty.elim
          (boundedInternalGodelEvaluationWitness #3 #4 #5 #6 #2 #1 #0) := by
    apply (boundedInternalGodelEvaluationWitness_membershipBounded _ _ _ _ _ _ _).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) _ _
    · intro i
      exact Fin.cases hf (fun j ↦ Fin.cases hB (fun k ↦ Fin.cases hD (fun l ↦ hw l) k) j) i
    · intro i
      exact Empty.elim i
  simp only [internalGodelEvaluationFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨D, hD, B, hB, f, hf, hCheck⟩
    exact boundedInternalGodelEvaluationWitness_sound #3 #4 #5 #6 #2 #1 #0
      (f :> B :> D :> w) Empty.elim ((hMatrix D B f hD hB hf).mp hCheck)
  · rintro ⟨hc, hY⟩
    obtain ⟨f, hf, _hfFin, hGraph, hPair⟩ := hc.exists_finite_evaluationGraph_mem hM hEmpty hInputs
    let := hGraph.2.1
    have hD : domain f ∈ M := hM.domain hf
    have hB : range f ∈ M := by simpa only [domain_inverse] using hM.domain (hM.inverse hf)
    refine ⟨domain f, hD, range f, hB, f, hf, (hMatrix _ _ f hD hB hf).mpr ?_⟩
    apply (eval_boundedInternalGodelEvaluationWitness #3 #4 #5 #6 #2 #1 #0
      (f :> range f :> domain f :> w) Empty.elim).mpr
    refine ⟨mem_domain_of_kpair_mem hPair, IsFunction.mem_function f, hGraph, ?_⟩
    change ⟨w 3, w 0⟩ₖ ∈ f
    rw [hY]
    exact hPair

end CertificateSemantics

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelParameterPinning -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Intersect a tuple set with the equality of its next parameter-coordinate
and the corresponding native input. This is a fixed ten-operation template,
not an additional expression constructor. -/
noncomputable def internalGodelPinAt (n i c : V) : V :=
  (godelAtomicSieveExpr (V := V) .eq).internalCode
    ![c, internalGodelCoordinateExpr (succ n) (succ i),
      internalGodelBinary 1 c
        (internalGodelBinary 0 (internalGodelVar (succ i)) (internalGodelVar (succ i)))]

instance internalGodelPinAt.definable : ℒₛₑₜ-function₃[V] internalGodelPinAt := by
  have hf₁ : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 3 → V ↦ internalGodelCoordinateExpr (succ (w 0)) (succ (w 1))) := by
    zdef
  have hf₂ : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 3 → V ↦ internalGodelBinary 1 (w 2)
        (internalGodelBinary 0 (internalGodelVar (succ (w 1))) (internalGodelVar (succ (w 1)))))
          := by
    zdef
  have h := (godelAtomicSieveExpr (V := V) .eq).internalCode_function_definable
    ![(fun w : Fin 3 → V ↦ w 2),
      (fun w : Fin 3 → V ↦ internalGodelCoordinateExpr (succ (w 0)) (succ (w 1))),
      (fun w : Fin 3 → V ↦ internalGodelBinary 1 (w 2)
        (internalGodelBinary 0 (internalGodelVar (succ (w 1))) (internalGodelVar (succ (w 1)))))]
    (Fin.cases (Language.DefinableFunction.projection 2)
      (Fin.cases hf₁ (Fin.cases hf₂ (fun j ↦ Fin.elim0 j))))
  change Language.DefinableFunction ℒₛₑₜ (fun w : Fin 3 → V ↦ internalGodelPinAt (w 0) (w 1) (w 2))
  convert h using 1
  funext w
  apply congrArg (GodelExpr.internalCode (godelAtomicSieveExpr (V := V) .eq))
  funext j
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k ↦ Fin.elim0 k))) j

private theorem pin_zero_mem_succ {n : V} (hn : n ∈ (ω : V)) : (0 : V) ∈ succ n := by
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

private theorem pin_one_subset_succ {n : V} (hn : n ∈ (ω : V)) : (1 : V) ⊆ succ n := by
  intro x hx
  have hx0 : x = (0 : V) := mem_singleton_iff.mp ((one_def (V := V)) ▸ hx)
  simpa only [hx0] using pin_zero_mem_succ hn

private theorem pin_succ_mem_succ {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    succ i ∈ succ n := by
  let := IsOrdinal.nat hn
  let := IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hi)
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hi))

private theorem pin_opcode (i : Fin 5) : ((i : ℕ) : V) ∈ (5 : V) :=
  (SetSyntaxQuotation.natCode_mem_iff i 5).mpr i.isLt

theorem internalGodelPinAt_valid {n i c : V} (hn : n ∈ (ω : V)) (hi : i ∈ n)
    (hc : IsInternalGodelExpression (succ n) c) :
    IsInternalGodelExpression (succ n) (internalGodelPinAt n i c) := by
  have hv : IsInternalGodelExpression (succ n) (internalGodelVar (succ i)) :=
    isInternalGodelExpression_var_iff.mpr ⟨ω_succ_closed hn, pin_succ_mem_succ hn hi⟩
  have hcoord := (internalGodelCoordinateExpr_valid (ω_succ_closed hn)
    (ω_succ_closed (IsOrdinal.ω.transitive _ hn _ hi))).mono_arity
      (ω_succ_closed hn) (pin_one_subset_succ hn)
  have hsingleton : IsInternalGodelExpression (succ n)
      (internalGodelBinary 0 (internalGodelVar (succ i)) (internalGodelVar (succ i))) :=
    isInternalGodelExpression_binary_iff.mpr ⟨pin_opcode 0, hv, hv⟩
  have hconstant := isInternalGodelExpression_binary_iff.mpr ⟨pin_opcode 1, hc, hsingleton⟩
  exact (godelAtomicSieveExpr (V := V) .eq).internalCode_valid _
    (Fin.cases hc (Fin.cases hcoord (Fin.cases hconstant (fun j ↦ Fin.elim0 j))))

theorem mem_eval_internalGodelPinAt {n i c : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) (env : V)
    (hSub : internalGodelEval env c ⊆ internalGodelTupleProduct (succ n) (env ‘ (0 : V))) (z : V) :
    z ∈ internalGodelEval env (internalGodelPinAt n i c) ↔
      z ∈ internalGodelEval env c ∧ internalGodelTupleRead (succ i) z = env ‘ (succ i) := by
  have hcoord (x : V) :
      ⟨z, x⟩ₖ ∈ internalGodelEval env (internalGodelCoordinateExpr (succ n) (succ i)) ↔
        z ∈ internalGodelTupleProduct (succ n) (env ‘ (0 : V)) ∧
          x = internalGodelTupleRead (succ i) z := by
    rw [mem_eval_internalGodelCoordinateExpr (ω_succ_closed hn) (pin_succ_mem_succ hn hi)]
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨rfl, rfl⟩ := kpair_inj h
      exact ⟨ht, rfl⟩
    · rintro ⟨hz, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [internalGodelPinAt, GodelExpr.eval_internalCode]
  have hValues : (fun k : Fin 3 ↦ internalGodelEval env
      (![c, internalGodelCoordinateExpr (succ n) (succ i),
        internalGodelBinary 1 c (internalGodelBinary 0
          (internalGodelVar (succ i)) (internalGodelVar (succ i)))] k)) =
      ![internalGodelEval env c,
        internalGodelEval env (internalGodelCoordinateExpr (succ n) (succ i)),
        internalGodelEval env c ×ˢ ({env ‘ (succ i)} : V)] := by
    funext k
    cases k using Fin.cases with
    | zero => rfl
    | succ k =>
      cases k using Fin.cases with
      | zero => rfl
      | succ k =>
        cases k using Fin.cases with
        | zero =>
          change internalGodelEval env (internalGodelBinary 1 c
            (internalGodelBinary 0 (internalGodelVar (succ i)) (internalGodelVar (succ i)))) = _
          rw [internalGodelEval_binary, internalGodelBinaryValue_one,
            internalGodelEval_binary, internalGodelBinaryValue_zero, internalGodelEval_var]
          congr 1
        | succ k => exact Fin.elim0 k
  rw [hValues, mem_eval_godelAtomicSieveExpr]
  change (z ∈ internalGodelEval env c ∧ ∃ x y,
    ⟨z, x⟩ₖ ∈ internalGodelEval env (internalGodelCoordinateExpr (succ n) (succ i)) ∧
    ⟨z, y⟩ₖ ∈ internalGodelEval env c ×ˢ ({env ‘ (succ i)} : V) ∧ x = y) ↔ _
  simp only [hcoord, kpair_mem_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hz, x, y, ⟨_, hx⟩, ⟨_, hy⟩, hxy⟩
    exact ⟨hz, hx.symm.trans (hxy.trans hy)⟩
  · rintro ⟨hz, heq⟩
    exact ⟨hz, internalGodelTupleRead (succ i) z, env ‘ (succ i),
      ⟨hSub z hz, rfl⟩, ⟨hz, rfl⟩, heq⟩

/-- The loop state stores both the native position and the fully expanded
expression code. No syntax-depth or standardness assumption is made. -/
noncomputable def internalGodelPinStep (n s : V) : V :=
  ⟨succ (kpair.π₁ s), internalGodelPinAt n (kpair.π₁ s) (kpair.π₂ s)⟩ₖ

instance internalGodelPinStep.definable : ℒₛₑₜ-function₂[V] internalGodelPinStep := by
  unfold internalGodelPinStep
  zdef

noncomputable def internalGodelPinState (n i c : V) : V :=
  (omegaClassIteration (internalGodelPinStep n) (by zdef) (⟨(0 : V), c⟩ₖ : V)) ‘ i

instance internalGodelPinState.definable : ℒₛₑₜ-function₃[V] internalGodelPinState := by
  let H : V → V → V := fun n s ↦ omegaClassIteration (internalGodelPinStep n) (by zdef) s
  have hH : ℒₛₑₜ-function₂[V] H :=
    omegaClassIteration_parameter_definable internalGodelPinStep internalGodelPinStep.definable
  let := hH
  change Language.DefinableFunction ℒₛₑₜ
    (fun w : Fin 3 → V ↦ value (H (w 0) (⟨(0 : V), w 2⟩ₖ : V)) (w 1))
  exact Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := H)
      (Language.DefinableFunction.projection 0) (by zdef))
    (Language.DefinableFunction.projection 1)

@[simp] theorem internalGodelPinState_zero (n c : V) :
    internalGodelPinState n (0 : V) c = ⟨(0 : V), c⟩ₖ :=
  (omegaClassIteration_spec (internalGodelPinStep n) (by zdef) _).2.2.1

theorem internalGodelPinState_succ (n c : V) {i : V} (hi : i ∈ (ω : V)) :
    internalGodelPinState n (succ i) c = internalGodelPinStep n (internalGodelPinState n i c) :=
  (omegaClassIteration_spec (internalGodelPinStep n) (by zdef) _).2.2.2 i hi

theorem internalGodelPinState_index (n c : V) {i : V} (hi : i ∈ (ω : V)) :
    kpair.π₁ (internalGodelPinState n i c) = i := by
  have hAll : ∀ i ∈ (ω : V), kpair.π₁ (internalGodelPinState n i c) = i := by
    apply naturalNumber_induction (P := fun i ↦ kpair.π₁ (internalGodelPinState n i c) = i)
      (by zdef)
    · simp only [internalGodelPinState_zero, kpair.π₁_kpair]
    · intro j hj ih
      rw [internalGodelPinState_succ n c hj]
      simp only [internalGodelPinStep, kpair.π₁_kpair, ih]
  exact hAll i hi

noncomputable def internalGodelPinPrefix (n i c : V) : V := kpair.π₂ (internalGodelPinState n i c)

instance internalGodelPinPrefix.definable : ℒₛₑₜ-function₃[V] internalGodelPinPrefix := by
  change Language.DefinableFunction ℒₛₑₜ
    (fun w : Fin 3 → V ↦ kpair.π₂ (internalGodelPinState (w 0) (w 1) (w 2)))
  exact Language.DefinableFunction₁.comp (F := kpair.π₂) internalGodelPinState.definable

@[simp] theorem internalGodelPinPrefix_zero (n c : V) :
    internalGodelPinPrefix n (0 : V) c = c := by
  simp only [internalGodelPinPrefix, internalGodelPinState_zero, kpair.π₂_kpair]

theorem internalGodelPinPrefix_succ (n c : V) {i : V} (hi : i ∈ (ω : V)) :
    internalGodelPinPrefix n (succ i) c =
      internalGodelPinAt n i (internalGodelPinPrefix n i c) := by
  rw [internalGodelPinPrefix, internalGodelPinState_succ n c hi]
  simp only [internalGodelPinStep, kpair.π₂_kpair, internalGodelPinState_index n c hi]
  rfl

theorem internalGodelPinPrefix_valid {n i c : V} (hn : n ∈ (ω : V))
    (hc : IsInternalGodelExpression (succ n) c) (hi : i ∈ (ω : V)) (hin : i ⊆ n) :
    IsInternalGodelExpression (succ n) (internalGodelPinPrefix n i c) := by
  have hAll : ∀ i ∈ (ω : V), i ⊆ n →
      IsInternalGodelExpression (succ n) (internalGodelPinPrefix n i c) := by
    apply naturalNumber_induction (P := fun i ↦ i ⊆ n →
      IsInternalGodelExpression (succ n) (internalGodelPinPrefix n i c)) (by zdef)
    · intro _
      simpa only [internalGodelPinPrefix_zero] using hc
    · intro j hj ih hsub
      have hjn : j ∈ n := hsub j (mem_succ_self j)
      rw [internalGodelPinPrefix_succ n c hj]
      apply internalGodelPinAt_valid hn hjn (ih ?_)
      intro x hx
      exact hsub x (mem_succ_iff.mpr (Or.inr hx))
  exact hAll i hi hin

/-- Exact parameter-pinning semantics for any native finite prefix. -/
theorem mem_eval_internalGodelPinPrefix {n i c : V} (hn : n ∈ (ω : V))
    (hi : i ∈ (ω : V)) (hin : i ⊆ n) (env : V)
    (hSub : internalGodelEval env c ⊆ internalGodelTupleProduct (succ n) (env ‘ (0 : V))) (z : V) :
    z ∈ internalGodelEval env (internalGodelPinPrefix n i c) ↔
      z ∈ internalGodelEval env c ∧
        ∀ j ∈ i, internalGodelTupleRead (succ j) z = env ‘ (succ j) := by
  have hAll : ∀ i ∈ (ω : V), i ⊆ n → ∀ z,
      z ∈ internalGodelEval env (internalGodelPinPrefix n i c) ↔
        z ∈ internalGodelEval env c ∧
          ∀ j ∈ i, internalGodelTupleRead (succ j) z = env ‘ (succ j) := by
    apply naturalNumber_induction (P := fun i ↦ i ⊆ n → ∀ z,
      z ∈ internalGodelEval env (internalGodelPinPrefix n i c) ↔
        z ∈ internalGodelEval env c ∧
          ∀ j ∈ i, internalGodelTupleRead (succ j) z = env ‘ (succ j)) (by zdef)
    · intro _ z
      rw [internalGodelPinPrefix_zero]
      change _ ↔ _ ∧ ∀ j ∈ (∅ : V), _
      exact ⟨fun hz ↦ ⟨hz, fun j hj ↦ False.elim (not_mem_empty hj)⟩, fun hz ↦ hz.1⟩
    · intro j hj ih hsub z
      have hjsub : j ⊆ n := fun x hx ↦ hsub x (mem_succ_iff.mpr (Or.inr hx))
      have hPrev : internalGodelEval env (internalGodelPinPrefix n j c) ⊆
          internalGodelTupleProduct (succ n) (env ‘ (0 : V)) :=
        fun t ht ↦ hSub t ((ih hjsub t).mp ht).1
      rw [internalGodelPinPrefix_succ n c hj,
        mem_eval_internalGodelPinAt hn (hsub j (mem_succ_self j)) env hPrev z, ih hjsub z]
      constructor
      · rintro ⟨⟨hz, hOld⟩, hNew⟩
        refine ⟨hz, fun k hk ↦ ?_⟩
        rcases mem_succ_iff.mp hk with rfl | hk
        · exact hNew
        · exact hOld k hk
      · rintro ⟨hz, hAll⟩
        exact ⟨⟨hz, fun k hk ↦ hAll k (mem_succ_iff.mpr (Or.inr hk))⟩,
          hAll j (mem_succ_self j)⟩
  exact hAll i hi hin z

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelSatisfactionCompilation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Fixed atomic sieve templates are instantiated at native coordinate
programs. No native formula is decoded into external formula syntax. -/
noncomputable def internalGodelSatAtomTemplate (r : Language.Set.Rel 2) (n i j : V) : V :=
  (godelAtomicSieveExpr (V := V) r).internalCode
    ![internalGodelTupleProductExpr n, internalGodelCoordinateExpr n i,
      internalGodelCoordinateExpr n j]

instance internalGodelSatAtomTemplate.definable (r : Language.Set.Rel 2) :
    ℒₛₑₜ-function₃[V] (internalGodelSatAtomTemplate r) := by
  have hP : Language.DefinableFunction ℒₛₑₜ
      (fun e : Fin 3 → V ↦ internalGodelTupleProductExpr (e 0)) := by zdef
  have hI : Language.DefinableFunction ℒₛₑₜ
      (fun e : Fin 3 → V ↦ internalGodelCoordinateExpr (e 0) (e 1)) := by zdef
  have hJ : Language.DefinableFunction ℒₛₑₜ
      (fun e : Fin 3 → V ↦ internalGodelCoordinateExpr (e 0) (e 2)) := by zdef
  have h := (godelAtomicSieveExpr (V := V) r).internalCode_function_definable
    ![(fun e : Fin 3 → V ↦ internalGodelTupleProductExpr (e 0)),
      (fun e : Fin 3 → V ↦ internalGodelCoordinateExpr (e 0) (e 1)),
      (fun e : Fin 3 → V ↦ internalGodelCoordinateExpr (e 0) (e 2))]
    (Fin.cases hP (Fin.cases hI (Fin.cases hJ (fun k ↦ Fin.elim0 k))))
  convert h using 1
  funext e
  apply congrArg (godelAtomicSieveExpr (V := V) r).internalCode
  funext k
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l ↦ Fin.elim0 l))) k

noncomputable def internalGodelSatAtom (n r i j : V) : V := by
  classical
  exact if r = 0 then internalGodelSatAtomTemplate .eq n i j
    else internalGodelSatAtomTemplate .mem n i j

instance internalGodelSatAtom.definable : ℒₛₑₜ-function₄[V] internalGodelSatAtom := by
  have hd : ℒₛₑₜ-relation₅[V] (fun z n r i j ↦
      (r = 0 ∧ z = internalGodelSatAtomTemplate .eq n i j) ∨
      (r ≠ 0 ∧ z = internalGodelSatAtomTemplate .mem n i j)) := by zdef
  apply hd.of_iff
  intro e
  change e 0 = internalGodelSatAtom (e 1) (e 2) (e 3) (e 4) ↔ _
  unfold internalGodelSatAtom
  split_ifs <;> simp_all

noncomputable def internalGodelSatAtomAt (n p : V) : V :=
  internalGodelSatAtom n (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
    (kpair.π₂ (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))))
    (kpair.π₂ (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))))

instance internalGodelSatAtomAt.definable : ℒₛₑₜ-function₂[V] internalGodelSatAtomAt := by
  unfold internalGodelSatAtomAt
  exact Language.DefinableFunction₄.comp (F := internalGodelSatAtom)
    (Language.DefinableFunction.projection 0) (by zdef) (by zdef) (by zdef)

/-- A native empty-result program, not a constant or oracle node. -/
noncomputable def internalGodelSatFalseExpr : V :=
  internalGodelBinary 3 (internalGodelVar 0) (internalGodelVar 0)

instance internalGodelSatFalseExpr.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalGodelSatFalseExpr : V) := by
  unfold internalGodelSatFalseExpr
  zdef

/-- Binary union expressed by doubleton followed by union. -/
noncomputable def internalGodelSatUnion (p q : V) : V :=
  internalGodelUnary 0 (internalGodelBinary 0 p q)

instance internalGodelSatUnion.definable : ℒₛₑₜ-function₂[V] internalGodelSatUnion := by
  unfold internalGodelSatUnion
  zdef

/-- Local program compilation at one native arity. Child-history values
are graphs over all native arities, so quantifiers read the successor
arity without changing the rank-recursion measure. Invalid root tags
have an explicit ten-operation empty-result default. -/
noncomputable def internalGodelSatCompileAt (n p h : V) : V := by
  classical
  exact if kpair.π₁ p = 0 then internalGodelSatAtomAt n p
    else if kpair.π₁ p = 1 then internalGodelBinary 3 (internalGodelTupleProductExpr n)
      (internalGodelSatAtomAt n p)
    else if kpair.π₁ p = 2 then internalGodelTupleProductExpr n
    else if kpair.π₁ p = 3 then internalGodelSatFalseExpr
    else if kpair.π₁ p = 4 then internalGodelBinary 4
      ((h ‘ (kpair.π₁ (kpair.π₂ p))) ‘ n) ((h ‘ (kpair.π₂ (kpair.π₂ p))) ‘ n)
    else if kpair.π₁ p = 5 then internalGodelSatUnion
      ((h ‘ (kpair.π₁ (kpair.π₂ p))) ‘ n) ((h ‘ (kpair.π₂ (kpair.π₂ p))) ‘ n)
    else if kpair.π₁ p = 6 then internalGodelBinary 3 (internalGodelTupleProductExpr n)
      (internalGodelUnary 1 (internalGodelBinary 3 (internalGodelTupleProductExpr (succ n))
        ((h ‘ (kpair.π₂ p)) ‘ (succ n))))
    else if kpair.π₁ p = 7 then internalGodelUnary 1 ((h ‘ (kpair.π₂ p)) ‘ (succ n))
    else internalGodelSatFalseExpr

instance internalGodelSatCompileAt.definable : ℒₛₑₜ-function₃[V] internalGodelSatCompileAt := by
  have hd : ℒₛₑₜ-relation₄[V] (fun z n p h ↦
      (kpair.π₁ p = 0 ∧ z = internalGodelSatAtomAt n p) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p = 1 ∧ z =
        internalGodelBinary 3 (internalGodelTupleProductExpr n) (internalGodelSatAtomAt n p)) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p ≠ 1 ∧ kpair.π₁ p = 2 ∧ z = internalGodelTupleProductExpr n) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p ≠ 1 ∧ kpair.π₁ p ≠ 2 ∧ kpair.π₁ p = 3 ∧
        z = internalGodelSatFalseExpr) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p ≠ 1 ∧ kpair.π₁ p ≠ 2 ∧ kpair.π₁ p ≠ 3 ∧
        kpair.π₁ p = 4 ∧ z = internalGodelBinary 4
          ((h ‘ (kpair.π₁ (kpair.π₂ p))) ‘ n) ((h ‘ (kpair.π₂ (kpair.π₂ p))) ‘ n)) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p ≠ 1 ∧ kpair.π₁ p ≠ 2 ∧ kpair.π₁ p ≠ 3 ∧
        kpair.π₁ p ≠ 4 ∧ kpair.π₁ p = 5 ∧ z = internalGodelSatUnion
          ((h ‘ (kpair.π₁ (kpair.π₂ p))) ‘ n) ((h ‘ (kpair.π₂ (kpair.π₂ p))) ‘ n)) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p ≠ 1 ∧ kpair.π₁ p ≠ 2 ∧ kpair.π₁ p ≠ 3 ∧
        kpair.π₁ p ≠ 4 ∧ kpair.π₁ p ≠ 5 ∧ kpair.π₁ p = 6 ∧ z =
          internalGodelBinary 3 (internalGodelTupleProductExpr n)
            (internalGodelUnary 1 (internalGodelBinary 3 (internalGodelTupleProductExpr (succ n))
              ((h ‘ (kpair.π₂ p)) ‘ (succ n))))) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p ≠ 1 ∧ kpair.π₁ p ≠ 2 ∧ kpair.π₁ p ≠ 3 ∧
        kpair.π₁ p ≠ 4 ∧ kpair.π₁ p ≠ 5 ∧ kpair.π₁ p ≠ 6 ∧ kpair.π₁ p = 7 ∧ z =
          internalGodelUnary 1 ((h ‘ (kpair.π₂ p)) ‘ (succ n))) ∨
      (kpair.π₁ p ≠ 0 ∧ kpair.π₁ p ≠ 1 ∧ kpair.π₁ p ≠ 2 ∧ kpair.π₁ p ≠ 3 ∧
        kpair.π₁ p ≠ 4 ∧ kpair.π₁ p ≠ 5 ∧ kpair.π₁ p ≠ 6 ∧ kpair.π₁ p ≠ 7 ∧
          z = internalGodelSatFalseExpr)) := by
    apply Language.Definable.or
    · zdef
    apply Language.Definable.or
    · zdef
    apply Language.Definable.or
    · zdef
    apply Language.Definable.or
    · zdef
    apply Language.Definable.or
    · zdef
    apply Language.Definable.or
    · zdef
    apply Language.Definable.or
    · zdef
    apply Language.Definable.or <;> zdef
  apply hd.of_iff
  intro e
  change e 0 = internalGodelSatCompileAt (e 1) (e 2) (e 3) ↔ _
  unfold internalGodelSatCompileAt
  split_ifs <;> simp_all

/-- Replacement assembles a graph of programs at every native arity.
The recursive history is still indexed only by lower-rank formula codes. -/
noncomputable def internalGodelSatStep (p h : V) : V :=
  classFunctionRestriction (fun n ↦ internalGodelSatCompileAt n p h) (by zdef) (ω : V)

instance internalGodelSatStep.definable : ℒₛₑₜ-function₂[V] internalGodelSatStep := by
  have hd : ℒₛₑₜ-relation₃[V] (fun f p h ↦ ∀ q,
      q ∈ f ↔ ∃ n ∈ (ω : V), q = ⟨n, internalGodelSatCompileAt n p h⟩ₖ) := by zdef
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff, internalGodelSatStep, mem_classFunctionRestriction]
  rfl

theorem internalGodelSatStep_value {n : V} (hn : n ∈ (ω : V)) (p h : V) :
    (internalGodelSatStep p h) ‘ n = internalGodelSatCompileAt n p h := by
  change (classFunctionRestriction (fun n ↦ internalGodelSatCompileAt n p h)
    (by zdef) (ω : V)) ‘ n = _
  exact value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hn, rfl⟩)

/-- One native rank recursion produces the entire arity family. -/
noncomputable def internalGodelSatFamily (p : V) : V :=
  rankRecursion internalGodelSatStep (by zdef) p

instance internalGodelSatFamily.definable : ℒₛₑₜ-function₁[V] internalGodelSatFamily :=
  rankRecursion.definable _ _

noncomputable def internalGodelSatExpr (n p : V) : V := (internalGodelSatFamily p) ‘ n

instance internalGodelSatExpr.definable : ℒₛₑₜ-function₂[V] internalGodelSatExpr := by
  unfold internalGodelSatExpr
  zdef

noncomputable def internalGodelSatHistory (p : V) : V :=
  classFunctionRestriction internalGodelSatFamily (by zdef) (cumulativeHierarchy (rank p))

theorem internalGodelSatExpr_eq {n : V} (hn : n ∈ (ω : V)) (p : V) :
    internalGodelSatExpr n p = internalGodelSatCompileAt n p (internalGodelSatHistory p) := by
  unfold internalGodelSatExpr internalGodelSatFamily
  rw [rankRecursion_eq, internalGodelSatStep_value hn]
  rfl

theorem internalGodelSatHistory_value {p q : V} (h : rank q ∈ rank p) :
    (internalGodelSatHistory p) ‘ q = internalGodelSatFamily q :=
  rankRecursion_history_value internalGodelSatStep (by zdef) h

private theorem tag_ne (i j : ℕ) (h : i ≠ j) : (i : V) ≠ (j : V) :=
  (SetSyntaxQuotation.natCode_eq_iff i j).not.mpr h

theorem internalGodelSatExpr_rel {n : V} (hn : n ∈ (ω : V)) (r i j : V) :
    internalGodelSatExpr n (internalSetRel r (internalSetBvar i) (internalSetBvar j)) =
      internalGodelSatAtom n r i j := by
  rw [internalGodelSatExpr_eq hn]
  simp only [internalGodelSatCompileAt, internalGodelSatAtomAt, internalSetRel, internalSetBvar,
    kpair.π₁_kpair, kpair.π₂_kpair, ite_true]

theorem internalGodelSatExpr_nrel {n : V} (hn : n ∈ (ω : V)) (r i j : V) :
    internalGodelSatExpr n (internalSetNRel r (internalSetBvar i) (internalSetBvar j)) =
      internalGodelBinary 3 (internalGodelTupleProductExpr n) (internalGodelSatAtom n r i j) := by
  rw [internalGodelSatExpr_eq hn]
  simp only [internalGodelSatCompileAt, internalGodelSatAtomAt, internalSetNRel, internalSetBvar,
    kpair.π₁_kpair, kpair.π₂_kpair, one_ne_zero, ite_false, ite_true]

theorem internalGodelSatExpr_verum {n : V} (hn : n ∈ (ω : V)) :
    internalGodelSatExpr n (internalSetVerum : V) = internalGodelTupleProductExpr n := by
  rw [internalGodelSatExpr_eq hn]
  unfold internalGodelSatCompileAt
  rw [show kpair.π₁ (internalSetVerum : V) = (2 : V) from kpair.π₁_kpair _ _]
  have h0 : (2 : V) ≠ 0 := tag_ne 2 0 (by decide)
  have h1 : (2 : V) ≠ 1 := tag_ne 2 1 (by decide)
  simp only [h0, h1, ite_false, ite_true]

theorem internalGodelSatExpr_falsum {n : V} (hn : n ∈ (ω : V)) :
    internalGodelSatExpr n (internalSetFalsum : V) = internalGodelSatFalseExpr := by
  rw [internalGodelSatExpr_eq hn]
  unfold internalGodelSatCompileAt
  rw [show kpair.π₁ (internalSetFalsum : V) = (3 : V) from kpair.π₁_kpair _ _]
  have h0 : (3 : V) ≠ 0 := tag_ne 3 0 (by decide)
  have h1 : (3 : V) ≠ 1 := tag_ne 3 1 (by decide)
  have h2 : (3 : V) ≠ 2 := tag_ne 3 2 (by decide)
  simp only [h0, h1, h2, ite_false, ite_true]

theorem internalGodelSatExpr_and {n : V} (hn : n ∈ (ω : V)) (p q : V) :
    internalGodelSatExpr n (internalSetAnd p q) =
      internalGodelBinary 4 (internalGodelSatExpr n p) (internalGodelSatExpr n q) := by
  rw [internalGodelSatExpr_eq hn]
  unfold internalGodelSatCompileAt
  rw [show kpair.π₁ (internalSetAnd p q) = (4 : V) from kpair.π₁_kpair _ _]
  have h0 : (4 : V) ≠ 0 := tag_ne 4 0 (by decide)
  have h1 : (4 : V) ≠ 1 := tag_ne 4 1 (by decide)
  have h2 : (4 : V) ≠ 2 := tag_ne 4 2 (by decide)
  have h3 : (4 : V) ≠ 3 := tag_ne 4 3 (by decide)
  simp only [h0, h1, h2, h3, ite_false, ite_true]
  rw [show kpair.π₂ (internalSetAnd p q) = ⟨p, q⟩ₖ from kpair.π₂_kpair _ _]
  simp only [kpair.π₁_kpair, kpair.π₂_kpair]
  change internalGodelBinary 4 (((internalGodelSatHistory (internalSetAnd p q)) ‘ p) ‘ n)
    (((internalGodelSatHistory (internalSetAnd p q)) ‘ q) ‘ n) = _
  rw [internalGodelSatHistory_value (rank_lt_internalSetAnd_left p q),
    internalGodelSatHistory_value (rank_lt_internalSetAnd_right p q)]
  rfl

theorem internalGodelSatExpr_or {n : V} (hn : n ∈ (ω : V)) (p q : V) :
    internalGodelSatExpr n (internalSetOr p q) =
      internalGodelSatUnion (internalGodelSatExpr n p) (internalGodelSatExpr n q) := by
  rw [internalGodelSatExpr_eq hn]
  unfold internalGodelSatCompileAt
  rw [show kpair.π₁ (internalSetOr p q) = (5 : V) from kpair.π₁_kpair _ _]
  have h0 : (5 : V) ≠ 0 := tag_ne 5 0 (by decide)
  have h1 : (5 : V) ≠ 1 := tag_ne 5 1 (by decide)
  have h2 : (5 : V) ≠ 2 := tag_ne 5 2 (by decide)
  have h3 : (5 : V) ≠ 3 := tag_ne 5 3 (by decide)
  have h4 : (5 : V) ≠ 4 := tag_ne 5 4 (by decide)
  simp only [h0, h1, h2, h3, h4, ite_false, ite_true]
  rw [show kpair.π₂ (internalSetOr p q) = ⟨p, q⟩ₖ from kpair.π₂_kpair _ _]
  simp only [kpair.π₁_kpair, kpair.π₂_kpair]
  change internalGodelSatUnion (((internalGodelSatHistory (internalSetOr p q)) ‘ p) ‘ n)
    (((internalGodelSatHistory (internalSetOr p q)) ‘ q) ‘ n) = _
  rw [internalGodelSatHistory_value (rank_lt_internalSetOr_left p q),
    internalGodelSatHistory_value (rank_lt_internalSetOr_right p q)]
  rfl

theorem internalGodelSatExpr_all {n : V} (hn : n ∈ (ω : V)) (p : V) :
    internalGodelSatExpr n (internalSetAll p) =
      internalGodelBinary 3 (internalGodelTupleProductExpr n)
        (internalGodelUnary 1 (internalGodelBinary 3 (internalGodelTupleProductExpr (succ n))
          (internalGodelSatExpr (succ n) p))) := by
  rw [internalGodelSatExpr_eq hn]
  unfold internalGodelSatCompileAt
  rw [show kpair.π₁ (internalSetAll p) = (6 : V) from kpair.π₁_kpair _ _]
  have h0 : (6 : V) ≠ 0 := tag_ne 6 0 (by decide)
  have h1 : (6 : V) ≠ 1 := tag_ne 6 1 (by decide)
  have h2 : (6 : V) ≠ 2 := tag_ne 6 2 (by decide)
  have h3 : (6 : V) ≠ 3 := tag_ne 6 3 (by decide)
  have h4 : (6 : V) ≠ 4 := tag_ne 6 4 (by decide)
  have h5 : (6 : V) ≠ 5 := tag_ne 6 5 (by decide)
  simp only [h0, h1, h2, h3, h4, h5, ite_false, ite_true]
  rw [show kpair.π₂ (internalSetAll p) = p from kpair.π₂_kpair _ _]
  change internalGodelBinary 3 (internalGodelTupleProductExpr n)
    (internalGodelUnary 1 (internalGodelBinary 3 (internalGodelTupleProductExpr (succ n))
      (((internalGodelSatHistory (internalSetAll p)) ‘ p) ‘ (succ n)))) = _
  rw [internalGodelSatHistory_value (rank_lt_internalSetAll p)]
  rfl

theorem internalGodelSatExpr_exs {n : V} (hn : n ∈ (ω : V)) (p : V) :
    internalGodelSatExpr n (internalSetExs p) =
      internalGodelUnary 1 (internalGodelSatExpr (succ n) p) := by
  rw [internalGodelSatExpr_eq hn]
  unfold internalGodelSatCompileAt
  rw [show kpair.π₁ (internalSetExs p) = (7 : V) from kpair.π₁_kpair _ _]
  have h0 : (7 : V) ≠ 0 := tag_ne 7 0 (by decide)
  have h1 : (7 : V) ≠ 1 := tag_ne 7 1 (by decide)
  have h2 : (7 : V) ≠ 2 := tag_ne 7 2 (by decide)
  have h3 : (7 : V) ≠ 3 := tag_ne 7 3 (by decide)
  have h4 : (7 : V) ≠ 4 := tag_ne 7 4 (by decide)
  have h5 : (7 : V) ≠ 5 := tag_ne 7 5 (by decide)
  have h6 : (7 : V) ≠ 6 := tag_ne 7 6 (by decide)
  simp only [h0, h1, h2, h3, h4, h5, h6, ite_false, ite_true]
  rw [show kpair.π₂ (internalSetExs p) = p from kpair.π₂_kpair _ _]
  change internalGodelUnary 1 (((internalGodelSatHistory (internalSetExs p)) ‘ p) ‘ (succ n)) = _
  rw [internalGodelSatHistory_value (rank_lt_internalSetExs p)]
  rfl

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelTraceFormulas -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The precise membership-compilation interface for the final native
Def proof. The sole auxiliary free name denotes the carrier, not a syntax
code or an evaluation graph. It will be eliminated from the target formula. -/
def IsInternalGodelMembershipFormula (n c p : V) : Prop :=
  IsInternalBoundedFormula ({0} : V) (succ n) p ∧
    ∀ M η w : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
      η ∈ M ^ ({0} : V) → IsInternalAssignment M (succ n) w →
      (InternalSetEval M ({0} : V) η w p ↔
        w ‘ (0 : V) ∈ internalGodelEval
          (internalSetSubstitutionValues M η w (internalGodelInputTerms n)) c)

/-- A native bounded membership compiler yields a single carrier-free
native formula that defines the expression's trace on every transitive A.
The carrier-elimination syntax is chosen before A or its parameters. -/
theorem IsInternalGodelMembershipFormula.exists_traceFormula {n c p : V}
    (hp : IsInternalGodelMembershipFormula n c p) :
    ∃ q : V, IsInternalSetFormula (∅ : V) (succ n) q ∧
      ∀ A : V, IsTransitive A → ∀ v : V, IsInternalAssignment A n v →
        ∀ x ∈ A, (InternalSetEval A ∅ ∅ (assignmentPrepend A n x v) q ↔
          x ∈ internalGodelEval (internalGodelInputAssignment A n v) c) := by
  have hNames : (insert (0 : V) (∅ : V)) = ({0} : V) := by
    ext i
    simp
  have hp' : IsInternalBoundedFormula (insert (0 : V) (∅ : V)) (succ n) p :=
    hNames.symm ▸ hp.1
  obtain ⟨q, hq⟩ := hp'.exists_carrierElimination
  refine ⟨q, hq.1, ?_⟩
  intro A hA v hv x hx
  obtain ⟨M, hSeed, hM, hClosed⟩ := exists_transitive_godel_closed_hull ({A} : V)
  have hAMem : A ∈ M := hSeed A (mem_singleton_iff.mpr rfl)
  have hAM : A ⊆ M := hM.transitive A hAMem
  let η := quoteNativeTuple ![A]
  have hη : η ∈ M ^ ({0} : V) := by
    rw [← one_def]
    exact quoteNativeTuple_mem_function ![A] (Fin.cases hAMem (fun i ↦ Fin.elim0 i))
  have hCarrier : η ‘ (0 : V) = A := quoteNativeTuple_value ![A] 0
  have hw := hv.prepend hx
  have hFree : (∅ : V) ∈ A ^ (∅ : V) := (IsInternalAssignment.empty A).2
  have hElim := hq.2 A M ∅ η (assignmentPrepend A n x v) hA hAM hw hFree hCarrier
    (fun i hi ↦ False.elim (not_mem_empty hi))
  rw [hNames] at hElim
  have hSem := hp.2 M η _ hM hClosed hη (hw.mono_carrier hAM)
  rw [internalGodelInputTerms_values hv hx hAM hη hCarrier,
    assignmentPrepend_zero hv hx] at hSem
  exact hElim.symm.trans hSem

/-- Admission to the fully native Def power set once a genuine bounded
membership formula has been compiled. The original native parameter
assignment is retained; no extra object-parameters are introduced. -/
theorem IsInternalGodelMembershipFormula.mem_definablePowerSet
    {A B n c p v : V} (hp : IsInternalGodelMembershipFormula n c p)
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) (hBA : B ⊆ A)
    (hB : B = internalGodelEval (internalGodelInputAssignment A n v) c) :
    B ∈ definablePowerSet A := by
  obtain ⟨q, hq, hTrace⟩ := hp.exists_traceFormula
  apply mem_definablePowerSet_of_native hBA hq hv
  intro x hx
  rw [hB]
  exact (hTrace A hA v hv x hx).symm

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelExpressionNativeConstructors -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}

/-- Literal binary syntax constructor with a native set-valued opcode.
Opcode validity is deliberately left to the expression checker. -/
def boundedGodelNativeBinaryConstructor (c o a b : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedPairComponents c (boundedNumeralGraph 1 #0 ⋏
    boundedPairComponents #1 (.rel Language.Set.Rel.eq ![#0, boundedLiftTerm 4 o] ⋏
      boundedKPairGraph #1 (boundedLiftTerm 4 a) (boundedLiftTerm 4 b)))

/-- Literal unary syntax constructor with a native set-valued opcode.
Opcode validity is deliberately left to the expression checker. -/
def boundedGodelNativeUnaryConstructor (c o a : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedPairComponents c (boundedNumeralGraph 2 #0 ⋏
    boundedPairComponents #1 (.rel Language.Set.Rel.eq ![#0, boundedLiftTerm 4 o] ⋏
      .rel Language.Set.Rel.eq ![#1, boundedLiftTerm 4 a]))

theorem boundedGodelNativeBinaryConstructor_membershipBounded
    (c o a b : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelNativeBinaryConstructor c o a b) :=
  boundedPairComponents_membershipBounded c
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedPairComponents_membershipBounded #1
        (.and (.rel _ _) (boundedKPairGraph_membershipBounded _ _ _))))

theorem boundedGodelNativeUnaryConstructor_membershipBounded
    (c o a : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelNativeUnaryConstructor c o a) :=
  boundedPairComponents_membershipBounded c
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedPairComponents_membershipBounded #1
        (.and (.rel _ _) (.rel _ _))))

section ConstructorSemantics
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedGodelNativeBinaryConstructor
    (c o a b : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelNativeBinaryConstructor c o a b) ↔
      c.val e ε = internalGodelBinary (o.val e ε) (a.val e ε) (b.val e ε) := by
  have hLift (x y z w : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 4 t).val (x :> y :> z :> w :> e) ε = t.val e ε :=
    eval_boundedLiftTerm 4 ![x, y, z, w] e ε t
  simp only [boundedGodelNativeBinaryConstructor, eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and, eval_boundedNumeralGraph_iff,
    Semiformula.eval_rel₂, eval_boundedKPairGraph_iff, Semiterm.val_bvar,
    Matrix.cons_val_zero, hLift]
  simp [internalGodelBinary, rel_eq_iff]

theorem eval_boundedGodelNativeUnaryConstructor
    (c o a : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelNativeUnaryConstructor c o a) ↔
      c.val e ε = internalGodelUnary (o.val e ε) (a.val e ε) := by
  have hLift (x y z w : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 4 t).val (x :> y :> z :> w :> e) ε = t.val e ε :=
    eval_boundedLiftTerm 4 ![x, y, z, w] e ε t
  simp only [boundedGodelNativeUnaryConstructor, eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and, eval_boundedNumeralGraph_iff,
    Semiformula.eval_rel₂, Semiterm.val_bvar, Matrix.cons_val_zero, hLift]
  simp [internalGodelUnary, rel_eq_iff]

end ConstructorSemantics

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelSatisfactionCorrectness -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem opcode (i : Fin 5) : ((i : ℕ) : V) ∈ (5 : V) :=
  (SetSyntaxQuotation.natCode_mem_iff i 5).mpr i.isLt

private theorem code_mem {A n v : V} (hv : IsInternalAssignment A n v) :
    internalGodelTupleCode n v ∈ internalGodelTupleProduct n A :=
  (mem_internalGodelTupleProduct_iff_exists hv.1 A _).mpr ⟨v, hv.2, rfl⟩

private theorem bound_term {n t : V} (ht : IsInternalSetTerm (∅ : V) n t) :
    ∃ i ∈ n, t = internalSetBvar i := by
  rcases ht.2 with h | ⟨x, hx, _⟩
  · exact h
  · exact False.elim (not_mem_empty hx)

private theorem coordinate_pair {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n)
    (env z x : V) :
    ⟨z, x⟩ₖ ∈ internalGodelEval env (internalGodelCoordinateExpr n i) ↔
      z ∈ internalGodelTupleProduct n (env ‘ (0 : V)) ∧ x = internalGodelTupleRead i z := by
  rw [mem_eval_internalGodelCoordinateExpr hn hi]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨rfl, rfl⟩ := kpair_inj h
    exact ⟨ht, rfl⟩
  · rintro ⟨hz, rfl⟩
    exact ⟨z, hz, rfl⟩

theorem internalGodelSatAtomTemplate_valid (r : Language.Set.Rel 2)
    {n i j : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) (hj : j ∈ n) :
    IsInternalGodelExpression (1 : V) (internalGodelSatAtomTemplate r n i j) :=
  (godelAtomicSieveExpr (V := V) r).internalCode_valid _
    (Fin.cases (internalGodelTupleProductExpr_valid hn)
      (Fin.cases (internalGodelCoordinateExpr_valid hn (IsOrdinal.ω.transitive _ hn _ hi))
        (Fin.cases (internalGodelCoordinateExpr_valid hn (IsOrdinal.ω.transitive _ hn _ hj))
          (fun k ↦ Fin.elim0 k))))

theorem mem_eval_internalGodelSatAtomTemplate (r : Language.Set.Rel 2)
    {n i j : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) (hj : j ∈ n) (env z : V) :
    z ∈ internalGodelEval env (internalGodelSatAtomTemplate r n i j) ↔
      z ∈ internalGodelTupleProduct n (env ‘ (0 : V)) ∧
        Tarski.Structure.rel (L := ℒₛₑₜ) (M := V) r
          ![internalGodelTupleRead i z, internalGodelTupleRead j z] := by
  rw [internalGodelSatAtomTemplate, GodelExpr.eval_internalCode]
  have hValues : (fun k : Fin 3 ↦ internalGodelEval env
      (![internalGodelTupleProductExpr n, internalGodelCoordinateExpr n i,
        internalGodelCoordinateExpr n j] k)) =
      ![internalGodelTupleProduct n (env ‘ (0 : V)),
        internalGodelEval env (internalGodelCoordinateExpr n i),
        internalGodelEval env (internalGodelCoordinateExpr n j)] := by
    funext k
    exact Fin.cases (eval_internalGodelTupleProductExpr hn env)
      (Fin.cases rfl (Fin.cases rfl (fun l ↦ Fin.elim0 l))) k
  rw [hValues, mem_eval_godelAtomicSieveExpr]
  constructor
  · rintro ⟨hz, x, y, hx, hy, hRel⟩
    have hX := (coordinate_pair hn hi env z x).mp hx
    have hY := (coordinate_pair hn hj env z y).mp hy
    exact ⟨hz, hX.2 ▸ (hY.2 ▸ hRel)⟩
  · rintro ⟨hz, hRel⟩
    exact ⟨hz, internalGodelTupleRead i z, internalGodelTupleRead j z,
      (coordinate_pair hn hi env _ _).mpr ⟨hz, rfl⟩,
      (coordinate_pair hn hj env _ _).mpr ⟨hz, rfl⟩, hRel⟩

theorem internalGodelSatAtom_valid {n r i j : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) (hj : j ∈ n) :
    IsInternalGodelExpression (1 : V) (internalGodelSatAtom n r i j) := by
  unfold internalGodelSatAtom
  split_ifs <;> exact internalGodelSatAtomTemplate_valid _ hn hi hj

theorem internalGodelSatAtom_subset {n r i j : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) (hj : j ∈ n) (env : V) :
    internalGodelEval env (internalGodelSatAtom n r i j) ⊆
      internalGodelTupleProduct n (env ‘ (0 : V)) := by
  intro z hz
  unfold internalGodelSatAtom at hz
  split_ifs at hz <;> exact ((mem_eval_internalGodelSatAtomTemplate _ hn hi hj env z).mp hz).1

theorem internalGodelSatAtom_code {n r i j env v : V}
    (hv : IsInternalAssignment (env ‘ (0 : V)) n v) (hr : r ∈ (2 : V))
    (hi : i ∈ n) (hj : j ∈ n) :
    internalGodelTupleCode n v ∈ internalGodelEval env (internalGodelSatAtom n r i j) ↔
      InternalSetAtomicTruth (∅ : V) v r (internalSetBvar i) (internalSetBvar j) := by
  rcases (mem_two_iff r).mp hr with rfl | rfl
  · simp only [internalGodelSatAtom, ite_true]
    rw [mem_eval_internalGodelSatAtomTemplate .eq hv.1 hi hj]
    simp only [code_mem hv, true_and, (internalGodelTupleCode_spec hv.1 v).2 i hi,
      (internalGodelTupleCode_spec hv.1 v).2 j hj, internalSetAtomicTruth_eq,
        internalSetTermValue_bvar]
    rfl
  · simp only [internalGodelSatAtom, one_ne_zero, ite_false]
    rw [mem_eval_internalGodelSatAtomTemplate .mem hv.1 hi hj]
    simp only [code_mem hv, true_and, (internalGodelTupleCode_spec hv.1 v).2 i hi,
      (internalGodelTupleCode_spec hv.1 v).2 j hj, internalSetAtomicTruth_mem,
        internalSetTermValue_bvar]
    rfl

/-- The strengthened native compilation invariant keeps a box bound in
addition to exact truth on genuine assignment codes. This handles
quantifier projection without guessing or decoding an external tuple. -/
def IsInternalGodelSatProgram (n p c : V) : Prop :=
  IsInternalGodelExpression (1 : V) c ∧ ∀ env : V,
    internalGodelEval env c ⊆ internalGodelTupleProduct n (env ‘ (0 : V)) ∧
      ∀ v : V, IsInternalAssignment (env ‘ (0 : V)) n v →
        (internalGodelTupleCode n v ∈ internalGodelEval env c ↔
          InternalSetEval (env ‘ (0 : V)) ∅ ∅ v p)

instance IsInternalGodelSatProgram.definable : ℒₛₑₜ-relation₃[V] IsInternalGodelSatProgram := by
  unfold IsInternalGodelSatProgram
  apply Language.Definable.and
  · zdef
  apply Language.Definable.all
  apply Language.Definable.and
  · zdef
  apply Language.Definable.all
  apply Language.Definable.imp
  · zdef
  apply Language.Definable.biconditional
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction₂.comp (F := internalGodelEval)
        (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 4))
      (Language.DefinableFunction₂.comp (F := internalGodelTupleCode)
        (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 0))
  · exact Language.DefinableRel₅.comp (P := InternalSetEval)
      (Language.DefinableFunction₂.comp (F := value)
        (Language.DefinableFunction.projection 1) (Language.DefinableFunction.const 0))
      (Language.DefinableFunction.const ∅) (Language.DefinableFunction.const ∅)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 3)

private theorem false_valid : IsInternalGodelExpression (1 : V) (internalGodelSatFalseExpr : V) :=
  isInternalGodelExpression_binary_iff.mpr ⟨opcode 3,
    isInternalGodelExpression_var_iff.mpr ⟨one_mem_ω, zero_mem_one⟩,
    isInternalGodelExpression_var_iff.mpr ⟨one_mem_ω, zero_mem_one⟩⟩

private theorem union_valid {p q : V} (hp : IsInternalGodelExpression (1 : V) p)
    (hq : IsInternalGodelExpression (1 : V) q) :
    IsInternalGodelExpression (1 : V) (internalGodelSatUnion p q) :=
  isInternalGodelExpression_unary_iff.mpr ⟨opcode 0,
    isInternalGodelExpression_binary_iff.mpr ⟨opcode 0, hp, hq⟩⟩

private theorem eval_false (env : V) :
    internalGodelEval env (internalGodelSatFalseExpr : V) = ∅ := by
  rw [internalGodelSatFalseExpr, internalGodelEval_binary, internalGodelBinaryValue_three]
  ext z
  simp only [mem_sdiff_iff, not_mem_empty, and_not_self]

private theorem eval_union (env p q : V) :
    internalGodelEval env (internalGodelSatUnion p q) =
      internalGodelEval env p ∪ internalGodelEval env q := by
  rw [internalGodelSatUnion, internalGodelEval_unary, internalGodelUnaryValue_zero,
    internalGodelEval_binary, internalGodelBinaryValue_zero]
  rfl

theorem internalGodelSatExpr_program {n p : V} (hp : IsInternalSetFormula (∅ : V) n p) :
    IsInternalGodelSatProgram n p (internalGodelSatExpr n p) := by
  apply IsInternalSetFormula.induction
    (fun n p ↦ IsInternalGodelSatProgram n p (internalGodelSatExpr n p)) (by zdef)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u hn hr ht hu
    obtain ⟨i, hi, rfl⟩ := bound_term ht
    obtain ⟨j, hj, rfl⟩ := bound_term hu
    rw [internalGodelSatExpr_rel hn]
    refine ⟨internalGodelSatAtom_valid hn hi hj, fun env ↦
      ⟨internalGodelSatAtom_subset hn hi hj env, ?_⟩⟩
    intro v hv
    rw [internalGodelSatAtom_code hv hr hi hj, internalSetEval_rel hv hr ht hu]
  · intro n r t u hn hr ht hu
    obtain ⟨i, hi, rfl⟩ := bound_term ht
    obtain ⟨j, hj, rfl⟩ := bound_term hu
    rw [internalGodelSatExpr_nrel hn]
    refine ⟨isInternalGodelExpression_binary_iff.mpr
      ⟨opcode 3, internalGodelTupleProductExpr_valid hn, internalGodelSatAtom_valid hn hi hj⟩, ?_⟩
    intro env
    rw [internalGodelEval_binary, internalGodelBinaryValue_three,
      eval_internalGodelTupleProductExpr hn]
    refine ⟨fun _ hz ↦ (mem_sdiff_iff.mp hz).1, ?_⟩
    intro v hv
    rw [mem_sdiff_iff, internalGodelSatAtom_code hv hr hi hj, internalSetEval_nrel hv hr ht hu]
    exact and_iff_right (code_mem hv)
  · intro n hn
    rw [internalGodelSatExpr_verum hn]
    refine ⟨internalGodelTupleProductExpr_valid hn, ?_⟩
    intro env
    rw [eval_internalGodelTupleProductExpr hn]
    exact ⟨subset_refl _, fun v hv ↦ iff_of_true (code_mem hv) (internalSetEval_verum hv)⟩
  · intro n hn
    rw [internalGodelSatExpr_falsum hn]
    refine ⟨false_valid, ?_⟩
    intro env
    rw [eval_false]
    exact ⟨empty_subset _, fun v _hv ↦ iff_of_false not_mem_empty (internalSetEval_falsum _ _ _ _)⟩
  · intro n p q hp hq ihp ihq
    rw [internalGodelSatExpr_and hp.context_mem_omega]
    refine ⟨isInternalGodelExpression_binary_iff.mpr ⟨opcode 4, ihp.1, ihq.1⟩, ?_⟩
    intro env
    rw [internalGodelEval_binary, internalGodelBinaryValue_four]
    refine ⟨fun z hz ↦ (ihp.2 env).1 z (mem_inter_iff.mp hz).1, ?_⟩
    intro v hv
    rw [mem_inter_iff, (ihp.2 env).2 v hv, (ihq.2 env).2 v hv, internalSetEval_and hv hp hq]
  · intro n p q hp hq ihp ihq
    rw [internalGodelSatExpr_or hp.context_mem_omega]
    refine ⟨union_valid ihp.1 ihq.1, ?_⟩
    intro env
    rw [eval_union]
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (mem_union_iff.mp hz).elim ((ihp.2 env).1 z) ((ihq.2 env).1 z)
    · intro v hv
      rw [mem_union_iff, (ihp.2 env).2 v hv, (ihq.2 env).2 v hv, internalSetEval_or hv hp hq]
  · intro n p hn hp ih
    rw [internalGodelSatExpr_all hn]
    refine ⟨isInternalGodelExpression_binary_iff.mpr
      ⟨opcode 3, internalGodelTupleProductExpr_valid hn,
        isInternalGodelExpression_unary_iff.mpr ⟨opcode 1,
          isInternalGodelExpression_binary_iff.mpr
            ⟨opcode 3, internalGodelTupleProductExpr_valid (ω_succ_closed hn), ih.1⟩⟩⟩, ?_⟩
    intro env
    rw [internalGodelEval_binary, internalGodelBinaryValue_three,
      eval_internalGodelTupleProductExpr hn, internalGodelEval_unary, internalGodelUnaryValue_one,
      internalGodelEval_binary, internalGodelBinaryValue_three,
      eval_internalGodelTupleProductExpr (ω_succ_closed hn)]
    refine ⟨fun _ hz ↦ (mem_sdiff_iff.mp hz).1, ?_⟩
    intro v hv
    rw [mem_sdiff_iff, internalSetEval_all hv hp]
    refine (and_iff_right (code_mem hv)).trans ?_
    rw [mem_domain_iff]
    constructor
    · intro h a ha
      by_contra hBad
      apply h
      refine ⟨a, mem_sdiff_iff.mpr ⟨?_, ?_⟩⟩
      · rw [← internalGodelTupleCode_prepend hv ha]
        exact code_mem (hv.prepend ha)
      · rw [← internalGodelTupleCode_prepend hv ha, (ih.2 env).2 _ (hv.prepend ha)]
        exact hBad
    · intro h
      rintro ⟨a, ha⟩
      have hBox := (mem_sdiff_iff.mp ha).1
      rw [internalGodelTupleProduct_succ hn] at hBox
      have haA := (kpair_mem_iff.mp hBox).2
      have hNot := (mem_sdiff_iff.mp ha).2
      rw [← internalGodelTupleCode_prepend hv haA, (ih.2 env).2 _ (hv.prepend haA)] at hNot
      exact hNot (h a haA)
  · intro n p hn hp ih
    rw [internalGodelSatExpr_exs hn]
    refine ⟨isInternalGodelExpression_unary_iff.mpr ⟨opcode 1, ih.1⟩, ?_⟩
    intro env
    rw [internalGodelEval_unary, internalGodelUnaryValue_one]
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨a, ha⟩ := mem_domain_iff.mp hz
      have hBox := (ih.2 env).1 _ ha
      rw [internalGodelTupleProduct_succ hn] at hBox
      exact (kpair_mem_iff.mp hBox).1
    · intro v hv
      rw [mem_domain_iff, internalSetEval_exs hv hp]
      constructor
      · rintro ⟨a, ha⟩
        have hBox := (ih.2 env).1 _ ha
        rw [internalGodelTupleProduct_succ hn] at hBox
        have haA := (kpair_mem_iff.mp hBox).2
        refine ⟨a, haA, ?_⟩
        apply ((ih.2 env).2 _ (hv.prepend haA)).mp
        simpa only [internalGodelTupleCode_prepend hv haA] using ha
      · rintro ⟨a, ha, h⟩
        refine ⟨a, ?_⟩
        rw [← internalGodelTupleCode_prepend hv ha, (ih.2 env).2 _ (hv.prepend ha)]
        exact h

theorem internalGodelSatExpr_valid {n p : V} (hp : IsInternalSetFormula (∅ : V) n p) :
    IsInternalGodelExpression (1 : V) (internalGodelSatExpr n p) :=
  (internalGodelSatExpr_program hp).1

theorem internalGodelSatExpr_subset {n p : V} (hp : IsInternalSetFormula (∅ : V) n p) (env : V) :
    internalGodelEval env (internalGodelSatExpr n p) ⊆
      internalGodelTupleProduct n (env ‘ (0 : V)) :=
  ((internalGodelSatExpr_program hp).2 env).1

theorem internalGodelSatExpr_code {n p env v : V} (hp : IsInternalSetFormula (∅ : V) n p)
    (hv : IsInternalAssignment (env ‘ (0 : V)) n v) :
    internalGodelTupleCode n v ∈ internalGodelEval env (internalGodelSatExpr n p) ↔
      InternalSetEval (env ‘ (0 : V)) ∅ ∅ v p :=
  ((internalGodelSatExpr_program hp).2 env).2 v hv

theorem mem_eval_internalGodelSatExpr {n p : V} (hp : IsInternalSetFormula (∅ : V) n p)
    (env z : V) :
    z ∈ internalGodelEval env (internalGodelSatExpr n p) ↔
      z ∈ internalGodelTupleProduct n (env ‘ (0 : V)) ∧
        InternalSetEval (env ‘ (0 : V)) ∅ ∅ (internalGodelTupleDecode n z) p := by
  constructor
  · intro hz
    have hBox := internalGodelSatExpr_subset hp env z hz
    have hShape := ((mem_internalGodelTupleProduct_iff hp.context_mem_omega _ _).mp hBox).1
    have hDecode := ((mem_internalGodelTupleProduct_iff hp.context_mem_omega _ _).mp hBox).2
    refine ⟨hBox, (internalGodelSatExpr_code hp ⟨hp.context_mem_omega, hDecode⟩).mp ?_⟩
    simpa only [internalGodelTupleCode_decode hShape] using hz
  · rintro ⟨hBox, h⟩
    have hShape := ((mem_internalGodelTupleProduct_iff hp.context_mem_omega _ _).mp hBox).1
    have hDecode := ((mem_internalGodelTupleProduct_iff hp.context_mem_omega _ _).mp hBox).2
    have hMem := (internalGodelSatExpr_code hp ⟨hp.context_mem_omega, hDecode⟩).mpr h
    simpa only [internalGodelTupleCode_decode hShape] using hMem

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelSeparation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A native formula is compiled to a tuple sieve, pinned to the native
parameter inputs, and projected to its distinguished value coordinate.
Only the original ten expression constructors occur in the result. -/
noncomputable def internalGodelSeparationExpr (n p : V) : V :=
  internalGodelUnary 1 (internalGodelUnary 2
    (internalGodelPinPrefix n n (internalGodelSatExpr (succ n) p)))

instance internalGodelSeparationExpr.definable :
    ℒₛₑₜ-function₂[V] internalGodelSeparationExpr := by
  change Language.DefinableFunction ℒₛₑₜ (fun w : Fin 2 → V ↦
    internalGodelUnary 1 (internalGodelUnary 2
      (internalGodelPinPrefix (w 0) (w 0) (internalGodelSatExpr (succ (w 0)) (w 1)))))
  exact Language.DefinableFunction₂.comp (F := internalGodelUnary)
    (Language.DefinableFunction.const 1)
    (Language.DefinableFunction₂.comp (F := internalGodelUnary)
      (Language.DefinableFunction.const 2)
      (Language.DefinableFunction₃.comp (F := internalGodelPinPrefix)
        (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 0)
        (Language.DefinableFunction₂.comp (F := internalGodelSatExpr)
          (Language.DefinableFunction₁.comp (F := succ)
            (Language.DefinableFunction.projection 0))
          (Language.DefinableFunction.projection 1))))

private theorem separation_one_subset {n : V} (hn : n ∈ (ω : V)) : (1 : V) ⊆ succ n := by
  let := IsOrdinal.nat hn
  intro x hx
  have hx0 : x = (0 : V) := mem_singleton_iff.mp ((one_def (V := V)) ▸ hx)
  subst x
  have h : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

private theorem separation_opcode (i : Fin 5) : ((i : ℕ) : V) ∈ (5 : V) :=
  (SetSyntaxQuotation.natCode_mem_iff i 5).mpr i.isLt

theorem internalGodelSeparationExpr_valid {n p : V} (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula (∅ : V) (succ n) p) :
    IsInternalGodelExpression (succ n) (internalGodelSeparationExpr n p) :=
  isInternalGodelExpression_unary_iff.mpr ⟨separation_opcode 1,
    isInternalGodelExpression_unary_iff.mpr ⟨separation_opcode 2,
      internalGodelPinPrefix_valid hn
        ((internalGodelSatExpr_valid hp).mono_arity (ω_succ_closed hn) (separation_one_subset hn))
        hn (subset_refl n)⟩⟩

/-- Exact native separation semantics, including zero parameters and
nonstandard formula depths or parameter arities. No choice is used. -/
theorem mem_eval_internalGodelSeparationExpr {A n p v : V}
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hv : IsInternalAssignment A n v) (x : V) :
    x ∈ internalGodelEval (internalGodelInputAssignment A n v) (internalGodelSeparationExpr n p) ↔
      x ∈ A ∧ InternalSetEval A ∅ ∅ (assignmentPrepend A n x v) p := by
  let env := internalGodelInputAssignment A n v
  have hA : env ‘ (0 : V) = A := internalGodelInputAssignment_zero hv
  have hSub := internalGodelSatExpr_subset hp env
  have hPin (z : V) := mem_eval_internalGodelPinPrefix hv.1 hv.1 (subset_refl n) env hSub z
  rw [internalGodelSeparationExpr, internalGodelEval_unary, internalGodelUnaryValue_one,
    internalGodelEval_unary, internalGodelUnaryValue_two, mem_domain_iff]
  simp only [kpair_mem_inverse_iff]
  change (∃ t, ⟨t, x⟩ₖ ∈ internalGodelEval env
      (internalGodelPinPrefix n n (internalGodelSatExpr (succ n) p))) ↔ _
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hSat, hParams⟩ := (hPin _).mp ht
    have hBox := hSub _ hSat
    rw [hA, internalGodelTupleProduct_succ hv.1] at hBox
    have hx := (kpair_mem_iff.mp hBox).2
    have hShape := ((mem_internalGodelTupleProduct_iff (ω_succ_closed hv.1)
      (env ‘ (0 : V)) (⟨t, x⟩ₖ : V)).mp (hSub _ hSat)).1
    have hCode : (⟨t, x⟩ₖ : V) =
        internalGodelTupleCode (succ n) (assignmentPrepend A n x v) := by
      apply internalGodelTupleCode_eq_of_reads (ω_succ_closed hv.1) hShape
      intro i hi
      rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j, hj, rfl⟩
      · rw [internalGodelTupleRead_zero, kpair.π₂_kpair, assignmentPrepend_zero hv hx]
      · rw [hParams j hj, internalGodelInputAssignment_succ hv hj, assignmentPrepend_succ hv hx hj]
    have hAssignment : IsInternalAssignment (env ‘ (0 : V)) (succ n)
        (assignmentPrepend A n x v) := hA.symm ▸ hv.prepend hx
    have hTruth := (internalGodelSatExpr_code hp hAssignment).mp (hCode ▸ hSat)
    exact ⟨hx, hA ▸ hTruth⟩
  · rintro ⟨hx, hTruth⟩
    let w := assignmentPrepend A n x v
    have hw : IsInternalAssignment (env ‘ (0 : V)) (succ n) w := hA.symm ▸ hv.prepend hx
    have hSat : internalGodelTupleCode (succ n) w ∈
        internalGodelEval env (internalGodelSatExpr (succ n) p) :=
      (internalGodelSatExpr_code hp hw).mpr (hA.symm ▸ hTruth)
    refine ⟨internalGodelTupleCode n v, ?_⟩
    apply (hPin _).mpr
    constructor
    · simpa only [w, internalGodelTupleCode_prepend hv hx] using hSat
    · intro j hj
      rw [internalGodelTupleRead_succ_kpair (IsOrdinal.ω.transitive _ hv.1 _ hj),
        (internalGodelTupleCode_spec hv.1 v).2 j hj, internalGodelInputAssignment_succ hv hj]

/-- Every subset in the fully native Def power set has a genuinely
internally finite ten-operation expression. This direction does not
require a transitive carrier. -/
theorem IsSetDefinableSubset.internallyGodelGenerated {A B : V}
    (h : IsSetDefinableSubset A B) : IsInternalGodelGenerated A B := by
  obtain ⟨hBA, n, p, v, hp, hv, hDef⟩ := h
  refine ⟨n, v, internalGodelSeparationExpr n p, hv,
    internalGodelSeparationExpr_valid hv.1 hp, ?_⟩
  apply mem_ext
  intro x
  rw [mem_eval_internalGodelSeparationExpr hp hv x]
  exact ⟨fun hx ↦ ⟨hBA x hx, (hDef x (hBA x hx)).mp hx⟩,
    fun hx ↦ (hDef x hx.1).mpr hx.2⟩

theorem internallyGodelGenerated_of_mem_definablePowerSet {A B : V}
    (h : B ∈ definablePowerSet A) : IsInternalGodelGenerated A B :=
  (mem_definablePowerSet.mp h).internallyGodelGenerated

/-- The forward Def closure result is uniform over native formula codes,
not merely external quoted formulas. -/
theorem IsSetDefinableSubset.mem_definableClosedClass {A B : V}
    (h : IsSetDefinableSubset A B) {U : V → Prop}
    (hDef : ℒₛₑₜ-predicate[V] U) (hU : IsClosedUnderGodelOperations U)
    (hA : U A) (hMembers : ∀ x ∈ A, U x) : U B :=
  h.internallyGodelGenerated.mem_definableClosedClass hDef hU hA hMembers

end
end FFL.FirstOrder.SetTheory
