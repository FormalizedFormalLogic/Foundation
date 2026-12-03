module

public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelClosure
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelEval
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelSyntax
public import Foundation.FirstOrder.SetTheory.Constructible.TermCertificates
public import Foundation.FirstOrder.SetTheory.Constructible.TruthVerification
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Mathlib.Tactic.FinCases

/-!
# Internal Gödel Reindexing, Depth, and Equality Formulas

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalGodelEqualityFormulas -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native expression inputs with the carrier in the sole free-name slot
and exactly the original parameter context. Unlike the membership trace
input map, no additional dummy element of the carrier is required. -/
noncomputable def internalGodelParameterInputTerms (n : V) : V :=
  internalSetTermCons ({0} : V) n n (internalSetFvar (0 : V)) (internalSetBoundIdentity n)

theorem internalGodelParameterInputTerms_mem_function {n : V} (hn : n ∈ (ω : V)) :
    internalGodelParameterInputTerms n ∈ internalSetTerms ({0} : V) n ^ succ n :=
  internalSetTermCons_mem_function hn (internalSetBoundIdentity_mem_function hn)
    (isInternalSetTerm_fvar_iff.mpr ⟨hn, mem_singleton_iff.mpr rfl⟩)

/-- The carrier-hole term map evaluates to the actual expression input
assignment, including zero and internally nonstandard parameter arities. -/
theorem internalGodelParameterInputTerms_values {A M n v η : V}
    (hv : IsInternalAssignment A n v) (hAM : A ⊆ M)
    (hη : η ∈ M ^ ({0} : V)) (hCarrier : η ‘ (0 : V) = A) :
    internalSetSubstitutionValues M η v (internalGodelParameterInputTerms n) =
      internalGodelInputAssignment A n v := by
  have hA : A ∈ M := hCarrier ▸
    range_subset_of_mem_function hη _ (value_mem_range hη (mem_singleton_iff.mpr rfl))
  have hvM := hv.mono_carrier hAM
  have ht : IsInternalSetTerm ({0} : V) n (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨hv.1, mem_singleton_iff.mpr rfl⟩
  rw [internalGodelParameterInputTerms,
    internalSetSubstitutionValues_termCons hv.1 (internalSetBoundIdentity_mem_function hv.1)
      ht hη hvM, internalSetSubstitutionValues_boundIdentity hη hvM,
    internalSetTermValue_fvar, hCarrier]
  apply nativeFunction_eq_of_values (hvM.prepend hA).2
    (internalGodelInputAssignment_valid_in hv hA hAM).2
  intro i hi
  rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j, hj, rfl⟩
  · rw [assignmentPrepend_zero hvM hA, internalGodelInputAssignment_zero hv]
  · rw [assignmentPrepend_succ hvM hA hj, internalGodelInputAssignment_succ hv hj]

/-- A bounded native formula compares the full outputs of two expressions.
This is not equality of their intersections or membership traces on the
carrier. The semantic specification does not claim to be a locally bounded
syntactic compiler certificate. -/
def IsInternalGodelEqualityFormula (n c d p : V) : Prop :=
  IsInternalBoundedFormula ({0} : V) n p ∧
    ∀ M η v : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
      η ∈ M ^ ({0} : V) → IsInternalAssignment M n v →
      (InternalSetEval M ({0} : V) η v p ↔
        internalGodelEval
          (internalSetSubstitutionValues M η v (internalGodelParameterInputTerms n)) c =
        internalGodelEval
          (internalSetSubstitutionValues M η v (internalGodelParameterInputTerms n)) d)

/-- Simultaneously eliminate both expression values into a full equality
atom before eliminating the distinguished carrier. No intermediate output
needs to belong to the original carrier. -/
theorem IsInternalGodelExpression.exists_equalityFormula {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    ∃ p : V, IsInternalGodelEqualityFormula n c d p := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive _ hc.arity_mem_omega _ (mem_succ_self n)
  have h0 : IsInternalSetTerm ({0} : V) (internalSetNativeContext 2 n)
      (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2, internalSetNativeContext_prefixIndex hn (0 : Fin 2)⟩
  have h1 : IsInternalSetTerm ({0} : V) (internalSetNativeContext 2 n)
      (internalSetBvar (1 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2, internalSetNativeContext_prefixIndex hn (1 : Fin 2)⟩
  have hr : (0 : V) ∈ (2 : V) := by simp
  have hp : IsInternalBoundedFormula ({0} : V) (internalSetNativeContext 2 n)
      (internalSetRel 0 (internalSetBvar 0) (internalSetBvar 1)) := .rel hr h0 h1
  let G : Fin 2 → V → V := ![(fun w ↦ internalGodelEval w c), (fun w ↦ internalGodelEval w d)]
  have hG : ∀ i, IsInternalSetBoundedFunctionCertificate (succ n) (G i) :=
    Fin.cases hc.boundedFunctionCertificate
      (Fin.cases hd.boundedFunctionCertificate (fun i ↦ Fin.elim0 i))
  have ht := internalGodelParameterInputTerms_mem_function hn
  obtain ⟨p, hp, hEval⟩ := exists_internalSetBoundedPrefixElimination G hG hn ht hp
  refine ⟨p, hp, ?_⟩
  intro M η v hM hC hη hv
  have hw := internalSetSubstitutionValues_mem_function ht hη hv
  have hValues (i : Fin 2) : G i (internalSetSubstitutionValues M η v
      (internalGodelParameterInputTerms n)) ∈ M := (hG i).1 M _ hM hC hw
  rw [hEval M η v hM hC hη hv,
    internalSetEval_rel (internalAssignmentPrefix_valid hv hValues) hr h0 h1,
    internalSetAtomicTruth_eq, internalSetTermValue_bvar, internalSetTermValue_bvar]
  have hZero := internalAssignmentPrefix_value hv hValues (0 : Fin 2)
  have hOne := internalAssignmentPrefix_value hv hValues (1 : Fin 2)
  change (internalAssignmentPrefix M n
      (fun i ↦ G i (internalSetSubstitutionValues M η v
        (internalGodelParameterInputTerms n))) v) ‘ (0 : V) =
      internalGodelEval (internalSetSubstitutionValues M η v
        (internalGodelParameterInputTerms n)) c at hZero
  change (internalAssignmentPrefix M n
      (fun i ↦ G i (internalSetSubstitutionValues M η v
        (internalGodelParameterInputTerms n))) v) ‘ (1 : V) =
      internalGodelEval (internalSetSubstitutionValues M η v
        (internalGodelParameterInputTerms n)) d at hOne
  rw [hZero, hOne]

/-- Carrier elimination preserves full output equality. The syntax is
chosen before the transitive set or its parameter assignment, and its
bound context is exactly the original parameter arity. -/
theorem IsInternalGodelEqualityFormula.exists_carrierFreeFormula {n c d p : V}
    (hp : IsInternalGodelEqualityFormula n c d p) :
    ∃ q : V, IsInternalSetFormula (∅ : V) n q ∧
      ∀ A : V, IsTransitive A → ∀ v : V, IsInternalAssignment A n v →
        (InternalSetEval A ∅ ∅ v q ↔
          internalGodelEval (internalGodelInputAssignment A n v) c =
          internalGodelEval (internalGodelInputAssignment A n v) d) := by
  have hNames : (insert (0 : V) (∅ : V)) = ({0} : V) := by
    ext i
    simp
  have hp' : IsInternalBoundedFormula (insert (0 : V) (∅ : V)) n p :=
    hNames.symm ▸ hp.1
  obtain ⟨q, hq⟩ := hp'.exists_carrierElimination
  refine ⟨q, hq.1, ?_⟩
  intro A hA v hv
  obtain ⟨M, hSeed, hM, hClosed⟩ := exists_transitive_godel_closed_hull ({A} : V)
  have hAMem : A ∈ M := hSeed A (mem_singleton_iff.mpr rfl)
  have hAM : A ⊆ M := hM.transitive A hAMem
  let η := quoteNativeTuple ![A]
  have hη : η ∈ M ^ ({0} : V) := by
    rw [← one_def]
    exact quoteNativeTuple_mem_function ![A] (Fin.cases hAMem (fun i ↦ Fin.elim0 i))
  have hCarrier : η ‘ (0 : V) = A := quoteNativeTuple_value ![A] 0
  have hFree : (∅ : V) ∈ A ^ (∅ : V) := (IsInternalAssignment.empty A).2
  have hElim := hq.2 A M ∅ η v hA hAM hv hFree hCarrier
    (fun i hi ↦ False.elim (not_mem_empty hi))
  rw [hNames] at hElim
  have hSem := hp.2 M η v hM hClosed hη (hv.mono_carrier hAM)
  rw [internalGodelParameterInputTerms_values hv hAM hη hCarrier] at hSem
  exact hElim.symm.trans hSem

/-- Full native output equality is expressible over every transitive
carrier using only the original element-parameters, even when one or
both outputs lie outside that carrier. -/
theorem IsInternalGodelExpression.exists_setEqualityFormula {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    ∃ q : V, IsInternalSetFormula (∅ : V) n q ∧
      ∀ A : V, IsTransitive A → ∀ v : V, IsInternalAssignment A n v →
        (InternalSetEval A ∅ ∅ v q ↔
          internalGodelEval (internalGodelInputAssignment A n v) c =
          internalGodelEval (internalGodelInputAssignment A n v) d) := by
  obtain ⟨p, hp⟩ := hc.exists_equalityFormula hd
  exact hp.exists_carrierFreeFormula

/-- The same full-output comparison is a row of the uniform graph-based
native satisfaction relation. Its formula is hereditarily finite in the
ambient model; the native arity and expression depth need not be externally
standard. This does not assert a bounded checker linking expression codes
to this chosen syntax, or a bound for a whole equality-consumer relation. -/
theorem IsInternalGodelExpression.exists_setEqualityFormula_in_satisfaction {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    ∃ q ∈ cumulativeHierarchy (ω : V), IsInternalSetFormula (∅ : V) n q ∧
      ∀ A : V, IsTransitive A → ∀ v : V, IsInternalAssignment A n v →
        ((⟨q, v⟩ₖ : V) ∈ nativeClosedAssignmentSatisfaction A ↔
          internalGodelEval (internalGodelInputAssignment A n v) c =
          internalGodelEval (internalGodelInputAssignment A n v) d) := by
  obtain ⟨q, hq, hEval⟩ := hc.exists_setEqualityFormula hd
  refine ⟨q, hq.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _), hq, ?_⟩
  intro A hA v hv
  exact kpair_mem_nativeClosedAssignmentSatisfaction_iff.trans (hEval A hA v hv)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelParameterAmalgamationLocal -/

namespace FFL.FirstOrder.SetTheory
section

/-- Check a reindexing of two supplied assignment graphs, including coordinate zero.
All value witnesses are bounded by the actual common assignment carrier. -/
def boundedGodelAssignmentReindex {ξ : Type*} {j : ℕ}
    (f g ρ D E B : Semiterm ℒₛₑₜ ξ j) : Semiformula ℒₛₑₜ ξ j :=
  boundedFunctionGraph ρ D E ⋏
    membershipBall D (membershipBex (Rew.bShift E)
      (membershipBex (Rew.bShift (Rew.bShift B))
        (boundedPairMemGraph (Rew.bShift (Rew.bShift (Rew.bShift ρ))) #2 #1 ⋏
          (boundedValueGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift f))) #2 ⋏
            boundedValueGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift g))) #1))))

theorem boundedGodelAssignmentReindex_membershipBounded {ξ : Type*} {j : ℕ}
    (f g ρ D E B : Semiterm ℒₛₑₜ ξ j) :
    IsMembershipBounded (boundedGodelAssignmentReindex f g ρ D E B) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball _ (.bex _ (.bex _ (.and (boundedPairMemGraph_membershipBounded _ _ _)
      (.and (boundedValueGraph_membershipBounded _ _ _) (boundedValueGraph_membershipBounded _ _
        _))))))

/-- Seven auxiliaries N,M,K,B,gv,gw,gu precede the original arguments
A, n, m, v, w, k, u, rho, chi. Their reversed order occupies coordinates zero through six. -/
def boundedInternalGodelParameterAmalgamationWitness : Semisentence ℒₛₑₜ 16 :=
  boundedNaturalGraph #8 ⋏ (boundedNaturalGraph #9 ⋏ (boundedNaturalGraph #12 ⋏
  (boundedFunctionGraph #10 #8 #7 ⋏ (boundedFunctionGraph #11 #9 #7 ⋏
  (boundedFunctionGraph #13 #12 #7 ⋏ (boundedInsertGraph #3 #7 #7 ⋏
  ((boundedAssignmentPrependWitness.subst ![#2, #3, #8, #7, #10, #6]) ⋏
  ((boundedAssignmentPrependWitness.subst ![#1, #3, #9, #7, #11, #5]) ⋏
  ((boundedAssignmentPrependWitness.subst ![#0, #3, #12, #7, #13, #4]) ⋏
  (boundedGodelAssignmentReindex #2 #0 #14 #6 #4 #3 ⋏
    boundedGodelAssignmentReindex #1 #0 #15 #5 #4 #3))))))))))

theorem boundedInternalGodelParameterAmalgamationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelParameterAmalgamationWitness :=
  .and (boundedNaturalGraph_membershipBounded _) (.and (boundedNaturalGraph_membershipBounded _)
    (.and (boundedNaturalGraph_membershipBounded _) (.and (boundedFunctionGraph_membershipBounded
      _ _ _)
      (.and (boundedFunctionGraph_membershipBounded _ _ _) (.and
        (boundedFunctionGraph_membershipBounded _ _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (.and (boundedAssignmentPrependWitness_membershipBounded.subst _)
            (.and (boundedAssignmentPrependWitness_membershipBounded.subst _)
              (.and (boundedAssignmentPrependWitness_membershipBounded.subst _)
                (.and (boundedGodelAssignmentReindex_membershipBounded _ _ _ _ _ _)
                  (boundedGodelAssignmentReindex_membershipBounded _ _ _ _ _ _)))))))))))

def internalGodelParameterAmalgamationFormula : Semisentence ℒₛₑₜ 9 :=
  ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ boundedInternalGodelParameterAmalgamationWitness

theorem internalGodelParameterAmalgamationFormula_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelParameterAmalgamationFormula :=
  (IsLevyFormula.of_bounded 𝚷
    boundedInternalGodelParameterAmalgamationWitness_membershipBounded).sigma
    |>.exs.exs.exs.exs.exs.exs

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedGodelAssignmentReindex_iff {ξ : Type*} {j : ℕ}
    (f g ρ D E B : Semiterm ℒₛₑₜ ξ j) (e : Fin j → V) (ε : ξ → V)
    (hf : f.val e ε ∈ B.val e ε ^ D.val e ε)
    (_hg : g.val e ε ∈ B.val e ε ^ E.val e ε) :
    Semiformula.Eval (M := V) e ε (boundedGodelAssignmentReindex f g ρ D E B) ↔
      ρ.val e ε ∈ E.val e ε ^ D.val e ε ∧
        ∀ i ∈ D.val e ε,
          (g.val e ε) ‘ ((ρ.val e ε) ‘ i) = (f.val e ε) ‘ i := by
  have hEval : Semiformula.Eval (M := V) e ε (boundedGodelAssignmentReindex f g ρ D E B) ↔
      ρ.val e ε ∈ E.val e ε ^ D.val e ε ∧
        ∀ i ∈ D.val e ε, ∃ a ∈ E.val e ε, ∃ b ∈ B.val e ε,
          ⟨i, a⟩ₖ ∈ ρ.val e ε ∧ b = (f.val e ε) ‘ i ∧ b = (g.val e ε) ‘ a := by
    simp only [boundedGodelAssignmentReindex, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq, eval_boundedFunctionGraph_iff, eval_membershipBall,
      eval_membershipBex, eval_boundedPairMemGraph_iff, eval_boundedValueGraph_iff,
        Semiterm.val_bShift,
      Semiterm.val_bvar, Matrix.cons_val]
  rw [hEval]
  constructor
  · rintro ⟨hρ, h⟩
    refine ⟨hρ, fun i hi ↦ ?_⟩
    obtain ⟨a, _ha, b, _hb, hia, hf', hg'⟩ := h i hi
    rw [value_eq_of_kpair_mem hρ hia]
    exact hg'.symm.trans hf'
  · rintro ⟨hρ, h⟩
    refine ⟨hρ, fun i hi ↦ ⟨(ρ.val e ε) ‘ i,
      range_subset_of_mem_function hρ _ (value_mem_range hρ hi),
      (f.val e ε) ‘ i, range_subset_of_mem_function hf _ (value_mem_range hf hi),
      ?_, rfl, (h i hi).symm⟩⟩
    let := IsFunction.of_mem hρ
    exact (IsFunction.value_eq_iff_kpair_mem (by simpa only [domain_eq_of_mem_function hρ] using
      hi)).mp rfl

/-- The same data as native input amalgamation, retaining both original assignment guards. -/
def IsInternalGodelParameterAmalgamation (A n m v w k u ρ χ : V) : Prop :=
  IsInternalAssignment A n v ∧ IsInternalAssignment A m w ∧ IsInternalAssignment A k u ∧
    ρ ∈ (succ k) ^ (succ n) ∧ χ ∈ (succ k) ^ (succ m) ∧
      (∀ i ∈ succ n, (internalGodelInputAssignment A k u) ‘ (ρ ‘ i) =
        (internalGodelInputAssignment A n v) ‘ i) ∧
      (∀ i ∈ succ m, (internalGodelInputAssignment A k u) ‘ (χ ‘ i) =
        (internalGodelInputAssignment A m w) ‘ i)

private theorem amalgamation_carrier_eq (A : V) : insert A A = A ∪ ({A} : V) := by
  ext x
  simp only [mem_insert, mem_union_iff, mem_singleton_iff, or_comm]

private theorem amalgamation_witness_eval (e : Fin 16 → V) :
    V ⊧/e boundedInternalGodelParameterAmalgamationWitness ↔
      e 6 = succ (e 8) ∧ e 5 = succ (e 9) ∧ e 4 = succ (e 12) ∧
        e 3 = insert (e 7) (e 7) ∧
        e 2 = internalGodelInputAssignment (e 7) (e 8) (e 10) ∧
        e 1 = internalGodelInputAssignment (e 7) (e 9) (e 11) ∧
        e 0 = internalGodelInputAssignment (e 7) (e 12) (e 13) ∧
        IsInternalGodelParameterAmalgamation (e 7) (e 8) (e 9) (e 10) (e 11) (e 12) (e 13) (e 14)
          (e 15) := by
  have hBase : V ⊧/e boundedInternalGodelParameterAmalgamationWitness ↔
      e 8 ∈ (ω : V) ∧ e 9 ∈ (ω : V) ∧ e 12 ∈ (ω : V) ∧
      e 10 ∈ (e 7) ^ (e 8) ∧ e 11 ∈ (e 7) ^ (e 9) ∧ e 13 ∈ (e 7) ^ (e 12) ∧
      e 3 = insert (e 7) (e 7) ∧
      (e 6 = succ (e 8) ∧ e 2 = assignmentPrepend (e 3) (e 8) (e 7) (e 10)) ∧
      (e 5 = succ (e 9) ∧ e 1 = assignmentPrepend (e 3) (e 9) (e 7) (e 11)) ∧
      (e 4 = succ (e 12) ∧ e 0 = assignmentPrepend (e 3) (e 12) (e 7) (e 13)) ∧
      (V ⊧/e (boundedGodelAssignmentReindex #2 #0 #14 #6 #4 #3)) ∧
      (V ⊧/e (boundedGodelAssignmentReindex #1 #0 #15 #5 #4 #3)) := by
    simp only [boundedInternalGodelParameterAmalgamationWitness, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq, eval_boundedNaturalGraph_iff, eval_boundedFunctionGraph_iff,
      eval_boundedInsertGraph_iff, Semiformula.eval_substs,
      eval_boundedAssignmentPrependWitness_iff, Function.comp_apply,
      Semiterm.val_bvar, Matrix.cons_val]
  rw [hBase]
  constructor
  · rintro ⟨hn, hm, hk, hv, hw, hu, hB, ⟨hN, hv'⟩, ⟨hM, hw'⟩, ⟨hK, hu'⟩, hρ, hχ⟩
    have hvA : IsInternalAssignment (e 7) (e 8) (e 10) := ⟨hn, hv⟩
    have hwA : IsInternalAssignment (e 7) (e 9) (e 11) := ⟨hm, hw⟩
    have huA : IsInternalAssignment (e 7) (e 12) (e 13) := ⟨hk, hu⟩
    have hvEq : e 2 = internalGodelInputAssignment (e 7) (e 8) (e 10) := by
      simpa only [internalGodelInputAssignment, hB, amalgamation_carrier_eq] using hv'
    have hwEq : e 1 = internalGodelInputAssignment (e 7) (e 9) (e 11) := by
      simpa only [internalGodelInputAssignment, hB, amalgamation_carrier_eq] using hw'
    have huEq : e 0 = internalGodelInputAssignment (e 7) (e 12) (e 13) := by
      simpa only [internalGodelInputAssignment, hB, amalgamation_carrier_eq] using hu'
    have hvF : e 2 ∈ (e 3) ^ (e 6) := by
      simpa only [hvEq, hB, hN,
        amalgamation_carrier_eq] using (internalGodelInputAssignment_valid hvA).2
    have hwF : e 1 ∈ (e 3) ^ (e 5) := by
      simpa only [hwEq, hB, hM,
        amalgamation_carrier_eq] using (internalGodelInputAssignment_valid hwA).2
    have huF : e 0 ∈ (e 3) ^ (e 4) := by
      simpa only [huEq, hB, hK,
        amalgamation_carrier_eq] using (internalGodelInputAssignment_valid huA).2
    have hρ' := (eval_boundedGodelAssignmentReindex_iff #2 #0 #14 #6 #4 #3 e Empty.elim hvF
      huF).mp hρ
    have hχ' := (eval_boundedGodelAssignmentReindex_iff #1 #0 #15 #5 #4 #3 e Empty.elim hwF
      huF).mp hχ
    refine ⟨hN, hM, hK, hB, hvEq, hwEq, huEq, hvA, hwA, huA, ?_, ?_, ?_, ?_⟩
    · simpa only [Semiterm.val_bvar, hN, hK] using hρ'.1
    · simpa only [Semiterm.val_bvar, hM, hK] using hχ'.1
    · simpa only [Semiterm.val_bvar, hN, hvEq, huEq] using hρ'.2
    · simpa only [Semiterm.val_bvar, hM, hwEq, huEq] using hχ'.2
  · rintro ⟨hN, hM, hK, hB, hvEq, hwEq, huEq, hvA, hwA, huA, hρ, hχ, hρV, hχV⟩
    have hvF : e 2 ∈ (e 3) ^ (e 6) := by
      simpa only [hvEq, hB, hN,
        amalgamation_carrier_eq] using (internalGodelInputAssignment_valid hvA).2
    have hwF : e 1 ∈ (e 3) ^ (e 5) := by
      simpa only [hwEq, hB, hM,
        amalgamation_carrier_eq] using (internalGodelInputAssignment_valid hwA).2
    have huF : e 0 ∈ (e 3) ^ (e 4) := by
      simpa only [huEq, hB, hK,
        amalgamation_carrier_eq] using (internalGodelInputAssignment_valid huA).2
    refine ⟨hvA.1, hwA.1, huA.1, hvA.2, hwA.2, huA.2, hB,
      ⟨hN, ?_⟩, ⟨hM, ?_⟩, ⟨hK, ?_⟩, ?_, ?_⟩
    · simpa only [internalGodelInputAssignment, hB, amalgamation_carrier_eq] using hvEq
    · simpa only [internalGodelInputAssignment, hB, amalgamation_carrier_eq] using hwEq
    · simpa only [internalGodelInputAssignment, hB, amalgamation_carrier_eq] using huEq
    · apply (eval_boundedGodelAssignmentReindex_iff #2 #0 #14 #6 #4 #3 e Empty.elim hvF huF).mpr
      simpa only [Semiterm.val_bvar, hN, hK, hvEq, huEq] using And.intro hρ hρV
    · apply (eval_boundedGodelAssignmentReindex_iff #1 #0 #15 #5 #4 #3 e Empty.elim hwF huF).mpr
      simpa only [Semiterm.val_bvar, hM, hK, hwEq, huEq] using And.intro hχ hχV

/-- Local exactness uses only transitivity and containment of the actual seven witnesses. -/
theorem evalInSet_internalGodelParameterAmalgamationFormula_of_witnesses
    {M A n m v w k u ρ χ : V} (hM : IsTransitive M)
    (he : ∀ i, (![A, n, m, v, w, k, u, ρ, χ] : Fin 9 → V) i ∈ M)
    (hW : ∀ i, (![succ n, succ m, succ k, insert A A,
      internalGodelInputAssignment A n v, internalGodelInputAssignment A m w,
      internalGodelInputAssignment A k u] : Fin 7 → V) i ∈ M) :
    evalInSet M ![A, n, m, v, w, k, u, ρ, χ] Empty.elim internalGodelParameterAmalgamationFormula ↔
      IsInternalGodelParameterAmalgamation A n m v w k u ρ χ := by
  have hLeaf (N P K B f g h : V) (hN : N ∈ M) (hP : P ∈ M) (hK : K ∈ M)
      (hB : B ∈ M) (hf : f ∈ M) (hg : g ∈ M) (hh : h ∈ M) :
      evalInSet M (h :> g :> f :> B :> K :> P :> N :> ![A, n, m, v, w, k, u, ρ, χ]) Empty.elim
        boundedInternalGodelParameterAmalgamationWitness ↔
      N = succ n ∧ P = succ m ∧ K = succ k ∧ B = insert A A ∧
        f = internalGodelInputAssignment A n v ∧ g = internalGodelInputAssignment A m w ∧
        h = internalGodelInputAssignment A k u ∧
          IsInternalGodelParameterAmalgamation A n m v w k u ρ χ := by
    let e : Fin 16 → V := h :> g :> f :> B :> K :> P :> N :> ![A, n, m, v, w, k, u, ρ, χ]
    have hArgs : ∀ i, e i ∈ M := Fin.cases hh (Fin.cases hg (Fin.cases hf
      (Fin.cases hB (Fin.cases hK (Fin.cases hP (Fin.cases hN he))))))
    exact (boundedInternalGodelParameterAmalgamationWitness_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim hArgs (fun i ↦ nomatch i)).trans
      (amalgamation_witness_eval e)
  simp only [internalGodelParameterAmalgamationFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨N, hN, P, hP, K, hK, B, hB, f, hf, g, hg, h, hh, hEval⟩
    exact ((hLeaf N P K B f g h hN hP hK hB hf hg hh).mp hEval).2.2.2.2.2.2.2
  · intro h
    exact ⟨succ n, hW 0, succ m, hW 1, succ k, hW 2, insert A A, hW 3,
      internalGodelInputAssignment A n v, hW 4, internalGodelInputAssignment A m w, hW 5,
      internalGodelInputAssignment A k u, hW 6,
      (hLeaf _ _ _ _ _ _ _ (hW 0) (hW 1) (hW 2) (hW 3) (hW 4) (hW 5) (hW 6)).mpr
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h⟩⟩


private theorem amalgamation_map_hf {n k ρ : V} (hn : n ∈ (ω : V))
    (hk : k ∈ (ω : V)) (hρ : ρ ∈ k ^ n) : ρ ∈ cumulativeHierarchy (ω : V) := by
  apply (IsFunction.of_mem hρ).mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
    (by rw [domain_eq_of_mem_function hρ]; exact mem_cumulativeHierarchy_omega_of_mem_omega hn)
    (by rw [domain_eq_of_mem_function hρ]; exact IsFinite.of_mem_ω hn)
  intro i hi
  have hin : i ∈ n := by simpa only [domain_eq_of_mem_function hρ] using hi
  exact mem_cumulativeHierarchy_omega_of_mem_omega
    (IsOrdinal.ω.transitive _ hk _ (range_subset_of_mem_function hρ _ (value_mem_range hρ hin)))

private theorem amalgamation_witnesses_mem {α n m v w k u ρ χ : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (h : IsInternalGodelParameterAmalgamation (constructibleHierarchy α) n m v w k u ρ χ) :
    ∀ i, (![succ n, succ m, succ k, insert (constructibleHierarchy α) (constructibleHierarchy α),
      internalGodelInputAssignment (constructibleHierarchy α) n v,
      internalGodelInputAssignment (constructibleHierarchy α) m w,
      internalGodelInputAssignment (constructibleHierarchy α) k u] : Fin 7 → V) i ∈
        constructibleHierarchy (constructibleStageAdvance α 4) := by
  let A := constructibleHierarchy α
  have hA : A ∈ constructibleHierarchy (succ α) := constructibleHierarchy_mem_succ hα
  have hSub : A ∪ ({A} : V) ⊆ constructibleHierarchy (succ α) := by
    intro x hx
    rcases mem_union_iff.mp hx with hx | hx
    · exact constructibleHierarchy_advance_mono hα (show 0 ≤ 1 by decide) x hx
    · exact (mem_singleton_iff.mp hx) ▸ hA
  have hB : insert A A ∈ constructibleHierarchy (succ (succ α)) := by
    rw [constructibleHierarchy_succ hα.succ]
    apply mem_definablePowerSet_of_evalInSet (Semiformula.rel Language.Set.Rel.mem ![#0, #1] ⋎
      Semiformula.rel Language.Set.Rel.eq ![#0, #1]) ![A]
    · intro i; fin_cases i; exact hA
    · exact (amalgamation_carrier_eq A).symm ▸ hSub
    · intro x hx
      rw [evalInSet_or_iff, evalInSet_rel_iff, evalInSet_rel_iff]
      change x ∈ insert A A ↔ (x ∈ A ∨ x = A)
      rw [mem_insert]
      exact or_comm
  have hω' : (ω : V) ⊆ constructibleHierarchy (succ α) :=
    subset_trans hω (constructibleHierarchy_advance_mono hα (show 0 ≤ 1 by decide))
  have hInput {q f : V} (hf : IsInternalAssignment A q f) :
      internalGodelInputAssignment A q f ∈
        constructibleHierarchy (constructibleStageAdvance α 4) := by
    simpa only [constructibleStageAdvance] using
      (internalGodelInputAssignment_valid hf).mem_constructibleHierarchy_advance_three hα.succ
        hω' hSub
  have hNat {q : V} (hq : q ∈ (ω : V)) : succ q ∈
      constructibleHierarchy (constructibleStageAdvance α 4) :=
    constructibleHierarchy_advance_mono hα (show 0 ≤ 4 by decide) _
      (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω _
        (mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hq)))
  exact Fin.cases (hNat h.1.1) (Fin.cases (hNat h.2.1.1) (Fin.cases (hNat h.2.2.1.1)
    (Fin.cases (constructibleHierarchy_advance_mono hα (show 2 ≤ 4 by decide) _ hB)
      (Fin.cases (hInput h.1) (Fin.cases (hInput h.2.1)
        (Fin.cases (hInput h.2.2.1) (fun i ↦ Fin.elim0 i)))))))

/-- The actual prepend graphs cost four stages, regardless of native parameter lengths. -/
theorem evalInSet_internalGodelParameterAmalgamationFormula_of_advance_four_subset
    {α M n m v w k u ρ χ : V} (hα : IsOrdinal α)
    (hω : (ω : V) ⊆ constructibleHierarchy α) (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 4) ⊆ M)
    (he : ∀ i, (![constructibleHierarchy α, n, m, v, w, k, u, ρ, χ] : Fin 9 → V) i ∈ M) :
    evalInSet M ![constructibleHierarchy α, n, m, v, w, k, u, ρ, χ] Empty.elim
      internalGodelParameterAmalgamationFormula ↔
      IsInternalGodelParameterAmalgamation (constructibleHierarchy α) n m v w k u ρ χ := by
  constructor
  · intro hEval
    -- Soundness needs no assumption that the proposed witnesses are genuine.
    have hTransfer : ∀ (N P K B f g h : V), N ∈ M → P ∈ M → K ∈ M → B ∈ M →
        f ∈ M → g ∈ M → h ∈ M →
        evalInSet M (h :> g :> f :> B :> K :> P :> N :>
          ![constructibleHierarchy α, n, m, v, w, k, u, ρ, χ]) Empty.elim
          boundedInternalGodelParameterAmalgamationWitness →
        IsInternalGodelParameterAmalgamation (constructibleHierarchy α) n m v w k u ρ χ := by
      intro N P K B f g h hN hP hK hB hf hg hh hEval
      let e : Fin 16 → V := h :> g :> f :> B :> K :> P :> N :>
        ![constructibleHierarchy α, n, m, v, w, k, u, ρ, χ]
      have hArgs : ∀ i, e i ∈ M := Fin.cases hh (Fin.cases hg (Fin.cases hf
        (Fin.cases hB (Fin.cases hK (Fin.cases hP (Fin.cases hN he))))))
      have hAmbient :=
        (boundedInternalGodelParameterAmalgamationWitness_membershipBounded.evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim hArgs (fun i ↦ nomatch i)).mp hEval
      exact ((amalgamation_witness_eval e).mp hAmbient).2.2.2.2.2.2.2
    simp only [internalGodelParameterAmalgamationFormula, evalInSet_exs_iff] at hEval
    obtain ⟨N, hN, P, hP, K, hK, B, hB, f, hf, g, hg, h, hh, hEval⟩ := hEval
    exact hTransfer N P K B f g h hN hP hK hB hf hg hh hEval
  · intro h
    apply (evalInSet_internalGodelParameterAmalgamationFormula_of_witnesses hM he ?_).mpr h
    intro i
    exact hBound _ (amalgamation_witnesses_mem hα hω h i)

theorem exists_internalGodelParameterAmalgamation_with_bounds
    {α n m v w : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hv : IsInternalAssignment (constructibleHierarchy α) n v)
    (hw : IsInternalAssignment (constructibleHierarchy α) m w) :
    ∃ k u ρ χ : V, IsInternalGodelParameterAmalgamation (constructibleHierarchy α) n m v w k u ρ χ ∧
      u ∈ constructibleHierarchy (constructibleStageAdvance α 3) ∧
        ρ ∈ cumulativeHierarchy (ω : V) ∧ χ ∈ cumulativeHierarchy (ω : V) := by
  obtain ⟨k, u, ρ, χ, hu, hρ, hχ, hρV, hχV⟩ := hv.amalgamate_godelInputs hw
  exact ⟨k, u, ρ, χ, ⟨hv, hw, hu, hρ, hχ, hρV, hχV⟩,
    hu.mem_constructibleHierarchy_advance_three hα hω (subset_refl _),
    amalgamation_map_hf (ω_succ_closed hv.1) (ω_succ_closed hu.1) hρ,
    amalgamation_map_hf (ω_succ_closed hw.1) (ω_succ_closed hu.1) hχ⟩

theorem exists_evalInSet_internalGodelParameterAmalgamationFormula_of_advance_four_subset
    {α M n m v w : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M) (hBound : constructibleHierarchy (constructibleStageAdvance α 4) ⊆ M)
    (hv : IsInternalAssignment (constructibleHierarchy α) n v)
    (hw : IsInternalAssignment (constructibleHierarchy α) m w) :
    ∃ k u ρ χ : V,
      (∀ i, (![constructibleHierarchy α, n, m, v, w, k, u, ρ, χ] : Fin 9 → V) i ∈ M) ∧
      evalInSet M ![constructibleHierarchy α, n, m, v, w, k, u, ρ, χ] Empty.elim
        internalGodelParameterAmalgamationFormula := by
  obtain ⟨k, u, ρ, χ, h, hU, hρHF, hχHF⟩ :=
    exists_internalGodelParameterAmalgamation_with_bounds hα hω hv hw
  have hUp {j : ℕ} (hj : j ≤ 4) : constructibleHierarchy (constructibleStageAdvance α j) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hj) hBound
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 4 by decide))
  have he : ∀ i, (![constructibleHierarchy α, n, m, v, w, k, u, ρ, χ] : Fin 9 → V) i ∈ M :=
    Fin.cases (hUp (show 1 ≤ 4 by decide) _ (constructibleHierarchy_mem_succ hα))
      (Fin.cases (hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hv.1))
        (Fin.cases (hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hw.1))
          (Fin.cases (hUp (show 3 ≤ 4 by decide) _
            (hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl _)))
            (Fin.cases (hUp (show 3 ≤ 4 by decide) _
              (hw.mem_constructibleHierarchy_advance_three hα hω (subset_refl _)))
              (Fin.cases (hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega h.2.2.1.1))
                (Fin.cases (hUp (show 3 ≤ 4 by decide) _ hU)
                  (Fin.cases (hHF _ hρHF) (Fin.cases (hHF _ hχHF) (fun i ↦ Fin.elim0 i)))))))))
  exact ⟨k, u, ρ, χ, he,
    (evalInSet_internalGodelParameterAmalgamationFormula_of_advance_four_subset hα hω hM hBound
      he).mpr h⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelReindexingCertificates -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A sparse syntax-rebuilding row. Source children are actual graph
keys; variable payloads use the unchanged total raw map lookup. -/
def InternalGodelReindexRow (σ D f c y : V) : Prop :=
  (∃ i, c = internalGodelVar i ∧ y = internalGodelVar (σ ‘ i)) ∨
  (∃ o ∈ (5 : V), ∃ a ∈ D, ∃ b ∈ D,
    c = internalGodelBinary o a b ∧ y = internalGodelBinary o (f ‘ a) (f ‘ b)) ∨
  (∃ o ∈ (5 : V), ∃ a ∈ D,
    c = internalGodelUnary o a ∧ y = internalGodelUnary o (f ‘ a))

instance InternalGodelReindexRow.definable :
    ℒₛₑₜ-relation₅[V] InternalGodelReindexRow := by
  unfold InternalGodelReindexRow
  zdef

def IsInternalGodelReindexGraph (σ f : V) : Prop :=
  IsFunction f ∧ ∀ c ∈ domain f, InternalGodelReindexRow σ (domain f) f c (f ‘ c)

instance IsInternalGodelReindexGraph.definable :
    ℒₛₑₜ-relation[V] IsInternalGodelReindexGraph := by
  unfold IsInternalGodelReindexGraph
  zdef

/-- Rank induction is native to the ambient model. Histories need not
be externally finite and no arity or grammar premise is needed for soundness. -/
theorem internalGodelReindexGraph_correct {σ f c : V}
    (hf : IsInternalGodelReindexGraph σ f) (hc : c ∈ domain f) :
    f ‘ c = internalGodelReindex σ c := by
  have hAll : ∀ c : V, True → ∀ σ f, IsInternalGodelReindexGraph σ f →
      c ∈ domain f → f ‘ c = internalGodelReindex σ c := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ ∀ σ f, IsInternalGodelReindexGraph σ f →
        c ∈ domain f → f ‘ c = internalGodelReindex σ c) (by zdef)
    intro c _ ih σ f hf hc
    rcases hf.2 c hc with ⟨i, rfl, hy⟩ | ⟨o, _ho, a, ha, b, hb, rfl, hy⟩ | ⟨o, _ho, a, ha, rfl, hy⟩
    · exact hy.trans (internalGodelReindex_var σ i).symm
    · rw [hy, ih a trivial (rank_lt_internalGodelBinary_left o a b) σ f hf ha,
        ih b trivial (rank_lt_internalGodelBinary_right o a b) σ f hf hb,
          internalGodelReindex_binary]
    · rw [hy, ih a trivial (rank_lt_internalGodelUnary o a) σ f hf ha, internalGodelReindex_unary]
  exact hAll c trivial σ f hf hc

theorem internalGodelReindexGraph_pair_correct {σ f c y : V}
    (hf : IsInternalGodelReindexGraph σ f) (hPair : (⟨c, y⟩ₖ : V) ∈ f) :
    y = internalGodelReindex σ c :=
  (value_eq_of_kpair_mem hf.1.mem_function hPair).symm.trans
    (internalGodelReindexGraph_correct hf (mem_domain_of_kpair_mem hPair))

/-- HF of the raw reindexing map suffices for output HF. Its entries
need not themselves be natural numbers; target grammar is a separate fact. -/
theorem internalGodelReindex_mem_cumulativeHierarchy_omega_of_hf {n c σ : V}
    (hc : IsInternalGodelExpression n c) (hσ : σ ∈ cumulativeHierarchy (ω : V)) :
    internalGodelReindex σ c ∈ cumulativeHierarchy (ω : V) := by
  have hAll : ∀ n c : V, IsInternalGodelExpression n c → ∀ σ,
      σ ∈ cumulativeHierarchy (ω : V) → internalGodelReindex σ c ∈ cumulativeHierarchy (ω : V) := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ σ, σ ∈ cumulativeHierarchy (ω : V) →
        internalGodelReindex σ c ∈ cumulativeHierarchy (ω : V)) (by zdef) ?_ ?_ ?_ hc
    · intro n i _hn _hi σ hσ
      rw [internalGodelReindex_var]
      exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
        (IsOrdinal.ω.value_mem_cumulativeHierarchy hσ i)
    · intro n o a b ho _ha _hb ihA ihB σ hσ
      rw [internalGodelReindex_binary]
      exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega one_mem_ω)
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega
            (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho))
          (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy (ihA σ hσ) (ihB σ hσ)))
    · intro n o a ho _ha ih σ hσ
      rw [internalGodelReindex_unary]
      exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega two_mem_ω)
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega
            (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho)) (ih σ hσ))
  exact hAll n c hc σ hσ

theorem internalGodelReindexMap_mem_cumulativeHierarchy_omega {n m σ : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (hσ : σ ∈ m ^ n) :
    σ ∈ cumulativeHierarchy (ω : V) := by
  apply (IsFunction.of_mem hσ).mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
  · rw [domain_eq_of_mem_function hσ]
    exact mem_cumulativeHierarchy_omega_of_mem_omega hn
  · rw [domain_eq_of_mem_function hσ]
    exact IsFinite.of_mem_ω hn
  · intro i hi
    have hi' : i ∈ n := domain_eq_of_mem_function hσ ▸ hi
    exact mem_cumulativeHierarchy_omega_of_mem_omega
      (IsOrdinal.ω.transitive m hm _ (range_subset_of_mem_function hσ _ (value_mem_range hσ hi')))
/-- The existing finite source support is reused. This graph stores only
one actual reindexed value per source subexpression, never a whole table. -/
noncomputable def internalGodelReindexFiniteGraph (σ n c : V) : V :=
  classFunctionRestriction (internalGodelReindex σ) (by zdef) (internalGodelEvaluationSupport n c)

theorem internalGodelReindexFiniteGraph_isGraph {σ n c : V}
    (_hc : IsInternalGodelExpression n c) :
    IsInternalGodelReindexGraph σ (internalGodelReindexFiniteGraph σ n c) := by
  let D := internalGodelEvaluationSupport n c
  let f := internalGodelReindexFiniteGraph σ n c
  let := rank_isOrdinal c
  have hDom : domain f = D := domain_classFunctionRestriction _ _ _
  have hValue {a : V} (ha : a ∈ D) : f ‘ a = internalGodelReindex σ a :=
    value_eq_of_kpair_mem (classFunctionRestriction.isFunction _ _ _).mem_function
      (kpair_mem_classFunctionRestriction.mpr ⟨ha, rfl⟩)
  have hDown {a b : V} (ha : a ∈ D) (hb : IsInternalGodelExpression n b)
      (hRank : rank b ∈ rank a) : b ∈ D :=
    mem_internalGodelEvaluationSupport.mpr
      ⟨cumulativeHierarchy_rank_closed (IsOrdinal.succ (α := rank c)) a
        (mem_internalGodelEvaluationSupport.mp ha).1 b
        ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal a)).mpr hRank), hb⟩
  refine ⟨classFunctionRestriction.isFunction _ _ _, ?_⟩
  intro a ha
  have haD : a ∈ D := hDom ▸ ha
  have hAG := (mem_internalGodelEvaluationSupport.mp haD).2
  change InternalGodelReindexRow σ (domain f) f a (f ‘ a)
  rw [hDom, hValue haD]
  rcases hAG.cases with ⟨i, _hi, rfl⟩ | ⟨o, ho, b, d, rfl, hb, hd⟩ | ⟨o, ho, b, rfl, hb⟩
  · exact .inl ⟨i, rfl, internalGodelReindex_var σ i⟩
  · have hB := hDown haD hb (rank_lt_internalGodelBinary_left o b d)
    have hD := hDown haD hd (rank_lt_internalGodelBinary_right o b d)
    exact .inr (.inl ⟨o, ho, b, hB, d, hD, rfl, by
      rw [hValue hB, hValue hD, internalGodelReindex_binary]⟩)
  · have hB := hDown haD hb (rank_lt_internalGodelUnary o b)
    exact .inr (.inr ⟨o, ho, b, hB, rfl, by rw [hValue hB, internalGodelReindex_unary]⟩)

theorem internalGodelReindexFiniteGraph_mem_cumulativeHierarchy_omega {σ n c : V}
    (hc : IsInternalGodelExpression n c) (hσ : σ ∈ cumulativeHierarchy (ω : V)) :
    internalGodelReindexFiniteGraph σ n c ∈ cumulativeHierarchy (ω : V) := by
  have hStage := cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
    (ω_succ_closed (rank_mem_omega_of_mem_cumulativeHierarchy_omega
      hc.mem_cumulativeHierarchy_omega))
  have hD : internalGodelEvaluationSupport n c ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset hStage sep_subset
  apply classFunctionRestriction_mem_cumulativeHierarchy_omega _ _ hD
  intro a ha
  exact internalGodelReindex_mem_cumulativeHierarchy_omega_of_hf
    (mem_internalGodelEvaluationSupport.mp ha).2 hσ

theorem internalGodelReindexFiniteGraph_pair {σ n c : V}
    (hc : IsInternalGodelExpression n c) :
    (⟨c, internalGodelReindex σ c⟩ₖ : V) ∈ internalGodelReindexFiniteGraph σ n c :=
  kpair_mem_classFunctionRestriction.mpr
    ⟨mem_internalGodelEvaluationSupport.mpr ⟨mem_cumulativeHierarchy_succ_rank c, hc⟩, rfl⟩

section ReindexRows
variable {ξ : Type*} {k m : ℕ}

def boundedInternalGodelReindexVariableRow (y c σ : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  boundedPairComponents c (boundedNumeralGraph 0 #0 ⋏
    boundedPairComponents (boundedLiftTerm 2 y) (boundedNumeralGraph 0 #0 ⋏
      boundedValueGraph #1 (boundedLiftTerm 4 σ) #3))

theorem boundedInternalGodelReindexVariableRow_membershipBounded
    (y c σ : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelReindexVariableRow y c σ) :=
  boundedPairComponents_membershipBounded c
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedPairComponents_membershipBounded _
        (.and (boundedNumeralGraph_membershipBounded _ _) (boundedValueGraph_membershipBounded _
          _ _))))

private theorem reindex_disj_bounded (φ : Fin m → Semiformula ℒₛₑₜ ξ k)
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.disj φ) := by
  induction m with
  | zero => exact .falsum
  | succ m ih => exact .or (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

def boundedInternalGodelReindexRow (y c σ D f B : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  boundedInternalGodelReindexVariableRow y c σ ⋎
    ((Matrix.disj fun j : Fin 5 ↦ membershipBex D (membershipBex (Rew.bShift D)
      (membershipBex (boundedLiftTerm 2 B) (membershipBex (boundedLiftTerm 3 B)
        (boundedGodelBinaryConstructor j (boundedLiftTerm 4 c) #3 #2 ⋏
          (boundedPairMemGraph (boundedLiftTerm 4 f) #3 #1 ⋏
            (boundedPairMemGraph (boundedLiftTerm 4 f) #2 #0 ⋏
              boundedGodelBinaryConstructor j (boundedLiftTerm 4 y) #1 #0))))))) ⋎
      (Matrix.disj fun j : Fin 5 ↦ membershipBex D (membershipBex (Rew.bShift B)
        (boundedGodelUnaryConstructor j (boundedLiftTerm 2 c) #1 ⋏
          (boundedPairMemGraph (boundedLiftTerm 2 f) #1 #0 ⋏
            boundedGodelUnaryConstructor j (boundedLiftTerm 2 y) #0)))))

theorem boundedInternalGodelReindexRow_membershipBounded
    (y c σ D f B : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelReindexRow y c σ D f B) :=
  .or (boundedInternalGodelReindexVariableRow_membershipBounded _ _ _)
    (.or (reindex_disj_bounded _ (fun _j ↦ .bex D (.bex _ (.bex _ (.bex _
      (.and (boundedGodelBinaryConstructor_membershipBounded _ _ _ _)
        (.and (boundedPairMemGraph_membershipBounded _ _ _)
          (.and (boundedPairMemGraph_membershipBounded _ _ _)
            (boundedGodelBinaryConstructor_membershipBounded _ _ _ _)))))))))
      (reindex_disj_bounded _ (fun _j ↦ .bex D (.bex _
        (.and (boundedGodelUnaryConstructor_membershipBounded _ _ _)
          (.and (boundedPairMemGraph_membershipBounded _ _ _)
            (boundedGodelUnaryConstructor_membershipBounded _ _ _)))))))

theorem eval_boundedInternalGodelReindexVariableRow
    (y c σ : Semiterm ℒₛₑₜ ξ k) (w : Fin k → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) w ε (boundedInternalGodelReindexVariableRow y c σ) ↔
      ∃ i, c.val w ε = internalGodelVar i ∧
        y.val w ε = internalGodelVar ((σ.val w ε) ‘ i) := by
  have hLift2 (a b : V) :
      (boundedLiftTerm 2 y).val (a :> b :> w) ε = y.val w ε :=
    eval_boundedLiftTerm 2 ![a, b] w ε y
  have hLift4 (a b d r : V) :
      (boundedLiftTerm 4 σ).val (a :> b :> d :> r :> w) ε = σ.val w ε :=
    eval_boundedLiftTerm 4 ![a, b, d, r] w ε σ
  simp [-Defined.eval_iff, boundedInternalGodelReindexVariableRow, eval_boundedPairComponents,
    eval_boundedNumeralGraph_iff, eval_boundedValueGraph_iff, hLift2, hLift4, internalGodelVar]

private theorem reindex_row_fin (σ D f c y : V) :
    InternalGodelReindexRow σ D f c y ↔
      (∃ i, c = internalGodelVar i ∧ y = internalGodelVar (σ ‘ i)) ∨
      (∃ j : Fin 5, ∃ a ∈ D, ∃ b ∈ D,
        c = internalGodelBinary (j.val : V) a b ∧
          y = internalGodelBinary (j.val : V) (f ‘ a) (f ‘ b)) ∨
      (∃ j : Fin 5, ∃ a ∈ D,
        c = internalGodelUnary (j.val : V) a ∧ y = internalGodelUnary (j.val : V) (f ‘ a)) := by
  constructor
  · rintro (h | ⟨o, ho, a, ha, b, hb, hc, hy⟩ | ⟨o, ho, a, ha, hc, hy⟩)
    · exact .inl h
    · obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      exact .inr (.inl ⟨j, a, ha, b, hb, hc, hy⟩)
    · obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      exact .inr (.inr ⟨j, a, ha, hc, hy⟩)
  · rintro (h | ⟨j, a, ha, b, hb, hc, hy⟩ | ⟨j, a, ha, hc, hy⟩)
    · exact .inl h
    · exact .inr (.inl ⟨(j.val : V), (mem_natCast_iff_exists_fin 5 _).mpr ⟨j, rfl⟩, a, ha, b, hb,
      hc, hy⟩)
    · exact .inr (.inr ⟨(j.val : V), (mem_natCast_iff_exists_fin 5 _).mpr ⟨j, rfl⟩, a, ha, hc, hy⟩)

theorem eval_boundedInternalGodelReindexRow
    (y c σ D f B : Semiterm ℒₛₑₜ ξ k) (w : Fin k → V) (ε : ξ → V)
    (hf : f.val w ε ∈ B.val w ε ^ D.val w ε) :
    Semiformula.Eval (M := V) w ε (boundedInternalGodelReindexRow y c σ D f B) ↔
      InternalGodelReindexRow (σ.val w ε) (D.val w ε) (f.val w ε)
        (c.val w ε) (y.val w ε) := by
  have hLift2 (a b : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 2 t).val (a :> b :> w) ε = t.val w ε :=
    eval_boundedLiftTerm 2 ![a, b] w ε t
  have hLift3 (a b d : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 3 t).val (a :> b :> d :> w) ε = t.val w ε :=
    eval_boundedLiftTerm 3 ![a, b, d] w ε t
  have hLift4 (a b d r : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 4 t).val (a :> b :> d :> r :> w) ε = t.val w ε :=
    eval_boundedLiftTerm 4 ![a, b, d, r] w ε t
  have hRaw : Semiformula.Eval (M := V) w ε (boundedInternalGodelReindexRow y c σ D f B) ↔
      (∃ i, c.val w ε = internalGodelVar i ∧
        y.val w ε = internalGodelVar ((σ.val w ε) ‘ i)) ∨
      (∃ j : Fin 5, ∃ a ∈ D.val w ε, ∃ b ∈ D.val w ε,
        ∃ u ∈ B.val w ε, ∃ v ∈ B.val w ε,
          c.val w ε = internalGodelBinary (j.val : V) a b ∧
          ⟨a, u⟩ₖ ∈ f.val w ε ∧ ⟨b, v⟩ₖ ∈ f.val w ε ∧
          y.val w ε = internalGodelBinary (j.val : V) u v) ∨
      (∃ j : Fin 5, ∃ a ∈ D.val w ε, ∃ u ∈ B.val w ε,
        c.val w ε = internalGodelUnary (j.val : V) a ∧
          ⟨a, u⟩ₖ ∈ f.val w ε ∧ y.val w ε = internalGodelUnary (j.val : V) u) := by
    simp only [boundedInternalGodelReindexRow, LogicalConnective.HomClass.map_or,
      LogicalConnective.HomClass.map_and, Matrix.disj_hom_prop, eval_membershipBex,
      eval_boundedInternalGodelReindexVariableRow, eval_boundedGodelBinaryConstructor,
      eval_boundedGodelUnaryConstructor, eval_boundedPairMemGraph_iff,
      hLift2, hLift3, hLift4, Semiterm.val_bShift, Semiterm.val_bvar]
    rfl
  rw [hRaw, reindex_row_fin]
  constructor
  · rintro (h | ⟨j, a, ha, b, hb, u, _hu, v, _hv, hc, hau, hbv, hy⟩ | ⟨j, a, ha, u, _hu, hc, hau,
    hy⟩)
    · exact .inl h
    · exact .inr (.inl ⟨j, a, ha, b, hb, hc, by
        rwa [value_eq_of_kpair_mem hf hau, value_eq_of_kpair_mem hf hbv]⟩)
    · exact .inr (.inr ⟨j, a, ha, hc, by rwa [value_eq_of_kpair_mem hf hau]⟩)
  · rintro (h | ⟨j, a, ha, b, hb, hc, hy⟩ | ⟨j, a, ha, hc, hy⟩)
    · exact .inl h
    · obtain ⟨u, hu, hau⟩ := exists_of_mem_function hf a ha
      obtain ⟨v, hv, hbv⟩ := exists_of_mem_function hf b hb
      exact .inr (.inl ⟨j, a, ha, b, hb, u, hu, v, hv, hc, hau, hbv, by
        simpa only [value_eq_of_kpair_mem hf hau, value_eq_of_kpair_mem hf hbv] using hy⟩)
    · obtain ⟨u, hu, hau⟩ := exists_of_mem_function hf a ha
      exact .inr (.inr ⟨j, a, ha, u, hu, hc, hau, by
        simpa only [value_eq_of_kpair_mem hf hau] using hy⟩)

def boundedInternalGodelReindexCertificate (σ D B f : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  boundedFunctionGraph f D B ⋏ membershipBall D (membershipBall (Rew.bShift B)
    (boundedPairMemGraph (boundedLiftTerm 2 f) #1 #0 🡒
      boundedInternalGodelReindexRow #0 #1 (boundedLiftTerm 2 σ)
        (boundedLiftTerm 2 D) (boundedLiftTerm 2 f) (boundedLiftTerm 2 B)))

theorem boundedInternalGodelReindexCertificate_membershipBounded
    (σ D B f : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelReindexCertificate σ D B f) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball D (.ball _ ((boundedPairMemGraph_membershipBounded _ _ _).imp
      (boundedInternalGodelReindexRow_membershipBounded _ _ _ _ _ _))))

def boundedInternalGodelReindexWitnessGraph (y σ c D B f : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  .rel Language.Set.Rel.mem ![c, D] ⋏
    (boundedInternalGodelReindexCertificate σ D B f ⋏ boundedPairMemGraph f c y)

theorem boundedInternalGodelReindexWitnessGraph_membershipBounded
    (y σ c D B f : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelReindexWitnessGraph y σ c D B f) :=
  .and (.rel _ _) (.and (boundedInternalGodelReindexCertificate_membershipBounded _ _ _ _)
    (boundedPairMemGraph_membershipBounded _ _ _))

def boundedInternalGodelReindexWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInternalGodelReindexWitnessGraph #0 #1 #2 #3 #4 #5

theorem boundedInternalGodelReindexWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelReindexWitness :=
  boundedInternalGodelReindexWitnessGraph_membershipBounded _ _ _ _ _ _

/-- The unrestricted witnesses are D,B,f, not a complete recursive table. -/
def internalGodelReindexVerifier : Semisentence ℒₛₑₜ 3 :=
  ∃¹ ∃¹ ∃¹ boundedInternalGodelReindexWitnessGraph #3 #4 #5 #2 #1 #0

theorem internalGodelReindexVerifier_sigmaOne : IsLevyFormula 𝚺 1 internalGodelReindexVerifier :=
  (IsLevyFormula.of_bounded 𝚷
    (boundedInternalGodelReindexWitnessGraph_membershipBounded _ _ _ _ _ _)).sigma.exs.exs

theorem eval_boundedInternalGodelReindexCertificate
    (σ D B f : Semiterm ℒₛₑₜ ξ k) (w : Fin k → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) w ε (boundedInternalGodelReindexCertificate σ D B f) ↔
      f.val w ε ∈ B.val w ε ^ D.val w ε ∧
        IsInternalGodelReindexGraph (σ.val w ε) (f.val w ε) := by
  have hLift (c y : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 2 t).val (y :> c :> w) ε = t.val w ε :=
    eval_boundedLiftTerm 2 ![y, c] w ε t
  have hRow (c y : V) (hf : f.val w ε ∈ B.val w ε ^ D.val w ε) :
      Semiformula.Eval (M := V) (y :> c :> w) ε
        (boundedInternalGodelReindexRow #0 #1 (boundedLiftTerm 2 σ)
          (boundedLiftTerm 2 D) (boundedLiftTerm 2 f) (boundedLiftTerm 2 B)) ↔
        InternalGodelReindexRow (σ.val w ε) (D.val w ε) (f.val w ε) c y := by
    have hf' : (boundedLiftTerm 2 f).val (y :> c :> w) ε ∈
        (boundedLiftTerm 2 B).val (y :> c :> w) ε ^
          (boundedLiftTerm 2 D).val (y :> c :> w) ε := by simpa only [hLift] using hf
    simpa only [hLift, Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one] using
      eval_boundedInternalGodelReindexRow #0 #1 (boundedLiftTerm 2 σ)
        (boundedLiftTerm 2 D) (boundedLiftTerm 2 f) (boundedLiftTerm 2 B) (y :> c :> w) ε hf'
  simp only [boundedInternalGodelReindexCertificate, LogicalConnective.HomClass.map_and,
    eval_boundedFunctionGraph_iff, eval_membershipBall, LogicalConnective.HomClass.map_imply,
    eval_boundedPairMemGraph_iff, hLift, Semiterm.val_bShift, Semiterm.val_bvar]
  constructor
  · rintro ⟨hf, hRows⟩
    refine ⟨hf, IsFunction.of_mem hf, ?_⟩
    intro c hc
    have hcD : c ∈ D.val w ε := domain_eq_of_mem_function hf ▸ hc
    obtain ⟨y, hy, hcy⟩ := exists_of_mem_function hf c hcD
    have h := (hRow c y hf).mp (hRows c hcD y hy hcy)
    simpa only [domain_eq_of_mem_function hf, value_eq_of_kpair_mem hf hcy] using h
  · rintro ⟨hf, _hFunction, hRows⟩
    refine ⟨hf, ?_⟩
    intro c hc y _hy hcy
    change ⟨c, y⟩ₖ ∈ f.val w ε at hcy
    apply (hRow c y hf).mpr
    have h := hRows c ((domain_eq_of_mem_function hf).symm ▸ hc)
    rw [domain_eq_of_mem_function hf, value_eq_of_kpair_mem hf hcy] at h
    exact h

theorem eval_boundedInternalGodelReindexWitnessGraph
    (y σ c D B f : Semiterm ℒₛₑₜ ξ k) (w : Fin k → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) w ε (boundedInternalGodelReindexWitnessGraph y σ c D B f) ↔
      c.val w ε ∈ D.val w ε ∧ f.val w ε ∈ B.val w ε ^ D.val w ε ∧
      IsInternalGodelReindexGraph (σ.val w ε) (f.val w ε) ∧
      (⟨c.val w ε, y.val w ε⟩ₖ : V) ∈ f.val w ε := by
  rw [boundedInternalGodelReindexWitnessGraph, LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_and, eval_boundedInternalGodelReindexCertificate,
    eval_boundedPairMemGraph_iff]
  change (_ ∧ (_ ∧ _) ∧ _) ↔ _
  tauto

theorem eval_boundedInternalGodelReindexWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelReindexWitness ↔
      e 2 ∈ e 3 ∧ e 5 ∈ (e 4) ^ (e 3) ∧ IsInternalGodelReindexGraph (e 1) (e 5) ∧
      (⟨e 2, e 0⟩ₖ : V) ∈ e 5 :=
  eval_boundedInternalGodelReindexWitnessGraph #0 #1 #2 #3 #4 #5 e Empty.elim

theorem boundedInternalGodelReindexWitness_sound {y σ c D B f : V}
    (h : V ⊧/![y, σ, c, D, B, f] boundedInternalGodelReindexWitness) :
    y = internalGodelReindex σ c := by
  obtain ⟨_hc, _hf, hGraph, hPair⟩ := (eval_boundedInternalGodelReindexWitness_iff _).mp h
  exact internalGodelReindexGraph_pair_correct hGraph hPair

theorem exists_hf_boundedInternalGodelReindexWitness {n c σ : V}
    (hc : IsInternalGodelExpression n c) (hσ : σ ∈ cumulativeHierarchy (ω : V)) :
    ∃ D ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
      ∃ f ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelReindex σ c, σ, c, D, B, f] boundedInternalGodelReindexWitness := by
  let f := internalGodelReindexFiniteGraph σ n c
  have hf := internalGodelReindexFiniteGraph_mem_cumulativeHierarchy_omega hc hσ
  have hGraph := internalGodelReindexFiniteGraph_isGraph (σ := σ) hc
  have hPair := internalGodelReindexFiniteGraph_pair (σ := σ) hc
  refine ⟨domain f, IsOrdinal.ω.domain_mem_cumulativeHierarchy hf,
    range f, IsOrdinal.ω.range_mem_cumulativeHierarchy hf, f, hf, ?_⟩
  exact (eval_boundedInternalGodelReindexWitness_iff _).mpr
    ⟨mem_domain_of_kpair_mem hPair, hGraph.1.mem_function, hGraph, hPair⟩

theorem internalGodelReindex_eq_iff_hf_bounded_certificate {n c σ : V}
    (hc : IsInternalGodelExpression n c) (hσ : σ ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalGodelReindex σ c ↔
      ∃ D ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
        ∃ f ∈ cumulativeHierarchy (ω : V),
          V ⊧/![y, σ, c, D, B, f] boundedInternalGodelReindexWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelReindexWitness hc hσ
  · rintro ⟨D, _hD, B, _hB, f, _hf, h⟩
    exact boundedInternalGodelReindexWitness_sound h

theorem evalInSet_internalGodelReindexVerifier_iff {M : V}
    (hM : IsTransitive M) (e : Fin 3 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelReindexVerifier ↔
      ∃ D ∈ M, ∃ B ∈ M, ∃ f ∈ M,
        V ⊧/![e 0, e 1, e 2, D, B, f] boundedInternalGodelReindexWitness := by
  have hAt (D B f : V) (hD : D ∈ M) (hB : B ∈ M) (hf : f ∈ M) :
      evalInSet M (f :> B :> D :> e) Empty.elim
        (boundedInternalGodelReindexWitnessGraph #3 #4 #5 #2 #1 #0) ↔
      V ⊧/![e 0, e 1, e 2, D, B, f] boundedInternalGodelReindexWitness := by
    have hEnv : ∀ i, (f :> B :> D :> e) i ∈ M :=
      Fin.cases hf (Fin.cases hB (Fin.cases hD he))
    have h := (boundedInternalGodelReindexWitnessGraph_membershipBounded
      (#3 : Semiterm ℒₛₑₜ Empty 6) #4 #5 #2 #1 #0).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)
    exact h.trans ((eval_boundedInternalGodelReindexWitnessGraph #3 #4 #5 #2 #1 #0
      (f :> B :> D :> e) Empty.elim).trans
        (eval_boundedInternalGodelReindexWitness_iff (![e 0, e 1, e 2, D, B, f] : Fin 6 → V)).symm)
  simp only [internalGodelReindexVerifier, evalInSet_exs_iff]
  exact exists_congr (fun D ↦ and_congr_right (fun hD ↦ exists_congr (fun B ↦
    and_congr_right (fun hB ↦ exists_congr (fun f ↦ and_congr_right (fun hf ↦
      hAt D B f hD hB hf))))))

theorem evalInSet_internalGodelReindexVerifier_sound {M : V}
    (hM : IsTransitive M) (e : Fin 3 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelReindexVerifier →
      e 0 = internalGodelReindex (e 1) (e 2) := by
  intro h
  obtain ⟨D, _hD, B, _hB, f, _hf, hCheck⟩ :=
    (evalInSet_internalGodelReindexVerifier_iff hM e he).mp h
  exact boundedInternalGodelReindexWitness_sound hCheck

/-- Local exactness needs transitivity and HF witnesses, not any model
axioms or operation closure inside M. Ordinary source and map codes stay
unchanged; all equality is to the full actual raw reindexed syntax. -/
theorem evalInSet_internalGodelReindexVerifier_of_hf_subset {M n : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M)
    (hc : IsInternalGodelExpression n (e 2)) (hσ : e 1 ∈ cumulativeHierarchy (ω : V)) :
    evalInSet M e Empty.elim internalGodelReindexVerifier ↔
      e 0 = internalGodelReindex (e 1) (e 2) := by
  constructor
  · exact evalInSet_internalGodelReindexVerifier_sound hM e he
  · intro hEq
    obtain ⟨D, hD, B, hB, f, hf, hCheck⟩ :=
      (internalGodelReindex_eq_iff_hf_bounded_certificate hc hσ _).mp hEq
    exact (evalInSet_internalGodelReindexVerifier_iff hM e he).mpr
      ⟨D, hHF _ hD, B, hHF _ hB, f, hHF _ hf, hCheck⟩

theorem evalInSet_internalGodelReindexVerifier_of_mem_function {M n m : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M)
    (hc : IsInternalGodelExpression n (e 2)) (hm : m ∈ (ω : V)) (hσ : e 1 ∈ m ^ n) :
    evalInSet M e Empty.elim internalGodelReindexVerifier ↔
      e 0 = internalGodelReindex (e 1) (e 2) :=
  evalInSet_internalGodelReindexVerifier_of_hf_subset hM hHF e he hc
    (internalGodelReindexMap_mem_cumulativeHierarchy_omega hc.arity_mem_omega hm hσ)

end ReindexRows
end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelParameterInputCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Exact parameter input map, with four common-container auxiliaries
N, R, z, a. The body-map checker certifies all native tail rows; no set of
all terms is named. Slots are t, n, C. -/
def boundedInternalGodelParameterInputTermsWitness : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4 (membershipBex #5
    (boundedNumeralGraph 0 #1 ⋏
      (boundedTaggedKPairGraph 1 #0 #1 ⋏
        boundedInternalSetBodyTermMap.subst ![#4, #5, #0, #3, #2, #1])))))

theorem boundedInternalGodelParameterInputTermsWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelParameterInputTermsWitness :=
  .bex #2 (.bex #3 (.bex #4 (.bex #5
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
        (boundedInternalSetBodyTermMap_membershipBounded.subst ![#4, #5, #0, #3, #2, #1]))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalGodelParameterInputTermsWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalGodelParameterInputTermsWitness ↔
      ∃ N ∈ e 2, ∃ R ∈ e 2, ∃ z ∈ e 2, ∃ a ∈ e 2,
        z = ∅ ∧ a = internalSetFvar z ∧
        V ⊧/![e 0, e 1, a, N, R, z] boundedInternalSetBodyTermMap := by
  have hMap (ρ : Fin 7 → V) :
      V ⊧/ρ (boundedInternalSetBodyTermMap.subst ![#4, #5, #0, #3, #2, #1]) ↔
        V ⊧/![ρ 4, ρ 5, ρ 0, ρ 3, ρ 2, ρ 1] boundedInternalSetBodyTermMap := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#4, #5, #0, #3, #2, #1] : Fin 6 → Semiterm ℒₛₑₜ Empty 7) =
        ![ρ 4, ρ 5, ρ 0, ρ 3, ρ 2, ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp [-Defined.eval_iff, boundedInternalGodelParameterInputTermsWitness,
    eval_boundedNumeralGraph_iff, eval_boundedTaggedKPairGraph_iff,
    internalSetFvar, cast_one_def, zero_def, hMap, -eval_boundedInternalSetBodyTermMap_iff]

theorem boundedInternalGodelParameterInputTermsWitness_mono_support
    {t n C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![t, n, C] boundedInternalGodelParameterInputTermsWitness) :
    V ⊧/![t, n, D] boundedInternalGodelParameterInputTermsWitness := by
  obtain ⟨N, hN, R, hR, z, hz, a, ha, h0, hF, hMap⟩ :=
    (eval_boundedInternalGodelParameterInputTermsWitness_iff _).mp h
  exact (eval_boundedInternalGodelParameterInputTermsWitness_iff _).mpr
    ⟨N, hCD _ hN, R, hCD _ hR, z, hCD _ hz, a, hCD _ ha, h0, hF, hMap⟩

theorem boundedInternalGodelParameterInputTermsWitness_sound {t n C : V}
    (h : V ⊧/![t, n, C] boundedInternalGodelParameterInputTermsWitness) :
    n ∈ (ω : V) ∧ t = internalGodelParameterInputTerms n := by
  obtain ⟨N, _hN, R, _hR, z, _hz, a, _ha, rfl, rfl, hMap⟩ :=
    (eval_boundedInternalGodelParameterInputTermsWitness_iff _).mp h
  have hn : n ∈ (ω : V) := ((eval_boundedInternalSetBodyTermMap_iff _).mp hMap).1
  have hTerm : IsInternalSetTerm ({0} : V) n (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨hn, mem_singleton_iff.mpr rfl⟩
  exact ⟨hn, by simpa only [Matrix.cons_val, zero_def, internalGodelParameterInputTerms] using
    boundedInternalSetBodyTermMap_sound hMap hTerm⟩

theorem internalGodelParameterInputTerms_mem_cumulativeHierarchy_omega {n : V}
    (hn : n ∈ (ω : V)) :
    internalGodelParameterInputTerms n ∈ cumulativeHierarchy (ω : V) := by
  have hTerm : IsInternalSetTerm ({0} : V) n (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨hn, mem_singleton_iff.mpr rfl⟩
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)
  simpa only [internalGodelParameterInputTerms] using
    internalSetBodyTermMap_mem_cumulativeHierarchy_omega hn hTerm
      (internalSetFvar_mem_cumulativeHierarchy_omega h0)

theorem exists_hf_boundedInternalGodelParameterInputTermsWitness {n : V}
    (hn : n ∈ (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelParameterInputTerms n, n,
        C] boundedInternalGodelParameterInputTermsWitness := by
  let N := succ n
  let R := range (internalGodelParameterInputTerms n)
  let a := internalSetFvar (0 : V)
  let C := insert N (insert R (insert (0 : V) (insert a (∅ : V))))
  have hTerm : IsInternalSetTerm ({0} : V) n a :=
    isInternalSetTerm_fvar_iff.mpr ⟨hn, mem_singleton_iff.mpr rfl⟩
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)
  have ha : a ∈ cumulativeHierarchy (ω : V) := internalSetFvar_mem_cumulativeHierarchy_omega h0
  have hN : N ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hn)
  have hR : R ∈ cumulativeHierarchy (ω : V) :=
    internalSetBodyTermMap_range_mem_cumulativeHierarchy_omega hn hTerm ha
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hN
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hR
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy h0
          (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy ha h0)))
  refine ⟨C, hC, (eval_boundedInternalGodelParameterInputTermsWitness_iff _).mpr ?_⟩
  refine ⟨N, by simp [C], R, by simp [C], (0 : V), by simp [C], a, by simp [C], rfl, rfl, ?_⟩
  exact boundedInternalSetBodyTermMap_complete hn hTerm

theorem internalGodelParameterInputTerms_eq_iff_hf_bounded_certificate {n : V}
    (hn : n ∈ (ω : V)) (t : V) :
    t = internalGodelParameterInputTerms n ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![t, n, C] boundedInternalGodelParameterInputTermsWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelParameterInputTermsWitness hn
  · rintro ⟨C, _hC, h⟩
    exact (boundedInternalGodelParameterInputTermsWitness_sound h).2

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelExpressionDepthCertificates -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native depth rows rebuild the actual rank-recursive depth, not a
chosen code or a bound on that depth. -/
def InternalGodelDepthRow (D f c y : V) : Prop :=
  (∃ i, c = internalGodelVar i ∧ y = 0) ∨
  (∃ o ∈ (5 : V), ∃ a ∈ D, ∃ b ∈ D,
    c = internalGodelBinary o a b ∧ y = succ ((f ‘ a) ∪ (f ‘ b))) ∨
  (∃ o ∈ (5 : V), ∃ a ∈ D, c = internalGodelUnary o a ∧ y = succ (f ‘ a))

instance InternalGodelDepthRow.definable : ℒₛₑₜ-relation₄[V] InternalGodelDepthRow := by
  unfold InternalGodelDepthRow
  zdef

def IsInternalGodelDepthGraph (f : V) : Prop :=
  IsFunction f ∧ ∀ c ∈ domain f, InternalGodelDepthRow (domain f) f c (f ‘ c)

instance IsInternalGodelDepthGraph.definable : ℒₛₑₜ-predicate[V] IsInternalGodelDepthGraph := by
  unfold IsInternalGodelDepthGraph
  zdef

/-- Soundness uses native rank induction and does not assume external
finiteness or a typed root. Only genuine source constructors are accepted. -/
theorem internalGodelDepthGraph_correct {f c : V}
    (hf : IsInternalGodelDepthGraph f) (hc : c ∈ domain f) :
    f ‘ c = internalGodelExpressionDepth c := by
  have hAll : ∀ c : V, True → ∀ f, IsInternalGodelDepthGraph f →
      c ∈ domain f → f ‘ c = internalGodelExpressionDepth c := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ ∀ f, IsInternalGodelDepthGraph f →
        c ∈ domain f → f ‘ c = internalGodelExpressionDepth c) (by zdef)
    intro c _ ih f hf hc
    rcases hf.2 c hc with ⟨i, rfl, hy⟩ | ⟨o, _ho, a, ha, b, hb, rfl, hy⟩ | ⟨o, _ho, a, ha, rfl, hy⟩
    · exact hy.trans (internalGodelExpressionDepth_var i).symm
    · rw [hy, ih a trivial (rank_lt_internalGodelBinary_left o a b) f hf ha,
        ih b trivial (rank_lt_internalGodelBinary_right o a b) f hf hb,
          internalGodelExpressionDepth_binary]
    · rw [hy, ih a trivial (rank_lt_internalGodelUnary o a) f hf ha,
      internalGodelExpressionDepth_unary]
  exact hAll c trivial f hf hc

theorem internalGodelDepthGraph_pair_correct {f c y : V}
    (hf : IsInternalGodelDepthGraph f) (hPair : (⟨c, y⟩ₖ : V) ∈ f) :
    y = internalGodelExpressionDepth c :=
  (value_eq_of_kpair_mem hf.1.mem_function hPair).symm.trans
    (internalGodelDepthGraph_correct hf (mem_domain_of_kpair_mem hPair))

/-- The same finite source-support construction as the native reindex
certificate, restricted to the unchanged native depth function. -/
noncomputable def internalGodelDepthFiniteGraph (n c : V) : V :=
  classFunctionRestriction internalGodelExpressionDepth (by zdef) (internalGodelEvaluationSupport
    n c)

theorem internalGodelDepthFiniteGraph_isGraph (n c : V) :
    IsInternalGodelDepthGraph (internalGodelDepthFiniteGraph n c) := by
  let D := internalGodelEvaluationSupport n c
  let f := internalGodelDepthFiniteGraph n c
  let := rank_isOrdinal c
  have hDom : domain f = D := domain_classFunctionRestriction _ _ _
  have hValue {a : V} (ha : a ∈ D) : f ‘ a = internalGodelExpressionDepth a :=
    value_eq_of_kpair_mem (classFunctionRestriction.isFunction _ _ _).mem_function
      (kpair_mem_classFunctionRestriction.mpr ⟨ha, rfl⟩)
  have hDown {a b : V} (ha : a ∈ D) (hb : IsInternalGodelExpression n b)
      (hRank : rank b ∈ rank a) : b ∈ D :=
    mem_internalGodelEvaluationSupport.mpr
      ⟨cumulativeHierarchy_rank_closed (IsOrdinal.succ (α := rank c)) a
        (mem_internalGodelEvaluationSupport.mp ha).1 b
        ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal a)).mpr hRank), hb⟩
  refine ⟨classFunctionRestriction.isFunction _ _ _, ?_⟩
  intro a ha
  have haD : a ∈ D := hDom ▸ ha
  have hAG := (mem_internalGodelEvaluationSupport.mp haD).2
  change InternalGodelDepthRow (domain f) f a (f ‘ a)
  rw [hDom, hValue haD]
  rcases hAG.cases with ⟨i, _hi, rfl⟩ | ⟨o, ho, b, d, rfl, hb, hd⟩ | ⟨o, ho, b, rfl, hb⟩
  · exact .inl ⟨i, rfl, internalGodelExpressionDepth_var i⟩
  · have hB := hDown haD hb (rank_lt_internalGodelBinary_left o b d)
    have hD := hDown haD hd (rank_lt_internalGodelBinary_right o b d)
    exact .inr (.inl ⟨o, ho, b, hB, d, hD, rfl, by
      rw [hValue hB, hValue hD, internalGodelExpressionDepth_binary]⟩)
  · have hB := hDown haD hb (rank_lt_internalGodelUnary o b)
    exact .inr (.inr ⟨o, ho, b, hB, rfl, by rw [hValue hB, internalGodelExpressionDepth_unary]⟩)

theorem internalGodelDepthFiniteGraph_mem_cumulativeHierarchy_omega {n c : V}
    (hc : IsInternalGodelExpression n c) :
    internalGodelDepthFiniteGraph n c ∈ cumulativeHierarchy (ω : V) := by
  have hStage := cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
    (ω_succ_closed (rank_mem_omega_of_mem_cumulativeHierarchy_omega
      hc.mem_cumulativeHierarchy_omega))
  have hD : internalGodelEvaluationSupport n c ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset hStage sep_subset
  apply classFunctionRestriction_mem_cumulativeHierarchy_omega _ _ hD
  intro a ha
  exact mem_cumulativeHierarchy_omega_of_mem_omega
    (internalGodelExpressionDepth_mem_omega (mem_internalGodelEvaluationSupport.mp ha).2)

theorem internalGodelDepthFiniteGraph_pair {n c : V} (hc : IsInternalGodelExpression n c) :
    (⟨c, internalGodelExpressionDepth c⟩ₖ : V) ∈ internalGodelDepthFiniteGraph n c :=
  kpair_mem_classFunctionRestriction.mpr
    ⟨mem_internalGodelEvaluationSupport.mpr ⟨mem_cumulativeHierarchy_succ_rank c, hc⟩, rfl⟩

section DepthRows
variable {ξ : Type*} {k m : ℕ}

/-- The union witness is bounded intrinsically by the successor output.
Thus no extra closure requirement on the supplied value carrier is needed. -/
def boundedInternalGodelDepthBinaryGraph (y u v : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  membershipBex y (boundedBinaryUnionGraph #0 (Rew.bShift u) (Rew.bShift v) ⋏
    boundedInsertGraph (Rew.bShift y) #0 #0)

theorem boundedInternalGodelDepthBinaryGraph_membershipBounded (y u v : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelDepthBinaryGraph y u v) :=
  .bex y (.and (boundedBinaryUnionGraph_membershipBounded _ _ _)
    (boundedInsertGraph_membershipBounded _ _ _))

theorem eval_boundedInternalGodelDepthBinaryGraph (y u v : Semiterm ℒₛₑₜ ξ k)
    (w : Fin k → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) w ε (boundedInternalGodelDepthBinaryGraph y u v) ↔
      y.val w ε = succ (u.val w ε ∪ v.val w ε) := by
  simp only [boundedInternalGodelDepthBinaryGraph, eval_membershipBex,
    LogicalConnective.HomClass.map_and, eval_boundedBinaryUnionGraph_iff,
    eval_boundedInsertGraph_iff, Semiterm.val_bvar, Semiterm.val_bShift]
  constructor
  · rintro ⟨s, _hs, rfl, hy⟩
    exact hy
  · intro hy
    exact ⟨u.val w ε ∪ v.val w ε, hy ▸ mem_succ_self _, rfl, hy⟩

def boundedInternalGodelDepthVariableRow (y c : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  boundedPairComponents c (boundedNumeralGraph 0 #0 ⋏ boundedNumeralGraph 0 (boundedLiftTerm 2 y))

theorem boundedInternalGodelDepthVariableRow_membershipBounded (y c : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelDepthVariableRow y c) :=
  boundedPairComponents_membershipBounded c (.and (boundedNumeralGraph_membershipBounded _ _)
    (boundedNumeralGraph_membershipBounded _ _))

theorem eval_boundedInternalGodelDepthVariableRow (y c : Semiterm ℒₛₑₜ ξ k)
    (w : Fin k → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) w ε (boundedInternalGodelDepthVariableRow y c) ↔
      ∃ i, c.val w ε = internalGodelVar i ∧ y.val w ε = 0 := by
  have hLift (a b : V) : (boundedLiftTerm 2 y).val (a :> b :> w) ε = y.val w ε :=
    eval_boundedLiftTerm 2 ![a, b] w ε y
  simp [-Defined.eval_iff, boundedInternalGodelDepthVariableRow, eval_boundedPairComponents,
    eval_boundedNumeralGraph_iff, hLift, internalGodelVar]

private theorem depth_disj_bounded (φ : Fin m → Semiformula ℒₛₑₜ ξ k)
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.disj φ) := by
  induction m with
  | zero => exact .falsum
  | succ m ih => exact .or (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

def boundedInternalGodelDepthRow (y c D f B : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  boundedInternalGodelDepthVariableRow y c ⋎
    ((Matrix.disj fun j : Fin 5 ↦ membershipBex D (membershipBex (Rew.bShift D)
      (membershipBex (boundedLiftTerm 2 B) (membershipBex (boundedLiftTerm 3 B)
        (boundedGodelBinaryConstructor j (boundedLiftTerm 4 c) #3 #2 ⋏
          (boundedPairMemGraph (boundedLiftTerm 4 f) #3 #1 ⋏
            (boundedPairMemGraph (boundedLiftTerm 4 f) #2 #0 ⋏
              boundedInternalGodelDepthBinaryGraph (boundedLiftTerm 4 y) #1 #0))))))) ⋎
      (Matrix.disj fun j : Fin 5 ↦ membershipBex D (membershipBex (Rew.bShift B)
        (boundedGodelUnaryConstructor j (boundedLiftTerm 2 c) #1 ⋏
          (boundedPairMemGraph (boundedLiftTerm 2 f) #1 #0 ⋏
            boundedInsertGraph (boundedLiftTerm 2 y) #0 #0)))))

theorem boundedInternalGodelDepthRow_membershipBounded (y c D f B : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelDepthRow y c D f B) :=
  .or (boundedInternalGodelDepthVariableRow_membershipBounded _ _)
    (.or (depth_disj_bounded _ (fun _j ↦ .bex D (.bex _ (.bex _ (.bex _
      (.and (boundedGodelBinaryConstructor_membershipBounded _ _ _ _)
        (.and (boundedPairMemGraph_membershipBounded _ _ _)
          (.and (boundedPairMemGraph_membershipBounded _ _ _)
            (boundedInternalGodelDepthBinaryGraph_membershipBounded _ _ _)))))))))
      (depth_disj_bounded _ (fun _j ↦ .bex D (.bex _
        (.and (boundedGodelUnaryConstructor_membershipBounded _ _ _)
          (.and (boundedPairMemGraph_membershipBounded _ _ _)
            (boundedInsertGraph_membershipBounded _ _ _)))))))

private theorem depth_row_fin (D f c y : V) :
    InternalGodelDepthRow D f c y ↔
      (∃ i, c = internalGodelVar i ∧ y = 0) ∨
      (∃ j : Fin 5, ∃ a ∈ D, ∃ b ∈ D, c = internalGodelBinary (j.val : V) a b ∧
        y = succ ((f ‘ a) ∪ (f ‘ b))) ∨
      (∃ j : Fin 5, ∃ a ∈ D, c = internalGodelUnary (j.val : V) a ∧ y = succ (f ‘ a)) := by
  constructor
  · rintro (h | ⟨o, ho, a, ha, b, hb, hc, hy⟩ | ⟨o, ho, a, ha, hc, hy⟩)
    · exact .inl h
    · obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      exact .inr (.inl ⟨j, a, ha, b, hb, hc, hy⟩)
    · obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      exact .inr (.inr ⟨j, a, ha, hc, hy⟩)
  · rintro (h | ⟨j, a, ha, b, hb, hc, hy⟩ | ⟨j, a, ha, hc, hy⟩)
    · exact .inl h
    · exact .inr (.inl ⟨(j.val : V), (mem_natCast_iff_exists_fin 5 _).mpr ⟨j, rfl⟩, a, ha, b, hb,
      hc, hy⟩)
    · exact .inr (.inr ⟨(j.val : V), (mem_natCast_iff_exists_fin 5 _).mpr ⟨j, rfl⟩, a, ha, hc, hy⟩)

theorem eval_boundedInternalGodelDepthRow (y c D f B : Semiterm ℒₛₑₜ ξ k)
    (w : Fin k → V) (ε : ξ → V) (hf : f.val w ε ∈ B.val w ε ^ D.val w ε) :
    Semiformula.Eval (M := V) w ε (boundedInternalGodelDepthRow y c D f B) ↔
      InternalGodelDepthRow (D.val w ε) (f.val w ε) (c.val w ε) (y.val w ε) := by
  have hLift2 (a b : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 2 t).val (a :> b :> w) ε = t.val w ε :=
    eval_boundedLiftTerm 2 ![a, b] w ε t
  have hLift3 (a b d : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 3 t).val (a :> b :> d :> w) ε = t.val w ε :=
    eval_boundedLiftTerm 3 ![a, b, d] w ε t
  have hLift4 (a b d r : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 4 t).val (a :> b :> d :> r :> w) ε = t.val w ε :=
    eval_boundedLiftTerm 4 ![a, b, d, r] w ε t
  have hRaw : Semiformula.Eval (M := V) w ε (boundedInternalGodelDepthRow y c D f B) ↔
      (∃ i, c.val w ε = internalGodelVar i ∧ y.val w ε = 0) ∨
      (∃ j : Fin 5, ∃ a ∈ D.val w ε, ∃ b ∈ D.val w ε,
        ∃ u ∈ B.val w ε, ∃ v ∈ B.val w ε,
          c.val w ε = internalGodelBinary (j.val : V) a b ∧
          ⟨a, u⟩ₖ ∈ f.val w ε ∧ ⟨b, v⟩ₖ ∈ f.val w ε ∧
          y.val w ε = succ (u ∪ v)) ∨
      (∃ j : Fin 5, ∃ a ∈ D.val w ε, ∃ u ∈ B.val w ε,
        c.val w ε = internalGodelUnary (j.val : V) a ∧
          ⟨a, u⟩ₖ ∈ f.val w ε ∧ y.val w ε = succ u) := by
    simp only [boundedInternalGodelDepthRow, LogicalConnective.HomClass.map_or,
      LogicalConnective.HomClass.map_and, Matrix.disj_hom_prop, eval_membershipBex,
      eval_boundedInternalGodelDepthVariableRow, eval_boundedGodelBinaryConstructor,
      eval_boundedGodelUnaryConstructor, eval_boundedPairMemGraph_iff,
      eval_boundedInternalGodelDepthBinaryGraph, eval_boundedInsertGraph_iff,
      hLift2, hLift3, hLift4, Semiterm.val_bShift, Semiterm.val_bvar]
    rfl
  rw [hRaw, depth_row_fin]
  constructor
  · rintro (h | ⟨j, a, ha, b, hb, u, _hu, v, _hv, hc, hau, hbv, hy⟩ | ⟨j, a, ha, u, _hu, hc, hau,
    hy⟩)
    · exact .inl h
    · exact .inr (.inl ⟨j, a, ha, b, hb, hc, by
        rwa [value_eq_of_kpair_mem hf hau, value_eq_of_kpair_mem hf hbv]⟩)
    · exact .inr (.inr ⟨j, a, ha, hc, by rwa [value_eq_of_kpair_mem hf hau]⟩)
  · rintro (h | ⟨j, a, ha, b, hb, hc, hy⟩ | ⟨j, a, ha, hc, hy⟩)
    · exact .inl h
    · obtain ⟨u, hu, hau⟩ := exists_of_mem_function hf a ha
      obtain ⟨v, hv, hbv⟩ := exists_of_mem_function hf b hb
      exact .inr (.inl ⟨j, a, ha, b, hb, u, hu, v, hv, hc, hau, hbv, by
        simpa only [value_eq_of_kpair_mem hf hau, value_eq_of_kpair_mem hf hbv] using hy⟩)
    · obtain ⟨u, hu, hau⟩ := exists_of_mem_function hf a ha
      exact .inr (.inr ⟨j, a, ha, u, hu, hc, hau, by
        simpa only [value_eq_of_kpair_mem hf hau] using hy⟩)

def boundedInternalGodelDepthCertificate (D B f : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  boundedFunctionGraph f D B ⋏ membershipBall D (membershipBall (Rew.bShift B)
    (boundedPairMemGraph (boundedLiftTerm 2 f) #1 #0 🡒
      boundedInternalGodelDepthRow #0 #1 (boundedLiftTerm 2 D) (boundedLiftTerm 2 f)
        (boundedLiftTerm 2 B)))

theorem boundedInternalGodelDepthCertificate_membershipBounded (D B f : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelDepthCertificate D B f) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball D (.ball _ ((boundedPairMemGraph_membershipBounded _ _ _).imp
      (boundedInternalGodelDepthRow_membershipBounded _ _ _ _ _))))

def boundedInternalGodelDepthWitnessGraph (y c D B f : Semiterm ℒₛₑₜ ξ k) :
    Semiformula ℒₛₑₜ ξ k :=
  .rel Language.Set.Rel.mem ![c, D] ⋏
    (boundedInternalGodelDepthCertificate D B f ⋏ boundedPairMemGraph f c y)

theorem boundedInternalGodelDepthWitnessGraph_membershipBounded (y c D B f : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalGodelDepthWitnessGraph y c D B f) :=
  .and (.rel _ _) (.and (boundedInternalGodelDepthCertificate_membershipBounded _ _ _)
    (boundedPairMemGraph_membershipBounded _ _ _))

def boundedInternalGodelDepthWitness : Semisentence ℒₛₑₜ 5 :=
  boundedInternalGodelDepthWitnessGraph #0 #1 #2 #3 #4

theorem boundedInternalGodelDepthWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelDepthWitness :=
  boundedInternalGodelDepthWitnessGraph_membershipBounded _ _ _ _ _

/-- Exact local depth graph with parameters [depth,code]. -/
def internalGodelExpressionDepthVerifier : Semisentence ℒₛₑₜ 2 :=
  ∃¹ ∃¹ ∃¹ boundedInternalGodelDepthWitnessGraph #3 #4 #2 #1 #0

theorem internalGodelExpressionDepthVerifier_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelExpressionDepthVerifier :=
  (IsLevyFormula.of_bounded 𝚷
    (boundedInternalGodelDepthWitnessGraph_membershipBounded _ _ _ _ _)).sigma.exs.exs

theorem eval_boundedInternalGodelDepthCertificate (D B f : Semiterm ℒₛₑₜ ξ k)
    (w : Fin k → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) w ε (boundedInternalGodelDepthCertificate D B f) ↔
      f.val w ε ∈ B.val w ε ^ D.val w ε ∧ IsInternalGodelDepthGraph (f.val w ε) := by
  have hLift (c y : V) (t : Semiterm ℒₛₑₜ ξ k) :
      (boundedLiftTerm 2 t).val (y :> c :> w) ε = t.val w ε :=
    eval_boundedLiftTerm 2 ![y, c] w ε t
  have hRow (c y : V) (hf : f.val w ε ∈ B.val w ε ^ D.val w ε) :
      Semiformula.Eval (M := V) (y :> c :> w) ε
        (boundedInternalGodelDepthRow #0 #1 (boundedLiftTerm 2 D) (boundedLiftTerm 2 f)
          (boundedLiftTerm 2 B)) ↔
        InternalGodelDepthRow (D.val w ε) (f.val w ε) c y := by
    have hf' : (boundedLiftTerm 2 f).val (y :> c :> w) ε ∈
        (boundedLiftTerm 2 B).val (y :> c :> w) ε ^ (boundedLiftTerm 2 D).val (y :> c :> w) ε := by
      simpa only [hLift] using hf
    simpa only [hLift, Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one] using
      eval_boundedInternalGodelDepthRow #0 #1 (boundedLiftTerm 2 D)
        (boundedLiftTerm 2 f) (boundedLiftTerm 2 B) (y :> c :> w) ε hf'
  simp only [boundedInternalGodelDepthCertificate, LogicalConnective.HomClass.map_and,
    eval_boundedFunctionGraph_iff, eval_membershipBall, LogicalConnective.HomClass.map_imply,
    eval_boundedPairMemGraph_iff, hLift, Semiterm.val_bShift, Semiterm.val_bvar]
  constructor
  · rintro ⟨hf, hRows⟩
    refine ⟨hf, IsFunction.of_mem hf, ?_⟩
    intro c hc
    have hcD : c ∈ D.val w ε := domain_eq_of_mem_function hf ▸ hc
    obtain ⟨y, hy, hcy⟩ := exists_of_mem_function hf c hcD
    have h := (hRow c y hf).mp (hRows c hcD y hy hcy)
    simpa only [domain_eq_of_mem_function hf, value_eq_of_kpair_mem hf hcy] using h
  · rintro ⟨hf, _hFunction, hRows⟩
    refine ⟨hf, ?_⟩
    intro c hc y _hy hcy
    change ⟨c, y⟩ₖ ∈ f.val w ε at hcy
    apply (hRow c y hf).mpr
    have h := hRows c ((domain_eq_of_mem_function hf).symm ▸ hc)
    rw [domain_eq_of_mem_function hf, value_eq_of_kpair_mem hf hcy] at h
    exact h

theorem eval_boundedInternalGodelDepthWitnessGraph (y c D B f : Semiterm ℒₛₑₜ ξ k)
    (w : Fin k → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) w ε (boundedInternalGodelDepthWitnessGraph y c D B f) ↔
      c.val w ε ∈ D.val w ε ∧ f.val w ε ∈ B.val w ε ^ D.val w ε ∧
      IsInternalGodelDepthGraph (f.val w ε) ∧ (⟨c.val w ε, y.val w ε⟩ₖ : V) ∈ f.val w ε := by
  rw [boundedInternalGodelDepthWitnessGraph, LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_and, eval_boundedInternalGodelDepthCertificate,
      eval_boundedPairMemGraph_iff]
  change (_ ∧ (_ ∧ _) ∧ _) ↔ _
  tauto

theorem eval_boundedInternalGodelDepthWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalGodelDepthWitness ↔
      e 1 ∈ e 2 ∧ e 4 ∈ (e 3) ^ (e 2) ∧ IsInternalGodelDepthGraph (e 4) ∧ (⟨e 1, e 0⟩ₖ : V) ∈ e 4 :=
  eval_boundedInternalGodelDepthWitnessGraph #0 #1 #2 #3 #4 e Empty.elim

theorem boundedInternalGodelDepthWitness_sound {y c D B f : V}
    (h : V ⊧/![y, c, D, B, f] boundedInternalGodelDepthWitness) : y =
      internalGodelExpressionDepth c := by
  obtain ⟨_hc, _hf, hGraph, hPair⟩ := (eval_boundedInternalGodelDepthWitness_iff _).mp h
  exact internalGodelDepthGraph_pair_correct hGraph hPair

theorem exists_hf_boundedInternalGodelDepthWitness {n c : V} (hc : IsInternalGodelExpression n c) :
    ∃ D ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
      ∃ f ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelExpressionDepth c, c, D, B, f] boundedInternalGodelDepthWitness := by
  let f := internalGodelDepthFiniteGraph n c
  have hf := internalGodelDepthFiniteGraph_mem_cumulativeHierarchy_omega hc
  have hGraph := internalGodelDepthFiniteGraph_isGraph (V := V) n c
  have hPair := internalGodelDepthFiniteGraph_pair hc
  refine ⟨domain f, IsOrdinal.ω.domain_mem_cumulativeHierarchy hf,
    range f, IsOrdinal.ω.range_mem_cumulativeHierarchy hf, f, hf, ?_⟩
  exact (eval_boundedInternalGodelDepthWitness_iff _).mpr
    ⟨mem_domain_of_kpair_mem hPair, hGraph.1.mem_function, hGraph, hPair⟩

theorem internalGodelExpressionDepth_eq_iff_hf_bounded_certificate {n c : V}
    (hc : IsInternalGodelExpression n c) (y : V) :
    y = internalGodelExpressionDepth c ↔ ∃ D ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, c, D, B, f] boundedInternalGodelDepthWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelDepthWitness hc
  · rintro ⟨D, _hD, B, _hB, f, _hf, h⟩
    exact boundedInternalGodelDepthWitness_sound h

theorem evalInSet_internalGodelExpressionDepthVerifier_iff {M : V}
    (hM : IsTransitive M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelExpressionDepthVerifier ↔
      ∃ D ∈ M, ∃ B ∈ M, ∃ f ∈ M, V ⊧/![e 0, e 1, D, B, f] boundedInternalGodelDepthWitness := by
  have hAt (D B f : V) (hD : D ∈ M) (hB : B ∈ M) (hf : f ∈ M) :
      evalInSet M (f :> B :> D :> e) Empty.elim (boundedInternalGodelDepthWitnessGraph #3 #4 #2
        #1 #0) ↔
      V ⊧/![e 0, e 1, D, B, f] boundedInternalGodelDepthWitness := by
    have hEnv : ∀ i, (f :> B :> D :> e) i ∈ M :=
      Fin.cases hf (Fin.cases hB (Fin.cases hD he))
    have h := (boundedInternalGodelDepthWitnessGraph_membershipBounded
      (#3 : Semiterm ℒₛₑₜ Empty 5) #4 #2 #1 #0).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)
    exact h.trans ((eval_boundedInternalGodelDepthWitnessGraph #3 #4 #2 #1 #0
      (f :> B :> D :> e) Empty.elim).trans
        (eval_boundedInternalGodelDepthWitness_iff (![e 0, e 1, D, B, f] : Fin 5 → V)).symm)
  simp only [internalGodelExpressionDepthVerifier, evalInSet_exs_iff]
  exact exists_congr (fun D ↦ and_congr_right (fun hD ↦ exists_congr (fun B ↦
    and_congr_right (fun hB ↦ exists_congr (fun f ↦ and_congr_right (fun hf ↦
      hAt D B f hD hB hf))))))

theorem evalInSet_internalGodelExpressionDepthVerifier_sound {M : V}
    (hM : IsTransitive M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelExpressionDepthVerifier → e 0 =
      internalGodelExpressionDepth (e 1) := by
  intro h
  obtain ⟨D, _hD, B, _hB, f, _hf, hCheck⟩ :=
    (evalInSet_internalGodelExpressionDepthVerifier_iff hM e he).mp h
  exact boundedInternalGodelDepthWitness_sound hCheck

/-- Local exactness uses only transitivity and HF witnesses. Neither
local ZF nor local closure under any Gödel operation is assumed. -/
theorem evalInSet_internalGodelExpressionDepthVerifier_of_hf_subset {M n : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) (hc : IsInternalGodelExpression n (e 1)) :
    evalInSet M e Empty.elim internalGodelExpressionDepthVerifier ↔ e 0 =
      internalGodelExpressionDepth (e 1) := by
  constructor
  · exact evalInSet_internalGodelExpressionDepthVerifier_sound hM e he
  · intro hEq
    obtain ⟨D, hD, B, hB, f, hf, hCheck⟩ :=
      (internalGodelExpressionDepth_eq_iff_hf_bounded_certificate hc _).mp hEq
    exact (evalInSet_internalGodelExpressionDepthVerifier_iff hM e he).mpr
      ⟨D, hHF _ hD, B, hHF _ hB, f, hHF _ hf, hCheck⟩

end DepthRows
end
end FFL.FirstOrder.SetTheory
