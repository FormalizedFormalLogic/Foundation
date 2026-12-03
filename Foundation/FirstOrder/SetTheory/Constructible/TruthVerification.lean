module

public import Foundation.FirstOrder.SetTheory.Constructible.GodelOperations
public import Foundation.FirstOrder.SetTheory.Constructible.GodelWellOrder
public import Foundation.FirstOrder.SetTheory.Constructible.Hierarchy
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelClosure
public import Foundation.FirstOrder.SetTheory.Constructible.LevyCore
public import Foundation.FirstOrder.SetTheory.Constructible.LevyRecursion
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Mathlib.Tactic.FinCases

/-!
# Native Assignment Truth Certificates and Verification

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### NativeAssignmentTruthLifts -/

namespace FFL.FirstOrder.SetTheory
section

/-- The child graph and quantified value are the first two coordinates;
the remaining coordinates retain the parent assignment and all bounds. -/
def boundedAssignmentTruthPrependBody : Semisentence ℒₛₑₜ 8 :=
  boundedAssignmentPrependWitness.subst ![#0, #3, #4, #1, #2, #5] ⋏
    .rel Language.Set.Rel.mem ![#0, #7]

private theorem assignmentTruthPrependBody_bounded :
    IsMembershipBounded boundedAssignmentTruthPrependBody :=
  .and (boundedAssignmentPrependWitness_membershipBounded.subst _) (.rel _ _)

/-- A universally quantified truth-slice lift on native assignment graphs.
Arguments are v, A, n, N, T, S. The successor N and the common assignment
carrier T are explicit bounds, not unbounded graph-function calls. -/
def boundedAssignmentAllLift : Semisentence ℒₛₑₜ 6 :=
  boundedFunctionGraph #0 #2 #1 ⋏
    membershipBall #1 (membershipBex #5 boundedAssignmentTruthPrependBody)

/-- The existential dual uses exactly the same bounded prepend matrix
and the same named native graph carrier. -/
def boundedAssignmentExsLift : Semisentence ℒₛₑₜ 6 :=
  boundedFunctionGraph #0 #2 #1 ⋏
    membershipBex #1 (membershipBex #5 boundedAssignmentTruthPrependBody)

theorem boundedAssignmentAllLift_membershipBounded :
    IsMembershipBounded boundedAssignmentAllLift :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball #1 (.bex #5 assignmentTruthPrependBody_bounded))

theorem boundedAssignmentExsLift_membershipBounded :
    IsMembershipBounded boundedAssignmentExsLift :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.bex #1 (.bex #5 assignmentTruthPrependBody_bounded))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem assignmentTruthPrependBody_eval (e : Fin 8 → V) :
    V ⊧/e boundedAssignmentTruthPrependBody ↔
      (e 5 = succ (e 4) ∧
        e 0 = assignmentPrepend (e 3) (e 4) (e 1) (e 2)) ∧ e 0 ∈ e 7 := by
  have hPrepend : V ⊧/e
      (boundedAssignmentPrependWitness.subst ![#0, #3, #4, #1, #2, #5]) ↔
      e 5 = succ (e 4) ∧
        e 0 = assignmentPrepend (e 3) (e 4) (e 1) (e 2) := by
    rw [Semiformula.eval_substs]
    exact eval_boundedAssignmentPrependWitness_iff _
  simp only [boundedAssignmentTruthPrependBody, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, hPrepend, Semiformula.eval_rel₂, Semiterm.val_bvar]
  rfl

private theorem allLift_raw (e : Fin 6 → V) :
    V ⊧/e boundedAssignmentAllLift ↔
      e 0 ∈ (e 1) ^ (e 2) ∧
        ∀ a ∈ e 1, ∃ w ∈ e 4,
          (e 3 = succ (e 2) ∧ w = assignmentPrepend (e 1) (e 2) a (e 0)) ∧
            w ∈ e 5 := by
  simp only [boundedAssignmentAllLift, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_boundedFunctionGraph_iff, Semiterm.val_bvar,
    eval_membershipBall, eval_membershipBex, assignmentTruthPrependBody_eval]
  rfl

private theorem exsLift_raw (e : Fin 6 → V) :
    V ⊧/e boundedAssignmentExsLift ↔
      e 0 ∈ (e 1) ^ (e 2) ∧
        ∃ a ∈ e 1, ∃ w ∈ e 4,
          (e 3 = succ (e 2) ∧ w = assignmentPrepend (e 1) (e 2) a (e 0)) ∧
            w ∈ e 5 := by
  simp only [boundedAssignmentExsLift, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_boundedFunctionGraph_iff, Semiterm.val_bvar,
    eval_membershipBex, assignmentTruthPrependBody_eval]
  rfl

/-- Exact universal lifting, including the vacuous empty-carrier case.
The child slice is arbitrary; it need not belong to an ambient carrier
or be a subset of the common native assignment set. -/
theorem eval_boundedAssignmentAllLift_iff {n : V} (hn : n ∈ (ω : V))
    (v A S : V) :
    V ⊧/![v, A, n, succ n, internalFiniteAssignments A, S] boundedAssignmentAllLift ↔
      IsInternalAssignment A n v ∧
        ∀ a ∈ A, assignmentPrepend A n a v ∈ S := by
  rw [allLift_raw]
  change (v ∈ A ^ n ∧ ∀ a ∈ A, ∃ w ∈ internalFiniteAssignments A,
    (succ n = succ n ∧ w = assignmentPrepend A n a v) ∧ w ∈ S) ↔ _
  constructor
  · rintro ⟨hv, hAll⟩
    refine ⟨⟨hn, hv⟩, ?_⟩
    intro a ha
    obtain ⟨w, _hw, ⟨_hN, rfl⟩, hS⟩ := hAll a ha
    exact hS
  · rintro ⟨hv, hAll⟩
    refine ⟨hv.2, ?_⟩
    intro a ha
    exact ⟨assignmentPrepend A n a v, (hv.prepend ha).mem_internalFiniteAssignments,
      ⟨rfl, rfl⟩, hAll a ha⟩

theorem eval_boundedAssignmentExsLift_iff {n : V} (hn : n ∈ (ω : V))
    (v A S : V) :
    V ⊧/![v, A, n, succ n, internalFiniteAssignments A, S] boundedAssignmentExsLift ↔
      IsInternalAssignment A n v ∧
        ∃ a ∈ A, assignmentPrepend A n a v ∈ S := by
  rw [exsLift_raw]
  change (v ∈ A ^ n ∧ ∃ a ∈ A, ∃ w ∈ internalFiniteAssignments A,
    (succ n = succ n ∧ w = assignmentPrepend A n a v) ∧ w ∈ S) ↔ _
  constructor
  · rintro ⟨hv, a, ha, w, _hw, ⟨_hN, rfl⟩, hS⟩
    exact ⟨⟨hn, hv⟩, a, ha, hS⟩
  · rintro ⟨hv, a, ha, hS⟩
    exact ⟨hv.2, a, ha, assignmentPrepend A n a v,
      (hv.prepend ha).mem_internalFiniteAssignments, ⟨rfl, rfl⟩, hS⟩

namespace IsClosedUnderGodelOperations

/-- Bounded quantifier lifting stays in the same operation-closed class.
In the application U is the class generated from a transitive M: the
child slice need only be generated, not already an element of M.
Neither zdef nor transitivity of U is required. -/
theorem exists_assignment_all_lift {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {A n S : V}
    (hn : n ∈ (ω : V)) (hA : U A) (hT : U (internalFiniteAssignments A))
    (hN : U n) (hS : U S) :
    ∃ Y : V, U Y ∧ ∀ v : V, v ∈ Y ↔
      IsInternalAssignment A n v ∧
        ∀ a ∈ A, assignmentPrepend A n a v ∈ S := by
  have hSucc : U (succ n) := hU.insert hN hN
  let e : Fin 5 → V := ![A, n, succ n, internalFiniteAssignments A, S]
  have he : ∀ i, U (e i) := by
    intro i
    fin_cases i
    · exact hA
    · exact hN
    · exact hSucc
    · exact hT
    · exact hS
  obtain ⟨Y, hY, hMem⟩ := hU.exists_bounded_separation boundedAssignmentAllLift
    boundedAssignmentAllLift_membershipBounded hT e he
  refine ⟨Y, hY, ?_⟩
  intro v
  rw [hMem]
  have hEval : V ⊧/(v :> e) boundedAssignmentAllLift ↔
      IsInternalAssignment A n v ∧
        ∀ a ∈ A, assignmentPrepend A n a v ∈ S :=
    eval_boundedAssignmentAllLift_iff hn v A S
  rw [hEval]
  exact ⟨And.right, fun h ↦ ⟨h.1.mem_internalFiniteAssignments, h⟩⟩

theorem exists_assignment_exs_lift {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {A n S : V}
    (hn : n ∈ (ω : V)) (hA : U A) (hT : U (internalFiniteAssignments A))
    (hN : U n) (hS : U S) :
    ∃ Y : V, U Y ∧ ∀ v : V, v ∈ Y ↔
      IsInternalAssignment A n v ∧
        ∃ a ∈ A, assignmentPrepend A n a v ∈ S := by
  have hSucc : U (succ n) := hU.insert hN hN
  let e : Fin 5 → V := ![A, n, succ n, internalFiniteAssignments A, S]
  have he : ∀ i, U (e i) := by
    intro i
    fin_cases i
    · exact hA
    · exact hN
    · exact hSucc
    · exact hT
    · exact hS
  obtain ⟨Y, hY, hMem⟩ := hU.exists_bounded_separation boundedAssignmentExsLift
    boundedAssignmentExsLift_membershipBounded hT e he
  refine ⟨Y, hY, ?_⟩
  intro v
  rw [hMem]
  have hEval : V ⊧/(v :> e) boundedAssignmentExsLift ↔
      IsInternalAssignment A n v ∧
        ∃ a ∈ A, assignmentPrepend A n a v ∈ S :=
    eval_boundedAssignmentExsLift_iff hn v A S
  rw [hEval]
  exact ⟨And.right, fun h ↦ ⟨h.1.mem_internalFiniteAssignments, h⟩⟩

end IsClosedUnderGodelOperations
end
end FFL.FirstOrder.SetTheory

/-! ### NativeAssignmentTruthSlices -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Truth at one native context, represented on actual finite assignment
graphs rather than arity-dependent nested tuple codes. The native formula
and its context need not be externally standard. -/
noncomputable def nativeAssignmentTruthSlice (A n p : V) : V :=
  sep (internalFiniteAssignments A)
    (fun v ↦ domain v = n ∧ InternalSetEval A ∅ ∅ v p) (by
      apply Language.Definable.and
      · zdef
      · exact Language.DefinableRel₅.comp (P := InternalSetEval)
          (Language.DefinableFunction.const A)
          (Language.DefinableFunction.const (∅ : V))
          (Language.DefinableFunction.const (∅ : V))
          (Language.DefinableFunction.projection 0)
          (Language.DefinableFunction.const p))

instance nativeAssignmentTruthSlice.definable :
    ℒₛₑₜ-function₃[V] (nativeAssignmentTruthSlice (V := V)) := by
  have hd : ℒₛₑₜ-relation₄[V] (fun S A n p ↦ ∀ v,
      v ∈ S ↔ v ∈ internalFiniteAssignments A ∧
        domain v = n ∧ InternalSetEval A ∅ ∅ v p) := by
    apply Language.Definable.all
    apply Language.Definable.biconditional
    · zdef
    · apply Language.Definable.and
      · zdef
      · apply Language.Definable.and
        · zdef
        · exact Language.DefinableRel₅.comp (P := InternalSetEval)
            (Language.DefinableFunction.projection 2)
            (Language.DefinableFunction.const (∅ : V))
            (Language.DefinableFunction.const (∅ : V))
            (Language.DefinableFunction.projection 0)
            (Language.DefinableFunction.projection 4)
  apply hd.of_iff
  intro e
  change e 0 = nativeAssignmentTruthSlice (e 1) (e 2) (e 3) ↔ _
  rw [mem_ext_iff]
  simp only [nativeAssignmentTruthSlice, mem_sep_iff]

theorem mem_nativeAssignmentTruthSlice {A n p v : V} :
    v ∈ nativeAssignmentTruthSlice A n p ↔
      IsInternalAssignment A n v ∧ InternalSetEval A ∅ ∅ v p := by
  rw [nativeAssignmentTruthSlice, mem_sep_iff]
  constructor
  · rintro ⟨hv, hn, hTruth⟩
    have hAssignment := mem_internalFiniteAssignments_iff.mp hv
    exact ⟨by simpa only [hn] using hAssignment, hTruth⟩
  · rintro ⟨hv, hTruth⟩
    exact ⟨hv.mem_internalFiniteAssignments, hv.domain_eq, hTruth⟩

theorem nativeAssignmentTruthSlice_subset (A n p : V) :
    nativeAssignmentTruthSlice A n p ⊆ internalFiniteAssignments A :=
  fun _ h ↦ (mem_nativeAssignmentTruthSlice.mp h).1.mem_internalFiniteAssignments

private def assignmentAtomSliceMatrix (r : Language.Set.Rel 2) :
    Semisentence ℒₛₑₜ 5 :=
  boundedFunctionGraph #0 #2 #1 ⋏
    membershipBex #1 (membershipBex #2
      (boundedPairMemGraph #2 #5 #1 ⋏
        boundedPairMemGraph #2 #6 #0 ⋏ .rel r ![#1, #0]))

private theorem assignmentAtomSliceMatrix_bounded (r : Language.Set.Rel 2) :
    IsMembershipBounded (assignmentAtomSliceMatrix r) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.bex #1 (.bex #2
      (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (.and (boundedPairMemGraph_membershipBounded _ _ _) (.rel _ _)))))

private theorem assignmentAtomSliceMatrix_eval (r : Language.Set.Rel 2)
    {A n i j : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) (hj : j ∈ n) (v : V) :
    V ⊧/![v, A, n, i, j] (assignmentAtomSliceMatrix r) ↔
      IsInternalAssignment A n v ∧
        InternalSetAtomicTruth ∅ v (SetSyntaxQuotation.setRelCode 2 r)
          (internalSetBvar i) (internalSetBvar j) := by
  have hRaw : V ⊧/![v, A, n, i, j] (assignmentAtomSliceMatrix r) ↔
      v ∈ A ^ n ∧ ∃ x ∈ A, ∃ y ∈ A,
        ⟨i, x⟩ₖ ∈ v ∧ ⟨j, y⟩ₖ ∈ v ∧
          V ⊧/![x, y] (Semiformula.rel r ![#0, #1] : Semisentence ℒₛₑₜ 2) := by
    simp only [assignmentAtomSliceMatrix, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq, eval_boundedFunctionGraph_iff, Semiterm.val_bvar,
      eval_membershipBex, eval_boundedPairMemGraph_iff, Semiformula.eval_rel₂]
    rfl
  rw [hRaw]
  have hAtomic (x y : V) :
      V ⊧/![x, y] (Semiformula.rel r ![#0, #1] : Semisentence ℒₛₑₜ 2) ↔
        (SetSyntaxQuotation.setRelCode 2 r = (0 : V) ∧ x = y) ∨
          (SetSyntaxQuotation.setRelCode 2 r = (1 : V) ∧ x ∈ y) := by
    cases r <;> simp [SetSyntaxQuotation.setRelCode] <;> rfl
  simp only [InternalSetAtomicTruth, internalSetTermValue_bvar]
  constructor
  · rintro ⟨hv, x, _hx, y, _hy, hix, hjy, hRel⟩
    exact ⟨⟨hn, hv⟩, by
      rw [value_eq_of_kpair_mem hv hix, value_eq_of_kpair_mem hv hjy]
      exact (hAtomic x y).mp hRel⟩
  · rintro ⟨hv, hRel⟩
    obtain ⟨x, hx, hix⟩ := exists_of_mem_function hv.2 i hi
    obtain ⟨y, hy, hjy⟩ := exists_of_mem_function hv.2 j hj
    refine ⟨hv.2, x, hx, y, hy, hix, hjy, (hAtomic x y).mpr ?_⟩
    simpa only [value_eq_of_kpair_mem hv.2 hix, value_eq_of_kpair_mem hv.2 hjy] using hRel

private theorem exists_assignment_context {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {A n : V}
    (hn : n ∈ (ω : V)) (hA : U A) (hT : U (internalFiniteAssignments A)) (hN : U n) :
    ∃ Y : V, U Y ∧ ∀ v : V, v ∈ Y ↔ IsInternalAssignment A n v := by
  obtain ⟨Y, hY, hMem⟩ := hU.exists_bounded_separation
    (boundedFunctionGraph #0 #2 #1 : Semisentence ℒₛₑₜ 3)
    (boundedFunctionGraph_membershipBounded _ _ _) hT ![A, n]
    (Fin.cases hA (Fin.cases hN (fun i ↦ Fin.elim0 i)))
  refine ⟨Y, hY, ?_⟩
  intro v
  rw [hMem]
  have hEval : V ⊧/(v :> ![A, n])
      (boundedFunctionGraph #0 #2 #1 : Semisentence ℒₛₑₜ 3) ↔ v ∈ A ^ n := by simp
  rw [hEval]
  exact ⟨fun h ↦ ⟨hn, h.2⟩, fun h ↦ ⟨h.mem_internalFiniteAssignments, h.2⟩⟩

private theorem generated_assignment_atom {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {A n i j : V}
    (r : Language.Set.Rel 2) (hn : n ∈ (ω : V)) (hi : i ∈ n) (hj : j ∈ n)
    (hA : U A) (hT : U (internalFiniteAssignments A))
    (hN : U n) (hI : U i) (hJ : U j) :
    U (nativeAssignmentTruthSlice A n
      (internalSetRel (SetSyntaxQuotation.setRelCode 2 r)
        (internalSetBvar i) (internalSetBvar j))) := by
  obtain ⟨Y, hY, hMem⟩ := hU.exists_bounded_separation
    (assignmentAtomSliceMatrix r) (assignmentAtomSliceMatrix_bounded r)
    hT ![A, n, i, j]
    (Fin.cases hA (Fin.cases hN (Fin.cases hI (Fin.cases hJ (fun k ↦ Fin.elim0 k)))))
  have hr : SetSyntaxQuotation.setRelCode 2 r ∈ (2 : V) := by
    cases r <;> simp [SetSyntaxQuotation.setRelCode]
  have ht : IsInternalSetTerm (∅ : V) n (internalSetBvar i) :=
    isInternalSetTerm_bvar_iff.mpr ⟨hn, hi⟩
  have hu : IsInternalSetTerm (∅ : V) n (internalSetBvar j) :=
    isInternalSetTerm_bvar_iff.mpr ⟨hn, hj⟩
  have hEq : Y = nativeAssignmentTruthSlice A n
      (internalSetRel (SetSyntaxQuotation.setRelCode 2 r)
        (internalSetBvar i) (internalSetBvar j)) := by
    apply mem_ext
    intro v
    rw [hMem, mem_nativeAssignmentTruthSlice]
    have hEval := assignmentAtomSliceMatrix_eval (A := A) r hn hi hj v
    change V ⊧/(v :> ![A, n, i, j]) (assignmentAtomSliceMatrix r) ↔ _ at hEval
    rw [hEval]
    constructor
    · rintro ⟨_hv, hv, hTruth⟩
      exact ⟨hv, (internalSetEval_rel hv hr ht hu).mpr hTruth⟩
    · rintro ⟨hv, hTruth⟩
      exact ⟨hv.mem_internalFiniteAssignments, hv, (internalSetEval_rel hv hr ht hu).mp hTruth⟩
  exact hEq ▸ hY

private theorem generated_native_rel {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U)
    (hNat : ∀ k ∈ (ω : V), U k) {A n r t u : V}
    (hA : U A) (hT : U (internalFiniteAssignments A)) (hn : n ∈ (ω : V))
    (hr : r ∈ (2 : V))
    (ht : IsInternalSetTerm (∅ : V) n t) (hu : IsInternalSetTerm (∅ : V) n u) :
    U (nativeAssignmentTruthSlice A n (internalSetRel r t u)) := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, _ht⟩
  · rcases hu.2 with ⟨j, hj, rfl⟩ | ⟨j, hj, _hu⟩
    · have hI := hNat i (IsOrdinal.ω.transitive n hn i hi)
      have hJ := hNat j (IsOrdinal.ω.transitive n hn j hj)
      obtain ⟨o, rfl⟩ := (mem_natCast_iff_exists_fin 2 r).mp hr
      fin_cases o
      · simpa only [SetSyntaxQuotation.setRelCode, Fin.val_zero, cast_zero_def] using
          generated_assignment_atom hU Language.Set.Rel.eq hn hi hj hA hT (hNat n hn) hI hJ
      · simpa only [SetSyntaxQuotation.setRelCode, Fin.val_one, cast_one_def] using
          generated_assignment_atom hU Language.Set.Rel.mem hn hi hj hA hT (hNat n hn) hI hJ
    · exact (not_mem_empty hj).elim
  · exact (not_mem_empty hi).elim

/-- One operation-closed class contains every fixed-context native truth
slice as soon as it contains the value carrier and the common finite
assignment carrier. Child slices are parameters in this generated class;
they are not assumed to be members of the original structure. Definable
native formula induction, rather than external syntax recursion, keeps
the working carrier unchanged through every native binder depth. -/
theorem IsClosedUnderGodelOperations.assignmentTruthSlice {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) (hDef : ℒₛₑₜ-predicate[V] U)
    {A n p : V} (hA : U A) (hT : U (internalFiniteAssignments A))
    (hp : IsInternalSetFormula (∅ : V) n p) :
    U (nativeAssignmentTruthSlice A n p) := by
  let := hDef
  have hNat : ∀ k ∈ (ω : V), U k :=
    hU.naturals hDef (hU.empty_of_nonempty ⟨A, hA⟩)
  have hP : ℒₛₑₜ-relation[V]
      (fun n p ↦ U (nativeAssignmentTruthSlice A n p)) :=
    Language.DefinablePred.comp
      (Language.DefinableFunction₃.comp (F := nativeAssignmentTruthSlice)
        (Language.DefinableFunction.const A)
        (Language.DefinableFunction.projection 0)
        (Language.DefinableFunction.projection 1))
  refine IsInternalSetFormula.induction
    (fun n p ↦ U (nativeAssignmentTruthSlice A n p)) hP
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u hn hr ht hu
    exact generated_native_rel hU hNat hA hT hn hr ht hu
  · intro n r t u hn hr ht hu
    obtain ⟨Y, hY, hMem⟩ := exists_assignment_context hU hn hA hT (hNat n hn)
    have hRel := generated_native_rel hU hNat hA hT hn hr ht hu
    have hEq : nativeAssignmentTruthSlice A n (internalSetNRel r t u) =
        Y \ nativeAssignmentTruthSlice A n (internalSetRel r t u) := by
      apply mem_ext
      intro v
      rw [mem_nativeAssignmentTruthSlice, mem_sdiff_iff, hMem, mem_nativeAssignmentTruthSlice]
      by_cases hv : IsInternalAssignment A n v
      · simp only [hv, true_and, internalSetEval_nrel hv hr ht hu,
          internalSetEval_rel hv hr ht hu]
      · simp only [hv, false_and]
    rw [hEq]
    exact hU.diff hY hRel
  · intro n hn
    obtain ⟨Y, hY, hMem⟩ := exists_assignment_context hU hn hA hT (hNat n hn)
    have hEq : Y = nativeAssignmentTruthSlice A n internalSetVerum := by
      apply mem_ext
      intro v
      rw [hMem, mem_nativeAssignmentTruthSlice]
      exact ⟨fun hv ↦ ⟨hv, internalSetEval_verum hv⟩, And.left⟩
    exact hEq ▸ hY
  · intro n _hn
    have hEq : nativeAssignmentTruthSlice A n internalSetFalsum = (∅ : V) := by
      apply mem_ext
      intro v
      simp only [mem_nativeAssignmentTruthSlice, internalSetEval_falsum, and_false, not_mem_empty]
    rw [hEq]
    exact hU.empty_of_nonempty ⟨A, hA⟩
  · intro n p q hp hq ihp ihq
    have hEq : nativeAssignmentTruthSlice A n (internalSetAnd p q) =
        nativeAssignmentTruthSlice A n p ∩ nativeAssignmentTruthSlice A n q := by
      apply mem_ext
      intro v
      rw [mem_nativeAssignmentTruthSlice, mem_inter_iff,
        mem_nativeAssignmentTruthSlice, mem_nativeAssignmentTruthSlice]
      constructor
      · rintro ⟨hv, hTruth⟩
        obtain ⟨hLeft, hRight⟩ := (internalSetEval_and hv hp hq).mp hTruth
        exact ⟨⟨hv, hLeft⟩, hv, hRight⟩
      · rintro ⟨⟨hv, hLeft⟩, _hv, hRight⟩
        exact ⟨hv, (internalSetEval_and hv hp hq).mpr ⟨hLeft, hRight⟩⟩
    rw [hEq]
    exact hU.inter ihp ihq
  · intro n p q hp hq ihp ihq
    have hEq : nativeAssignmentTruthSlice A n (internalSetOr p q) =
        nativeAssignmentTruthSlice A n p ∪ nativeAssignmentTruthSlice A n q := by
      apply mem_ext
      intro v
      rw [mem_nativeAssignmentTruthSlice, mem_union_iff,
        mem_nativeAssignmentTruthSlice, mem_nativeAssignmentTruthSlice]
      constructor
      · rintro ⟨hv, hTruth⟩
        rcases (internalSetEval_or hv hp hq).mp hTruth with hLeft | hRight
        · exact Or.inl ⟨hv, hLeft⟩
        · exact Or.inr ⟨hv, hRight⟩
      · rintro (⟨hv, hLeft⟩ | ⟨hv, hRight⟩)
        · exact ⟨hv, (internalSetEval_or hv hp hq).mpr (Or.inl hLeft)⟩
        · exact ⟨hv, (internalSetEval_or hv hp hq).mpr (Or.inr hRight)⟩
    rw [hEq]
    exact hU.binaryUnion ihp ihq
  · intro n p hn hp ih
    obtain ⟨Y, hY, hMem⟩ := hU.exists_assignment_all_lift hn hA hT (hNat n hn) ih
    have hEq : Y = nativeAssignmentTruthSlice A n (internalSetAll p) := by
      apply mem_ext
      intro v
      rw [hMem, mem_nativeAssignmentTruthSlice]
      constructor
      · rintro ⟨hv, hAll⟩
        refine ⟨hv, (internalSetEval_all hv hp).mpr ?_⟩
        intro a ha
        exact (mem_nativeAssignmentTruthSlice.mp (hAll a ha)).2
      · rintro ⟨hv, hTruth⟩
        refine ⟨hv, ?_⟩
        intro a ha
        exact mem_nativeAssignmentTruthSlice.mpr
          ⟨hv.prepend ha, (internalSetEval_all hv hp).mp hTruth a ha⟩
    exact hEq ▸ hY
  · intro n p hn hp ih
    obtain ⟨Y, hY, hMem⟩ := hU.exists_assignment_exs_lift hn hA hT (hNat n hn) ih
    have hEq : Y = nativeAssignmentTruthSlice A n (internalSetExs p) := by
      apply mem_ext
      intro v
      rw [hMem, mem_nativeAssignmentTruthSlice]
      constructor
      · rintro ⟨hv, a, ha, hChild⟩
        exact ⟨hv, (internalSetEval_exs hv hp).mpr
          ⟨a, ha, (mem_nativeAssignmentTruthSlice.mp hChild).2⟩⟩
      · rintro ⟨hv, hTruth⟩
        obtain ⟨a, ha, hChild⟩ := (internalSetEval_exs hv hp).mp hTruth
        exact ⟨hv, a, ha, mem_nativeAssignmentTruthSlice.mpr ⟨hv.prepend ha, hChild⟩⟩
    exact hEq ▸ hY

/-- Def admission follows only after the entire graph carrier is an
actual member of the transitive working set. Natural indices themselves
need not be members: they are generated in its ten-operation class. -/
theorem nativeAssignmentTruthSlice_mem_definablePowerSet {M A n p : V}
    (hTrans : IsTransitive M) (hA : A ∈ M) (hT : internalFiniteAssignments A ∈ M)
    (hp : IsInternalSetFormula (∅ : V) n p) :
    nativeAssignmentTruthSlice A n p ∈ definablePowerSet M := by
  have hClosed := internallyGodelGenerated_closed M
  have hDef : ℒₛₑₜ-predicate[V] (IsInternalGodelGenerated M) :=
    Language.DefinableRel.comp (P := IsInternalGodelGenerated)
      (Language.DefinableFunction.const M) (Language.DefinableFunction.projection 0)
  have hGen := hClosed.assignmentTruthSlice hDef
    (internallyGodelGenerated_of_mem hA) (internallyGodelGenerated_of_mem hT) hp
  apply hGen.mem_definablePowerSet hTrans
  intro v hv
  exact hTrans.transitive _ hT v (nativeAssignmentTruthSlice_subset A n p v hv)

/-- All native fixed-context truth slices over L_alpha fit at one
uniform five-successor bound. This is independent of native formula
depth and assignment arity, and uses no nested tuple coding. It does
not claim a whole all-context satisfaction table is in that stage. -/
theorem nativeAssignmentTruthSlice_mem_constructibleHierarchy_advance_five {α n p : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hp : IsInternalSetFormula (∅ : V) n p) :
    nativeAssignmentTruthSlice (constructibleHierarchy α) n p ∈
      constructibleHierarchy (constructibleStageAdvance α 5) := by
  change nativeAssignmentTruthSlice (constructibleHierarchy α) n p ∈
    constructibleHierarchy (succ (constructibleStageAdvance α 4))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hα 4)]
  exact nativeAssignmentTruthSlice_mem_definablePowerSet
    (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hα 4))
    (constructibleHierarchy_advance_mono hα (show 1 ≤ 4 by decide) _
      (constructibleHierarchy_mem_succ hα))
    (internalFiniteAssignments_constructibleHierarchy_mem_advance_four hα hω) hp

end
end FFL.FirstOrder.SetTheory

/-! ### NativeAssignmentTruthFamilies -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native finite class-function graphs cost three successor stages
once their keys and values are in the working stage. The graph is supplied
by Replacement, not by choosing witnesses or decoding native finiteness. -/
theorem classFunctionRestriction_mem_constructibleHierarchy_advance_three
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) {α C : V}
    (hα : IsOrdinal α) (hFin : IsFinite C) (hC : C ⊆ constructibleHierarchy α)
    (hValues : ∀ c ∈ C, G c ∈ constructibleHierarchy α) :
    classFunctionRestriction G hG C ∈
      constructibleHierarchy (constructibleStageAdvance α 3) := by
  have hFinite : IsFinite (classFunctionRestriction G hG C) :=
    IsFunction.finite_of_finite_domain (by simpa only [domain_classFunctionRestriction] using hFin)
  apply hFinite.mem_constructibleHierarchy_succ_of_subset
    (constructibleStageAdvance_isOrdinal hα 2)
  intro z hz
  obtain ⟨c, hc, rfl⟩ := mem_classFunctionRestriction.mp hz
  exact kpair_mem_constructibleHierarchy_advance_two hα (hC c hc) (hValues c hc)

/-- Once L_alpha contains each native natural, it contains every native
hereditarily finite set. This uses the exact ordinal trace of L, not a
rank-to-constructibility inference. -/
theorem cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset {α : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    cumulativeHierarchy (ω : V) ⊆ constructibleHierarchy α := by
  rw [← constructibleHierarchy_omega_eq_cumulativeHierarchy]
  exact constructibleHierarchy_mono IsOrdinal.ω hα
    (fun n hn ↦ (ordinal_mem_constructibleHierarchy_iff hα (IsOrdinal.nat hn)).mp (hω n hn))

/-- Actual truth slices indexed by native context/formula pairs. This
collects only the given support, not all formulas or all arities. -/
noncomputable def nativeAssignmentTruthFamily (A C : V) : V :=
  classFunctionRestriction
    (fun c ↦ nativeAssignmentTruthSlice A (kpair.π₁ c) (kpair.π₂ c)) (by zdef) C

instance nativeAssignmentTruthFamily.definable :
    ℒₛₑₜ-function₂[V] (nativeAssignmentTruthFamily (V := V)) := by
  have hEq : (fun H A C : V ↦ H = nativeAssignmentTruthFamily A C) =
      (fun H A C : V ↦ ∀ z, z ∈ H ↔ ∃ c ∈ C,
        z = ⟨c, nativeAssignmentTruthSlice A (kpair.π₁ c) (kpair.π₂ c)⟩ₖ) := by
    funext H A C
    apply propext
    rw [mem_ext_iff]
    simp only [nativeAssignmentTruthFamily, mem_classFunctionRestriction]
  change ℒₛₑₜ-relation₃[V] (fun H A C ↦ H = nativeAssignmentTruthFamily A C)
  rw [hEq]
  zdef

instance nativeAssignmentTruthFamily.isFunction (A C : V) :
    IsFunction (nativeAssignmentTruthFamily A C) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem domain_nativeAssignmentTruthFamily (A C : V) :
    domain (nativeAssignmentTruthFamily A C) = C :=
  domain_classFunctionRestriction _ _ _

theorem kpair_mem_nativeAssignmentTruthFamily {A C c S : V} :
    ⟨c, S⟩ₖ ∈ nativeAssignmentTruthFamily A C ↔
      c ∈ C ∧ S = nativeAssignmentTruthSlice A (kpair.π₁ c) (kpair.π₂ c) :=
  kpair_mem_classFunctionRestriction

theorem nativeAssignmentTruthFamily_value {A C n p : V} (hc : (⟨n, p⟩ₖ : V) ∈ C) :
    value (nativeAssignmentTruthFamily A C) (⟨n, p⟩ₖ : V) = nativeAssignmentTruthSlice A n p := by
  apply value_eq_of_kpair_mem (IsFunction.mem_function (nativeAssignmentTruthFamily A C))
  apply kpair_mem_nativeAssignmentTruthFamily.mpr
  exact ⟨hc, by simp⟩

theorem nativeAssignmentTruthFamily_finite {A C : V} (hC : IsFinite C) :
    IsFinite (nativeAssignmentTruthFamily A C) :=
  IsFunction.finite_of_finite_domain (by simpa only [domain_nativeAssignmentTruthFamily] using hC)

/-- Every supplied HF parsing support has its actual truth-family graph
at one uniform eight-successor bound. Supported certificates guarantee
that every key is a valid context/formula pair, including quantified
subformulas at their correct successor contexts. -/
theorem nativeAssignmentTruthFamily_mem_constructibleHierarchy_advance_eight
    {α C U : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hCert : IsSupportedInternalSetFormulaCertificate (∅ : V) C U) :
    nativeAssignmentTruthFamily (constructibleHierarchy α) C ∈
      constructibleHierarchy (constructibleStageAdvance α 8) := by
  have hHF := cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω
  have hKeys : C ⊆ constructibleHierarchy (constructibleStageAdvance α 5) := by
    intro c hc
    exact constructibleHierarchy_advance_mono hα (show 0 ≤ 5 by decide) c
      (hHF c (isLimitOrdinal_omega.transitive_cumulativeHierarchy.transitive C hC c hc))
  have hValues : ∀ c ∈ C,
      nativeAssignmentTruthSlice (constructibleHierarchy α) (kpair.π₁ c) (kpair.π₂ c) ∈
        constructibleHierarchy (constructibleStageAdvance α 5) := by
    intro c hc
    obtain ⟨n, _hn, p, _hp, rfl, _hclause⟩ := hCert c hc
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
      nativeAssignmentTruthSlice_mem_constructibleHierarchy_advance_five hα hω
        (hCert.forget.formula hc)
  simpa only [constructibleStageAdvance, nativeAssignmentTruthFamily] using
    classFunctionRestriction_mem_constructibleHierarchy_advance_three
      (fun c ↦ nativeAssignmentTruthSlice (constructibleHierarchy α) (kpair.π₁ c) (kpair.π₂ c))
      (by zdef) (constructibleStageAdvance_isOrdinal hα 5)
      (isFinite_of_mem_cumulativeHierarchy_omega hC) hKeys hValues

/-- Every native formula has actual finite truth-family witnesses at the
same bound, independent of its native depth and arity. Existing native
HF parsing certificates provide the support; no new syntax encoding,
external enumeration, or object-level choice is needed. -/
theorem IsInternalSetFormula.exists_nativeAssignmentTruthFamily_mem_advance_eight
    {α n p : V} (hp : IsInternalSetFormula (∅ : V) n p)
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![(∅ : V), n, p, C, U] boundedInternalSetFormulaWitness ∧
      nativeAssignmentTruthFamily (constructibleHierarchy α) C ∈
        constructibleHierarchy (constructibleStageAdvance α 8) := by
  obtain ⟨C, hC, U, hU, hWitness⟩ :=
    hp.exists_hf_bounded_certificate_of_free_codes (empty_subset _)
  have hCert := (eval_boundedInternalSetFormulaWitness_iff _).mp hWitness
  exact ⟨C, hC, U, hU, hWitness,
    nativeAssignmentTruthFamily_mem_constructibleHierarchy_advance_eight hα hω hC hCert.1⟩

/-- These actual finite truth-family witnesses already belong to every
later nonzero limit stage. A full uniform satisfaction collector still
requires a separate certificate checker and its correctness proof. -/
theorem IsInternalSetFormula.exists_nativeAssignmentTruthFamily_mem_limit
    {α δ n p : V} (hp : IsInternalSetFormula (∅ : V) n p)
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ)
    (hω : (ω : V) ⊆ constructibleHierarchy α) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![(∅ : V), n, p, C, U] boundedInternalSetFormulaWitness ∧
      nativeAssignmentTruthFamily (constructibleHierarchy α) C ∈ constructibleHierarchy δ := by
  obtain ⟨C, hC, U, hU, hWitness, hFamily⟩ :=
    hp.exists_nativeAssignmentTruthFamily_mem_advance_eight (hδ.1.of_mem hαδ) hω
  exact ⟨C, hC, U, hU, hWitness,
    constructibleHierarchy_subset_of_mem hδ.1 (constructibleStageAdvance_mem_limit hδ hαδ 8)
      _ hFamily⟩

end
end FFL.FirstOrder.SetTheory

/-! ### NativeAssignmentTruthCertificates -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Raw lookup at a full native context/formula key. -/
def NativeAssignmentTruthLookup (H C n p S : V) : Prop :=
  (⟨n, p⟩ₖ : V) ∈ C ∧ (⟨(⟨n, p⟩ₖ : V), S⟩ₖ : V) ∈ H

/-- Both term indices are bounded by the context, not by the parsing
support. Negation affects only the atomic relation, never the reads. -/
def NativeAssignmentTruthAtomRead (negative : Bool) (r t u v A n : V) : Prop :=
  ∃ i ∈ n, ∃ j ∈ n, ∃ x ∈ A, ∃ y ∈ A,
    t = internalSetBvar i ∧ u = internalSetBvar j ∧
    (⟨i, x⟩ₖ : V) ∈ v ∧ (⟨j, y⟩ₖ : V) ∈ v ∧
    (if negative then ¬((r = (0 : V) ∧ x = y) ∨ (r = (1 : V) ∧ x ∈ y))
      else ((r = (0 : V) ∧ x = y) ∨ (r = (1 : V) ∧ x ∈ y)))

/-- All constructor witnesses and child truth sets are named by supplied
bounds. Quantified children use the successor context and the arbitrary
assignment pool T, not an assumed full assignment carrier. -/
def NativeAssignmentTruthClause (A C U T W H n p v : V) : Prop :=
  (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U,
    p = internalSetRel r t u ∧ NativeAssignmentTruthAtomRead false r t u v A n) ∨
  (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U,
    p = internalSetNRel r t u ∧ NativeAssignmentTruthAtomRead true r t u v A n) ∨
  p = internalSetVerum ∨
  (p = internalSetFalsum ∧ False) ∨
  (∃ a ∈ U, ∃ b ∈ U, ∃ S ∈ W, ∃ Q ∈ W,
    p = internalSetAnd a b ∧ NativeAssignmentTruthLookup H C n a S ∧
      NativeAssignmentTruthLookup H C n b Q ∧ v ∈ S ∧ v ∈ Q) ∨
  (∃ a ∈ U, ∃ b ∈ U, ∃ S ∈ W, ∃ Q ∈ W,
    p = internalSetOr a b ∧ NativeAssignmentTruthLookup H C n a S ∧
      NativeAssignmentTruthLookup H C n b Q ∧ (v ∈ S ∨ v ∈ Q)) ∨
  (∃ a ∈ U, ∃ N ∈ U, ∃ S ∈ W,
    p = internalSetAll a ∧ N = succ n ∧ NativeAssignmentTruthLookup H C N a S ∧
      ∀ x ∈ A, ∃ w ∈ T, w = assignmentPrepend A n x v ∧ w ∈ S) ∨
  (∃ a ∈ U, ∃ N ∈ U, ∃ S ∈ W,
    p = internalSetExs a ∧ N = succ n ∧ NativeAssignmentTruthLookup H C N a S ∧
      ∃ x ∈ A, ∃ w ∈ T, w = assignmentPrepend A n x v ∧ w ∈ S)

/-- Prepend coverage is checked independently of truth. The parsing
support bounds the child and successor context in each quantified row. -/
def NativeAssignmentTruthPoolCoverage (A U T n p : V) : Prop :=
  ∀ a ∈ U, ∀ N ∈ U,
    ((p = internalSetAll a ∨ p = internalSetExs a) ∧ N = succ n) →
      ∀ v ∈ T, v ∈ A ^ n →
        ∀ x ∈ A, assignmentPrepend A n x v ∈ T

/-- Exact raw certificate conditions. Slice containment rejects garbage
outside the pool, while coverage prevents missing assignments from
making a quantifier spuriously false. No HF or finiteness premise occurs. -/
def IsNativeAssignmentTruthFamilyCertificate (A C U T W H Z : V) : Prop :=
  Z = (∅ : V) ∧ IsSupportedInternalSetFormulaCertificate Z C U ∧ H ∈ W ^ C ∧
    ∀ n ∈ U, ∀ p ∈ U, ∀ S ∈ W, NativeAssignmentTruthLookup H C n p S →
      S ⊆ T ∧
        (∀ v ∈ T, v ∈ S ↔ v ∈ A ^ n ∧ NativeAssignmentTruthClause A C U T W H n p v) ∧
        NativeAssignmentTruthPoolCoverage A U T n p


/-- Literal bounded lookup. Argument order is H,C,n,p,S. -/
def boundedNativeAssignmentTruthLookup : Semisentence ℒₛₑₜ 5 :=
  membershipBex #1
    (boundedKPairGraph #0 #3 #4 ⋏ boundedPairMemGraph #1 #0 #5)

theorem boundedNativeAssignmentTruthLookup_membershipBounded :
    IsMembershipBounded boundedNativeAssignmentTruthLookup :=
  .bex #1 (.and (boundedKPairGraph_membershipBounded _ _ _)
    (boundedPairMemGraph_membershipBounded _ _ _))

@[simp] theorem eval_boundedNativeAssignmentTruthLookup_iff (e : Fin 5 → V) :
    V ⊧/e boundedNativeAssignmentTruthLookup ↔
      NativeAssignmentTruthLookup (e 0) (e 1) (e 2) (e 3) (e 4) := by
  simp [boundedNativeAssignmentTruthLookup, NativeAssignmentTruthLookup,
    eval_boundedKPairGraph_iff, eval_boundedPairMemGraph_iff]

def boundedNativeAssignmentTruthAtomRelation : Semisentence ℒₛₑₜ 3 :=
  (boundedNumeralGraph 0 #0 ⋏ .rel Language.Set.Rel.eq ![#1, #2]) ⋎
    (boundedNumeralGraph 1 #0 ⋏ .rel Language.Set.Rel.mem ![#1, #2])

private theorem boundedNativeAssignmentTruthAtomRelation_bounded : IsMembershipBounded
  boundedNativeAssignmentTruthAtomRelation :=
  .or (.and (boundedNumeralGraph_membershipBounded _ _) (.rel _ _))
    (.and (boundedNumeralGraph_membershipBounded _ _) (.rel _ _))

/-- Arguments r,t,u,v,A,n. All value witnesses are bounded by A. -/
def boundedNativeAssignmentTruthAtomRead (negative : Bool) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #6 (membershipBex #7
    (boundedTaggedKPairGraph 0 #5 #3 ⋏
      (boundedTaggedKPairGraph 0 #6 #2 ⋏
        (boundedPairMemGraph #7 #3 #1 ⋏
          (boundedPairMemGraph #7 #2 #0 ⋏
            (if negative then ∼ boundedNativeAssignmentTruthAtomRelation.subst ![#4, #1, #0]
              else boundedNativeAssignmentTruthAtomRelation.subst ![#4, #1, #0]))))))))

private theorem boundedNativeAssignmentTruthAtomRead_bounded (negative : Bool) :
    IsMembershipBounded (boundedNativeAssignmentTruthAtomRead negative) := by
  unfold boundedNativeAssignmentTruthAtomRead
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  refine .and (boundedTaggedKPairGraph_membershipBounded _ _ _) ?_
  refine .and (boundedTaggedKPairGraph_membershipBounded _ _ _) ?_
  refine .and (boundedPairMemGraph_membershipBounded _ _ _) ?_
  refine .and (boundedPairMemGraph_membershipBounded _ _ _) ?_
  cases negative
  · exact boundedNativeAssignmentTruthAtomRelation_bounded.subst _
  · exact (boundedNativeAssignmentTruthAtomRelation_bounded.subst _).neg

@[simp] private theorem boundedNativeAssignmentTruthAtomRead_eval (negative : Bool) (e : Fin 6 →
  V) :
    V ⊧/e (boundedNativeAssignmentTruthAtomRead negative) ↔
      NativeAssignmentTruthAtomRead negative (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) := by
  cases negative <;>
    simp [boundedNativeAssignmentTruthAtomRead, boundedNativeAssignmentTruthAtomRelation,
      NativeAssignmentTruthAtomRead,
      eval_boundedTaggedKPairGraph_iff, eval_boundedPairMemGraph_iff,
      eval_boundedNumeralGraph_iff, Semiformula.eval_substs, closedSetTermIndex,
      internalSetBvar]
  all_goals simp [rel_eq_iff, rel_mem_iff, imp_iff_not_or]

/-- Common clause environment A,C,U,T,W,H,n,p,v. -/
def boundedNativeAssignmentTruthAtomClause (negative : Bool) : Semisentence ℒₛₑₜ 9 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4
    (boundedInternalSetAtomGraph (if negative then 1 else 0) #10 #2 #1 #0 ⋏
      (boundedNativeAssignmentTruthAtomRead negative).subst ![#2, #1, #0, #11, #3, #9])))

private theorem boundedNativeAssignmentTruthAtomClause_bounded (negative : Bool) :
    IsMembershipBounded (boundedNativeAssignmentTruthAtomClause negative) :=
  .bex #2 (.bex #3 (.bex #4 (.and (boundedInternalSetAtomGraph_membershipBounded _ _ _ _ _)
    ((boundedNativeAssignmentTruthAtomRead_bounded negative).subst _))))

@[simp] private theorem boundedNativeAssignmentTruthAtomClause_eval (negative : Bool) (e : Fin 9
  → V) :
    V ⊧/e (boundedNativeAssignmentTruthAtomClause negative) ↔
      ∃ r ∈ e 2, ∃ t ∈ e 2, ∃ u ∈ e 2,
        (e 7 = (if negative then internalSetNRel r t u else internalSetRel r t u)) ∧
          NativeAssignmentTruthAtomRead negative r t u (e 8) (e 0) (e 6) := by
  cases negative <;>
    simp [boundedNativeAssignmentTruthAtomClause, eval_boundedInternalSetAtomGraph_iff,
      Semiformula.eval_substs, closedSetTermIndex, internalSetRel, internalSetNRel]

def boundedNativeAssignmentTruthBinaryClause (disj : Bool) : Semisentence ℒₛₑₜ 9 :=
  membershipBex #2 (membershipBex #3 (membershipBex #6 (membershipBex #7
    (boundedInternalSetBinaryGraph (if disj then 5 else 4) #11 #3 #2 ⋏
      (boundedNativeAssignmentTruthLookup.subst ![#9, #5, #10, #3, #1] ⋏
        (boundedNativeAssignmentTruthLookup.subst ![#9, #5, #10, #2, #0] ⋏
          (if disj then .rel Language.Set.Rel.mem ![#12, #1] ⋎ .rel Language.Set.Rel.mem ![#12, #0]
            else .rel Language.Set.Rel.mem ![#12, #1] ⋏ .rel Language.Set.Rel.mem ![#12, #0])))))))

private theorem boundedNativeAssignmentTruthBinaryClause_bounded (disj : Bool) :
    IsMembershipBounded (boundedNativeAssignmentTruthBinaryClause disj) := by
  unfold boundedNativeAssignmentTruthBinaryClause
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  refine .and (boundedInternalSetBinaryGraph_membershipBounded _ _ _ _) ?_
  refine .and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _) ?_
  refine .and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _) ?_
  cases disj
  · exact .and (.rel _ _) (.rel _ _)
  · exact .or (.rel _ _) (.rel _ _)

@[simp] private theorem boundedNativeAssignmentTruthBinaryClause_eval (disj : Bool) (e : Fin 9 →
  V) :
    V ⊧/e (boundedNativeAssignmentTruthBinaryClause disj) ↔
      ∃ a ∈ e 2, ∃ b ∈ e 2, ∃ S ∈ e 4, ∃ Q ∈ e 4,
        e 7 = (if disj then internalSetOr a b else internalSetAnd a b) ∧
          NativeAssignmentTruthLookup (e 5) (e 1) (e 6) a S ∧
          NativeAssignmentTruthLookup (e 5) (e 1) (e 6) b Q ∧
          (if disj then e 8 ∈ S ∨ e 8 ∈ Q else e 8 ∈ S ∧ e 8 ∈ Q) := by
  cases disj <;>
    simp [boundedNativeAssignmentTruthBinaryClause, eval_boundedInternalSetBinaryGraph_iff,
      Semiformula.eval_substs, closedSetTermIndex, internalSetAnd, internalSetOr]
  all_goals rfl

def boundedNativeAssignmentTruthPrependBody : Semisentence ℒₛₑₜ 14 :=
  boundedAssignmentPrependWitness.subst ![#0, #5, #11, #1, #13, #3] ⋏
    .rel Language.Set.Rel.mem ![#0, #2]

private theorem boundedNativeAssignmentTruthPrependBody_bounded :
    IsMembershipBounded boundedNativeAssignmentTruthPrependBody :=
  .and (boundedAssignmentPrependWitness_membershipBounded.subst _) (.rel _ _)

@[simp] private theorem boundedNativeAssignmentTruthPrependBody_eval (e : Fin 14 → V) :
    V ⊧/e boundedNativeAssignmentTruthPrependBody ↔
      (e 3 = succ (e 11) ∧ e 0 = assignmentPrepend (e 5) (e 11) (e 1) (e 13)) ∧
        e 0 ∈ e 2 := by
  simp only [boundedNativeAssignmentTruthPrependBody, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, Semiformula.eval_substs,
    eval_boundedAssignmentPrependWitness_iff, Semiformula.eval_rel₂, Semiterm.val_bvar,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    rel_mem_iff]
  rfl

def boundedNativeAssignmentTruthUnaryClause (exs : Bool) : Semisentence ℒₛₑₜ 9 :=
  membershipBex #2 (membershipBex #3 (membershipBex #6
    (boundedTaggedKPairGraph (if exs then 7 else 6) #10 #2 ⋏
      (boundedInsertGraph #1 #9 #9 ⋏
        (boundedNativeAssignmentTruthLookup.subst ![#8, #4, #1, #2, #0] ⋏
          (if exs then membershipBex #3 (membershipBex #7 boundedNativeAssignmentTruthPrependBody)
            else membershipBall #3 (membershipBex #7 boundedNativeAssignmentTruthPrependBody)))))))

private theorem boundedNativeAssignmentTruthUnaryClause_bounded (exs : Bool) :
    IsMembershipBounded (boundedNativeAssignmentTruthUnaryClause exs) := by
  unfold boundedNativeAssignmentTruthUnaryClause
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  apply IsMembershipBounded.bex
  refine .and (boundedTaggedKPairGraph_membershipBounded _ _ _) ?_
  refine .and (boundedInsertGraph_membershipBounded _ _ _) ?_
  refine .and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _) ?_
  cases exs
  · exact .ball #3 (.bex #7 boundedNativeAssignmentTruthPrependBody_bounded)
  · exact .bex #3 (.bex #7 boundedNativeAssignmentTruthPrependBody_bounded)

@[simp] private theorem boundedNativeAssignmentTruthUnaryClause_eval (exs : Bool) (e : Fin 9 → V) :
    V ⊧/e (boundedNativeAssignmentTruthUnaryClause exs) ↔
      ∃ a ∈ e 2, ∃ N ∈ e 2, ∃ S ∈ e 4,
        e 7 = (if exs then internalSetExs a else internalSetAll a) ∧
          N = succ (e 6) ∧ NativeAssignmentTruthLookup (e 5) (e 1) N a S ∧
          (if exs then ∃ x ∈ e 0, ∃ w ∈ e 3, w = assignmentPrepend (e 0) (e 6) x (e 8) ∧ w ∈ S
            else ∀ x ∈ e 0, ∃ w ∈ e 3, w = assignmentPrepend (e 0) (e 6) x (e 8) ∧ w ∈ S) := by
  cases exs <;>
    simp [boundedNativeAssignmentTruthUnaryClause, eval_boundedTaggedKPairGraph_iff,
      eval_boundedInsertGraph_iff, Semiformula.eval_substs, closedSetTermIndex, SetTheory.succ,
      internalSetAll, internalSetExs]

def boundedNativeAssignmentTruthClause : Semisentence ℒₛₑₜ 9 :=
  boundedNativeAssignmentTruthAtomClause false ⋎ boundedNativeAssignmentTruthAtomClause true ⋎
    boundedInternalSetVerumGraph #7 ⋎
    (boundedInternalSetFalsumGraph #7 ⋏ ⊥) ⋎
    boundedNativeAssignmentTruthBinaryClause false ⋎ boundedNativeAssignmentTruthBinaryClause true ⋎
    boundedNativeAssignmentTruthUnaryClause false ⋎ boundedNativeAssignmentTruthUnaryClause true

private theorem boundedNativeAssignmentTruthClause_bounded : IsMembershipBounded
  boundedNativeAssignmentTruthClause :=
  .or (boundedNativeAssignmentTruthAtomClause_bounded false) (.or
    (boundedNativeAssignmentTruthAtomClause_bounded true)
    (.or (boundedInternalSetVerumGraph_membershipBounded _)
      (.or (.and (boundedInternalSetFalsumGraph_membershipBounded _) .falsum)
        (.or (boundedNativeAssignmentTruthBinaryClause_bounded false) (.or
          (boundedNativeAssignmentTruthBinaryClause_bounded true)
          (.or (boundedNativeAssignmentTruthUnaryClause_bounded false)
            (boundedNativeAssignmentTruthUnaryClause_bounded true)))))))

@[simp] private theorem boundedNativeAssignmentTruthClause_eval (e : Fin 9 → V) :
    V ⊧/e boundedNativeAssignmentTruthClause ↔
      NativeAssignmentTruthClause (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) := by
  simp [boundedNativeAssignmentTruthClause, NativeAssignmentTruthClause,
    eval_boundedInternalSetVerumGraph_iff, eval_boundedInternalSetFalsumGraph_iff]

/-- Coverage environment A,U,T,n,p. -/
def boundedNativeAssignmentTruthPoolCoverage : Semisentence ℒₛₑₜ 5 :=
  membershipBall #1 (membershipBall #2
    (((boundedTaggedKPairGraph 6 #6 #1 ⋎ boundedTaggedKPairGraph 7 #6 #1) ⋏
      boundedInsertGraph #0 #5 #5) 🡒
        membershipBall #4 (boundedFunctionGraph #0 #6 #3 🡒
          membershipBall #3 (membershipBex #6
            (boundedAssignmentPrependWitness.subst ![#0, #5, #8, #1, #2, #3])))))

private theorem boundedNativeAssignmentTruthPoolCoverage_bounded : IsMembershipBounded
  boundedNativeAssignmentTruthPoolCoverage :=
  .ball #1 (.ball #2
    ((IsMembershipBounded.and (.or (boundedTaggedKPairGraph_membershipBounded _ _ _)
      (boundedTaggedKPairGraph_membershipBounded _ _ _))
      (boundedInsertGraph_membershipBounded _ _ _)).imp
        (.ball #4 ((boundedFunctionGraph_membershipBounded _ _ _).imp
          (.ball #3 (.bex #6 (boundedAssignmentPrependWitness_membershipBounded.subst _)))))))

@[simp] private theorem boundedNativeAssignmentTruthPoolCoverage_eval (e : Fin 5 → V) :
    V ⊧/e boundedNativeAssignmentTruthPoolCoverage ↔
      NativeAssignmentTruthPoolCoverage (e 0) (e 1) (e 2) (e 3) (e 4) := by
  have hRaw : V ⊧/e boundedNativeAssignmentTruthPoolCoverage ↔
      ∀ a ∈ e 1, ∀ N ∈ e 1,
        ((e 4 = internalSetAll a ∨ e 4 = internalSetExs a) ∧ N = succ (e 3)) →
          ∀ v ∈ e 2, v ∈ (e 0) ^ (e 3) →
            ∀ x ∈ e 0, ∃ w ∈ e 2,
              N = succ (e 3) ∧ w = assignmentPrepend (e 0) (e 3) x v := by
    simp [boundedNativeAssignmentTruthPoolCoverage, eval_boundedTaggedKPairGraph_iff,
      eval_boundedInsertGraph_iff, eval_boundedFunctionGraph_iff,
      Semiformula.eval_substs, closedSetTermIndex, SetTheory.succ, internalSetAll, internalSetExs]
  rw [hRaw]
  constructor
  · intro h a ha N hN hAnte v hv hFn x hx
    obtain ⟨w, hw, _heq, rfl⟩ := h a ha N hN hAnte v hv hFn x hx
    exact hw
  · intro h a ha N hN hAnte v hv hFn x hx
    exact ⟨assignmentPrepend (e 0) (e 3) x v, h a ha N hN hAnte v hv hFn x hx, hAnte.2, rfl⟩

/-- Row environment A,C,U,T,W,H,n,p,S. -/
def boundedNativeAssignmentTruthFamilyRow : Semisentence ℒₛₑₜ 9 :=
  membershipBall #8 (.rel Language.Set.Rel.mem ![#0, #4]) ⋏
    (membershipBall #3
      (.rel Language.Set.Rel.mem ![#0, #9] 🡘
        (boundedFunctionGraph #0 #7 #1 ⋏
          boundedNativeAssignmentTruthClause.subst ![#1, #2, #3, #4, #5, #6, #7, #8, #0])) ⋏
      boundedNativeAssignmentTruthPoolCoverage.subst ![#0, #2, #3, #6, #7])

private theorem boundedNativeAssignmentTruthFamilyRow_bounded : IsMembershipBounded
  boundedNativeAssignmentTruthFamilyRow :=
  .and (.ball #8 (.rel _ _))
    (.and (.ball #3 ((IsMembershipBounded.rel _ _).iff (.and
      (boundedFunctionGraph_membershipBounded _ _ _)
      (boundedNativeAssignmentTruthClause_bounded.subst _))))
        (boundedNativeAssignmentTruthPoolCoverage_bounded.subst _))

@[simp] private theorem boundedNativeAssignmentTruthFamilyRow_eval (e : Fin 9 → V) :
    V ⊧/e boundedNativeAssignmentTruthFamilyRow ↔
      e 8 ⊆ e 3 ∧
        (∀ v ∈ e 3, v ∈ e 8 ↔ v ∈ (e 0) ^ (e 6) ∧
          NativeAssignmentTruthClause (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) v) ∧
        NativeAssignmentTruthPoolCoverage (e 0) (e 2) (e 3) (e 6) (e 7) := by
  simp [boundedNativeAssignmentTruthFamilyRow, eval_boundedFunctionGraph_iff,
    Semiformula.eval_substs, closedSetTermIndex, subset_def]
  rfl

/-- Fixed seven-argument literal checker, in the order A,C,U,T,W,H,Z. -/
def boundedNativeAssignmentTruthFamilyCertificate : Semisentence ℒₛₑₜ 7 :=
  boundedNumeralGraph 0 #6 ⋏
    (boundedInternalSetFormulaCertificate.subst ![#6, #1, #2] ⋏
      (boundedFunctionGraph #5 #1 #4 ⋏
        membershipBall #2 (membershipBall #3 (membershipBall #6
          (boundedNativeAssignmentTruthLookup.subst ![#8, #4, #2, #1, #0] 🡒
            boundedNativeAssignmentTruthFamilyRow.subst ![#3, #4, #5, #6, #7, #8, #2, #1, #0])))))

theorem boundedNativeAssignmentTruthFamilyCertificate_membershipBounded :
    IsMembershipBounded boundedNativeAssignmentTruthFamilyCertificate :=
  .and (boundedNumeralGraph_membershipBounded _ _)
    (.and (boundedInternalSetFormulaCertificate_membershipBounded.subst _)
      (.and (boundedFunctionGraph_membershipBounded _ _ _)
        (.ball #2 (.ball #3 (.ball #6
          ((boundedNativeAssignmentTruthLookup_membershipBounded.subst _).imp
            (boundedNativeAssignmentTruthFamilyRow_bounded.subst _)))))))

/-- Exact all-raw semantics uses only ambient Z. In particular, T is not
assumed to equal the full native finite-assignment carrier. -/
@[simp] theorem eval_boundedNativeAssignmentTruthFamilyCertificate_iff (e : Fin 7 → V) :
    V ⊧/e boundedNativeAssignmentTruthFamilyCertificate ↔
      IsNativeAssignmentTruthFamilyCertificate
        (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) := by
  simp [boundedNativeAssignmentTruthFamilyCertificate, IsNativeAssignmentTruthFamilyCertificate,
    eval_boundedNumeralGraph_iff, eval_boundedFunctionGraph_iff,
    Semiformula.eval_substs, closedSetTermIndex, zero_def]

end
end FFL.FirstOrder.SetTheory

/-! ### NativeAssignmentTruthCertificateCorrectness -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem supported_clause {C U n p : V}
    (hC : IsSupportedInternalSetFormulaCertificate (∅ : V) C U)
    (hp : (⟨n, p⟩ₖ : V) ∈ C) : internalSetFormulaClauseWithSupport ∅ C n p U := by
  obtain ⟨m, _hm, q, _hq, he, h⟩ := hC _ hp
  obtain ⟨rfl, rfl⟩ := kpair_iff.mp he
  exact h

private theorem lookup_exists {C W H n p : V} (hH : H ∈ W ^ C)
    (hp : (⟨n, p⟩ₖ : V) ∈ C) :
    ∃ S ∈ W, NativeAssignmentTruthLookup H C n p S := by
  obtain ⟨S, hS, hRow⟩ := exists_of_mem_function hH _ hp
  exact ⟨S, hS, hp, hRow⟩

private theorem atomRead_iff (negative : Bool) {A n v r t u : V}
    (hv : IsInternalAssignment A n v)
    (ht : IsInternalSetTerm (∅ : V) n t) (hu : IsInternalSetTerm (∅ : V) n u) :
    NativeAssignmentTruthAtomRead negative r t u v A n ↔
      (if negative then ¬InternalSetAtomicTruth ∅ v r t u
        else InternalSetAtomicTruth ∅ v r t u) := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, _⟩
  · rcases hu.2 with ⟨j, hj, rfl⟩ | ⟨x, hx, _⟩
    · constructor
      · rintro ⟨k, _hk, l, _hl, x, _hx, y, _hy, ht, hu, hkx, hly, hTruth⟩
        have hik : i = k := internalSetBvar_inj.mp ht
        have hjl : j = l := internalSetBvar_inj.mp hu
        subst k
        subst l
        simpa only [InternalSetAtomicTruth, internalSetTermValue_bvar,
          value_eq_of_kpair_mem hv.2 hkx, value_eq_of_kpair_mem hv.2 hly] using hTruth
      · intro hTruth
        obtain ⟨x, hx, hix⟩ := exists_of_mem_function hv.2 i hi
        obtain ⟨y, hy, hjy⟩ := exists_of_mem_function hv.2 j hj
        refine ⟨i, hi, j, hj, x, hx, y, hy, rfl, rfl, hix, hjy, ?_⟩
        simpa only [InternalSetAtomicTruth, internalSetTermValue_bvar,
          value_eq_of_kpair_mem hv.2 hix, value_eq_of_kpair_mem hv.2 hjy] using hTruth
    · exact (not_mem_empty hx).elim
  · exact (not_mem_empty hx).elim

private theorem clause_rel (A C U T W H n v r t u : V) :
    NativeAssignmentTruthClause A C U T W H n (internalSetRel r t u) v ↔
      r ∈ U ∧ t ∈ U ∧ u ∈ U ∧ NativeAssignmentTruthAtomRead false r t u v A n := by
  simp [NativeAssignmentTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem clause_nrel (A C U T W H n v r t u : V) :
    NativeAssignmentTruthClause A C U T W H n (internalSetNRel r t u) v ↔
      r ∈ U ∧ t ∈ U ∧ u ∈ U ∧ NativeAssignmentTruthAtomRead true r t u v A n := by
  simp [NativeAssignmentTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem clause_verum (A C U T W H n v : V) :
    NativeAssignmentTruthClause A C U T W H n internalSetVerum v := by
  exact Or.inr (Or.inr (Or.inl rfl))

private theorem clause_falsum (A C U T W H n v : V) :
    ¬NativeAssignmentTruthClause A C U T W H n internalSetFalsum v := by
  simp [NativeAssignmentTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem clause_and (A C U T W H n v a b : V) :
    NativeAssignmentTruthClause A C U T W H n (internalSetAnd a b) v ↔
      a ∈ U ∧ b ∈ U ∧ ∃ S ∈ W, ∃ Q ∈ W,
        NativeAssignmentTruthLookup H C n a S ∧ NativeAssignmentTruthLookup H C n b Q ∧
          v ∈ S ∧ v ∈ Q := by
  simp [NativeAssignmentTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem clause_or (A C U T W H n v a b : V) :
    NativeAssignmentTruthClause A C U T W H n (internalSetOr a b) v ↔
      a ∈ U ∧ b ∈ U ∧ ∃ S ∈ W, ∃ Q ∈ W,
        NativeAssignmentTruthLookup H C n a S ∧ NativeAssignmentTruthLookup H C n b Q ∧
          (v ∈ S ∨ v ∈ Q) := by
  simp [NativeAssignmentTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem clause_all (A C U T W H n v a : V) :
    NativeAssignmentTruthClause A C U T W H n (internalSetAll a) v ↔
      a ∈ U ∧ succ n ∈ U ∧ ∃ S ∈ W,
        NativeAssignmentTruthLookup H C (succ n) a S ∧
          ∀ x ∈ A, ∃ w ∈ T, w = assignmentPrepend A n x v ∧ w ∈ S := by
  simp [NativeAssignmentTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem clause_exs (A C U T W H n v a : V) :
    NativeAssignmentTruthClause A C U T W H n (internalSetExs a) v ↔
      a ∈ U ∧ succ n ∈ U ∧ ∃ S ∈ W,
        NativeAssignmentTruthLookup H C (succ n) a S ∧
          ∃ x ∈ A, ∃ w ∈ T, w = assignmentPrepend A n x v ∧ w ∈ S := by
  simp [NativeAssignmentTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]



private theorem clause_eval {A C U T W H n p v : V}
    (hGrammar : IsSupportedInternalSetFormulaCertificate (∅ : V) C U)
    (hParse : internalSetFormulaClauseWithSupport ∅ C n p U) (hH : H ∈ W ^ C)
    (hv : IsInternalAssignment A n v) (hvT : v ∈ T)
    (hCoverage : NativeAssignmentTruthPoolCoverage A U T n p)
    (hChildren : ∀ q : V, rank q ∈ rank p → ∀ m S : V,
      NativeAssignmentTruthLookup H C m q S → ∀ w ∈ T, IsInternalAssignment A m w →
        (w ∈ S ↔ InternalSetEval A ∅ ∅ w q)) :
    NativeAssignmentTruthClause A C U T W H n p v ↔ InternalSetEval A ∅ ∅ v p := by
  rcases hParse.2 with h | h | h | h | h | h | h | h
  · obtain ⟨r, hrU, t, htU, u, huU, _hTwo, hr, rfl, ht, hu⟩ := h
    rw [clause_rel]
    simp only [hrU, htU, huU, true_and]
    exact (atomRead_iff false hv ht hu).trans (internalSetEval_rel hv hr ht hu).symm
  · obtain ⟨r, hrU, t, htU, u, huU, _hTwo, hr, rfl, ht, hu⟩ := h
    rw [clause_nrel]
    simp only [hrU, htU, huU, true_and]
    exact (atomRead_iff true hv ht hu).trans (internalSetEval_nrel hv hr ht hu).symm
  · subst p
    exact ⟨fun _ ↦ internalSetEval_verum hv, fun _ ↦ clause_verum _ _ _ _ _ _ _ _⟩
  · subst p
    exact iff_of_false (clause_falsum _ _ _ _ _ _ _ _) (internalSetEval_falsum _ _ _ _)
  · obtain ⟨a, haU, b, hbU, rfl, haC, hbC⟩ := h
    have ha := hGrammar.forget.formula haC
    have hb := hGrammar.forget.formula hbC
    rw [clause_and, internalSetEval_and hv ha hb]
    constructor
    · rintro ⟨_haU, _hbU, S, _hSW, Q, _hQW, hS, hQ, hSv, hQv⟩
      exact ⟨(hChildren a (rank_lt_internalSetAnd_left a b) n S hS v hvT hv).mp hSv,
        (hChildren b (rank_lt_internalSetAnd_right a b) n Q hQ v hvT hv).mp hQv⟩
    · rintro ⟨haTruth, hbTruth⟩
      obtain ⟨S, hSW, hS⟩ := lookup_exists hH haC
      obtain ⟨Q, hQW, hQ⟩ := lookup_exists hH hbC
      exact ⟨haU, hbU, S, hSW, Q, hQW, hS, hQ,
        (hChildren a (rank_lt_internalSetAnd_left a b) n S hS v hvT hv).mpr haTruth,
        (hChildren b (rank_lt_internalSetAnd_right a b) n Q hQ v hvT hv).mpr hbTruth⟩
  · obtain ⟨a, haU, b, hbU, rfl, haC, hbC⟩ := h
    have ha := hGrammar.forget.formula haC
    have hb := hGrammar.forget.formula hbC
    rw [clause_or, internalSetEval_or hv ha hb]
    constructor
    · rintro ⟨_haU, _hbU, S, _hSW, Q, _hQW, hS, hQ, hSv | hQv⟩
      · exact Or.inl ((hChildren a (rank_lt_internalSetOr_left a b) n S hS v hvT hv).mp hSv)
      · exact Or.inr ((hChildren b (rank_lt_internalSetOr_right a b) n Q hQ v hvT hv).mp hQv)
    · intro hTruth
      obtain ⟨S, hSW, hS⟩ := lookup_exists hH haC
      obtain ⟨Q, hQW, hQ⟩ := lookup_exists hH hbC
      refine ⟨haU, hbU, S, hSW, Q, hQW, hS, hQ, ?_⟩
      exact hTruth.elim
        (fun haTruth ↦
          Or.inl ((hChildren a (rank_lt_internalSetOr_left a b) n S hS v hvT hv).mpr haTruth))
        (fun hbTruth ↦
          Or.inr ((hChildren b (rank_lt_internalSetOr_right a b) n Q hQ v hvT hv).mpr hbTruth))
  · obtain ⟨a, haU, hNU, rfl, haC⟩ := h
    have ha := hGrammar.forget.formula haC
    rw [clause_all, internalSetEval_all hv ha]
    constructor
    · rintro ⟨_haU, _hNU, S, _hSW, hS, hAll⟩
      intro x hx
      obtain ⟨w, hwT, rfl, hwS⟩ := hAll x hx
      exact (hChildren a (rank_lt_internalSetAll a) (succ n) S hS _ hwT (hv.prepend hx)).mp hwS
    · intro hAll
      obtain ⟨S, hSW, hS⟩ := lookup_exists hH haC
      refine ⟨haU, hNU, S, hSW, hS, ?_⟩
      intro x hx
      have hwT := hCoverage a haU (succ n) hNU ⟨Or.inl rfl, rfl⟩ v hvT hv.2 x hx
      exact ⟨assignmentPrepend A n x v, hwT, rfl,
        (hChildren a (rank_lt_internalSetAll a) (succ n) S hS _ hwT (hv.prepend hx)).mpr (hAll x
          hx)⟩
  · obtain ⟨a, haU, hNU, rfl, haC⟩ := h
    have ha := hGrammar.forget.formula haC
    rw [clause_exs, internalSetEval_exs hv ha]
    constructor
    · rintro ⟨_haU, _hNU, S, _hSW, hS, x, hx, w, hwT, rfl, hwS⟩
      exact ⟨x, hx,
        (hChildren a (rank_lt_internalSetExs a) (succ n) S hS _ hwT (hv.prepend hx)).mp hwS⟩
    · rintro ⟨x, hx, hTruth⟩
      obtain ⟨S, hSW, hS⟩ := lookup_exists hH haC
      have hwT := hCoverage a haU (succ n) hNU ⟨Or.inr rfl, rfl⟩ v hvT hv.2 x hx
      exact ⟨haU, hNU, S, hSW, hS, x, hx, assignmentPrepend A n x v, hwT, rfl,
        (hChildren a (rank_lt_internalSetExs a) (succ n) S hS _ hwT (hv.prepend hx)).mpr hTruth⟩

/-- Native rank induction makes the bounded local row equations sound
for an arbitrary assignment pool. No HF or external finiteness assumption
on a purported certificate, and no local-model axioms, are needed. -/
theorem IsNativeAssignmentTruthFamilyCertificate.correct
    {A C U T W H Z n p S : V}
    (hCert : IsNativeAssignmentTruthFamilyCertificate A C U T W H Z)
    (hKey : (⟨n, p⟩ₖ : V) ∈ C) (hRow : (⟨(⟨n, p⟩ₖ : V), S⟩ₖ : V) ∈ H) :
    S = nativeAssignmentTruthSlice A n p ∩ T := by
  obtain ⟨rfl, hGrammar, hH, hRows⟩ := hCert
  have hAll : ∀ p : V, True → ∀ n S : V, NativeAssignmentTruthLookup H C n p S →
      ∀ v ∈ T, v ∈ S ↔ IsInternalAssignment A n v ∧ InternalSetEval A ∅ ∅ v p := by
    have hDef : ℒₛₑₜ-predicate[V] (fun p ↦ ∀ n S : V,
        NativeAssignmentTruthLookup H C n p S →
          ∀ v ∈ T, v ∈ S ↔ IsInternalAssignment A n v ∧ InternalSetEval A ∅ ∅ v p) := by
      have hTruth : Language.Definable ℒₛₑₜ (fun e : Fin 4 → V ↦
        InternalSetEval A ∅ ∅ (e 0) (e 3)) :=
        Language.DefinableRel₅.comp (P := InternalSetEval)
          (Language.DefinableFunction.const A)
          (Language.DefinableFunction.const (∅ : V))
          (Language.DefinableFunction.const (∅ : V))
          (Language.DefinableFunction.projection 0)
          (Language.DefinableFunction.projection 3)
      unfold NativeAssignmentTruthLookup
      zdef
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable
      rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ ∀ n S : V, NativeAssignmentTruthLookup H C n p S →
        ∀ v ∈ T, v ∈ S ↔ IsInternalAssignment A n v ∧ InternalSetEval A ∅ ∅ v p) hDef
    intro p _ ih n S hLookup v hvT
    obtain ⟨hnU, hpU⟩ := hGrammar.root_bounds hLookup.1
    have hSW := (mem_of_mem_functions hH hLookup.2).2
    have hR := hRows n hnU p hpU S hSW hLookup
    have hParse := supported_clause hGrammar hLookup.1
    have hChildren : ∀ q : V, rank q ∈ rank p → ∀ m Q : V,
        NativeAssignmentTruthLookup H C m q Q → ∀ w ∈ T, IsInternalAssignment A m w →
          (w ∈ Q ↔ InternalSetEval A ∅ ∅ w q) := by
      intro q hq m Q hLookupQ w hwT hw
      exact (ih q trivial hq m Q hLookupQ w hwT).trans
        (by simp only [hw, true_and])
    rw [hR.2.1 v hvT]
    constructor
    · rintro ⟨hvFun, hClause⟩
      have hv : IsInternalAssignment A n v := ⟨hParse.1, hvFun⟩
      exact ⟨hv, (clause_eval hGrammar hParse hH hv hvT hR.2.2 hChildren).mp hClause⟩
    · rintro ⟨hv, hTruth⟩
      exact ⟨hv.2, (clause_eval hGrammar hParse hH hv hvT hR.2.2 hChildren).mpr hTruth⟩
  obtain ⟨hnU, hpU⟩ := hGrammar.root_bounds hKey
  have hSW := (mem_of_mem_functions hH hRow).2
  have hR := hRows n hnU p hpU S hSW ⟨hKey, hRow⟩
  apply mem_ext
  intro v
  rw [mem_inter_iff, mem_nativeAssignmentTruthSlice]
  constructor
  · intro hv
    have hvT := hR.1 v hv
    exact ⟨(hAll p trivial n S ⟨hKey, hRow⟩ v hvT).mp hv, hvT⟩
  · rintro ⟨hTruth, hvT⟩
    exact (hAll p trivial n S ⟨hKey, hRow⟩ v hvT).mpr hTruth


/-- Two truth-family certificates for the same structure, key set and
assignment pool have the same graph. Supports and range bounds need not
be equal, and the pool may be empty. -/
theorem IsNativeAssignmentTruthFamilyCertificate.unique
    {A C T U W H Z U' W' H' Z' : V}
    (hCert : IsNativeAssignmentTruthFamilyCertificate A C U T W H Z)
    (hOther : IsNativeAssignmentTruthFamilyCertificate A C U' T W' H' Z') :
    H = H' := by
  have hSubset : ∀ {U W H Z U' W' H' Z' : V},
      IsNativeAssignmentTruthFamilyCertificate A C U T W H Z →
      IsNativeAssignmentTruthFamilyCertificate A C U' T W' H' Z' → H ⊆ H' := by
    intro U W H Z U' W' H' Z' hFirst hSecond z hz
    obtain ⟨c, hc, S, _hS, rfl⟩ :=
      mem_prod_iff.mp (subset_prod_of_mem_function hFirst.2.2.1 z hz)
    obtain ⟨n, _hn, p, _hp, rfl, _hClause⟩ := hFirst.2.1 c hc
    obtain ⟨Q, _hQW, hQ⟩ := lookup_exists hSecond.2.2.1 hc
    have heq : S = Q :=
      (hFirst.correct hc hz).trans (hSecond.correct hc hQ.2).symm
    exact heq.symm ▸ hQ.2
  exact subset_antisymm (hSubset hCert hOther) (hSubset hOther hCert)

/-- The actual native truth family on a supported parsing certificate
satisfies all bounded checking conditions with the full assignment pool.
The independent prepend-coverage condition follows from assignment
validity, not from truth of the quantified child. -/
theorem nativeAssignmentTruthFamily_satisfies_certificate {A C U : V}
    (hGrammar : IsSupportedInternalSetFormulaCertificate (∅ : V) C U) :
    IsNativeAssignmentTruthFamilyCertificate A C U (internalFiniteAssignments A)
      (range (nativeAssignmentTruthFamily A C)) (nativeAssignmentTruthFamily A C) ∅ := by
  let H := nativeAssignmentTruthFamily A C
  have hH : H ∈ range H ^ C := by
    simpa only [H, domain_nativeAssignmentTruthFamily] using IsFunction.mem_function H
  have hCoverage (n p : V) (hn : n ∈ (ω : V)) :
      NativeAssignmentTruthPoolCoverage A U (internalFiniteAssignments A) n p := by
    intro a _ha N _hN _hQuant v _hvT hvFun x hx
    exact (IsInternalAssignment.prepend (show IsInternalAssignment A n v from ⟨hn,
      hvFun⟩) hx).mem_internalFiniteAssignments
  have hChildren (p : V) : ∀ q : V, rank q ∈ rank p → ∀ m S : V,
      NativeAssignmentTruthLookup H C m q S → ∀ w ∈ internalFiniteAssignments A,
        IsInternalAssignment A m w → (w ∈ S ↔ InternalSetEval A ∅ ∅ w q) := by
    intro q _hq m S hLookup w _hwT hw
    have hS : S = nativeAssignmentTruthSlice A m q := by
      have hRow := (kpair_mem_nativeAssignmentTruthFamily.mp hLookup.2).2
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hRow
    rw [hS, mem_nativeAssignmentTruthSlice]
    simp only [hw, true_and]
  refine ⟨rfl, hGrammar, hH, ?_⟩
  intro n _hnU p _hpU S _hSW hLookup
  have hS : S = nativeAssignmentTruthSlice A n p := by
    have hRow := (kpair_mem_nativeAssignmentTruthFamily.mp hLookup.2).2
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hRow
  subst S
  have hParse := supported_clause hGrammar hLookup.1
  refine ⟨nativeAssignmentTruthSlice_subset A n p, ?_, hCoverage n p hParse.1⟩
  intro v hvT
  rw [mem_nativeAssignmentTruthSlice]
  constructor
  · rintro ⟨hv, hTruth⟩
    exact ⟨hv.2, (clause_eval hGrammar hParse hH hv hvT
      (hCoverage n p hParse.1) (hChildren p)).mpr hTruth⟩
  · rintro ⟨hvFun, hClause⟩
    have hv : IsInternalAssignment A n v := ⟨hParse.1, hvFun⟩
    exact ⟨hv, (clause_eval hGrammar hParse hH hv hvT
      (hCoverage n p hParse.1) (hChildren p)).mp hClause⟩

/-- With the actual full assignment pool the unique certified graph is
the actual native truth family. This does not require a finite support
or an externally well-founded ambient model. -/
theorem IsNativeAssignmentTruthFamilyCertificate.eq_actualFamily_of_full_pool
    {A C U W H Z : V}
    (hCert : IsNativeAssignmentTruthFamilyCertificate A C U (internalFiniteAssignments A) W H Z) :
    H = nativeAssignmentTruthFamily A C := by
  have hGrammar : IsSupportedInternalSetFormulaCertificate (∅ : V) C U := by
    simpa only [hCert.1] using hCert.2.1
  exact hCert.unique (nativeAssignmentTruthFamily_satisfies_certificate hGrammar)

end
end FFL.FirstOrder.SetTheory

/-! ### NativeAssignmentTruthVerification -/

namespace FFL.FirstOrder.SetTheory
section
universe v
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The actual range of a supported finite truth-family graph has a
six-successor bound. This names the slice-value bound separately from
the graph itself and needs no operation closure of a later carrier. -/
theorem nativeAssignmentTruthFamily_range_mem_constructibleHierarchy_advance_six
    {α C U : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hCert : IsSupportedInternalSetFormulaCertificate (∅ : V) C U) :
    range (nativeAssignmentTruthFamily (constructibleHierarchy α) C) ∈
      constructibleHierarchy (constructibleStageAdvance α 6) := by
  have hFinite : IsFinite (range (nativeAssignmentTruthFamily (constructibleHierarchy α) C)) :=
    (nativeAssignmentTruthFamily.isFunction _ _).range_isFinite
      (by simpa only [domain_nativeAssignmentTruthFamily] using
        isFinite_of_mem_cumulativeHierarchy_omega hC)
  apply hFinite.mem_constructibleHierarchy_succ_of_subset
    (constructibleStageAdvance_isOrdinal hα 5)
  intro S hS
  obtain ⟨c, hRow⟩ := mem_range_iff.mp hS
  have hKey := (kpair_mem_nativeAssignmentTruthFamily.mp hRow).1
  obtain ⟨n, _hn, p, _hp, rfl, _hclause⟩ := hCert c hKey
  have hEq : S = nativeAssignmentTruthSlice (constructibleHierarchy α) n p := by
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
      (kpair_mem_nativeAssignmentTruthFamily.mp hRow).2
  rw [hEq]
  exact nativeAssignmentTruthSlice_mem_constructibleHierarchy_advance_five hα hω
    (hCert.forget.formula hKey)

/-- The bounded root matrix names H,W,T,U,C,Z before the original
parameters A, n, p, v. Its root slice is bounded by W rather than being
another unrestricted witness. -/
def boundedNativeAssignmentTruthRoot : Semisentence ℒₛₑₜ 10 :=
  boundedNativeAssignmentTruthFamilyCertificate.subst ![#6, #4, #3, #2, #1, #0, #5] ⋏
    membershipBex #1
      (boundedNativeAssignmentTruthLookup.subst ![#1, #5, #8, #9, #0] ⋏
        .rel Language.Set.Rel.mem ![#10, #0])

theorem boundedNativeAssignmentTruthRoot_membershipBounded :
    IsMembershipBounded boundedNativeAssignmentTruthRoot :=
  .and (boundedNativeAssignmentTruthFamilyCertificate_membershipBounded.subst _)
    (.bex #1 (.and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _) (.rel _ _)))

theorem eval_boundedNativeAssignmentTruthRoot_iff (e : Fin 10 → V) :
    V ⊧/e boundedNativeAssignmentTruthRoot ↔
      IsNativeAssignmentTruthFamilyCertificate
        (e 6) (e 4) (e 3) (e 2) (e 1) (e 0) (e 5) ∧
      ∃ S ∈ e 1, NativeAssignmentTruthLookup (e 0) (e 4) (e 7) (e 8) S ∧ e 9 ∈ S := by
  have hCert : V ⊧/e
      (boundedNativeAssignmentTruthFamilyCertificate.subst ![#6, #4, #3, #2, #1, #0, #5]) ↔
      IsNativeAssignmentTruthFamilyCertificate
        (e 6) (e 4) (e 3) (e 2) (e 1) (e 0) (e 5) := by
    rw [Semiformula.eval_substs]
    exact eval_boundedNativeAssignmentTruthFamilyCertificate_iff _
  have hLookup (S : V) : V ⊧/(S :> e)
      (boundedNativeAssignmentTruthLookup.subst ![#1, #5, #8, #9, #0]) ↔
      NativeAssignmentTruthLookup (e 0) (e 4) (e 7) (e 8) S := by
    rw [Semiformula.eval_substs]
    exact eval_boundedNativeAssignmentTruthLookup_iff _
  simp only [boundedNativeAssignmentTruthRoot, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, hCert, eval_membershipBex, hLookup,
    Semiformula.eval_rel₂, Semiterm.val_bvar]
  rfl

/-- A fixed existential certificate formula for truth at any native
finite context. The six leading witnesses are Z, C, U, T, W, H, in that order.
No whole satisfaction relation occurs among the checking predicates. -/
def nativeAssignmentTruthVerificationFormula : Semisentence ℒₛₑₜ 4 :=
  ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ boundedNativeAssignmentTruthRoot

theorem nativeAssignmentTruthVerificationFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 nativeAssignmentTruthVerificationFormula :=
  (IsLevyFormula.of_bounded 𝚷
    boundedNativeAssignmentTruthRoot_membershipBounded).sigma.exs.exs.exs.exs.exs

/-- Unrestricted ambient witnesses certify precisely the unchanged
native truth relation at a valid assignment. A purported pool need not
be the full carrier: exact certificate soundness handles arbitrary pools. -/
theorem eval_nativeAssignmentTruthVerificationFormula_iff (e : Fin 4 → V) :
    V ⊧/e nativeAssignmentTruthVerificationFormula ↔
      IsInternalAssignment (e 0) (e 1) (e 3) ∧
        InternalSetEval (e 0) ∅ ∅ (e 3) (e 2) := by
  simp only [nativeAssignmentTruthVerificationFormula, Semiformula.eval_ex]
  constructor
  · rintro ⟨Z, C, U, T, W, H, hBody⟩
    obtain ⟨hCert, S, _hSW, hLookup, hvS⟩ :=
      (eval_boundedNativeAssignmentTruthRoot_iff _).mp hBody
    have hEq := hCert.correct hLookup.1 hLookup.2
    have hSlice := (mem_inter_iff.mp (hEq ▸ hvS)).1
    exact mem_nativeAssignmentTruthSlice.mp hSlice
  · rintro ⟨hv, hTruth⟩
    have hp : IsInternalSetFormula (∅ : V) (e 1) (e 2) := by
      simpa only [hv.domain_eq] using hTruth.formula
    obtain ⟨C, _hC, U, _hU, hWitness⟩ :=
      hp.exists_hf_bounded_certificate_of_free_codes (empty_subset _)
    obtain ⟨hParsing, hKey⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp hWitness
    let H := nativeAssignmentTruthFamily (e 0) C
    let S := nativeAssignmentTruthSlice (e 0) (e 1) (e 2)
    have hRow : (⟨(⟨e 1, e 2⟩ₖ : V), S⟩ₖ : V) ∈ H :=
      kpair_mem_nativeAssignmentTruthFamily.mpr ⟨hKey, by simp [S]⟩
    refine ⟨∅, C, U, internalFiniteAssignments (e 0), range H, H, ?_⟩
    apply (eval_boundedNativeAssignmentTruthRoot_iff _).mpr
    exact ⟨nativeAssignmentTruthFamily_satisfies_certificate hParsing,
      S, mem_range_of_kpair_mem hRow, ⟨hKey, hRow⟩,
      mem_nativeAssignmentTruthSlice.mpr ⟨hv, hTruth⟩⟩

/-- Structural upward soundness in any transitive set. Only the literal
bounded root matrix is transferred; the carrier is not assumed to model
ZF, and no general Sigma-one absoluteness theorem is invoked. -/
theorem evalInSet_nativeAssignmentTruthVerificationFormula_sound {M : V}
    (hTrans : IsTransitive M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim nativeAssignmentTruthVerificationFormula →
      IsInternalAssignment (e 0) (e 1) (e 3) ∧
        InternalSetEval (e 0) ∅ ∅ (e 3) (e 2) := by
  intro h
  simp only [nativeAssignmentTruthVerificationFormula, evalInSet_exs_iff] at h
  obtain ⟨Z, hZM, C, hCM, U, hUM, T, hTM, W, hWM, H, hHM, hBody⟩ := h
  have hEnv : ∀ i, (H :> W :> T :> U :> C :> Z :> e) i ∈ M :=
    Fin.cases hHM (Fin.cases hWM (Fin.cases hTM (Fin.cases hUM
      (Fin.cases hCM (Fin.cases hZM he)))))
  have hActual := (boundedNativeAssignmentTruthRoot_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) _ Empty.elim hEnv
    (fun i ↦ nomatch i)).mp hBody
  apply (eval_nativeAssignmentTruthVerificationFormula_iff e).mp
  simp only [nativeAssignmentTruthVerificationFormula, Semiformula.eval_ex]
  exact ⟨Z, C, U, T, W, H, hActual⟩

private theorem local_verification_of_certificate {M A n p v C U T W H Z S : V}
    (hTrans : IsTransitive M)
    (hCert : IsNativeAssignmentTruthFamilyCertificate A C U T W H Z)
    (hLookup : NativeAssignmentTruthLookup H C n p S) (hSW : S ∈ W) (hvS : v ∈ S)
    (hA : A ∈ M) (hn : n ∈ M) (hp : p ∈ M) (hv : v ∈ M)
    (hZ : Z ∈ M) (hC : C ∈ M) (hU : U ∈ M)
    (hT : T ∈ M) (hW : W ∈ M) (hH : H ∈ M) :
    evalInSet M ![A, n, p, v] Empty.elim nativeAssignmentTruthVerificationFormula := by
  simp only [nativeAssignmentTruthVerificationFormula, evalInSet_exs_iff]
  refine ⟨Z, hZ, C, hC, U, hU, T, hT, W, hW, H, hH, ?_⟩
  have hEnv : ∀ i, (H :> W :> T :> U :> C :> Z :> ![A, n, p, v]) i ∈ M :=
    Fin.cases hH (Fin.cases hW (Fin.cases hT (Fin.cases hU (Fin.cases hC
      (Fin.cases hZ (Fin.cases hA (Fin.cases hn (Fin.cases hp
        (Fin.cases hv (fun i ↦ Fin.elim0 i))))))))))
  apply (boundedNativeAssignmentTruthRoot_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) _ Empty.elim hEnv
    (fun i ↦ nomatch i)).mpr
  exact (eval_boundedNativeAssignmentTruthRoot_iff _).mpr ⟨hCert, S, hSW, hLookup, hvS⟩

/-- The actual eight-stage witness bound gives exact local truth in
any transitive carrier containing that stage as a subset. This is a
concrete witness-availability statement, not model-relative absoluteness. -/
theorem evalInSet_nativeAssignmentTruthVerificationFormula_of_advance_eight_subset
    {α M n p v : V} (hα : IsOrdinal α)
    (hω : (ω : V) ⊆ constructibleHierarchy α) (hTrans : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hnM : n ∈ M) (hpM : p ∈ M) (hvM : v ∈ M) :
    evalInSet M ![constructibleHierarchy α, n, p, v]
      Empty.elim nativeAssignmentTruthVerificationFormula ↔
      IsInternalAssignment (constructibleHierarchy α) n v ∧
        InternalSetEval (constructibleHierarchy α) ∅ ∅ v p := by
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hA := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hHF := subset_trans
    (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
    (hUp (show 0 ≤ 8 by decide))
  constructor
  · exact evalInSet_nativeAssignmentTruthVerificationFormula_sound hTrans _
      (Fin.cases hA (Fin.cases hnM (Fin.cases hpM
        (Fin.cases hvM (fun i ↦ Fin.elim0 i)))))
  · rintro ⟨hv, hTruth⟩
    have hp : IsInternalSetFormula (∅ : V) n p := by
      simpa only [hv.domain_eq] using hTruth.formula
    obtain ⟨C, hCHF, U, hUHF, hWitness, hHM⟩ :=
      hp.exists_nativeAssignmentTruthFamily_mem_advance_eight hα hω
    obtain ⟨hParsing, hKey⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp hWitness
    let H := nativeAssignmentTruthFamily (constructibleHierarchy α) C
    let S := nativeAssignmentTruthSlice (constructibleHierarchy α) n p
    have hRow : (⟨(⟨n, p⟩ₖ : V), S⟩ₖ : V) ∈ H :=
      kpair_mem_nativeAssignmentTruthFamily.mpr ⟨hKey, by simp [S]⟩
    exact local_verification_of_certificate hTrans
      (nativeAssignmentTruthFamily_satisfies_certificate hParsing)
      ⟨hKey, hRow⟩ (mem_range_of_kpair_mem hRow)
      (mem_nativeAssignmentTruthSlice.mpr ⟨hv, hTruth⟩) hA hnM hpM hvM
      (hHF _ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy)
      (hHF _ hCHF) (hHF _ hUHF)
      (hUp (show 4 ≤ 8 by decide) _
        (internalFiniteAssignments_constructibleHierarchy_mem_advance_four hα hω))
      (hUp (show 6 ≤ 8 by decide) _
        (nativeAssignmentTruthFamily_range_mem_constructibleHierarchy_advance_six hα hω hCHF
          hParsing))
      (hBound _ hHM)

/-- Every later nonzero limit stage contains the actual bounded
witnesses for native truth over the earlier L_alpha. -/
theorem evalInSet_nativeAssignmentTruthVerificationFormula_constructibleHierarchy_limit
    {α δ n p v : V} (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ)
    (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hnM : n ∈ constructibleHierarchy δ) (hpM : p ∈ constructibleHierarchy δ)
    (hvM : v ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) ![constructibleHierarchy α, n, p, v]
      Empty.elim nativeAssignmentTruthVerificationFormula ↔
      IsInternalAssignment (constructibleHierarchy α) n v ∧
        InternalSetEval (constructibleHierarchy α) ∅ ∅ v p :=
  evalInSet_nativeAssignmentTruthVerificationFormula_of_advance_eight_subset
    (hδ.1.of_mem hαδ) hω (constructibleHierarchy_isTransitive hδ.1)
    (constructibleHierarchy_subset_of_mem hδ.1 (constructibleStageAdvance_mem_limit hδ hαδ 8))
    hnM hpM hvM

/-- The whole closed-native satisfaction relation on actual assignment
graphs. All finite contexts are implicit in the graph domain; this is
not a single fixed-context slice or the old nested-tuple carrier. -/
noncomputable def nativeClosedAssignmentSatisfaction (A : V) : V :=
  sep (cumulativeHierarchy (ω : V) ×ˢ internalFiniteAssignments A)
    (fun z ↦ InternalSetEval A ∅ ∅ (kpair.π₂ z) (kpair.π₁ z))
    (Language.DefinableRel₅.comp (P := InternalSetEval)
      (Language.DefinableFunction.const A)
      (Language.DefinableFunction.const (∅ : V))
      (Language.DefinableFunction.const (∅ : V))
      (Language.DefinableFunction₁.comp (F := kpair.π₂) (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 0)))

theorem mem_nativeClosedAssignmentSatisfaction_iff {A z : V} :
    z ∈ nativeClosedAssignmentSatisfaction A ↔
      ∃ p v : V, z = ⟨p, v⟩ₖ ∧ InternalSetEval A ∅ ∅ v p := by
  rw [nativeClosedAssignmentSatisfaction, mem_sep_iff]
  constructor
  · rintro ⟨hz, hTruth⟩
    obtain ⟨p, _hp, v, _hv, rfl⟩ := mem_prod_iff.mp hz
    exact ⟨p, v, rfl, by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hTruth⟩
  · rintro ⟨p, v, rfl, hTruth⟩
    exact ⟨kpair_mem_iff.mpr
      ⟨hTruth.formula.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        hTruth.assignment.mem_internalFiniteAssignments⟩,
      by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hTruth⟩

/-- Exact native pair membership needs no separate HF or assignment
guard: unchanged native truth already implies both conditions. -/
theorem kpair_mem_nativeClosedAssignmentSatisfaction_iff {A p v : V} :
    (⟨p, v⟩ₖ : V) ∈ nativeClosedAssignmentSatisfaction A ↔
      InternalSetEval A ∅ ∅ v p := by
  rw [mem_nativeClosedAssignmentSatisfaction_iff]
  constructor
  · rintro ⟨q, w, h, hTruth⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.mp h
    exact hTruth
  · exact fun h ↦ ⟨p, v, rfl, h⟩

/-- One fixed membership formula for the whole graph-based satisfaction
relation. Arguments are z, A; the witnesses are p, v, n, in that order. -/
def nativeClosedAssignmentSatisfactionFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ ∃¹ ∃¹ (boundedKPairGraph #3 #2 #1 ⋏
    nativeAssignmentTruthVerificationFormula.subst ![#4, #0, #2, #1])

theorem nativeClosedAssignmentSatisfactionFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 nativeClosedAssignmentSatisfactionFormula :=
  ((IsLevyFormula.of_bounded 𝚺 (boundedKPairGraph_membershipBounded #3 #2 #1)).of_zero.and
    (nativeAssignmentTruthVerificationFormula_sigmaOne.rew (Rew.subst ![#4, #0, #2,
      #1]))).exs.exs.exs

theorem eval_nativeClosedAssignmentSatisfactionFormula_iff (e : Fin 2 → V) :
    V ⊧/e nativeClosedAssignmentSatisfactionFormula ↔
      e 0 ∈ nativeClosedAssignmentSatisfaction (e 1) := by
  simp only [nativeClosedAssignmentSatisfactionFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedKPairGraph_iff, Semiterm.val_bvar, Semiformula.eval_substs,
    eval_nativeAssignmentTruthVerificationFormula_iff]
  rw [mem_nativeClosedAssignmentSatisfaction_iff]
  constructor
  · rintro ⟨p, v, n, hPair, _hv, hTruth⟩
    exact ⟨p, v, hPair, hTruth⟩
  · rintro ⟨p, v, hPair, hTruth⟩
    exact ⟨p, v, domain v, hPair, hTruth.assignment, hTruth⟩

instance nativeClosedAssignmentSatisfaction.membership_defined :
    ℒₛₑₜ-relation[V] (fun z A : V ↦ z ∈ nativeClosedAssignmentSatisfaction A)
      via nativeClosedAssignmentSatisfactionFormula :=
  ⟨eval_nativeClosedAssignmentSatisfactionFormula_iff⟩

instance nativeClosedAssignmentSatisfaction.membership_definable :
    ℒₛₑₜ-relation[V] (fun z A : V ↦ z ∈ nativeClosedAssignmentSatisfaction A) :=
  nativeClosedAssignmentSatisfaction.membership_defined.to_definable

instance nativeClosedAssignmentSatisfaction.definable :
    ℒₛₑₜ-function₁[V] (nativeClosedAssignmentSatisfaction (V := V)) := by
  have hEq : (fun S A : V ↦ S = nativeClosedAssignmentSatisfaction A) =
      (fun S A : V ↦ ∀ z, z ∈ S ↔ z ∈ nativeClosedAssignmentSatisfaction A) := by
    funext S A
    exact propext mem_ext_iff
  change ℒₛₑₜ-relation[V] (fun S A ↦ S = nativeClosedAssignmentSatisfaction A)
  rw [hEq]
  apply Language.Definable.all
  apply Language.Definable.biconditional
  · zdef
  · exact Language.DefinableRel.comp
      (P := fun z A : V ↦ z ∈ nativeClosedAssignmentSatisfaction A)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 2)

/-- Exact local membership in the whole satisfaction relation uses
actual fixed-stage witnesses. The transitive carrier need not model ZF. -/
theorem evalInSet_nativeClosedAssignmentSatisfactionFormula_of_advance_eight_subset
    {α M z : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hTrans : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hz : z ∈ M) :
    evalInSet M ![z,
      constructibleHierarchy α] Empty.elim nativeClosedAssignmentSatisfactionFormula ↔
      z ∈ nativeClosedAssignmentSatisfaction (constructibleHierarchy α) := by
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hA := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hHF := subset_trans
    (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
    (hUp (show 0 ≤ 8 by decide))
  have hLeaf (p v n : V) (hpM : p ∈ M) (hvM : v ∈ M) (hnM : n ∈ M) :
      evalInSet M (n :> v :> p :> ![z, constructibleHierarchy α]) Empty.elim
        (boundedKPairGraph #3 #2 #1 ⋏
          nativeAssignmentTruthVerificationFormula.subst ![#4, #0, #2, #1]) ↔
        z = ⟨p, v⟩ₖ ∧ IsInternalAssignment (constructibleHierarchy α) n v ∧
          InternalSetEval (constructibleHierarchy α) ∅ ∅ v p := by
    have hEnv : ∀ i, (n :> v :> p :> ![z, constructibleHierarchy α]) i ∈ M :=
      Fin.cases hnM (Fin.cases hvM (Fin.cases hpM
        (Fin.cases hz (Fin.cases hA (fun i ↦ Fin.elim0 i)))))
    have hPair :
        evalInSet M (n :> v :> p :> ![z, constructibleHierarchy α]) Empty.elim
          (boundedKPairGraph #3 #2 #1) ↔ z = ⟨p, v⟩ₖ :=
      ((boundedKPairGraph_membershipBounded
        (#3 : Semiterm ℒₛₑₜ Empty 5) #2 #1).evalInSet_iff
          (fun a ha b hb ↦ hTrans.transitive a ha b hb) _ Empty.elim hEnv
          (fun i ↦ nomatch i)).trans (eval_boundedKPairGraph_iff _ _ _ _ _)
    let σ : Fin 4 → Semiterm ℒₛₑₜ Empty 5 := ![#4, #0, #2, #1]
    have hEnvEq : (fun i ↦ (σ i).val (n :> v :> p :> ![z, constructibleHierarchy α]) Empty.elim) =
        ![constructibleHierarchy α, n, p, v] := by
      funext i
      fin_cases i <;> rfl
    have hSubst :
        evalInSet M (n :> v :> p :> ![z, constructibleHierarchy α]) Empty.elim
          (nativeAssignmentTruthVerificationFormula.subst σ) ↔
        evalInSet M ![constructibleHierarchy α, n, p, v] Empty.elim
          nativeAssignmentTruthVerificationFormula := by
      have h := evalInSet_closed_subst M nativeAssignmentTruthVerificationFormula σ _ hEnv
      rw [hEnvEq] at h
      exact h
    have hRoot := hSubst.trans
      (evalInSet_nativeAssignmentTruthVerificationFormula_of_advance_eight_subset
        hα hω hTrans hBound hnM hpM hvM)
    exact (evalInSet_and_iff _ _ _ _ _).trans (and_congr hPair hRoot)
  simp only [nativeClosedAssignmentSatisfactionFormula, evalInSet_exs_iff]
  rw [mem_nativeClosedAssignmentSatisfaction_iff]
  constructor
  · rintro ⟨p, hpM, v, hvM, n, hnM, h⟩
    obtain ⟨hPair, _hv, hTruth⟩ := (hLeaf p v n hpM hvM hnM).mp h
    exact ⟨p, v, hPair, hTruth⟩
  · rintro ⟨p, v, hPair, hTruth⟩
    have hv := hTruth.assignment
    have hpM := hHF p
      (hTruth.formula.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
    have hvM := hUp (show 3 ≤ 8 by decide) v
      (hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl _))
    have hnM := hUp (show 0 ≤ 8 by decide) _ (hω _ hv.1)
    exact ⟨p, hpM, v, hvM, domain v, hnM, (hLeaf p v (domain v) hpM hvM hnM).mpr
      ⟨hPair, hv, hTruth⟩⟩

/-- The whole closed-native, all-context satisfaction relation over
L_alpha is an actual member of L_(alpha+9). The fixed bound follows
from structural local correctness and explicit row support, not merely
from Sigma-one zdef or a rank estimate. -/
theorem nativeClosedAssignmentSatisfaction_mem_constructibleHierarchy_advance_nine
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    nativeClosedAssignmentSatisfaction (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance α 9) := by
  change nativeClosedAssignmentSatisfaction (constructibleHierarchy α) ∈
    constructibleHierarchy (succ (constructibleStageAdvance α 8))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hα 8)]
  apply mem_definablePowerSet_of_evalInSet nativeClosedAssignmentSatisfactionFormula
    ![constructibleHierarchy α]
  · intro i
    fin_cases i
    exact constructibleHierarchy_advance_mono hα (show 1 ≤ 8 by decide) _
      (constructibleHierarchy_mem_succ hα)
  · intro z hz
    obtain ⟨p, v, rfl, hTruth⟩ := mem_nativeClosedAssignmentSatisfaction_iff.mp hz
    have hp : p ∈ constructibleHierarchy α :=
      cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω p
        (hTruth.formula.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
    have hv := hTruth.assignment.mem_constructibleHierarchy_advance_three hα hω (subset_refl _)
    have hPair : (⟨p, v⟩ₖ : V) ∈ constructibleHierarchy (constructibleStageAdvance α 5) := by
      simpa only [constructibleStageAdvance] using
        kpair_mem_constructibleHierarchy_advance_two
          (constructibleStageAdvance_isOrdinal hα 3)
          (constructibleHierarchy_advance_mono hα (show 0 ≤ 3 by decide) _ hp) hv
    exact constructibleHierarchy_advance_mono hα (show 5 ≤ 8 by decide) _ hPair
  · intro z hz
    exact (evalInSet_nativeClosedAssignmentSatisfactionFormula_of_advance_eight_subset hα hω
      (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hα 8))
      (subset_refl _) hz).symm

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleFiniteDefMembership -/

namespace FFL.FirstOrder.SetTheory
section

def finiteDefGrammarCore : Semisentence ℒₛₑₜ 6 :=
  boundedNumeralGraph 0 #3 ⋏ boundedInsertGraph #2 #4 #4 ⋏
    boundedInternalSetFormulaWitness.subst ![#3, #2, #5, #1, #0]

private theorem finiteDefGrammarCore_bounded : IsMembershipBounded finiteDefGrammarCore :=
  .and (boundedNumeralGraph_membershipBounded _ _)
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (boundedInternalSetFormulaWitness_membershipBounded.subst _))

/-- Auxiliary slots n,p. Parsing witnesses are actual HF syntax. -/
def finiteDefGrammarFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ (∃¹ (∃¹ (∃¹ finiteDefGrammarCore)))

def finiteDefAssignmentGuard : Semisentence ℒₛₑₜ 3 :=
  boundedNaturalGraph #1 ⋏ boundedFunctionGraph #2 #1 #0

private theorem finiteDefAssignmentGuard_bounded : IsMembershipBounded finiteDefAssignmentGuard :=
  .and (boundedNaturalGraph_membershipBounded _) (boundedFunctionGraph_membershipBounded _ _ _)

/-- Auxiliary slots A,n,p,v,x. The two witnesses are the exact prepended
assignment and succ n; they are not arbitrary semantic input graphs. -/
def finiteDefPointTruthFormula : Semisentence ℒₛₑₜ 5 :=
  ∃¹ (∃¹ (boundedAssignmentPrependWitness.subst ![#1, #2, #3, #6, #5, #0] ⋏
    nativeAssignmentTruthVerificationFormula.subst ![#2, #0, #4, #1]))

def finiteDefMemberBody : Semisentence ℒₛₑₜ 5 :=
  finiteDefAssignmentGuard.subst ![#4, #2, #0] ⋏
    finiteDefGrammarFormula.subst ![#2, #1] ⋏
    membershipBall #4 (.rel Language.Set.Rel.mem ![#0, #4] 🡘
      finiteDefPointTruthFormula.subst ![#5, #3, #2, #1, #0])

/-- A uniform native Def-membership checker with only B,A as parameters.
The candidate B is arbitrary in the local carrier, not a parameter of A.
No generated output, whole truth relation, or operation hull is named. -/
def finiteDefMemberFormula : Semisentence ℒₛₑₜ 2 :=
  membershipBall #0 (.rel Language.Set.Rel.mem ![#0, #2]) ⋏
    (∃¹ (∃¹ (∃¹ finiteDefMemberBody)))

variable {V : Type*} [SetStructure V]
variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem finiteDefGrammarCore_eval (e : Fin 6 → V) :
    V ⊧/e finiteDefGrammarCore ↔ e 3 = (0 : V) ∧ e 2 = succ (e 4) ∧
      V ⊧/![e 3, e 2, e 5, e 1, e 0] boundedInternalSetFormulaWitness := by
  have hVec : Semiterm.val e Empty.elim ∘
      (![#3, #2, #5, #1, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 6) =
      ![e 3, e 2, e 5, e 1, e 0] := by
    funext i; fin_cases i <;> rfl
  simp only [finiteDefGrammarCore, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_boundedNumeralGraph_iff,
    eval_boundedInsertGraph_iff, Semiformula.eval_substs, hVec, Semiterm.val_bvar, succ]
  rfl

private theorem finiteDefGrammarFormula_local {M n p : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hnM : n ∈ M) (hpM : p ∈ M) :
    evalInSet M ![n, p] Empty.elim finiteDefGrammarFormula ↔
      IsInternalSetFormula (∅ : V) (succ n) p := by
  simp only [finiteDefGrammarFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨z, hz, N, hN, C, hC, U, hU, hLocal⟩
    have he : ∀ i, (U :> C :> N :> z :> ![n, p]) i ∈ M :=
      Fin.cases hU (Fin.cases hC (Fin.cases hN (Fin.cases hz
        (Fin.cases hnM (Fin.cases hpM (fun i ↦ Fin.elim0 i))))))
    have hActual := (finiteDefGrammarCore_bounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim he
      (fun i ↦ nomatch i)).mp hLocal
    obtain ⟨hz0, hNs, hParse⟩ := (finiteDefGrammarCore_eval _).mp hActual
    have hp := boundedInternalSetFormulaWitness_sound hParse
    simpa only [Matrix.cons_val, hz0, hNs, zero_def] using hp
  · intro hp
    obtain ⟨C, hC, U, hU, hParse⟩ := hp.exists_hf_bounded_certificate_of_free_codes (empty_subset _)
    have hz : (0 : V) ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0))
    have hN : succ n ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hp.context_mem_omega)
    refine ⟨0, hz, succ n, hN, C, hHF _ hC, U, hHF _ hU, ?_⟩
    have he : ∀ i, (U :> C :> succ n :> (0 : V) :> ![n, p]) i ∈ M :=
      Fin.cases (hHF _ hU) (Fin.cases (hHF _ hC) (Fin.cases hN (Fin.cases hz
        (Fin.cases hnM (Fin.cases hpM (fun i ↦ Fin.elim0 i))))))
    apply (finiteDefGrammarCore_bounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim he
      (fun i ↦ nomatch i)).mpr
    apply (finiteDefGrammarCore_eval _).mpr
    refine ⟨rfl, rfl, ?_⟩
    simpa only [Matrix.cons_val, zero_def] using hParse

private theorem finiteDefAssignmentGuard_local {M : V} (hM : IsTransitive M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim finiteDefAssignmentGuard ↔
      IsInternalAssignment (e 0) (e 1) (e 2) := by
  rw [finiteDefAssignmentGuard_bounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)]
  simp only [finiteDefAssignmentGuard, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_boundedNaturalGraph_iff,
    eval_boundedFunctionGraph_iff, Semiterm.val_bvar]
  rfl

private theorem finiteDefPointTruthFormula_local {α M n p v x : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hpM : p ∈ M) (hv : IsInternalAssignment (constructibleHierarchy α) n v)
    (hx : x ∈ constructibleHierarchy α) :
    evalInSet M ![constructibleHierarchy α, n, p, v, x] Empty.elim finiteDefPointTruthFormula ↔
      InternalSetEval (constructibleHierarchy α) ∅ ∅
        (assignmentPrepend (constructibleHierarchy α) n x v) p := by
  let A := constructibleHierarchy α
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 8 by decide))
  have hA : A ∈ M := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hn : n ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
  have hvM : v ∈ M := hUp (show 3 ≤ 8 by decide) _
    (hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl _))
  have hxM : x ∈ M := hUp (show 0 ≤ 8 by decide) _ hx
  let σ : Fin 6 → Semiterm ℒₛₑₜ Empty 7 := ![#1, #2, #3, #6, #5, #0]
  let τ : Fin 4 → Semiterm ℒₛₑₜ Empty 7 := ![#2, #0, #4, #1]
  have hRead (g N : V) (hg : g ∈ M) (hN : N ∈ M) :
      evalInSet M (N :> g :> ![A, n, p, v, x]) Empty.elim
        (boundedAssignmentPrependWitness.subst σ ⋏ nativeAssignmentTruthVerificationFormula.subst
          τ) ↔
      (N = succ n ∧ g = assignmentPrepend A n x v) ∧
        IsInternalAssignment A N g ∧ InternalSetEval A ∅ ∅ g p := by
    let e : Fin 7 → V := N :> g :> ![A, n, p, v, x]
    have he : ∀ i, e i ∈ M :=
      Fin.cases hN (Fin.cases hg (Fin.cases hA (Fin.cases hn
        (Fin.cases hpM (Fin.cases hvM (Fin.cases hxM (fun i ↦ Fin.elim0 i)))))))
    have hσ : (fun i ↦ (σ i).val e Empty.elim) = ![g, A, n, x, v, N] := by
      funext i
      fin_cases i <;> rfl
    have hτ : (fun i ↦ (τ i).val e Empty.elim) = ![A, N, p, g] := by
      funext i
      fin_cases i <;> rfl
    have hP := evalInSet_closed_subst M boundedAssignmentPrependWitness σ e he
    rw [hσ] at hP
    have hPE := (boundedAssignmentPrependWitness_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) ![g, A, n, x, v, N] Empty.elim
      (Fin.cases hg (Fin.cases hA (Fin.cases hn (Fin.cases hxM
        (Fin.cases hvM (Fin.cases hN (fun i ↦ Fin.elim0 i))))))) (fun i ↦ nomatch i)).trans
      (eval_boundedAssignmentPrependWitness_iff ![g, A, n, x, v, N])
    have hT := evalInSet_closed_subst M nativeAssignmentTruthVerificationFormula τ e he
    rw [hτ] at hT
    have hTE := evalInSet_nativeAssignmentTruthVerificationFormula_of_advance_eight_subset
      hα hω hM hBound hN hpM hg
    exact (evalInSet_and_iff M e Empty.elim _ _).trans
      (and_congr (hP.trans hPE) (hT.trans hTE))
  change evalInSet M ![A, n, p, v, x] Empty.elim finiteDefPointTruthFormula ↔ _
  simp only [finiteDefPointTruthFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨g, hg, N, hN, h⟩
    obtain ⟨⟨hN, rfl⟩, _hAssign, hTruth⟩ := (hRead g N hg hN).mp h
    exact hTruth
  · intro hTruth
    let g := assignmentPrepend A n x v
    have hgValid : IsInternalAssignment A (succ n) g := hv.prepend hx
    have hg : g ∈ M := hUp (show 3 ≤ 8 by decide) _
      (hgValid.mem_constructibleHierarchy_advance_three hα hω (subset_refl _))
    have hN : succ n ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hv.1))
    exact ⟨g, hg, succ n, hN, (hRead g (succ n) hg hN).mpr ⟨⟨rfl, rfl⟩, hgValid, hTruth⟩⟩

private theorem finiteDefMemberBody_local {α M B n p v : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hB : B ∈ M) (hn : n ∈ M) (hp : p ∈ M) (hvM : v ∈ M) :
    evalInSet M (v :> p :> n :> ![B, constructibleHierarchy α]) Empty.elim finiteDefMemberBody ↔
      IsInternalAssignment (constructibleHierarchy α) n v ∧
      IsInternalSetFormula (∅ : V) (succ n) p ∧
        ∀ x ∈ constructibleHierarchy α, x ∈ B ↔
          InternalSetEval (constructibleHierarchy α) ∅ ∅
            (assignmentPrepend (constructibleHierarchy α) n x v) p := by
  let A := constructibleHierarchy α
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 8 by decide))
  have hA : A ∈ M := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  let e : Fin 5 → V := v :> p :> n :> ![B, A]
  have he : ∀ i, e i ∈ M :=
    Fin.cases hvM (Fin.cases hp (Fin.cases hn (Fin.cases hB
      (Fin.cases hA (fun i ↦ Fin.elim0 i)))))
  have hAssign : evalInSet M e Empty.elim
      (finiteDefAssignmentGuard.subst ![#4, #2, #0]) ↔ IsInternalAssignment A n v := by
    let σ : Fin 3 → Semiterm ℒₛₑₜ Empty 5 := ![#4, #2, #0]
    have hσ : (fun i ↦ (σ i).val e Empty.elim) = ![A, n, v] := by
      funext i
      fin_cases i <;> rfl
    have hS := evalInSet_closed_subst M finiteDefAssignmentGuard σ e he
    rw [hσ] at hS
    exact hS.trans (finiteDefAssignmentGuard_local hM ![A, n, v]
      (Fin.cases hA (Fin.cases hn (Fin.cases hvM (fun i ↦ Fin.elim0 i)))))
  have hGrammar : evalInSet M e Empty.elim
      (finiteDefGrammarFormula.subst ![#2, #1]) ↔ IsInternalSetFormula (∅ : V) (succ n) p := by
    let σ : Fin 2 → Semiterm ℒₛₑₜ Empty 5 := ![#2, #1]
    have hσ : (fun i ↦ (σ i).val e Empty.elim) = ![n, p] := by
      funext i
      fin_cases i <;> rfl
    have hS := evalInSet_closed_subst M finiteDefGrammarFormula σ e he
    rw [hσ] at hS
    exact hS.trans (finiteDefGrammarFormula_local hM hHF hn hp)
  rw [finiteDefMemberBody, evalInSet_and_iff, hAssign]
  apply and_congr_right
  intro hv
  rw [evalInSet_and_iff, hGrammar,
    evalInSet_membershipBall hM e he #4]
  apply and_congr_right
  intro _hFormula
  apply forall₂_congr
  intro x hx
  have hxM : x ∈ M := hM.transitive A hA x hx
  have hxe : ∀ i, (x :> e) i ∈ M := Fin.cases hxM he
  rw [evalInSet_iff_iff (x :> e) hxe]
  have hMem : evalInSet M (x :> e) Empty.elim
      (.rel Language.Set.Rel.mem ![#0, #4]) ↔ x ∈ B := by
    rw [evalInSet_rel_iff]
    rfl
  rw [hMem]
  let σ : Fin 5 → Semiterm ℒₛₑₜ Empty 6 := ![#5, #3, #2, #1, #0]
  have hσ : (fun i ↦ (σ i).val (x :> e) Empty.elim) = ![A, n, p, v, x] := by
    funext i
    fin_cases i <;> rfl
  have hS := evalInSet_closed_subst M finiteDefPointTruthFormula σ (x :> e) hxe
  rw [hσ] at hS
  exact iff_congr Iff.rfl (hS.trans (finiteDefPointTruthFormula_local hα hω hM hBound hp hv hx))


/-- Closure-free exact local Def recognition. B is any member of M.
Neither B nor Def(L_alpha) is required to be a member of L_alpha. -/
theorem evalInSet_finiteDefMemberFormula_of_advance_eight_subset {α M B : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hB : B ∈ M) :
    evalInSet M ![B, constructibleHierarchy α] Empty.elim finiteDefMemberFormula ↔
      B ∈ definablePowerSet (constructibleHierarchy α) := by
  let A := constructibleHierarchy α
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 8 by decide))
  have hA : A ∈ M := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hSub : evalInSet M ![B, A] Empty.elim
      (membershipBall #0 (.rel Language.Set.Rel.mem ![#0, #2])) ↔ B ⊆ A :=
    ((IsMembershipBounded.ball #0 (.rel _ _)).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) ![B, A] Empty.elim
      (Fin.cases hB (Fin.cases hA (fun i ↦ Fin.elim0 i))) (fun i ↦ nomatch i)).trans (by
        simp only [eval_membershipBall, Semiformula.eval_rel₂, Semiterm.val_bvar]
        rfl)
  change evalInSet M ![B, A] Empty.elim finiteDefMemberFormula ↔ B ∈ definablePowerSet A
  rw [finiteDefMemberFormula, evalInSet_and_iff, hSub, mem_definablePowerSet_iff]
  apply and_congr_right
  intro _hBA
  simp only [evalInSet_exs_iff]
  constructor
  · rintro ⟨n, hn, p, hp, v, hv, hLocal⟩
    obtain ⟨hAssign, hGrammar, hTruth⟩ :=
      (finiteDefMemberBody_local hα hω hM hBound hB hn hp hv).mp hLocal
    exact ⟨n, p, v, hGrammar, hAssign, hTruth⟩
  · rintro ⟨n, p, v, hGrammar, hAssign, hTruth⟩
    have hn : n ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hAssign.1)
    have hp : p ∈ M := hHF _ (hGrammar.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
    have hv : v ∈ M := hUp (show 3 ≤ 8 by decide) _
      (hAssign.mem_constructibleHierarchy_advance_three hα hω (subset_refl _))
    exact ⟨n, hn, p, hp, v, hv,
      (finiteDefMemberBody_local hα hω hM hBound hB hn hp hv).mpr ⟨hAssign, hGrammar, hTruth⟩⟩

/-- The same constant-parameter statement for an arbitrary displayed
assignment, making the candidate/carrier argument positions explicit. -/
theorem evalInSet_finiteDefMemberFormula_of_advance_eight_subset_of_eq {α M : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) (hA : e 1 = constructibleHierarchy α) :
    evalInSet M e Empty.elim finiteDefMemberFormula ↔ e 0 ∈ definablePowerSet (e 1) := by
  have hEnv : e = ![e 0, constructibleHierarchy α] := by
    funext i
    fin_cases i
    · rfl
    · exact hA
  rw [hEnv]
  exact evalInSet_finiteDefMemberFormula_of_advance_eight_subset hα hω hM hBound (he 0)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleFiniteDefGraph -/

namespace FFL.FirstOrder.SetTheory
section

/-- A local test of the entire Def output, with arguments [D,A].
No reference to a global evaluation predicate or an ordered hull is needed. -/
def finiteDefGraphFormula : Semisentence ℒₛₑₜ 2 :=
  localSetCollectionFormula finiteDefMemberFormula

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem carrier_and_def_mem_of_advance_eight {α M : V}
    (hα : IsOrdinal α)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M) :
    constructibleHierarchy α ∈ M ∧ definablePowerSet (constructibleHierarchy α) ∈ M := by
  have hD : definablePowerSet (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance α 2) := by
    change definablePowerSet (constructibleHierarchy α) ∈
      constructibleHierarchy (succ (succ α))
    rw [← constructibleHierarchy_succ hα]
    exact constructibleHierarchy_mem_succ hα.succ
  exact ⟨hBound _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 8 by decide) _
    (constructibleHierarchy_mem_succ hα)),
    hBound _ (constructibleHierarchy_advance_mono hα (show 2 ≤ 8 by decide) _ hD)⟩

/-- The finite-stage local test is exact for every candidate D in M,
including incorrect candidates. M need not model any set theory. -/
theorem evalInSet_finiteDefGraphFormula_of_advance_eight_subset {α M D : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hD : D ∈ M) :
    evalInSet M ![D, constructibleHierarchy α] Empty.elim finiteDefGraphFormula ↔
      D = definablePowerSet (constructibleHierarchy α) := by
  obtain ⟨hA, hDef⟩ := carrier_and_def_mem_of_advance_eight hα hBound
  exact evalInSet_localSetCollectionFormula_eq finiteDefMemberFormula hM hD hA
    (hM.transitive _ hDef)
    (fun x hx ↦ evalInSet_finiteDefMemberFormula_of_advance_eight_subset hα hω hM hBound hx)

/-- Local totality, not merely agreement when an output is supplied.
The actual successor stage is already a member of the carrier. -/
theorem existsUnique_evalInSet_finiteDefGraphFormula_of_advance_eight_subset {α M : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M) :
    ∃! D : V, D ∈ M ∧
      evalInSet M ![D, constructibleHierarchy α] Empty.elim finiteDefGraphFormula := by
  obtain ⟨hA, hDef⟩ := carrier_and_def_mem_of_advance_eight hα hBound
  exact existsUnique_evalInSet_localSetCollectionFormula finiteDefMemberFormula hM hA hDef
    (fun x hx ↦ evalInSet_finiteDefMemberFormula_of_advance_eight_subset hα hω hM hBound hx)

/-- Exact successor-stage certification in every later limit carrier,
for inputs at or beyond omega; no closure hypothesis on M is used. -/
theorem evalInSet_finiteDefGraphFormula_constructibleHierarchy_limit {α δ D : V}
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) (hωα : (ω : V) ⊆ α)
    (hD : D ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) ![D, constructibleHierarchy α] Empty.elim
      finiteDefGraphFormula ↔ D = constructibleHierarchy (succ α) := by
  have hα := hδ.1.of_mem hαδ
  rw [constructibleHierarchy_succ hα]
  exact evalInSet_finiteDefGraphFormula_of_advance_eight_subset hα
    (subset_trans hωα (ordinal_subset_constructibleHierarchy hα))
    (constructibleHierarchy_isTransitive hδ.1)
    (constructibleHierarchy_subset_of_mem hδ.1 (constructibleStageAdvance_mem_limit hδ hαδ 8)) hD

end
end FFL.FirstOrder.SetTheory
