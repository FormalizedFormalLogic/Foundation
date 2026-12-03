module

public import Foundation.FirstOrder.SetTheory.Constructible.BoundedFunctions
public import Foundation.FirstOrder.SetTheory.Constructible.GodelOperations
public import Foundation.FirstOrder.SetTheory.Constructible.Hierarchy
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelEval
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelSyntax
public import Foundation.FirstOrder.SetTheory.Constructible.LevyCore
public import Foundation.FirstOrder.SetTheory.Constructible.LevyRecursion
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Model.Reflection
public import Mathlib.Tactic.FinCases

/-!
# Internal Gödel Closure, Definable Powerset, and Lévy L-Hierarchy

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalGodelBasicPresentations -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem map_term {X n k t i : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hi : i ∈ k) :
    IsInternalSetTerm X n (t ‘ i) :=
  mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht hi))

private theorem map_value_mem {M k w i : V}
    (hw : w ∈ M ^ k) (hi : i ∈ k) : w ‘ i ∈ M :=
  range_subset_of_mem_function hw _ (value_mem_range hw hi)

private theorem zero_term {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn, ?_⟩
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

/-- The doubleton enumerator substitutes each of its two actual elements.
The body and every old context are native, not external quotations. -/
theorem internalGodelDoubletonPresentation :
    InternalSetBoundedOperationPresentation (2 : V)
      (fun w ↦ doubleton (w ‘ (0 : V)) (w ‘ (1 : V))) := by
  apply InternalSetBoundedOperationPresentation.of_bex
  · intro M w _hM hC hw
    exact hC.doubleton (map_value_mem hw (by simp)) (map_value_mem hw (by simp))
  · intro X n t p ht hp
    have ht0 := map_term ht (by simp : (0 : V) ∈ (2 : V))
    have ht1 := map_term ht (by simp : (1 : V) ∈ (2 : V))
    have hq0 := internalSetBoundedInstantiateBody_bounded ht0 hp
    have hq1 := internalSetBoundedInstantiateBody_bounded ht1 hp
    refine ⟨internalSetOr
      (internalSetBoundedInstantiateBody X n (t ‘ (0 : V)) p)
      (internalSetBoundedInstantiateBody X n (t ‘ (1 : V)) p), hq0.or hq1, ?_⟩
    intro M ε v _hM _hC hε hv
    rw [internalSetEval_or hv hq0.formula hq1.formula,
      internalSetEval_boundedInstantiateBody ht0 hp.formula hε hv,
      internalSetEval_boundedInstantiateBody ht1 hp.formula hε hv,
      internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (2 : V)),
      internalSetSubstitutionValues_value ht hε hv (by simp : (1 : V) ∈ (2 : V))]
    constructor
    · intro h
      rcases h with h | h
      · exact ⟨_, ht0.value_mem hε hv, mem_doubleton_iff.mpr (.inl rfl), h⟩
      · exact ⟨_, ht1.value_mem hε hv, mem_doubleton_iff.mpr (.inr rfl), h⟩
    · rintro ⟨a, _ha, ha, hp⟩
      rcases mem_doubleton_iff.mp ha with rfl | rfl
      · exact Or.inl hp
      · exact Or.inr hp

/-- A common native enumerator for clipping the first carrier either
inside or outside the second one. No operation value is quantified. -/
private theorem binary_subset_presentation (positive : Bool) :
    InternalSetBoundedOperationPresentation (2 : V)
      (fun w ↦ if positive then (w ‘ (0 : V)) ∩ (w ‘ (1 : V))
        else (w ‘ (0 : V)) \ (w ‘ (1 : V))) := by
  apply InternalSetBoundedOperationPresentation.of_bex
  · intro M w _hM hC hw
    have h0 := map_value_mem hw (by simp : (0 : V) ∈ (2 : V))
    have h1 := map_value_mem hw (by simp : (1 : V) ∈ (2 : V))
    cases positive
    · exact hC.diff h0 h1
    · exact hC.inter h0 h1
  · intro X n t p ht hp
    have ht0 := map_term ht (by simp : (0 : V) ∈ (2 : V))
    have ht1 := map_term ht (by simp : (1 : V) ∈ (2 : V))
    have hz := zero_term (X := X) ht0.1
    let test := if positive then
      internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift (t ‘ (1 : V)))
      else internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift (t ‘ (1 : V)))
    have hTest : IsInternalBoundedFormula X (succ n) test := by
      cases positive
      · exact .nrel (by simp) hz ht1.shift
      · exact .rel (by simp) hz ht1.shift
    refine ⟨internalSetMembershipBex (t ‘ (0 : V)) (internalSetAnd p test),
      (hp.and hTest).bex ht0, ?_⟩
    intro M ε v _hM _hC hε hv
    have heTest (a : V) (ha : a ∈ M) :
        InternalSetEval M X ε (assignmentPrepend M n a v) test ↔
          if positive then a ∈ internalSetTermValue ε v (t ‘ (1 : V))
            else a ∉ internalSetTermValue ε v (t ‘ (1 : V)) := by
      cases positive
      · rw [show test = internalSetNRel (1 : V) (internalSetBvar (0 : V))
            (internalSetTermShift (t ‘ (1 : V))) from rfl,
          internalSetEval_nrel (hv.prepend ha) (by simp) hz ht1.shift,
          internalSetAtomicTruth_mem, internalSetTermValue_bvar,
          assignmentPrepend_zero hv ha, internalSetTermValue_shift ht1 hv ha]
        rfl
      · rw [show test = internalSetRel (1 : V) (internalSetBvar (0 : V))
            (internalSetTermShift (t ‘ (1 : V))) from rfl,
          internalSetEval_rel (hv.prepend ha) (by simp) hz ht1.shift,
          internalSetAtomicTruth_mem, internalSetTermValue_bvar,
          assignmentPrepend_zero hv ha, internalSetTermValue_shift ht1 hv ha]
        rfl
    rw [internalSetEval_membershipBex hv ht0 (hp.and hTest).formula,
      internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (2 : V)),
      internalSetSubstitutionValues_value ht hε hv (by simp : (1 : V) ∈ (2 : V))]
    have hAnd (a : V) (ha : a ∈ M) :
        InternalSetEval M X ε (assignmentPrepend M n a v) (internalSetAnd p test) ↔
          InternalSetEval M X ε (assignmentPrepend M n a v) p ∧
            (if positive then a ∈ internalSetTermValue ε v (t ‘ (1 : V))
              else a ∉ internalSetTermValue ε v (t ‘ (1 : V))) :=
      (internalSetEval_and (hv.prepend ha) hp.formula hTest.formula).trans
        (and_congr Iff.rfl (heTest a ha))
    constructor
    · rintro ⟨a, ha, h0, hAndA⟩
      obtain ⟨hpa, h1⟩ := (hAnd a ha).mp hAndA
      refine ⟨a, ha, ?_, hpa⟩
      cases positive
      · exact mem_sdiff_iff.mpr ⟨h0, h1⟩
      · exact mem_inter_iff.mpr ⟨h0, h1⟩
    · rintro ⟨a, ha, hCut, hpa⟩
      have h01 : a ∈ internalSetTermValue ε v (t ‘ (0 : V)) ∧
          (if positive then a ∈ internalSetTermValue ε v (t ‘ (1 : V))
            else a ∉ internalSetTermValue ε v (t ‘ (1 : V))) := by
        cases positive
        · exact mem_sdiff_iff.mp hCut
        · exact mem_inter_iff.mp hCut
      exact ⟨a, ha, h01.1, (hAnd a ha).mpr ⟨hpa, h01.2⟩⟩

theorem internalGodelDiffPresentation :
    InternalSetBoundedOperationPresentation (2 : V)
      (fun w ↦ (w ‘ (0 : V)) \ (w ‘ (1 : V))) :=
  binary_subset_presentation false

theorem internalGodelInterPresentation :
    InternalSetBoundedOperationPresentation (2 : V)
      (fun w ↦ (w ‘ (0 : V)) ∩ (w ‘ (1 : V))) :=
  binary_subset_presentation true


/-- Union enumerates an input member and then one of its elements.
Only the old body is lifted; its native syntax remains opaque. -/
theorem internalGodelSUnionPresentation :
    InternalSetBoundedOperationPresentation (1 : V)
      (fun w ↦ ⋃ˢ (w ‘ (0 : V))) := by
  apply InternalSetBoundedOperationPresentation.of_bex
  · intro M w _hM hC hw
    exact hC.sUnion (map_value_mem hw (by simp : (0 : V) ∈ (1 : V)))
  · intro X n t p ht hp
    have ht0 := map_term ht (by simp : (0 : V) ∈ (1 : V))
    have hz := zero_term (X := X) ht0.1
    have hL := internalSetBoundedBodyLift_bounded ht0.1 hp 1
    have hInner := hL.bex hz
    refine ⟨internalSetMembershipBex (t ‘ (0 : V))
      (internalSetMembershipBex (internalSetBvar (0 : V))
        (internalSetBoundedBodyLift 1 X n p)), hInner.bex ht0, ?_⟩
    intro M ε v hM _hC hε hv
    have heBody (u a : V) (hu : u ∈ M) (ha : a ∈ M) :
        InternalSetEval M X ε
          (assignmentPrepend M (succ n) a (assignmentPrepend M n u v))
          (internalSetBoundedBodyLift 1 X n p) ↔
          InternalSetEval M X ε (assignmentPrepend M n a v) p := by
      exact internalSetEval_boundedBodyLift (k := 1) (w := ![u]) hp.formula hε hv ha
        (Fin.cases hu (fun j ↦ Fin.elim0 j))
    have hExpand :
        InternalSetEval M X ε v (internalSetMembershipBex (t ‘ (0 : V))
          (internalSetMembershipBex (internalSetBvar (0 : V))
            (internalSetBoundedBodyLift 1 X n p))) ↔
          ∃ u ∈ M, u ∈ internalSetTermValue ε v (t ‘ (0 : V)) ∧
            ∃ a ∈ M, a ∈ u ∧
              InternalSetEval M X ε (assignmentPrepend M n a v) p := by
      rw [internalSetEval_membershipBex hv ht0 hInner.formula]
      apply exists_congr
      intro u
      apply and_congr_right
      intro hu
      apply and_congr_right
      intro _huT
      rw [internalSetEval_membershipBex (hv.prepend hu) hz hL.formula,
        internalSetTermValue_bvar, assignmentPrepend_zero hv hu]
      apply exists_congr
      intro a
      apply and_congr_right
      intro ha
      exact and_congr Iff.rfl (heBody u a hu ha)
    rw [hExpand, internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (1 : V))]
    constructor
    · rintro ⟨u, _hu, huT, a, ha, hau, hpa⟩
      exact ⟨a, ha, mem_sUnion_iff.mpr ⟨u, huT, hau⟩, hpa⟩
    · rintro ⟨a, ha, haU, hpa⟩
      obtain ⟨u, huT, hau⟩ := mem_sUnion_iff.mp haU
      exact ⟨u, hM.transitive _ (ht0.value_mem hε hv) _ huT, huT, a, ha, hau, hpa⟩


private noncomputable def domain_test (X n z R : V) : V :=
  internalSetBoundedInstantiateFormula X n
    (boundedDomainMemGraph (#0 : Semiterm ℒₛₑₜ Empty 2) #1) ![z, R]

private theorem domain_test_bounded {X n z R : V}
    (hz : IsInternalSetTerm X n z) (hR : IsInternalSetTerm X n R) :
    IsInternalBoundedFormula X n (domain_test X n z R) :=
  internalSetBoundedInstantiateFormula_bounded
    (boundedDomainMemGraph_membershipBounded _ _) hz.1
    (Fin.cases hz (Fin.cases hR (fun i ↦ Fin.elim0 i)))

private theorem domain_test_eval {M X n ε v z R : V}
    (hM : IsTransitive M) (hz : IsInternalSetTerm X n z)
    (hR : IsInternalSetTerm X n R) (hε : ε ∈ M ^ X)
    (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (domain_test X n z R) ↔
      internalSetTermValue ε v z ∈ domain (internalSetTermValue ε v R) := by
  rw [domain_test, internalSetEval_boundedInstantiateFormula hM
    (boundedDomainMemGraph_membershipBounded _ _)
    (Fin.cases hz (Fin.cases hR (fun i ↦ Fin.elim0 i))) hε hv,
    eval_boundedDomainMemGraph_iff]
  rfl

/-- A domain witness is found inside an actual input row. A bounded
domain test filters malformed rows, without quantifying a new graph value. -/
theorem internalGodelDomainPresentation :
    InternalSetBoundedOperationPresentation (1 : V)
      (fun w ↦ domain (w ‘ (0 : V))) := by
  apply InternalSetBoundedOperationPresentation.of_bex
  · intro M w _hM hC hw
    exact hC.domain (map_value_mem hw (by simp : (0 : V) ∈ (1 : V)))
  · intro X n t p ht hp
    have ht0 := map_term ht (by simp : (0 : V) ∈ (1 : V))
    have h0 := zero_term (X := X) ht0.1
    have h1 := zero_term (X := X) (ω_succ_closed ht0.1)
    have h2 := zero_term (X := X) (ω_succ_closed (ω_succ_closed ht0.1))
    let g := domain_test X (internalSetNativeContext 3 n)
      (internalSetBvar (0 : V)) (internalSetNativeTermLift 3 (t ‘ (0 : V)))
    have hg : IsInternalBoundedFormula X (internalSetNativeContext 3 n) g :=
      domain_test_bounded h2 (ht0.nativeLift 3)
    have hL := internalSetBoundedBodyLift_bounded ht0.1 hp 2
    have hQ2 := (hg.and hL).bex h1
    have hQ1 := hQ2.bex h0
    let q := internalSetMembershipBex (t ‘ (0 : V))
      (internalSetMembershipBex (internalSetBvar (0 : V))
        (internalSetMembershipBex (internalSetBvar (0 : V))
          (internalSetAnd g (internalSetBoundedBodyLift 2 X n p))))
    refine ⟨q, hQ1.bex ht0, ?_⟩
    intro M ε v hM _hC hε hv
    have heGraph (r u a : V) (hr : r ∈ M) (hu : u ∈ M) (ha : a ∈ M) :
        InternalSetEval M X ε
          (assignmentPrepend M (succ (succ n)) a
            (assignmentPrepend M (succ n) u (assignmentPrepend M n r v))) g ↔
          a ∈ domain (internalSetTermValue ε v (t ‘ (0 : V))) := by
      have hW : ∀ i : Fin 3, (![a, u, r] : Fin 3 → V) i ∈ M :=
        Fin.cases ha (Fin.cases hu (Fin.cases hr (fun i ↦ Fin.elim0 i)))
      dsimp only [g, internalSetNativeContext]
      rw [domain_test_eval hM h2 (ht0.nativeLift 3) hε
        (((hv.prepend hr).prepend hu).prepend ha),
        internalSetTermValue_bvar, assignmentPrepend_zero ((hv.prepend hr).prepend hu) ha]
      have hLift := internalSetTermValue_nativeLift (ε := ε) ht0 hv hW
      simp only [internalAssignmentPrefix, internalSetNativeContext,
        Matrix.cons_val_zero, Matrix.cons_val_succ] at hLift
      rw [hLift]
    have heBody (r u a : V) (hr : r ∈ M) (hu : u ∈ M) (ha : a ∈ M) :
        InternalSetEval M X ε
          (assignmentPrepend M (succ (succ n)) a
            (assignmentPrepend M (succ n) u (assignmentPrepend M n r v)))
          (internalSetBoundedBodyLift 2 X n p) ↔
          InternalSetEval M X ε (assignmentPrepend M n a v) p :=
      internalSetEval_boundedBodyLift (k := 2) (w := ![u, r]) hp.formula hε hv ha
        (Fin.cases hu (Fin.cases hr (fun i ↦ Fin.elim0 i)))
    have hExpand : InternalSetEval M X ε v q ↔
        ∃ r ∈ M, r ∈ internalSetTermValue ε v (t ‘ (0 : V)) ∧
          ∃ u ∈ M, u ∈ r ∧ ∃ a ∈ M, a ∈ u ∧
            (a ∈ domain (internalSetTermValue ε v (t ‘ (0 : V))) ∧
              InternalSetEval M X ε (assignmentPrepend M n a v) p) := by
      rw [internalSetEval_membershipBex hv ht0 hQ1.formula]
      apply exists_congr
      intro r
      apply and_congr_right
      intro hr
      apply and_congr_right
      intro _hrT
      rw [internalSetEval_membershipBex (hv.prepend hr) h0 hQ2.formula,
        internalSetTermValue_bvar, assignmentPrepend_zero hv hr]
      apply exists_congr
      intro u
      apply and_congr_right
      intro hu
      apply and_congr_right
      intro _hur
      rw [internalSetEval_membershipBex ((hv.prepend hr).prepend hu) h1 (hg.and hL).formula,
        internalSetTermValue_bvar, assignmentPrepend_zero (hv.prepend hr) hu]
      apply exists_congr
      intro a
      apply and_congr_right
      intro ha
      apply and_congr_right
      intro _hau
      rw [internalSetEval_and (((hv.prepend hr).prepend hu).prepend ha) hg.formula hL.formula,
        heGraph r u a hr hu ha, heBody r u a hr hu ha]
    rw [hExpand, internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (1 : V))]
    constructor
    · rintro ⟨_r, _hr, _hrT, _u, _hu, _hur, a, ha, _hau, hDom, hpa⟩
      exact ⟨a, ha, hDom, hpa⟩
    · rintro ⟨a, ha, hDom, hpa⟩
      obtain ⟨b, hab⟩ := mem_domain_iff.mp hDom
      have hrM := hM.transitive _ (ht0.value_mem hε hv) _ hab
      have huR : doubleton a b ∈ (⟨a, b⟩ₖ : V) := by
        simp [kpair, ← pair_eq_doubleton]
      have huM := hM.transitive _ hrM _ huR
      exact ⟨⟨a, b⟩ₖ, hrM, hab, doubleton a b, huM, huR, a, ha, by simp, hDom, hpa⟩

end
end FFL.FirstOrder.SetTheory

/-! ### LevyGodelClosure -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem IsClosedUnderGodelOperations.binaryOperation {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) (i : Fin 5)
    {a b : V} (ha : U a) (hb : U b) : U (godelBinaryOperation i a b) := by
  fin_cases i
  · exact hU.doubleton ha hb
  · exact hU.prod ha hb
  · exact hU.membershipRestriction ha hb
  · exact hU.diff ha hb
  · exact hU.inter ha hb

theorem IsClosedUnderGodelOperations.unaryOperation {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) (i : Fin 5)
    {a : V} (ha : U a) : U (godelUnaryOperation i a) := by
  fin_cases i
  · exact hU.sUnion ha
  · exact hU.domain ha
  · exact hU.inverse ha
  · exact hU.tripleCycle ha
  · exact hU.tripleSwap ha

def IsGodelBinaryOutput (z a b : V) : Prop :=
  ∃ i : Fin 5, z = godelBinaryOperation i a b

def IsGodelUnaryOutput (z a : V) : Prop :=
  ∃ i : Fin 5, z = godelUnaryOperation i a

instance IsGodelBinaryOutput.definable : ℒₛₑₜ-relation₃[V] IsGodelBinaryOutput :=
  Language.Definable.fintype_exs (fun i ↦ by
    change Language.Definable ℒₛₑₜ
      (fun v : Fin 3 → V ↦ v 0 = godelBinaryOperation i (v 1) (v 2))
    zdef)

instance IsGodelUnaryOutput.definable : ℒₛₑₜ-relation[V] IsGodelUnaryOutput :=
  Language.Definable.fintype_exs (fun i ↦ by
    change Language.Definable ℒₛₑₜ
      (fun v : Fin 2 → V ↦ v 0 = godelUnaryOperation i (v 1))
    zdef)

/-- One simultaneous closure step retains the entire previous stage
and adds every primitive result on every tuple of previous-stage inputs. -/
def IsGodelClosureStepMember (S z : V) : Prop :=
  z ∈ S ∨ (∃ a ∈ S, ∃ b ∈ S, IsGodelBinaryOutput z a b) ∨
    ∃ a ∈ S, IsGodelUnaryOutput z a

instance IsGodelClosureStepMember.definable :
    ℒₛₑₜ-relation[V] IsGodelClosureStepMember := by
  unfold IsGodelClosureStepMember
  zdef

theorem existsUnique_godelClosureStep (S : V) :
    ∃! T : V, ∀ z, z ∈ T ↔ IsGodelClosureStepMember S z := by
  obtain ⟨M, hSM, _hTrans, hClosed⟩ := exists_transitive_godel_closed_hull S
  have hBound : ∀ z, IsGodelClosureStepMember S z → z ∈ M := by
    intro z hz
    rcases hz with hz | ⟨a, ha, b, hb, i, rfl⟩ | ⟨a, ha, i, rfl⟩
    · exact hSM z hz
    · exact hClosed.binaryOperation i (hSM a ha) (hSM b hb)
    · exact hClosed.unaryOperation i (hSM a ha)
  let T : V := {z ∈ M ; IsGodelClosureStepMember S z}
  have hT : ∀ z, z ∈ T ↔ IsGodelClosureStepMember S z := by
    intro z
    rw [mem_sep_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hBound z h, h⟩⟩
  refine ⟨T, hT, ?_⟩
  intro U hU
  exact mem_ext_iff.mpr (fun z ↦ (hU z).trans (hT z).symm)

/-- The unique simultaneous step is obtained by Separation inside a
previously proved operation-closed bounding set. Its value does not
depend on which bound proves set existence. -/
noncomputable def godelClosureStep (S : V) : V :=
  Classical.choose (existsUnique_godelClosureStep S)

theorem mem_godelClosureStep {S z : V} :
    z ∈ godelClosureStep S ↔ IsGodelClosureStepMember S z :=
  (Classical.choose_spec (existsUnique_godelClosureStep S)).1 z

instance godelClosureStep.definable : ℒₛₑₜ-function₁[V] godelClosureStep := by
  have hD : ℒₛₑₜ-relation[V]
      (fun T S ↦ ∀ z, z ∈ T ↔ IsGodelClosureStepMember S z) := by zdef
  apply hD.of_iff
  intro v
  change v 0 = godelClosureStep (v 1) ↔ _
  constructor
  · intro h
    rw [h]
    exact fun z ↦ mem_godelClosureStep (S := v 1) (z := z)
  · intro h
    exact mem_ext_iff.mpr (fun z ↦ (h z).trans mem_godelClosureStep.symm)

theorem subset_godelClosureStep (S : V) : S ⊆ godelClosureStep S :=
  fun _ hz ↦ mem_godelClosureStep.mpr (Or.inl hz)

theorem godelBinaryOperation_mem_step {S a b : V}
    (i : Fin 5) (ha : a ∈ S) (hb : b ∈ S) :
    godelBinaryOperation i a b ∈ godelClosureStep S :=
  mem_godelClosureStep.mpr (Or.inr (Or.inl ⟨a, ha, b, hb, i, rfl⟩))

theorem godelUnaryOperation_mem_step {S a : V} (i : Fin 5) (ha : a ∈ S) :
    godelUnaryOperation i a ∈ godelClosureStep S :=
  mem_godelClosureStep.mpr (Or.inr (Or.inr ⟨a, ha, i, rfl⟩))

noncomputable def godelClosureStages (X : V) : V :=
  omegaClassIteration godelClosureStep godelClosureStep.definable X

instance godelClosureStages.definable : ℒₛₑₜ-function₁[V] godelClosureStages :=
  omegaClassIteration.definable godelClosureStep godelClosureStep.definable

theorem godelClosureStages_spec (X : V) :
    IsOmegaClassIteration godelClosureStep X (godelClosureStages X) :=
  omegaClassIteration_spec godelClosureStep godelClosureStep.definable X

noncomputable def godelClosureStage (X n : V) : V := (godelClosureStages X) ‘ n

instance godelClosureStage.definable : ℒₛₑₜ-function₂[V] godelClosureStage := by
  unfold godelClosureStage
  zdef

@[simp] theorem godelClosureStage_zero (X : V) : godelClosureStage X 0 = X :=
  (godelClosureStages_spec X).2.2.1

theorem godelClosureStage_succ (X : V) {n : V} (hn : n ∈ (ω : V)) :
    godelClosureStage X (succ n) = godelClosureStep (godelClosureStage X n) :=
  (godelClosureStages_spec X).2.2.2 n hn

theorem godelClosureStage_subset_succ (X : V) {n : V} (hn : n ∈ (ω : V)) :
    godelClosureStage X n ⊆ godelClosureStage X (succ n) := by
  rw [godelClosureStage_succ X hn]
  exact subset_godelClosureStep _

theorem godelClosureStage_mono {X m n : V}
    (hn : n ∈ (ω : V)) (hmn : m ∈ n) :
    godelClosureStage X m ⊆ godelClosureStage X n := by
  have hAll : ∀ n ∈ (ω : V), ∀ m ∈ n,
      godelClosureStage X m ⊆ godelClosureStage X n := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ m ∈ n, godelClosureStage X m ⊆ godelClosureStage X n)
      (by zdef)
    · intro m hm
      exact (not_mem_empty hm).elim
    · intro n hn ih m hm
      rcases mem_succ_iff.mp hm with rfl | hm
      · exact godelClosureStage_subset_succ X hn
      · exact subset_trans (ih m hm) (godelClosureStage_subset_succ X hn)
  exact hAll n hn m hmn

/-- The union of all whole native-omega stages, not the range of one
path applying one operation at a time. -/
noncomputable def godelClosure (X : V) : V := ⋃ˢ range (godelClosureStages X)

instance godelClosure.definable : ℒₛₑₜ-function₁[V] godelClosure := by
  unfold godelClosure
  zdef

theorem mem_godelClosure {X z : V} :
    z ∈ godelClosure X ↔ ∃ n ∈ (ω : V), z ∈ godelClosureStage X n := by
  let f := godelClosureStages X
  have hSpec := godelClosureStages_spec X
  let := hSpec.1
  have hf : f ∈ range f ^ (ω : V) := by
    rw [← hSpec.2.1]
    exact IsFunction.mem_function f
  constructor
  · intro hz
    obtain ⟨T, hT, hz⟩ := mem_sUnion_iff.mp hz
    obtain ⟨n, hnT⟩ := mem_range_iff.mp hT
    have hn : n ∈ (ω : V) := hSpec.2.1 ▸ mem_domain_of_kpair_mem hnT
    have hv : f ‘ n = T := value_eq_of_kpair_mem hf hnT
    refine ⟨n, hn, ?_⟩
    change z ∈ value f n
    rw [hv]
    exact hz
  · rintro ⟨n, hn, hz⟩
    exact mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, hz⟩

theorem godelClosureStage_subset {X n : V} (hn : n ∈ (ω : V)) :
    godelClosureStage X n ⊆ godelClosure X :=
  fun z hz ↦ (mem_godelClosure (X := X) (z := z)).mpr ⟨n, hn, hz⟩

theorem subset_godelClosure (X : V) : X ⊆ godelClosure X := by
  simpa using (godelClosureStage_subset (X := X) zero_mem_ω)

theorem exists_godelClosureStage_pair {X a b : V}
    (ha : a ∈ godelClosure X) (hb : b ∈ godelClosure X) :
    ∃ n ∈ (ω : V), a ∈ godelClosureStage X n ∧ b ∈ godelClosureStage X n := by
  obtain ⟨m, hm, ha⟩ := mem_godelClosure.mp ha
  obtain ⟨n, hn, hb⟩ := mem_godelClosure.mp hb
  let := IsOrdinal.nat hm
  let := IsOrdinal.nat hn
  rcases IsOrdinal.mem_trichotomy (α := m) (β := n) with hmn | rfl | hnm
  · exact ⟨n, hn, godelClosureStage_mono hn hmn a ha, hb⟩
  · exact ⟨m, hm, ha, hb⟩
  · exact ⟨m, hm, ha, godelClosureStage_mono hm hnm b hb⟩

theorem godelClosure_closed (X : V) :
    IsClosedUnderGodelOperations (fun z ↦ z ∈ godelClosure X) := by
  have hBinary (i : Fin 5) {a b : V} (ha : a ∈ godelClosure X) (hb : b ∈ godelClosure X) :
      godelBinaryOperation i a b ∈ godelClosure X := by
    obtain ⟨n, hn, ha, hb⟩ := exists_godelClosureStage_pair ha hb
    apply godelClosureStage_subset (ω_succ_closed hn)
    rw [godelClosureStage_succ X hn]
    exact godelBinaryOperation_mem_step i ha hb
  have hUnary (i : Fin 5) {a : V} (ha : a ∈ godelClosure X) :
      godelUnaryOperation i a ∈ godelClosure X := by
    obtain ⟨n, hn, ha⟩ := mem_godelClosure.mp ha
    apply godelClosureStage_subset (ω_succ_closed hn)
    rw [godelClosureStage_succ X hn]
    exact godelUnaryOperation_mem_step i ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact hBinary 0 ha hb
  · intro a b ha hb; exact hBinary 1 ha hb
  · intro a b ha hb; exact hBinary 2 ha hb
  · intro a b ha hb; exact hBinary 3 ha hb
  · intro a b ha hb; exact hBinary 4 ha hb
  · intro a ha; exact hUnary 0 ha
  · intro a ha; exact hUnary 1 ha
  · intro a ha; exact hUnary 2 ha
  · intro a ha; exact hUnary 3 ha
  · intro a ha; exact hUnary 4 ha

/-- Minimality among definable closed classes uses native natural
induction, so nonstandard internal finite stages are covered as well. -/
theorem godelClosure_mem_definableClosedClass {U : V → Prop}
    (hDef : ℒₛₑₜ-predicate[V] U) (hU : IsClosedUnderGodelOperations U)
    {X : V} (hX : ∀ z ∈ X, U z) :
    ∀ z ∈ godelClosure X, U z := by
  let := hDef
  have hAll : ∀ n ∈ (ω : V), ∀ z ∈ godelClosureStage X n, U z := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ z ∈ godelClosureStage X n, U z) (by zdef)
    · simpa using hX
    · intro n hn ih z hz
      rw [godelClosureStage_succ X hn, mem_godelClosureStep] at hz
      rcases hz with hz | ⟨a, ha, b, hb, i, rfl⟩ | ⟨a, ha, i, rfl⟩
      · exact ih z hz
      · exact hU.binaryOperation i (ih a ha) (ih b hb)
      · exact hU.unaryOperation i (ih a ha)
  intro z hz
  obtain ⟨n, hn, hz⟩ := mem_godelClosure.mp hz
  exact hAll n hn z hz

theorem godelClosure_minimal {X T : V} (hXT : X ⊆ T)
    (hT : IsClosedUnderGodelOperations (fun z ↦ z ∈ T)) : godelClosure X ⊆ T :=
  godelClosure_mem_definableClosedClass (by zdef) hT hXT

theorem godelClosure_mono {X Y : V} (hXY : X ⊆ Y) :
    godelClosure X ⊆ godelClosure Y :=
  godelClosure_minimal (subset_trans hXY (subset_godelClosure Y)) (godelClosure_closed Y)

/-- Every native expression with parameters from A belongs to the
global closure of A together with A as an additional input. This is
one direction only: no external-finiteness decoding is used. -/
theorem IsInternalGodelGenerated.mem_godelClosure {A B : V}
    (h : IsInternalGodelGenerated A B) : B ∈ godelClosure (A ∪ ({A} : V)) := by
  apply h.mem_definableClosedClass (by zdef) (godelClosure_closed _)
  · exact subset_godelClosure _ _ (mem_union_iff.mpr (Or.inr (by simp)))
  · intro z hz
    exact subset_godelClosure _ _ (mem_union_iff.mpr (Or.inl hz))

theorem definablePowerSet_subset_godelClosure (A : V) :
    definablePowerSet A ⊆ godelClosure (A ∪ ({A} : V)) := by
  intro B hB
  exact (internallyGodelGenerated_of_mem_definablePowerSet hB).mem_godelClosure

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelPairCertificates -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem internalGodelDoubletonFunctionCertificate :
    IsInternalSetBoundedFunctionCertificate (2 : V)
      (fun w : V ↦ doubleton (w ‘ (0 : V)) (w ‘ (1 : V))) := by
  let : ℒₛₑₜ-function₁[V] (fun w : V ↦ doubleton (w ‘ (0 : V)) (w ‘ (1 : V))) := by
    zdef
  exact internalGodelDoubletonPresentation.certificate

/-- General binary composition with doubleton, with arbitrary native input
arity and arbitrary certified functions. No intermediate graph is bound. -/
theorem IsInternalSetBoundedFunctionCertificate.doubleton {k : V} {F G : V → V}
    (hF : IsInternalSetBoundedFunctionCertificate k F)
    (hG : IsInternalSetBoundedFunctionCertificate k G) :
    IsInternalSetBoundedFunctionCertificate k (fun w ↦ doubleton (F w) (G w)) := by
  let H : Fin 2 → V → V := ![F, G]
  have hH : ∀ i, IsInternalSetBoundedFunctionCertificate k (H i) :=
    Fin.cases hF (Fin.cases hG (fun j ↦ Fin.elim0 j))
  apply (internalGodelDoubletonFunctionCertificate.comp hH).congr
  intro w
  have hZero : (quoteNativeTuple (fun i ↦ H i w)) ‘ (0 : V) = F w :=
    quoteNativeTuple_value (fun i ↦ H i w) 0
  have hOne : (quoteNativeTuple (fun i ↦ H i w)) ‘ (1 : V) = G w :=
    quoteNativeTuple_value (fun i ↦ H i w) 1
  exact congrArg₂ (FFL.FirstOrder.SetTheory.doubleton (V := V)) hZero hOne

/-- Native Kuratowski pairing is obtained by composing actual doubleton
body transformers. This is a full arbitrary-native-body certificate,
not merely a bounded formula for the pair's graph. -/
theorem internalGodelKPairFunctionCertificate :
    IsInternalSetBoundedFunctionCertificate (2 : V)
      (fun w : V ↦ ⟨w ‘ (0 : V), w ‘ (1 : V)⟩ₖ) := by
  have hZero : (0 : V) ∈ (2 : V) :=
    (SetSyntaxQuotation.natCode_mem_iff 0 2).mpr (by decide)
  have hOne : (1 : V) ∈ (2 : V) :=
    (SetSyntaxQuotation.natCode_mem_iff 1 2).mpr (by decide)
  have hP := IsInternalSetBoundedFunctionCertificate.projection hZero
  have hQ := IsInternalSetBoundedFunctionCertificate.projection hOne
  apply ((hP.doubleton hP).doubleton (hP.doubleton hQ)).congr
  intro w
  unfold kpair
  rw [pair_eq_doubleton, pair_eq_doubleton]
  rfl

/-- Certified pairing of any two certified values over a native input
arity. Nested tuples and coordinate permutations can use this directly. -/
theorem IsInternalSetBoundedFunctionCertificate.kpair {k : V} {F G : V → V}
    (hF : IsInternalSetBoundedFunctionCertificate k F)
    (hG : IsInternalSetBoundedFunctionCertificate k G) :
    IsInternalSetBoundedFunctionCertificate k (fun w ↦ ⟨F w, G w⟩ₖ) := by
  let H : Fin 2 → V → V := ![F, G]
  have hH : ∀ i, IsInternalSetBoundedFunctionCertificate k (H i) :=
    Fin.cases hF (Fin.cases hG (fun j ↦ Fin.elim0 j))
  apply (internalGodelKPairFunctionCertificate.comp hH).congr
  intro w
  have hZero : (quoteNativeTuple (fun i ↦ H i w)) ‘ (0 : V) = F w :=
    quoteNativeTuple_value (fun i ↦ H i w) 0
  have hOne : (quoteNativeTuple (fun i ↦ H i w)) ‘ (1 : V) = G w :=
    quoteNativeTuple_value (fun i ↦ H i w) 1
  exact congrArg₂ (FFL.FirstOrder.SetTheory.kpair (V := V)) hZero hOne

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelExpressionDepth -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A single native depth step. A binary node takes the maximum of the
two depths (union of natural ordinals), not their sum. Variables have
depth zero. The value off the grammar is immaterial. -/
noncomputable def internalGodelExpressionDepthStep (c h : V) : V := by
  classical
  exact if internalGodelBinaryNode c then
    succ ((h ‘ (kpair.π₁ (kpair.π₂ (kpair.π₂ c)))) ∪
      (h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ c)))))
    else if internalGodelUnaryNode c then succ (h ‘ (kpair.π₂ (kpair.π₂ c))) else 0

instance internalGodelExpressionDepthStep.definable :
    ℒₛₑₜ-function₂[V] internalGodelExpressionDepthStep := by
  have h : ℒₛₑₜ-relation₃[V] (fun z c h ↦
      (internalGodelBinaryNode c ∧
        z = succ ((h ‘ (kpair.π₁ (kpair.π₂ (kpair.π₂ c)))) ∪
          (h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ c)))))) ∨
      (¬ internalGodelBinaryNode c ∧ internalGodelUnaryNode c ∧
        z = succ (h ‘ (kpair.π₂ (kpair.π₂ c)))) ∨
      (¬ internalGodelBinaryNode c ∧ ¬ internalGodelUnaryNode c ∧ z = 0)) := by
    zdef
  apply h.of_iff
  intro v
  change v 0 = internalGodelExpressionDepthStep (v 1) (v 2) ↔ _
  unfold internalGodelExpressionDepthStep
  split_ifs <;> simp_all

/-- Native nesting depth, defined by rank recursion on the actual code.
This includes internally nonstandard finite syntax. -/
noncomputable def internalGodelExpressionDepth (c : V) : V :=
  rankRecursion internalGodelExpressionDepthStep internalGodelExpressionDepthStep.definable c

instance internalGodelExpressionDepth.definable :
    ℒₛₑₜ-function₁[V] internalGodelExpressionDepth := by
  unfold internalGodelExpressionDepth
  infer_instance

private theorem depth_tag_zero_ne_one : (0 : V) ≠ 1 := by
  exact (SetSyntaxQuotation.natCode_eq_iff 0 1).not.mpr (by decide)

private theorem depth_tag_zero_ne_two : (0 : V) ≠ 2 := by
  exact (SetSyntaxQuotation.natCode_eq_iff 0 2).not.mpr (by decide)

private theorem depth_tag_two_ne_one : (2 : V) ≠ 1 := by
  exact (SetSyntaxQuotation.natCode_eq_iff 2 1).not.mpr (by decide)

@[simp] theorem internalGodelExpressionDepth_var (i : V) :
    internalGodelExpressionDepth (internalGodelVar i) = 0 := by
  have hb : ¬ internalGodelBinaryNode (internalGodelVar i) := by
    intro h
    unfold internalGodelBinaryNode internalGodelVar internalGodelBinary at h
    exact depth_tag_zero_ne_one (kpair_inj h).1
  have hu : ¬ internalGodelUnaryNode (internalGodelVar i) := by
    intro h
    unfold internalGodelUnaryNode internalGodelVar internalGodelUnary at h
    exact depth_tag_zero_ne_two (kpair_inj h).1
  rw [internalGodelExpressionDepth, rankRecursion_eq, internalGodelExpressionDepthStep,
    ite_eq_right hb, ite_eq_right hu]

@[simp] theorem internalGodelExpressionDepth_binary (o c d : V) :
    internalGodelExpressionDepth (internalGodelBinary o c d) =
      succ (internalGodelExpressionDepth c ∪ internalGodelExpressionDepth d) := by
  have hb : internalGodelBinaryNode (internalGodelBinary o c d) := by
    simp only [internalGodelBinaryNode, internalGodelBinary, kpair.π₁_kpair, kpair.π₂_kpair]
  let I := classFunctionRestriction internalGodelExpressionDepth
    internalGodelExpressionDepth.definable
    (cumulativeHierarchy (rank (internalGodelBinary o c d)))
  have hl : I ‘ c = internalGodelExpressionDepth c :=
    rankRecursion_history_value _ _ (rank_lt_internalGodelBinary_left o c d)
  have hr : I ‘ d = internalGodelExpressionDepth d :=
    rankRecursion_history_value _ _ (rank_lt_internalGodelBinary_right o c d)
  rw [internalGodelExpressionDepth, rankRecursion_eq]
  change internalGodelExpressionDepthStep (internalGodelBinary o c d) I = _
  rw [internalGodelExpressionDepthStep, ite_eq_left hb]
  simp only [internalGodelBinary, kpair.π₁_kpair, kpair.π₂_kpair, hl, hr]

@[simp] theorem internalGodelExpressionDepth_unary (o c : V) :
    internalGodelExpressionDepth (internalGodelUnary o c) =
      succ (internalGodelExpressionDepth c) := by
  have hb : ¬ internalGodelBinaryNode (internalGodelUnary o c) := by
    intro h
    unfold internalGodelBinaryNode internalGodelUnary internalGodelBinary at h
    exact depth_tag_two_ne_one (kpair_inj h).1
  have hu : internalGodelUnaryNode (internalGodelUnary o c) := by
    simp only [internalGodelUnaryNode, internalGodelUnary, kpair.π₁_kpair, kpair.π₂_kpair]
  let I := classFunctionRestriction internalGodelExpressionDepth
    internalGodelExpressionDepth.definable
    (cumulativeHierarchy (rank (internalGodelUnary o c)))
  have h : I ‘ c = internalGodelExpressionDepth c :=
    rankRecursion_history_value _ _ (rank_lt_internalGodelUnary o c)
  rw [internalGodelExpressionDepth, rankRecursion_eq]
  change internalGodelExpressionDepthStep (internalGodelUnary o c) I = _
  rw [internalGodelExpressionDepthStep, ite_eq_right hb, ite_eq_left hu]
  simp only [internalGodelUnary, kpair.π₂_kpair, h]

private theorem depth_union_mem_omega {a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    a ∪ b ∈ (ω : V) := by
  let := IsOrdinal.nat ha
  let := IsOrdinal.nat hb
  rcases IsOrdinal.mem_trichotomy (α := a) (β := b) with hab | rfl | hba
  · have hSub : a ⊆ b := IsOrdinal.subset_iff.mpr (Or.inr hab)
    have hEq : a ∪ b = b := subset_antisymm (fun x hx ↦
      (mem_union_iff.mp hx).elim (hSub x) id) (subset_union_right a b)
    exact hEq.symm ▸ hb
  · simpa using ha
  · have hSub : b ⊆ a := IsOrdinal.subset_iff.mpr (Or.inr hba)
    have hEq : a ∪ b = a := subset_antisymm (fun x hx ↦
      (mem_union_iff.mp hx).elim id (hSub x)) (subset_union_left a b)
    exact hEq.symm ▸ ha

theorem internalGodelExpressionDepth_mem_omega {n c : V}
    (hc : IsInternalGodelExpression n c) : internalGodelExpressionDepth c ∈ (ω : V) := by
  apply IsInternalGodelExpression.induction
    (fun _ c ↦ internalGodelExpressionDepth c ∈ (ω : V)) (by zdef) ?_ ?_ ?_ hc
  · intro n i hn hi
    rw [internalGodelExpressionDepth_var]
    exact zero_mem_ω
  · intro n o p q ho hp hq ihp ihq
    rw [internalGodelExpressionDepth_binary]
    exact ω_succ_closed (depth_union_mem_omega ihp ihq)
  · intro n o p ho hp ihp
    rw [internalGodelExpressionDepth_unary]
    exact ω_succ_closed ihp

/-- Reindexing changes parameter names but never changes the closure
round measured by the expression's syntax. -/
theorem internalGodelExpressionDepth_reindex {n c σ : V}
    (hc : IsInternalGodelExpression n c) :
    internalGodelExpressionDepth (internalGodelReindex σ c) = internalGodelExpressionDepth c := by
  apply IsInternalGodelExpression.induction
    (fun _ c ↦ internalGodelExpressionDepth (internalGodelReindex σ c) =
      internalGodelExpressionDepth c)
    (by zdef) ?_ ?_ ?_ hc
  · intro n i hn hi
    simp only [internalGodelReindex_var, internalGodelExpressionDepth_var]
  · intro n o p q ho hp hq ihp ihq
    simp only [internalGodelReindex_binary, internalGodelExpressionDepth_binary, ihp, ihq]
  · intro n o p ho hp ihp
    simp only [internalGodelReindex_unary, internalGodelExpressionDepth_unary, ihp]

private theorem depth_stage_mono {S a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V))
    (hle : a ⊆ b) : godelClosureStage S a ⊆ godelClosureStage S b := by
  let := IsOrdinal.nat ha
  let := IsOrdinal.nat hb
  rcases IsOrdinal.subset_iff.mp hle with rfl | hab
  · exact subset_refl _
  · exact godelClosureStage_mono hb hab

private theorem depth_succ_mono {a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V))
    (hle : a ⊆ b) : succ a ⊆ succ b := by
  let := IsOrdinal.nat ha
  let := IsOrdinal.nat hb
  rcases IsOrdinal.subset_iff.mp hle with rfl | hab
  · exact subset_refl _
  · exact subset_trans (Ordinal.subset_succ_iff.mpr hab)
      (fun _ hx ↦ mem_succ_iff.mpr (Or.inr hx))

/-- Every typed expression evaluates in the closure round given by its
native nesting depth, if all inputs are in the seed. -/
theorem internalGodelEval_mem_closureStage_expressionDepth {S n c e : V}
    (hc : IsInternalGodelExpression n c) (he : ∀ i ∈ n, e ‘ i ∈ S) :
    internalGodelEval e c ∈ godelClosureStage S (internalGodelExpressionDepth c) := by
  have hAll : ∀ e : V, (∀ i ∈ n, e ‘ i ∈ S) →
      internalGodelEval e c ∈ godelClosureStage S (internalGodelExpressionDepth c) := by
    apply IsInternalGodelExpression.induction (fun n c ↦ ∀ e, (∀ i ∈ n, e ‘ i ∈ S) →
      internalGodelEval e c ∈ godelClosureStage S (internalGodelExpressionDepth c))
      (by zdef) ?_ ?_ ?_ hc
    · intro n i hn hi e he
      simpa only [internalGodelEval_var, internalGodelExpressionDepth_var,
        godelClosureStage_zero] using he i hi
    · intro n o p q ho hp hq ihp ihq e he
      have hP := internalGodelExpressionDepth_mem_omega hp
      have hQ := internalGodelExpressionDepth_mem_omega hq
      let j := internalGodelExpressionDepth p ∪ internalGodelExpressionDepth q
      have hj := depth_union_mem_omega hP hQ
      have hLp : internalGodelEval e p ∈ godelClosureStage S j :=
        depth_stage_mono hP hj (subset_union_left _ _) _ (ihp e he)
      have hRq : internalGodelEval e q ∈ godelClosureStage S j :=
        depth_stage_mono hQ hj (subset_union_right _ _) _ (ihq e he)
      obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      rw [internalGodelEval_binary, internalGodelExpressionDepth_binary,
        godelClosureStage_succ S hj, internalGodelBinaryValue_fin]
      exact godelBinaryOperation_mem_step i hLp hRq
    · intro n o p ho hp ihp e he
      obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      rw [internalGodelEval_unary, internalGodelExpressionDepth_unary,
        godelClosureStage_succ S (internalGodelExpressionDepth_mem_omega hp),
        internalGodelUnaryValue_fin]
      exact godelUnaryOperation_mem_step i (ihp e he)
  exact hAll e he

/-- A presentation bounded by one native depth, over the seed consisting
of the carrier and its members. -/
def IsInternalGodelDepthPresentation (A k B : V) : Prop :=
  ∃ n c v : V, IsInternalGodelExpression (succ n) c ∧
    IsInternalAssignment A n v ∧ internalGodelExpressionDepth c ⊆ k ∧
      B = internalGodelEval (internalGodelInputAssignment A n v) c

instance IsInternalGodelDepthPresentation.definable :
    ℒₛₑₜ-relation₃[V] (IsInternalGodelDepthPresentation (V := V)) := by
  unfold IsInternalGodelDepthPresentation
  zdef

/-- Exactly the outputs of native expressions of depth at most k
occur in closure round k. In particular the first round containing a
value is its minimum possible presentation depth. -/
theorem mem_godelClosureStage_iff_internalGodelDepthPresentation {A k B : V}
    (hk : k ∈ (ω : V)) :
    B ∈ godelClosureStage (A ∪ ({A} : V)) k ↔ IsInternalGodelDepthPresentation A k B := by
  constructor
  · have hAll : ∀ k ∈ (ω : V), ∀ B ∈ godelClosureStage (A ∪ ({A} : V)) k,
        IsInternalGodelDepthPresentation A k B := by
      apply naturalNumber_induction (P := fun k ↦ ∀ B ∈ godelClosureStage (A ∪ ({A} : V)) k,
        IsInternalGodelDepthPresentation A k B) (by zdef)
      · intro B hB
        rw [godelClosureStage_zero, mem_union_iff] at hB
        rcases hB with hB | hA
        · let v := assignmentPrepend A 0 B ∅
          have hv : IsInternalAssignment A (succ 0) v := (IsInternalAssignment.empty A).prepend hB
          have h0 : (0 : V) ∈ succ (0 : V) := mem_succ_self _
          refine ⟨succ 0, internalGodelVar (succ 0), v, isInternalGodelExpression_var_iff.mpr
            ⟨ω_succ_closed hv.1, mem_succ_self _⟩, hv, ?_, ?_⟩
          · rw [internalGodelExpressionDepth_var]
          · rw [internalGodelEval_var, internalGodelInputAssignment_succ hv h0,
              assignmentPrepend_zero (IsInternalAssignment.empty A) hB]
        · have hEq := mem_singleton_iff.mp hA
          subst B
          have hv := IsInternalAssignment.empty A
          refine ⟨0, internalGodelVar 0, ∅, isInternalGodelExpression_var_iff.mpr
            ⟨ω_succ_closed zero_mem_ω, mem_succ_self _⟩, hv, ?_, ?_⟩
          · rw [internalGodelExpressionDepth_var]
          · rw [internalGodelEval_var, internalGodelInputAssignment_zero hv]
      · intro j hj ih B hB
        rw [godelClosureStage_succ _ hj, mem_godelClosureStep] at hB
        rcases hB with hOld | ⟨x, hx, y, hy, i, rfl⟩ | ⟨x, hx, i, rfl⟩
        · obtain ⟨n, c, v, hc, hv, hD, hEq⟩ := ih B hOld
          exact ⟨n, c, v, hc, hv, fun a ha ↦ mem_succ_iff.mpr (Or.inr (hD a ha)), hEq⟩
        · obtain ⟨n, c, v, hc, hv, hC, rfl⟩ := ih x hx
          obtain ⟨m, d, w, hd, hw, hD, rfl⟩ := ih y hy
          obtain ⟨l, u, ρ, χ, hu, hρ, hχ, hρEq, hχEq⟩ := hv.amalgamate_godelInputs hw
          let o : V := (i.val : V)
          have ho : o ∈ (5 : V) := (mem_natCast_iff_exists_fin 5 _).mpr ⟨i, rfl⟩
          refine ⟨l, internalGodelBinary o (internalGodelReindex ρ c) (internalGodelReindex χ d),
            u, isInternalGodelExpression_binary_iff.mpr
              ⟨ho, hc.reindex (ω_succ_closed hu.1) hρ, hd.reindex (ω_succ_closed hu.1) hχ⟩, hu,
                ?_, ?_⟩
          · rw [internalGodelExpressionDepth_binary, internalGodelExpressionDepth_reindex hc,
              internalGodelExpressionDepth_reindex hd]
            apply depth_succ_mono (depth_union_mem_omega
              (internalGodelExpressionDepth_mem_omega hc) (internalGodelExpressionDepth_mem_omega
                hd)) hj
            intro a ha
            exact (mem_union_iff.mp ha).elim (hC a) (hD a)
          · rw [internalGodelEval_binary, hc.eval_reindex (fun i hi ↦ (hρEq i hi).symm),
              hd.eval_reindex (fun i hi ↦ (hχEq i hi).symm), internalGodelBinaryValue_fin]
        · obtain ⟨n, c, v, hc, hv, hD, rfl⟩ := ih x hx
          let o : V := (i.val : V)
          have ho : o ∈ (5 : V) := (mem_natCast_iff_exists_fin 5 _).mpr ⟨i, rfl⟩
          refine ⟨n, internalGodelUnary o c, v, isInternalGodelExpression_unary_iff.mpr ⟨ho, hc⟩,
            hv, ?_, ?_⟩
          · rw [internalGodelExpressionDepth_unary]
            exact depth_succ_mono (internalGodelExpressionDepth_mem_omega hc) hj hD
          · rw [internalGodelEval_unary, internalGodelUnaryValue_fin]
    exact hAll k hk B
  · rintro ⟨n, c, v, hc, hv, hD, rfl⟩
    have hInput := internalGodelInputAssignment_valid hv
    apply depth_stage_mono (internalGodelExpressionDepth_mem_omega hc) hk hD
    apply internalGodelEval_mem_closureStage_expressionDepth hc
    intro i hi
    exact range_subset_of_mem_function hInput.2 _ (value_mem_range hInput.2 hi)

end
end FFL.FirstOrder.SetTheory

/-! ### LevyGodelClosureComplexity -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n m : ℕ}

private theorem closureMatrixConj_bounded (p : Fin m → Semiformula ℒₛₑₜ ξ n)
    (hp : ∀ i, IsMembershipBounded (p i)) : IsMembershipBounded (Matrix.conj p) := by
  induction m with
  | zero => exact .verum
  | succ m ih => exact .and (hp 0) (ih (fun i ↦ p i.succ) (fun i ↦ hp i.succ))

private theorem closureMatrixDisj_bounded (p : Fin m → Semiformula ℒₛₑₜ ξ n)
    (hp : ∀ i, IsMembershipBounded (p i)) : IsMembershipBounded (Matrix.disj p) := by
  induction m with
  | zero => exact .falsum
  | succ m ih => exact .or (hp 0) (ih (fun i ↦ p i.succ) (fun i ↦ hp i.succ))

/-- An intrinsic bounded name for native omega: its members are naturals,
it contains zero, and it is closed under the actual successor graph. -/
def boundedOmegaGraph (W : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall W (boundedNaturalGraph #0) ⋏
    (membershipBex W (boundedNumeralGraph 0 #0) ⋏
      membershipBall W (membershipBex (Rew.bShift W) (boundedInsertGraph #0 #1 #1)))

theorem boundedOmegaGraph_membershipBounded (W : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedOmegaGraph W) :=
  .and (.ball W (boundedNaturalGraph_membershipBounded #0))
    (.and (.bex W (boundedNumeralGraph_membershipBounded 0 #0))
      (.ball W (.bex _ (boundedInsertGraph_membershipBounded _ _ _))))

/-- Membership in one simultaneous primitive closure step. Every input
is bounded by the previous stage; the primitive selector is fixed finite syntax. -/
def boundedGodelClosureMember (S z : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  .rel Language.Set.Rel.mem ![z, S] ⋎
    (membershipBex S (membershipBex (Rew.bShift S)
      (Matrix.disj fun i : Fin 5 ↦ boundedGodelBinaryGraph i (boundedLiftTerm 2 z) #1 #0)) ⋎
    membershipBex S
      (Matrix.disj fun i : Fin 5 ↦ boundedGodelUnaryGraph i (Rew.bShift z) #0))

theorem boundedGodelClosureMember_membershipBounded (S z : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelClosureMember S z) :=
  .or (.rel _ _) (.or
    (.bex S (.bex _ (closureMatrixDisj_bounded _
      (fun i ↦ boundedGodelBinaryGraph_membershipBounded i _ _ _))))
    (.bex S (closureMatrixDisj_bounded _
      (fun i ↦ boundedGodelUnaryGraph_membershipBounded i _ _))))

/-- Exact equality to a simultaneous step is Delta-zero. Besides excluding
junk outputs, it requires every primitive result on every old input tuple. -/
def boundedGodelClosureStepGraph (T S : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall T (boundedGodelClosureMember (Rew.bShift S) #0) ⋏
    (membershipBall S (.rel Language.Set.Rel.mem ![#0, Rew.bShift T]) ⋏
      ((Matrix.conj fun i : Fin 5 ↦ membershipBall S (membershipBall (Rew.bShift S)
        (membershipBex (boundedLiftTerm 2 T) (boundedGodelBinaryGraph i #0 #2 #1)))) ⋏
      (Matrix.conj fun i : Fin 5 ↦ membershipBall S
        (membershipBex (Rew.bShift T) (boundedGodelUnaryGraph i #0 #1)))))

theorem boundedGodelClosureStepGraph_membershipBounded (T S : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelClosureStepGraph T S) :=
  .and (.ball T (boundedGodelClosureMember_membershipBounded _ _))
    (.and (.ball S (.rel _ _)) (.and
      (closureMatrixConj_bounded _ (fun i ↦ .ball S (.ball _
        (.bex _ (boundedGodelBinaryGraph_membershipBounded i _ _ _)))))
      (closureMatrixConj_bounded _ (fun i ↦ .ball S
        (.bex _ (boundedGodelUnaryGraph_membershipBounded i _ _))))))

section Semantics
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedOmegaGraph (W : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedOmegaGraph W) ↔ W.val e ε = (ω : V) := by
  have hRaw : Semiformula.Eval (M := V) e ε (boundedOmegaGraph W) ↔
      (∀ x ∈ W.val e ε, x ∈ (ω : V)) ∧
        (∃ x ∈ W.val e ε, x = (0 : V)) ∧
        ∀ x ∈ W.val e ε, ∃ y ∈ W.val e ε, y = succ x := by
    simp only [boundedOmegaGraph, LogicalConnective.HomClass.map_and,
      eval_membershipBall, eval_membershipBex, eval_boundedNaturalGraph_iff,
      eval_boundedNumeralGraph_iff, eval_boundedInsertGraph_iff,
      Semiterm.val_bShift, Semiterm.val_bvar]
    rfl
  rw [hRaw]
  constructor
  · rintro ⟨hSub, ⟨z, hz, rfl⟩, hSucc⟩
    apply subset_antisymm hSub
    apply naturalNumber_induction (P := fun x ↦ x ∈ W.val e ε) (by zdef) hz
    intro x _ hx
    obtain ⟨y, hy, rfl⟩ := hSucc x hx
    exact hy
  · intro h
    rw [h]
    exact ⟨fun _ hx ↦ hx, ⟨0, zero_mem_ω, rfl⟩,
      fun x hx ↦ ⟨succ x, ω_succ_closed hx, rfl⟩⟩

theorem eval_boundedGodelClosureMember (S z : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelClosureMember S z) ↔
      IsGodelClosureStepMember (S.val e ε) (z.val e ε) := by
  have hLift (a b : V) :
      (boundedLiftTerm 2 z).val (b :> a :> e) ε = z.val e ε :=
    eval_boundedLiftTerm 2 ![b, a] e ε z
  simp only [boundedGodelClosureMember, IsGodelClosureStepMember,
    IsGodelBinaryOutput, IsGodelUnaryOutput, LogicalConnective.HomClass.map_or,
    eval_membershipBex, Matrix.disj_hom_prop, eval_boundedGodelBinaryGraph,
    eval_boundedGodelUnaryGraph, hLift, Semiterm.val_bShift, Semiterm.val_bvar,
    Semiformula.eval_rel₂]
  rfl


theorem eval_boundedGodelClosureStepGraph (T S : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelClosureStepGraph T S) ↔
      T.val e ε = godelClosureStep (S.val e ε) := by
  have hLift (a b : V) :
      (boundedLiftTerm 2 T).val (b :> a :> e) ε = T.val e ε :=
    eval_boundedLiftTerm 2 ![b, a] e ε T
  have hBinary (i : Fin 5) : Semiformula.Eval (M := V) e ε
      (membershipBall S (membershipBall (Rew.bShift S)
        (membershipBex (boundedLiftTerm 2 T) (boundedGodelBinaryGraph i #0 #2 #1)))) ↔
      ∀ a ∈ S.val e ε, ∀ b ∈ S.val e ε,
        godelBinaryOperation i a b ∈ T.val e ε := by
    simp [eval_membershipBall, eval_membershipBex, eval_boundedGodelBinaryGraph,
      hLift, Matrix.cons_val_one]
  have hUnary (i : Fin 5) : Semiformula.Eval (M := V) e ε
      (membershipBall S (membershipBex (Rew.bShift T) (boundedGodelUnaryGraph i #0 #1))) ↔
      ∀ a ∈ S.val e ε, godelUnaryOperation i a ∈ T.val e ε := by
    simp [eval_membershipBall, eval_membershipBex, eval_boundedGodelUnaryGraph,
      Matrix.cons_val_one]
  have hRaw : Semiformula.Eval (M := V) e ε (boundedGodelClosureStepGraph T S) ↔
      (∀ z ∈ T.val e ε, IsGodelClosureStepMember (S.val e ε) z) ∧
      (∀ z ∈ S.val e ε, z ∈ T.val e ε) ∧
      (∀ i : Fin 5, ∀ a ∈ S.val e ε, ∀ b ∈ S.val e ε,
        godelBinaryOperation i a b ∈ T.val e ε) ∧
      ∀ i : Fin 5, ∀ a ∈ S.val e ε, godelUnaryOperation i a ∈ T.val e ε := by
    simp only [boundedGodelClosureStepGraph, LogicalConnective.HomClass.map_and,
      Matrix.conj_hom_prop, hBinary, hUnary, eval_membershipBall,
      eval_boundedGodelClosureMember, Semiterm.val_bShift, Semiterm.val_bvar,
      Semiformula.eval_rel₂]
    rfl
  rw [hRaw, mem_ext_iff]
  constructor
  · rintro ⟨hOut, hOld, hBinary, hUnary⟩ z
    rw [mem_godelClosureStep]
    refine ⟨hOut z, ?_⟩
    intro hz
    rcases hz with hz | ⟨a, ha, b, hb, i, rfl⟩ | ⟨a, ha, i, rfl⟩
    · exact hOld z hz
    · exact hBinary i a ha b hb
    · exact hUnary i a ha
  · intro h
    refine ⟨fun z hz ↦ mem_godelClosureStep.mp ((h z).mp hz), ?_, ?_, ?_⟩
    · intro z hz
      exact (h z).mpr (subset_godelClosureStep _ z hz)
    · intro i a ha b hb
      exact (h _).mpr (godelBinaryOperation_mem_step i ha hb)
    · intro i a ha
      exact (h _).mpr (godelUnaryOperation_mem_step i ha)

end Semantics

/-- A whole native-omega history, with explicit omega and range bounds.
Only members of these sets are used to check the initial and next stages. -/
def boundedGodelClosureHistoryGraph (f X W R : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedFunctionGraph f W R ⋏
    (membershipBex W (boundedNumeralGraph 0 #0 ⋏
      boundedValueGraph (Rew.bShift X) (Rew.bShift f) #0) ⋏
    membershipBall W (membershipBex (Rew.bShift W)
      (boundedInsertGraph #0 #1 #1 ⋏
        membershipBex (boundedLiftTerm 2 R)
          (boundedValueGraph #0 (boundedLiftTerm 3 f) #2 ⋏
            membershipBex (boundedLiftTerm 3 R)
              (boundedValueGraph #0 (boundedLiftTerm 4 f) #2 ⋏
                boundedGodelClosureStepGraph #0 #1)))))

theorem boundedGodelClosureHistoryGraph_membershipBounded
    (f X W R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelClosureHistoryGraph f X W R) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.and (.bex W (.and (boundedNumeralGraph_membershipBounded 0 #0)
      (boundedValueGraph_membershipBounded _ _ _)))
      (.ball W (.bex _ (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.bex _ (.and (boundedValueGraph_membershipBounded _ _ _)
          (.bex _ (.and (boundedValueGraph_membershipBounded _ _ _)
            (boundedGodelClosureStepGraph_membershipBounded _ _)))))))))

/-- The bounded part of the whole-hull graph. The explicit range is
both the history's value bound and the argument of its final union. -/
def boundedGodelClosureWitnessGraph (Y X W R f : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedOmegaGraph W ⋏ (boundedRangeGraph R f ⋏
    (boundedGodelClosureHistoryGraph f X W R ⋏ boundedSUnionGraph Y R))

theorem boundedGodelClosureWitnessGraph_membershipBounded
    (Y X W R f : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelClosureWitnessGraph Y X W R f) :=
  .and (boundedOmegaGraph_membershipBounded _)
    (.and (boundedRangeGraph_membershipBounded _ _)
      (.and (boundedGodelClosureHistoryGraph_membershipBounded _ _ _ _)
        (boundedSUnionGraph_membershipBounded _ _)))

/-- One fixed formula for the whole simultaneous Gödel hull. Its only
unbounded witnesses are omega, the range, and the complete history graph. -/
def godelClosureFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ (∃¹ (∃¹ (boundedGodelClosureWitnessGraph #3 #4 #2 #1 #0)))

section HistorySemantics
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedGodelClosureHistoryGraph (f X W R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) (hW : W.val e ε = (ω : V)) :
    Semiformula.Eval (M := V) e ε (boundedGodelClosureHistoryGraph f X W R) ↔
      f.val e ε ∈ R.val e ε ^ (ω : V) ∧
        (f.val e ε) ‘ (0 : V) = X.val e ε ∧
        ∀ m ∈ (ω : V), (f.val e ε) ‘ (succ m) =
          godelClosureStep ((f.val e ε) ‘ m) := by
  have hLift2 (a b : V) :
      (boundedLiftTerm 2 R).val (b :> a :> e) ε = R.val e ε :=
    eval_boundedLiftTerm 2 ![b, a] e ε R
  have hLift3 (a b c : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 3 t).val (c :> b :> a :> e) ε = t.val e ε :=
    eval_boundedLiftTerm 3 ![c, b, a] e ε t
  have hLift4 (a b c d : V) :
      (boundedLiftTerm 4 f).val (d :> c :> b :> a :> e) ε = f.val e ε :=
    eval_boundedLiftTerm 4 ![d, c, b, a] e ε f
  have hRaw : Semiformula.Eval (M := V) e ε (boundedGodelClosureHistoryGraph f X W R) ↔
      f.val e ε ∈ R.val e ε ^ W.val e ε ∧
      (∃ z ∈ W.val e ε, z = (0 : V) ∧ X.val e ε = (f.val e ε) ‘ z) ∧
      ∀ m ∈ W.val e ε, ∃ s ∈ W.val e ε, s = succ m ∧
        ∃ a ∈ R.val e ε, a = (f.val e ε) ‘ m ∧
          ∃ b ∈ R.val e ε, b = (f.val e ε) ‘ s ∧ b = godelClosureStep a := by
    simp only [boundedGodelClosureHistoryGraph, LogicalConnective.HomClass.map_and,
      eval_boundedFunctionGraph_iff, eval_membershipBex, eval_membershipBall,
      eval_boundedNumeralGraph_iff, eval_boundedValueGraph_iff,
      eval_boundedInsertGraph_iff, eval_boundedGodelClosureStepGraph,
      Semiterm.val_bShift, Semiterm.val_bvar, hLift2, hLift3, hLift4]
    rfl
  rw [hRaw, hW]
  constructor
  · rintro ⟨hf, ⟨z, hz, rfl, hZero⟩, hNext⟩
    refine ⟨hf, hZero.symm, ?_⟩
    intro m hm
    obtain ⟨s, hs, rfl, a, ha, rfl, b, hb, rfl, hStep⟩ := hNext m hm
    exact hStep
  · rintro ⟨hf, hZero, hNext⟩
    refine ⟨hf, ⟨0, zero_mem_ω, rfl, hZero.symm⟩, ?_⟩
    intro m hm
    exact ⟨succ m, ω_succ_closed hm, rfl,
      (f.val e ε) ‘ m, range_subset_of_mem_function hf _ (value_mem_range hf hm), rfl,
      (f.val e ε) ‘ (succ m),
        range_subset_of_mem_function hf _ (value_mem_range hf (ω_succ_closed hm)), rfl, hNext m hm⟩

theorem eval_boundedGodelClosureWitnessGraph (Y X W R f : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelClosureWitnessGraph Y X W R f) ↔
      W.val e ε = (ω : V) ∧ R.val e ε = range (f.val e ε) ∧
        (f.val e ε ∈ R.val e ε ^ (ω : V) ∧
          (f.val e ε) ‘ (0 : V) = X.val e ε ∧
          ∀ m ∈ (ω : V), (f.val e ε) ‘ (succ m) =
            godelClosureStep ((f.val e ε) ‘ m)) ∧
        Y.val e ε = ⋃ˢ (R.val e ε) := by
  simp only [boundedGodelClosureWitnessGraph, LogicalConnective.HomClass.map_and,
    eval_boundedOmegaGraph, eval_boundedRangeGraph_iff, eval_boundedSUnionGraph_iff]
  constructor
  · rintro ⟨hW, hR, hHistory, hY⟩
    exact ⟨hW, hR, (eval_boundedGodelClosureHistoryGraph f X W R e ε hW).mp hHistory, hY⟩
  · rintro ⟨hW, hR, hHistory, hY⟩
    exact ⟨hW, hR, (eval_boundedGodelClosureHistoryGraph f X W R e ε hW).mpr hHistory, hY⟩

/-- Exact semantics of the fixed literal formula, including arbitrary
native omega indices in a possibly nonstandard ambient model. -/
theorem eval_godelClosureFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε godelClosureFormula ↔ e 0 = godelClosure (e 1) := by
  have hRaw : Semiformula.Eval (M := V) e ε godelClosureFormula ↔
      ∃ W R f : V, W = (ω : V) ∧ R = range f ∧
        (f ∈ R ^ (ω : V) ∧ f ‘ (0 : V) = e 1 ∧
          ∀ m ∈ (ω : V), f ‘ (succ m) = godelClosureStep (f ‘ m)) ∧
        e 0 = ⋃ˢ R := by
    simp only [godelClosureFormula, Semiformula.eval_ex,
      eval_boundedGodelClosureWitnessGraph, Semiterm.val_bvar]
    rfl
  rw [hRaw]
  constructor
  · rintro ⟨W, R, f, hW, rfl, ⟨hf, hZero, hNext⟩, hY⟩
    have hIteration : IsOmegaClassIteration godelClosureStep (e 1) f :=
      ⟨IsFunction.of_mem hf, domain_eq_of_mem_function hf, hZero, hNext⟩
    have hfEq := hIteration.unique (godelClosureStages_spec (e 1))
    rw [hfEq] at hY
    exact hY
  · intro hY
    let f := godelClosureStages (e 1)
    have hSpec := godelClosureStages_spec (e 1)
    let := hSpec.1
    have hf : f ∈ range f ^ (ω : V) := by
      rw [← hSpec.2.1]
      exact IsFunction.mem_function f
    exact ⟨ω, range f, f, rfl, rfl, ⟨hf, hSpec.2.2.1, hSpec.2.2.2⟩, hY⟩

end HistorySemantics

universe v

theorem godelClosureFormula_sigmaOne : IsLevyFormula.{0, v} 𝚺 1 godelClosureFormula := by
  have hBound : IsMembershipBounded
      (boundedGodelClosureWitnessGraph (#3 : Semiterm ℒₛₑₜ Empty 5) #4 #2 #1 #0) :=
    boundedGodelClosureWitnessGraph_membershipBounded _ _ _ _ _
  exact (IsLevyFormula.of_bounded 𝚷 hBound).sigma.exs.exs

theorem godelClosureFormula_singleValued : ZFFormulaSingleValued.{0, v} godelClosureFormula := by
  intro V _ _ _ e ε y z hy hz
  have hyEq := (eval_godelClosureFormula (y :> e) ε).mp hy
  have hzEq := (eval_godelClosureFormula (z :> e) ε).mp hz
  exact hyEq.trans hzEq.symm

theorem godelClosureFormula_total : ZFFormulaTotal.{0, v} godelClosureFormula := by
  intro V _ _ _ e ε
  refine ⟨godelClosure (e 0), ?_⟩
  exact (eval_godelClosureFormula (godelClosure (e 0) :> e) ε).mpr rfl

/-- The graph has both uniform complexity classifications. This does not
assert that a whole hull belongs to an arbitrary limit constructible stage. -/
theorem godelClosureFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 godelClosureFormula ∧ IsLevyFormula.{0, v} 𝚷 1 godelClosureFormula :=
  godelClosureFormula_sigmaOne.graph_isDelta
    godelClosureFormula_singleValued godelClosureFormula_total

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelPermutationPresentations -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Apply a certified finite operation to selected components of a fixed
fresh prefix, then erase that prefix from the old body's environment.
The old native arity and the body are unrestricted native objects. -/
theorem IsInternalSetBoundedFunctionCertificate.eliminate_prefix {k l : ℕ} {F : V → V}
    (C : IsInternalSetBoundedFunctionCertificate (k : V) F)
    (σ : Fin k → Fin l) {X n p : V}
    (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ q, IsInternalBoundedFormula X (internalSetNativeContext l n) q ∧
      ∀ M ε v, IsTransitive M → IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
        ε ∈ M ^ X → IsInternalAssignment M n v →
        ∀ w : Fin l → V, (∀ i, w i ∈ M) →
          (InternalSetEval M X ε (internalAssignmentPrefix M n w v) q ↔
            InternalSetEval M X ε
              (assignmentPrepend M n (F (quoteNativeTuple (fun i ↦ w (σ i)))) v) p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive _ hp.formula.context_mem_omega _ (mem_succ_self n)
  let T : Fin k → V := fun i ↦ internalSetBvar (((σ i).val : ℕ) : V)
  have hT : ∀ i, IsInternalSetTerm X (internalSetNativeContext l n) (T i) :=
    fun i ↦ isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn l, internalSetNativeContext_prefixIndex hn (σ i)⟩
  have hMap := quoteNativeTuple_mem_function T (fun i ↦ mem_internalSetTerms.mpr (hT i))
  have hLift := internalSetBoundedBodyLift_bounded hn hp l
  obtain ⟨q, hq⟩ := C.eliminate hMap hLift
  refine ⟨q, hq.1, ?_⟩
  intro M ε v hM hC hε hv w hw
  have hPref := internalAssignmentPrefix_valid hv hw
  have hE := hq.2 M ε _ hM hC hε hPref
  rw [internalSetSubstitutionValues_quoteNativeTuple T hT hε hPref] at hE
  have he : (fun i ↦ internalSetTermValue ε (internalAssignmentPrefix M n w v) (T i)) =
      (fun i ↦ w (σ i)) := by
    funext i
    rw [internalSetTermValue_bvar, internalAssignmentPrefix_value hv hw]
  rw [he] at hE
  have hResult := C.value_mem hM hC
    (quoteNativeTuple_mem_function (fun i ↦ w (σ i)) (fun i ↦ hw (σ i)))
  exact hE.trans (internalSetEval_boundedBodyLift hp.formula hε hv hResult hw)

private theorem closed_pair {M x y : V}
    (hC : IsClosedUnderGodelOperations (fun a ↦ a ∈ M)) (hx : x ∈ M) (hy : y ∈ M) :
    (⟨x, y⟩ₖ : V) ∈ M := by
  have h := hC.doubleton (hC.doubleton hx hx) (hC.doubleton hx hy)
  have he : doubleton (doubleton x x) (doubleton x y) = (⟨x, y⟩ₖ : V) := by
    unfold kpair
    rw [pair_eq_doubleton, pair_eq_doubleton]
    rfl
  exact he ▸ h

private theorem components_mem {M x y : V}
    (hM : IsTransitive M) (hxy : (⟨x, y⟩ₖ : V) ∈ M) : x ∈ M ∧ y ∈ M := by
  have hd : doubleton x y ∈ (⟨x, y⟩ₖ : V) := by simp [kpair, ← pair_eq_doubleton]
  have hD := hM.transitive _ hxy _ hd
  exact ⟨hM.transitive _ hD _ (by simp), hM.transitive _ hD _ (by simp)⟩

/-- Converse enumerates only genuine input pairs and substitutes the
reversed pair by the full native pair certificate. -/
theorem internalGodelInversePresentation :
    InternalSetBoundedOperationPresentation (1 : V) (fun w ↦ inverse (w ‘ (0 : V))) := by
  apply InternalSetBoundedOperationPresentation.of_bex
  · intro M w _hM hC hw
    exact hC.inverse (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (0 : V) ∈
      (1 : V))))
  · intro X n t p ht hp
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (1 : V))))
    let σ : Fin 2 → Fin 2 := ![1, 0]
    obtain ⟨r, hr, hREval⟩ := internalGodelKPairFunctionCertificate.eliminate_prefix σ hp
    obtain ⟨q, hq, hEval⟩ := exists_internalSetBoundedPairRows ht0 hr
    refine ⟨q, hq, ?_⟩
    intro M ε v hM hC hε hv
    have heBody (x y : V) (hx : x ∈ M) (hy : y ∈ M) :
        InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y] v) r ↔
          InternalSetEval M X ε (assignmentPrepend M n (⟨y, x⟩ₖ : V) v) p := by
      have hW : ∀ i : Fin 2, (![x, y] : Fin 2 → V) i ∈ M :=
        Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i))
      have h := hREval M ε v hM hC hε hv ![x, y] hW
      have he : (fun i : Fin 2 ↦ (![x, y] : Fin 2 → V) (σ i)) = ![y, x] := by
        funext i
        exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
      rw [he] at h
      have h0 : (quoteNativeTuple ![y, x]) ‘ (0 : V) = y := quoteNativeTuple_value ![y, x] 0
      have h1 : (quoteNativeTuple ![y, x]) ‘ (1 : V) = x := quoteNativeTuple_value ![y, x] 1
      change _ ↔ InternalSetEval M X ε (assignmentPrepend M n
        (⟨(quoteNativeTuple ![y, x]) ‘ (0 : V), (quoteNativeTuple ![y,
          x]) ‘ (1 : V)⟩ₖ : V) v) p at h
      rw [h0, h1] at h
      exact h
    rw [hEval M ε v hM hε hv]
    change _ ↔ ∃ a ∈ M, a ∈ inverse ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∧ _
    rw [internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (1 : V))]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, hpr⟩
      exact ⟨⟨y, x⟩ₖ, closed_pair hC hy hx, mem_inverse_iff.mpr ⟨x, y, hxy, rfl⟩,
        (heBody x y hx hy).mp hpr⟩
    · rintro ⟨a, _ha, ha, hpa⟩
      obtain ⟨x, y, hxy, rfl⟩ := mem_inverse_iff.mp ha
      obtain ⟨hx, hy⟩ := components_mem hM (hM.transitive _ (ht0.value_mem hε hv) _ hxy)
      exact ⟨x, hx, y, hy, hxy, (heBody x y hx hy).mpr hpa⟩

private noncomputable def tripleOutput (cycle : Bool) (x y z : V) : V :=
  if cycle then ⟨⟨z, x⟩ₖ, y⟩ₖ else ⟨⟨x, z⟩ₖ, y⟩ₖ

/-- The two triple generators share the same bounded decomposition of
a left-nested triple. Only the certified output coordinate selection varies. -/
theorem internalGodelTriplePermutationPresentation (cycle : Bool) :
    InternalSetBoundedOperationPresentation (1 : V)
      (fun w ↦ if cycle then tripleCycle (w ‘ (0 : V)) else tripleSwap (w ‘ (0 : V))) := by
  have h0 : IsInternalSetBoundedFunctionCertificate (4 : V) (fun w : V ↦ w ‘ (0 : V)) :=
    .projection ((SetSyntaxQuotation.natCode_mem_iff 0 4).mpr (by decide))
  have h1 : IsInternalSetBoundedFunctionCertificate (4 : V) (fun w : V ↦ w ‘ (1 : V)) :=
    .projection ((SetSyntaxQuotation.natCode_mem_iff 1 4).mpr (by decide))
  have h3 : IsInternalSetBoundedFunctionCertificate (4 : V) (fun w : V ↦ w ‘ (3 : V)) :=
    .projection ((SetSyntaxQuotation.natCode_mem_iff 3 4).mpr (by decide))
  have D : IsInternalSetBoundedFunctionCertificate (4 : V)
      (fun w ↦ tripleOutput cycle (w ‘ (0 : V)) (w ‘ (1 : V)) (w ‘ (3 : V))) := by
    cases cycle
    · exact (h0.kpair h3).kpair h1
    · exact (h3.kpair h0).kpair h1
  apply InternalSetBoundedOperationPresentation.of_bex
  · intro M w _hM hC hw
    have hw0 := range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (0 : V) ∈ (1 : V)))
    cases cycle
    · exact hC.tripleSwap hw0
    · exact hC.tripleCycle hw0
  · intro X n t p ht hp
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (1 : V))))
    have hn := ht0.1
    have hz : IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (0 : V)) :=
      isInternalSetTerm_bvar_iff.mpr
        ⟨internalSetNativeContext_mem_omega hn 2,
          internalSetNativeContext_prefixIndex hn (0 : Fin 2)⟩
    obtain ⟨r, hr, hREval⟩ := D.eliminate_prefix (fun i : Fin 4 ↦ i) hp
    obtain ⟨s, hs, hSEval⟩ := exists_internalSetBoundedPairComponents hz hr
    obtain ⟨q, hq, hEval⟩ := exists_internalSetBoundedPairRows ht0 hs
    refine ⟨q, hq, ?_⟩
    intro M ε v hM hC hε hv
    have heBody (x y u z : V) (hx : x ∈ M) (hy : y ∈ M) (hu : u ∈ M) (hzM : z ∈ M) :
        InternalSetEval M X ε
          (internalAssignmentPrefix M (internalSetNativeContext 2 n) ![x, y]
            (internalAssignmentPrefix M n ![u, z] v)) r ↔
          InternalSetEval M X ε (assignmentPrepend M n (tripleOutput cycle x y z) v) p := by
      have hW : ∀ i : Fin 4, (![x, y, u, z] : Fin 4 → V) i ∈ M :=
        Fin.cases hx (Fin.cases hy (Fin.cases hu (Fin.cases hzM (fun i ↦ Fin.elim0 i))))
      have h := hREval M ε v hM hC hε hv ![x, y, u, z] hW
      have h0v : (quoteNativeTuple ![x, y, u, z]) ‘ (0 : V) = x := quoteNativeTuple_value ![x, y,
        u, z] 0
      have h1v : (quoteNativeTuple ![x, y, u, z]) ‘ (1 : V) = y := quoteNativeTuple_value ![x, y,
        u, z] 1
      have h3v : (quoteNativeTuple ![x, y, u, z]) ‘ (3 : V) = z := quoteNativeTuple_value ![x, y,
        u, z] 3
      change _ ↔ InternalSetEval M X ε (assignmentPrepend M n
        (tripleOutput cycle ((quoteNativeTuple ![x, y, u, z]) ‘ (0 : V))
          ((quoteNativeTuple ![x, y, u, z]) ‘ (1 : V)) ((quoteNativeTuple ![x, y, u,
            z]) ‘ (3 : V))) v) p at h
      rw [h0v, h1v, h3v] at h
      simpa only [internalAssignmentPrefix, internalSetNativeContext,
        Matrix.cons_val_zero, Matrix.cons_val_succ] using h
    have heComponents (u z : V) (hu : u ∈ M) (hzM : z ∈ M) :
        InternalSetEval M X ε (internalAssignmentPrefix M n ![u, z] v) s ↔
          ∃ x ∈ M, ∃ y ∈ M, u = ⟨x, y⟩ₖ ∧
            InternalSetEval M X ε (assignmentPrepend M n (tripleOutput cycle x y z) v) p := by
      have hW : ∀ i : Fin 2, (![u, z] : Fin 2 → V) i ∈ M :=
        Fin.cases hu (Fin.cases hzM (fun i ↦ Fin.elim0 i))
      rw [hSEval M ε _ hM hε (internalAssignmentPrefix_valid hv hW), internalSetTermValue_bvar]
      have hZero := internalAssignmentPrefix_value hv hW (0 : Fin 2)
      change (internalAssignmentPrefix M n ![u, z] v) ‘ (0 : V) = u at hZero
      rw [hZero]
      apply exists_congr
      intro x
      apply and_congr_right
      intro hx
      apply exists_congr
      intro y
      apply and_congr_right
      intro hy
      exact and_congr Iff.rfl (heBody x y u z hx hy hu hzM)
    rw [hEval M ε v hM hε hv]
    change _ ↔ ∃ a ∈ M, a ∈
      (if cycle then tripleCycle ((internalSetSubstitutionValues M ε v t) ‘ (0 : V))
      else tripleSwap ((internalSetSubstitutionValues M ε v t) ‘ (0 : V))) ∧ _
    rw [internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (1 : V))]
    constructor
    · rintro ⟨u, hu, z, hzM, huz, hps⟩
      obtain ⟨x, hx, y, hy, hU, hpa⟩ := (heComponents u z hu hzM).mp hps
      have hxyz : ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ internalSetTermValue ε v (t ‘ (0 : V)) := hU ▸ huz
      have hOutM : tripleOutput cycle x y z ∈ M := by
        cases cycle
        · exact closed_pair hC (closed_pair hC hx hzM) hy
        · exact closed_pair hC (closed_pair hC hzM hx) hy
      refine ⟨tripleOutput cycle x y z, hOutM, ?_, hpa⟩
      cases cycle
      · exact mem_tripleSwap_iff.mpr ⟨x, y, z, hxyz, rfl⟩
      · exact mem_tripleCycle_iff.mpr ⟨x, y, z, hxyz, rfl⟩
    · rintro ⟨a, _ha, ha, hpa⟩
      have hData : ∃ x y z, ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ internalSetTermValue ε v (t ‘ (0 : V)) ∧
          a = tripleOutput cycle x y z := by
        cases cycle
        · exact mem_tripleSwap_iff.mp ha
        · exact mem_tripleCycle_iff.mp ha
      obtain ⟨x, y, z, hxyz, rfl⟩ := hData
      obtain ⟨hu, hzM⟩ := components_mem hM (hM.transitive _ (ht0.value_mem hε hv) _ hxyz)
      obtain ⟨hx, hy⟩ := components_mem hM hu
      exact ⟨⟨x, y⟩ₖ, hu, z, hzM, hxyz,
        (heComponents ⟨x, y⟩ₖ z hu hzM).mpr ⟨x, hx, y, hy, rfl, hpa⟩⟩

theorem internalGodelTripleCyclePresentation :
    InternalSetBoundedOperationPresentation (1 : V) (fun w ↦ tripleCycle (w ‘ (0 : V))) :=
  internalGodelTriplePermutationPresentation true

theorem internalGodelTripleSwapPresentation :
    InternalSetBoundedOperationPresentation (1 : V) (fun w ↦ tripleSwap (w ‘ (0 : V))) :=
  internalGodelTriplePermutationPresentation false

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelProductPresentations -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem product_pair_mem {M x y : V}
    (hC : IsClosedUnderGodelOperations (fun a ↦ a ∈ M)) (hx : x ∈ M) (hy : y ∈ M) :
    (⟨x, y⟩ₖ : V) ∈ M := by
  have h := hC.doubleton (hC.doubleton hx hx) (hC.doubleton hx hy)
  have he : doubleton (doubleton x x) (doubleton x y) = (⟨x, y⟩ₖ : V) := by
    unfold kpair
    rw [pair_eq_doubleton, pair_eq_doubleton]
    rfl
  exact he ▸ h

/-- Product elements are obtained by two bounded enumerations and the
genuine native Kuratowski-pair body transformer. -/
theorem internalGodelProdPresentation :
    InternalSetBoundedOperationPresentation (2 : V)
      (fun w : V ↦ (w ‘ (0 : V)) ×ˢ (w ‘ (1 : V))) := by
  apply InternalSetBoundedOperationPresentation.of_bex
  · intro M w _hM hC hw
    exact hC.prod
      (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (0 : V) ∈ (2 : V))))
      (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (1 : V) ∈ (2 : V))))
  · intro X n t p ht hp
    have hn : n ∈ (ω : V) :=
      IsOrdinal.ω.transitive _ hp.formula.context_mem_omega _ (mem_succ_self n)
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (2 : V))))
    have ht1 : IsInternalSetTerm X n (t ‘ (1 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (1 : V) ∈ (2 : V))))
    let T : Fin 2 → V := ![internalSetBvar (1 : V), internalSetBvar (0 : V)]
    have hTT : ∀ i, IsInternalSetTerm X (internalSetNativeContext 2 n) (T i) := by
      intro i
      refine Fin.cases ?_ (Fin.cases ?_ (fun j ↦ Fin.elim0 j)) i
      · exact isInternalSetTerm_bvar_iff.mpr
          ⟨internalSetNativeContext_mem_omega hn 2,
            internalSetNativeContext_prefixIndex hn (1 : Fin 2)⟩
      · exact isInternalSetTerm_bvar_iff.mpr
          ⟨internalSetNativeContext_mem_omega hn 2,
            internalSetNativeContext_prefixIndex hn (0 : Fin 2)⟩
    have hT := quoteNativeTuple_mem_function T (fun i ↦ mem_internalSetTerms.mpr (hTT i))
    have hLift := internalSetBoundedBodyLift_bounded hn hp 2
    obtain ⟨q, hq⟩ := internalGodelKPairFunctionCertificate.eliminate hT hLift
    have hInner := hq.1.bex ht1.shift
    refine ⟨internalSetMembershipBex (t ‘ (0 : V))
      (internalSetMembershipBex (internalSetTermShift (t ‘ (1 : V))) q),
      hInner.bex ht0, ?_⟩
    intro M ε v hM hC hε hv
    have hPair (x y : V) (hx : x ∈ M) (hy : y ∈ M) :
        InternalSetEval M X ε
          (assignmentPrepend M (succ n) y (assignmentPrepend M n x v)) q ↔
        InternalSetEval M X ε (assignmentPrepend M n (⟨x, y⟩ₖ : V) v) p := by
      have hw : ∀ i : Fin 2, (![y, x] : Fin 2 → V) i ∈ M :=
        Fin.cases hy (Fin.cases hx (fun j ↦ Fin.elim0 j))
      have hPref := internalAssignmentPrefix_valid hv hw
      have hE := hq.2 M ε _ hM hC hε hPref
      rw [internalSetSubstitutionValues_quoteNativeTuple T hTT hε hPref] at hE
      have hTerms : (fun i : Fin 2 ↦ internalSetTermValue ε
          (internalAssignmentPrefix M n ![y, x] v) (T i)) = ![x, y] := by
        funext i
        refine Fin.cases ?_ (Fin.cases ?_ (fun j ↦ Fin.elim0 j)) i
        · change internalSetTermValue ε (internalAssignmentPrefix M n ![y, x] v)
            (internalSetBvar (1 : V)) = x
          rw [internalSetTermValue_bvar]
          exact internalAssignmentPrefix_value hv hw (1 : Fin 2)
        · change internalSetTermValue ε (internalAssignmentPrefix M n ![y, x] v)
            (internalSetBvar (0 : V)) = y
          rw [internalSetTermValue_bvar]
          exact internalAssignmentPrefix_value hv hw (0 : Fin 2)
      rw [hTerms] at hE
      have hZero : (quoteNativeTuple ![x, y]) ‘ (0 : V) = x := quoteNativeTuple_value ![x, y] 0
      have hOne : (quoteNativeTuple ![x, y]) ‘ (1 : V) = y := quoteNativeTuple_value ![x, y] 1
      change InternalSetEval M X ε (internalAssignmentPrefix M n ![y, x] v) q ↔
        InternalSetEval M X ε (assignmentPrepend M (internalSetNativeContext 2 n)
          (⟨(quoteNativeTuple ![x, y]) ‘ (0 : V), (quoteNativeTuple ![x, y]) ‘ (1 : V)⟩ₖ : V)
          (internalAssignmentPrefix M n ![y, x] v)) (internalSetBoundedBodyLift 2 X n p) at hE
      rw [hZero, hOne] at hE
      have hB := internalSetEval_boundedBodyLift (k := 2) (w := ![y, x])
        hp.formula hε hv (product_pair_mem hC hx hy) hw
      have hBoth := hE.trans hB
      simpa only [internalAssignmentPrefix, internalSetNativeContext,
        Matrix.cons_val_zero, Matrix.cons_val_succ] using hBoth
    have hExpand : InternalSetEval M X ε v
        (internalSetMembershipBex (t ‘ (0 : V))
          (internalSetMembershipBex (internalSetTermShift (t ‘ (1 : V))) q)) ↔
        ∃ x ∈ M, x ∈ internalSetTermValue ε v (t ‘ (0 : V)) ∧
          ∃ y ∈ M, y ∈ internalSetTermValue ε v (t ‘ (1 : V)) ∧
            InternalSetEval M X ε (assignmentPrepend M n (⟨x, y⟩ₖ : V) v) p := by
      rw [internalSetEval_membershipBex hv ht0 hInner.formula]
      apply exists_congr
      intro x
      apply and_congr_right
      intro hx
      apply and_congr_right
      intro _hxt
      rw [internalSetEval_membershipBex (hv.prepend hx) ht1.shift hq.1.formula,
        internalSetTermValue_shift ht1 hv hx]
      apply exists_congr
      intro y
      apply and_congr_right
      intro hy
      exact and_congr Iff.rfl (hPair x y hx hy)
    rw [hExpand]
    change _ ↔ ∃ a ∈ M, a ∈
      (internalSetSubstitutionValues M ε v t) ‘ (0 : V) ×ˢ
        (internalSetSubstitutionValues M ε v t) ‘ (1 : V) ∧
      InternalSetEval M X ε (assignmentPrepend M n a v) p
    rw [internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (2 : V)),
      internalSetSubstitutionValues_value ht hε hv (by simp : (1 : V) ∈ (2 : V))]
    constructor
    · rintro ⟨x, hx, hxt, y, hy, hyt, hp⟩
      exact ⟨⟨x, y⟩ₖ, product_pair_mem hC hx hy, kpair_mem_iff.mpr ⟨hxt, hyt⟩, hp⟩
    · rintro ⟨a, _ha, ha, hpa⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp ha
      exact ⟨x, hM.transitive _ (ht0.value_mem hε hv) _ hx, hx,
        y, hM.transitive _ (ht1.value_mem hε hv) _ hy, hy, hpa⟩

private def membershipPairFormula : Semisentence ℒₛₑₜ 1 :=
  boundedPairComponents #0 (.rel .mem ![#0, #1])

private theorem membershipPairFormula_bounded : IsMembershipBounded membershipPairFormula :=
  boundedPairComponents_membershipBounded _ (.rel _ _)

private noncomputable def membershipPairTest (X n z : V) : V :=
  internalSetBoundedInstantiateFormula X n membershipPairFormula ![z]

private theorem membershipPairTest_bounded {X n z : V}
    (hz : IsInternalSetTerm X n z) : IsInternalBoundedFormula X n (membershipPairTest X n z) :=
  internalSetBoundedInstantiateFormula_bounded membershipPairFormula_bounded hz.1
    (Fin.cases hz (fun i ↦ Fin.elim0 i))

private theorem membershipPairTest_eval {M X n ε v z : V}
    (hM : IsTransitive M) (hz : IsInternalSetTerm X n z)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (membershipPairTest X n z) ↔
      ∃ a b : V, internalSetTermValue ε v z = ⟨a, b⟩ₖ ∧ a ∈ b := by
  rw [membershipPairTest, internalSetEval_boundedInstantiateFormula hM
    membershipPairFormula_bounded (Fin.cases hz (fun i ↦ Fin.elim0 i)) hε hv,
    membershipPairFormula, eval_boundedPairComponents]
  rfl

/-- Membership-restricted product is product enumeration with a fixed
bounded pair-component test; the arbitrary native body remains unchanged. -/
theorem internalGodelMembershipRestrictionPresentation :
    InternalSetBoundedOperationPresentation (2 : V)
      (fun w : V ↦ membershipRestriction (w ‘ (0 : V)) (w ‘ (1 : V))) := by
  apply InternalSetBoundedOperationPresentation.of_bex
  · intro M w _hM hC hw
    exact hC.membershipRestriction
      (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (0 : V) ∈ (2 : V))))
      (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (1 : V) ∈ (2 : V))))
  · intro X n t p ht hp
    have hn : n ∈ (ω : V) :=
      IsOrdinal.ω.transitive _ hp.formula.context_mem_omega _ (mem_succ_self n)
    have hz : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) :=
      isInternalSetTerm_bvar_iff.mpr ⟨ω_succ_closed hn,
        internalSetNativeContext_prefixIndex hn (0 : Fin 1)⟩
    have hTest := membershipPairTest_bounded hz
    obtain ⟨q, hq, hEval⟩ := internalGodelProdPresentation.bex ht (hTest.and hp)
    refine ⟨q, hq, ?_⟩
    intro M ε v hM hC hε hv
    rw [hEval M ε v hM hC hε hv]
    have hBody (a : V) (ha : a ∈ M) :
        InternalSetEval M X ε (assignmentPrepend M n a v)
          (internalSetAnd (membershipPairTest X (succ n) (internalSetBvar (0 : V))) p) ↔
        (∃ x y : V, a = ⟨x, y⟩ₖ ∧ x ∈ y) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p := by
      rw [internalSetEval_and (hv.prepend ha) hTest.formula hp.formula,
        membershipPairTest_eval hM hz hε (hv.prepend ha),
        internalSetTermValue_bvar, assignmentPrepend_zero hv ha]
    constructor
    · rintro ⟨a, ha, hProd, hBoth⟩
      obtain ⟨⟨x, y, rfl, hxy⟩, hpa⟩ := (hBody a ha).mp hBoth
      exact ⟨⟨x, y⟩ₖ, ha, kpair_mem_membershipRestriction_iff.mpr
        ⟨(kpair_mem_iff.mp hProd).1, (kpair_mem_iff.mp hProd).2, hxy⟩, hpa⟩
    · rintro ⟨a, ha, hRestr, hpa⟩
      obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_membershipRestriction_iff.mp hRestr
      exact ⟨⟨x, y⟩ₖ, ha, kpair_mem_iff.mpr ⟨hx, hy⟩,
        (hBody _ ha).mpr ⟨⟨x, y, rfl, hxy⟩, hpa⟩⟩

end
end FFL.FirstOrder.SetTheory

/-! ### LevyOrderedOmegaIteration -/

namespace FFL.FirstOrder.SetTheory
section
universe u v
variable {ξ : Type u} {n : ℕ}

/-- A whole native-omega history, with explicit domain and value bounds.
The supplied operation graph has output-first argument order. All indices,
including internally nonstandard naturals, are checked by native quantifiers. -/
def levyOmegaIterationHistoryFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (f X W R : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedFunctionGraph f W R ⋏
    (membershipBex W (boundedNumeralGraph 0 #0 ⋏
      boundedValueGraph (Rew.bShift X) (Rew.bShift f) #0) ⋏
    membershipBall W (membershipBex (Rew.bShift W)
      (boundedInsertGraph #0 #1 #1 ⋏
        membershipBex (boundedLiftTerm 2 R)
          (boundedValueGraph #0 (boundedLiftTerm 3 f) #2 ⋏
            membershipBex (boundedLiftTerm 3 R)
              (boundedValueGraph #0 (boundedLiftTerm 4 f) #2 ⋏
                step.subst ![#0, #1])))))

/-- Two native set witnesses suffice: omega itself and the actual range
of the displayed output history. A definable total single-valued supplied
operation yields a total single-valued iteration graph. -/
def levyOmegaIterationFormula (step : Semiformula ℒₛₑₜ ξ 2) :
    Semiformula ℒₛₑₜ ξ 2 :=
  ∃¹ (∃¹ (boundedOmegaGraph #1 ⋏
    (boundedRangeGraph #0 #2 ⋏ levyOmegaIterationHistoryFormula step #2 #3 #1 #0)))

theorem levyOmegaIterationHistoryFormula_membershipBounded
    {step : Semiformula ℒₛₑₜ ξ 2} (hStep : IsMembershipBounded step)
    (f X W R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (levyOmegaIterationHistoryFormula step f X W R) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.and (.bex W (.and (boundedNumeralGraph_membershipBounded 0 #0)
      (boundedValueGraph_membershipBounded _ _ _)))
      (.ball W (.bex _ (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.bex _ (.and (boundedValueGraph_membershipBounded _ _ _)
          (.bex _ (.and (boundedValueGraph_membershipBounded _ _ _)
            (hStep.rew (Rew.subst ![#0, #1]))))))))))

namespace IsLevyFormula

/-- The bounded history skeleton preserves either uniform Levy class. -/
theorem omegaIterationHistory {Γ : Polarity} {s : ℕ}
    {step : Semiformula ℒₛₑₜ ξ 2} (hStep : IsLevyFormula.{u, v} Γ s step)
    (f X W R : Semiterm ℒₛₑₜ ξ n) :
    IsLevyFormula.{u, v} Γ s (levyOmegaIterationHistoryFormula step f X W R) := by
  have hBound {k : ℕ} {φ : Semiformula ℒₛₑₜ ξ k} (h : IsMembershipBounded φ) :
      IsLevyFormula.{u, v} Γ s φ := (of_bounded Γ h).of_zero
  have hRow : IsLevyFormula.{u, v} Γ s
      (boundedValueGraph #0 (boundedLiftTerm 4 f) #2 ⋏
        step.subst (![#0, #1] : Fin 2 → Semiterm ℒₛₑₜ ξ (n+4))) :=
    (hBound (boundedValueGraph_membershipBounded _ _ _)).and
      (hStep.rew (Rew.subst ![#0, #1]))
  have hPrev : IsLevyFormula.{u, v} Γ s
      (boundedValueGraph #0 (boundedLiftTerm 3 f) #2 ⋏
        membershipBex (boundedLiftTerm 3 R) _) :=
    (hBound (boundedValueGraph_membershipBounded _ _ _)).and
      (hRow.bex (boundedLiftTerm 3 R))
  have hNext : IsLevyFormula.{u, v} Γ s
      (boundedInsertGraph #0 #1 #1 ⋏ membershipBex (boundedLiftTerm 2 R) _) :=
    (hBound (boundedInsertGraph_membershipBounded _ _ _)).and
      (hPrev.bex (boundedLiftTerm 2 R))
  exact (hBound (boundedFunctionGraph_membershipBounded _ _ _)).and
    ((((hBound (boundedNumeralGraph_membershipBounded 0 #0)).and
      (hBound (boundedValueGraph_membershipBounded _ _ _))).bex W).and
      ((hNext.bex (Rew.bShift W)).ball W))

/-- Whole native-omega iteration preserves every positive uniform Sigma
level. Collection accounts for the bounded universal history check. -/
theorem omegaIteration {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u, v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (levyOmegaIterationFormula step) := by
  have hOmega : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (boundedOmegaGraph (#1 : Semiterm ℒₛₑₜ ξ 4)) :=
    (of_bounded 𝚺 (boundedOmegaGraph_membershipBounded _)).of_zero
  have hRange : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (boundedRangeGraph (#0 : Semiterm ℒₛₑₜ ξ 4) #2) :=
    (of_bounded 𝚺 (boundedRangeGraph_membershipBounded _ _)).of_zero
  exact (hOmega.and (hRange.and (hStep.omegaIterationHistory #2 #3 #1 #0))).exs.exs

end IsLevyFormula

section Semantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] in
private theorem omegaStep_subst (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1))
    (t r : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) :
    Semiformula.Eval (M := V) e ε (step.subst ![t, r]) ↔
      t.val e ε = F (r.val e ε) := by
  rw [Semiformula.eval_substs, hStep]
  rfl

theorem eval_levyOmegaIterationHistoryFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1))
    (f X W R : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V)
    (hW : W.val e ε = (ω : V)) :
    Semiformula.Eval (M := V) e ε (levyOmegaIterationHistoryFormula step f X W R) ↔
      f.val e ε ∈ R.val e ε ^ (ω : V) ∧
        (f.val e ε) ‘ (0 : V) = X.val e ε ∧
        ∀ m ∈ (ω : V), (f.val e ε) ‘ (succ m) = F ((f.val e ε) ‘ m) := by
  have hLift2 (a b : V) :
      (boundedLiftTerm 2 R).val (b :> a :> e) ε = R.val e ε :=
    eval_boundedLiftTerm 2 ![b, a] e ε R
  have hLift3 (a b c : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 3 t).val (c :> b :> a :> e) ε = t.val e ε :=
    eval_boundedLiftTerm 3 ![c, b, a] e ε t
  have hLift4 (a b c d : V) :
      (boundedLiftTerm 4 f).val (d :> c :> b :> a :> e) ε = f.val e ε :=
    eval_boundedLiftTerm 4 ![d, c, b, a] e ε f
  have hRaw : Semiformula.Eval (M := V) e ε (levyOmegaIterationHistoryFormula step f X W R) ↔
      f.val e ε ∈ R.val e ε ^ W.val e ε ∧
      (∃ z ∈ W.val e ε, z = (0 : V) ∧ X.val e ε = (f.val e ε) ‘ z) ∧
      ∀ m ∈ W.val e ε, ∃ s ∈ W.val e ε, s = succ m ∧
        ∃ a ∈ R.val e ε, a = (f.val e ε) ‘ m ∧
          ∃ b ∈ R.val e ε, b = (f.val e ε) ‘ s ∧ b = F a := by
    simp only [levyOmegaIterationHistoryFormula, LogicalConnective.HomClass.map_and,
      eval_boundedFunctionGraph_iff, eval_membershipBex, eval_membershipBall,
      eval_boundedNumeralGraph_iff, eval_boundedValueGraph_iff,
      eval_boundedInsertGraph_iff, omegaStep_subst step F ε hStep,
      Semiterm.val_bShift, Semiterm.val_bvar, hLift2, hLift3, hLift4]
    rfl
  rw [hRaw, hW]
  constructor
  · rintro ⟨hf, ⟨z, hz, rfl, hZero⟩, hNext⟩
    refine ⟨hf, hZero.symm, ?_⟩
    intro m hm
    obtain ⟨s, hs, rfl, a, ha, rfl, b, hb, rfl, hStep⟩ := hNext m hm
    exact hStep
  · rintro ⟨hf, hZero, hNext⟩
    refine ⟨hf, ⟨0, zero_mem_ω, rfl, hZero.symm⟩, ?_⟩
    intro m hm
    exact ⟨succ m, ω_succ_closed hm, rfl,
      (f.val e ε) ‘ m, range_subset_of_mem_function hf _ (value_mem_range hf hm), rfl,
      (f.val e ε) ‘ (succ m),
        range_subset_of_mem_function hf _ (value_mem_range hf (ω_succ_closed hm)), rfl, hNext m hm⟩

/-- Exact certificate semantics requires only ambient Z and makes no
external-standardness assumption about native omega. -/
theorem eval_levyOmegaIterationFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1))
    (e : Fin 2 → V) :
    Semiformula.Eval (M := V) e ε (levyOmegaIterationFormula step) ↔
      IsOmegaClassIteration F (e 1) (e 0) := by
  have hRaw : Semiformula.Eval (M := V) e ε (levyOmegaIterationFormula step) ↔
      ∃ W R : V, W = (ω : V) ∧ R = range (e 0) ∧
        (e 0 ∈ R ^ (ω : V) ∧ (e 0) ‘ (0 : V) = e 1 ∧
          ∀ m ∈ (ω : V), (e 0) ‘ (succ m) = F ((e 0) ‘ m)) := by
    simp only [levyOmegaIterationFormula, Semiformula.eval_ex,
      LogicalConnective.HomClass.map_and, eval_boundedOmegaGraph,
      eval_boundedRangeGraph_iff, Semiterm.val_bvar]
    apply exists_congr
    intro W
    apply exists_congr
    intro R
    apply and_congr_right
    intro hW
    apply and_congr_right
    intro _hR
    exact eval_levyOmegaIterationHistoryFormula step F ε hStep #2 #3 #1 #0 (R :> W :> e) hW
  rw [hRaw]
  constructor
  · rintro ⟨W, R, _hW, _hR, hf, hZero, hNext⟩
    exact ⟨IsFunction.of_mem hf, domain_eq_of_mem_function hf, hZero, hNext⟩
  · intro h
    let := h.1
    have hf : e 0 ∈ range (e 0) ^ (ω : V) := by
      rw [← h.2.1]
      exact IsFunction.mem_function (e 0)
    exact ⟨ω, range (e 0), rfl, rfl, hf, h.2.2.1, h.2.2.2⟩


theorem eval_levyOmegaIterationFormula_eq (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1))
    (e : Fin 2 → V) :
    Semiformula.Eval (M := V) e ε (levyOmegaIterationFormula step) ↔
      e 0 = omegaClassIteration F hF (e 1) := by
  rw [eval_levyOmegaIterationFormula step F ε hStep]
  exact ⟨fun h ↦ h.unique (omegaClassIteration_spec F hF (e 1)),
    fun h ↦ h ▸ omegaClassIteration_spec F hF (e 1)⟩

end Semantics

private theorem omega_uniform_step_function (step : Semiformula ℒₛₑₜ ξ 2)
    (hUnique : ZFFormulaSingleValued.{u, v} step) (hTotal : ZFFormulaTotal.{u, v} step)
    (V : Type v) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (ε : ξ → V) :
    ∃ F : V → V, (ℒₛₑₜ-function₁[V] F) ∧
      ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1) := by
  classical
  let F : V → V := fun x ↦ Classical.choose (hTotal V ![x] ε)
  have hF (x : V) : Semiformula.Eval (M := V) (F x :> ![x]) ε step :=
    Classical.choose_spec (hTotal V ![x] ε)
  have hEval (e : Fin 2 → V) : Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1) := by
    have he : (e 0 :> ![e 1]) = e := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
    constructor
    · intro h
      exact hUnique V ![e 1] ε (e 0) (F (e 1)) (he.symm ▸ h) (hF (e 1))
    · intro h
      exact he ▸ (h.symm ▸ hF (e 1))
  refine ⟨F, ?_, hEval⟩
  refine ⟨Rew.rewriteMap ε ▹ step, ?_⟩
  intro e
  simpa only [Semiformula.eval_rewriteMap, id_eq] using hEval e

theorem levyOmegaIterationFormula_singleValued {step : Semiformula ℒₛₑₜ ξ 2}
    (hUnique : ZFFormulaSingleValued.{u, v} step) (hTotal : ZFFormulaTotal.{u, v} step) :
    ZFFormulaSingleValued.{u, v} (levyOmegaIterationFormula step) := by
  intro V _ _ _ e ε y z hy hz
  obtain ⟨F, hF, hEval⟩ := omega_uniform_step_function step hUnique hTotal V ε
  have hy' := (eval_levyOmegaIterationFormula step F ε hEval (y :> e)).mp hy
  have hz' := (eval_levyOmegaIterationFormula step F ε hEval (z :> e)).mp hz
  exact hy'.unique hz'

theorem levyOmegaIterationFormula_total {step : Semiformula ℒₛₑₜ ξ 2}
    (hUnique : ZFFormulaSingleValued.{u, v} step) (hTotal : ZFFormulaTotal.{u, v} step) :
    ZFFormulaTotal.{u, v} (levyOmegaIterationFormula step) := by
  intro V _ _ _ e ε
  obtain ⟨F, hF, hEval⟩ := omega_uniform_step_function step hUnique hTotal V ε
  refine ⟨omegaClassIteration F hF (e 0), ?_⟩
  exact (eval_levyOmegaIterationFormula_eq step F hF ε hEval _).mpr rfl

namespace IsLevyFormula

/-- Total single-valued positive Sigma operations have total native-omega
iteration graphs of the same uniform Delta level. This is a global ZF
classification, not witness availability inside arbitrary transitive sets. -/
theorem omegaIteration_delta {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u, v} 𝚺 (s + 1) step)
    (hUnique : ZFFormulaSingleValued.{u, v} step) (hTotal : ZFFormulaTotal.{u, v} step) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (levyOmegaIterationFormula step) ∧
      IsLevyFormula.{u, v} 𝚷 (s + 1) (levyOmegaIterationFormula step) :=
  hStep.omegaIteration.graph_isDelta
    (levyOmegaIterationFormula_singleValued hUnique hTotal)
    (levyOmegaIterationFormula_total hUnique hTotal)

end IsLevyFormula
end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelExpressionCertificates -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every native binary opcode has a bounded substitution certificate. -/
theorem internalGodelBinaryFunctionCertificate {o : V} (ho : o ∈ (5 : V)) :
    IsInternalSetBoundedFunctionCertificate (2 : V)
      (fun w ↦ internalGodelBinaryValue o (w ‘ (0 : V)) (w ‘ (1 : V))) := by
  obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  fin_cases j
  · change IsInternalSetBoundedFunctionCertificate (2 : V) (fun w ↦
    internalGodelBinaryValue (0 : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
    simpa only [internalGodelBinaryValue_zero] using internalGodelDoubletonFunctionCertificate (V
      := V)
  · let : ℒₛₑₜ-function₁[V] (fun w : V ↦ (w ‘ (0 : V)) ×ˢ (w ‘ (1 : V))) := by zdef
    change IsInternalSetBoundedFunctionCertificate (2 : V) (fun w ↦
      internalGodelBinaryValue (1 : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
    simpa only [internalGodelBinaryValue_one] using internalGodelProdPresentation.certificate (V
      := V)
  · let : ℒₛₑₜ-function₁[V] (fun w : V ↦ membershipRestriction (w ‘ (0 : V)) (w ‘ (1 : V))) :=
    by zdef
    change IsInternalSetBoundedFunctionCertificate (2 : V) (fun w ↦
      internalGodelBinaryValue (2 : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
    simpa only [internalGodelBinaryValue_two] using
      internalGodelMembershipRestrictionPresentation.certificate (V := V)
  · let : ℒₛₑₜ-function₁[V] (fun w : V ↦ (w ‘ (0 : V)) \ (w ‘ (1 : V))) := by zdef
    change IsInternalSetBoundedFunctionCertificate (2 : V) (fun w ↦
      internalGodelBinaryValue (3 : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
    simpa only [internalGodelBinaryValue_three] using internalGodelDiffPresentation.certificate
      (V := V)
  · let : ℒₛₑₜ-function₁[V] (fun w : V ↦ (w ‘ (0 : V)) ∩ (w ‘ (1 : V))) := by zdef
    change IsInternalSetBoundedFunctionCertificate (2 : V) (fun w ↦
      internalGodelBinaryValue (4 : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
    simpa only [internalGodelBinaryValue_four] using internalGodelInterPresentation.certificate
      (V := V)

/-- Every native unary opcode has a bounded substitution certificate. -/
theorem internalGodelUnaryFunctionCertificate {o : V} (ho : o ∈ (5 : V)) :
    IsInternalSetBoundedFunctionCertificate (1 : V)
      (fun w ↦ internalGodelUnaryValue o (w ‘ (0 : V))) := by
  obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  fin_cases j
  · let : ℒₛₑₜ-function₁[V] (fun w : V ↦ ⋃ˢ (w ‘ (0 : V))) := by zdef
    change IsInternalSetBoundedFunctionCertificate (1 : V) (fun w ↦
      internalGodelUnaryValue (0 : V) (w ‘ (0 : V)))
    simpa only [internalGodelUnaryValue_zero] using internalGodelSUnionPresentation.certificate
      (V := V)
  · let : ℒₛₑₜ-function₁[V] (fun w : V ↦ domain (w ‘ (0 : V))) := by zdef
    change IsInternalSetBoundedFunctionCertificate (1 : V) (fun w ↦
      internalGodelUnaryValue (1 : V) (w ‘ (0 : V)))
    simpa only [internalGodelUnaryValue_one] using internalGodelDomainPresentation.certificate (V
      := V)
  · let : ℒₛₑₜ-function₁[V] (fun w : V ↦ inverse (w ‘ (0 : V))) := by zdef
    change IsInternalSetBoundedFunctionCertificate (1 : V) (fun w ↦
      internalGodelUnaryValue (2 : V) (w ‘ (0 : V)))
    simpa only [internalGodelUnaryValue_two] using internalGodelInversePresentation.certificate
      (V := V)
  · let : ℒₛₑₜ-function₁[V] (fun w : V ↦ tripleCycle (w ‘ (0 : V))) := by zdef
    change IsInternalSetBoundedFunctionCertificate (1 : V) (fun w ↦
      internalGodelUnaryValue (3 : V) (w ‘ (0 : V)))
    simpa only [internalGodelUnaryValue_three] using
      internalGodelTripleCyclePresentation.certificate (V := V)
  · let : ℒₛₑₜ-function₁[V] (fun w : V ↦ tripleSwap (w ‘ (0 : V))) := by zdef
    change IsInternalSetBoundedFunctionCertificate (1 : V) (fun w ↦
      internalGodelUnaryValue (4 : V) (w ‘ (0 : V)))
    simpa only [internalGodelUnaryValue_four] using
      internalGodelTripleSwapPresentation.certificate (V := V)

/-- All internally finite expressions, including nonstandard arities and
depths, admit genuine native bounded body substitution. The induction
motive itself is a definable predicate of native codes. -/
theorem IsInternalGodelExpression.boundedFunctionCertificate {n c : V}
    (hc : IsInternalGodelExpression n c) :
    IsInternalSetBoundedFunctionCertificate n (fun w ↦ internalGodelEval w c) := by
  let F : V → V → V := fun c w ↦ internalGodelEval w c
  let : ℒₛₑₜ-function₂[V] F := by zdef
  apply IsInternalGodelExpression.induction
    (fun n c ↦ IsInternalSetBoundedFunctionCertificate n (F c))
    (IsInternalSetBoundedFunctionCertificate.definable_family F) ?_ ?_ ?_ hc
  · intro n i _hn hi
    exact (IsInternalSetBoundedFunctionCertificate.projection hi).congr
      (fun w ↦ (internalGodelEval_var w i).symm)
  · intro n o p q ho _hp _hq hP hQ
    let G : Fin 2 → V → V := ![F p, F q]
    have hG : ∀ i, IsInternalSetBoundedFunctionCertificate n (G i) :=
      Fin.cases hP (Fin.cases hQ (fun i ↦ Fin.elim0 i))
    apply ((internalGodelBinaryFunctionCertificate ho).comp hG).congr
    intro w
    have h0 : (quoteNativeTuple (fun i ↦ G i w)) ‘ (0 : V) = internalGodelEval w p :=
      quoteNativeTuple_value (fun i ↦ G i w) 0
    have h1 : (quoteNativeTuple (fun i ↦ G i w)) ‘ (1 : V) = internalGodelEval w q :=
      quoteNativeTuple_value (fun i ↦ G i w) 1
    change internalGodelBinaryValue o _ _ = internalGodelEval w (internalGodelBinary o p q)
    rw [h0, h1, internalGodelEval_binary]
  · intro n o p ho _hp hP
    let G : Fin 1 → V → V := ![F p]
    have hG : ∀ i, IsInternalSetBoundedFunctionCertificate n (G i) :=
      Fin.cases hP (fun i ↦ Fin.elim0 i)
    apply ((internalGodelUnaryFunctionCertificate ho).comp hG).congr
    intro w
    have h0 : (quoteNativeTuple (fun i ↦ G i w)) ‘ (0 : V) = internalGodelEval w p :=
      quoteNativeTuple_value (fun i ↦ G i w) 0
    change internalGodelUnaryValue o _ = internalGodelEval w (internalGodelUnary o p)
    rw [h0, internalGodelEval_unary]

/-- Native expression membership is bounded with the carrier as its only
auxiliary free name. No syntax, evaluation history, or operation value is
introduced as an object parameter. -/
theorem IsInternalGodelExpression.exists_membershipFormula {n c : V}
    (hc : IsInternalGodelExpression (succ n) c) :
    ∃ p : V, IsInternalGodelMembershipFormula n c p := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive _ hc.arity_mem_omega _ (mem_succ_self n)
  have h0 : IsInternalSetTerm ({0} : V) (succ (succ n)) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨ω_succ_closed (ω_succ_closed hn), internalSetNativeContext_prefixIndex hn (0 : Fin 2)⟩
  have h1 : IsInternalSetTerm ({0} : V) (succ (succ n)) (internalSetBvar (1 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨ω_succ_closed (ω_succ_closed hn), internalSetNativeContext_prefixIndex hn (1 : Fin 2)⟩
  have hr : (1 : V) ∈ (2 : V) := by simp
  have hp : IsInternalBoundedFormula ({0} : V) (succ (succ n))
      (internalSetRel 1 (internalSetBvar 1) (internalSetBvar 0)) := .rel hr h1 h0
  have hT := internalGodelInputTerms_mem_function hn
  obtain ⟨q, hq⟩ := hc.boundedFunctionCertificate.eliminate hT hp
  refine ⟨q, hq.1, ?_⟩
  intro M η w hM hC hη hw
  have hResult := hc.boundedFunctionCertificate.value_mem hM hC
    (internalSetSubstitutionValues_mem_function hT hη hw)
  rw [hq.2 M η w hM hC hη hw,
    internalSetEval_rel (hw.prepend hResult) hr h1 h0,
    internalSetAtomicTruth_mem, internalSetTermValue_bvar, internalSetTermValue_bvar]
  have hz : (0 : V) ∈ succ n := by
    let := IsOrdinal.nat hn
    simpa only [zero_def] using
      (IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩ : (∅ : V) ∈ succ n)
  change (assignmentPrepend M (succ n) _ w) ‘ (succ (0 : V)) ∈
    (assignmentPrepend M (succ n) _ w) ‘ (0 : V) ↔ _
  rw [assignmentPrepend_succ hw hResult hz, assignmentPrepend_zero hw hResult]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelDefinability -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An internally finite expression has one carrier-free native trace
formula, uniformly for every transitive carrier and its original native
parameter tuple. In particular the carrier itself is not a parameter. -/
theorem IsInternalGodelExpression.exists_setMembershipFormula {n c : V}
    (hc : IsInternalGodelExpression (succ n) c) :
    ∃ q : V, IsInternalSetFormula (∅ : V) (succ n) q ∧
      ∀ A : V, IsTransitive A → ∀ v : V, IsInternalAssignment A n v →
        ∀ x ∈ A, (InternalSetEval A ∅ ∅ (assignmentPrepend A n x v) q ↔
          x ∈ internalGodelEval (internalGodelInputAssignment A n v) c) := by
  obtain ⟨p, hp⟩ := hc.exists_membershipFormula
  exact hp.exists_traceFormula

/-- The fully native converse: operation generation of a subset of a
transitive carrier gives a member of its native Def power set. Neither
input arities nor expression depths are required to be externally standard. -/
theorem IsInternalGodelGenerated.mem_definablePowerSet {A B : V}
    (h : IsInternalGodelGenerated A B) (hA : IsTransitive A) (hBA : B ⊆ A) :
    B ∈ definablePowerSet A := by
  obtain ⟨n, v, c, hv, hc, hB⟩ := h
  obtain ⟨p, hp⟩ := hc.exists_membershipFormula
  exact hp.mem_definablePowerSet hA hv hBA hB

/-- Exact native-formula/native-expression characterization over a
transitive set, in ZF without any object-level Choice axiom. -/
theorem setDefinableSubset_iff_internallyGodelGenerated {A B : V}
    (hA : IsTransitive A) :
    IsSetDefinableSubset A B ↔ B ⊆ A ∧ IsInternalGodelGenerated A B :=
  ⟨fun h ↦ ⟨h.1, h.internallyGodelGenerated⟩,
    fun h ↦ mem_definablePowerSet.mp (h.2.mem_definablePowerSet hA h.1)⟩

theorem mem_definablePowerSet_iff_internallyGodelGenerated {A B : V}
    (hA : IsTransitive A) :
    B ∈ definablePowerSet A ↔ B ⊆ A ∧ IsInternalGodelGenerated A B := by
  rw [mem_definablePowerSet, setDefinableSubset_iff_internallyGodelGenerated hA]

/-- Def(A) consists exactly of those subsets of A generated by the ten
operations from A and its element parameters. Transitivity is essential
for this converse; no A-as-an-element-of-A parameter is used. -/
theorem definablePowerSet_eq_internallyGodelGenerated {A : V}
    (hA : IsTransitive A) :
    definablePowerSet A = {B ∈ ℘ A ; IsInternalGodelGenerated A B} := by
  ext B
  rw [mem_definablePowerSet_iff_internallyGodelGenerated hA, mem_sep_iff, mem_power_iff]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelHullCharacterization -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The iterated ten-operation hull agrees exactly with native finite
expression generation, even in nonstandard models of ZF. The reverse
direction uses native natural induction into the definable generated
class, not an external finite decoding of the hull stages. -/
theorem mem_godelClosure_iff_internallyGodelGenerated {A B : V} :
    B ∈ godelClosure (A ∪ ({A} : V)) ↔ IsInternalGodelGenerated A B := by
  constructor
  · apply godelClosure_mem_definableClosedClass
      (by zdef) (internallyGodelGenerated_closed A)
    intro x hx
    rcases mem_union_iff.mp hx with hx | hx
    · exact internallyGodelGenerated_of_mem hx
    · exact (mem_singleton_iff.mp hx) ▸ internallyGodelGenerated_self A
  · exact IsInternalGodelGenerated.mem_godelClosure

theorem internallyGodelGenerated_of_mem_godelClosure {A B : V}
    (hB : B ∈ godelClosure (A ∪ ({A} : V))) : IsInternalGodelGenerated A B :=
  mem_godelClosure_iff_internallyGodelGenerated.mp hB

/-- For a transitive carrier, its native definable subsets are precisely
the subsets of it lying in its ten-operation hull. No axiom of choice or
external standardness of formulas or parameter contexts is assumed. -/
theorem mem_definablePowerSet_iff_godelClosure {A B : V} (hA : IsTransitive A) :
    B ∈ definablePowerSet A ↔ B ∈ godelClosure (A ∪ ({A} : V)) ∧ B ⊆ A := by
  rw [mem_definablePowerSet_iff_internallyGodelGenerated hA,
    mem_godelClosure_iff_internallyGodelGenerated, and_comm]

theorem setDefinableSubset_iff_godelClosure {A B : V} (hA : IsTransitive A) :
    IsSetDefinableSubset A B ↔ B ∈ godelClosure (A ∪ ({A} : V)) ∧ B ⊆ A := by
  rw [← mem_definablePowerSet, mem_definablePowerSet_iff_godelClosure hA]

/-- Exact set equality used to construct the definable power set from
a hull followed by bounded separation. -/
theorem definablePowerSet_eq_godelClosure {A : V} (hA : IsTransitive A) :
    definablePowerSet A = {B ∈ godelClosure (A ∪ ({A} : V)) ; B ⊆ A} := by
  apply mem_ext
  intro B
  rw [mem_definablePowerSet_iff_godelClosure hA, mem_sep_iff]

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleFiniteStages -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- All subsets of a native finite transitive carrier are definable over it
with finite element parameters. No external enumeration is used. -/
theorem IsTransitive.definablePowerSet_eq_power_of_finite {A : V}
    (hA : IsTransitive A) (hFin : IsFinite A) :
    definablePowerSet A = ℘ A := by
  apply mem_ext
  intro B
  constructor
  · intro hB
    exact definablePowerSet_subset_power A B hB
  · intro hB
    have hBA := mem_power_iff.mp hB
    have hClosed := internallyGodelGenerated_closed A
    have hDef : ℒₛₑₜ-predicate[V] (IsInternalGodelGenerated A) :=
      Language.DefinableRel.comp (P := IsInternalGodelGenerated)
        (Language.DefinableFunction.const A)
        (Language.DefinableFunction.projection 0)
    have hEmpty := hClosed.empty_of_nonempty ⟨A, internallyGodelGenerated_self A⟩
    have hGen : IsInternalGodelGenerated A B :=
      hClosed.finite_set hDef hEmpty (IsFinite.of_subset hFin hBA)
        (fun x hx ↦ internallyGodelGenerated_of_mem (hBA x hx))
    exact hGen.mem_definablePowerSet hA hBA

/-- The two hierarchies agree at every native finite index, including
internally nonstandard naturals in a nonstandard ambient model. -/
theorem constructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega {n : V}
    (hn : n ∈ (ω : V)) : constructibleHierarchy n = cumulativeHierarchy n := by
  have hP : ℒₛₑₜ-predicate[V]
      (fun n ↦ constructibleHierarchy n = cumulativeHierarchy n) :=
    Language.DefinableRel.comp (P := Eq) constructibleHierarchy.definable
      cumulativeHierarchy.definable
  apply naturalNumber_induction
    (P := fun n ↦ constructibleHierarchy n = cumulativeHierarchy n) hP ?_ ?_ n hn
  · rw [constructibleHierarchy_zero, cumulativeHierarchy_zero]
  · intro i hi ih
    rw [constructibleHierarchy_succ (IsOrdinal.nat hi), ih,
      (cumulativeHierarchy_isTransitive (IsOrdinal.nat hi)).definablePowerSet_eq_power_of_finite
        (isFinite_cumulativeHierarchy_of_mem_omega hi),
      cumulativeHierarchy_succ (IsOrdinal.nat hi)]

/-- L_omega contains exactly the native hereditarily finite sets. -/
theorem constructibleHierarchy_omega_eq_cumulativeHierarchy :
    constructibleHierarchy (ω : V) = cumulativeHierarchy (ω : V) := by
  apply mem_ext
  intro x
  rw [mem_constructibleHierarchy_limit isLimitOrdinal_omega,
    mem_cumulativeHierarchy_limit isLimitOrdinal_omega]
  constructor
  · rintro ⟨n, hn, hx⟩
    exact ⟨n, hn, (constructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega hn) ▸ hx⟩
  · rintro ⟨n, hn, hx⟩
    exact ⟨n, hn, (constructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega hn).symm ▸ hx⟩

/-- A nonzero limit ordinal contains every native natural. This is a
subset assertion, not the assertion that omega belongs to that ordinal. -/
theorem IsLimitOrdinal.omega_subset {δ : V} (hδ : IsLimitOrdinal δ) :
    (ω : V) ⊆ δ := by
  let := hδ.1
  have hZero : (0 : V) ∈ δ := by
    have hNonempty : IsNonempty δ :=
      ne_empty_iff_isNonempty.mp (by simpa only [zero_def] using hδ.2.1)
    simpa only [zero_def] using (IsOrdinal.empty_mem_iff_nonempty.mpr hNonempty)
  exact naturalNumber_induction (P := fun n ↦ n ∈ δ) (by zdef)
    hZero (fun _ _ ih ↦ hδ.succ_mem ih)

/-- Every native HF set belongs to every limit constructible stage.
The whole HF collection need not itself belong to such a stage. -/
theorem cumulativeHierarchy_omega_subset_constructibleHierarchy_limit {δ : V}
    (hδ : IsLimitOrdinal δ) :
    cumulativeHierarchy (ω : V) ⊆ constructibleHierarchy δ := by
  rw [← constructibleHierarchy_omega_eq_cumulativeHierarchy]
  exact constructibleHierarchy_mono IsOrdinal.ω hδ.1 hδ.omega_subset

theorem mem_constructibleHierarchy_limit_of_hf {δ x : V}
    (hδ : IsLimitOrdinal δ) (hx : x ∈ cumulativeHierarchy (ω : V)) :
    x ∈ constructibleHierarchy δ :=
  cumulativeHierarchy_omega_subset_constructibleHierarchy_limit hδ x hx

end
end FFL.FirstOrder.SetTheory

/-! ### GodelLocalRelationClosure -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every internally definable subset of a carrier belongs to any actual
Gödel-closed set containing both the carrier and its elements. -/
theorem definablePowerSet_subset_of_godelClosure_support {M U : V}
    (hU : IsClosedUnderGodelOperations (fun x ↦ x ∈ U))
    (hM : M ∈ U) (hMembers : M ⊆ U) : definablePowerSet M ⊆ U := by
  apply subset_trans (definablePowerSet_subset_godelClosure M)
  apply godelClosure_minimal _ hU
  intro x hx
  rcases mem_union_iff.mp hx with h | h
  · exact hMembers x h
  · exact (mem_singleton_iff.mp h) ▸ hM

/-- Adjoining one subset of a transitive set leaves the carrier transitive. -/
theorem IsTransitive.insert_of_subset {B T : V} (hB : IsTransitive B) (hT : T ⊆ B) :
    IsTransitive (insert T B) := by
  constructor
  intro x hx y hy
  apply mem_insert.mpr
  right
  rcases mem_insert.mp hx with rfl | hx
  · exact hT y hy
  · exact hB.transitive x hx y hy

/-- Uniform zdef under a change of carrier: adjoining a subset
already definable over B can introduce no new definable subsets of B.
This works for native formula codes and need not inline a definition of T
or bound the complexity of the formula defining the output. -/
theorem mem_definablePowerSet_of_mem_adjoined_definableSubset {B T Y : V}
    (hB : IsTransitive B) (hT : T ∈ definablePowerSet B)
    (hY : Y ∈ definablePowerSet (insert T B)) (hRows : Y ⊆ B) :
    Y ∈ definablePowerSet B := by
  let U := godelClosure (B ∪ ({B} : V))
  have hU : IsClosedUnderGodelOperations (fun x ↦ x ∈ U) := godelClosure_closed _
  have hTB : T ∈ U := (mem_definablePowerSet_iff_godelClosure hB).mp hT |>.1
  have hBU : B ∈ U :=
    subset_godelClosure _ B (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))
  have hMembers : insert T B ⊆ U := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hTB
    · exact subset_godelClosure _ x (mem_union_iff.mpr (Or.inl hx))
  exact (mem_definablePowerSet_iff_godelClosure hB).mpr
    ⟨definablePowerSet_subset_of_godelClosure_support hU (hU.insert hTB hBU) hMembers Y hY, hRows⟩

end
end FFL.FirstOrder.SetTheory

/-! ### LevyDefinablePowerSet -/

namespace FFL.FirstOrder.SetTheory
section

universe u v
variable {ξ : Type u} {n : ℕ}

/-- The native generation seed consists of the carrier together with
the carrier itself as a distinguished input. Both inclusions are bounded. -/
def boundedDefSeedGraph (S A : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall S
    (.rel Language.Set.Rel.mem ![#0, Rew.bShift A] ⋎
      .rel Language.Set.Rel.eq ![#0, Rew.bShift A]) ⋏
  (membershipBall A (.rel Language.Set.Rel.mem ![#0, Rew.bShift S]) ⋏
    .rel Language.Set.Rel.mem ![A, S])

/-- Extract all subsets of the carrier from a supplied whole operation
hull. This is bounded separation, not a quantifier over a power set. -/
def boundedDefSelectionGraph (D A H : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall D
    (.rel Language.Set.Rel.mem ![#0, Rew.bShift H] ⋏
      membershipBall #0 (.rel Language.Set.Rel.mem ![#0, boundedLiftTerm 2 A])) ⋏
  membershipBall H
    (membershipBall #0 (.rel Language.Set.Rel.mem ![#0, boundedLiftTerm 2 A]) 🡒
      .rel Language.Set.Rel.mem ![#0, Rew.bShift D])

/-- The transitive-carrier guard with an arbitrary supplied term. -/
def boundedDefCarrier (A : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall A (membershipBall #0
    (.rel Language.Set.Rel.mem ![#0, boundedLiftTerm 2 A]))

theorem boundedDefSeedGraph_membershipBounded (S A : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedDefSeedGraph S A) :=
  .and (.ball S (.or (.rel _ _) (.rel _ _)))
    (.and (.ball A (.rel _ _)) (.rel _ _))

theorem boundedDefSelectionGraph_membershipBounded (D A H : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedDefSelectionGraph D A H) :=
  .and (.ball D (.and (.rel _ _) (.ball #0 (.rel _ _))))
    (.ball H ((IsMembershipBounded.ball #0 (.rel _ _)).imp (.rel _ _)))

theorem boundedDefCarrier_membershipBounded (A : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedDefCarrier A) :=
  .ball A (.ball #0 (.rel _ _))

section BoundedSemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedDefSeedGraph (S A : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedDefSeedGraph S A) ↔
      S.val e ε = A.val e ε ∪ {A.val e ε} := by
  have hRaw : Semiformula.Eval (M := V) e ε (boundedDefSeedGraph S A) ↔
      (∀ z ∈ S.val e ε, z ∈ A.val e ε ∨ z = A.val e ε) ∧
      (∀ z ∈ A.val e ε, z ∈ S.val e ε) ∧ A.val e ε ∈ S.val e ε := by
    rw [boundedDefSeedGraph, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_and, eval_membershipBall, eval_membershipBall]
    simp only [LogicalConnective.HomClass.map_or, Semiformula.eval_rel₂,
      Semiterm.val_bShift, Semiterm.val_bvar]
    rfl
  rw [hRaw, mem_ext_iff]
  simp only [mem_union_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩ z
    exact ⟨h₁ z, fun h ↦ h.elim (h₂ z) (fun hz ↦ hz ▸ h₃)⟩
  · intro h
    exact ⟨fun z hz ↦ (h z).mp hz,
      fun z hz ↦ (h z).mpr (Or.inl hz),
      (h _).mpr (Or.inr rfl)⟩

omit [Nonempty V] in
theorem eval_boundedDefSelectionGraph (D A H : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedDefSelectionGraph D A H) ↔
      ∀ B : V, B ∈ D.val e ε ↔ B ∈ H.val e ε ∧ B ⊆ A.val e ε := by
  have hLift (B z : V) : (boundedLiftTerm 2 A).val (z :> B :> e) ε =
      A.val e ε := eval_boundedLiftTerm 2 ![z, B] e ε A
  have hRaw : Semiformula.Eval (M := V) e ε (boundedDefSelectionGraph D A H) ↔
      (∀ B ∈ D.val e ε, B ∈ H.val e ε ∧ B ⊆ A.val e ε) ∧
      ∀ B ∈ H.val e ε, B ⊆ A.val e ε → B ∈ D.val e ε := by
    rw [boundedDefSelectionGraph, LogicalConnective.HomClass.map_and,
      eval_membershipBall, eval_membershipBall]
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_imply,
      eval_membershipBall, Semiformula.eval_rel₂, hLift,
      Semiterm.val_bShift, Semiterm.val_bvar, Matrix.cons_val_zero]
    rfl
  rw [hRaw]
  exact ⟨fun h B ↦ ⟨h.1 B, fun hB ↦ h.2 B hB.1 hB.2⟩,
    fun h ↦ ⟨fun B hB ↦ (h B).mp hB, fun B hB hBA ↦ (h B).mpr ⟨hB, hBA⟩⟩⟩

omit [Nonempty V] in
theorem eval_boundedDefCarrier (A : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedDefCarrier A) ↔ IsTransitive (A.val e ε) := by
  have hLift (B z : V) : (boundedLiftTerm 2 A).val (z :> B :> e) ε =
      A.val e ε := eval_boundedLiftTerm 2 ![z, B] e ε A
  simp only [boundedDefCarrier, eval_membershipBall, Semiformula.eval_rel₂,
    Semiterm.val_bvar, Matrix.cons_val_zero, hLift, isTransitive_def, subset_def]
  rfl

end BoundedSemantics

def definablePowerSetCoreFormula : Semisentence ℒₛₑₜ 2 :=
  boundedDefCarrier #1 ⋏ (∃¹ (∃¹ (boundedDefSeedGraph #1 #3 ⋏
    (godelClosureFormula.subst ![#0, #1] ⋏ boundedDefSelectionGraph #2 #3 #0))))

/-- A single fixed native Def graph, restricted to transitive carriers.
The only new unrestricted witnesses are the seed and its entire hull;
all subset selection is membership-bounded. -/
def definablePowerSetFormula (D A : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.map (id : Fin 2 → Fin 2) (Empty.elim : Empty →
    ξ) ▹ definablePowerSetCoreFormula).subst ![D, A]

private theorem definablePowerSetCoreFormula_sigmaOne : IsLevyFormula.{0,
  v} 𝚺 1 definablePowerSetCoreFormula := by
  have hCarrier : IsLevyFormula.{0, v} 𝚺 1
      (boundedDefCarrier (#1 : Semiterm ℒₛₑₜ Empty 2)) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDefCarrier_membershipBounded _)).of_zero
  have hSeed : IsLevyFormula.{0, v} 𝚺 1
      (boundedDefSeedGraph (#1 : Semiterm ℒₛₑₜ Empty 4) #3) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDefSeedGraph_membershipBounded _ _)).of_zero
  have hSelection : IsLevyFormula.{0, v} 𝚺 1
      (boundedDefSelectionGraph (#2 : Semiterm ℒₛₑₜ Empty 4) #3 #0) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDefSelectionGraph_membershipBounded _ _ _)).of_zero
  exact hCarrier.and (hSeed.and
    ((godelClosureFormula_sigmaOne.rew (Rew.subst ![#0, #1])).and hSelection)).exs.exs

section CoreSemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem eval_definablePowerSetCoreFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε definablePowerSetCoreFormula ↔
      IsTransitive (e 1) ∧ e 0 = definablePowerSet (e 1) := by
  have hSeed (S H : V) : Semiformula.Eval (M := V) (H :> S :> e) ε
      (boundedDefSeedGraph #1 #3) ↔ S = e 1 ∪ {e 1} :=
    eval_boundedDefSeedGraph #1 #3 (H :> S :> e) ε
  have hHull (S H : V) : Semiformula.Eval (M := V) (H :> S :> e) ε
      (godelClosureFormula.subst ![#0, #1]) ↔ H = godelClosure S := by
    rw [Semiformula.eval_substs]
    exact eval_godelClosureFormula _ ε
  have hSelection (S H : V) : Semiformula.Eval (M := V) (H :> S :> e) ε
      (boundedDefSelectionGraph #2 #3 #0) ↔
        ∀ B : V, B ∈ e 0 ↔ B ∈ H ∧ B ⊆ e 1 :=
    eval_boundedDefSelectionGraph #2 #3 #0 (H :> S :> e) ε
  have hRaw : Semiformula.Eval (M := V) e ε definablePowerSetCoreFormula ↔
      IsTransitive (e 1) ∧ ∃ S H : V, S = e 1 ∪ {e 1} ∧ H = godelClosure S ∧
        ∀ B : V, B ∈ e 0 ↔ B ∈ H ∧ B ⊆ e 1 := by
    simp only [definablePowerSetCoreFormula, LogicalConnective.HomClass.map_and,
      eval_boundedDefCarrier, Semiterm.val_bvar, Semiformula.eval_ex, hSeed, hHull, hSelection]
    rfl
  rw [hRaw]
  constructor
  · rintro ⟨hA, S, H, rfl, rfl, hSelect⟩
    refine ⟨hA, mem_ext_iff.mpr (fun B ↦ ?_)⟩
    exact (hSelect B).trans (mem_definablePowerSet_iff_godelClosure hA).symm
  · rintro ⟨hA, hD⟩
    refine ⟨hA, e 1 ∪ {e 1}, godelClosure (e 1 ∪ {e 1}), rfl, rfl, ?_⟩
    intro B
    rw [hD, mem_definablePowerSet_iff_godelClosure hA]

/-- Exact agreement with the existing native-formula Def operation.
Neither the formula arity nor its depth is restricted to external naturals. -/
theorem eval_definablePowerSetFormula (D A : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (definablePowerSetFormula D A) ↔
      IsTransitive (A.val e ε) ∧ D.val e ε = definablePowerSet (A.val e ε) := by
  rw [definablePowerSetFormula, Semiformula.eval_substs, Semiformula.eval_map]
  exact eval_definablePowerSetCoreFormula _ _

/-- Totalize the transitive-carrier Def operation by the empty value
off its bounded domain. This default is used only on malformed histories. -/
noncomputable def transitiveDefinablePowerSet (A : V) : V := by
  classical
  exact if IsTransitive A then definablePowerSet A else ∅

theorem transitiveDefinablePowerSet_of_transitive {A : V} (hA : IsTransitive A) :
    transitiveDefinablePowerSet A = definablePowerSet A := by
  simp [transitiveDefinablePowerSet, hA]

theorem transitiveDefinablePowerSet_of_not_transitive {A : V} (hA : ¬IsTransitive A) :
    transitiveDefinablePowerSet A = ∅ := by
  simp [transitiveDefinablePowerSet, hA]

instance transitiveDefinablePowerSet.definable : ℒₛₑₜ-function₁[V] transitiveDefinablePowerSet := by
  have hd : ℒₛₑₜ-relation[V] (fun D A ↦
      (IsTransitive A ∧ D = definablePowerSet A) ∨ (¬IsTransitive A ∧ D = ∅)) := by
    zdef
  apply hd.of_iff
  intro e
  change e 0 = transitiveDefinablePowerSet (e 1) ↔ _
  unfold transitiveDefinablePowerSet
  split_ifs <;> simp_all

end CoreSemantics

private theorem definablePowerSetCoreFormula_singleValued : ZFFormulaSingleValued.{0,
  v} definablePowerSetCoreFormula := by
  intro V _ _ _ e ε y z hy hz
  exact ((eval_definablePowerSetCoreFormula (y :> e) ε).mp hy).2.trans
    ((eval_definablePowerSetCoreFormula (z :> e) ε).mp hz).2.symm

private theorem definablePowerSetCoreFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 definablePowerSetCoreFormula ∧ IsLevyFormula.{0,
      v} 𝚷 1 definablePowerSetCoreFormula := by
  have hDomain : IsLevyFormula.{0, v} 𝚷 1 (∃¹ definablePowerSetCoreFormula) := by
    apply ((IsLevyFormula.of_bounded 𝚷
      (boundedDefCarrier_membershipBounded (#0 : Semiterm ℒₛₑₜ Empty 1))).of_zero).of_equivalent
    intro V _ _ _ e ε
    rw [eval_boundedDefCarrier, Semiformula.eval_ex]
    simp only [eval_definablePowerSetCoreFormula, Semiterm.val_bvar]
    exact ⟨fun h ↦ ⟨definablePowerSet (e 0), h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  exact definablePowerSetCoreFormula_sigmaOne.partialGraph_isDelta_of_domain hDomain
    definablePowerSetCoreFormula_singleValued

theorem definablePowerSetFormula_sigmaOne (D A : Semiterm ℒₛₑₜ ξ n) :
    IsLevyFormula.{u, v} 𝚺 1 (definablePowerSetFormula D A) :=
  (definablePowerSetCoreFormula_sigmaOne.rew
    (Rew.map (id : Fin 2 → Fin 2) (Empty.elim : Empty → ξ))).rew (Rew.subst ![D, A])

theorem definablePowerSetFormula_deltaOne (D A : Semiterm ℒₛₑₜ ξ n) :
    IsLevyFormula.{u, v} 𝚺 1 (definablePowerSetFormula D A) ∧
      IsLevyFormula.{u, v} 𝚷 1 (definablePowerSetFormula D A) :=
  ⟨definablePowerSetFormula_sigmaOne D A,
    (definablePowerSetCoreFormula_deltaOne.2.rew
      (Rew.map (id : Fin 2 → Fin 2) (Empty.elim : Empty → ξ))).rew (Rew.subst ![D, A])⟩

def totalDefinablePowerSetCoreFormula : Semisentence ℒₛₑₜ 2 :=
  definablePowerSetCoreFormula ⋎ (∼ boundedDefCarrier #1 ⋏ membershipBall #0 ⊥)

/-- Fixed total graph of Def on transitive carriers and the empty-set
default otherwise, with arbitrary term arguments and free-name context. -/
def totalDefinablePowerSetFormula (D A : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.map (id : Fin 2 → Fin 2) (Empty.elim : Empty →
    ξ) ▹ totalDefinablePowerSetCoreFormula).subst ![D, A]

private theorem totalDefinablePowerSetCoreFormula_sigmaOne : IsLevyFormula.{0,
  v} 𝚺 1 totalDefinablePowerSetCoreFormula := by
  have hDefault : IsMembershipBounded
      (∼ boundedDefCarrier (#1 : Semiterm ℒₛₑₜ Empty 2) ⋏ membershipBall #0 ⊥) :=
    .and (boundedDefCarrier_membershipBounded _).neg (.ball #0 .falsum)
  exact definablePowerSetCoreFormula_sigmaOne.or ((IsLevyFormula.of_bounded 𝚺 hDefault).of_zero)

section TotalSemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem eval_totalDefinablePowerSetCoreFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε totalDefinablePowerSetCoreFormula ↔
      e 0 = transitiveDefinablePowerSet (e 1) := by
  have hEmpty : Semiformula.Eval (M := V) e ε (membershipBall #0 ⊥) ↔ e 0 = ∅ := by
    simp [mem_ext_iff]
  classical
  simp only [totalDefinablePowerSetCoreFormula, LogicalConnective.HomClass.map_or,
    LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_neg,
    eval_definablePowerSetCoreFormula, eval_boundedDefCarrier, Semiterm.val_bvar, hEmpty]
  by_cases hA : IsTransitive (e 1) <;> simp [transitiveDefinablePowerSet, hA]

theorem eval_totalDefinablePowerSetFormula (D A : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (totalDefinablePowerSetFormula D A) ↔
      D.val e ε = transitiveDefinablePowerSet (A.val e ε) := by
  rw [totalDefinablePowerSetFormula, Semiformula.eval_substs, Semiformula.eval_map]
  exact eval_totalDefinablePowerSetCoreFormula _ _

end TotalSemantics

private theorem totalDefinablePowerSetCoreFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 totalDefinablePowerSetCoreFormula ∧ IsLevyFormula.{0,
      v} 𝚷 1 totalDefinablePowerSetCoreFormula := by
  apply totalDefinablePowerSetCoreFormula_sigmaOne.graph_isDelta
  · intro V _ _ _ e ε y z hy hz
    exact ((eval_totalDefinablePowerSetCoreFormula (y :> e) ε).mp hy).trans
      ((eval_totalDefinablePowerSetCoreFormula (z :> e) ε).mp hz).symm
  · intro V _ _ _ e ε
    exact ⟨transitiveDefinablePowerSet (e 0),
      (eval_totalDefinablePowerSetCoreFormula (transitiveDefinablePowerSet (e 0) :> e) ε).mpr rfl⟩

theorem totalDefinablePowerSetFormula_sigmaOne (D A : Semiterm ℒₛₑₜ ξ n) :
    IsLevyFormula.{u, v} 𝚺 1 (totalDefinablePowerSetFormula D A) :=
  (totalDefinablePowerSetCoreFormula_sigmaOne.rew
    (Rew.map (id : Fin 2 → Fin 2) (Empty.elim : Empty → ξ))).rew (Rew.subst ![D, A])

theorem totalDefinablePowerSetFormula_deltaOne (D A : Semiterm ℒₛₑₜ ξ n) :
    IsLevyFormula.{u, v} 𝚺 1 (totalDefinablePowerSetFormula D A) ∧
      IsLevyFormula.{u, v} 𝚷 1 (totalDefinablePowerSetFormula D A) :=
  ⟨totalDefinablePowerSetFormula_sigmaOne D A,
    (totalDefinablePowerSetCoreFormula_deltaOne.2.rew
      (Rew.map (id : Fin 2 → Fin 2) (Empty.elim : Empty → ξ))).rew (Rew.subst ![D, A])⟩

theorem totalDefinablePowerSetFormula_singleValued :
    ZFFormulaSingleValued.{u, v}
      (totalDefinablePowerSetFormula (#0 : Semiterm ℒₛₑₜ ξ 2) #1) := by
  intro V _ _ _ e ε y z hy hz
  exact ((eval_totalDefinablePowerSetFormula #0 #1 (y :> e) ε).mp hy).trans
    ((eval_totalDefinablePowerSetFormula #0 #1 (z :> e) ε).mp hz).symm

theorem totalDefinablePowerSetFormula_total :
    ZFFormulaTotal.{u, v}
      (totalDefinablePowerSetFormula (#0 : Semiterm ℒₛₑₜ ξ 2) #1) := by
  intro V _ _ _ e ε
  exact ⟨transitiveDefinablePowerSet (e 0),
    (eval_totalDefinablePowerSetFormula #0 #1
      (transitiveDefinablePowerSet (e 0) :> e) ε).mpr rfl⟩

end
end FFL.FirstOrder.SetTheory

/-! ### NativeFiniteDefinability -/

namespace FFL.FirstOrder.SetTheory
section
universe v
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every internally finite subset of a transitive carrier is definable
over it with native finite parameters. The carrier need not be finite;
no external enumeration of the subset or its native arity is used. -/
theorem IsFinite.mem_definablePowerSet_of_subset {A B : V}
    (hFin : IsFinite B) (hA : IsTransitive A) (hBA : B ⊆ A) :
    B ∈ definablePowerSet A := by
  have hClosed := internallyGodelGenerated_closed A
  have hDef : ℒₛₑₜ-predicate[V] (IsInternalGodelGenerated A) :=
    Language.DefinableRel.comp (P := IsInternalGodelGenerated)
      (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0)
  have hEmpty := hClosed.empty_of_nonempty ⟨A, internallyGodelGenerated_self A⟩
  have hGen : IsInternalGodelGenerated A B :=
    hClosed.finite_set hDef hEmpty hFin
      (fun x hx ↦ internallyGodelGenerated_of_mem (hBA x hx))
  exact hGen.mem_definablePowerSet hA hBA

/-- One Def successor contains every native finite subset of the earlier
stage, uniformly even for internally nonstandard finite cardinalities. -/
theorem IsFinite.mem_constructibleHierarchy_succ_of_subset {α B : V}
    (hFin : IsFinite B) (hα : IsOrdinal α) (hBA : B ⊆ constructibleHierarchy α) :
    B ∈ constructibleHierarchy (succ α) := by
  rw [constructibleHierarchy_succ hα]
  exact hFin.mem_definablePowerSet_of_subset (constructibleHierarchy_isTransitive hα) hBA

/-- The bound is three externally fixed successor stages, independent
of the native finite domain. Coordinates may be arbitrary infinite sets. -/
theorem IsInternalAssignment.mem_constructibleHierarchy_advance_three {α A n t : V}
    (ht : IsInternalAssignment A n t) (hα : IsOrdinal α)
    (hω : (ω : V) ⊆ constructibleHierarchy α) (hA : A ⊆ constructibleHierarchy α) :
    t ∈ constructibleHierarchy (constructibleStageAdvance α 3) := by
  have hRows : t ⊆ constructibleHierarchy (constructibleStageAdvance α 2) := by
    intro p hp
    obtain ⟨i, hi, a, ha, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function ht.2 p hp)
    exact kpair_mem_constructibleHierarchy_advance_two hα
      (hω i (IsOrdinal.ω.transitive n ht.1 i hi)) (hA a ha)
  exact ht.finite_graph.mem_constructibleHierarchy_succ_of_subset
    (constructibleStageAdvance_isOrdinal hα 2) hRows

/-- Native finite assignment membership uses one natural-domain witness
and a literal bounded function graph. It does not name the whole omega set. -/
def nativeFiniteAssignmentFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ (boundedNaturalGraph #0 ⋏ boundedFunctionGraph #1 #0 #2)

theorem nativeFiniteAssignmentFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 nativeFiniteAssignmentFormula :=
  (IsLevyFormula.of_bounded 𝚷 (.and (boundedNaturalGraph_membershipBounded _)
    (boundedFunctionGraph_membershipBounded _ _ _))).sigma

theorem eval_nativeFiniteAssignmentFormula (e : Fin 2 → V) :
    V ⊧/e nativeFiniteAssignmentFormula ↔ e 0 ∈ internalFiniteAssignments (e 1) := by
  rw [mem_internalFiniteAssignments_iff_exists]
  simp only [nativeFiniteAssignmentFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedNaturalGraph_iff, eval_boundedFunctionGraph_iff, Semiterm.val_bvar]
  rfl

/-- Exact local semantics only needs transitivity and membership of
each native natural. It does not need omega as a member, operation closure,
or any axioms holding inside the local carrier. -/
theorem evalInSet_nativeFiniteAssignmentFormula {M : V}
    (hTrans : IsTransitive M) (hω : (ω : V) ⊆ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim nativeFiniteAssignmentFormula ↔
      e 0 ∈ internalFiniteAssignments (e 1) := by
  have hBound : IsMembershipBounded
      (boundedNaturalGraph #0 ⋏ boundedFunctionGraph #1 #0 #2 : Semisentence ℒₛₑₜ 3) :=
    .and (boundedNaturalGraph_membershipBounded _) (boundedFunctionGraph_membershipBounded _ _ _)
  have hAt (n : V) (hn : n ∈ M) :
      evalInSet M (n :> e) Empty.elim
        (boundedNaturalGraph #0 ⋏ boundedFunctionGraph #1 #0 #2) ↔
      IsInternalAssignment (e 1) n (e 0) := by
    rw [hBound.evalInSet_iff (fun a ha b hb ↦ hTrans.transitive a ha b hb)
      (n :> e) Empty.elim (Fin.cases hn he) (fun i ↦ nomatch i)]
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
      eval_boundedNaturalGraph_iff, eval_boundedFunctionGraph_iff, Semiterm.val_bvar]
    rfl
  rw [nativeFiniteAssignmentFormula, evalInSet_exs_iff, mem_internalFiniteAssignments_iff_exists]
  exact ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, (hAt n hn).mp h⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, hω n hn.1, (hAt n (hω n hn.1)).mpr hn⟩⟩

/-- The whole native assignment carrier is admitted by one fixed
formula once its individual assignments lie in the transitive carrier.
No operation closure of that carrier is required. -/
theorem internalFiniteAssignments_mem_definablePowerSet_of_subset {M A : V}
    (hTrans : IsTransitive M) (hω : (ω : V) ⊆ M) (hA : A ∈ M)
    (hSub : internalFiniteAssignments A ⊆ M) :
    internalFiniteAssignments A ∈ definablePowerSet M := by
  apply mem_definablePowerSet_of_evalInSet nativeFiniteAssignmentFormula ![A]
    (by intro i; fin_cases i; exact hA) hSub
  intro t ht
  exact (evalInSet_nativeFiniteAssignmentFormula hTrans hω (t :> ![A])
    (Fin.cases ht (Fin.cases hA (fun i ↦ Fin.elim0 i)))).symm

/-- Uniform collection of all native finite assignments costs four
successor stages, not a number of stages depending on the native arity. -/
theorem internalFiniteAssignments_mem_constructibleHierarchy_advance_four {α A : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hA : A ⊆ constructibleHierarchy α)
    (hAM : A ∈ constructibleHierarchy (constructibleStageAdvance α 3)) :
    internalFiniteAssignments A ∈ constructibleHierarchy (constructibleStageAdvance α 4) := by
  change internalFiniteAssignments A ∈
    constructibleHierarchy (succ (constructibleStageAdvance α 3))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hα 3)]
  apply internalFiniteAssignments_mem_definablePowerSet_of_subset
    (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hα 3))
    (subset_trans hω (constructibleHierarchy_advance_mono hα (show 0 ≤ 3 by decide))) hAM
  intro t ht
  exact (mem_internalFiniteAssignments_iff.mp ht).mem_constructibleHierarchy_advance_three hα hω hA

theorem internalFiniteAssignments_constructibleHierarchy_mem_advance_four {α : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    internalFiniteAssignments (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance α 4) :=
  internalFiniteAssignments_mem_constructibleHierarchy_advance_four hα hω (subset_refl _)
    (constructibleHierarchy_advance_mono hα (show 1 ≤ 3 by decide) _
      (constructibleHierarchy_mem_succ hα))

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelLocalGeneration -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] {ξ : Type*} {n : ℕ}

/-- Fixed closed-formula substitution commutes with set-relative truth.
The parameter tuple belongs to the carrier, but the carrier need not
satisfy any axioms or be transitive. -/
theorem evalInSet_closed_subst (M : V) {n m : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (σ : Fin n → Semiterm ℒₛₑₜ Empty m)
    (e : Fin m → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (φ.subst σ) ↔
      evalInSet M (fun i ↦ (σ i).val e Empty.elim) Empty.elim φ :=
  (evalInClass_mem_iff_evalInSet M (φ.subst σ) e).symm.trans
    ((evalInClass_subst {x : V | x ∈ M} φ σ e he).trans
      (evalInClass_mem_iff_evalInSet M φ _))

/-- The seed and arbitrary finite seed-valued input environment. The
grammar and evaluation certificate is supplied separately; the whole
operation hull is not named or collected. -/
def boundedInternalGodelGenerationInputs (A S N E : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedDefSeedGraph S A ⋏ (boundedNaturalGraph N ⋏ boundedFunctionGraph E N S)

theorem boundedInternalGodelGenerationInputs_membershipBounded
    (A S N E : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalGodelGenerationInputs A S N E) :=
  .and (boundedDefSeedGraph_membershipBounded _ _)
    (.and (boundedNaturalGraph_membershipBounded _) (boundedFunctionGraph_membershipBounded _ _ _))

/-- One fixed local definition of native operation generation, with
output-first order (B, A). Any native finite environment in A union {A}
is allowed; it is not required to carry a distinguished input position. -/
def internalGodelGenerationFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ (∃¹ (∃¹ (∃¹ (boundedInternalGodelGenerationInputs #5 #3 #2 #1 ⋏
    internalGodelEvaluationFormula.subst ![#4, #1, #2, #0]))))

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalGodelGenerationInputs (A S N E : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedInternalGodelGenerationInputs A S N E) ↔
      S.val e ε = A.val e ε ∪ {A.val e ε} ∧
        N.val e ε ∈ (ω : V) ∧ E.val e ε ∈ S.val e ε ^ N.val e ε := by
  simp only [boundedInternalGodelGenerationInputs, LogicalConnective.HomClass.map_and,
    eval_boundedDefSeedGraph, eval_boundedNaturalGraph_iff, eval_boundedFunctionGraph_iff]
  rfl


/-- Allowing arbitrary finite seed-valued environments gives exactly
the existing native generated class. Finite parameter amalgamation and
native structural induction, not an external finite decoding, justify
the direction without a distinguished carrier input. -/
theorem isInternalGodelGenerated_iff_seedEvaluation {A B : V} :
    IsInternalGodelGenerated A B ↔ ∃ N E C : V,
      N ∈ (ω : V) ∧ E ∈ (A ∪ ({A} : V)) ^ N ∧
        IsInternalGodelExpression N C ∧ B = internalGodelEval E C := by
  constructor
  · rintro ⟨n, v, c, hv, hc, hB⟩
    exact ⟨succ n, internalGodelInputAssignment A n v, c, ω_succ_closed hv.1,
      (internalGodelInputAssignment_valid hv).2, hc, hB⟩
  · rintro ⟨N, E, C, _hN, hE, hC, rfl⟩
    apply hC.eval_mem_definableClass (by zdef) (internallyGodelGenerated_closed A) E
    intro i hi
    have hValue := range_subset_of_mem_function hE _ (value_mem_range hE hi)
    rcases mem_union_iff.mp hValue with hA | hA
    · exact internallyGodelGenerated_of_mem hA
    · exact (mem_singleton_iff.mp hA) ▸ internallyGodelGenerated_self A

theorem eval_internalGodelGenerationFormula (w : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) w ε internalGodelGenerationFormula ↔
      IsInternalGodelGenerated (w 1) (w 0) := by
  have hEval (S N E C : V) :
      Semiformula.Eval (M := V) (C :> E :> N :> S :> w) ε
        (internalGodelEvaluationFormula.subst ![#4, #1, #2, #0]) ↔
          IsInternalGodelExpression N C ∧ w 0 = internalGodelEval E C := by
    rw [Semiformula.eval_substs]
    exact eval_internalGodelEvaluationFormula _ ε
  simp only [internalGodelGenerationFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, eval_boundedInternalGodelGenerationInputs,
    Semiterm.val_bvar, hEval]
  change (∃ S N E C : V, (S = w 1 ∪ {w 1} ∧ N ∈ (ω : V) ∧ E ∈ S ^ N) ∧
    IsInternalGodelExpression N C ∧ w 0 = internalGodelEval E C) ↔ _
  rw [isInternalGodelGenerated_iff_seedEvaluation]
  constructor
  · rintro ⟨S, N, E, C, ⟨rfl, hN, hE⟩, hC, hB⟩
    exact ⟨N, E, C, hN, hE, hC, hB⟩
  · rintro ⟨N, E, C, hN, hE, hC, hB⟩
    exact ⟨w 1 ∪ {w 1}, N, E, C, ⟨rfl, hN, hE⟩, hC, hB⟩

/-- Local truth of the fixed native generation formula agrees exactly
with the unchanged ambient generated predicate. The transitive carrier
is only required to be closed under the ten operations and contain zero;
no local ZF instance or whole-omega-hull membership is assumed. -/
theorem evalInSet_internalGodelGenerationFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (w : Fin 2 → V) (hw : ∀ i, w i ∈ M) :
    evalInSet M w Empty.elim internalGodelGenerationFormula ↔
      IsInternalGodelGenerated (w 1) (w 0) := by
  have hBody (S N E C : V) (hS : S ∈ M) (hN : N ∈ M) (hE : E ∈ M) (hC : C ∈ M) :
      evalInSet M (C :> E :> N :> S :> w) Empty.elim
        (boundedInternalGodelGenerationInputs #5 #3 #2 #1 ⋏
          internalGodelEvaluationFormula.subst ![#4, #1, #2, #0]) ↔
        (S = w 1 ∪ {w 1} ∧ N ∈ (ω : V) ∧ E ∈ S ^ N) ∧
          IsInternalGodelExpression N C ∧ w 0 = internalGodelEval E C := by
    have hEnv : ∀ i, (C :> E :> N :> S :> w) i ∈ M :=
      Fin.cases hC (Fin.cases hE (Fin.cases hN (Fin.cases hS hw)))
    rw [evalInSet_and_iff,
      (boundedInternalGodelGenerationInputs_membershipBounded #5 #3 #2 #1).evalInSet_iff
        (fun a ha b hb ↦ hTrans.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i),
      eval_boundedInternalGodelGenerationInputs]
    apply and_congr_right
    rintro ⟨_hSeed, _hNat, hFunction⟩
    rw [evalInSet_closed_subst M internalGodelEvaluationFormula ![#4, #1, #2, #0] _ hEnv]
    have hValues : (fun i : Fin 4 ↦
        ((![#4, #1, #2, #0] : Fin 4 →
          Semiterm ℒₛₑₜ Empty 6) i).val (C :> E :> N :> S :> w) Empty.elim) = ![w 0, E, N, C] := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j ↦ Fin.elim0 j)))) i
    rw [hValues]
    exact evalInSet_internalGodelEvaluationFormula hTrans hM hEmpty ![w 0, E, N, C]
      (Fin.cases (hw 0) (Fin.cases hE (Fin.cases hN (Fin.cases hC (fun j ↦ Fin.elim0 j)))))
      (fun i hi ↦ hTrans.transitive S hS _
        (range_subset_of_mem_function hFunction _ (value_mem_range hFunction hi)))
  simp only [internalGodelGenerationFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨S, hS, N, hN, E, hE, C, hC, hCheck⟩
    obtain ⟨⟨rfl, hNω, hFunction⟩, hGrammar, hValue⟩ := (hBody S N E C hS hN hE hC).mp hCheck
    exact isInternalGodelGenerated_iff_seedEvaluation.mpr ⟨N, E, C, hNω, hFunction, hGrammar,
      hValue⟩
  · rintro ⟨n, v, c, hv, hc, hB⟩
    let S := w 1 ∪ ({w 1} : V)
    let E := internalGodelInputAssignment (w 1) n v
    have hS : S ∈ M := hM.binaryUnion (hw 1) (hM.singleton (hw 1))
    have hSub : S ⊆ M := by
      intro x hx
      rcases mem_union_iff.mp hx with hx | hx
      · exact hTrans.transitive (w 1) (hw 1) x hx
      · exact (mem_singleton_iff.mp hx) ▸ hw 1
    have hE : E ∈ M := hM.assignment_mem hEmpty (internalGodelInputAssignment_valid hv) hSub
    have hN : succ n ∈ M := hM.naturals_subset hEmpty _ (ω_succ_closed hv.1)
    have hC : c ∈ M := hM.hf_subset hEmpty _ hc.mem_cumulativeHierarchy_omega
    refine ⟨S, hS, succ n, hN, E, hE, c, hC, (hBody S (succ n) E c hS hN hE hC).mpr ?_⟩
    exact ⟨⟨rfl, ω_succ_closed hv.1, (internalGodelInputAssignment_valid hv).2⟩, hc, hB⟩

end
end FFL.FirstOrder.SetTheory

/-! ### LevyConstructibleHierarchy -/

namespace FFL.FirstOrder.SetTheory
section
universe v

/-- The typed successor operation is used only to obtain a total Sigma-one
step on arbitrary histories. Its values on actual constructible stages
are proved to agree with the original native Def operation below. -/
def constructibleSuccessorLimitFormula : Semisentence ℒₛₑₜ 2 :=
  levySuccLimitStepFormula boundedIsEmpty (totalDefinablePowerSetFormula #0 #1)

/-- A fixed ordinal-guarded graph for the existing constructible hierarchy. -/
def constructibleHierarchyFormula : Semisentence ℒₛₑₜ 2 :=
  levyOrdinalRecursionFormula constructibleSuccessorLimitFormula

/-- Membership in a specified constructible stage, with input order (x,alpha). -/
def constructibleStageMembershipFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ (constructibleHierarchyFormula.subst ![#0, #2] ⋏
    .rel Language.Set.Rel.mem ![#1, #0])

/-- Unbounded constructibility is existential over stages and is asserted
Sigma-one only, not Delta-one. -/
def isConstructibleFormula : Semisentence ℒₛₑₜ 1 :=
  ∃¹ (∃¹ (constructibleHierarchyFormula.subst ![#0, #1] ⋏
    .rel Language.Set.Rel.mem ![#2, #0]))

theorem constructibleSuccessorLimitFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleSuccessorLimitFormula :=
  ((IsLevyFormula.of_bounded 𝚺 boundedIsEmpty_membershipBounded).of_zero).succLimitStep
    (totalDefinablePowerSetFormula_sigmaOne #0 #1)

section Semantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_constructibleSuccessorLimitFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε constructibleSuccessorLimitFormula ↔
      e 0 = IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet (e 1) := by
  have hInitial (w : Fin 1 → V) :
      Semiformula.Eval (M := V) w ε boundedIsEmpty ↔ w 0 = ∅ := by
    have hε : ε = Empty.elim := by funext i; exact Empty.elim i
    rw [hε, eval_boundedIsEmpty_iff, isEmpty_iff_eq_empty]
  have hStep (w : Fin 2 → V) :
      Semiformula.Eval (M := V) w ε (totalDefinablePowerSetFormula #0 #1) ↔
        w 0 = transitiveDefinablePowerSet (w 1) :=
    eval_totalDefinablePowerSetFormula #0 #1 w ε
  exact eval_levySuccLimitStepFormula _ _ ∅ transitiveDefinablePowerSet ε
    hInitial hStep e

/-- The new typed-step recursion has exactly the old hierarchy values at
every native ordinal. No assertion is made about off-ordinal defaults. -/
theorem transitiveDefRecursion_eq_constructibleHierarchy {α : V} (hα : IsOrdinal α) :
    IsOrdinal.transfiniteRecursionValueFn
      (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) α =
        constructibleHierarchy α := by
  apply IsOrdinal.succLimit_values_eq_of_step_agrees ∅ definablePowerSet
    transitiveDefinablePowerSet definablePowerSet.definable
    transitiveDefinablePowerSet.definable ?_ hα
  intro β hβ
  exact transitiveDefinablePowerSet_of_transitive (constructibleHierarchy_isTransitive hβ)

theorem eval_constructibleHierarchyFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε constructibleHierarchyFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1) := by
  rw [constructibleHierarchyFormula,
    eval_levyOrdinalRecursionFormula constructibleSuccessorLimitFormula
      (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) ε
      (fun w ↦ eval_constructibleSuccessorLimitFormula w ε) e]
  change (IsOrdinal (e 1) ∧ e 0 =
    IsOrdinal.transfiniteRecursionValueFn
      (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 1)) ↔ _
  exact and_congr_right (fun hα ↦ by
    rw [transitiveDefRecursion_eq_constructibleHierarchy hα])

theorem eval_constructibleStageMembershipFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε constructibleStageMembershipFormula ↔
      IsOrdinal (e 1) ∧ e 0 ∈ constructibleHierarchy (e 1) := by
  have hGraph (Y : V) :
      Semiformula.Eval (M := V) (Y :> e) ε
        (constructibleHierarchyFormula.subst ![#0, #2]) ↔
          IsOrdinal (e 1) ∧ Y = constructibleHierarchy (e 1) := by
    rw [Semiformula.eval_substs]
    exact eval_constructibleHierarchyFormula _ ε
  simp only [constructibleStageMembershipFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, hGraph, Semiformula.eval_rel₂,
    Semiterm.val_bvar, Matrix.cons_val_zero]
  change (∃ Y, (IsOrdinal (e 1) ∧ Y = constructibleHierarchy (e 1)) ∧ e 0 ∈ Y) ↔ _
  constructor
  · rintro ⟨Y, ⟨hα, rfl⟩, hx⟩
    exact ⟨hα, hx⟩
  · rintro ⟨hα, hx⟩
    exact ⟨_, ⟨hα, rfl⟩, hx⟩

theorem eval_isConstructibleFormula (e : Fin 1 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε isConstructibleFormula ↔ IsConstructible (e 0) := by
  have hGraph (α Y : V) :
      Semiformula.Eval (M := V) (Y :> α :> e) ε
        (constructibleHierarchyFormula.subst ![#0, #1]) ↔
          IsOrdinal α ∧ Y = constructibleHierarchy α := by
    rw [Semiformula.eval_substs]
    exact eval_constructibleHierarchyFormula _ ε
  simp only [isConstructibleFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, hGraph, Semiformula.eval_rel₂,
    Semiterm.val_bvar, Matrix.cons_val_zero]
  change (∃ α Y, (IsOrdinal α ∧ Y = constructibleHierarchy α) ∧ e 0 ∈ Y) ↔ _
  constructor
  · rintro ⟨α, Y, ⟨hα, rfl⟩, hx⟩
    exact ⟨α, hα, hx⟩
  · rintro ⟨α, hα, hx⟩
    exact ⟨α, _, ⟨hα, rfl⟩, hx⟩

end Semantics

theorem constructibleSuccessorLimitFormula_singleValued :
    ZFFormulaSingleValued.{0, v} constructibleSuccessorLimitFormula := by
  intro V _ _ _ e ε y z hy hz
  exact ((eval_constructibleSuccessorLimitFormula (y :> e) ε).mp hy).trans
    ((eval_constructibleSuccessorLimitFormula (z :> e) ε).mp hz).symm

theorem constructibleSuccessorLimitFormula_total :
    ZFFormulaTotal.{0, v} constructibleSuccessorLimitFormula := by
  intro V _ _ _ e ε
  exact ⟨_, (eval_constructibleSuccessorLimitFormula
    (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet (e 0) :> e) ε).mpr rfl⟩

/-- The graph of the original native L hierarchy is uniformly Delta-one,
with the bounded ordinal domain explicit. -/
theorem constructibleHierarchyFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleHierarchyFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 constructibleHierarchyFormula :=
  constructibleSuccessorLimitFormula_sigmaOne.ordinalRecursionGraph_delta
    constructibleSuccessorLimitFormula_singleValued constructibleSuccessorLimitFormula_total

theorem constructibleStageMembershipFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleStageMembershipFormula :=
  ((constructibleHierarchyFormula_deltaOne.1.rew (Rew.subst ![#0, #2])).and
    (IsLevyFormula.mem 𝚺 1 #1 #0)).exs

theorem isConstructibleFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 isConstructibleFormula :=
  ((constructibleHierarchyFormula_deltaOne.1.rew (Rew.subst ![#0, #1])).and
    (IsLevyFormula.mem 𝚺 1 #2 #0)).exs.exs

/-- Specified-stage membership is Delta-one. The ordinal guard prevents
the universal countercertificate from becoming vacuously true off-domain. -/
theorem constructibleStageMembershipFormula_piOne :
    IsLevyFormula.{0, v} 𝚷 1 constructibleStageMembershipFormula := by
  let bad : Semisentence ℒₛₑₜ 2 :=
    ∃¹ (constructibleHierarchyFormula.subst ![#0, #2] ⋏
      .nrel Language.Set.Rel.mem ![#1, #0])
  let ord : Semisentence ℒₛₑₜ 2 := IsOrdinal.dfn.subst ![#1]
  have hBad : IsLevyFormula.{0, v} 𝚺 1 bad :=
    ((constructibleHierarchyFormula_deltaOne.1.rew (Rew.subst ![#0, #2])).and
      (IsLevyFormula.mem 𝚷 1 #1 #0).neg).exs
  have hOrd : IsLevyFormula.{0, v} 𝚷 1 ord :=
    ((IsLevyFormula.of_bounded 𝚷 isOrdinal_membershipBounded).rew
      (Rew.subst ![#1])).of_zero
  apply (hOrd.and hBad.neg).of_equivalent
  intro V _ _ _ e ε
  have hOrdEval : Semiformula.Eval (M := V) e ε ord ↔ IsOrdinal (e 1) := by
    change Semiformula.Eval (M := V) e ε (IsOrdinal.dfn.subst ![#1]) ↔ _
    rw [Semiformula.eval_substs]
    have hε : ε = Empty.elim := by funext i; exact Empty.elim i
    rw [hε]
    exact Defined.eval_iff (M := V) (φ := IsOrdinal.dfn) (fun _ : Fin 1 ↦ e 1)
  have hGraph (Y : V) :
      Semiformula.Eval (M := V) (Y :> e) ε
        (constructibleHierarchyFormula.subst ![#0, #2]) ↔
          IsOrdinal (e 1) ∧ Y = constructibleHierarchy (e 1) := by
    rw [Semiformula.eval_substs]
    exact eval_constructibleHierarchyFormula _ ε
  have hBadEval : Semiformula.Eval (M := V) e ε bad ↔
      IsOrdinal (e 1) ∧ e 0 ∉ constructibleHierarchy (e 1) := by
    simp only [bad, Semiformula.eval_ex, LogicalConnective.HomClass.map_and,
      hGraph, Semiformula.eval_nrel₂, Semiterm.val_bvar, Matrix.cons_val_zero]
    change (∃ Y, (IsOrdinal (e 1) ∧ Y = constructibleHierarchy (e 1)) ∧
      e 0 ∉ Y) ↔ _
    constructor
    · rintro ⟨Y, ⟨hα, rfl⟩, hx⟩
      exact ⟨hα, hx⟩
    · rintro ⟨hα, hx⟩
      exact ⟨_, ⟨hα, rfl⟩, hx⟩
  rw [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_neg,
    hOrdEval, hBadEval, eval_constructibleStageMembershipFormula]
  constructor
  · rintro ⟨hα, hNot⟩
    refine ⟨hα, ?_⟩
    by_contra hx
    exact hNot ⟨hα, hx⟩
  · rintro ⟨hα, hx⟩
    exact ⟨hα, fun h ↦ h.2 hx⟩

theorem constructibleStageMembershipFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleStageMembershipFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 constructibleStageMembershipFormula :=
  ⟨constructibleStageMembershipFormula_sigmaOne, constructibleStageMembershipFormula_piOne⟩

end
end FFL.FirstOrder.SetTheory
