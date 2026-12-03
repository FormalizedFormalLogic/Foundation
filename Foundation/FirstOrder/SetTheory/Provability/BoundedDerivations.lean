module

public import Foundation.FirstOrder.SetTheory.Provability.BoundedAxioms
public import Foundation.FirstOrder.SetTheory.Provability.BoundedOps
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSubst
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Tait
public import Foundation.FirstOrder.SetTheory.Provability.ZFProvability

/-!
# Bounded Derivation Certificates and Sigma-1 Completeness

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetTaitRuleCertificate -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Every clause has arguments T,H,Γ,W; T and H remain external sets,
not members of the finite certificate support. -/
def boundedInternalSetTaitIdentityClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #2 (membershipBex #3
    (boundedInternalSetNegContainerWitness.subst ![#0, #1, #5]))

/-- The axiom leaf is factored independently of the other nine rules.
The supplied formula has argument order theory, formula, support. -/
def boundedInternalSetTaitAxiomClause (ax : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 4 :=
  membershipBex #2 (ax.subst ![#1, #0, #4])

def boundedInternalSetTaitVerumClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #2 (boundedInternalSetVerumGraph #0)

def boundedInternalSetTaitAndClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #4
    (membershipBex #4 (membershipBex #5
      (boundedInternalSetAndGraph #2 #4 #3 ⋏
        (boundedInsertGraph #1 #4 #7 ⋏ boundedInsertGraph #0 #3 #7))))))

def boundedInternalSetTaitOrClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #4
    (membershipBex #6 (membershipBex #5
      (boundedInternalSetOrGraph #2 #4 #3 ⋏
        (boundedInsertGraph #1 #3 #7 ⋏ boundedInsertGraph #0 #4 #1))))))

def boundedInternalSetTaitAllClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #3 (membershipBex #5
    (membershipBex #6 (membershipBex #5
      (boundedInternalSetAllGraph #3 #4 ⋏
        (boundedInternalSetSyntacticFreeWitness.subst ![#2, #4, #8] ⋏
          (boundedInternalSetShiftSequentWitness.subst ![#1, #7, #8] ⋏
            boundedInsertGraph #0 #2 #1)))))))

def boundedInternalSetTaitExsClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #4
    (membershipBex #6 (membershipBex #5
      (boundedInternalSetExsGraph #2 #4 ⋏
        (boundedInternalSetSyntacticSubstWitness.subst ![#1, #3, #4, #8] ⋏
          boundedInsertGraph #0 #1 #7))))))

def boundedInternalSetTaitWeakeningClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #1 (membershipBall #0 (Semiformula.rel Language.Set.Rel.mem ![#0, #4]))

def boundedInternalSetTaitShiftClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #1 (boundedInternalSetShiftSequentWitness.subst ![#3, #0, #4])

def boundedInternalSetTaitCutClause : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #3 (membershipBex #4
    (boundedInternalSetNegContainerWitness.subst ![#2, #3, #7] ⋏
      (boundedInsertGraph #1 #3 #6 ⋏ (boundedInsertGraph #0 #2 #6 ⋏
        boundedInternalSetSequentContainerWitness.subst ![#1, #7]))))))

/-- The actual ten native Tait branches, with only the axiom predicate
abstracted. There is no raw syntax recognizer or unbounded graph call in
the checking matrix when that supplied predicate is membership-bounded. -/
def boundedInternalSetTaitRuleWitnessWithAxiom (ax : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetSequentContainerWitness.subst ![#2, #3] ⋏
    (boundedInternalSetTaitIdentityClause ⋎ boundedInternalSetTaitAxiomClause ax ⋎
      boundedInternalSetTaitVerumClause ⋎ boundedInternalSetTaitAndClause ⋎
      boundedInternalSetTaitOrClause ⋎ boundedInternalSetTaitAllClause ⋎
      boundedInternalSetTaitExsClause ⋎ boundedInternalSetTaitWeakeningClause ⋎
      boundedInternalSetTaitShiftClause ⋎ boundedInternalSetTaitCutClause)

def boundedInternalSetTaitAxiomMembership : Semisentence ℒₛₑₜ 3 :=
  Semiformula.rel Language.Set.Rel.mem ![#1, #0]

def boundedInternalSetTaitRuleWitness : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetTaitRuleWitnessWithAxiom boundedInternalSetTaitAxiomMembership

theorem boundedInternalSetTaitIdentityClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitIdentityClause :=
  .bex #2 (.bex #3 (boundedInternalSetNegContainerWitness_membershipBounded.subst _))

theorem boundedInternalSetTaitAxiomClause_membershipBounded {ax : Semisentence ℒₛₑₜ 3}
    (hax : IsMembershipBounded ax) : IsMembershipBounded (boundedInternalSetTaitAxiomClause ax) :=
  .bex #2 (hax.subst _)

theorem boundedInternalSetTaitVerumClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitVerumClause :=
  .bex #2 (boundedInternalSetVerumGraph_membershipBounded _)

theorem boundedInternalSetTaitAndClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitAndClause :=
  .bex #3 (.bex #4 (.bex #4 (.bex #4 (.bex #5
    (.and (boundedInternalSetAndGraph_membershipBounded _ _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (boundedInsertGraph_membershipBounded _ _ _)))))))

theorem boundedInternalSetTaitOrClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitOrClause :=
  .bex #3 (.bex #4 (.bex #4 (.bex #6 (.bex #5
    (.and (boundedInternalSetOrGraph_membershipBounded _ _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (boundedInsertGraph_membershipBounded _ _ _)))))))

theorem boundedInternalSetTaitAllClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitAllClause :=
  .bex #3 (.bex #3 (.bex #5 (.bex #6 (.bex #5
    (.and (boundedInternalSetAllGraph_membershipBounded _ _)
      (.and (boundedInternalSetSyntacticFreeWitness_membershipBounded.subst _)
        (.and (boundedInternalSetShiftSequentWitness_membershipBounded.subst _)
          (boundedInsertGraph_membershipBounded _ _ _))))))))

theorem boundedInternalSetTaitExsClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitExsClause :=
  .bex #3 (.bex #4 (.bex #4 (.bex #6 (.bex #5
    (.and (boundedInternalSetExsGraph_membershipBounded _ _)
      (.and (boundedInternalSetSyntacticSubstWitness_membershipBounded.subst _)
        (boundedInsertGraph_membershipBounded _ _ _)))))))

theorem boundedInternalSetTaitWeakeningClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitWeakeningClause :=
  .bex #1 (.ball #0 (.rel _ _))

theorem boundedInternalSetTaitShiftClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitShiftClause :=
  .bex #1 (boundedInternalSetShiftSequentWitness_membershipBounded.subst _)

theorem boundedInternalSetTaitCutClause_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitCutClause :=
  .bex #3 (.bex #4 (.bex #3 (.bex #4
    (.and (boundedInternalSetNegContainerWitness_membershipBounded.subst _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (boundedInternalSetSequentContainerWitness_membershipBounded.subst _)))))))

theorem boundedInternalSetTaitRuleWitnessWithAxiom_membershipBounded
    {ax : Semisentence ℒₛₑₜ 3} (hax : IsMembershipBounded ax) :
    IsMembershipBounded (boundedInternalSetTaitRuleWitnessWithAxiom ax) :=
  .and (boundedInternalSetSequentContainerWitness_membershipBounded.subst _)
    (.or boundedInternalSetTaitIdentityClause_membershipBounded
      (.or (boundedInternalSetTaitAxiomClause_membershipBounded hax)
        (.or boundedInternalSetTaitVerumClause_membershipBounded
          (.or boundedInternalSetTaitAndClause_membershipBounded
            (.or boundedInternalSetTaitOrClause_membershipBounded
              (.or boundedInternalSetTaitAllClause_membershipBounded
                (.or boundedInternalSetTaitExsClause_membershipBounded
                  (.or boundedInternalSetTaitWeakeningClause_membershipBounded
                    (.or boundedInternalSetTaitShiftClause_membershipBounded
                      boundedInternalSetTaitCutClause_membershipBounded)))))))))

theorem boundedInternalSetTaitAxiomMembership_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitAxiomMembership := .rel _ _

theorem boundedInternalSetTaitRuleWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitRuleWitness :=
  boundedInternalSetTaitRuleWitnessWithAxiom_membershipBounded
    boundedInternalSetTaitAxiomMembership_membershipBounded

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetTaitIdentityClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitIdentityClause ↔
      ∃ p ∈ e 2, ∃ q ∈ e 2, V ⊧/![q, p, e 3] boundedInternalSetNegContainerWitness := by
  simp [-Defined.eval_iff, boundedInternalSetTaitIdentityClause]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetTaitAxiomClause_iff (ax : Semisentence ℒₛₑₜ 3) (e : Fin 4 → V) :
    V ⊧/e (boundedInternalSetTaitAxiomClause ax) ↔
      ∃ p ∈ e 2, V ⊧/![e 0, p, e 3] ax := by
  simp [-Defined.eval_iff, boundedInternalSetTaitAxiomClause]

theorem eval_boundedInternalSetTaitVerumClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitVerumClause ↔ (internalSetVerum : V) ∈ e 2 := by
  simp [-Defined.eval_iff, boundedInternalSetTaitVerumClause, eval_boundedInternalSetVerumGraph_iff]

theorem eval_boundedInternalSetTaitAndClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitAndClause ↔
      ∃ p ∈ e 3, ∃ q ∈ e 3, ∃ a ∈ e 2, ∃ P ∈ e 1, ∃ Q ∈ e 1,
        a = internalSetAnd p q ∧ P = insert p (e 2) ∧ Q = insert q (e 2) := by
  simp [-Defined.eval_iff, boundedInternalSetTaitAndClause, eval_boundedInternalSetAndGraph_iff,
    eval_boundedInsertGraph_iff]

theorem eval_boundedInternalSetTaitOrClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitOrClause ↔
      ∃ p ∈ e 3, ∃ q ∈ e 3, ∃ a ∈ e 2, ∃ u ∈ e 3, ∃ P ∈ e 1,
        a = internalSetOr p q ∧ u = insert q (e 2) ∧ P = insert p u := by
  simp [-Defined.eval_iff, boundedInternalSetTaitOrClause, eval_boundedInternalSetOrGraph_iff,
    eval_boundedInsertGraph_iff]

theorem eval_boundedInternalSetTaitAllClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitAllClause ↔
      ∃ p ∈ e 3, ∃ a ∈ e 2, ∃ f ∈ e 3, ∃ S ∈ e 3, ∃ P ∈ e 1,
        a = internalSetAll p ∧ (V ⊧/![f, p, e 3] boundedInternalSetSyntacticFreeWitness) ∧
          (V ⊧/![S, e 2, e 3] boundedInternalSetShiftSequentWitness) ∧ P = insert f S := by
  simp [-Defined.eval_iff, boundedInternalSetTaitAllClause, eval_boundedInternalSetAllGraph_iff,
    eval_boundedInsertGraph_iff,
    -eval_boundedInternalSetSyntacticFreeWitness_iff]

theorem eval_boundedInternalSetTaitExsClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitExsClause ↔
      ∃ p ∈ e 3, ∃ t ∈ e 3, ∃ a ∈ e 2, ∃ s ∈ e 3, ∃ P ∈ e 1,
        a = internalSetExs p ∧ (V ⊧/![s, t, p, e 3] boundedInternalSetSyntacticSubstWitness) ∧
          P = insert s (e 2) := by
  simp [-Defined.eval_iff, boundedInternalSetTaitExsClause, eval_boundedInternalSetExsGraph_iff,
    eval_boundedInsertGraph_iff]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetTaitWeakeningClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitWeakeningClause ↔ ∃ Δ ∈ e 1, Δ ⊆ e 2 := by
  simp [-Defined.eval_iff, boundedInternalSetTaitWeakeningClause, subset_def, rel_mem_iff]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetTaitShiftClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitShiftClause ↔
      ∃ Δ ∈ e 1, V ⊧/![e 2, Δ, e 3] boundedInternalSetShiftSequentWitness := by
  simp [-Defined.eval_iff, boundedInternalSetTaitShiftClause]

theorem eval_boundedInternalSetTaitCutClause_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitCutClause ↔
      ∃ p ∈ e 3, ∃ n ∈ e 3, ∃ P ∈ e 1, ∃ Q ∈ e 1,
        (V ⊧/![n, p, e 3] boundedInternalSetNegContainerWitness) ∧ P = insert p (e 2) ∧
          Q = insert n (e 2) ∧ (V ⊧/![P, e 3] boundedInternalSetSequentContainerWitness) := by
  simp [-Defined.eval_iff, boundedInternalSetTaitCutClause, eval_boundedInsertGraph_iff]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem eval_boundedInternalSetTaitAxiomMembership_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTaitAxiomMembership ↔ e 1 ∈ e 0 := by
  simp [boundedInternalSetTaitAxiomMembership, rel_mem_iff]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetTaitRuleWitness_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetTaitRuleWitness ↔
      (V ⊧/![e 2, e 3] boundedInternalSetSequentContainerWitness) ∧
        ((V ⊧/e boundedInternalSetTaitIdentityClause) ∨
          (V ⊧/e (boundedInternalSetTaitAxiomClause boundedInternalSetTaitAxiomMembership)) ∨
          (V ⊧/e boundedInternalSetTaitVerumClause) ∨ (V ⊧/e boundedInternalSetTaitAndClause) ∨
          (V ⊧/e boundedInternalSetTaitOrClause) ∨ (V ⊧/e boundedInternalSetTaitAllClause) ∨
          (V ⊧/e boundedInternalSetTaitExsClause) ∨ (V ⊧/e boundedInternalSetTaitWeakeningClause) ∨
          (V ⊧/e boundedInternalSetTaitShiftClause) ∨ (V ⊧/e boundedInternalSetTaitCutClause)) := by
  simp [-Defined.eval_iff, boundedInternalSetTaitRuleWitness,
    boundedInternalSetTaitRuleWitnessWithAxiom]

private theorem free_witness_mono {y p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y, p, W] boundedInternalSetSyntacticFreeWitness) :
    V ⊧/![y, p, D] boundedInternalSetSyntacticFreeWitness := by
  apply (eval_boundedInternalSetSyntacticFreeWitness_iff ![y, p, D]).mpr
  exact boundedInternalSetSyntacticOperationWitness_mono_support .free hWD
    ((eval_boundedInternalSetSyntacticFreeWitness_iff ![y, p, W]).mp h)

private theorem subst_witness_mono {y t p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y, t, p, W] boundedInternalSetSyntacticSubstWitness) :
    V ⊧/![y, t, p, D] boundedInternalSetSyntacticSubstWitness :=
  boundedInternalSetSyntacticOperationWitness_mono_support .subst hWD h

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem identity_clause_mono {T H Γ W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitIdentityClause) :
    V ⊧/![T, H, Γ, D] boundedInternalSetTaitIdentityClause := by
  obtain ⟨p, hp, q, hq, hNeg⟩ := (eval_boundedInternalSetTaitIdentityClause_iff ![T, H, Γ, W]).mp h
  exact (eval_boundedInternalSetTaitIdentityClause_iff ![T, H, Γ, D]).mpr
    ⟨p, hp, q, hq, boundedInternalSetNegContainerWitness_mono_support (y := q) (p := p) hWD hNeg⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem axiom_clause_mono {T H Γ W D : V} (_hWD : W ⊆ D)
    (h : V ⊧/![T, H, Γ,
      W] (boundedInternalSetTaitAxiomClause boundedInternalSetTaitAxiomMembership)) :
    V ⊧/![T, H, Γ,
      D] (boundedInternalSetTaitAxiomClause boundedInternalSetTaitAxiomMembership) := by
  obtain ⟨p, hp, hAx⟩ :=
    (eval_boundedInternalSetTaitAxiomClause_iff boundedInternalSetTaitAxiomMembership ![T, H, Γ,
      W]).mp h
  have hpT : p ∈ T := (eval_boundedInternalSetTaitAxiomMembership_iff ![T, p, W]).mp hAx
  exact (eval_boundedInternalSetTaitAxiomClause_iff boundedInternalSetTaitAxiomMembership ![T, H,
    Γ, D]).mpr
    ⟨p, hp, (eval_boundedInternalSetTaitAxiomMembership_iff ![T, p, D]).mpr hpT⟩

private theorem verum_clause_mono {T H Γ W D : V} (_hWD : W ⊆ D)
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitVerumClause) :
    V ⊧/![T, H, Γ, D] boundedInternalSetTaitVerumClause := by
  exact (eval_boundedInternalSetTaitVerumClause_iff ![T, H, Γ, D]).mpr
    ((eval_boundedInternalSetTaitVerumClause_iff ![T, H, Γ, W]).mp h)

private theorem and_clause_mono {T H Γ W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitAndClause) :
    V ⊧/![T, H, Γ, D] boundedInternalSetTaitAndClause := by
  obtain ⟨p, hp, q, hq, a, ha, P, hP, Q, hQ, hBody⟩ :=
    (eval_boundedInternalSetTaitAndClause_iff ![T, H, Γ, W]).mp h
  exact (eval_boundedInternalSetTaitAndClause_iff ![T, H, Γ, D]).mpr
    ⟨p, hWD _ hp, q, hWD _ hq, a, ha, P, hP, Q, hQ, hBody⟩

private theorem or_clause_mono {T H Γ W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitOrClause) :
    V ⊧/![T, H, Γ, D] boundedInternalSetTaitOrClause := by
  obtain ⟨p, hp, q, hq, a, ha, u, hu, P, hP, hBody⟩ :=
    (eval_boundedInternalSetTaitOrClause_iff ![T, H, Γ, W]).mp h
  exact (eval_boundedInternalSetTaitOrClause_iff ![T, H, Γ, D]).mpr
    ⟨p, hWD _ hp, q, hWD _ hq, a, ha, u, hWD _ hu, P, hP, hBody⟩

private theorem all_clause_mono {T H Γ W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitAllClause) :
    V ⊧/![T, H, Γ, D] boundedInternalSetTaitAllClause := by
  obtain ⟨p, hp, a, ha, f, hf, S, hS, P, hP, hEq, hFree, hShift, hInsert⟩ :=
    (eval_boundedInternalSetTaitAllClause_iff ![T, H, Γ, W]).mp h
  exact (eval_boundedInternalSetTaitAllClause_iff ![T, H, Γ, D]).mpr
    ⟨p, hWD _ hp, a, ha, f, hWD _ hf, S, hWD _ hS, P, hP, hEq, free_witness_mono (y := f) (p :=
      p) hWD hFree,
      boundedInternalSetShiftSequentWitness_mono_support hWD hShift, hInsert⟩

private theorem exs_clause_mono {T H Γ W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitExsClause) :
    V ⊧/![T, H, Γ, D] boundedInternalSetTaitExsClause := by
  obtain ⟨p, hp, t, ht, a, ha, s, hs, P, hP, hEq, hSubst, hInsert⟩ :=
    (eval_boundedInternalSetTaitExsClause_iff ![T, H, Γ, W]).mp h
  exact (eval_boundedInternalSetTaitExsClause_iff ![T, H, Γ, D]).mpr
    ⟨p, hWD _ hp, t, hWD _ ht, a, ha, s, hWD _ hs, P, hP, hEq, subst_witness_mono (y := s) (t :=
      t) (p := p) hWD hSubst, hInsert⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem weakening_clause_mono {T H Γ W D : V} (_hWD : W ⊆ D)
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitWeakeningClause) :
    V ⊧/![T, H, Γ, D] boundedInternalSetTaitWeakeningClause := by
  exact (eval_boundedInternalSetTaitWeakeningClause_iff ![T, H, Γ, D]).mpr
    ((eval_boundedInternalSetTaitWeakeningClause_iff ![T, H, Γ, W]).mp h)

private theorem shift_clause_mono {T H Γ W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitShiftClause) :
    V ⊧/![T, H, Γ, D] boundedInternalSetTaitShiftClause := by
  obtain ⟨Δ, hΔ, hShift⟩ := (eval_boundedInternalSetTaitShiftClause_iff ![T, H, Γ, W]).mp h
  exact (eval_boundedInternalSetTaitShiftClause_iff ![T, H, Γ, D]).mpr
    ⟨Δ, hΔ, boundedInternalSetShiftSequentWitness_mono_support hWD hShift⟩

private theorem cut_clause_mono {T H Γ W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitCutClause) :
    V ⊧/![T, H, Γ, D] boundedInternalSetTaitCutClause := by
  obtain ⟨p, hp, n, hn, P, hP, Q, hQ, hNeg, hPEq, hQEq, hParse⟩ :=
    (eval_boundedInternalSetTaitCutClause_iff ![T, H, Γ, W]).mp h
  exact (eval_boundedInternalSetTaitCutClause_iff ![T, H, Γ, D]).mpr
    ⟨p, hWD _ hp, n, hWD _ hn, P, hP, Q, hQ,
      boundedInternalSetNegContainerWitness_mono_support hWD hNeg, hPEq, hQEq,
      boundedInternalSetSequentContainerWitness_mono_support hWD hParse⟩

theorem boundedInternalSetTaitRuleWitness_mono_support {T H Γ W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitRuleWitness) :
    V ⊧/![T, H, Γ, D] boundedInternalSetTaitRuleWitness := by
  obtain ⟨hΓ, hRule⟩ := (eval_boundedInternalSetTaitRuleWitness_iff ![T, H, Γ, W]).mp h
  apply (eval_boundedInternalSetTaitRuleWitness_iff ![T, H, Γ, D]).mpr
  refine ⟨boundedInternalSetSequentContainerWitness_mono_support hWD hΓ, ?_⟩
  exact Or.imp (identity_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
    (Or.imp (axiom_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
      (Or.imp (verum_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
        (Or.imp (and_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
          (Or.imp (or_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
            (Or.imp (all_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
              (Or.imp (exs_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
                (Or.imp (weakening_clause_mono (T := T) (H := H) (Γ := Γ) hWD)
                  (Or.imp (shift_clause_mono (T := T) (H := H) (Γ :=
                    Γ) hWD) (cut_clause_mono (T := T) (H := H) (Γ := Γ) hWD))))))))) hRule
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitRuleCertificateSoundness -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem identity_sound {T H Γ W : V}
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitIdentityClause) :
    ∃ p ∈ Γ, internalSetNeg p ∈ Γ := by
  obtain ⟨p, hp, q, hq, hNeg⟩ := (eval_boundedInternalSetTaitIdentityClause_iff ![T, H, Γ, W]).mp h
  exact ⟨p, hp, (boundedInternalSetNegContainerWitness_sound hNeg).2 ▸ hq⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem axiom_sound {T H Γ W : V}
    (h : V ⊧/![T, H, Γ,
      W] (boundedInternalSetTaitAxiomClause boundedInternalSetTaitAxiomMembership)) :
    ∃ p ∈ Γ, p ∈ T := by
  obtain ⟨p, hp, hAx⟩ :=
    (eval_boundedInternalSetTaitAxiomClause_iff boundedInternalSetTaitAxiomMembership ![T, H, Γ,
      W]).mp h
  exact ⟨p, hp, (eval_boundedInternalSetTaitAxiomMembership_iff ![T, p, W]).mp hAx⟩

private theorem verum_sound {T H Γ W : V}
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitVerumClause) : (internalSetVerum : V) ∈ Γ :=
  (eval_boundedInternalSetTaitVerumClause_iff ![T, H, Γ, W]).mp h

private theorem and_sound {T H Γ W : V}
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitAndClause) :
    ∃ p q, internalSetAnd p q ∈ Γ ∧ insert p Γ ∈ H ∧ insert q Γ ∈ H := by
  obtain ⟨p, _hp, q, _hq, a, ha, P, hP, Q, hQ, hEq, hPEq, hQEq⟩ :=
    (eval_boundedInternalSetTaitAndClause_iff ![T, H, Γ, W]).mp h
  exact ⟨p, q, hEq ▸ ha, hPEq ▸ hP, hQEq ▸ hQ⟩

private theorem or_sound {T H Γ W : V}
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitOrClause) :
    ∃ p q, internalSetOr p q ∈ Γ ∧ insert p (insert q Γ) ∈ H := by
  obtain ⟨p, _hp, q, _hq, a, ha, u, _hu, P, hP, hEq, huEq, hPEq⟩ :=
    (eval_boundedInternalSetTaitOrClause_iff ![T, H, Γ, W]).mp h
  have hP' : P ∈ H := hP
  rw [hPEq, huEq] at hP'
  exact ⟨p, q, hEq ▸ ha, hP'⟩

private theorem all_sound {T H Γ W : V}
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitAllClause) :
    ∃ p, internalSetAll p ∈ Γ ∧
      insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ) ∈ H := by
  obtain ⟨p, _hp, a, ha, f, _hf, S, _hS, P, hP, hEq, hFree, hShift, hInsert⟩ :=
    (eval_boundedInternalSetTaitAllClause_iff ![T, H, Γ, W]).mp h
  have hFreeEq := (boundedInternalSetSyntacticFreeWitness_sound hFree).2
  have hShiftEq := (boundedInternalSetShiftSequentWitness_sound hShift).2
  have hP' : P ∈ H := hP
  rw [hInsert, hFreeEq, hShiftEq] at hP'
  exact ⟨p, hEq ▸ ha, hP'⟩

private theorem exs_sound {T H Γ W : V}
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitExsClause) :
    ∃ p t, internalSetExs p ∈ Γ ∧ IsInternalSetTerm (ω : V) (0 : V) t ∧
      insert (internalSetSyntacticSubst t p) Γ ∈ H := by
  obtain ⟨p, _hp, t, _ht, a, ha, s, _hs, P, hP, hEq, hSubst, hInsert⟩ :=
    (eval_boundedInternalSetTaitExsClause_iff ![T, H, Γ, W]).mp h
  have hSubstSound := boundedInternalSetSyntacticSubstWitness_sound hSubst
  have hP' : P ∈ H := hP
  rw [hInsert, hSubstSound.2] at hP'
  exact ⟨p, t, hEq ▸ ha, hSubstSound.1.2, hP'⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem weakening_sound {T H Γ W : V}
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitWeakeningClause) :
    ∃ Δ ∈ H, Δ ⊆ Γ :=
  (eval_boundedInternalSetTaitWeakeningClause_iff ![T, H, Γ, W]).mp h

private theorem shift_sound {T H Γ W : V}
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitShiftClause) :
    ∃ Δ ∈ H, IsInternalSetSequent Δ ∧ Γ = internalSetShiftSequent Δ := by
  obtain ⟨Δ, hΔ, hShift⟩ := (eval_boundedInternalSetTaitShiftClause_iff ![T, H, Γ, W]).mp h
  have hShiftSound := boundedInternalSetShiftSequentWitness_sound hShift
  exact ⟨Δ, hΔ, hShiftSound.1, hShiftSound.2⟩

private theorem cut_sound {T H Γ W : V}
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitCutClause) :
    ∃ p, IsInternalSetOpenFormula p ∧ insert p Γ ∈ H ∧ insert (internalSetNeg p) Γ ∈ H := by
  obtain ⟨p, _hp, n, _hn, P, hP, Q, hQ, hNeg, hPEq, hQEq, hParseP⟩ :=
    (eval_boundedInternalSetTaitCutClause_iff ![T, H, Γ, W]).mp h
  have hPSeq := boundedInternalSetSequentContainerWitness_sound hParseP
  have hpP : p ∈ P := hPEq.symm ▸ mem_insert.mpr (.inl rfl)
  have hNegEq := (boundedInternalSetNegContainerWitness_sound hNeg).2
  have hQ' : Q ∈ H := hQ
  rw [hQEq, hNegEq] at hQ'
  exact ⟨p, hPSeq.2 p hpP, hPEq ▸ hP, hQ'⟩

/-- Soundness of all ten literal clauses on raw supports. No HF,
finiteness, or global sequent condition is imposed on theory T or H.
Per-clause semantic lemmas keep elaboration compositional. -/
theorem boundedInternalSetTaitRuleWitness_sound {T H Γ W : V}
    (h : V ⊧/![T, H, Γ, W] boundedInternalSetTaitRuleWitness) : IsInternalSetTaitRule T H Γ := by
  obtain ⟨hParse, hRule⟩ := (eval_boundedInternalSetTaitRuleWitness_iff ![T, H, Γ, W]).mp h
  refine ⟨boundedInternalSetSequentContainerWitness_sound hParse, ?_⟩
  exact hRule.imp (identity_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
    (Or.imp (axiom_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
      (Or.imp (verum_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
        (Or.imp (and_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
          (Or.imp (or_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
            (Or.imp (all_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
              (Or.imp (exs_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
                (Or.imp (weakening_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))
                  (Or.imp (shift_sound (V := V) (T := T) (H := H) (Γ := Γ) (W :=
                    W)) (cut_sound (V := V) (T := T) (H := H) (Γ := Γ) (W := W))))))))))
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitRuleBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Pack only the fixed number of local rule objects and certificate
supports. This does not enumerate any internally finite formula or proof. -/
private theorem exists_hf_rule_support {k l : ℕ} (values : Fin k → V)
    (hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V))
    (supports : Fin l → V)
    (hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      (∀ i, values i ∈ W) ∧ ∀ i, supports i ⊆ W := by
  let Q := quoteInternalFiniteSet values Finset.univ
  let S := quoteInternalFiniteSet supports Finset.univ
  have hQ : Q ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite supports Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hSupports i)
  refine ⟨Q ∪ ⋃ˢ S, isLimitOrdinal_omega.union_mem_cumulativeHierarchy hQ
    (IsOrdinal.ω.sUnion_mem_cumulativeHierarchy hS), ?_, ?_⟩
  · intro i
    exact mem_union_iff.mpr (.inl (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  · intro i x hx
    exact mem_union_iff.mpr (.inr (mem_sUnion_iff.mpr
      ⟨supports i, mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩, hx⟩))

private theorem rule_identity_complete {T H Γ C : V}
    (hΓ : IsInternalSetSequent Γ) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ, C] boundedInternalSetSequentContainerWitness)
    (h : ∃ p ∈ Γ, internalSetNeg p ∈ Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, H, Γ, W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨p, hp, hn⟩ := h
  obtain ⟨N, hN, hNeg⟩ := exists_hf_boundedInternalSetNegContainerWitness
    (hΓ.2 p hp).mem_cumulativeHierarchy_omega
  obtain ⟨W, hW, _hMem, hSub⟩ := exists_hf_rule_support (V := V) (![] : Fin 0 → V)
    (fun i ↦ Fin.elim0 i) ![C, N] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hC, hN, fun i ↦ Fin.elim0 i⟩)
  refine ⟨W, hW, (eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T, H, Γ, W]).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := Γ) (W := C) (D := W) (hSub 0) hParse, .inl ?_⟩⟩
  exact (eval_boundedInternalSetTaitIdentityClause_iff (V := V) ![T, H, Γ, W]).mpr
    ⟨p, hp, internalSetNeg p, hn, boundedInternalSetNegContainerWitness_mono_support (V := V)
      (y := internalSetNeg p) (p := p) (W := N) (C := W) (hSub 1) hNeg⟩

private theorem rule_axiom_complete {T H Γ C : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ, C] boundedInternalSetSequentContainerWitness)
    (h : ∃ p ∈ Γ, p ∈ T) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, H, Γ, W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨p, hp, hT⟩ := h
  refine ⟨C, hC, (eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T, H, Γ, C]).mpr ⟨hParse,
    .inr (.inl ?_)⟩⟩
  exact (eval_boundedInternalSetTaitAxiomClause_iff (V := V)
    boundedInternalSetTaitAxiomMembership ![T, H, Γ, C]).mpr
    ⟨p, hp, (eval_boundedInternalSetTaitAxiomMembership_iff (V := V) ![T, p, C]).mpr hT⟩

private theorem rule_verum_complete {T H Γ C : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ, C] boundedInternalSetSequentContainerWitness)
    (h : (internalSetVerum : V) ∈ Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, H, Γ, W] boundedInternalSetTaitRuleWitness := by
  refine ⟨C, hC, (eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T, H, Γ, C]).mpr ⟨hParse,
    .inr (.inr (.inl ?_))⟩⟩
  exact (eval_boundedInternalSetTaitVerumClause_iff (V := V) ![T, H, Γ, C]).mpr h

private theorem rule_and_complete {T H Γ C : V}
    (hΓ : IsInternalSetSequent Γ) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ, C] boundedInternalSetSequentContainerWitness)
    (h : ∃ p q, internalSetAnd p q ∈ Γ ∧ insert p Γ ∈ H ∧ insert q Γ ∈ H) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, H, Γ, W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨p, q, ha, hP, hQ⟩ := h
  have hpq := isInternalSetFormula_and_iff.mp (hΓ.2 _ ha)
  obtain ⟨W, hW, hMem, hSub⟩ := exists_hf_rule_support (V := V) ![p, q] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hpq.1.mem_cumulativeHierarchy_omega, hpq.2.mem_cumulativeHierarchy_omega,
        fun i ↦ Fin.elim0 i⟩) ![C] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hC, fun i ↦ Fin.elim0 i⟩)
  refine ⟨W, hW, (eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T, H, Γ, W]).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := Γ) (W := C) (D := W) (hSub 0) hParse,
      .inr (.inr (.inr (.inl ?_)))⟩⟩
  exact (eval_boundedInternalSetTaitAndClause_iff (V := V) ![T, H, Γ, W]).mpr
    ⟨p, hMem 0, q, hMem 1, internalSetAnd p q, ha, insert p Γ, hP, insert q Γ, hQ, rfl, rfl, rfl⟩

private theorem rule_or_complete {T H Γ C : V}
    (hΓ : IsInternalSetSequent Γ) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ, C] boundedInternalSetSequentContainerWitness)
    (h : ∃ p q, internalSetOr p q ∈ Γ ∧ insert p (insert q Γ) ∈ H) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, H, Γ, W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨p, q, ha, hP⟩ := h
  have hpq := isInternalSetFormula_or_iff.mp (hΓ.2 _ ha)
  have hu := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
    hpq.2.mem_cumulativeHierarchy_omega hΓ.mem_cumulativeHierarchy_omega
  obtain ⟨W, hW, hMem, hSub⟩ := exists_hf_rule_support (V := V) ![p, q, insert q Γ] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hpq.1.mem_cumulativeHierarchy_omega, hpq.2.mem_cumulativeHierarchy_omega, hu,
        fun i ↦ Fin.elim0 i⟩) ![C] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hC, fun i ↦ Fin.elim0 i⟩)
  refine ⟨W, hW, (eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T, H, Γ, W]).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := Γ) (W := C) (D := W) (hSub 0) hParse,
      .inr (.inr (.inr (.inr (.inl ?_))))⟩⟩
  exact (eval_boundedInternalSetTaitOrClause_iff (V := V) ![T, H, Γ, W]).mpr
    ⟨p, hMem 0, q, hMem 1, internalSetOr p q, ha, insert q Γ, hMem 2,
      insert p (insert q Γ), hP, rfl, rfl, rfl⟩

private theorem rule_all_complete {T H Γ C : V}
    (hΓ : IsInternalSetSequent Γ) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ, C] boundedInternalSetSequentContainerWitness)
    (h : ∃ p, internalSetAll p ∈ Γ ∧
      insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ) ∈ H) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, H, Γ, W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨p, ha, hP⟩ := h
  have hp := (isInternalSetFormula_all_iff.mp (hΓ.2 _ ha)).2
  obtain ⟨F, hF, hFree⟩ := exists_hf_boundedInternalSetSyntacticFreeWitness hp
  obtain ⟨S, hS, hShift⟩ := exists_hf_boundedInternalSetShiftSequentWitness hΓ
  obtain ⟨W, hW, hMem, hSub⟩ := exists_hf_rule_support
    ![p, internalSetSyntacticFree p, internalSetShiftSequent Γ] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hp.mem_cumulativeHierarchy_omega, hp.syntacticFree.mem_cumulativeHierarchy_omega,
        hΓ.shift.mem_cumulativeHierarchy_omega, fun i ↦ Fin.elim0 i⟩) ![C, F, S] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hC, hF, hS, fun i ↦ Fin.elim0 i⟩)
  refine ⟨W, hW, (eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T, H, Γ, W]).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := Γ) (W := C) (D := W) (hSub 0) hParse,
      .inr (.inr (.inr (.inr (.inr (.inl ?_)))))⟩⟩
  exact (eval_boundedInternalSetTaitAllClause_iff (V := V) ![T, H, Γ, W]).mpr
    ⟨p, hMem 0, internalSetAll p, ha, internalSetSyntacticFree p, hMem 1,
      internalSetShiftSequent Γ, hMem 2,
      insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ), hP, rfl,
      free_witness_mono (V := V) (y := internalSetSyntacticFree p)
      (p := p) (W := F) (D := W) (hSub 1) hFree,
      boundedInternalSetShiftSequentWitness_mono_support (V := V)
      (Δ := internalSetShiftSequent Γ) (Γ := Γ) (W := S) (D := W) (hSub 2) hShift, rfl⟩

private theorem rule_exs_complete {T H Γ C : V}
    (hΓ : IsInternalSetSequent Γ) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ, C] boundedInternalSetSequentContainerWitness)
    (h : ∃ p t, internalSetExs p ∈ Γ ∧ IsInternalSetTerm (ω : V) (0 : V) t ∧
      insert (internalSetSyntacticSubst t p) Γ ∈ H) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, H, Γ, W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨p, t, ha, ht, hP⟩ := h
  have hp := (isInternalSetFormula_exs_iff.mp (hΓ.2 _ ha)).2
  obtain ⟨S, hS, hSubst⟩ := exists_hf_boundedInternalSetSyntacticSubstWitness hp ht
  obtain ⟨W, hW, hMem, hSub⟩ := exists_hf_rule_support
    ![p, t, internalSetSyntacticSubst t p] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hp.mem_cumulativeHierarchy_omega, ht.mem_cumulativeHierarchy_omega,
        (hp.syntacticSubst ht).mem_cumulativeHierarchy_omega, fun i ↦ Fin.elim0 i⟩) ![C, S] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hC, hS, fun i ↦ Fin.elim0 i⟩)
  refine ⟨W, hW, (eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T, H, Γ, W]).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := Γ) (W := C) (D := W) (hSub 0) hParse,
      .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))⟩⟩
  exact (eval_boundedInternalSetTaitExsClause_iff (V := V) ![T, H, Γ, W]).mpr
    ⟨p, hMem 0, t, hMem 1, internalSetExs p, ha, internalSetSyntacticSubst t p, hMem 2,
      insert (internalSetSyntacticSubst t p) Γ, hP, rfl, subst_witness_mono (V := V) (y :=
        internalSetSyntacticSubst t p)
      (t := t) (p := p) (W := S) (D := W) (hSub 1) hSubst, rfl⟩

private theorem rule_weakening_complete {T H Γ C : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ, C] boundedInternalSetSequentContainerWitness)
    (h : ∃ Δ ∈ H, Δ ⊆ Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, H, Γ, W] boundedInternalSetTaitRuleWitness := by
  refine ⟨C, hC, (eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T, H, Γ, C]).mpr
    ⟨hParse, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))⟩⟩
  exact (eval_boundedInternalSetTaitWeakeningClause_iff (V := V) ![T, H, Γ, C]).mpr h

private theorem rule_shift_complete {T H Γ C : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ, C] boundedInternalSetSequentContainerWitness)
    (h : ∃ Δ ∈ H, IsInternalSetSequent Δ ∧ Γ = internalSetShiftSequent Δ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, H, Γ, W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨Δ, hΔ, hΔSeq, hEq⟩ := h
  obtain ⟨S, hS, hShift⟩ := exists_hf_boundedInternalSetShiftSequentWitness hΔSeq
  obtain ⟨W, hW, _hMem, hSub⟩ := exists_hf_rule_support (V := V) (![] : Fin 0 → V)
    (fun i ↦ Fin.elim0 i) ![C, S] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hC, hS, fun i ↦ Fin.elim0 i⟩)
  refine ⟨W, hW, (eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T, H, Γ, W]).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := Γ) (W := C) (D := W) (hSub 0) hParse,
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))⟩⟩
  apply (eval_boundedInternalSetTaitShiftClause_iff (V := V) ![T, H, Γ, W]).mpr
  refine ⟨Δ, hΔ, ?_⟩
  exact hEq.symm ▸ boundedInternalSetShiftSequentWitness_mono_support (V := V)
      (Δ := internalSetShiftSequent Δ) (Γ := Δ) (W := S) (D := W) (hSub 1) hShift

private theorem rule_cut_complete {T H Γ C : V}
    (hΓ : IsInternalSetSequent Γ) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : V ⊧/![Γ, C] boundedInternalSetSequentContainerWitness)
    (h : ∃ p, IsInternalSetOpenFormula p ∧ insert p Γ ∈ H ∧ insert (internalSetNeg p) Γ ∈ H) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, H, Γ, W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨p, hp, hP, hQ⟩ := h
  obtain ⟨N, hN, hNeg⟩ :=
    exists_hf_boundedInternalSetNegContainerWitness hp.mem_cumulativeHierarchy_omega
  obtain ⟨P, hPSeq, hPremise⟩ := (hΓ.insert hp).exists_hf_bounded_certificate
  obtain ⟨W, hW, hMem, hSub⟩ := exists_hf_rule_support (V := V) ![p, internalSetNeg p] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hp.mem_cumulativeHierarchy_omega,
        internalSetNeg_mem_cumulativeHierarchy_omega hp.mem_cumulativeHierarchy_omega,
        fun i ↦ Fin.elim0 i⟩) ![C, N, P] (by
      simp only [Fin.forall_fin_succ]
      exact ⟨hC, hN, hPSeq, fun i ↦ Fin.elim0 i⟩)
  refine ⟨W, hW, (eval_boundedInternalSetTaitRuleWitness_iff (V := V) ![T, H, Γ, W]).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := Γ) (W := C) (D := W) (hSub 0) hParse,
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ?_))))))))⟩⟩
  exact (eval_boundedInternalSetTaitCutClause_iff (V := V) ![T, H, Γ, W]).mpr
    ⟨p, hMem 0, internalSetNeg p, hMem 1, insert p Γ, hP, insert (internalSetNeg p) Γ, hQ,
      boundedInternalSetNegContainerWitness_mono_support (V := V)
      (y := internalSetNeg p) (p := p) (W := N) (C := W) (hSub 1) hNeg, rfl, rfl,
      boundedInternalSetSequentContainerWitness_mono_support (V := V)
      (Γ := insert p Γ) (W := P) (D := W) (hSub 2) hPremise⟩

/-- Every actual rule admits an HF support, even when T and H are
infinite raw sets. Only the selected local rule data and their bounded
certificates are collected. Native syntax and proof data need not be
externally standard, and no object-level choice principle is used. -/
theorem exists_hf_boundedInternalSetTaitRuleWitness {T H Γ : V}
    (hRule : IsInternalSetTaitRule T H Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, H, Γ, W] boundedInternalSetTaitRuleWitness := by
  obtain ⟨hΓ, hRule⟩ := hRule
  obtain ⟨C, hC, hParse⟩ := hΓ.exists_hf_bounded_certificate
  rcases hRule with h | h | h | h | h | h | h | h | h | h
  · exact rule_identity_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hΓ hC hParse h
  · exact rule_axiom_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hC hParse h
  · exact rule_verum_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hC hParse h
  · exact rule_and_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hΓ hC hParse h
  · exact rule_or_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hΓ hC hParse h
  · exact rule_all_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hΓ hC hParse h
  · exact rule_exs_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hΓ hC hParse h
  · exact rule_weakening_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hC hParse h
  · exact rule_shift_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hC hParse h
  · exact rule_cut_complete (V := V) (T := T) (H := H) (Γ := Γ) (C := C) hΓ hC hParse h

/-- The one unbounded existential supplies the common support. Its
checking matrix is membership-bounded; arbitrary T and H stay explicit. -/
def internalSetTaitRuleCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  ∃¹ boundedInternalSetTaitRuleWitness.subst ![#1, #2, #3, #0]

theorem isInternalSetTaitRule_iff_hf_bounded_certificate {T H Γ : V} :
    IsInternalSetTaitRule T H Γ ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, H, Γ, W] boundedInternalSetTaitRuleWitness :=
  ⟨exists_hf_boundedInternalSetTaitRuleWitness (V := V) (T := T) (H := H) (Γ := Γ),
    fun ⟨_W, _hW, hAccept⟩ ↦ boundedInternalSetTaitRuleWitness_sound (V := V) (T := T) (H :=
      H) (Γ := Γ) (W := _W) hAccept⟩

@[simp] theorem eval_internalSetTaitRuleCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetTaitRuleCertificateGraph ↔ IsInternalSetTaitRule (e 0) (e 1) (e 2) := by
  have hEval : V ⊧/e internalSetTaitRuleCertificateGraph ↔
      ∃ W, V ⊧/![e 0, e 1, e 2, W] boundedInternalSetTaitRuleWitness := by
    simp [internalSetTaitRuleCertificateGraph]
  rw [hEval]
  constructor
  · rintro ⟨_W, hAccept⟩
    exact boundedInternalSetTaitRuleWitness_sound hAccept
  · intro hRule
    obtain ⟨W, _hW, hAccept⟩ := exists_hf_boundedInternalSetTaitRuleWitness (V := V)
      (T := e 0) (H := e 1) (Γ := e 2) hRule
    exact ⟨W, hAccept⟩

instance internalSetTaitRuleCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetTaitRule via internalSetTaitRuleCertificateGraph :=
  ⟨eval_internalSetTaitRuleCertificateGraph_iff⟩

theorem eval_internalSetTaitRuleCertificateGraph_iff_original (e : Fin 3 → V) :
    V ⊧/e internalSetTaitRuleCertificateGraph ↔ V ⊧/e IsInternalSetTaitRule.dfn := by simp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitDerivationBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- A native proof layout parametrized by its rule matrix. The native domain, exact range,
strict prefix ranges and all inference certificates share one membership
bound. The axiom set T is an arbitrary explicit parameter, not bounded by W. -/
def boundedInternalSetTaitDerivationWitnessWithRule (rule : Semisentence ℒₛₑₜ 4) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3
    ((boundedInternalSetSequentSequenceWitness.subst ![#3, #1, #0, #4]) ⋏
      membershipBall #1 (membershipBex #1
        (boundedPairMemGraph #5 #1 #0 ⋏
          membershipBex #6
            (boundedInternalSetProofPrefixGraph #0 #6 #2 ⋏
              rule.subst ![#5, #0, #1, #7])))))

theorem boundedInternalSetTaitDerivationWitnessWithRule_membershipBounded
    (rule : Semisentence ℒₛₑₜ 4) (hRule : IsMembershipBounded rule) :
    IsMembershipBounded (boundedInternalSetTaitDerivationWitnessWithRule rule) :=
  .bex #2 (.bex #3
    (.and (boundedInternalSetSequentSequenceWitness_membershipBounded.subst _)
      (.ball #1 (.bex #1
        (.and (boundedPairMemGraph_membershipBounded _ _ _)
          (.bex #6 (.and (boundedInternalSetProofPrefixGraph_membershipBounded _ _ _)
            (hRule.subst _))))))))

/-- The concrete ten-rule native Tait checker uses the reusable proof layout. -/
def boundedInternalSetTaitDerivationWitness : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetTaitDerivationWitnessWithRule boundedInternalSetTaitRuleWitness

theorem boundedInternalSetTaitDerivationWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetTaitDerivationWitness :=
  boundedInternalSetTaitDerivationWitnessWithRule_membershipBounded _
    boundedInternalSetTaitRuleWitness_membershipBounded

/-- Only the shared container is unrestricted. Its matrix is literally
membership-bounded, including all internally nonstandard proof lines. -/
def internalSetTaitDerivationCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃¹ boundedInternalSetTaitDerivationWitness.subst ![#1, #2, #0]

/-- Occurrence in a proof range is checked directly from actual pair rows. -/
def internalSetTaitProvabilityCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃¹ ∃¹ ((boundedInternalSetTaitDerivationWitness.subst ![#2, #1, #0]) ⋏
    boundedRangeMemGraph #3 #1)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetTaitDerivationWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTaitDerivationWitness ↔
      ∃ n ∈ e 2, ∃ H ∈ e 2,
        (V ⊧/![e 1, n, H, e 2] boundedInternalSetSequentSequenceWitness) ∧
          ∀ i ∈ n, ∃ Γ ∈ H, ⟨i, Γ⟩ₖ ∈ e 1 ∧
            ∃ P ∈ e 2, P = internalSetProofPrefix (e 1) i ∧
              V ⊧/![e 0, P, Γ, e 2] boundedInternalSetTaitRuleWitness := by
  simp [-Defined.eval_iff, boundedInternalSetTaitDerivationWitness,
    boundedInternalSetTaitDerivationWitnessWithRule,
    eval_boundedInternalSetProofPrefixGraph_iff, internalSetProofPrefix]

theorem boundedInternalSetTaitDerivationWitness_mono_support {T d W D : V}
    (hWD : W ⊆ D)
    (h : V ⊧/![T, d, W] boundedInternalSetTaitDerivationWitness) :
    V ⊧/![T, d, D] boundedInternalSetTaitDerivationWitness := by
  obtain ⟨n, hn, H, hH, hSeq, hEach⟩ := (eval_boundedInternalSetTaitDerivationWitness_iff _).mp h
  apply (eval_boundedInternalSetTaitDerivationWitness_iff _).mpr
  refine ⟨n, hWD _ hn, H, hWD _ hH,
    boundedInternalSetSequentSequenceWitness_mono_support hWD hSeq, ?_⟩
  intro i hi
  obtain ⟨Γ, hΓ, hRow, P, hP, hEq, hRule⟩ := hEach i hi
  exact ⟨Γ, hΓ, hRow, P, hWD _ hP, hEq,
    boundedInternalSetTaitRuleWitness_mono_support hWD hRule⟩

theorem boundedInternalSetTaitDerivationWitness_sound {T d W : V}
    (h : V ⊧/![T, d, W] boundedInternalSetTaitDerivationWitness) :
    IsInternalSetTaitDerivation T d := by
  obtain ⟨n, _hn, H, _hH, hSeq, hEach⟩ := (eval_boundedInternalSetTaitDerivationWitness_iff _).mp h
  obtain ⟨hn, hf, _hRange, _hLabels⟩ :=
    (eval_boundedInternalSetSequentSequenceWitness_iff _).mp hSeq
  have hDom : domain d = n := domain_eq_of_mem_function hf
  refine ⟨IsFunction.of_mem hf, hDom.symm ▸ hn, ?_⟩
  intro i hi
  obtain ⟨Γ, _hΓ, hRow, P, _hP, hEq, hRule⟩ := hEach i (hDom ▸ hi)
  have hValue : d ‘ i = Γ := value_eq_of_kpair_mem hf hRow
  have hPrefix : P = internalSetProofPrefix d i := by simpa using hEq
  rw [hValue, ← hPrefix]
  exact boundedInternalSetTaitRuleWitness_sound hRule

private def taitDerivationStepAccepted (T d i W : V) : Prop :=
  internalSetProofPrefix d i ∈ W ∧
    V ⊧/![T, internalSetProofPrefix d i, d ‘ i, W] boundedInternalSetTaitRuleWitness

private theorem taitDerivationStepAccepted_definable (T d : V) :
    ℒₛₑₜ-relation[V] (taitDerivationStepAccepted T d) := by
  have hEval : Defined (fun e : Fin 4 → V ↦ V ⊧/e boundedInternalSetTaitRuleWitness)
      boundedInternalSetTaitRuleWitness := ⟨fun _ ↦ Iff.rfl⟩
  have hRule : Language.Definable ℒₛₑₜ (fun e : Fin 2 → V ↦
      V ⊧/![T, internalSetProofPrefix d (e 0), d ‘ (e 0), e 1]
        boundedInternalSetTaitRuleWitness) :=
    Language.Definable.substitution hEval.to_definable
      (by
        simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
        exact ⟨by zdef, by zdef, by zdef, by zdef,
          fun i ↦ Fin.elim0 i⟩)
  exact Language.Definable.and (by zdef) hRule

private theorem taitDerivationStepAccepted_mono {T d i W D : V}
    (hWD : W ⊆ D) (h : taitDerivationStepAccepted T d i W) :
    taitDerivationStepAccepted T d i D :=
  ⟨hWD _ h.1, boundedInternalSetTaitRuleWitness_mono_support hWD h.2⟩

/-- Native finite collection of the rule certificates suffices. The
theory itself may be infinite, non-HF, and unrelated to the support. -/
theorem exists_hf_boundedInternalSetTaitDerivationWitness {T d : V}
    (hd : IsInternalSetTaitDerivation T d) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, d, W] boundedInternalSetTaitDerivationWitness := by
  obtain ⟨S, hS, hSeq⟩ := hd.sequentSequence.exists_hf_bounded_certificate
  have hTotal : ∀ i ∈ domain d, ∃ W ∈ cumulativeHierarchy (ω : V),
      taitDerivationStepAccepted T d i W := by
    intro i hi
    obtain ⟨C, hC, hRule⟩ := exists_hf_boundedInternalSetTaitRuleWitness (hd.step hi)
    let W := insert (internalSetProofPrefix d i) C
    have hCW : C ⊆ W := fun x hx ↦ mem_insert.mpr (.inr hx)
    exact ⟨W, isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
      (internalSetProofPrefix_mem_cumulativeHierarchy_omega hd.mem_cumulativeHierarchy_omega i) hC,
      mem_insert.mpr (.inl rfl), boundedInternalSetTaitRuleWitness_mono_support hCW hRule⟩
  obtain ⟨W, hW, hSW, hEach⟩ := exists_hf_common_support_extending
    (taitDerivationStepAccepted T d) (taitDerivationStepAccepted_definable T d)
    (IsFinite.of_mem_ω hd.domain_mem_omega) hS
    (fun _i _hi _C _E hCE hAccept ↦ taitDerivationStepAccepted_mono hCE hAccept) hTotal
  have hSeqW := boundedInternalSetSequentSequenceContainerWitness_mono_support hSW hSeq
  obtain ⟨n, hn, H, hH, hBody⟩ :=
    (eval_boundedInternalSetSequentSequenceContainerWitness_iff _).mp hSeqW
  have hFun := ((eval_boundedInternalSetSequentSequenceWitness_iff _).mp hBody).2.1
  have hDom : domain d = n := domain_eq_of_mem_function hFun
  refine ⟨W, hW, (eval_boundedInternalSetTaitDerivationWitness_iff _).mpr ⟨n, hn, H, hH, hBody, ?_⟩⟩
  intro i hi
  have hiDom : i ∈ domain d := hDom.symm ▸ hi
  obtain ⟨Γ, hRow, _hUnique⟩ := exists_unique_of_mem_function hFun i hi
  have hΓ : Γ ∈ H := (kpair_mem_iff.mp (subset_prod_of_mem_function hFun _ hRow)).2
  have hValue : d ‘ i = Γ := value_eq_of_kpair_mem hFun hRow
  have hStep := hEach i hiDom
  exact ⟨Γ, hΓ, hRow, internalSetProofPrefix d i, hStep.1, rfl, hValue ▸ hStep.2⟩

/-- Both the actual native proof graph and its bounded-verification
container are HF. This is certificate existence, not internal proof production. -/
theorem InternalSetTaitProvable.exists_hf_bounded_certificate {T Γ : V}
    (h : InternalSetTaitProvable T Γ) :
    ∃ d ∈ cumulativeHierarchy (ω : V), ∃ W ∈ cumulativeHierarchy (ω : V),
      (V ⊧/![T, d, W] boundedInternalSetTaitDerivationWitness) ∧ Γ ∈ range d := by
  obtain ⟨d, hd, hOccurs⟩ := h
  obtain ⟨W, hW, hAccept⟩ := exists_hf_boundedInternalSetTaitDerivationWitness hd
  exact ⟨d, hd.mem_cumulativeHierarchy_omega, W, hW, hAccept, hOccurs⟩

theorem isInternalSetTaitDerivation_iff_hf_bounded_certificate {T d : V} :
    IsInternalSetTaitDerivation T d ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, d, W] boundedInternalSetTaitDerivationWitness :=
  ⟨exists_hf_boundedInternalSetTaitDerivationWitness,
    fun ⟨_W, _hW, h⟩ ↦ boundedInternalSetTaitDerivationWitness_sound h⟩

@[simp] theorem eval_internalSetTaitDerivationCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetTaitDerivationCertificateGraph ↔
      IsInternalSetTaitDerivation (e 0) (e 1) := by
  have hRaw : V ⊧/e internalSetTaitDerivationCertificateGraph ↔
      ∃ W, V ⊧/![e 0, e 1, W] boundedInternalSetTaitDerivationWitness := by
    simp [-Defined.eval_iff, internalSetTaitDerivationCertificateGraph]
  rw [hRaw]
  exact ⟨fun ⟨_W, h⟩ ↦ boundedInternalSetTaitDerivationWitness_sound h,
    fun hd ↦ let ⟨W, _hW, h⟩ := exists_hf_boundedInternalSetTaitDerivationWitness hd; ⟨W, h⟩⟩

instance internalSetTaitDerivationCertificateGraph.defined :
    ℒₛₑₜ-relation[V] IsInternalSetTaitDerivation via internalSetTaitDerivationCertificateGraph :=
  ⟨eval_internalSetTaitDerivationCertificateGraph_iff⟩

theorem eval_internalSetTaitDerivationCertificateGraph_iff_original (e : Fin 2 → V) :
    V ⊧/e internalSetTaitDerivationCertificateGraph ↔ V ⊧/e IsInternalSetTaitDerivation.dfn := by
  rw [eval_internalSetTaitDerivationCertificateGraph_iff, Defined.eval_iff]

@[simp] theorem eval_internalSetTaitProvabilityCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetTaitProvabilityCertificateGraph ↔
      InternalSetTaitProvable (e 0) (e 1) := by
  have hRaw : V ⊧/e internalSetTaitProvabilityCertificateGraph ↔
      ∃ d W, (V ⊧/![e 0, d, W] boundedInternalSetTaitDerivationWitness) ∧ e 1 ∈ range d := by
    simp [-Defined.eval_iff, internalSetTaitProvabilityCertificateGraph,
      eval_boundedRangeMemGraph_iff]
  rw [hRaw]
  constructor
  · rintro ⟨d, _W, h, hOccurs⟩
    exact ⟨d, boundedInternalSetTaitDerivationWitness_sound h, hOccurs⟩
  · rintro ⟨d, hd, hOccurs⟩
    obtain ⟨W, _hW, h⟩ := exists_hf_boundedInternalSetTaitDerivationWitness hd
    exact ⟨d, W, h, hOccurs⟩

instance internalSetTaitProvabilityCertificateGraph.defined :
    ℒₛₑₜ-relation[V] InternalSetTaitProvable via internalSetTaitProvabilityCertificateGraph :=
  ⟨eval_internalSetTaitProvabilityCertificateGraph_iff⟩

theorem eval_internalSetTaitProvabilityCertificateGraph_iff_original (e : Fin 2 → V) :
    V ⊧/e internalSetTaitProvabilityCertificateGraph ↔ V ⊧/e InternalSetTaitProvable.dfn := by
  rw [eval_internalSetTaitProvabilityCertificateGraph_iff, Defined.eval_iff]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitRuleWithAxiomBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem split_axiom_disjunct {S A B C : Prop} :
    S ∧ (A ∨ B ∨ C) ↔ (S ∧ (A ∨ C)) ∨ (S ∧ B) := by
  constructor
  · rintro ⟨hS, hA | hB | hC⟩
    · exact .inl ⟨hS, .inl hA⟩
    · exact .inr ⟨hS, hB⟩
    · exact .inl ⟨hS, .inr hC⟩
  · rintro (⟨hS, hA | hC⟩ | ⟨hS, hB⟩)
    · exact ⟨hS, .inl hA⟩
    · exact ⟨hS, .inr (.inr hC)⟩
    · exact ⟨hS, .inr (.inl hB)⟩

private def nonaxiomClause : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetTaitIdentityClause ⋎ boundedInternalSetTaitVerumClause ⋎
    boundedInternalSetTaitAndClause ⋎ boundedInternalSetTaitOrClause ⋎
    boundedInternalSetTaitAllClause ⋎ boundedInternalSetTaitExsClause ⋎
    boundedInternalSetTaitWeakeningClause ⋎ boundedInternalSetTaitShiftClause ⋎
    boundedInternalSetTaitCutClause

private theorem eval_nonaxiom_theory (e : Fin 4 → V) :
    (V ⊧/e nonaxiomClause) ↔ V ⊧/![(∅ : V), e 1, e 2, e 3] nonaxiomClause := by
  simp only [nonaxiomClause, LogicalConnective.HomClass.map_or, LogicalConnective.Prop.or_eq,
    eval_boundedInternalSetTaitIdentityClause_iff, eval_boundedInternalSetTaitVerumClause_iff,
    eval_boundedInternalSetTaitAndClause_iff, eval_boundedInternalSetTaitOrClause_iff,
    eval_boundedInternalSetTaitAllClause_iff, eval_boundedInternalSetTaitExsClause_iff,
    eval_boundedInternalSetTaitWeakeningClause_iff, eval_boundedInternalSetTaitShiftClause_iff,
    eval_boundedInternalSetTaitCutClause_iff]
  rfl

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_split (ax : Semisentence ℒₛₑₜ 3) (e : Fin 4 → V) :
    V ⊧/e (boundedInternalSetTaitRuleWitnessWithAxiom ax) ↔
      ((V ⊧/![e 2, e 3] boundedInternalSetSequentContainerWitness) ∧
        V ⊧/e nonaxiomClause) ∨
      ((V ⊧/![e 2, e 3] boundedInternalSetSequentContainerWitness) ∧
        ∃ p ∈ e 2, V ⊧/![e 0, p, e 3] ax) := by
  have hSeq : (V ⊧/e (boundedInternalSetSequentContainerWitness.subst ![#2, #3])) ↔
      V ⊧/![e 2, e 3] boundedInternalSetSequentContainerWitness := by
    simp [-Defined.eval_iff]
  unfold boundedInternalSetTaitRuleWitnessWithAxiom nonaxiomClause
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or,
    LogicalConnective.Prop.and_eq, LogicalConnective.Prop.or_eq]
  rw [hSeq, eval_boundedInternalSetTaitAxiomClause_iff ax e]
  exact split_axiom_disjunct

/-- The nine nonaxiom branches are exactly the existing checker at the
empty theory. Only the axiom leaf depends on the supplied predicate. -/
theorem eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff
    (ax : Semisentence ℒₛₑₜ 3) (e : Fin 4 → V) :
    V ⊧/e (boundedInternalSetTaitRuleWitnessWithAxiom ax) ↔
      (V ⊧/![(∅ : V), e 1, e 2, e 3] boundedInternalSetTaitRuleWitness) ∨
        ((V ⊧/![e 2, e 3] boundedInternalSetSequentContainerWitness) ∧
          ∃ p ∈ e 2, V ⊧/![e 0, p, e 3] ax) := by
  have hEmpty : (V ⊧/![(∅ : V), e 1, e 2, e 3] boundedInternalSetTaitRuleWitness) ↔
      (V ⊧/![e 2, e 3] boundedInternalSetSequentContainerWitness) ∧
        V ⊧/![(∅ : V), e 1, e 2, e 3] nonaxiomClause := by
    rw [boundedInternalSetTaitRuleWitness, eval_split]
    simp [-Defined.eval_iff]
  rw [eval_split, hEmpty, eval_nonaxiom_theory e]

/-- The same decomposition for the old semantic rule relation. This
single propositional identity handles all nine nonaxiom constructors. -/
theorem isInternalSetTaitRule_iff_emptyTheory_or_axiom {T H Γ : V} :
    IsInternalSetTaitRule T H Γ ↔
      IsInternalSetTaitRule (∅ : V) H Γ ∨
        (IsInternalSetSequent Γ ∧ ∃ p ∈ Γ, p ∈ T) := by
  simp only [IsInternalSetTaitRule, not_mem_empty, and_false, exists_false, false_or]
  exact split_axiom_disjunct

/-- Support monotonicity reduces to the old checker and the supplied
axiom checker's monotonicity. T and H need not belong to either support. -/
theorem boundedInternalSetTaitRuleWitnessWithAxiom_mono_support
    (ax : Semisentence ℒₛₑₜ 3) {T H Γ W D : V}
    (hAxMono : ∀ p A B : V, A ⊆ B →
      (V ⊧/![T, p, A] ax) → V ⊧/![T, p, B] ax)
    (hWD : W ⊆ D) (h : V ⊧/![T, H, Γ, W] (boundedInternalSetTaitRuleWitnessWithAxiom ax)) :
    V ⊧/![T, H, Γ, D] (boundedInternalSetTaitRuleWitnessWithAxiom ax) := by
  apply (eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff ax ![T, H, Γ, D]).mpr
  rcases (eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff ax ![T, H, Γ, W]).mp h with h | h
  · exact .inl (boundedInternalSetTaitRuleWitness_mono_support hWD h)
  · obtain ⟨hΓ, p, hp, hAx⟩ := h
    exact .inr ⟨boundedInternalSetSequentContainerWitness_mono_support hWD hΓ,
      p, hp, hAxMono p W D hWD hAx⟩

/-- Generic soundness imposes no grammar or HF condition on the theory
or history: only accepted axiom leaves must be actual theory members. -/
theorem boundedInternalSetTaitRuleWitnessWithAxiom_sound
    (ax : Semisentence ℒₛₑₜ 3) {T H Γ W : V}
    (hAxSound : ∀ p A : V, (V ⊧/![T, p, A] ax) → p ∈ T)
    (h : V ⊧/![T, H, Γ, W] (boundedInternalSetTaitRuleWitnessWithAxiom ax)) :
    IsInternalSetTaitRule T H Γ := by
  apply isInternalSetTaitRule_iff_emptyTheory_or_axiom.mpr
  rcases (eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff ax ![T, H, Γ, W]).mp h with h | h
  · exact .inl (boundedInternalSetTaitRuleWitness_sound h)
  · obtain ⟨hΓ, p, hp, hAx⟩ := h
    exact .inr ⟨boundedInternalSetSequentContainerWitness_sound hΓ, p, hp, hAxSound p W hAx⟩

/-- All nonaxiom rules reuse the old HF completeness theorem once.
For an axiom leaf, only its certificate and the sequent certificate are
unioned. No native syntax enumeration or object-level choice is used. -/
theorem exists_hf_boundedInternalSetTaitRuleWitnessWithAxiom
    (ax : Semisentence ℒₛₑₜ 3) {T H Γ : V}
    (hAxMono : ∀ p A B : V, A ⊆ B →
      (V ⊧/![T, p, A] ax) → V ⊧/![T, p, B] ax)
    (hAxHF : ∀ p ∈ T, IsInternalSetOpenFormula p →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![T, p, W] ax)
    (hRule : IsInternalSetTaitRule T H Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, H, Γ, W] (boundedInternalSetTaitRuleWitnessWithAxiom ax) := by
  rcases isInternalSetTaitRule_iff_emptyTheory_or_axiom.mp hRule with h | h
  · obtain ⟨W, hW, hAccept⟩ := exists_hf_boundedInternalSetTaitRuleWitness h
    exact ⟨W, hW, (eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff ax ![T, H, Γ, W]).mpr
      (.inl hAccept)⟩
  · obtain ⟨hΓ, p, hp, hpT⟩ := h
    obtain ⟨A, hA, hAx⟩ := hAxHF p hpT (hΓ.2 p hp)
    obtain ⟨B, hB, hParse⟩ := hΓ.exists_hf_bounded_certificate
    have hW := isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB
    exact ⟨A ∪ B, hW,
      (eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff ax ![T, H, Γ, A ∪ B]).mpr
        (.inr ⟨boundedInternalSetSequentContainerWitness_mono_support
          (subset_union_right A B) hParse, p, hp, hAxMono p A (A ∪ B)
            (subset_union_left A B) hAx⟩)⟩

/-- Exact generic certificate existence under the three local axiom
checker hypotheses. This does not assert any derivability conditions. -/
theorem isInternalSetTaitRule_iff_hf_boundedWithAxiom
    (ax : Semisentence ℒₛₑₜ 3) {T H Γ : V}
    (hAxMono : ∀ p A B : V, A ⊆ B →
      (V ⊧/![T, p, A] ax) → V ⊧/![T, p, B] ax)
    (hAxSound : ∀ p A : V, (V ⊧/![T, p, A] ax) → p ∈ T)
    (hAxHF : ∀ p ∈ T, IsInternalSetOpenFormula p →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![T, p, W] ax) :
    IsInternalSetTaitRule T H Γ ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![T, H, Γ, W] (boundedInternalSetTaitRuleWitnessWithAxiom ax) :=
  ⟨exists_hf_boundedInternalSetTaitRuleWitnessWithAxiom ax hAxMono hAxHF,
    fun ⟨_W, _hW, h⟩ ↦ boundedInternalSetTaitRuleWitnessWithAxiom_sound ax hAxSound h⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitDerivationWithRuleBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- The native proof layout with a supplied rule checker. Only the
common certificate support is existentially selected. -/
def internalSetTaitDerivationCertificateGraphWithRule (rule : Semisentence ℒₛₑₜ 4) :
    Semisentence ℒₛₑₜ 2 :=
  ∃¹ (boundedInternalSetTaitDerivationWitnessWithRule rule).subst ![#1, #2, #0]

/-- Provability requires an actual occurrence in the native proof range,
not an asserted final row or an externally encoded proof. -/
def internalSetTaitProvabilityCertificateGraphWithRule (rule : Semisentence ℒₛₑₜ 4) :
    Semisentence ℒₛₑₜ 2 :=
  ∃¹ ∃¹ (((boundedInternalSetTaitDerivationWitnessWithRule rule).subst ![#2, #1, #0]) ⋏
    boundedRangeMemGraph #3 #1)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every line is checked at its actual native index against exactly its
strict prefix range. The domain and range come from the sequence checker. -/
theorem eval_boundedInternalSetTaitDerivationWitnessWithRule_iff
    (rule : Semisentence ℒₛₑₜ 4) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetTaitDerivationWitnessWithRule rule) ↔
      ∃ n ∈ e 2, ∃ H ∈ e 2,
        (V ⊧/![e 1, n, H, e 2] boundedInternalSetSequentSequenceWitness) ∧
          ∀ i ∈ n, ∃ Γ ∈ H, ⟨i, Γ⟩ₖ ∈ e 1 ∧
            ∃ P ∈ e 2, P = internalSetProofPrefix (e 1) i ∧ V ⊧/![e 0, P, Γ, e 2] rule := by
  simp [-Defined.eval_iff, boundedInternalSetTaitDerivationWitnessWithRule,
    eval_boundedInternalSetProofPrefixGraph_iff, internalSetProofPrefix]

theorem boundedInternalSetTaitDerivationWitnessWithRule_mono_support
    (rule : Semisentence ℒₛₑₜ 4) {P d W D : V}
    (hRuleMono : ∀ H Γ W D : V, W ⊆ D →
      (V ⊧/![P, H, Γ, W] rule) → V ⊧/![P, H, Γ, D] rule)
    (hWD : W ⊆ D) (h : V ⊧/![P, d, W] (boundedInternalSetTaitDerivationWitnessWithRule rule)) :
    V ⊧/![P, d, D] (boundedInternalSetTaitDerivationWitnessWithRule rule) := by
  obtain ⟨n, hn, H, hH, hSeq, hEach⟩ :=
    (eval_boundedInternalSetTaitDerivationWitnessWithRule_iff rule ![P, d, W]).mp h
  apply (eval_boundedInternalSetTaitDerivationWitnessWithRule_iff rule ![P, d, D]).mpr
  refine ⟨n, hWD _ hn, H, hWD _ hH,
    boundedInternalSetSequentSequenceWitness_mono_support hWD hSeq, ?_⟩
  intro i hi
  obtain ⟨Γ, hΓ, hRow, B, hB, hEq, hRule⟩ := hEach i hi
  exact ⟨Γ, hΓ, hRow, B, hWD _ hB, hEq, hRuleMono B Γ W D hWD hRule⟩

private def taitDerivationStepAcceptedWithRule (rule : Semisentence ℒₛₑₜ 4)
    (T d i W : V) : Prop :=
  internalSetProofPrefix d i ∈ W ∧ V ⊧/![T, internalSetProofPrefix d i, d ‘ i, W] rule

private theorem taitDerivationStepAcceptedWithRule_definable
    (rule : Semisentence ℒₛₑₜ 4) (T d : V) :
    ℒₛₑₜ-relation[V] (taitDerivationStepAcceptedWithRule rule T d) := by
  have hEval : Defined (fun e : Fin 4 → V ↦ V ⊧/e rule) rule := ⟨fun _ ↦ Iff.rfl⟩
  have hRule : Language.Definable ℒₛₑₜ (fun e : Fin 2 → V ↦
      V ⊧/![T, internalSetProofPrefix d (e 0), d ‘ (e 0), e 1] rule) :=
    Language.Definable.substitution hEval.to_definable
      (by
        simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
        exact ⟨by zdef, by zdef, by zdef, by zdef,
          fun i ↦ Fin.elim0 i⟩)
  exact Language.Definable.and (by zdef) hRule

/-- The literal rule parameter P and semantic theory T are independent.
Only the supplied bridge at that fixed pair is required to be sound. -/
theorem boundedInternalSetTaitDerivationWitnessWithRule_sound
    (rule : Semisentence ℒₛₑₜ 4) {P T d W : V}
    (hRuleSound : ∀ H Γ W : V, (V ⊧/![P, H, Γ, W] rule) → IsInternalSetTaitRule T H Γ)
    (h : V ⊧/![P, d, W] (boundedInternalSetTaitDerivationWitnessWithRule rule)) :
    IsInternalSetTaitDerivation T d := by
  obtain ⟨n, _hn, H, _hH, hSeq, hEach⟩ :=
    (eval_boundedInternalSetTaitDerivationWitnessWithRule_iff rule ![P, d, W]).mp h
  obtain ⟨hn, hf, _hRange, _hLabels⟩ :=
    (eval_boundedInternalSetSequentSequenceWitness_iff ![d, n, H, W]).mp hSeq
  have hDom : domain d = n := domain_eq_of_mem_function hf
  refine ⟨IsFunction.of_mem hf, hDom.symm ▸ hn, ?_⟩
  intro i hi
  obtain ⟨Γ, _hΓ, hRow, B, _hB, hEq, hRule⟩ := hEach i (hDom ▸ hi)
  have hValue : d ‘ i = Γ := value_eq_of_kpair_mem hf hRow
  have hPrefix : B = internalSetProofPrefix d i := by simpa using hEq
  rw [hValue, ← hPrefix]
  exact hRuleSound B Γ W hRule

/-- Native finite definable collection supplies one support for every
line. The semantic theory T may be infinite or non-HF, and neither T nor
the independent literal parameter P is required to belong to the support. -/
theorem exists_hf_boundedInternalSetTaitDerivationWitnessWithRule
    (rule : Semisentence ℒₛₑₜ 4) {P T d : V}
    (hRuleMono : ∀ H Γ W D : V, W ⊆ D →
      (V ⊧/![P, H, Γ, W] rule) → V ⊧/![P, H, Γ, D] rule)
    (hRuleHF : ∀ H Γ : V, IsInternalSetTaitRule T H Γ →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![P, H, Γ, W] rule)
    (hd : IsInternalSetTaitDerivation T d) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![P, d, W] (boundedInternalSetTaitDerivationWitnessWithRule rule) := by
  obtain ⟨S, hS, hSeq⟩ := hd.sequentSequence.exists_hf_bounded_certificate
  have hTotal : ∀ i ∈ domain d, ∃ W ∈ cumulativeHierarchy (ω : V),
      taitDerivationStepAcceptedWithRule rule P d i W := by
    intro i hi
    obtain ⟨C, hC, hRule⟩ := hRuleHF (internalSetProofPrefix d i) (d ‘ i) (hd.step hi)
    let W := insert (internalSetProofPrefix d i) C
    have hCW : C ⊆ W := fun x hx ↦ mem_insert.mpr (.inr hx)
    exact ⟨W, isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
      (internalSetProofPrefix_mem_cumulativeHierarchy_omega hd.mem_cumulativeHierarchy_omega i) hC,
      mem_insert.mpr (.inl rfl), hRuleMono _ _ C W hCW hRule⟩
  obtain ⟨W, hW, hSW, hEach⟩ := exists_hf_common_support_extending
    (taitDerivationStepAcceptedWithRule rule P d)
    (taitDerivationStepAcceptedWithRule_definable rule P d)
    (IsFinite.of_mem_ω hd.domain_mem_omega) hS
    (fun _i _hi C E hCE hAccept ↦
      ⟨hCE _ hAccept.1, hRuleMono _ _ C E hCE hAccept.2⟩) hTotal
  have hSeqW := boundedInternalSetSequentSequenceContainerWitness_mono_support hSW hSeq
  obtain ⟨n, hn, H, hH, hBody⟩ :=
    (eval_boundedInternalSetSequentSequenceContainerWitness_iff ![d, W]).mp hSeqW
  have hFun := ((eval_boundedInternalSetSequentSequenceWitness_iff ![d, n, H, W]).mp hBody).2.1
  have hDom : domain d = n := domain_eq_of_mem_function hFun
  refine ⟨W, hW,
    (eval_boundedInternalSetTaitDerivationWitnessWithRule_iff rule ![P, d, W]).mpr
      ⟨n, hn, H, hH, hBody, ?_⟩⟩
  intro i hi
  have hiDom : i ∈ domain d := hDom.symm ▸ hi
  obtain ⟨Γ, hRow, _hUnique⟩ := exists_unique_of_mem_function hFun i hi
  have hΓ : Γ ∈ H := (kpair_mem_iff.mp (subset_prod_of_mem_function hFun _ hRow)).2
  have hValue : d ‘ i = Γ := value_eq_of_kpair_mem hFun hRow
  have hStep := hEach i hiDom
  exact ⟨Γ, hΓ, hRow, internalSetProofPrefix d i, hStep.1, rfl, hValue ▸ hStep.2⟩

/-- Both the actual native proof graph and its shared support are HF.
This is certificate existence, not production of an internal proof. -/
theorem InternalSetTaitProvable.exists_hf_bounded_certificateWithRule
    (rule : Semisentence ℒₛₑₜ 4) {P T Γ : V}
    (hRuleMono : ∀ H Γ W D : V, W ⊆ D →
      (V ⊧/![P, H, Γ, W] rule) → V ⊧/![P, H, Γ, D] rule)
    (hRuleHF : ∀ H Γ : V, IsInternalSetTaitRule T H Γ →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![P, H, Γ, W] rule)
    (h : InternalSetTaitProvable T Γ) :
    ∃ d ∈ cumulativeHierarchy (ω : V), ∃ W ∈ cumulativeHierarchy (ω : V),
      (V ⊧/![P, d, W] (boundedInternalSetTaitDerivationWitnessWithRule rule)) ∧ Γ ∈ range d := by
  obtain ⟨d, hd, hOccurs⟩ := h
  obtain ⟨W, hW, hAccept⟩ :=
    exists_hf_boundedInternalSetTaitDerivationWitnessWithRule rule hRuleMono hRuleHF hd
  exact ⟨d, hd.mem_cumulativeHierarchy_omega, W, hW, hAccept, hOccurs⟩

theorem isInternalSetTaitDerivation_iff_hf_bounded_certificateWithRule
    (rule : Semisentence ℒₛₑₜ 4) {P T d : V}
    (hRuleMono : ∀ H Γ W D : V, W ⊆ D →
      (V ⊧/![P, H, Γ, W] rule) → V ⊧/![P, H, Γ, D] rule)
    (hRuleSound : ∀ H Γ W : V, (V ⊧/![P, H, Γ, W] rule) → IsInternalSetTaitRule T H Γ)
    (hRuleHF : ∀ H Γ : V, IsInternalSetTaitRule T H Γ →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![P, H, Γ, W] rule) :
    IsInternalSetTaitDerivation T d ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![P, d, W] (boundedInternalSetTaitDerivationWitnessWithRule rule) :=
  ⟨exists_hf_boundedInternalSetTaitDerivationWitnessWithRule rule hRuleMono hRuleHF,
    fun ⟨_W, _hW, h⟩ ↦ boundedInternalSetTaitDerivationWitnessWithRule_sound rule hRuleSound h⟩

theorem eval_internalSetTaitDerivationCertificateGraphWithRule_iff
    (rule : Semisentence ℒₛₑₜ 4) (e : Fin 2 → V) {T : V}
    (hRuleMono : ∀ H Γ W D : V, W ⊆ D →
      (V ⊧/![e 0, H, Γ, W] rule) → V ⊧/![e 0, H, Γ, D] rule)
    (hRuleSound : ∀ H Γ W : V, (V ⊧/![e 0, H, Γ, W] rule) → IsInternalSetTaitRule T H Γ)
    (hRuleHF : ∀ H Γ : V, IsInternalSetTaitRule T H Γ →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![e 0, H, Γ, W] rule) :
    V ⊧/e (internalSetTaitDerivationCertificateGraphWithRule rule) ↔
      IsInternalSetTaitDerivation T (e 1) := by
  have hRaw : V ⊧/e (internalSetTaitDerivationCertificateGraphWithRule rule) ↔
      ∃ W, V ⊧/![e 0, e 1, W] (boundedInternalSetTaitDerivationWitnessWithRule rule) := by
    simp [-Defined.eval_iff, internalSetTaitDerivationCertificateGraphWithRule]
  rw [hRaw]
  constructor
  · rintro ⟨W, h⟩
    exact boundedInternalSetTaitDerivationWitnessWithRule_sound rule hRuleSound h
  · intro hd
    obtain ⟨W, _hW, h⟩ :=
      exists_hf_boundedInternalSetTaitDerivationWitnessWithRule rule hRuleMono hRuleHF hd
    exact ⟨W, h⟩

theorem eval_internalSetTaitProvabilityCertificateGraphWithRule_iff
    (rule : Semisentence ℒₛₑₜ 4) (e : Fin 2 → V) {T : V}
    (hRuleMono : ∀ H Γ W D : V, W ⊆ D →
      (V ⊧/![e 0, H, Γ, W] rule) → V ⊧/![e 0, H, Γ, D] rule)
    (hRuleSound : ∀ H Γ W : V, (V ⊧/![e 0, H, Γ, W] rule) → IsInternalSetTaitRule T H Γ)
    (hRuleHF : ∀ H Γ : V, IsInternalSetTaitRule T H Γ →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![e 0, H, Γ, W] rule) :
    V ⊧/e (internalSetTaitProvabilityCertificateGraphWithRule rule) ↔
      InternalSetTaitProvable T (e 1) := by
  have hRaw : V ⊧/e (internalSetTaitProvabilityCertificateGraphWithRule rule) ↔
      ∃ d W, (V ⊧/![e 0, d, W] (boundedInternalSetTaitDerivationWitnessWithRule rule)) ∧
        e 1 ∈ range d := by
    simp [-Defined.eval_iff, internalSetTaitProvabilityCertificateGraphWithRule,
      eval_boundedRangeMemGraph_iff]
  rw [hRaw]
  constructor
  · rintro ⟨d, _W, h, hOccurs⟩
    exact ⟨d, boundedInternalSetTaitDerivationWitnessWithRule_sound rule hRuleSound h, hOccurs⟩
  · rintro ⟨d, hd, hOccurs⟩
    obtain ⟨W, _hW, h⟩ :=
      exists_hf_boundedInternalSetTaitDerivationWitnessWithRule rule hRuleMono hRuleHF hd
    exact ⟨d, W, h, hOccurs⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetConcreteTaitRuleBounded -/

namespace FFL.FirstOrder.SetTheory
section
/-- The four native theories share a finite, external choice of checker.
Their axiom sets themselves are never inputs to a checking matrix. -/
inductive InternalSetConcreteTheory where
  | zf | zfc | zfi | zfci

namespace InternalSetConcreteTheory

/-- Arguments p,W. The extra inaccessible axiom is a fixed literal code,
not an assertion about inaccessible cardinals in the ambient model. -/
def axiomWitness : InternalSetConcreteTheory → Semisentence ℒₛₑₜ 2
  | .zf => boundedInternalSetZFAxiomWitness
  | .zfc => boundedInternalSetZFCAxiomWitness
  | .zfi => (boundedSetCodeExpr (setFormulaCodeExpr Axiom.existsInaccessible)).subst ![#0] ⋎
      boundedInternalSetZFAxiomWitness
  | .zfci => (boundedSetCodeExpr (setFormulaCodeExpr Axiom.existsInaccessible)).subst ![#0] ⋎
      boundedInternalSetZFCAxiomWitness

/-- The dummy theory slot is ignored; arguments dummy,p,W. -/
def axiomWithTheoryWitness (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 3 :=
  s.axiomWitness.subst ![#1, #2]

/-- Arguments H,Γ,W. Only the concrete axiom checker is substituted in
the ten-rule compiler; no infinite theory set occurs in the formula. -/
def ruleWitness (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 3 :=
  (boundedInternalSetTaitRuleWitnessWithAxiom s.axiomWithTheoryWitness).subst ![#0, #0, #1, #2]

/-- A uniform four-slot adapter for the derivation compiler. The first
slot is genuinely irrelevant, even for malformed native inputs. -/
def ruleWithTheoryWitness (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 4 :=
  s.ruleWitness.subst ![#1, #2, #3]

def ruleCertificateGraph (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 2 :=
  ∃¹ s.ruleWitness.subst ![#1, #2, #0]

theorem axiomWitness_membershipBounded (s : InternalSetConcreteTheory) :
    IsMembershipBounded s.axiomWitness := by
  cases s with
  | zf => exact boundedInternalSetZFAxiomWitness_membershipBounded
  | zfc => exact boundedInternalSetZFCAxiomWitness_membershipBounded
  | zfi =>
      exact .or ((boundedSetCodeExpr_membershipBounded _).subst _)
        boundedInternalSetZFAxiomWitness_membershipBounded
  | zfci =>
      exact .or ((boundedSetCodeExpr_membershipBounded _).subst _)
        boundedInternalSetZFCAxiomWitness_membershipBounded

theorem axiomWithTheoryWitness_membershipBounded (s : InternalSetConcreteTheory) :
    IsMembershipBounded s.axiomWithTheoryWitness := s.axiomWitness_membershipBounded.subst _

theorem ruleWitness_membershipBounded (s : InternalSetConcreteTheory) :
    IsMembershipBounded s.ruleWitness :=
  (boundedInternalSetTaitRuleWitnessWithAxiom_membershipBounded
    s.axiomWithTheoryWitness_membershipBounded).subst _

theorem ruleWithTheoryWitness_membershipBounded (s : InternalSetConcreteTheory) :
    IsMembershipBounded s.ruleWithTheoryWitness := s.ruleWitness_membershipBounded.subst _

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem eval_axiomWithTheoryWitness_iff (s : InternalSetConcreteTheory) (e : Fin 3 → V) :
    V ⊧/e s.axiomWithTheoryWitness ↔ V ⊧/![e 1, e 2] s.axiomWitness := by
  simp [-Defined.eval_iff, axiomWithTheoryWitness]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem eval_ruleWithTheoryWitness_iff (s : InternalSetConcreteTheory) (e : Fin 4 → V) :
    V ⊧/e s.ruleWithTheoryWitness ↔ V ⊧/![e 1, e 2, e 3] s.ruleWitness := by
  simp [-Defined.eval_iff, ruleWithTheoryWitness]

/-- Exact erasure of the theory slot of the generic rule checker. This
identity is syntactic, independent of any membership or grammar guard. -/
theorem eval_ruleWitness_iff_withAxiom (s : InternalSetConcreteTheory)
    (e : Fin 3 → V) (T : V) :
    V ⊧/e s.ruleWitness ↔
      V ⊧/![T, e 0, e 1,
        e 2] (boundedInternalSetTaitRuleWitnessWithAxiom s.axiomWithTheoryWitness) := by
  have hErased : V ⊧/e s.ruleWitness ↔
      V ⊧/![e 0, e 0, e 1, e 2]
        (boundedInternalSetTaitRuleWitnessWithAxiom s.axiomWithTheoryWitness) := by
    simp [-Defined.eval_iff, ruleWitness]
  rw [hErased, eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff,
    eval_boundedInternalSetTaitRuleWitnessWithAxiom_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, eval_axiomWithTheoryWitness_iff]

private theorem eval_zfi (e : Fin 2 → V) :
    V ⊧/e zfi.axiomWitness ↔
      e 0 = SetSyntaxQuotation.quoteSetSentence Axiom.existsInaccessible ∨
        V ⊧/e boundedInternalSetZFAxiomWitness := by
  simp [-Defined.eval_iff, axiomWitness, eval_boundedSetCodeExpr_iff,
    value_setFormulaCodeExpr, SetSyntaxQuotation.quoteSetSentence]

private theorem eval_zfci (e : Fin 2 → V) :
    V ⊧/e zfci.axiomWitness ↔
      e 0 = SetSyntaxQuotation.quoteSetSentence Axiom.existsInaccessible ∨
        V ⊧/e boundedInternalSetZFCAxiomWitness := by
  simp [-Defined.eval_iff, axiomWitness, eval_boundedSetCodeExpr_iff,
    value_setFormulaCodeExpr, SetSyntaxQuotation.quoteSetSentence]

/-- Actual native schema theories, including nonstandard native formula
instances. The family selector alone is externally finite. -/
noncomputable def axioms : InternalSetConcreteTheory → V
  | .zf => internalSetZFAxioms
  | .zfc => internalSetZFCAxioms
  | .zfi => internalSetZFIAxioms
  | .zfci => internalSetZFCIAxioms

theorem axiomWitness_mono_support (s : InternalSetConcreteTheory) {p W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![p, W] s.axiomWitness) : V ⊧/![p, D] s.axiomWitness := by
  cases s with
  | zf => exact boundedInternalSetZFAxiomWitness_mono_support hWD h
  | zfc => exact boundedInternalSetZFCAxiomWitness_mono_support hWD h
  | zfi =>
      exact (eval_zfi ![p, D]).mpr ((eval_zfi ![p, W]).mp h |>.imp id
        (boundedInternalSetZFAxiomWitness_mono_support hWD))
  | zfci =>
      exact (eval_zfci ![p, D]).mpr ((eval_zfci ![p, W]).mp h |>.imp id
        (boundedInternalSetZFCAxiomWitness_mono_support hWD))

theorem axiomWitness_sound (s : InternalSetConcreteTheory) {p W : V}
    (h : V ⊧/![p, W] s.axiomWitness) : p ∈ (s.axioms : V) := by
  cases s with
  | zf => exact mem_internalSetZFAxioms.mpr (boundedInternalSetZFAxiomWitness_sound h)
  | zfc => exact mem_internalSetZFCAxioms.mpr (boundedInternalSetZFCAxiomWitness_sound h)
  | zfi =>
      exact mem_internalSetZFIAxioms.mpr ((eval_zfi ![p, W]).mp h |>.imp id
        boundedInternalSetZFAxiomWitness_sound)
  | zfci =>
      exact mem_internalSetZFCIAxioms.mpr ((eval_zfci ![p, W]).mp h |>.imp id
        boundedInternalSetZFCAxiomWitness_sound)

theorem exists_hf_axiomWitness (s : InternalSetConcreteTheory) {p : V} (hp : p ∈ (s.axioms : V)) :
    ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![p, W] s.axiomWitness := by
  cases s with
  | zf => exact exists_hf_boundedInternalSetZFAxiomWitness (mem_internalSetZFAxioms.mp hp)
  | zfc => exact exists_hf_boundedInternalSetZFCAxiomWitness (mem_internalSetZFCAxioms.mp hp)
  | zfi =>
      rcases mem_internalSetZFIAxioms.mp hp with hp | hp
      · exact ⟨∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
          (eval_zfi ![p, (∅ : V)]).mpr (.inl hp)⟩
      · obtain ⟨W, hW, h⟩ := exists_hf_boundedInternalSetZFAxiomWitness hp
        exact ⟨W, hW, (eval_zfi ![p, W]).mpr (.inr h)⟩
  | zfci =>
      rcases mem_internalSetZFCIAxioms.mp hp with hp | hp
      · exact ⟨∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
          (eval_zfci ![p, (∅ : V)]).mpr (.inl hp)⟩
      · obtain ⟨W, hW, h⟩ := exists_hf_boundedInternalSetZFCAxiomWitness hp
        exact ⟨W, hW, (eval_zfci ![p, W]).mpr (.inr h)⟩

theorem mem_axioms_iff_hf_axiomWitness (s : InternalSetConcreteTheory) {p : V} :
    p ∈ (s.axioms : V) ↔ ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![p, W] s.axiomWitness :=
  ⟨s.exists_hf_axiomWitness, fun ⟨_W, _hW, h⟩ ↦ s.axiomWitness_sound h⟩

theorem ruleWitness_mono_support (s : InternalSetConcreteTheory) {H Γ W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![H, Γ, W] s.ruleWitness) : V ⊧/![H, Γ, D] s.ruleWitness := by
  apply (s.eval_ruleWitness_iff_withAxiom ![H, Γ, D] s.axioms).mpr
  apply boundedInternalSetTaitRuleWitnessWithAxiom_mono_support s.axiomWithTheoryWitness
    (T := s.axioms) (H := H) (Γ := Γ) (W := W) (D := D) ?_ hWD
      ((s.eval_ruleWitness_iff_withAxiom ![H, Γ, W] s.axioms).mp h)
  intro p A B hAB hAx
  exact (s.eval_axiomWithTheoryWitness_iff ![s.axioms, p, B]).mpr
    (s.axiomWitness_mono_support hAB ((s.eval_axiomWithTheoryWitness_iff ![s.axioms, p, A]).mp hAx))

theorem ruleWitness_sound (s : InternalSetConcreteTheory) {H Γ W : V}
    (h : V ⊧/![H, Γ, W] s.ruleWitness) : IsInternalSetTaitRule s.axioms H Γ := by
  apply boundedInternalSetTaitRuleWitnessWithAxiom_sound s.axiomWithTheoryWitness
    (T := s.axioms) (H := H) (Γ := Γ) (W := W) ?_
      ((s.eval_ruleWitness_iff_withAxiom ![H, Γ, W] s.axioms).mp h)
  intro p A hAx
  exact s.axiomWitness_sound ((s.eval_axiomWithTheoryWitness_iff ![s.axioms, p, A]).mp hAx)

theorem exists_hf_ruleWitness (s : InternalSetConcreteTheory) {H Γ : V}
    (h : IsInternalSetTaitRule s.axioms H Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![H, Γ, W] s.ruleWitness := by
  have hMono : ∀ p A B : V, A ⊆ B →
      (V ⊧/![s.axioms, p, A] s.axiomWithTheoryWitness) →
        V ⊧/![s.axioms, p, B] s.axiomWithTheoryWitness := by
    intro p A B hAB hAx
    exact (s.eval_axiomWithTheoryWitness_iff ![s.axioms, p, B]).mpr
      (s.axiomWitness_mono_support hAB ((s.eval_axiomWithTheoryWitness_iff ![s.axioms, p,
        A]).mp hAx))
  have hHF : ∀ p ∈ (s.axioms : V), IsInternalSetOpenFormula p →
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![s.axioms, p, W] s.axiomWithTheoryWitness := by
    intro p hp _hFormula
    obtain ⟨W, hW, hAx⟩ := s.exists_hf_axiomWitness hp
    exact ⟨W, hW, (s.eval_axiomWithTheoryWitness_iff ![s.axioms, p, W]).mpr hAx⟩
  obtain ⟨W, hW, hAccept⟩ :=
    exists_hf_boundedInternalSetTaitRuleWitnessWithAxiom s.axiomWithTheoryWitness hMono hHF h
  exact ⟨W, hW, (s.eval_ruleWitness_iff_withAxiom ![H, Γ, W] s.axioms).mpr hAccept⟩

theorem ruleWithTheoryWitness_mono_support (s : InternalSetConcreteTheory) {P H Γ W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![P, H, Γ, W] s.ruleWithTheoryWitness) :
    V ⊧/![P, H, Γ, D] s.ruleWithTheoryWitness :=
  (s.eval_ruleWithTheoryWitness_iff ![P, H, Γ, D]).mpr
    (s.ruleWitness_mono_support hWD ((s.eval_ruleWithTheoryWitness_iff ![P, H, Γ, W]).mp h))

theorem ruleWithTheoryWitness_sound (s : InternalSetConcreteTheory) {P H Γ W : V}
    (h : V ⊧/![P, H, Γ, W] s.ruleWithTheoryWitness) : IsInternalSetTaitRule s.axioms H Γ :=
  s.ruleWitness_sound ((s.eval_ruleWithTheoryWitness_iff ![P, H, Γ, W]).mp h)

theorem exists_hf_ruleWithTheoryWitness (s : InternalSetConcreteTheory) {P H Γ : V}
    (h : IsInternalSetTaitRule s.axioms H Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![P, H, Γ, W] s.ruleWithTheoryWitness := by
  obtain ⟨W, hW, hAccept⟩ := s.exists_hf_ruleWitness h
  exact ⟨W, hW, (s.eval_ruleWithTheoryWitness_iff ![P, H, Γ, W]).mpr hAccept⟩

@[simp] theorem eval_ruleCertificateGraph_iff (s : InternalSetConcreteTheory) (e : Fin 2 → V) :
    V ⊧/e s.ruleCertificateGraph ↔ IsInternalSetTaitRule s.axioms (e 0) (e 1) := by
  have hEval : V ⊧/e s.ruleCertificateGraph ↔ ∃ W, V ⊧/![e 0, e 1, W] s.ruleWitness := by
    simp [-Defined.eval_iff, ruleCertificateGraph]
  rw [hEval]
  exact ⟨fun ⟨_W, h⟩ ↦ s.ruleWitness_sound h, fun h ↦ by
    obtain ⟨W, _hW, hAccept⟩ := s.exists_hf_ruleWitness h
    exact ⟨W, hAccept⟩⟩

instance ruleCertificateGraph.defined (s : InternalSetConcreteTheory) :
    ℒₛₑₜ-relation[V] (IsInternalSetTaitRule s.axioms) via s.ruleCertificateGraph :=
  ⟨s.eval_ruleCertificateGraph_iff⟩

theorem eval_ruleCertificateGraph_iff_original (s : InternalSetConcreteTheory) (e : Fin 2 → V) :
    V ⊧/e s.ruleCertificateGraph ↔
      V ⊧/![s.axioms, e 0, e 1] IsInternalSetTaitRule.dfn := by simp

end InternalSetConcreteTheory
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetConcreteTaitDerivationBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
namespace InternalSetConcreteTheory

/-- Arguments d,W. The otherwise unused theory slot is filled by d;
no infinite native theory set occurs as a parameter of this matrix. -/
def derivationWitness (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 2 :=
  (boundedInternalSetTaitDerivationWitnessWithRule s.ruleWithTheoryWitness).subst ![#0, #0, #1]

theorem derivationWitness_membershipBounded (s : InternalSetConcreteTheory) :
    IsMembershipBounded s.derivationWitness :=
  (boundedInternalSetTaitDerivationWitnessWithRule_membershipBounded _
    s.ruleWithTheoryWitness_membershipBounded).subst _

def derivationCertificateGraph (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 1 :=
  ∃¹ s.derivationWitness.subst ![#1, #0]

/-- Arguments Γ,d,W. Occurrence uses an actual row of the proof graph. -/
def provabilityWitness (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 3 :=
  s.derivationWitness.subst ![#1, #2] ⋏ boundedRangeMemGraph #0 #1

theorem provabilityWitness_membershipBounded (s : InternalSetConcreteTheory) :
    IsMembershipBounded s.provabilityWitness :=
  .and (s.derivationWitness_membershipBounded.subst _) (boundedRangeMemGraph_membershipBounded _ _)

def provabilityCertificateGraph (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 1 :=
  ∃¹ ∃¹ s.provabilityWitness.subst ![#2, #1, #0]

/-- Arguments p,d,W. The singleton sequent is another bounded witness,
not an unbounded graph call hidden inside the checking matrix. -/
def sentenceProvabilityWitness (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2
    (boundedSingletonGraph #0 #1 ⋏ s.provabilityWitness.subst ![#0, #2, #3])

theorem sentenceProvabilityWitness_membershipBounded (s : InternalSetConcreteTheory) :
    IsMembershipBounded s.sentenceProvabilityWitness :=
  .bex #2 (.and (boundedSingletonGraph_membershipBounded _ _)
    (s.provabilityWitness_membershipBounded.subst _))

def sentenceProvabilityCertificateGraph (s : InternalSetConcreteTheory) : Semisentence ℒₛₑₜ 1 :=
  ∃¹ ∃¹ s.sentenceProvabilityWitness.subst ![#2, #1, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_derivationWitness_iff (s : InternalSetConcreteTheory) (e : Fin 2 → V) :
    V ⊧/e s.derivationWitness ↔
      V ⊧/![e 0, e 0,
        e 1] (boundedInternalSetTaitDerivationWitnessWithRule s.ruleWithTheoryWitness) := by
  simp [-Defined.eval_iff, derivationWitness]

theorem eval_provabilityWitness_iff (s : InternalSetConcreteTheory) (e : Fin 3 → V) :
    V ⊧/e s.provabilityWitness ↔
      (V ⊧/![e 1, e 2] s.derivationWitness) ∧ e 0 ∈ range (e 1) := by
  simp [-Defined.eval_iff, provabilityWitness, eval_boundedRangeMemGraph_iff]

theorem eval_sentenceProvabilityWitness_iff (s : InternalSetConcreteTheory) (e : Fin 3 → V) :
    V ⊧/e s.sentenceProvabilityWitness ↔
      ∃ Γ ∈ e 2, Γ = ({e 0} : V) ∧ V ⊧/![Γ, e 1, e 2] s.provabilityWitness := by
  simp [-Defined.eval_iff, sentenceProvabilityWitness, eval_boundedSingletonGraph_iff]

theorem derivationWitness_mono_support (s : InternalSetConcreteTheory) {d W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![d, W] s.derivationWitness) :
    V ⊧/![d, D] s.derivationWitness := by
  apply (s.eval_derivationWitness_iff ![d, D]).mpr
  exact boundedInternalSetTaitDerivationWitnessWithRule_mono_support s.ruleWithTheoryWitness
    (P := d) (d := d) (W := W) (D := D)
    (fun H Γ W D hWD h ↦ s.ruleWithTheoryWitness_mono_support
      (P := d) (H := H) (Γ := Γ) (W := W) (D := D) hWD h)
    hWD ((s.eval_derivationWitness_iff ![d, W]).mp h)

theorem derivationWitness_sound (s : InternalSetConcreteTheory) {d W : V}
    (h : V ⊧/![d, W] s.derivationWitness) :
    IsInternalSetTaitDerivation (s.axioms : V) d :=
  boundedInternalSetTaitDerivationWitnessWithRule_sound s.ruleWithTheoryWitness
    (P := d) (T := (s.axioms : V)) (d := d) (W := W)
    (fun H Γ W h ↦ s.ruleWithTheoryWitness_sound (P := d) (H := H) (Γ := Γ) (W := W) h)
    ((s.eval_derivationWitness_iff ![d, W]).mp h)

/-- The entire native proof and its shared checking container are HF.
The proof's length and syntax need not be externally standard. -/
theorem exists_hf_derivationWitness (s : InternalSetConcreteTheory) {d : V}
    (hd : IsInternalSetTaitDerivation (s.axioms : V) d) :
    ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![d, W] s.derivationWitness := by
  obtain ⟨W, hW, h⟩ :=
    exists_hf_boundedInternalSetTaitDerivationWitnessWithRule s.ruleWithTheoryWitness
    (P := d) (T := (s.axioms : V)) (d := d)
    (fun H Γ W D hWD h ↦ s.ruleWithTheoryWitness_mono_support
      (P := d) (H := H) (Γ := Γ) (W := W) (D := D) hWD h)
    (fun H Γ hRule ↦ s.exists_hf_ruleWithTheoryWitness (P := d) (H := H) (Γ := Γ) hRule) hd
  exact ⟨W, hW, (s.eval_derivationWitness_iff ![d, W]).mpr h⟩

theorem provabilityWitness_mono_support (s : InternalSetConcreteTheory) {Γ d W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![Γ, d, W] s.provabilityWitness) :
    V ⊧/![Γ, d, D] s.provabilityWitness := by
  obtain ⟨hd, hOccurs⟩ := (s.eval_provabilityWitness_iff ![Γ, d, W]).mp h
  exact (s.eval_provabilityWitness_iff ![Γ, d, D]).mpr ⟨s.derivationWitness_mono_support hWD hd,
    hOccurs⟩

theorem provabilityWitness_sound (s : InternalSetConcreteTheory) {Γ d W : V}
    (h : V ⊧/![Γ, d, W] s.provabilityWitness) : InternalSetTaitProvable (s.axioms : V) Γ := by
  obtain ⟨hd, hOccurs⟩ := (s.eval_provabilityWitness_iff ![Γ, d, W]).mp h
  exact ⟨d, s.derivationWitness_sound hd, hOccurs⟩

theorem exists_hf_provabilityWitness (s : InternalSetConcreteTheory) {Γ : V}
    (h : InternalSetTaitProvable (s.axioms : V) Γ) :
    ∃ d ∈ cumulativeHierarchy (ω : V), ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![Γ, d, W] s.provabilityWitness := by
  obtain ⟨d, hd, hOccurs⟩ := h
  obtain ⟨W, hW, hAccept⟩ := s.exists_hf_derivationWitness hd
  exact ⟨d, hd.mem_cumulativeHierarchy_omega, W, hW,
    (s.eval_provabilityWitness_iff ![Γ, d, W]).mpr ⟨hAccept, hOccurs⟩⟩

theorem sentenceProvabilityWitness_mono_support (s : InternalSetConcreteTheory) {p d W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![p, d, W] s.sentenceProvabilityWitness) :
    V ⊧/![p, d, D] s.sentenceProvabilityWitness := by
  obtain ⟨Γ, hΓ, hEq, hAccept⟩ := (s.eval_sentenceProvabilityWitness_iff ![p, d, W]).mp h
  exact (s.eval_sentenceProvabilityWitness_iff ![p, d, D]).mpr
    ⟨Γ, hWD _ hΓ, hEq, s.provabilityWitness_mono_support hWD hAccept⟩

theorem sentenceProvabilityWitness_sound (s : InternalSetConcreteTheory) {p d W : V}
    (h : V ⊧/![p, d, W] s.sentenceProvabilityWitness) :
    InternalSetTaitProvable (s.axioms : V) ({p} : V) := by
  obtain ⟨Γ, _hΓ, hEq, hAccept⟩ := (s.eval_sentenceProvabilityWitness_iff ![p, d, W]).mp h
  have hResult := s.provabilityWitness_sound hAccept
  dsimp only [Matrix.cons_val] at hEq hResult
  exact hEq ▸ hResult

theorem exists_hf_sentenceProvabilityWitness (s : InternalSetConcreteTheory) {p : V}
    (h : InternalSetTaitProvable (s.axioms : V) ({p} : V)) :
    ∃ d ∈ cumulativeHierarchy (ω : V), ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![p, d, W] s.sentenceProvabilityWitness := by
  have hSequent : IsInternalSetSequent ({p} : V) :=
    InternalSetTaitProvable.sequent (T := (s.axioms : V)) (Γ := ({p} : V)) h
  have hΓHF : ({p} : V) ∈ cumulativeHierarchy (ω : V) := hSequent.mem_cumulativeHierarchy_omega
  obtain ⟨d, hd, hOccurs⟩ := h
  obtain ⟨C, hC, hAccept⟩ := s.exists_hf_derivationWitness (d := d) hd
  let W : V := insert ({p} : V) C
  have hCW : C ⊆ W := fun x hx ↦ mem_insert.mpr (.inr hx)
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hΓHF hC
  have hAcceptW : V ⊧/![d, W] s.derivationWitness :=
    s.derivationWitness_mono_support (d := d) (W := C) (D := W) hCW hAccept
  have hProvW : V ⊧/![({p} : V), d, W] s.provabilityWitness :=
    (s.eval_provabilityWitness_iff ![({p} : V), d, W]).mpr ⟨hAcceptW, hOccurs⟩
  have hMem : ({p} : V) ∈ W := mem_insert.mpr (.inl rfl)
  exact ⟨d, hd.mem_cumulativeHierarchy_omega, W, hW,
    (s.eval_sentenceProvabilityWitness_iff ![p, d, W]).mpr ⟨({p} : V), hMem, rfl, hProvW⟩⟩

@[simp] theorem eval_derivationCertificateGraph_iff (s : InternalSetConcreteTheory) (e : Fin 1 →
  V) :
    V ⊧/e s.derivationCertificateGraph ↔ IsInternalSetTaitDerivation (s.axioms : V) (e 0) := by
  have hRaw : V ⊧/e s.derivationCertificateGraph ↔ ∃ W, V ⊧/![e 0, W] s.derivationWitness := by
    simp [-Defined.eval_iff, derivationCertificateGraph]
  rw [hRaw]
  exact ⟨fun ⟨_W, h⟩ ↦ s.derivationWitness_sound h,
    fun h ↦ by obtain ⟨W, _hW, hAccept⟩ := s.exists_hf_derivationWitness h
               exact ⟨W, hAccept⟩⟩

@[simp] theorem eval_provabilityCertificateGraph_iff (s : InternalSetConcreteTheory) (e : Fin 1 →
  V) :
    V ⊧/e s.provabilityCertificateGraph ↔ InternalSetTaitProvable (s.axioms : V) (e 0) := by
  have hRaw : V ⊧/e s.provabilityCertificateGraph ↔ ∃ d W, V ⊧/![e 0, d,
    W] s.provabilityWitness := by
    simp [-Defined.eval_iff, provabilityCertificateGraph]
  rw [hRaw]
  exact ⟨fun ⟨_d, _W, h⟩ ↦ s.provabilityWitness_sound h,
    fun h ↦ by obtain ⟨d, _hd, W, _hW, hAccept⟩ := s.exists_hf_provabilityWitness h
               exact ⟨d, W, hAccept⟩⟩

@[simp] theorem eval_sentenceProvabilityCertificateGraph_iff (s : InternalSetConcreteTheory) (e :
  Fin 1 → V) :
    V ⊧/e s.sentenceProvabilityCertificateGraph ↔ InternalSetTaitProvable (s.axioms : V) ({e 0} :
      V) := by
  have hRaw : V ⊧/e s.sentenceProvabilityCertificateGraph ↔
      ∃ d W, V ⊧/![e 0, d, W] s.sentenceProvabilityWitness := by
    simp [-Defined.eval_iff, sentenceProvabilityCertificateGraph]
  rw [hRaw]
  exact ⟨fun ⟨_d, _W, h⟩ ↦ s.sentenceProvabilityWitness_sound h,
    fun h ↦ by obtain ⟨d, _hd, W, _hW, hAccept⟩ := s.exists_hf_sentenceProvabilityWitness h
               exact ⟨d, W, hAccept⟩⟩

instance derivationCertificateGraph.defined (s : InternalSetConcreteTheory) :
    ℒₛₑₜ-predicate[V] (IsInternalSetTaitDerivation (s.axioms :
      V)) via s.derivationCertificateGraph :=
  ⟨s.eval_derivationCertificateGraph_iff⟩

instance provabilityCertificateGraph.defined (s : InternalSetConcreteTheory) :
    ℒₛₑₜ-predicate[V] (InternalSetTaitProvable (s.axioms : V)) via s.provabilityCertificateGraph :=
  ⟨s.eval_provabilityCertificateGraph_iff⟩

instance sentenceProvabilityCertificateGraph.defined (s : InternalSetConcreteTheory) :
    ℒₛₑₜ-predicate[V] (fun p ↦ InternalSetTaitProvable (s.axioms : V) ({p} : V))
      via s.sentenceProvabilityCertificateGraph :=
  ⟨s.eval_sentenceProvabilityCertificateGraph_iff⟩

end InternalSetConcreteTheory

def internalSetZFProvabilityCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  InternalSetConcreteTheory.zf.sentenceProvabilityCertificateGraph
def internalSetZFCProvabilityCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  InternalSetConcreteTheory.zfc.sentenceProvabilityCertificateGraph
def internalSetZFIProvabilityCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  InternalSetConcreteTheory.zfi.sentenceProvabilityCertificateGraph
def internalSetZFCIProvabilityCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  InternalSetConcreteTheory.zfci.sentenceProvabilityCertificateGraph

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_internalSetZFProvabilityCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetZFProvabilityCertificateGraph ↔ InternalSetZFProvable (e 0) := by
  simpa only [internalSetZFProvabilityCertificateGraph, InternalSetConcreteTheory.axioms,
    InternalSetZFProvable]
      using InternalSetConcreteTheory.zf.eval_sentenceProvabilityCertificateGraph_iff e

@[simp] theorem eval_internalSetZFCProvabilityCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetZFCProvabilityCertificateGraph ↔ InternalSetZFCProvable (e 0) := by
  simpa only [internalSetZFCProvabilityCertificateGraph, InternalSetConcreteTheory.axioms,
    InternalSetZFCProvable]
      using InternalSetConcreteTheory.zfc.eval_sentenceProvabilityCertificateGraph_iff e

@[simp] theorem eval_internalSetZFIProvabilityCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetZFIProvabilityCertificateGraph ↔ InternalSetZFIProvable (e 0) := by
  simpa only [internalSetZFIProvabilityCertificateGraph, InternalSetConcreteTheory.axioms,
    InternalSetZFIProvable]
      using InternalSetConcreteTheory.zfi.eval_sentenceProvabilityCertificateGraph_iff e

@[simp] theorem eval_internalSetZFCIProvabilityCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetZFCIProvabilityCertificateGraph ↔ InternalSetZFCIProvable (e 0) := by
  simpa only [internalSetZFCIProvabilityCertificateGraph, InternalSetConcreteTheory.axioms,
    InternalSetZFCIProvable]
      using InternalSetConcreteTheory.zfci.eval_sentenceProvabilityCertificateGraph_iff e

instance internalSetZFProvabilityCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFProvable via internalSetZFProvabilityCertificateGraph :=
  ⟨eval_internalSetZFProvabilityCertificateGraph_iff⟩
instance internalSetZFCProvabilityCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFCProvable via internalSetZFCProvabilityCertificateGraph :=
  ⟨eval_internalSetZFCProvabilityCertificateGraph_iff⟩
instance internalSetZFIProvabilityCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFIProvable via internalSetZFIProvabilityCertificateGraph :=
  ⟨eval_internalSetZFIProvabilityCertificateGraph_iff⟩
instance internalSetZFCIProvabilityCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFCIProvable via internalSetZFCIProvabilityCertificateGraph :=
  ⟨eval_internalSetZFCIProvabilityCertificateGraph_iff⟩

theorem eval_internalSetZFProvabilityCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetZFProvabilityCertificateGraph ↔ V ⊧/e InternalSetZFProvable.dfn := by simp
theorem eval_internalSetZFCProvabilityCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetZFCProvabilityCertificateGraph ↔ V ⊧/e InternalSetZFCProvable.dfn := by simp
theorem eval_internalSetZFIProvabilityCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetZFIProvabilityCertificateGraph ↔ V ⊧/e InternalSetZFIProvable.dfn := by simp
theorem eval_internalSetZFCIProvabilityCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetZFCIProvabilityCertificateGraph ↔ V ⊧/e InternalSetZFCIProvable.dfn := by simp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetConcreteProvabilityCompatibility -/

namespace FFL.FirstOrder.SetTheory
section
namespace InternalSetConcreteTheory

/-- The original literal predicate, including its unrestricted native
theory and proof quantifiers. It is not declared membership-bounded. -/
def originalProvabilityPredicate : InternalSetConcreteTheory → Semisentence ℒₛₑₜ 1
  | .zf => InternalSetZFProvable.dfn
  | .zfc => InternalSetZFCProvable.dfn
  | .zfi => InternalSetZFIProvable.dfn
  | .zfci => InternalSetZFCIProvable.dfn

/-- This fixed external compatibility theorem transfers a certificate
proof to the original predicate. It does not replace that predicate. -/
def sentenceProvabilityCompatibilitySentence (s : InternalSetConcreteTheory) :
    Sentence ℒₛₑₜ :=
  ∀¹ (s.sentenceProvabilityCertificateGraph 🡒 s.originalProvabilityPredicate)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_originalProvabilityPredicate_iff (s : InternalSetConcreteTheory)
    (e : Fin 1 → V) :
    V ⊧/e s.originalProvabilityPredicate ↔
      InternalSetTaitProvable (s.axioms : V) ({e 0} : V) := by
  cases s <;>
    simp only [originalProvabilityPredicate, axioms, Defined.eval_iff,
      InternalSetZFProvable, InternalSetZFCProvable,
      InternalSetZFIProvable, InternalSetZFCIProvable]

end InternalSetConcreteTheory

/-- All four fixed external compatibility sentences are actual ZF
theorems. Completeness is applied across arbitrary ZF models, not across
models of the target theory; no ambient choice or inaccessible is used. -/
theorem InternalSetConcreteTheory.zf_provable_sentenceProvabilityCompatibility
    (s : InternalSetConcreteTheory) :
    𝗭𝗙 ⊢ s.sentenceProvabilityCompatibilitySentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simp only [InternalSetConcreteTheory.sentenceProvabilityCompatibilitySentence,
    models_iff, Semiformula.eval_all, LogicalConnective.HomClass.map_imply,
    LogicalConnective.Prop.arrow_eq]
  intro p h
  exact (s.eval_originalProvabilityPredicate_iff ![p]).mpr
    ((s.eval_sentenceProvabilityCertificateGraph_iff ![p]).mp h)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Quotation of the fixed compatibility proof yields a genuine native
ZF derivation; no semantic truth-to-proof rule is applied to native codes. -/
theorem InternalSetConcreteTheory.internalSetZFProvable_sentenceProvabilityCompatibility
    (s : InternalSetConcreteTheory) :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V)
      s.sentenceProvabilityCompatibilitySentence) :=
  internalSetZFProvable_of_provable s.zf_provable_sentenceProvabilityCompatibility
end
end FFL.FirstOrder.SetTheory
