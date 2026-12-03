module

public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.Transitive
public import Foundation.FirstOrder.SetTheory.Provability.Syntax

/-!
# Internal Formula Evaluation, Satisfaction, and Quotation

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))


/-! ### InternalSetEvaluation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The two native atomic interpretations. The separate grammar guard
ensures that the relation code is equality `0` or membership `1`. -/
def InternalSetAtomicTruth (ε v r t u : V) : Prop :=
  (r = (0 : V) ∧ internalSetTermValue ε v t = internalSetTermValue ε v u) ∨
    (r = (1 : V) ∧ internalSetTermValue ε v t ∈ internalSetTermValue ε v u)

instance InternalSetAtomicTruth.definable :
    Language.DefinableRel₅ ℒₛₑₜ (InternalSetAtomicTruth (V := V)) := by
  unfold InternalSetAtomicTruth
  zdef

@[simp] theorem internalSetAtomicTruth_eq (ε v t u : V) :
    InternalSetAtomicTruth ε v (0 : V) t u ↔
      internalSetTermValue ε v t = internalSetTermValue ε v u := by
  simp [InternalSetAtomicTruth]

@[simp] theorem internalSetAtomicTruth_mem (ε v t u : V) :
    InternalSetAtomicTruth ε v (1 : V) t u ↔
      internalSetTermValue ε v t ∈ internalSetTermValue ε v u := by
  simp [InternalSetAtomicTruth]

/-- Prepend using the assignment's native domain. This packages the
composition needed by uniform truth clauses. -/
noncomputable def assignmentPrependAtDomain (A a v : V) : V :=
  assignmentPrepend A (domain v) a v

instance assignmentPrependAtDomain.definable : ℒₛₑₜ-function₃[V] assignmentPrependAtDomain := by
  exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction₁.comp (F := domain) (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.projection 2)

/-- One truth step, looking up immediate subformulas in a lower-rank
history. Exact constructor equalities reject malformed native trees.
Universal quantification is vacuously true over an empty carrier. -/
def InternalSetTruthClause (A ε p h v : V) : Prop :=
  (∃ r t u, p = internalSetRel r t u ∧ InternalSetAtomicTruth ε v r t u) ∨
  (∃ r t u, p = internalSetNRel r t u ∧ ¬ InternalSetAtomicTruth ε v r t u) ∨
  p = internalSetVerum ∨
  (p = internalSetFalsum ∧ False) ∨
  (∃ a b, p = internalSetAnd a b ∧ v ∈ h ‘ a ∧ v ∈ h ‘ b) ∨
  (∃ a b, p = internalSetOr a b ∧ (v ∈ h ‘ a ∨ v ∈ h ‘ b)) ∨
  (∃ a, p = internalSetAll a ∧
    ∀ x ∈ A, assignmentPrependAtDomain A x v ∈ h ‘ a) ∨
  (∃ a, p = internalSetExs a ∧
    ∃ x ∈ A, assignmentPrependAtDomain A x v ∈ h ‘ a)

instance InternalSetTruthClause.definable :
    Language.DefinableRel₅ ℒₛₑₜ (InternalSetTruthClause (V := V)) := by
  unfold InternalSetTruthClause
  apply Language.Definable.or
  · zdef
  · apply Language.Definable.or
    · zdef
    · apply Language.Definable.or
      · zdef
      · apply Language.Definable.or
        · zdef
        · apply Language.Definable.or
          · zdef
          · apply Language.Definable.or
            · zdef
            · apply Language.Definable.or
              · zdef
              · zdef

private theorem truthClause_rel (A ε h v r t u : V) :
    InternalSetTruthClause A ε (internalSetRel r t u) h v ↔ InternalSetAtomicTruth ε v r t u := by
  simp [InternalSetTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem truthClause_nrel (A ε h v r t u : V) :
    InternalSetTruthClause A ε (internalSetNRel r t u) h v ↔
      ¬ InternalSetAtomicTruth ε v r t u := by
  simp [InternalSetTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem truthClause_verum (A ε h v : V) :
    InternalSetTruthClause A ε internalSetVerum h v := by
  exact Or.inr (Or.inr (Or.inl rfl))

private theorem truthClause_falsum (A ε h v : V) :
    ¬ InternalSetTruthClause A ε internalSetFalsum h v := by
  simp [InternalSetTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem truthClause_and (A ε h v p q : V) :
    InternalSetTruthClause A ε (internalSetAnd p q) h v ↔ v ∈ h ‘ p ∧ v ∈ h ‘ q := by
  simp [InternalSetTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem truthClause_or (A ε h v p q : V) :
    InternalSetTruthClause A ε (internalSetOr p q) h v ↔ v ∈ h ‘ p ∨ v ∈ h ‘ q := by
  simp [InternalSetTruthClause, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum, internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

private theorem truthClause_all (A ε h v p : V) :
    InternalSetTruthClause A ε (internalSetAll p) h v ↔
      ∀ x ∈ A, assignmentPrepend A (domain v) x v ∈ h ‘ p := by
  simp [InternalSetTruthClause, assignmentPrependAtDomain, internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

private theorem truthClause_exs (A ε h v p : V) :
    InternalSetTruthClause A ε (internalSetExs p) h v ↔
      ∃ x ∈ A, assignmentPrepend A (domain v) x v ∈ h ‘ p := by
  simp [InternalSetTruthClause, assignmentPrependAtDomain, internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]


/-- Packed parameter `q=⟨A,⟨X,ε⟩⟩`: the step is simultaneously definable
in the carrier, free-variable context, assignment, code, and history. -/
noncomputable def internalSetTruthStep (q p h : V) : V :=
  sep (internalFiniteAssignments (kpair.π₁ q))
    (fun v ↦ IsInternalSetFormula (kpair.π₁ (kpair.π₂ q)) (domain v) p ∧
      InternalSetTruthClause (kpair.π₁ q) (kpair.π₂ (kpair.π₂ q)) p h v)
    (by
      apply Language.Definable.and
      · zdef
      · exact Language.DefinableRel₅.comp (P := InternalSetTruthClause)
          (Language.DefinableFunction.const (kpair.π₁ q))
          (Language.DefinableFunction.const (kpair.π₂ (kpair.π₂ q)))
          (Language.DefinableFunction.const p)
          (Language.DefinableFunction.const h)
          (Language.DefinableFunction.projection 0))

instance internalSetTruthStep.definable : ℒₛₑₜ-function₃[V] internalSetTruthStep := by
  have hd : ℒₛₑₜ-relation₄[V] (fun Y q p h ↦ ∀ v,
      v ∈ Y ↔ v ∈ internalFiniteAssignments (kpair.π₁ q) ∧
        IsInternalSetFormula (kpair.π₁ (kpair.π₂ q)) (domain v) p ∧
          InternalSetTruthClause (kpair.π₁ q) (kpair.π₂ (kpair.π₂ q)) p h v) := by
    apply Language.Definable.all
    apply Language.Definable.biconditional
    · zdef
    · apply Language.Definable.and
      · zdef
      · apply Language.Definable.and
        · zdef
        · exact Language.DefinableRel₅.comp (P := InternalSetTruthClause)
            (Language.DefinableFunction₁.comp (F := kpair.π₁)
              (Language.DefinableFunction.projection 2))
            (Language.DefinableFunction₁.comp (F := kpair.π₂)
              (Language.DefinableFunction₁.comp (F := kpair.π₂)
                (Language.DefinableFunction.projection 2)))
            (Language.DefinableFunction.projection 3)
            (Language.DefinableFunction.projection 4)
            (Language.DefinableFunction.projection 0)
  apply hd.of_iff
  intro w
  change w 0 = internalSetTruthStep (w 1) (w 2) (w 3) ↔ _
  simp only [mem_ext_iff, internalSetTruthStep, mem_sep_iff]

theorem internalSetTruthStep_parameter_definable (q : V) :
    ℒₛₑₜ-function₂[V] (internalSetTruthStep q) :=
  Language.DefinableFunction₃.comp (F := internalSetTruthStep)
    (Language.DefinableFunction.const q)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)

/-- Uniform native truth assignment set for an arbitrary internal code.
This is an internal rank recursion, not recursion on external Lean syntax
and not an external well-foundedness assumption on the ambient model. -/
noncomputable def internalSetTruthAssignments (A X ε p : V) : V :=
  rankRecursion (internalSetTruthStep ⟨A, ⟨X, ε⟩ₖ⟩ₖ)
    (internalSetTruthStep_parameter_definable _) p

instance internalSetTruthAssignments.definable :
    ℒₛₑₜ-function₄[V] internalSetTruthAssignments := by
  have := rankRecursion_parameter_definable (internalSetTruthStep (V := V))
    internalSetTruthStep.definable
  unfold internalSetTruthAssignments
  exact Language.DefinableFunction₂.comp
    (F := fun q p ↦ rankRecursion (internalSetTruthStep q)
      (internalSetTruthStep_parameter_definable q) p)
    (Language.DefinableFunction₂.comp (F := kpair)
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction₂.comp (F := kpair)
        (Language.DefinableFunction.projection 1)
        (Language.DefinableFunction.projection 2)))
    (Language.DefinableFunction.projection 3)

private theorem internalSetTruthAssignments_parameter_definable (A X ε : V) :
    ℒₛₑₜ-function₁[V] (internalSetTruthAssignments A X ε) :=
  Language.DefinableFunction₄.comp (F := internalSetTruthAssignments)
    (Language.DefinableFunction.const A) (Language.DefinableFunction.const X)
    (Language.DefinableFunction.const ε) (Language.DefinableFunction.projection 0)

/-- Genuine uniform native evaluation. Its five arguments are all internal
sets. The truth set enforces native finite bound-assignment validity and
the formula grammar. Free-parameter validity `ε ∈ A ^ X` is a separate
assumption: for arbitrary `ε` this is a totalized semantic extension. -/
def InternalSetEval (A X ε v p : V) : Prop := v ∈ internalSetTruthAssignments A X ε p

instance InternalSetEval.definable : Language.DefinableRel₅ ℒₛₑₜ (InternalSetEval (V := V)) := by
  unfold InternalSetEval
  exact Language.DefinableRel.comp (P := Membership.mem)
    (Language.DefinableFunction₄.comp (F := internalSetTruthAssignments)
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction.projection 2)
      (Language.DefinableFunction.projection 4))
    (Language.DefinableFunction.projection 3)

private noncomputable def internalSetTruthHistory (A X ε p : V) : V :=
  classFunctionRestriction (internalSetTruthAssignments A X ε)
    (internalSetTruthAssignments_parameter_definable A X ε)
    (cumulativeHierarchy (rank p))

private theorem internalSetTruthAssignments_eq (A X ε p : V) :
    internalSetTruthAssignments A X ε p =
      internalSetTruthStep ⟨A, ⟨X, ε⟩ₖ⟩ₖ p (internalSetTruthHistory A X ε p) := by
  exact rankRecursion_eq (internalSetTruthStep ⟨A, ⟨X, ε⟩ₖ⟩ₖ)
    (internalSetTruthStep_parameter_definable _) p

private theorem internalSetTruthHistory_value (A X ε : V) {c p : V}
    (h : rank c ∈ rank p) :
    (internalSetTruthHistory A X ε p) ‘ c = internalSetTruthAssignments A X ε c :=
  rankRecursion_history_value (internalSetTruthStep ⟨A, ⟨X, ε⟩ₖ⟩ₖ)
    (internalSetTruthStep_parameter_definable _) h

private theorem internalSetEval_iff (A X ε v p : V) :
    InternalSetEval A X ε v p ↔ v ∈ internalFiniteAssignments A ∧
      IsInternalSetFormula X (domain v) p ∧
        InternalSetTruthClause A ε p (internalSetTruthHistory A X ε p) v := by
  unfold InternalSetEval
  rw [internalSetTruthAssignments_eq]
  simp only [internalSetTruthStep, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair]

theorem internalSetTruthAssignments_subset (A X ε p : V) :
    internalSetTruthAssignments A X ε p ⊆ internalFiniteAssignments A := by
  intro v hv
  exact ((internalSetEval_iff A X ε v p).mp hv).1

theorem InternalSetEval.assignment {A X ε v p : V} (h : InternalSetEval A X ε v p) :
    IsInternalAssignment A (domain v) v :=
  mem_internalFiniteAssignments_iff.mp ((internalSetEval_iff A X ε v p).mp h).1

theorem InternalSetEval.formula {A X ε v p : V} (h : InternalSetEval A X ε v p) :
    IsInternalSetFormula X (domain v) p := ((internalSetEval_iff A X ε v p).mp h).2.1

theorem internalSetEval_rel {A X ε n v r t u : V} (hv : IsInternalAssignment A n v)
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm X n t) (hu : IsInternalSetTerm X n u) :
    InternalSetEval A X ε v (internalSetRel r t u) ↔ InternalSetAtomicTruth ε v r t u := by
  rw [internalSetEval_iff, truthClause_rel]
  simp only [hv.mem_internalFiniteAssignments, hv.domain_eq,
    isInternalSetFormula_rel_iff, hv.1, hr, ht, hu, and_self, true_and]

theorem internalSetEval_nrel {A X ε n v r t u : V} (hv : IsInternalAssignment A n v)
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm X n t) (hu : IsInternalSetTerm X n u) :
    InternalSetEval A X ε v (internalSetNRel r t u) ↔ ¬ InternalSetAtomicTruth ε v r t u := by
  rw [internalSetEval_iff, truthClause_nrel]
  simp only [hv.mem_internalFiniteAssignments, hv.domain_eq,
    isInternalSetFormula_nrel_iff, hv.1, hr, ht, hu, and_self, true_and]

theorem internalSetEval_verum {A X ε n v : V} (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v internalSetVerum := by
  rw [internalSetEval_iff]
  exact ⟨hv.mem_internalFiniteAssignments,
    isInternalSetFormula_verum_iff.mpr (by simpa only [hv.domain_eq] using hv.1),
    truthClause_verum _ _ _ _⟩

theorem internalSetEval_falsum (A X ε v : V) :
    ¬ InternalSetEval A X ε v internalSetFalsum := by
  intro h
  exact truthClause_falsum _ _ _ _ ((internalSetEval_iff A X ε v internalSetFalsum).mp h).2.2

theorem internalSetEval_and {A X ε n v p q : V} (hv : IsInternalAssignment A n v)
    (hp : IsInternalSetFormula X n p) (hq : IsInternalSetFormula X n q) :
    InternalSetEval A X ε v (internalSetAnd p q) ↔
      InternalSetEval A X ε v p ∧ InternalSetEval A X ε v q := by
  rw [internalSetEval_iff, truthClause_and,
    internalSetTruthHistory_value A X ε (rank_lt_internalSetAnd_left p q),
    internalSetTruthHistory_value A X ε (rank_lt_internalSetAnd_right p q)]
  simp only [hv.mem_internalFiniteAssignments, hv.domain_eq,
    isInternalSetFormula_and_iff, hp, hq, and_self, true_and, InternalSetEval]

theorem internalSetEval_or {A X ε n v p q : V} (hv : IsInternalAssignment A n v)
    (hp : IsInternalSetFormula X n p) (hq : IsInternalSetFormula X n q) :
    InternalSetEval A X ε v (internalSetOr p q) ↔
      InternalSetEval A X ε v p ∨ InternalSetEval A X ε v q := by
  rw [internalSetEval_iff, truthClause_or,
    internalSetTruthHistory_value A X ε (rank_lt_internalSetOr_left p q),
    internalSetTruthHistory_value A X ε (rank_lt_internalSetOr_right p q)]
  simp only [hv.mem_internalFiniteAssignments, hv.domain_eq,
    isInternalSetFormula_or_iff, hp, hq, and_self, true_and, InternalSetEval]

theorem internalSetEval_all {A X ε n v p : V} (hv : IsInternalAssignment A n v)
    (hp : IsInternalSetFormula X (succ n) p) :
    InternalSetEval A X ε v (internalSetAll p) ↔
      ∀ a ∈ A, InternalSetEval A X ε (assignmentPrepend A n a v) p := by
  rw [internalSetEval_iff, truthClause_all,
    internalSetTruthHistory_value A X ε (rank_lt_internalSetAll p)]
  simp only [hv.mem_internalFiniteAssignments, hv.domain_eq,
    isInternalSetFormula_all_iff, hv.1, hp, and_self, true_and, InternalSetEval]

theorem internalSetEval_exs {A X ε n v p : V} (hv : IsInternalAssignment A n v)
    (hp : IsInternalSetFormula X (succ n) p) :
    InternalSetEval A X ε v (internalSetExs p) ↔
      ∃ a ∈ A, InternalSetEval A X ε (assignmentPrepend A n a v) p := by
  rw [internalSetEval_iff, truthClause_exs,
    internalSetTruthHistory_value A X ε (rank_lt_internalSetExs p)]
  simp only [hv.mem_internalFiniteAssignments, hv.domain_eq,
    isInternalSetFormula_exs_iff, hv.1, hp, and_self, true_and, InternalSetEval]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNegationDefinitions -/

namespace FFL.FirstOrder.SetTheory
section
/-- A fixed parameter-free graph for the total native negation step.
The atom branches preserve arbitrary payloads, and the final branch is
the actual empty-set default outside all eight recognized projection tags.
Thus the formula also describes malformed native inputs exactly. -/
def internalSetNegStep.dfn : Semisentence ℒₛₑₜ 3 := f“y p h.
  ∃ t a z0 z1 z2 z3 z4 z5 z6 z7,
    !kpair.π₁.dfn t p ∧ !kpair.π₂.dfn a p ∧
    !((SetCodeExpr.nat 0).name) z0 ∧ !((SetCodeExpr.nat 1).name) z1 ∧
    !((SetCodeExpr.nat 2).name) z2 ∧ !((SetCodeExpr.nat 3).name) z3 ∧
    !((SetCodeExpr.nat 4).name) z4 ∧ !((SetCodeExpr.nat 5).name) z5 ∧
    !((SetCodeExpr.nat 6).name) z6 ∧ !((SetCodeExpr.nat 7).name) z7 ∧ (
      (t = z0 ∧ !kpair.dfn y z1 a) ∨
      (t = z1 ∧ !kpair.dfn y z0 a) ∨
      (t = z2 ∧ !internalSetFalsum.dfn y) ∨
      (t = z3 ∧ !internalSetVerum.dfn y) ∨
      (t = z4 ∧ !internalSetOr.dfn y
        (!value.dfn h (!kpair.π₁.dfn a)) (!value.dfn h (!kpair.π₂.dfn a))) ∨
      (t = z5 ∧ !internalSetAnd.dfn y
        (!value.dfn h (!kpair.π₁.dfn a)) (!value.dfn h (!kpair.π₂.dfn a))) ∨
      (t = z6 ∧ !internalSetExs.dfn y (!value.dfn h a)) ∨
      (t = z7 ∧ !internalSetAll.dfn y (!value.dfn h a)) ∨
      (t ≠ z0 ∧ t ≠ z1 ∧ t ≠ z2 ∧ t ≠ z3 ∧
        t ≠ z4 ∧ t ≠ z5 ∧ t ≠ z6 ∧ t ≠ z7 ∧ !isEmpty y))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance internalSetNegStep.defined :
    ℒₛₑₜ-function₂[V] internalSetNegStep via internalSetNegStep.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  have hEval : V ⊧/v internalSetNegStep.dfn ↔
      (kpair.π₁ (v 1) = (0 : V) ∧ v 0 = ⟨(1 : V), kpair.π₂ (v 1)⟩ₖ) ∨
      (kpair.π₁ (v 1) = (1 : V) ∧ v 0 = ⟨(0 : V), kpair.π₂ (v 1)⟩ₖ) ∨
      (kpair.π₁ (v 1) = (2 : V) ∧ v 0 = internalSetFalsum) ∨
      (kpair.π₁ (v 1) = (3 : V) ∧ v 0 = internalSetVerum) ∨
      (kpair.π₁ (v 1) = (4 : V) ∧ v 0 =
        internalSetOr ((v 2) ‘ (kpair.π₁ (kpair.π₂ (v 1))))
          ((v 2) ‘ (kpair.π₂ (kpair.π₂ (v 1))))) ∨
      (kpair.π₁ (v 1) = (5 : V) ∧ v 0 =
        internalSetAnd ((v 2) ‘ (kpair.π₁ (kpair.π₂ (v 1))))
          ((v 2) ‘ (kpair.π₂ (kpair.π₂ (v 1))))) ∨
      (kpair.π₁ (v 1) = (6 : V) ∧ v 0 = internalSetExs ((v 2) ‘ (kpair.π₂ (v 1)))) ∨
      (kpair.π₁ (v 1) = (7 : V) ∧ v 0 = internalSetAll ((v 2) ‘ (kpair.π₂ (v 1)))) ∨
      (kpair.π₁ (v 1) ≠ (0 : V) ∧ kpair.π₁ (v 1) ≠ (1 : V) ∧ kpair.π₁ (v 1) ≠ (2 : V) ∧
        kpair.π₁ (v 1) ≠ (3 : V) ∧ kpair.π₁ (v 1) ≠ (4 : V) ∧ kpair.π₁ (v 1) ≠ (5 : V) ∧
        kpair.π₁ (v 1) ≠ (6 : V) ∧ kpair.π₁ (v 1) ≠ (7 : V) ∧ v 0 = (∅ : V)) := by
    simp [internalSetNegStep.dfn]
  rw [hEval]
  unfold internalSetNegStep
  dsimp only
  split_ifs <;> simp_all

/-- The same formula defines native negation in every ambient ZF model;
it is obtained from the exact internal rank-recursion certificate. -/
def internalSetNeg.dfn : Semisentence ℒₛₑₜ 2 :=
  rankRecursion.dfn internalSetNegStep.dfn


instance internalSetNeg.defined :
    ℒₛₑₜ-function₁[V] internalSetNeg via internalSetNeg.dfn := by
  unfold internalSetNeg internalSetNeg.dfn
  infer_instance
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSatisfaction -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native sentencehood has no free-variable names and no bound context. -/
def IsInternalSetSentence (p : V) : Prop := IsInternalSetFormula (∅ : V) (0 : V) p

instance IsInternalSetSentence.definable : ℒₛₑₜ-predicate[V] IsInternalSetSentence := by
  unfold IsInternalSetSentence
  zdef

/-- Uniform satisfaction of an internal membership-language sentence in A.
This is truth for a set-sized internal carrier, not ambient truth. -/
def internalSetSatisfies (A p : V) : Prop := InternalSetEval A ∅ ∅ ∅ p

instance internalSetSatisfies.definable : ℒₛₑₜ-relation[V] internalSetSatisfies := by
  unfold internalSetSatisfies
  exact Language.DefinableRel₅.comp (P := InternalSetEval)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.projection 1)

theorem internalSetSatisfies.sentence {A p : V} (h : internalSetSatisfies A p) :
    IsInternalSetSentence p := by
  have hs := InternalSetEval.formula h
  simpa only [IsInternalSetSentence, domain_empty, zero_def] using hs

/-- Satisfaction of a native set of sentence codes. The usual nonempty
carrier requirement is stated separately when asserting a model structure. -/
def internalSetModelsTheory (A T : V) : Prop := ∀ p ∈ T, internalSetSatisfies A p

instance internalSetModelsTheory.definable : ℒₛₑₜ-relation[V] internalSetModelsTheory := by
  unfold internalSetModelsTheory
  apply Language.Definable.all
  apply Language.Definable.imp
  · zdef
  · exact Language.DefinableRel.comp (P := internalSetSatisfies)
      (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction.projection 0)

theorem internalSetModelsTheory_mono {A T U : V}
    (h : internalSetModelsTheory A T) (hUT : U ⊆ T) : internalSetModelsTheory A U :=
  fun p hp ↦ h p (hUT p hp)

theorem internalSetModelsTheory.sentences {A T : V} (h : internalSetModelsTheory A T) :
    ∀ p ∈ T, IsInternalSetSentence p := fun p hp ↦ (h p hp).sentence

/-- Uniform truth of a unary code at a point, with the bound variable
introduced from the empty context. -/
def InternalSetUnaryTruth (A X ε p z : V) : Prop :=
  InternalSetEval A X ε (assignmentPrepend A (0 : V) z ∅) p

instance InternalSetUnaryTruth.definable :
    Language.DefinableRel₅ ℒₛₑₜ (InternalSetUnaryTruth (V := V)) := by
  unfold InternalSetUnaryTruth
  exact Language.DefinableRel₅.comp (P := InternalSetEval)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.projection 2)
    (Language.DefinableFunction₄.comp (F := assignmentPrepend)
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction.const (0 : V))
      (Language.DefinableFunction.projection 4)
      (Language.DefinableFunction.const (∅ : V)))
    (Language.DefinableFunction.projection 3)

theorem internalSetUnaryTruth_parameter_definable (A X ε p : V) :
    ℒₛₑₜ-predicate[V] (InternalSetUnaryTruth A X ε p) :=
  Language.DefinableRel₅.comp (P := InternalSetUnaryTruth)
    (Language.DefinableFunction.const A)
    (Language.DefinableFunction.const X)
    (Language.DefinableFunction.const ε)
    (Language.DefinableFunction.const p)
    (Language.DefinableFunction.projection 0)

/-- The native subset of the carrier defined by a one-bound-variable code
and a native free assignment. This definition is uniform in the code. -/
noncomputable def internalSetDefinedSubset (A X ε p : V) : V :=
  sep A (InternalSetUnaryTruth A X ε p) (internalSetUnaryTruth_parameter_definable A X ε p)

instance internalSetDefinedSubset.definable : ℒₛₑₜ-function₄[V] internalSetDefinedSubset := by
  have hd : Language.DefinableRel₅ ℒₛₑₜ (fun (Y A X ε p : V) ↦ ∀ z : V,
      z ∈ Y ↔ z ∈ A ∧ InternalSetUnaryTruth A X ε p z) := by
    apply Language.Definable.all
    apply Language.Definable.biconditional
    · zdef
    · apply Language.Definable.and
      · zdef
      · exact Language.DefinableRel₅.comp (P := InternalSetUnaryTruth)
          (Language.DefinableFunction.projection 2)
          (Language.DefinableFunction.projection 3)
          (Language.DefinableFunction.projection 4)
          (Language.DefinableFunction.projection 5)
          (Language.DefinableFunction.projection 0)
  apply hd.of_iff
  intro w
  change w 0 = internalSetDefinedSubset (w 1) (w 2) (w 3) (w 4) ↔ _
  simp only [mem_ext_iff, internalSetDefinedSubset, mem_sep_iff]

@[simp] theorem mem_internalSetDefinedSubset {A X ε p z : V} :
    z ∈ internalSetDefinedSubset A X ε p ↔
      z ∈ A ∧ InternalSetEval A X ε (assignmentPrepend A (0 : V) z ∅) p := mem_sep_iff

theorem internalSetDefinedSubset_subset (A X ε p : V) : internalSetDefinedSubset A X ε p ⊆ A :=
  fun _ hz ↦ (mem_internalSetDefinedSubset.mp hz).1
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFormulaCertificates -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A local parsing clause records immediate subformula obligations as
native context/code pairs in the supplied certificate set. -/
def internalSetFormulaCertificateClause (X C n p : V) : Prop :=
  n ∈ (ω : V) ∧ (
    (∃ r t u, p = internalSetRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    (∃ r t u, p = internalSetNRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    p = internalSetVerum ∨ p = internalSetFalsum ∨
    (∃ a b, p = internalSetAnd a b ∧ ⟨n, a⟩ₖ ∈ C ∧ ⟨n, b⟩ₖ ∈ C) ∨
    (∃ a b, p = internalSetOr a b ∧ ⟨n, a⟩ₖ ∈ C ∧ ⟨n, b⟩ₖ ∈ C) ∨
    (∃ a, p = internalSetAll a ∧ ⟨succ n, a⟩ₖ ∈ C) ∨
    (∃ a, p = internalSetExs a ∧ ⟨succ n, a⟩ₖ ∈ C))

instance internalSetFormulaCertificateClause.definable :
    ℒₛₑₜ-relation₄[V] internalSetFormulaCertificateClause := by
  unfold internalSetFormulaCertificateClause
  zdef

/-- Every actual context/code pair in a certificate satisfies its local
parsing clause. Other elements of C are ignored and cannot certify a
formula. The certificate need not be externally finite. -/
def IsInternalSetFormulaCertificate (X C : V) : Prop :=
  ∀ n p, ⟨n, p⟩ₖ ∈ C → internalSetFormulaCertificateClause X C n p

instance IsInternalSetFormulaCertificate.definable :
    ℒₛₑₜ-relation[V] IsInternalSetFormulaCertificate := by
  unfold IsInternalSetFormulaCertificate
  zdef


/-- Internal Foundation, expressed as definable rank induction, makes
local parsing certificates sound even in externally ill-founded models.
No external recursion over the purported certificate is used. -/
theorem IsInternalSetFormulaCertificate.formula {X C n p : V}
    (hC : IsInternalSetFormulaCertificate X C) (hp : ⟨n, p⟩ₖ ∈ C) :
    IsInternalSetFormula X n p := by
  have hAll : ∀ p : V, True → ∀ n, ⟨n, p⟩ₖ ∈ C → IsInternalSetFormula X n p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable
      rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ ∀ n, ⟨n, p⟩ₖ ∈ C → IsInternalSetFormula X n p) (by zdef)
    intro p _ ih n hp
    obtain ⟨hn, h⟩ := hC n p hp
    rcases h with h | h | h | h | h | h | h | h
    · obtain ⟨r, t, u, rfl, hr, ht, hu⟩ := h
      exact isInternalSetFormula_rel_iff.mpr ⟨hn, hr, ht, hu⟩
    · obtain ⟨r, t, u, rfl, hr, ht, hu⟩ := h
      exact isInternalSetFormula_nrel_iff.mpr ⟨hn, hr, ht, hu⟩
    · subst p
      exact isInternalSetFormula_verum_iff.mpr hn
    · subst p
      exact isInternalSetFormula_falsum_iff.mpr hn
    · obtain ⟨a, b, rfl, ha, hb⟩ := h
      exact isInternalSetFormula_and_iff.mpr
        ⟨ih a trivial (rank_lt_internalSetAnd_left a b) n ha,
          ih b trivial (rank_lt_internalSetAnd_right a b) n hb⟩
    · obtain ⟨a, b, rfl, ha, hb⟩ := h
      exact isInternalSetFormula_or_iff.mpr
        ⟨ih a trivial (rank_lt_internalSetOr_left a b) n ha,
          ih b trivial (rank_lt_internalSetOr_right a b) n hb⟩
    · obtain ⟨a, rfl, ha⟩ := h
      exact isInternalSetFormula_all_iff.mpr
        ⟨hn, ih a trivial (rank_lt_internalSetAll a) (succ n) ha⟩
    · obtain ⟨a, rfl, ha⟩ := h
      exact isInternalSetFormula_exs_iff.mpr
        ⟨hn, ih a trivial (rank_lt_internalSetExs a) (succ n) ha⟩
  exact hAll p trivial n hp

/-- A certificate can be formed by Separation on omega times one bounded
hierarchy stage. All valid contexts for the bounded codes are included;
no family of individual parse witnesses is selected. -/
theorem IsInternalSetFormula.exists_certificate {X n p : V}
    (hp : IsInternalSetFormula X n p) :
    ∃ C, IsInternalSetFormulaCertificate X C ∧ ⟨n, p⟩ₖ ∈ C := by
  let B : V := cumulativeHierarchy (succ (rank p))
  have hStage : IsOrdinal (succ (rank p)) := (rank_isOrdinal p).succ
  let C : V := {z ∈ (ω : V) ×ˢ B ;
    IsInternalSetFormula X (kpair.π₁ z) (kpair.π₂ z)}
  have hMem {j q : V} :
      ⟨j, q⟩ₖ ∈ C ↔ (j ∈ (ω : V) ∧ q ∈ B) ∧ IsInternalSetFormula X j q := by
    simp only [C, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  have hDown {q a : V} (hq : q ∈ B) (ha : rank a ∈ rank q) : a ∈ B := by
    apply (mem_cumulativeHierarchy_iff_rank_lt hStage).mpr
    exact hStage.transitive (rank q)
      ((mem_cumulativeHierarchy_iff_rank_lt hStage).mp hq) (rank a) ha
  refine ⟨C, ?_, hMem.mpr ⟨⟨hp.context_mem_omega, mem_cumulativeHierarchy_succ_rank p⟩, hp⟩⟩
  intro j q hq
  obtain ⟨⟨hj, hqB⟩, hForm⟩ := hMem.mp hq
  refine ⟨hj, ?_⟩
  rcases hForm.cases with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain ⟨a, b, rfl, ha, hb⟩ := h
    right; right; right; right; left
    exact ⟨a, b, rfl,
      hMem.mpr ⟨⟨ha.context_mem_omega, hDown hqB (rank_lt_internalSetAnd_left a b)⟩, ha⟩,
      hMem.mpr ⟨⟨hb.context_mem_omega, hDown hqB (rank_lt_internalSetAnd_right a b)⟩, hb⟩⟩
  · obtain ⟨a, b, rfl, ha, hb⟩ := h
    right; right; right; right; right; left
    exact ⟨a, b, rfl,
      hMem.mpr ⟨⟨ha.context_mem_omega, hDown hqB (rank_lt_internalSetOr_left a b)⟩, ha⟩,
      hMem.mpr ⟨⟨hb.context_mem_omega, hDown hqB (rank_lt_internalSetOr_right a b)⟩, hb⟩⟩
  · obtain ⟨a, rfl, ha⟩ := h
    right; right; right; right; right; right; left
    exact ⟨a, rfl, hMem.mpr
      ⟨⟨ha.context_mem_omega, hDown hqB (rank_lt_internalSetAll a)⟩, ha⟩⟩
  · obtain ⟨a, rfl, ha⟩ := h
    right; right; right; right; right; right; right
    exact ⟨a, rfl, hMem.mpr
      ⟨⟨ha.context_mem_omega, hDown hqB (rank_lt_internalSetExs a)⟩, ha⟩⟩

/-- Uniform native grammar is equivalent to existence of a local parsing
certificate. This covers all native codes and internal finite contexts,
not just quotations of externally finite formulas. -/
theorem isInternalSetFormula_iff_certificate {X n p : V} :
    IsInternalSetFormula X n p ↔
      ∃ C, IsInternalSetFormulaCertificate X C ∧ ⟨n, p⟩ₖ ∈ C :=
  ⟨IsInternalSetFormula.exists_certificate, fun ⟨_C, hC, hp⟩ ↦ hC.formula hp⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalEvaluationQuotation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Semantic correctness of term quotation. Native free assignments are
supplied explicitly; an arbitrary external infinite assignment is not
silently assumed to be an internal function graph. -/
theorem internalSetTermValue_quoteTerm {ξ : Type*} {n : ℕ}
    (freeCode : ξ → V) (ε₀ v : V) (e : Fin n → V) (ε : ξ → V)
    (hBound : ∀ i : Fin n, v ‘ ((i : ℕ) : V) = e i)
    (hFree : ∀ x, ε₀ ‘ (freeCode x) = ε x) (t : Semiterm ℒₛₑₜ ξ n) :
    internalSetTermValue ε₀ v
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode t) =
        t.val e ε := by
  cases t with
  | bvar i =>
    rw [quoteSetTerm_bvar, internalSetTermValue_bvar]
    exact hBound i
  | fvar x =>
    rw [quoteSetTerm_fvar, internalSetTermValue_fvar]
    exact hFree x
  | func f _ => exact Empty.elim f

theorem internalSetTermValue_quoteAssignment {ξ : Type*} {n : ℕ} {A : V}
    (freeCode : ξ → V) (ε₀ : V) (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ A) (hFree : ∀ x, ε₀ ‘ (freeCode x) = ε x)
    (t : Semiterm ℒₛₑₜ ξ n) :
    internalSetTermValue ε₀ (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode t) =
        t.val e ε :=
  internalSetTermValue_quoteTerm freeCode ε₀ _ e ε (quoteInternalAssignment_value e he) hFree t

section RelativizationLaws
omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Set relativization changes quantifiers, not atomic evaluations. -/
theorem evalInSet_rel_iff {ξ : Type*} {n k : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (r : (ℒₛₑₜ).Rel k) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    evalInSet A e ε (.rel r t) ↔ Semiformula.Eval e ε (.rel r t) := by
  have hTerm (u : Semiterm ℒₛₑₜ ξ n) :
      (Rew.rewriteMap some u).val e (setRelativizedAssignment A ε) = u.val e ε := by
    cases u with
    | bvar i => rfl
    | fvar x => rfl
    | func f _ => exact Empty.elim f
  change (standardStructure V).rel r
    (fun i ↦ (Rew.rewriteMap some (t i)).val e (setRelativizedAssignment A ε)) ↔ _
  have hVec : (fun i ↦ (Rew.rewriteMap some (t i)).val e (setRelativizedAssignment A ε)) =
      (fun i ↦ (t i).val e ε) := funext (fun i ↦ hTerm (t i))
  rw [hVec]
  rfl

theorem evalInSet_nrel_iff {ξ : Type*} {n k : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (r : (ℒₛₑₜ).Rel k) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    evalInSet A e ε (.nrel r t) ↔ Semiformula.Eval e ε (.nrel r t) :=
  not_congr (evalInSet_rel_iff A e ε r t)

@[simp] theorem evalInSet_verum_iff {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V) :
    evalInSet A e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True := Iff.rfl

@[simp] theorem evalInSet_falsum_iff {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V) :
    evalInSet A e ε (⊥ : Semiformula ℒₛₑₜ ξ n) ↔ False := Iff.rfl

theorem evalInSet_and_iff {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (p q : Semiformula ℒₛₑₜ ξ n) :
    evalInSet A e ε (p ⋏ q) ↔ evalInSet A e ε p ∧ evalInSet A e ε q := Iff.rfl

theorem evalInSet_or_iff {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (p q : Semiformula ℒₛₑₜ ξ n) :
    evalInSet A e ε (p ⋎ q) ↔ evalInSet A e ε p ∨ evalInSet A e ε q := Iff.rfl

theorem evalInSet_all_iff {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (p : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalInSet A e ε (∀¹ p) ↔ ∀ a ∈ A, evalInSet A (a :> e) ε p := by
  change (∀ a : V, ¬ a ∈ A ∨ evalInSet A (a :> e) ε p) ↔ _
  simp only [← imp_iff_not_or]

theorem evalInSet_exs_iff {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (p : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalInSet A e ε (∃¹ p) ↔ ∃ a ∈ A, evalInSet A (a :> e) ε p := Iff.rfl

end RelativizationLaws


section NativeFormulaCorrectness

/-- On every quoted external formula, uniform native evaluation agrees with
the existing relativized semantics. The native free assignment is explicit;
no coding of arbitrary external infinite functions is assumed. -/
theorem internalSetEval_quoteFormula_iff {ξ : Type*} {X : V}
    (freeCode : ξ → V) (hNames : ∀ x, freeCode x ∈ X)
    (A ε₀ : V) (ε : ξ → V) (hFree : ∀ x, ε₀ ‘ (freeCode x) = ε x)
    {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n) :
    ∀ (e : Fin n → V), (∀ i, e i ∈ A) →
      (InternalSetEval A X ε₀ (quoteInternalAssignment A e)
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode freeCode φ) ↔ evalInSet A e ε φ) := by
  induction φ using Semiformula.rec' with
  | @hverum n =>
    intro e he
    rw [quoteSetFormula_verum, evalInSet_verum_iff]
    exact iff_true_intro (internalSetEval_verum (quoteInternalAssignment_valid e he))
  | @hfalsum n =>
    intro e he
    rw [quoteSetFormula_falsum, evalInSet_falsum_iff]
    exact iff_false_intro (internalSetEval_falsum _ _ _ _)
  | @hrel n k r t =>
    intro e he
    have hv := quoteInternalAssignment_valid e he
    cases r <;>
      rw [quoteSetFormula_rel, internalSetEval_rel hv
        (by simp [SetSyntaxQuotation.setRelCode])
        (IsInternalSetTerm.quoteTerm freeCode hNames (t 0))
        (IsInternalSetTerm.quoteTerm freeCode hNames (t 1)), evalInSet_rel_iff]
    all_goals
      simp only [SetSyntaxQuotation.setRelCode, internalSetAtomicTruth_eq,
        internalSetAtomicTruth_mem,
        internalSetTermValue_quoteAssignment freeCode ε₀ e ε he hFree]
      rfl
  | @hnrel n k r t =>
    intro e he
    have hv := quoteInternalAssignment_valid e he
    cases r <;>
      rw [quoteSetFormula_nrel, internalSetEval_nrel hv
        (by simp [SetSyntaxQuotation.setRelCode])
        (IsInternalSetTerm.quoteTerm freeCode hNames (t 0))
        (IsInternalSetTerm.quoteTerm freeCode hNames (t 1)), evalInSet_nrel_iff]
    all_goals
      simp only [SetSyntaxQuotation.setRelCode, internalSetAtomicTruth_eq,
        internalSetAtomicTruth_mem,
        internalSetTermValue_quoteAssignment freeCode ε₀ e ε he hFree]
      rfl
  | @hand n p q ihp ihq =>
    intro e he
    rw [quoteSetFormula_and, internalSetEval_and (quoteInternalAssignment_valid e he)
      (IsInternalSetFormula.quoteFormula freeCode hNames p)
      (IsInternalSetFormula.quoteFormula freeCode hNames q), evalInSet_and_iff]
    exact and_congr (ihp e he) (ihq e he)
  | @hor n p q ihp ihq =>
    intro e he
    rw [quoteSetFormula_or, internalSetEval_or (quoteInternalAssignment_valid e he)
      (IsInternalSetFormula.quoteFormula freeCode hNames p)
      (IsInternalSetFormula.quoteFormula freeCode hNames q), evalInSet_or_iff]
    exact or_congr (ihp e he) (ihq e he)
  | @hall n p ih =>
    intro e he
    rw [quoteSetFormula_all, internalSetEval_all (quoteInternalAssignment_valid e he)
      (IsInternalSetFormula.quoteFormula freeCode hNames p), evalInSet_all_iff]
    apply forall_congr'
    intro a
    apply imp_congr_right
    intro ha
    have hea : ∀ i : Fin (n + 1), (a :> e) i ∈ A := by
      intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ j => exact he j
    simpa only [quoteInternalAssignment_cons] using ih (a :> e) hea
  | @hexs n p ih =>
    intro e he
    rw [quoteSetFormula_exs, internalSetEval_exs (quoteInternalAssignment_valid e he)
      (IsInternalSetFormula.quoteFormula freeCode hNames p), evalInSet_exs_iff]
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    have hea : ∀ i : Fin (n + 1), (a :> e) i ∈ A := by
      intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ j => exact he j
    simpa only [quoteInternalAssignment_cons] using ih (a :> e) hea

theorem IsInternalSetSentence.quoteSetSentence (σ : Sentence ℒₛₑₜ) :
    IsInternalSetSentence (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  IsInternalSetFormula.quoteFormula Empty.elim (fun x ↦ nomatch x) σ

theorem internalSetSatisfies_quoteSetSentence_iff (A : V) (σ : Sentence ℒₛₑₜ) :
    internalSetSatisfies A (SetSyntaxQuotation.quoteSetSentence (V := V) σ) ↔
      setModelsSentence A σ := by
  simpa only [internalSetSatisfies, setModelsSentence, SetSyntaxQuotation.quoteSetSentence,
    SetSyntaxQuotation.quoteSetSemisentence, quoteInternalAssignment_empty] using
    internalSetEval_quoteFormula_iff (X := (∅ : V)) Empty.elim (fun x ↦ nomatch x)
      A (∅ : V) Empty.elim (fun x ↦ nomatch x) σ ![] (fun i ↦ Fin.elim0 i)

/-- The uniformly defined native subset agrees with the old fixed-formula
truth subset on every quoted unary formula. -/
theorem mem_internalSetDefinedSubset_quoteFormula_iff {ξ : Type*} {X : V}
    (freeCode : ξ → V) (hNames : ∀ x, freeCode x ∈ X)
    (A ε₀ : V) (ε : ξ → V) (hFree : ∀ x, ε₀ ‘ (freeCode x) = ε x)
    (φ : Semiformula ℒₛₑₜ ξ 1) (z : V) :
    z ∈ internalSetDefinedSubset A X ε₀
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode φ) ↔ z ∈ A ∧ evalInSet A ![z] ε φ := by
  rw [mem_internalSetDefinedSubset]
  apply and_congr_right
  intro hz
  have he : ∀ i : Fin 1, (![z] : Fin 1 → V) i ∈ A := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hz
  have hQ := internalSetEval_quoteFormula_iff freeCode hNames A ε₀ ε hFree φ ![z] he
  rw [quoteInternalAssignment_cons, quoteInternalAssignment_empty] at hQ
  exact hQ

theorem internalSetDefinedSubset_quoteFormula {ξ : Type*} {X : V}
    (freeCode : ξ → V) (hNames : ∀ x, freeCode x ∈ X)
    (A ε₀ : V) (ε : ξ → V) (hFree : ∀ x, ε₀ ‘ (freeCode x) = ε x)
    (φ : Semiformula ℒₛₑₜ ξ 1) :
    internalSetDefinedSubset A X ε₀
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode φ) = setFormulaTruthSet A A ε φ := by
  ext z
  rw [mem_internalSetDefinedSubset_quoteFormula_iff freeCode hNames A ε₀ ε hFree,
    mem_setFormulaTruthSet]

end NativeFormulaCorrectness
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNegationSemantics -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native negation preserves the native grammar, including nonstandard
codes and internal finite contexts. The induction predicate is definable. -/
theorem IsInternalSetFormula.neg {X n p : V} (hp : IsInternalSetFormula X n p) :
    IsInternalSetFormula X n (internalSetNeg p) := by
  refine IsInternalSetFormula.induction
    (fun n p ↦ IsInternalSetFormula X n (internalSetNeg p)) (by zdef)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u hn hr ht hu
    rw [internalSetNeg_rel, isInternalSetFormula_nrel_iff]
    exact ⟨hn, hr, ht, hu⟩
  · intro n r t u hn hr ht hu
    rw [internalSetNeg_nrel, isInternalSetFormula_rel_iff]
    exact ⟨hn, hr, ht, hu⟩
  · intro n hn
    rw [internalSetNeg_verum, isInternalSetFormula_falsum_iff]
    exact hn
  · intro n hn
    rw [internalSetNeg_falsum, isInternalSetFormula_verum_iff]
    exact hn
  · intro n p q _hp _hq ihp ihq
    rw [internalSetNeg_and, isInternalSetFormula_or_iff]
    exact ⟨ihp, ihq⟩
  · intro n p q _hp _hq ihp ihq
    rw [internalSetNeg_or, isInternalSetFormula_and_iff]
    exact ⟨ihp, ihq⟩
  · intro n p hn _hp ih
    rw [internalSetNeg_all, isInternalSetFormula_exs_iff]
    exact ⟨hn, ih⟩
  · intro n p hn _hp ih
    rw [internalSetNeg_exs, isInternalSetFormula_all_iff]
    exact ⟨hn, ih⟩

/-- Involution is asserted only on valid native codes, not on the
arbitrary totalized values at malformed objects. -/
theorem internalSetNeg_neg {X n p : V} (hp : IsInternalSetFormula X n p) :
    internalSetNeg (internalSetNeg p) = p := by
  refine IsInternalSetFormula.induction
    (fun _n p ↦ internalSetNeg (internalSetNeg p) = p) (by zdef)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro _n r t u _hn _hr _ht _hu
    simp only [internalSetNeg_rel, internalSetNeg_nrel]
  · intro _n r t u _hn _hr _ht _hu
    simp only [internalSetNeg_nrel, internalSetNeg_rel]
  · intro _n _hn
    simp only [internalSetNeg_verum, internalSetNeg_falsum]
  · intro _n _hn
    simp only [internalSetNeg_falsum, internalSetNeg_verum]
  · intro _n p q _hp _hq ihp ihq
    simp only [internalSetNeg_and, internalSetNeg_or, ihp, ihq]
  · intro _n p q _hp _hq ihp ihq
    simp only [internalSetNeg_or, internalSetNeg_and, ihp, ihq]
  · intro _n p _hn _hp ih
    simp only [internalSetNeg_all, internalSetNeg_exs, ih]
  · intro _n p _hn _hp ih
    simp only [internalSetNeg_exs, internalSetNeg_all, ih]

/-- Negation complements native evaluation on every valid code and valid
bound-assignment graph. The free graph remains the evaluator's arbitrary
totalized parameter, so no extra free-assignment hypothesis is needed. -/
theorem internalSetEval_neg {A X ε n v p : V}
    (hv : IsInternalAssignment A n v) (hp : IsInternalSetFormula X n p) :
    InternalSetEval A X ε v (internalSetNeg p) ↔ ¬ InternalSetEval A X ε v p := by
  classical
  have hAll : ∀ v : V, IsInternalAssignment A n v →
      (InternalSetEval A X ε v (internalSetNeg p) ↔ ¬ InternalSetEval A X ε v p) := by
    refine IsInternalSetFormula.induction
      (fun n p ↦ ∀ v : V, IsInternalAssignment A n v →
        (InternalSetEval A X ε v (internalSetNeg p) ↔ ¬ InternalSetEval A X ε v p))
      (by
        apply Language.Definable.all
        apply Language.Definable.imp
        · zdef
        · apply Language.Definable.biconditional
          · exact Language.DefinableRel₅.comp (P := InternalSetEval)
              (Language.DefinableFunction.const A)
              (Language.DefinableFunction.const X)
              (Language.DefinableFunction.const ε)
              (Language.DefinableFunction.projection 0)
              (Language.DefinableFunction₁.comp (F := internalSetNeg)
                (Language.DefinableFunction.projection 2))
          · apply Language.Definable.not
            exact Language.DefinableRel₅.comp (P := InternalSetEval)
              (Language.DefinableFunction.const A)
              (Language.DefinableFunction.const X)
              (Language.DefinableFunction.const ε)
              (Language.DefinableFunction.projection 0)
              (Language.DefinableFunction.projection 2))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
    · intro n r t u _hn hr ht hu v hv
      rw [internalSetNeg_rel, internalSetEval_nrel hv hr ht hu,
        internalSetEval_rel hv hr ht hu]
    · intro n r t u _hn hr ht hu v hv
      rw [internalSetNeg_nrel, internalSetEval_rel hv hr ht hu,
        internalSetEval_nrel hv hr ht hu]
      exact not_not.symm
    · intro n _hn v hv
      simp only [internalSetNeg_verum, internalSetEval_falsum, internalSetEval_verum hv, not_true]
    · intro n _hn v hv
      simp only [internalSetNeg_falsum, internalSetEval_verum hv,
        internalSetEval_falsum, not_false_eq_true]
    · intro n p q hp hq ihp ihq v hv
      rw [internalSetNeg_and, internalSetEval_or hv hp.neg hq.neg,
        internalSetEval_and hv hp hq, ihp v hv, ihq v hv]
      tauto
    · intro n p q hp hq ihp ihq v hv
      rw [internalSetNeg_or, internalSetEval_and hv hp.neg hq.neg,
        internalSetEval_or hv hp hq, ihp v hv, ihq v hv]
      tauto
    · intro n p _hn hp ih v hv
      rw [internalSetNeg_all, internalSetEval_exs hv hp.neg, internalSetEval_all hv hp]
      constructor
      · rintro ⟨a, ha, hNeg⟩ hEvery
        exact ((ih _ (hv.prepend ha)).mp hNeg) (hEvery a ha)
      · intro hNot
        push Not at hNot
        obtain ⟨a, ha, hFalse⟩ := hNot
        exact ⟨a, ha, (ih _ (hv.prepend ha)).mpr hFalse⟩
    · intro n p _hn hp ih v hv
      rw [internalSetNeg_exs, internalSetEval_all hv hp.neg, internalSetEval_exs hv hp]
      constructor
      · intro hEvery hSome
        obtain ⟨a, ha, hTrue⟩ := hSome
        exact ((ih _ (hv.prepend ha)).mp (hEvery a ha)) hTrue
      · intro hNot a ha
        apply (ih _ (hv.prepend ha)).mpr
        intro hTrue
        exact hNot ⟨a, ha, hTrue⟩
  exact hAll v hv

theorem IsInternalSetSentence.neg {p : V} (hp : IsInternalSetSentence p) :
    IsInternalSetSentence (internalSetNeg p) :=
  (show IsInternalSetFormula (∅ : V) (0 : V) p from hp).neg

/-- Sentence satisfaction is complemented even for an empty carrier. -/
theorem internalSetSatisfies_neg {A p : V} (hp : IsInternalSetSentence p) :
    internalSetSatisfies A (internalSetNeg p) ↔ ¬ internalSetSatisfies A p :=
  internalSetEval_neg (IsInternalAssignment.empty A) hp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFormulaDefinitions -/

namespace FFL.FirstOrder.SetTheory
section
/-- Fixed parameter-free recognition of a positive atomic formula. -/
def internalSetFormulaRelClause.dfn : Semisentence ℒₛₑₜ 3 := f“X n p.
  ∃ r t u, p = !internalSetRel.dfn r t u ∧
    r ∈ !((SetCodeExpr.nat 2).name) ∧
    !IsInternalSetTerm.dfn X n t ∧ !IsInternalSetTerm.dfn X n u”

/-- Fixed parameter-free recognition of a negative atomic formula. -/
def internalSetFormulaNRelClause.dfn : Semisentence ℒₛₑₜ 3 := f“X n p.
  ∃ r t u, p = !internalSetNRel.dfn r t u ∧
    r ∈ !((SetCodeExpr.nat 2).name) ∧
    !IsInternalSetTerm.dfn X n t ∧ !IsInternalSetTerm.dfn X n u”

/-- A local parsing clause is expressed entirely in the membership
language. Child obligations refer to native context/code pairs in C. -/
def internalSetFormulaCertificateClause.dfn : Semisentence ℒₛₑₜ 4 := f“X C n p.
  n ∈ !isω ∧ (
    !internalSetFormulaRelClause.dfn X n p ∨
    !internalSetFormulaNRelClause.dfn X n p ∨
    p = !internalSetVerum.dfn ∨ p = !internalSetFalsum.dfn ∨
    (∃ a b, p = !internalSetAnd.dfn a b ∧
      !kpair.dfn n a ∈ C ∧ !kpair.dfn n b ∈ C) ∨
    (∃ a b, p = !internalSetOr.dfn a b ∧
      !kpair.dfn n a ∈ C ∧ !kpair.dfn n b ∈ C) ∨
    (∃ a, p = !internalSetAll.dfn a ∧ !kpair.dfn (!succ.dfn n) a ∈ C) ∨
    (∃ a, p = !internalSetExs.dfn a ∧ !kpair.dfn (!succ.dfn n) a ∈ C))”

/-- One fixed certificate formula, independent of the ambient model. -/
def IsInternalSetFormulaCertificate.dfn : Semisentence ℒₛₑₜ 2 := f“X C.
  ∀ n p, !kpair.dfn n p ∈ C → !internalSetFormulaCertificateClause.dfn X C n p”

/-- Uniform parameter-free native grammar. Its witness is a set of local
parsing obligations, not a model-dependent defining formula or an external
list of standard syntax trees. -/
def IsInternalSetFormula.dfn : Semisentence ℒₛₑₜ 3 := f“X n p.
  ∃ C, !IsInternalSetFormulaCertificate.dfn X C ∧ !kpair.dfn n p ∈ C”

/-- Empty free-name and bound contexts are formula-named sets, not new
constant symbols of the pure membership language. -/
def IsInternalSetSentence.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  ∃ e, !isEmpty e ∧ !IsInternalSetFormula.dfn e e p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance internalSetFormulaRelClause.defined :
    ℒₛₑₜ-relation₃[V] internalSetFormulaRelClause via internalSetFormulaRelClause.dfn :=
  ⟨fun v ↦ by simp [internalSetFormulaRelClause.dfn, internalSetFormulaRelClause]⟩

instance internalSetFormulaNRelClause.defined :
    ℒₛₑₜ-relation₃[V] internalSetFormulaNRelClause via internalSetFormulaNRelClause.dfn :=
  ⟨fun v ↦ by simp [internalSetFormulaNRelClause.dfn, internalSetFormulaNRelClause]⟩

instance internalSetFormulaCertificateClause.defined :
    ℒₛₑₜ-relation₄[V] internalSetFormulaCertificateClause
      via internalSetFormulaCertificateClause.dfn :=
  ⟨fun v ↦ by simp [internalSetFormulaCertificateClause.dfn,
    internalSetFormulaCertificateClause, internalSetFormulaRelClause,
    internalSetFormulaNRelClause]⟩

instance IsInternalSetFormulaCertificate.defined :
    ℒₛₑₜ-relation[V] IsInternalSetFormulaCertificate via IsInternalSetFormulaCertificate.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetFormulaCertificate.dfn, IsInternalSetFormulaCertificate]⟩


/-- Internal Foundation proves this fixed certificate formula equivalent
to the earlier native rank-recursive grammar, including nonstandard codes. -/
instance IsInternalSetFormula.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetFormula via IsInternalSetFormula.dfn :=
  ⟨fun v ↦ by
    simpa [IsInternalSetFormula.dfn] using
      (isInternalSetFormula_iff_certificate (X := v 0) (n := v 1) (p := v 2)).symm⟩

instance IsInternalSetSentence.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetSentence via IsInternalSetSentence.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetSentence.dfn, IsInternalSetSentence, zero_def]⟩
end
end FFL.FirstOrder.SetTheory

/-! ### TransitiveSetPrimitiveEvaluation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {U : Set V}

/-- The actual doubleton graph is absolute on a transitive induced class,
without assuming that the class is a model of set theory. -/
theorem eval_doubleton_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 3 → U) :
    U ⊧/e doubleton.dfn ↔ (e 0).val = doubleton (e 1).val (e 2).val := by
  have hEval : U ⊧/e doubleton.dfn ↔
      ∀ z : U, z ∈ e 0 ↔ z = e 1 ∨ z = e 2 := by simp [doubleton.dfn]
  rw [hEval]
  constructor
  · intro h
    apply transitiveSubtype_val_eq_of_mem_iff hU
    · intro z hz
      rcases mem_doubleton_iff.mp hz with rfl | rfl
      · exact (e 1).property
      · exact (e 2).property
    · intro z
      simpa only [mem_doubleton_iff, Subtype.ext_iff] using h z
  · intro h z
    change z.val ∈ (e 0).val ↔ _
    rw [h]
    simp only [mem_doubleton_iff, Subtype.ext_iff]

theorem eval_singleton_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 2 → U) :
    U ⊧/e singleton.dfn ↔ (e 0).val = ({(e 1).val} : V) := by
  simp [singleton.dfn, eval_doubleton_subtype_iff hU, singleton_def]

/-- The existing unbounded successor graph is absolute by transitivity,
not by incorrectly declaring its literal syntax membership-bounded. -/
theorem eval_isSucc_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 2 → U) :
    U ⊧/e isSucc ↔ (e 0).val = succ (e 1).val := by
  have hEval : U ⊧/e isSucc ↔ ∀ z : U, z ∈ e 0 ↔ z = e 1 ∨ z ∈ e 1 := by
    simp [isSucc]
  rw [hEval]
  constructor
  · intro h
    apply transitiveSubtype_val_eq_of_mem_iff hU
    · intro z hz
      rcases mem_succ_iff.mp hz with rfl | hz
      · exact (e 1).property
      · exact hU _ (e 1).property z hz
    · intro z
      rw [mem_succ_iff]
      simpa only [Subtype.ext_iff, submodel_mem_iff] using h z
  · intro h z
    change z.val ∈ (e 0).val ↔ _
    rw [h]
    simp only [mem_succ_iff, Subtype.ext_iff, submodel_mem_iff]

/-- The literal ordered-pair graph uses universal graph calls. Closure
under doubletons supplies their witnesses, preventing vacuous truth in
a transitive class that lacks those intermediate sets. -/
theorem eval_kpair_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPair : ∀ a b : U, doubleton a.val b.val ∈ U) (e : Fin 3 → U) :
    U ⊧/e kpair.dfn ↔ (e 0).val = ⟨(e 1).val, (e 2).val⟩ₖ := by
  have hEval : U ⊧/e kpair.dfn ↔
      ∀ s : U, s.val = ({(e 1).val} : V) →
        ∀ t : U, t.val = doubleton (e 1).val (e 2).val →
          (e 0).val = doubleton s.val t.val := by
    simp [kpair.dfn, eval_singleton_subtype_iff hU, eval_doubleton_subtype_iff hU]
  rw [hEval]
  constructor
  · intro h
    let s : U := ⟨doubleton (e 1).val (e 1).val, hPair (e 1) (e 1)⟩
    let t : U := ⟨doubleton (e 1).val (e 2).val, hPair (e 1) (e 2)⟩
    simpa [s, t, kpair, ← pair_eq_doubleton] using h s rfl t rfl
  · intro h s hs t ht
    rw [hs, ht]
    simpa [kpair, ← pair_eq_doubleton] using h


local instance primitiveCarrierStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  ⟨fun y x ↦ x.val ∈ y.val⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- Relativized evaluation of any fixed closed formula can use the
induced carrier without postulating a model structure on that carrier. -/
theorem evalInSet_closed_subtype_iff {n : ℕ} (A : V)
    (φ : Semisentence ℒₛₑₜ n) (e : Fin n → V) (he : ∀ i, e i ∈ A) :
    evalInSet A e Empty.elim φ ↔
      {x : V // x ∈ A} ⊧/(fun i ↦ ⟨e i, he i⟩) φ := by
  have h := evalInSet_iff_subtype A φ (fun i ↦ ⟨e i, he i⟩) Empty.elim
  have hFree : (Subtype.val ∘ (Empty.elim : Empty → {x : V // x ∈ A})) =
      (Empty.elim : Empty → V) := Subsingleton.elim _ _
  have hVec : (Subtype.val ∘ fun i : Fin n ↦ (⟨e i, he i⟩ : {x : V // x ∈ A})) = e := rfl
  rw [hVec, hFree] at h
  exact h.symm


/-- The quoted empty predicate has its actual ambient meaning in a
transitive carrier. This does not claim that its literal syntax is Δ₀. -/
theorem internalSetEval_quote_isEmpty {A : V} (hA : IsTransitive A)
    (e : Fin 1 → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteSetSemisentence isEmpty) ↔ e 0 = ∅ := by
  simp only [SetSyntaxQuotation.quoteSetSemisentence]
  rw [internalSetEval_quoteFormula_iff (X := (∅ : V)) Empty.elim
    (fun x ↦ Empty.elim x) A (∅ : V) Empty.elim (fun x ↦ Empty.elim x) isEmpty e he,
    evalInSet_closed_subtype_iff A isEmpty e he]
  change (∀ y : {x : V // x ∈ A}, y.val ∉ e 0) ↔ e 0 = ∅
  rw [← isEmpty_iff_eq_empty]
  constructor
  · intro h y hy
    exact h ⟨y, hA.transitive (e 0) (he 0) y hy⟩ hy
  · intro h y
    exact h y.val

theorem internalSetEval_quote_isSucc {A : V} (hA : IsTransitive A)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteSetSemisentence isSucc) ↔ e 0 = succ (e 1) := by
  simp only [SetSyntaxQuotation.quoteSetSemisentence]
  rw [internalSetEval_quoteFormula_iff (X := (∅ : V)) Empty.elim
    (fun x ↦ Empty.elim x) A (∅ : V) Empty.elim (fun x ↦ Empty.elim x) isSucc e he,
    evalInSet_closed_subtype_iff A isSucc e he]
  exact eval_isSucc_subtype_iff (U := {x : V | x ∈ A})
    (fun a ha b hb ↦ hA.transitive a ha b hb) _

theorem internalSetEval_quote_doubleton {A : V} (hA : IsTransitive A)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteSetSemisentence doubleton.dfn) ↔
        e 0 = doubleton (e 1) (e 2) := by
  simp only [SetSyntaxQuotation.quoteSetSemisentence]
  rw [internalSetEval_quoteFormula_iff (X := (∅ : V)) Empty.elim
    (fun x ↦ Empty.elim x) A (∅ : V) Empty.elim (fun x ↦ Empty.elim x) doubleton.dfn e he,
    evalInSet_closed_subtype_iff A doubleton.dfn e he]
  exact eval_doubleton_subtype_iff (U := {x : V | x ∈ A})
    (fun a ha b hb ↦ hA.transitive a ha b hb) _

theorem internalSetEval_quote_singleton {A : V} (hA : IsTransitive A)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteSetSemisentence singleton.dfn) ↔
        e 0 = ({e 1} : V) := by
  simp only [SetSyntaxQuotation.quoteSetSemisentence]
  rw [internalSetEval_quoteFormula_iff (X := (∅ : V)) Empty.elim
    (fun x ↦ Empty.elim x) A (∅ : V) Empty.elim (fun x ↦ Empty.elim x) singleton.dfn e he,
    evalInSet_closed_subtype_iff A singleton.dfn e he]
  exact eval_singleton_subtype_iff (U := {x : V | x ∈ A})
    (fun a ha b hb ↦ hA.transitive a ha b hb) _

/-- Intermediate graph witnesses really belong to the carrier under the
explicit doubleton-closure premise. No ZF axioms are imposed on A itself. -/
theorem internalSetEval_quote_kpair {A : V} (hA : IsTransitive A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteSetSemisentence kpair.dfn) ↔
        e 0 = ⟨e 1, e 2⟩ₖ := by
  simp only [SetSyntaxQuotation.quoteSetSemisentence]
  rw [internalSetEval_quoteFormula_iff (X := (∅ : V)) Empty.elim
    (fun x ↦ Empty.elim x) A (∅ : V) Empty.elim (fun x ↦ Empty.elim x) kpair.dfn e he,
    evalInSet_closed_subtype_iff A kpair.dfn e he]
  exact eval_kpair_subtype_iff (U := {x : V | x ∈ A})
    (fun a ha b hb ↦ hA.transitive a ha b hb)
    (fun x y ↦ hPair x.val x.property y.val y.property) _
end
end FFL.FirstOrder.SetTheory
