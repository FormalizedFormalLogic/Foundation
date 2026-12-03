module

public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Substitution
public import Foundation.FirstOrder.SetTheory.Provability.SyntacticOps
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Foundation.FirstOrder.SetTheory.Provability.TaitEquality
public import Foundation.FirstOrder.Syntax.Classical.BinderGraphEvaluation

/-!
# Internal Bounded Formulas, Carrier Translation, and Term Maps

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetBoundedFormula -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A bounded quantifier checks a genuine term in the old context and
consults the lower-rank history at the body in the successor context. -/
def internalBoundedFormulaBallClause (X n code H : V) : Prop :=
  ∃ t p, code = internalSetMembershipBall t p ∧
    IsInternalSetTerm X n t ∧ succ n ∈ H ‘ p

def internalBoundedFormulaBexClause (X n code H : V) : Prop :=
  ∃ t p, code = internalSetMembershipBex t p ∧
    IsInternalSetTerm X n t ∧ succ n ∈ H ‘ p

instance internalBoundedFormulaBallClause.definable :
    ℒₛₑₜ-relation₄[V] internalBoundedFormulaBallClause := by
  unfold internalBoundedFormulaBallClause
  zdef

instance internalBoundedFormulaBexClause.definable :
    ℒₛₑₜ-relation₄[V] internalBoundedFormulaBexClause := by
  unfold internalBoundedFormulaBexClause
  zdef

def internalBoundedFormulaStepBody (X n code H : V) : Prop :=
  internalSetFormulaRelClause X n code ∨ internalSetFormulaNRelClause X n code ∨
  code = internalSetVerum ∨ code = internalSetFalsum ∨
  internalSetFormulaAndClause n code H ∨ internalSetFormulaOrClause n code H ∨
  internalBoundedFormulaBallClause X n code H ∨
  internalBoundedFormulaBexClause X n code H

instance internalBoundedFormulaStepBody.definable :
    ℒₛₑₜ-relation₄[V] internalBoundedFormulaStepBody := by
  unfold internalBoundedFormulaStepBody
  zdef

/-- Context-table step for the native membership-bounded fragment.
There are no unrestricted quantifier clauses. -/
noncomputable def internalBoundedFormulaStep (X code H : V) : V :=
  {n ∈ (ω : V) ; internalBoundedFormulaStepBody X n code H}

instance internalBoundedFormulaStep.definable :
    ℒₛₑₜ-function₃[V] internalBoundedFormulaStep := by
  have hd : ℒₛₑₜ-relation₄[V] (fun Y X code H ↦
      ∀ n, n ∈ Y ↔ n ∈ (ω : V) ∧ internalBoundedFormulaStepBody X n code H) := by
    zdef
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, internalBoundedFormulaStep, mem_sep_iff]
  rfl

theorem internalBoundedFormulaStep_partial_definable (X : V) :
    ℒₛₑₜ-function₂[V] (internalBoundedFormulaStep X) :=
  Language.DefinableFunction₃.comp
    (Language.DefinableFunction.const X)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)

/-- Native rank recursion, with native context lengths as values.
This definition does not recurse on external quotations. -/
noncomputable def internalBoundedFormulaContexts (X code : V) : V :=
  rankRecursion (internalBoundedFormulaStep X)
    (internalBoundedFormulaStep_partial_definable X) code

instance internalBoundedFormulaContexts.definable :
    ℒₛₑₜ-function₂[V] internalBoundedFormulaContexts :=
  rankRecursion_parameter_definable internalBoundedFormulaStep
    internalBoundedFormulaStep.definable

/-- The genuinely internal syntactic Delta-zero fragment of the existing
pure set-language codes. All native finite contexts and depths are included. -/
def IsInternalBoundedFormula (X n code : V) : Prop :=
  n ∈ internalBoundedFormulaContexts X code

instance IsInternalBoundedFormula.definable :
    ℒₛₑₜ-relation₃[V] IsInternalBoundedFormula := by
  unfold IsInternalBoundedFormula
  zdef

noncomputable def internalBoundedFormulaHistory (X code : V) : V :=
  classFunctionRestriction (internalBoundedFormulaContexts X) (by zdef)
    (cumulativeHierarchy (rank code))

theorem internalBoundedFormulaContexts_eq (X code : V) :
    internalBoundedFormulaContexts X code =
      internalBoundedFormulaStep X code (internalBoundedFormulaHistory X code) :=
  rankRecursion_eq (internalBoundedFormulaStep X) (by zdef) code

theorem internalBoundedFormulaHistory_value {X child code : V}
    (h : rank child ∈ rank code) :
    (internalBoundedFormulaHistory X code) ‘ child =
      internalBoundedFormulaContexts X child :=
  rankRecursion_history_value (internalBoundedFormulaStep X) (by zdef) h

theorem internalBoundedFormulaContexts_subset_omega (X code : V) :
    internalBoundedFormulaContexts X code ⊆ (ω : V) := by
  rw [internalBoundedFormulaContexts_eq]
  intro n hn
  exact (mem_sep_iff.mp hn).1

theorem IsInternalBoundedFormula.context_mem_omega {X n code : V}
    (h : IsInternalBoundedFormula X n code) : n ∈ (ω : V) :=
  internalBoundedFormulaContexts_subset_omega X code n h

theorem rank_lt_internalSetMembershipBall_body (t p : V) :
    rank p ∈ rank (internalSetMembershipBall t p) :=
  (rank_isOrdinal (internalSetMembershipBall t p)).transitive _
    (rank_lt_internalSetAll _) _ (rank_lt_internalSetOr_right _ p)

theorem rank_lt_internalSetMembershipBex_body (t p : V) :
    rank p ∈ rank (internalSetMembershipBex t p) :=
  (rank_isOrdinal (internalSetMembershipBex t p)).transitive _
    (rank_lt_internalSetExs _) _ (rank_lt_internalSetAnd_right _ p)

/-- Exact native constructor decomposition. In particular an unrestricted
quantifier is admitted only when it has a valid membership guard. -/
theorem IsInternalBoundedFormula.cases {X n p : V}
    (hp : IsInternalBoundedFormula X n p) :
    (∃ r t u, p = internalSetRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    (∃ r t u, p = internalSetNRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    p = internalSetVerum ∨ p = internalSetFalsum ∨
    (∃ a b, p = internalSetAnd a b ∧
      IsInternalBoundedFormula X n a ∧ IsInternalBoundedFormula X n b) ∨
    (∃ a b, p = internalSetOr a b ∧
      IsInternalBoundedFormula X n a ∧ IsInternalBoundedFormula X n b) ∨
    (∃ t a, p = internalSetMembershipBall t a ∧
      IsInternalSetTerm X n t ∧ IsInternalBoundedFormula X (succ n) a) ∨
    (∃ t a, p = internalSetMembershipBex t a ∧
      IsInternalSetTerm X n t ∧ IsInternalBoundedFormula X (succ n) a) := by
  have hStep : n ∈ internalBoundedFormulaStep X p
      (internalBoundedFormulaHistory X p) :=
    (internalBoundedFormulaContexts_eq X p) ▸ hp
  have hBody := (mem_sep_iff.mp hStep).2
  unfold internalBoundedFormulaStepBody internalSetFormulaRelClause
    internalSetFormulaNRelClause internalSetFormulaAndClause internalSetFormulaOrClause
    internalBoundedFormulaBallClause internalBoundedFormulaBexClause at hBody
  rcases hBody with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain ⟨a, b, rfl, ha, hb⟩ := h
    rw [internalBoundedFormulaHistory_value (rank_lt_internalSetAnd_left a b)] at ha
    rw [internalBoundedFormulaHistory_value (rank_lt_internalSetAnd_right a b)] at hb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, rfl, ha, hb⟩))))
  · obtain ⟨a, b, rfl, ha, hb⟩ := h
    rw [internalBoundedFormulaHistory_value (rank_lt_internalSetOr_left a b)] at ha
    rw [internalBoundedFormulaHistory_value (rank_lt_internalSetOr_right a b)] at hb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, rfl, ha, hb⟩)))))
  · obtain ⟨t, a, rfl, ht, ha⟩ := h
    rw [internalBoundedFormulaHistory_value (rank_lt_internalSetMembershipBall_body t a)] at ha
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨t, a, rfl, ht, ha⟩))))))
  · obtain ⟨t, a, rfl, ht, ha⟩ := h
    rw [internalBoundedFormulaHistory_value (rank_lt_internalSetMembershipBex_body t a)] at ha
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨t, a, rfl, ht, ha⟩))))))

private theorem bounded_of_step {X n p : V} (hn : n ∈ (ω : V))
    (h : internalBoundedFormulaStepBody X n p (internalBoundedFormulaHistory X p)) :
    IsInternalBoundedFormula X n p := by
  unfold IsInternalBoundedFormula
  rw [internalBoundedFormulaContexts_eq]
  exact mem_sep_iff.mpr ⟨hn, h⟩

theorem IsInternalBoundedFormula.rel {X n r t u : V}
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm X n t)
    (hu : IsInternalSetTerm X n u) :
    IsInternalBoundedFormula X n (internalSetRel r t u) :=
  bounded_of_step ht.1 (Or.inl ⟨r, t, u, rfl, hr, ht, hu⟩)

theorem IsInternalBoundedFormula.nrel {X n r t u : V}
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm X n t)
    (hu : IsInternalSetTerm X n u) :
    IsInternalBoundedFormula X n (internalSetNRel r t u) :=
  bounded_of_step ht.1 (Or.inr (Or.inl ⟨r, t, u, rfl, hr, ht, hu⟩))

theorem IsInternalBoundedFormula.verum {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalBoundedFormula X n internalSetVerum :=
  bounded_of_step hn (Or.inr (Or.inr (Or.inl rfl)))

theorem IsInternalBoundedFormula.falsum {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalBoundedFormula X n internalSetFalsum :=
  bounded_of_step hn (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

theorem IsInternalBoundedFormula.and {X n p q : V}
    (hp : IsInternalBoundedFormula X n p) (hq : IsInternalBoundedFormula X n q) :
    IsInternalBoundedFormula X n (internalSetAnd p q) := by
  apply bounded_of_step hp.context_mem_omega
  apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
  refine ⟨p, q, rfl, ?_, ?_⟩
  · rw [internalBoundedFormulaHistory_value (rank_lt_internalSetAnd_left p q)]
    exact hp
  · rw [internalBoundedFormulaHistory_value (rank_lt_internalSetAnd_right p q)]
    exact hq

theorem IsInternalBoundedFormula.or {X n p q : V}
    (hp : IsInternalBoundedFormula X n p) (hq : IsInternalBoundedFormula X n q) :
    IsInternalBoundedFormula X n (internalSetOr p q) := by
  apply bounded_of_step hp.context_mem_omega
  apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
  refine ⟨p, q, rfl, ?_, ?_⟩
  · rw [internalBoundedFormulaHistory_value (rank_lt_internalSetOr_left p q)]
    exact hp
  · rw [internalBoundedFormulaHistory_value (rank_lt_internalSetOr_right p q)]
    exact hq

theorem IsInternalBoundedFormula.ball {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalSetMembershipBall t p) := by
  apply bounded_of_step ht.1
  apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
  refine ⟨t, p, rfl, ht, ?_⟩
  rw [internalBoundedFormulaHistory_value (rank_lt_internalSetMembershipBall_body t p)]
  exact hp

theorem IsInternalBoundedFormula.bex {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalSetMembershipBex t p) := by
  apply bounded_of_step ht.1
  apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
  refine ⟨t, p, rfl, ht, ?_⟩
  rw [internalBoundedFormulaHistory_value (rank_lt_internalSetMembershipBex_body t p)]
  exact hp


@[simp] theorem isInternalBoundedFormula_rel_iff {X n r t u : V} :
    IsInternalBoundedFormula X n (internalSetRel r t u) ↔
      n ∈ (ω : V) ∧ r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
  constructor
  · intro hp
    have h := hp.cases
    have hh : r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
      simpa [internalSetRel, internalSetNRel, internalSetVerum, internalSetFalsum,
      internalSetAnd, internalSetOr, internalSetAll, internalSetExs,
      internalSetMembershipBall, internalSetMembershipBex, kpair_iff] using h
    exact ⟨hp.context_mem_omega, hh⟩
  · rintro ⟨_, hr, ht, hu⟩
    exact IsInternalBoundedFormula.rel hr ht hu

@[simp] theorem isInternalBoundedFormula_nrel_iff {X n r t u : V} :
    IsInternalBoundedFormula X n (internalSetNRel r t u) ↔
      n ∈ (ω : V) ∧ r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
  constructor
  · intro hp
    have h := hp.cases
    have hh : r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
      simpa [internalSetRel, internalSetNRel, internalSetVerum, internalSetFalsum,
      internalSetAnd, internalSetOr, internalSetAll, internalSetExs,
      internalSetMembershipBall, internalSetMembershipBex, kpair_iff] using h
    exact ⟨hp.context_mem_omega, hh⟩
  · rintro ⟨_, hr, ht, hu⟩
    exact IsInternalBoundedFormula.nrel hr ht hu

@[simp] theorem isInternalBoundedFormula_verum_iff {X n : V} :
    IsInternalBoundedFormula X n internalSetVerum ↔ n ∈ (ω : V) :=
  ⟨IsInternalBoundedFormula.context_mem_omega, IsInternalBoundedFormula.verum⟩

@[simp] theorem isInternalBoundedFormula_falsum_iff {X n : V} :
    IsInternalBoundedFormula X n internalSetFalsum ↔ n ∈ (ω : V) :=
  ⟨IsInternalBoundedFormula.context_mem_omega, IsInternalBoundedFormula.falsum⟩

@[simp] theorem isInternalBoundedFormula_and_iff {X n p q : V} :
    IsInternalBoundedFormula X n (internalSetAnd p q) ↔
      IsInternalBoundedFormula X n p ∧ IsInternalBoundedFormula X n q := by
  constructor
  · intro hp
    have h := hp.cases
    simpa [internalSetRel, internalSetNRel, internalSetVerum, internalSetFalsum,
      internalSetAnd, internalSetOr, internalSetAll, internalSetExs,
      internalSetMembershipBall, internalSetMembershipBex, kpair_iff] using h
  · rintro ⟨hp, hq⟩
    exact hp.and hq

@[simp] theorem isInternalBoundedFormula_or_iff {X n p q : V} :
    IsInternalBoundedFormula X n (internalSetOr p q) ↔
      IsInternalBoundedFormula X n p ∧ IsInternalBoundedFormula X n q := by
  constructor
  · intro hp
    have h := hp.cases
    simpa [internalSetRel, internalSetNRel, internalSetVerum, internalSetFalsum,
      internalSetAnd, internalSetOr, internalSetAll, internalSetExs,
      internalSetMembershipBall, internalSetMembershipBex, kpair_iff] using h
  · rintro ⟨hp, hq⟩
    exact hp.or hq

/-- The bound must be a term of the source context. No condition on
the behavior of total term shifting on malformed objects is assumed. -/
@[simp] theorem isInternalBoundedFormula_ball_iff {X n t p : V}
    (ht : IsInternalSetTerm X n t) :
    IsInternalBoundedFormula X n (internalSetMembershipBall t p) ↔
      IsInternalBoundedFormula X (succ n) p := by
  constructor
  · intro hp
    have h := hp.cases
    have hh : ∃ u, internalSetTermShift t = internalSetTermShift u ∧
        IsInternalSetTerm X n u ∧ IsInternalBoundedFormula X (succ n) p := by
      simpa [internalSetRel, internalSetNRel, internalSetVerum, internalSetFalsum,
      internalSetAnd, internalSetOr, internalSetAll, internalSetExs,
      internalSetMembershipBall, internalSetMembershipBex, kpair_iff] using h
    exact hh.choose_spec.2.2
  · exact IsInternalBoundedFormula.ball ht

/-- The bound must be a term of the source context. No condition on
the behavior of total term shifting on malformed objects is assumed. -/
@[simp] theorem isInternalBoundedFormula_bex_iff {X n t p : V}
    (ht : IsInternalSetTerm X n t) :
    IsInternalBoundedFormula X n (internalSetMembershipBex t p) ↔
      IsInternalBoundedFormula X (succ n) p := by
  constructor
  · intro hp
    have h := hp.cases
    have hh : ∃ u, internalSetTermShift t = internalSetTermShift u ∧
        IsInternalSetTerm X n u ∧ IsInternalBoundedFormula X (succ n) p := by
      simpa [internalSetRel, internalSetNRel, internalSetVerum, internalSetFalsum,
      internalSetAnd, internalSetOr, internalSetAll, internalSetExs,
      internalSetMembershipBall, internalSetMembershipBex, kpair_iff] using h
    exact hh.choose_spec.2.2
  · exact IsInternalBoundedFormula.bex ht

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetEvaluationDefinitions -/

namespace FFL.FirstOrder.SetTheory
section

def InternalSetAtomicTruth.dfn : Semisentence ℒₛₑₜ 5 := f“E v r t u.
  ((!isEmpty r) ∧ !internalSetTermValue.dfn E v t = !internalSetTermValue.dfn E v u) ∨
  (!((SetCodeExpr.nat 1).name) r ∧ !internalSetTermValue.dfn E v t ∈
    !internalSetTermValue.dfn E v u)”

/-- The uniform satisfaction recursion uses no predicate for truth in a
proper class: both the carrier A and the parameter graph E are sets. -/
def InternalSetTruthClause.dfn : Semisentence ℒₛₑₜ 5 := f“A E p h v.
  (∃ r t u, !internalSetRel.dfn p r t u ∧ !InternalSetAtomicTruth.dfn E v r t u) ∨
  (∃ r t u, !internalSetNRel.dfn p r t u ∧ ¬ !InternalSetAtomicTruth.dfn E v r t u) ∨
  !internalSetVerum.dfn p ∨
  (∃ a b, !internalSetAnd.dfn p a b ∧ v ∈ !value.dfn h a ∧ v ∈ !value.dfn h b) ∨
  (∃ a b, !internalSetOr.dfn p a b ∧ (v ∈ !value.dfn h a ∨ v ∈ !value.dfn h b)) ∨
  (∃ a, !internalSetAll.dfn p a ∧
    ∀ x ∈ A, !assignmentPrepend.dfn A (!domain.dfn v) x v ∈ !value.dfn h a) ∨
  (∃ a, !internalSetExs.dfn p a ∧
    ∃ x ∈ A, !assignmentPrepend.dfn A (!domain.dfn v) x v ∈ !value.dfn h a)”

def internalSetTruthStep.dfn : Semisentence ℒₛₑₜ 4 := f“Y q p h.
  ∃ A X E, A = !kpair.π₁.dfn q ∧ X = !kpair.π₁.dfn (!kpair.π₂.dfn q) ∧
    E = !kpair.π₂.dfn (!kpair.π₂.dfn q) ∧
    ∀ v, v ∈ Y ↔ ((∃ n ∈ !isω, v ∈ !function.dfn A n) ∧
      !IsInternalSetFormula.dfn X (!domain.dfn v) p ∧ !InternalSetTruthClause.dfn A E p h v)”

def internalSetTruthAssignments.dfn : Semisentence ℒₛₑₜ 5 := f“Y A X E p.
  !(rankRecursion.parameterDfn internalSetTruthStep.dfn) Y (!kpair.dfn A (!kpair.dfn X E)) p”

def InternalSetEval.dfn : Semisentence ℒₛₑₜ 5 := f“A X E v p.
  v ∈ !internalSetTruthAssignments.dfn A X E p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance InternalSetAtomicTruth.defined :
    Defined (fun e : Fin 5 → V ↦ InternalSetAtomicTruth (e 0) (e 1) (e 2) (e 3) (e 4))
      InternalSetAtomicTruth.dfn :=
  ⟨fun e ↦ by simp [InternalSetAtomicTruth.dfn, InternalSetAtomicTruth, zero_def]⟩

instance InternalSetTruthClause.defined :
    Defined (fun e : Fin 5 → V ↦ InternalSetTruthClause (e 0) (e 1) (e 2) (e 3) (e 4))
      InternalSetTruthClause.dfn := by
  refine ⟨fun e ↦ ?_⟩
  have hAtom (u : Fin 8 → V) :
      V ⊧/u (InternalSetAtomicTruth.dfn.nestFormulae
        ![“#0 = #5”, “#0 = #8”, “#0 = #3”, “#0 = #2”, “#0 = #1”]) ↔
      InternalSetAtomicTruth (u 4) (u 7) (u 2) (u 1) (u 0) := by
    rw [Semiformula.eval_nestFormulae_of_eq ![u 4, u 7, u 2, u 1,
      u 0] (by simp [Fin.forall_fin_succ])]
    simp
  simp [InternalSetTruthClause.dfn, InternalSetTruthClause, assignmentPrependAtDomain, hAtom]

instance internalSetTruthStep.defined :
    ℒₛₑₜ-function₃[V] internalSetTruthStep via internalSetTruthStep.dfn := by
  refine ⟨fun e ↦ ?_⟩
  have hClause (u : Fin 8 → V) :
      V ⊧/u (InternalSetTruthClause.dfn.nestFormulae
        ![“#0 = #4”, “#0 = #2”, “#0 = #7”, “#0 = #8”, “#0 = #1”]) ↔
      InternalSetTruthClause (u 3) (u 1) (u 6) (u 7) (u 0) := by
    rw [Semiformula.eval_nestFormulae_of_eq ![u 3, u 1, u 6, u 7,
      u 0] (by simp [Fin.forall_fin_succ])]
    simp
  simp [internalSetTruthStep.dfn, hClause]
  simp only [internalSetTruthStep, mem_ext_iff, mem_sep_iff,
    mem_internalFiniteAssignments_iff_exists, IsInternalAssignment]

instance internalSetTruthAssignments.defined :
    ℒₛₑₜ-function₄[V] internalSetTruthAssignments via internalSetTruthAssignments.dfn := by
  refine ⟨fun e ↦ ?_⟩
  simp [internalSetTruthAssignments.dfn, internalSetTruthAssignments]

instance InternalSetEval.defined :
    Defined (fun e : Fin 5 → V ↦ InternalSetEval (e 0) (e 1) (e 2) (e 3) (e 4))
      InternalSetEval.dfn :=
  ⟨fun e ↦ by simp [InternalSetEval.dfn, InternalSetEval]⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedFormulaInduction -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native structural induction for membership-bounded codes.
The property is first-order definable, and the recursion is internal rank
induction rather than external induction on a standard syntax tree. -/
theorem IsInternalBoundedFormula.induction {X : V} (P : V → V → Prop)
    (hP : ℒₛₑₜ-relation[V] P)
    (hRel : ∀ n r t u, n ∈ (ω : V) → r ∈ (2 : V) →
      IsInternalSetTerm X n t → IsInternalSetTerm X n u →
      P n (internalSetRel r t u))
    (hNRel : ∀ n r t u, n ∈ (ω : V) → r ∈ (2 : V) →
      IsInternalSetTerm X n t → IsInternalSetTerm X n u →
      P n (internalSetNRel r t u))
    (hVerum : ∀ n, n ∈ (ω : V) → P n internalSetVerum)
    (hFalsum : ∀ n, n ∈ (ω : V) → P n internalSetFalsum)
    (hAnd : ∀ n p q, IsInternalBoundedFormula X n p →
      IsInternalBoundedFormula X n q →
      P n p → P n q → P n (internalSetAnd p q))
    (hOr : ∀ n p q, IsInternalBoundedFormula X n p →
      IsInternalBoundedFormula X n q →
      P n p → P n q → P n (internalSetOr p q))
    (hBall : ∀ n t p, IsInternalSetTerm X n t →
      IsInternalBoundedFormula X (succ n) p →
      P (succ n) p → P n (internalSetMembershipBall t p))
    (hBex : ∀ n t p, IsInternalSetTerm X n t →
      IsInternalBoundedFormula X (succ n) p →
      P (succ n) p → P n (internalSetMembershipBex t p))
    {n p : V} (hp : IsInternalBoundedFormula X n p) : P n p := by
  let := hP
  have hAllCodes : ∀ p : V, True → ∀ n, IsInternalBoundedFormula X n p → P n p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable
      rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ ∀ n, IsInternalBoundedFormula X n p → P n p) (by zdef)
    intro p _ ih n hp
    have hn := hp.context_mem_omega
    rcases hp.cases with h | h | h | h | h | h | h | h
    · obtain ⟨r, t, u, rfl, hr, ht, hu⟩ := h
      exact hRel n r t u hn hr ht hu
    · obtain ⟨r, t, u, rfl, hr, ht, hu⟩ := h
      exact hNRel n r t u hn hr ht hu
    · subst p
      exact hVerum n hn
    · subst p
      exact hFalsum n hn
    · obtain ⟨a, b, rfl, ha, hb⟩ := h
      exact hAnd n a b ha hb
        (ih a trivial (rank_lt_internalSetAnd_left a b) n ha)
        (ih b trivial (rank_lt_internalSetAnd_right a b) n hb)
    · obtain ⟨a, b, rfl, ha, hb⟩ := h
      exact hOr n a b ha hb
        (ih a trivial (rank_lt_internalSetOr_left a b) n ha)
        (ih b trivial (rank_lt_internalSetOr_right a b) n hb)
    · obtain ⟨t, a, rfl, ht, ha⟩ := h
      exact hBall n t a ht ha
        (ih a trivial (rank_lt_internalSetMembershipBall_body t a) (succ n) ha)
    · obtain ⟨t, a, rfl, ht, ha⟩ := h
      exact hBex n t a ht ha
        (ih a trivial (rank_lt_internalSetMembershipBex_body t a) (succ n) ha)
  exact hAllCodes p trivial n hp

/-- Every native bounded code is a formula of the original native grammar. -/
theorem IsInternalBoundedFormula.formula {X n p : V}
    (hp : IsInternalBoundedFormula X n p) : IsInternalSetFormula X n p := by
  apply hp.induction (fun n p ↦ IsInternalSetFormula X n p) (by zdef)
  · intro n r t u hn hr ht hu
    exact isInternalSetFormula_rel_iff.mpr ⟨hn, hr, ht, hu⟩
  · intro n r t u hn hr ht hu
    exact isInternalSetFormula_nrel_iff.mpr ⟨hn, hr, ht, hu⟩
  · intro n hn
    exact isInternalSetFormula_verum_iff.mpr hn
  · intro n hn
    exact isInternalSetFormula_falsum_iff.mpr hn
  · intro n p q _ _ ihp ihq
    exact isInternalSetFormula_and_iff.mpr ⟨ihp, ihq⟩
  · intro n p q _ _ ihp ihq
    exact isInternalSetFormula_or_iff.mpr ⟨ihp, ihq⟩
  · intro n t p ht _ ih
    exact internalSetMembershipBall_source_formula ht ih
  · intro n t p ht _ ih
    exact internalSetMembershipBex_source_formula ht ih

/-- Closure under native NNF negation, including bounded-quantifier
duality at internally nonstandard depths. -/
theorem IsInternalBoundedFormula.neg {X n p : V}
    (hp : IsInternalBoundedFormula X n p) :
    IsInternalBoundedFormula X n (internalSetNeg p) := by
  apply hp.induction (fun n p ↦ IsInternalBoundedFormula X n (internalSetNeg p))
    (by zdef)
  · intro n r t u _ hr ht hu
    simpa only [internalSetNeg_rel] using IsInternalBoundedFormula.nrel hr ht hu
  · intro n r t u _ hr ht hu
    simpa only [internalSetNeg_nrel] using IsInternalBoundedFormula.rel hr ht hu
  · intro n hn
    simpa only [internalSetNeg_verum] using (IsInternalBoundedFormula.falsum (X := X) hn)
  · intro n hn
    simpa only [internalSetNeg_falsum] using (IsInternalBoundedFormula.verum (X := X) hn)
  · intro n p q _ _ ihp ihq
    simpa only [internalSetNeg_and] using ihp.or ihq
  · intro n p q _ _ ihp ihq
    simpa only [internalSetNeg_or] using ihp.and ihq
  · intro n t p _ _ ih
    rw [internalSetNeg_membershipBall]
    exact ih.bex ‹IsInternalSetTerm X n t›
  · intro n t p _ _ ih
    rw [internalSetNeg_membershipBex]
    exact ih.ball ‹IsInternalSetTerm X n t›


/-- The external syntactic bounded fragment embeds into the native one.
This is a quotation bridge, not the definition of native boundedness. -/
theorem IsMembershipBounded.quoteFormula {ξ : Type*} {n : ℕ}
    {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsMembershipBounded φ)
    (freeCode : ξ → V) {X : V} (hFree : ∀ x, freeCode x ∈ X) :
    IsInternalBoundedFormula X (n : V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode φ) := by
  induction hφ with
  | verum =>
    rw [quoteSetFormula_verum]
    exact .verum (ofNat_mem_ω _)
  | falsum =>
    rw [quoteSetFormula_falsum]
    exact .falsum (ofNat_mem_ω _)
  | rel r v =>
    cases r <;> rw [quoteSetFormula_rel] <;>
      exact .rel (by simp [SetSyntaxQuotation.setRelCode])
        (IsInternalSetTerm.quoteTerm freeCode hFree (v 0))
        (IsInternalSetTerm.quoteTerm freeCode hFree (v 1))
  | nrel r v =>
    cases r <;> rw [quoteSetFormula_nrel] <;>
      exact .nrel (by simp [SetSyntaxQuotation.setRelCode])
        (IsInternalSetTerm.quoteTerm freeCode hFree (v 0))
        (IsInternalSetTerm.quoteTerm freeCode hFree (v 1))
  | and _ _ ihp ihq =>
    rw [quoteSetFormula_and]
    exact ihp.and ihq
  | or _ _ ihp ihq =>
    rw [quoteSetFormula_or]
    exact ihp.or ihq
  | ball t _ ih =>
    rw [quoteFormula_membershipBall]
    exact .ball (IsInternalSetTerm.quoteTerm freeCode hFree t) ih
  | bex t _ ih =>
    rw [quoteFormula_membershipBex]
    exact .bex (IsInternalSetTerm.quoteTerm freeCode hFree t) ih

theorem isInternalBoundedFormula_quoteSetSemisentence {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ) (X : V) :
    IsInternalBoundedFormula X (n : V) (SetSyntaxQuotation.quoteSetSemisentence φ) :=
  hφ.quoteFormula Empty.elim (by intro x; exact Empty.elim x)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedEvaluation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem IsInternalAssignment.mono_carrier {A M n v : V}
    (hv : IsInternalAssignment A n v) (hAM : A ⊆ M) :
    IsInternalAssignment M n v :=
  ⟨hv.1, mem_function_of_mem_function_of_subset hv.2 hAM⟩

/-- Prepending the same member to the same graph is independent of a
larger carrier once every graph value already belongs to the smaller one. -/
theorem assignmentPrepend_eq_of_subset {A M n v a : V}
    (hv : IsInternalAssignment A n v) (ha : a ∈ A) (hAM : A ⊆ M) :
    assignmentPrepend M n a v = assignmentPrepend A n a v := by
  have hvM := hv.mono_carrier hAM
  apply function_ext (hvM.prepend (hAM _ ha)).2
    ((hv.prepend ha).mono_carrier hAM).2
  intro i hi y _hy hmem
  have hm := (pair_mem_assignmentPrepend.mp hmem).2
  have hyA : y ∈ A := by
    rcases hm with ⟨_, rfl⟩ | ⟨j, hj, _, rfl⟩
    · exact ha
    · exact range_subset_of_mem_function hv.2 _ (value_mem_range hv.2 hj)
  exact pair_mem_assignmentPrepend.mpr ⟨⟨hi, hyA⟩, hm⟩

private theorem bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn, ?_⟩
  let := IsOrdinal.nat hn
  have h0 : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h0

/-- Native membership-bounded universal semantics in an arbitrary set
carrier. The extra carrier condition is explicit: no transitivity is assumed. -/
theorem internalSetEval_membershipBall {A X ε n v t p : V}
    (hv : IsInternalAssignment A n v) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (succ n) p) :
    InternalSetEval A X ε v (internalSetMembershipBall t p) ↔
      ∀ x ∈ A, x ∈ internalSetTermValue ε v t →
        InternalSetEval A X ε (assignmentPrepend A n x v) p := by
  have hz : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := bound_zero hv.1
  have hg : IsInternalSetFormula X (succ n)
      (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift t)) :=
    isInternalSetFormula_nrel_iff.mpr ⟨ω_succ_closed hv.1, by simp, hz, ht.shift⟩
  unfold internalSetMembershipBall
  rw [internalSetEval_all hv (isInternalSetFormula_or_iff.mpr ⟨hg, hp⟩)]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [internalSetEval_or (hv.prepend hx) hg hp,
    internalSetEval_nrel (hv.prepend hx) (by simp) hz ht.shift,
    internalSetAtomicTruth_mem, internalSetTermValue_bvar,
    assignmentPrepend_zero hv hx, internalSetTermValue_shift ht hv hx]
  simp only [← imp_iff_not_or]

/-- Native membership-bounded existential semantics, including an
empty carrier and arbitrary native source contexts and codes. -/
theorem internalSetEval_membershipBex {A X ε n v t p : V}
    (hv : IsInternalAssignment A n v) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (succ n) p) :
    InternalSetEval A X ε v (internalSetMembershipBex t p) ↔
      ∃ x ∈ A, x ∈ internalSetTermValue ε v t ∧
        InternalSetEval A X ε (assignmentPrepend A n x v) p := by
  have hz : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := bound_zero hv.1
  have hg : IsInternalSetFormula X (succ n)
      (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift t)) :=
    isInternalSetFormula_rel_iff.mpr ⟨ω_succ_closed hv.1, by simp, hz, ht.shift⟩
  unfold internalSetMembershipBex
  rw [internalSetEval_exs hv (isInternalSetFormula_and_iff.mpr ⟨hg, hp⟩)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  rw [internalSetEval_and (hv.prepend hx) hg hp,
    internalSetEval_rel (hv.prepend hx) (by simp) hz ht.shift,
    internalSetAtomicTruth_mem, internalSetTermValue_bvar,
    assignmentPrepend_zero hv hx, internalSetTermValue_shift ht hv hx]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedSubstitution -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The literal bounded universal constructor commutes with simultaneous
native substitution at every native binder depth. The body is raw syntax;
only the bound and the current substitution maps require grammar. -/
theorem internalSetSubstAt_membershipBall_typed {X n t Y m b f k : V}
    (ht : IsInternalSetTerm X n t) (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt Y m b f k ∈ (ω : V))
    (hb : internalSetSubstBoundAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n)
    (hf : internalSetSubstFreeAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X) (p : V) :
    internalSetSubstAt Y m b f k (internalSetMembershipBall t p) =
      internalSetMembershipBall
        (internalSetTermSubst (internalSetSubstBoundAt Y m b f k)
          (internalSetSubstFreeAt Y m b f k) t)
        (internalSetSubstAt Y m b f (succ k) p) := by
  unfold internalSetMembershipBall
  rw [internalSetSubstAt_all hk, internalSetSubstAt_or (ω_succ_closed hk),
    internalSetSubstAt_nrel (ω_succ_closed hk)]
  simp only [internalSetSubstBoundAt_succ Y m b f hk,
    internalSetSubstFreeAt_succ Y m b f hk,
    internalSetTermSubst_bvar, internalSetBoundLift_zero ht.1 hm hb,
    internalSetTermSubst_lift_shift ht hm hb hf (subset_refl X)]

/-- The corresponding exact raw identity for bounded existential
quantification, without restricting source/target contexts or free maps. -/
theorem internalSetSubstAt_membershipBex_typed {X n t Y m b f k : V}
    (ht : IsInternalSetTerm X n t) (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt Y m b f k ∈ (ω : V))
    (hb : internalSetSubstBoundAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n)
    (hf : internalSetSubstFreeAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X) (p : V) :
    internalSetSubstAt Y m b f k (internalSetMembershipBex t p) =
      internalSetMembershipBex
        (internalSetTermSubst (internalSetSubstBoundAt Y m b f k)
          (internalSetSubstFreeAt Y m b f k) t)
        (internalSetSubstAt Y m b f (succ k) p) := by
  unfold internalSetMembershipBex
  rw [internalSetSubstAt_exs hk, internalSetSubstAt_and (ω_succ_closed hk),
    internalSetSubstAt_rel (ω_succ_closed hk)]
  simp only [internalSetSubstBoundAt_succ Y m b f hk,
    internalSetSubstFreeAt_succ Y m b f hk,
    internalSetTermSubst_bvar, internalSetBoundLift_zero ht.1 hm hb,
    internalSetTermSubst_lift_shift ht hm hb hf (subset_refl X)]

private instance boundedSubstContextAt_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstContextAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstContextAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private instance boundedSubstBoundAt_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstBoundAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstBoundAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private instance boundedSubstFreeAt_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstFreeAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstFreeAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

/-- Native membership-bounded formulas remain bounded under arbitrary
capture-avoiding term substitution, including internally nonstandard
contexts, bodies, and binder depths. -/
theorem IsInternalBoundedFormula.substAt {X n p Y m b f k : V}
    (hp : IsInternalBoundedFormula X n p) (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt Y m b f k ∈ (ω : V))
    (hb : internalSetSubstBoundAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n)
    (hf : internalSetSubstFreeAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X) :
    IsInternalBoundedFormula Y (internalSetSubstContextAt Y m b f k)
      (internalSetSubstAt Y m b f k p) := by
  have hAll : ∀ k ∈ (ω : V),
      internalSetSubstContextAt Y m b f k ∈ (ω : V) →
      internalSetSubstBoundAt Y m b f k ∈
        internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n →
      internalSetSubstFreeAt Y m b f k ∈
        internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X →
      IsInternalBoundedFormula Y (internalSetSubstContextAt Y m b f k)
        (internalSetSubstAt Y m b f k p) := by
    refine hp.induction
      (fun n p ↦ ∀ k ∈ (ω : V),
        internalSetSubstContextAt Y m b f k ∈ (ω : V) →
        internalSetSubstBoundAt Y m b f k ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n →
        internalSetSubstFreeAt Y m b f k ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X →
        IsInternalBoundedFormula Y (internalSetSubstContextAt Y m b f k)
          (internalSetSubstAt Y m b f k p)) (by zdef)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro n r t u _hn hr ht hu k hk hm hb hf
      rw [internalSetSubstAt_rel hk]
      exact .rel hr (ht.subst hb hf) (hu.subst hb hf)
    · intro n r t u _hn hr ht hu k hk hm hb hf
      rw [internalSetSubstAt_nrel hk]
      exact .nrel hr (ht.subst hb hf) (hu.subst hb hf)
    · intro n _hn k hk hm _hb _hf
      rw [internalSetSubstAt_verum hk]
      exact .verum hm
    · intro n _hn k hk hm _hb _hf
      rw [internalSetSubstAt_falsum hk]
      exact .falsum hm
    · intro n p q _hp _hq ihp ihq k hk hm hb hf
      rw [internalSetSubstAt_and hk]
      exact (ihp k hk hm hb hf).and (ihq k hk hm hb hf)
    · intro n p q _hp _hq ihp ihq k hk hm hb hf
      rw [internalSetSubstAt_or hk]
      exact (ihp k hk hm hb hf).or (ihq k hk hm hb hf)
    · intro n t p ht _hp ih k hk hm hb hf
      rw [internalSetSubstAt_membershipBall_typed ht hk hm hb hf]
      have hChild := ih (succ k) (ω_succ_closed hk)
      rw [internalSetSubstContextAt_succ Y m b f hk,
        internalSetSubstBoundAt_succ Y m b f hk,
        internalSetSubstFreeAt_succ Y m b f hk] at hChild
      exact (hChild (ω_succ_closed hm)
        (internalSetBoundLift_mem_function ht.1 hm hb)
        (internalSetShiftMap_mem_function hf)).ball (ht.subst hb hf)
    · intro n t p ht _hp ih k hk hm hb hf
      rw [internalSetSubstAt_membershipBex_typed ht hk hm hb hf]
      have hChild := ih (succ k) (ω_succ_closed hk)
      rw [internalSetSubstContextAt_succ Y m b f hk,
        internalSetSubstBoundAt_succ Y m b f hk,
        internalSetSubstFreeAt_succ Y m b f hk] at hChild
      exact (hChild (ω_succ_closed hm)
        (internalSetBoundLift_mem_function ht.1 hm hb)
        (internalSetShiftMap_mem_function hf)).bex (ht.subst hb hf)
  exact hAll k hk hm hb hf

/-- The zero-depth simultaneous substitution interface for all native
source/target free contexts and bound arities. -/
theorem IsInternalBoundedFormula.subst {X n p Y m b f : V}
    (hp : IsInternalBoundedFormula X n p) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) (hf : f ∈ internalSetTerms Y m ^ X) :
    IsInternalBoundedFormula Y m (internalSetSubst Y m b f p) := by
  have h := hp.substAt (Y := Y) (m := m) (b := b) (f := f) (k := 0) zero_mem_ω
  simp only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] at h
  exact h hm hb hf

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedStageReflection -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native Δ₀ absoluteness at arbitrary internal parse depth and with native
free and bound assignments. Only the smaller carrier must be transitive. -/
theorem IsInternalBoundedFormula.eval_iff_of_transitive_subset {A B X ε n p v : V}
    (hp : IsInternalBoundedFormula X n p) (hA : IsTransitive A) (hAB : A ⊆ B)
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v p ↔ InternalSetEval B X ε v p := by
  suffices ∀ w : V, IsInternalAssignment A n w →
      (InternalSetEval A X ε w p ↔ InternalSetEval B X ε w p) from this v hv
  refine IsInternalBoundedFormula.induction (fun n p ↦ ∀ w : V, IsInternalAssignment A n w →
    (InternalSetEval A X ε w p ↔ InternalSetEval B X ε w p)) (by
      apply Language.Definable.all
      apply Language.Definable.imp
      · zdef
      apply Language.Definable.biconditional
      · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const A) (.const X) (.const ε)
          (.projection 0) (.projection 2)
      · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const B) (.const X) (.const ε)
          (.projection 0) (.projection 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u _ hr ht hu w hw
    rw [internalSetEval_rel hw hr ht hu, internalSetEval_rel (hw.mono_carrier hAB) hr ht hu]
  · intro n r t u _ hr ht hu w hw
    rw [internalSetEval_nrel hw hr ht hu, internalSetEval_nrel (hw.mono_carrier hAB) hr ht hu]
  · intro _ _ w hw
    exact iff_of_true (internalSetEval_verum hw) (internalSetEval_verum (hw.mono_carrier hAB))
  · simp [internalSetEval_falsum]
  · intro n a b ha hb ih jh w hw
    rw [internalSetEval_and hw ha.formula hb.formula,
      internalSetEval_and (hw.mono_carrier hAB) ha.formula hb.formula, ih w hw, jh w hw]
  · intro n a b ha hb ih jh w hw
    rw [internalSetEval_or hw ha.formula hb.formula,
      internalSetEval_or (hw.mono_carrier hAB) ha.formula hb.formula, ih w hw, jh w hw]
  · intro n t a ht ha ih w hw
    rw [internalSetEval_membershipBall hw ht ha.formula,
      internalSetEval_membershipBall (hw.mono_carrier hAB) ht ha.formula]
    constructor
    · intro h x _ hxt
      have hx := hA.transitive _ (ht.value_mem hε hw) _ hxt
      rw [assignmentPrepend_eq_of_subset hw hx hAB]
      exact (ih _ (hw.prepend hx)).mp (h x hx hxt)
    · intro h x hx hxt
      apply (ih _ (hw.prepend hx)).mpr
      rw [← assignmentPrepend_eq_of_subset hw hx hAB]
      exact h x (hAB x hx) hxt
  · intro n t a ht ha ih w hw
    rw [internalSetEval_membershipBex hw ht ha.formula,
      internalSetEval_membershipBex (hw.mono_carrier hAB) ht ha.formula]
    constructor
    · rintro ⟨x, hx, hxt, h⟩
      refine ⟨x, hAB x hx, hxt, ?_⟩
      rw [assignmentPrepend_eq_of_subset hw hx hAB]
      exact (ih _ (hw.prepend hx)).mp h
    · rintro ⟨x, _, hxt, h⟩
      have hx := hA.transitive _ (ht.value_mem hε hw) _ hxt
      rw [assignmentPrepend_eq_of_subset hw hx hAB] at h
      exact ⟨x, hx, hxt, (ih _ (hw.prepend hx)).mpr h⟩

/-- A single ambient truth predicate for the bounded fragment only. Outside
that fragment its value is not asserted to compute ambient truth. -/
def InternalSetBoundedTruth (X ε v p : V) : Prop :=
  ∃ A : V, IsTransitive A ∧ ε ∈ A ^ X ∧ v ∈ A ^ domain v ∧ InternalSetEval A X ε v p

def InternalSetBoundedTruth.dfn : Semisentence ℒₛₑₜ 4 := f“X E v p.
  ∃ A, !IsTransitive.dfn A ∧ E ∈ !function.dfn A X ∧
    v ∈ !function.dfn A (!domain.dfn v) ∧ v ∈ !internalSetTruthAssignments.dfn A X E p”

instance InternalSetBoundedTruth.defined :
    ℒₛₑₜ-relation₄[V] InternalSetBoundedTruth via InternalSetBoundedTruth.dfn :=
  ⟨fun e ↦ by simp [InternalSetBoundedTruth.dfn, InternalSetBoundedTruth, InternalSetEval]⟩

instance InternalSetBoundedTruth.definable :
    ℒₛₑₜ-relation₄[V] InternalSetBoundedTruth := InternalSetBoundedTruth.defined.to_definable

/-- Even disjoint transitive witnessing carriers give compatible answers:
compare them inside their union. No global well-order or choice of carriers. -/
theorem IsInternalBoundedFormula.boundedTruth_iff_eval {A X ε n v p : V}
    (hp : IsInternalBoundedFormula X n p) (hA : IsTransitive A) (hε : ε ∈ A ^ X)
    (hv : IsInternalAssignment A n v) : InternalSetBoundedTruth X ε v p ↔
      InternalSetEval A X ε v p := by
  have hdom := domain_eq_of_mem_function hv.2
  constructor
  · rintro ⟨B, hB, hεB, hvB, h⟩
    rw [hdom] at hvB
    exact (hp.eval_iff_of_transitive_subset hA (subset_union_left A B) hε hv).mpr
      ((hp.eval_iff_of_transitive_subset hB (subset_union_right A B) hεB ⟨hv.1, hvB⟩).mp h)
  · intro h
    exact ⟨A, hA, hε, hdom.symm ▸ hv.2, h⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetCarrierElimination -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

open Classical in
/-- Carrier-free positive atomic syntax. The distinguished name is
replaced by truth constants whenever it occurs in an atom. -/
noncomputable def internalCarrierAtom (k r t u : V) : V :=
  if t = internalSetFvar k then
    if r = (0 : V) ∧ u = internalSetFvar k then internalSetVerum else internalSetFalsum
  else if u = internalSetFvar k then
    if r = (1 : V) then internalSetVerum else internalSetFalsum
  else internalSetRel r t u

instance internalCarrierAtom.definable : ℒₛₑₜ-function₄[V] internalCarrierAtom := by
  have hd : ℒₛₑₜ-relation₅[V] (fun z k r t u ↦
      (t = internalSetFvar k ∧ r = (0 : V) ∧ u = internalSetFvar k ∧ z = internalSetVerum) ∨
      (t = internalSetFvar k ∧ ¬(r = (0 : V) ∧ u = internalSetFvar k) ∧ z = internalSetFalsum) ∨
      (t ≠ internalSetFvar k ∧ u = internalSetFvar k ∧ r = (1 : V) ∧ z = internalSetVerum) ∨
      (t ≠ internalSetFvar k ∧ u = internalSetFvar k ∧ r ≠ (1 : V) ∧ z = internalSetFalsum) ∨
      (t ≠ internalSetFvar k ∧ u ≠ internalSetFvar k ∧ z = internalSetRel r t u)) := by
    zdef
  apply hd.of_iff
  intro w
  classical
  change w 0 = internalCarrierAtom (w 1) (w 2) (w 3) (w 4) ↔ _
  unfold internalCarrierAtom
  split_ifs <;> simp_all

private theorem term_without_carrier {X k n t : V}
    (ht : IsInternalSetTerm (insert k X) n t) (hk : t ≠ internalSetFvar k) :
    IsInternalSetTerm X n t := by
  refine ⟨ht.1, ?_⟩
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact Or.inl ⟨i, hi, rfl⟩
  · rcases (show i = k ∨ i ∈ X from by simpa using hi) with rfl | hi
    · exact (hk rfl).elim
    · exact Or.inr ⟨i, hi, rfl⟩

theorem internalCarrierAtom_formula {X k n r t u : V}
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm (insert k X) n t)
    (hu : IsInternalSetTerm (insert k X) n u) :
    IsInternalSetFormula X n (internalCarrierAtom k r t u) := by
  unfold internalCarrierAtom
  split_ifs with htk hru huk hr1
  · exact isInternalSetFormula_verum_iff.mpr ht.1
  · exact isInternalSetFormula_falsum_iff.mpr ht.1
  · exact isInternalSetFormula_verum_iff.mpr ht.1
  · exact isInternalSetFormula_falsum_iff.mpr ht.1
  · exact isInternalSetFormula_rel_iff.mpr
      ⟨ht.1, hr, term_without_carrier ht htk, term_without_carrier hu huk⟩

/-- Exact positive atomic semantics. The source free graph is arbitrary,
apart from its distinguished carrier value and agreement on ordinary names. -/
theorem internalCarrierAtom_eval {A X k n ε η v r t u : V}
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) (hε : ε ∈ A ^ X)
    (hCarrier : η ‘ k = A) (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i)
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm (insert k X) n t)
    (hu : IsInternalSetTerm (insert k X) n u) :
    InternalSetEval A X ε v (internalCarrierAtom k r t u) ↔
      InternalSetAtomicTruth η v r t u := by
  by_cases htk : t = internalSetFvar k
  · subst t
    by_cases huk : u = internalSetFvar k
    · subst u
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def, one_def, zero_def] using hr) with rfl | rfl
      · simp only [internalCarrierAtom, ite_eq_left, internalSetAtomicTruth_eq,
          internalSetTermValue_fvar, hCarrier]
        exact iff_of_true (internalSetEval_verum hv) True.intro
      · simp only [internalCarrierAtom, ofNat_eq_iff,
          internalSetAtomicTruth_mem, internalSetTermValue_fvar, hCarrier]
        exact iff_of_false (internalSetEval_falsum _ _ _ _) (mem_irrefl A)
    · have hu' := term_without_carrier hu huk
      have huA := hu'.value_mem hε hv
      have huEq := hu'.value_eq_of_free_agree (v := v) hAgree
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def, one_def, zero_def] using hr) with rfl | rfl
      · simp only [internalCarrierAtom, huk, and_false, ite_false, ite_eq_left,
          internalSetAtomicTruth_eq, internalSetTermValue_fvar, hCarrier]
        rw [huEq]
        refine iff_of_false (internalSetEval_falsum _ _ _ _) ?_
        intro he
        exact mem_irrefl A (he.symm ▸ huA)
      · simp only [internalCarrierAtom, one_ne_zero, false_and, ite_false, ite_eq_left,
          internalSetAtomicTruth_mem, internalSetTermValue_fvar, hCarrier]
        rw [huEq]
        exact iff_of_false (internalSetEval_falsum _ _ _ _)
          (fun h ↦ mem_irrefl A (hA.transitive _ huA _ h))
  · have ht' := term_without_carrier ht htk
    have htA := ht'.value_mem hε hv
    have htEq := ht'.value_eq_of_free_agree (v := v) hAgree
    by_cases huk : u = internalSetFvar k
    · subst u
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def, one_def, zero_def] using hr) with rfl | rfl
      · simp only [internalCarrierAtom, htk, ite_false, ite_eq_left, ofNat_eq_iff,
          internalSetAtomicTruth_eq, internalSetTermValue_fvar, hCarrier]
        rw [htEq]
        refine iff_of_false (internalSetEval_falsum _ _ _ _) ?_
        intro he
        exact mem_irrefl A (he ▸ htA)
      · simp only [internalCarrierAtom, htk, ite_false, ite_eq_left,
          internalSetAtomicTruth_mem, internalSetTermValue_fvar, hCarrier]
        rw [htEq]
        exact iff_of_true (internalSetEval_verum hv) htA
    · have hu' := term_without_carrier hu huk
      simp only [internalCarrierAtom, htk, huk, ite_false]
      rw [internalSetEval_rel hv hr ht' hu']
      unfold InternalSetAtomicTruth
      rw [htEq, hu'.value_eq_of_free_agree hAgree]


/-- A native carrier-elimination certificate. Correctness only compares
two set-sized evaluators. The source free graph is deliberately raw:
its carrier read and ordinary reads are the precise assumptions needed. -/
def IsInternalCarrierElimination (k X n p q : V) : Prop :=
  IsInternalSetFormula X n q ∧
    ∀ A M ε η v, IsTransitive A → A ⊆ M →
      IsInternalAssignment A n v → ε ∈ A ^ X →
      η ‘ k = A → (∀ i ∈ X, η ‘ i = ε ‘ i) →
      (InternalSetEval M (insert k X) η v p ↔ InternalSetEval A X ε v q)

instance IsInternalCarrierElimination.definable :
    ℒₛₑₜ-relation₅[V] IsInternalCarrierElimination := by
  unfold IsInternalCarrierElimination
  apply Language.Definable.and
  · zdef
  · apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · zdef
    · apply Language.Definable.imp
      · zdef
      · apply Language.Definable.imp
        · zdef
        · apply Language.Definable.imp
          · zdef
          · apply Language.Definable.imp
            · zdef
            · apply Language.Definable.imp
              · zdef
              · apply Language.Definable.biconditional
                · exact Language.DefinableRel₅.comp (P := InternalSetEval)
                    (Language.DefinableFunction.projection 3)
                    (Language.DefinableFunction₂.comp (F := insert)
                      (Language.DefinableFunction.projection 5)
                      (Language.DefinableFunction.projection 6))
                    (Language.DefinableFunction.projection 1)
                    (Language.DefinableFunction.projection 0)
                    (Language.DefinableFunction.projection 8)
                · exact Language.DefinableRel₅.comp (P := InternalSetEval)
                    (Language.DefinableFunction.projection 4)
                    (Language.DefinableFunction.projection 6)
                    (Language.DefinableFunction.projection 2)
                    (Language.DefinableFunction.projection 0)
                    (Language.DefinableFunction.projection 9)

/-- Eliminate every occurrence of one distinguished native free name
from an arbitrary native bounded formula. If k is absent from X, the
target grammar literally excludes it. Bounds by that name become
unrestricted quantifiers over A; ordinary bounds remain bounded.

The existential output is obtained by definable native structural
induction, including internally nonstandard codes and binder depths.
No ambient truth predicate or object-level choice is used. -/
theorem IsInternalBoundedFormula.exists_carrierElimination {X k n p : V}
    (hp : IsInternalBoundedFormula (insert k X) n p) :
    ∃ q, IsInternalCarrierElimination k X n p q := by
  apply hp.induction (fun n p ↦ ∃ q, IsInternalCarrierElimination k X n p q)
    (by
      apply Language.Definable.exs
      exact Language.DefinableRel₅.comp (P := IsInternalCarrierElimination)
        (Language.DefinableFunction.const k) (Language.DefinableFunction.const X)
        (Language.DefinableFunction.projection 1)
        (Language.DefinableFunction.projection 2)
        (Language.DefinableFunction.projection 0))
  · intro n r t u _ hr ht hu
    refine ⟨internalCarrierAtom k r t u, internalCarrierAtom_formula hr ht hu, ?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_rel (hv.mono_carrier hAM) hr ht hu]
    exact (internalCarrierAtom_eval hA hv hε hCarrier hAgree hr ht hu).symm
  · intro n r t u _ hr ht hu
    have hAtom := internalCarrierAtom_formula hr ht hu
    refine ⟨internalSetNeg (internalCarrierAtom k r t u), hAtom.neg, ?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_nrel (hv.mono_carrier hAM) hr ht hu, internalSetEval_neg hv hAtom]
    exact not_congr (internalCarrierAtom_eval hA hv hε hCarrier hAgree hr ht hu).symm
  · intro n hn
    refine ⟨internalSetVerum, isInternalSetFormula_verum_iff.mpr hn, ?_⟩
    intro A M ε η v _ hAM hv _ _ _
    exact iff_of_true (internalSetEval_verum (hv.mono_carrier hAM))
      (internalSetEval_verum hv)
  · intro n hn
    refine ⟨internalSetFalsum, isInternalSetFormula_falsum_iff.mpr hn, ?_⟩
    intro A M ε η v _ _ _ _ _ _
    exact iff_of_false (internalSetEval_falsum _ _ _ _) (internalSetEval_falsum _ _ _ _)
  · intro n p q hp hq ihp ihq
    obtain ⟨a, ha⟩ := ihp
    obtain ⟨b, hb⟩ := ihq
    refine ⟨internalSetAnd a b, isInternalSetFormula_and_iff.mpr ⟨ha.1, hb.1⟩, ?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_and (hv.mono_carrier hAM) hp.formula hq.formula,
      internalSetEval_and hv ha.1 hb.1]
    exact and_congr (ha.2 A M ε η v hA hAM hv hε hCarrier hAgree)
      (hb.2 A M ε η v hA hAM hv hε hCarrier hAgree)
  · intro n p q hp hq ihp ihq
    obtain ⟨a, ha⟩ := ihp
    obtain ⟨b, hb⟩ := ihq
    refine ⟨internalSetOr a b, isInternalSetFormula_or_iff.mpr ⟨ha.1, hb.1⟩, ?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_or (hv.mono_carrier hAM) hp.formula hq.formula,
      internalSetEval_or hv ha.1 hb.1]
    exact or_congr (ha.2 A M ε η v hA hAM hv hε hCarrier hAgree)
      (hb.2 A M ε η v hA hAM hv hε hCarrier hAgree)
  · intro n t p ht hp ih
    obtain ⟨q, hq⟩ := ih
    by_cases htk : t = internalSetFvar k
    · subst t
      refine ⟨internalSetAll q, isInternalSetFormula_all_iff.mpr ⟨ht.1, hq.1⟩, ?_⟩
      intro A M ε η v hA hAM hv hε hCarrier hAgree
      rw [internalSetEval_membershipBall (hv.mono_carrier hAM) ht hp.formula,
        internalSetEval_all hv hq.1, internalSetTermValue_fvar, hCarrier]
      constructor
      · intro h x hxA
        have hx := h x (hAM _ hxA) hxA
        rw [assignmentPrepend_eq_of_subset hv hxA hAM] at hx
        exact (hq.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mp hx
      · intro h x _hxM hxA
        rw [assignmentPrepend_eq_of_subset hv hxA hAM]
        exact (hq.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mpr (h x hxA)
    · have ht' := term_without_carrier ht htk
      refine ⟨internalSetMembershipBall t q, internalSetMembershipBall_source_formula ht' hq.1, ?_⟩
      intro A M ε η v hA hAM hv hε hCarrier hAgree
      rw [internalSetEval_membershipBall (hv.mono_carrier hAM) ht hp.formula,
        internalSetEval_membershipBall hv ht' hq.1,
        ht'.value_eq_of_free_agree (v := v) hAgree]
      constructor
      · intro h x hxA hxt
        have hx := h x (hAM _ hxA) hxt
        rw [assignmentPrepend_eq_of_subset hv hxA hAM] at hx
        exact (hq.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mp hx
      · intro h x _hxM hxt
        have hxA := hA.transitive _ (ht'.value_mem hε hv) x hxt
        rw [assignmentPrepend_eq_of_subset hv hxA hAM]
        exact (hq.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mpr
          (h x hxA hxt)
  · intro n t p ht hp ih
    obtain ⟨q, hq⟩ := ih
    by_cases htk : t = internalSetFvar k
    · subst t
      refine ⟨internalSetExs q, isInternalSetFormula_exs_iff.mpr ⟨ht.1, hq.1⟩, ?_⟩
      intro A M ε η v hA hAM hv hε hCarrier hAgree
      rw [internalSetEval_membershipBex (hv.mono_carrier hAM) ht hp.formula,
        internalSetEval_exs hv hq.1, internalSetTermValue_fvar, hCarrier]
      constructor
      · rintro ⟨x, _hxM, hxA, hx⟩
        rw [assignmentPrepend_eq_of_subset hv hxA hAM] at hx
        exact ⟨x, hxA, (hq.2 A M ε η _ hA hAM (hv.prepend hxA)
          hε hCarrier hAgree).mp hx⟩
      · rintro ⟨x, hxA, hx⟩
        refine ⟨x, hAM _ hxA, hxA, ?_⟩
        rw [assignmentPrepend_eq_of_subset hv hxA hAM]
        exact (hq.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mpr hx
    · have ht' := term_without_carrier ht htk
      refine ⟨internalSetMembershipBex t q, internalSetMembershipBex_source_formula ht' hq.1, ?_⟩
      intro A M ε η v hA hAM hv hε hCarrier hAgree
      rw [internalSetEval_membershipBex (hv.mono_carrier hAM) ht hp.formula,
        internalSetEval_membershipBex hv ht' hq.1,
        ht'.value_eq_of_free_agree (v := v) hAgree]
      constructor
      · rintro ⟨x, _hxM, hxt, hx⟩
        have hxA := hA.transitive _ (ht'.value_mem hε hv) x hxt
        rw [assignmentPrepend_eq_of_subset hv hxA hAM] at hx
        exact ⟨x, hxA, hxt, (hq.2 A M ε η _ hA hAM (hv.prepend hxA)
          hε hCarrier hAgree).mp hx⟩
      · rintro ⟨x, hxA, hxt, hx⟩
        refine ⟨x, hAM _ hxA, hxt, ?_⟩
        rw [assignmentPrepend_eq_of_subset hv hxA hAM]
        exact (hq.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mpr hx

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNativeTermMaps -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The native identity bound-term graph over an arbitrary native domain. -/
noncomputable def internalSetBoundIdentity (n : V) : V :=
  classFunctionRestriction internalSetBvar (by zdef) n

/-- Free-name identity on an arbitrary set of native names, not only omega. -/
noncomputable def internalSetFreeIdentity (X : V) : V :=
  classFunctionRestriction internalSetFvar (by zdef) X

instance internalSetBoundIdentity.definable : ℒₛₑₜ-function₁[V] internalSetBoundIdentity := by
  have hd : ℒₛₑₜ-relation[V] (fun f n ↦ ∀ p, p ∈ f ↔ ∃ i ∈ n, p = ⟨i, internalSetBvar i⟩ₖ) := by
    zdef
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalSetBoundIdentity, mem_classFunctionRestriction]
  rfl

instance internalSetFreeIdentity.definable : ℒₛₑₜ-function₁[V] internalSetFreeIdentity := by
  have hd : ℒₛₑₜ-relation[V] (fun f X ↦ ∀ p, p ∈ f ↔ ∃ i ∈ X, p = ⟨i, internalSetFvar i⟩ₖ) := by
    zdef
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalSetFreeIdentity, mem_classFunctionRestriction]
  rfl

theorem internalSetBoundIdentity_value {n i : V} (hi : i ∈ n) :
    (internalSetBoundIdentity n) ‘ i = internalSetBvar i := by
  change (classFunctionRestriction internalSetBvar (by zdef) n) ‘ i = _
  exact value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩)

theorem internalSetFreeIdentity_value {X i : V} (hi : i ∈ X) :
    (internalSetFreeIdentity X) ‘ i = internalSetFvar i := by
  change (classFunctionRestriction internalSetFvar (by zdef) X) ‘ i = _
  exact value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩)

theorem internalSetBoundIdentity_mem_function {X n : V} (hn : n ∈ (ω : V)) :
    internalSetBoundIdentity n ∈ internalSetTerms X n ^ n := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_classFunctionRestriction.mp hp
    exact kpair_mem_iff.mpr ⟨hi, mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr ⟨hn, hi⟩)⟩
  · intro i hi
    refine ⟨internalSetBvar i, kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩, ?_⟩
    intro y hy
    exact (kpair_mem_classFunctionRestriction.mp hy).2

theorem internalSetFreeIdentity_mem_function {X m : V} (hm : m ∈ (ω : V)) :
    internalSetFreeIdentity X ∈ internalSetTerms X m ^ X := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_classFunctionRestriction.mp hp
    exact kpair_mem_iff.mpr ⟨hi, mem_internalSetTerms.mpr (isInternalSetTerm_fvar_iff.mpr ⟨hm, hi⟩)⟩
  · intro i hi
    refine ⟨internalSetFvar i, kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩, ?_⟩
    intro y hy
    exact (kpair_mem_classFunctionRestriction.mp hy).2

/-- Native term-map cons with all source and target contexts explicit. -/
noncomputable def internalSetTermCons (X m n t b : V) : V :=
  assignmentPrepend (internalSetTerms X m) n t b

instance internalSetTermCons.definable : Language.DefinableFunction ℒₛₑₜ
    (fun w : Fin 5 → V ↦ internalSetTermCons (w 0) (w 1) (w 2) (w 3) (w 4)) := by
  unfold internalSetTermCons
  exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
    (Language.DefinableFunction₂.comp (F := internalSetTerms)
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction.projection 1))
    (Language.DefinableFunction.projection 2)
    (Language.DefinableFunction.projection 3)
    (Language.DefinableFunction.projection 4)

theorem internalSetTermCons_mem_function {X m n t b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms X m ^ n)
    (ht : IsInternalSetTerm X m t) :
    internalSetTermCons X m n t b ∈ internalSetTerms X m ^ succ n :=
  (IsInternalAssignment.prepend ⟨hn, hb⟩ (mem_internalSetTerms.mpr ht)).2

theorem internalSetTermCons_zero {X m n t b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms X m ^ n)
    (ht : IsInternalSetTerm X m t) :
    (internalSetTermCons X m n t b) ‘ (0 : V) = t :=
  assignmentPrepend_zero ⟨hn, hb⟩ (mem_internalSetTerms.mpr ht)

theorem internalSetTermCons_succ {X m n t b i : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms X m ^ n)
    (ht : IsInternalSetTerm X m t) (hi : i ∈ n) :
    (internalSetTermCons X m n t b) ‘ (succ i) = b ‘ i :=
  assignmentPrepend_succ ⟨hn, hb⟩ (mem_internalSetTerms.mpr ht) hi

/-- A convenient value form of the existing native function extensionality. -/
theorem nativeFunction_eq_of_values {D A f g : V}
    (hf : f ∈ A ^ D) (hg : g ∈ A ^ D)
    (h : ∀ i ∈ D, f ‘ i = g ‘ i) : f = g := by
  apply function_ext hf hg
  intro i hi y _hy hiy
  let := IsFunction.of_mem hg
  apply (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hg).symm ▸ hi)).mp
  exact (h i hi).symm.trans (value_eq_of_kpair_mem hf hiy)

theorem internalSetSubstitutionValues_freeIdentityOn {A X m ε v : V}
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A m v) :
    internalSetSubstitutionValues A ε v (internalSetFreeIdentity X) = ε := by
  have hf := internalSetFreeIdentity_mem_function (X := X) hv.1
  apply nativeFunction_eq_of_values (internalSetSubstitutionValues_mem_function hf hε hv) hε
  intro i hi
  rw [internalSetSubstitutionValues_value hf hε hv hi,
    internalSetFreeIdentity_value hi, internalSetTermValue_fvar]

theorem internalSetSubstitutionValues_boundIdentity {A X n ε v : V}
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    internalSetSubstitutionValues A ε v (internalSetBoundIdentity n) = v := by
  have hb := internalSetBoundIdentity_mem_function (X := X) hv.1
  apply nativeFunction_eq_of_values (internalSetSubstitutionValues_mem_function hb hε hv) hv.2
  intro i hi
  rw [internalSetSubstitutionValues_value hb hε hv hi,
    internalSetBoundIdentity_value hi, internalSetTermValue_bvar]

theorem internalSetSubstitutionValues_termCons {A X m n ε v t b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms X m ^ n)
    (ht : IsInternalSetTerm X m t) (hε : ε ∈ A ^ X)
    (hv : IsInternalAssignment A m v) :
    internalSetSubstitutionValues A ε v (internalSetTermCons X m n t b) =
      assignmentPrepend A n (internalSetTermValue ε v t)
        (internalSetSubstitutionValues A ε v b) := by
  have hc := internalSetTermCons_mem_function hn hb ht
  have hvb := internalSetSubstitutionValues_assignment hn hb hε hv
  have hta := ht.value_mem hε hv
  apply nativeFunction_eq_of_values (internalSetSubstitutionValues_mem_function hc hε hv)
    (hvb.prepend hta).2
  intro i hi
  rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
  · rw [internalSetSubstitutionValues_value hc hε hv hi,
      internalSetTermCons_zero hn hb ht, assignmentPrepend_zero hvb hta]
  · rw [internalSetSubstitutionValues_value hc hε hv hi,
      internalSetTermCons_succ hn hb ht hj, assignmentPrepend_succ hvb hta hj,
      internalSetSubstitutionValues_value hb hε hv hj]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedGrammarDefinitions -/

namespace FFL.FirstOrder.SetTheory
section

def internalSetMembershipBall.dfn : Semisentence ℒₛₑₜ 3 := f“q t p.
  q = !internalSetAll.dfn (!internalSetOr.dfn (!internalSetNRel.dfn (!((SetCodeExpr.nat 1).name))
    (!internalSetBvar.dfn (!isEmpty)) (!internalSetTermShift.dfn t)) p)”

def internalSetMembershipBex.dfn : Semisentence ℒₛₑₜ 3 := f“q t p.
  q = !internalSetExs.dfn (!internalSetAnd.dfn (!internalSetRel.dfn (!((SetCodeExpr.nat 1).name))
    (!internalSetBvar.dfn (!isEmpty)) (!internalSetTermShift.dfn t)) p)”

/-- The rank-recursion table for membership-bounded native grammar, named
by a fixed parameter-free formula. Its depth and contexts are model-finite. -/
def internalBoundedFormulaStep.dfn : Semisentence ℒₛₑₜ 4 := f“Y X p H.
  ∀ n, n ∈ Y ↔ (n ∈ !isω ∧
    (!internalSetFormulaRelClause.dfn X n p ∨ !internalSetFormulaNRelClause.dfn X n p ∨
     !internalSetVerum.dfn p ∨ !internalSetFalsum.dfn p ∨
     (∃ a b, !internalSetAnd.dfn p a b ∧ n ∈ !value.dfn H a ∧ n ∈ !value.dfn H b) ∨
     (∃ a b, !internalSetOr.dfn p a b ∧ n ∈ !value.dfn H a ∧ n ∈ !value.dfn H b) ∨
     (∃ t a, !internalSetMembershipBall.dfn p t a ∧ !IsInternalSetTerm.dfn X n t ∧
       !succ.dfn n ∈ !value.dfn H a) ∨
     (∃ t a, !internalSetMembershipBex.dfn p t a ∧ !IsInternalSetTerm.dfn X n t ∧
       !succ.dfn n ∈ !value.dfn H a)))”

def internalBoundedFormulaContexts.dfn : Semisentence ℒₛₑₜ 3 :=
  rankRecursion.parameterDfn internalBoundedFormulaStep.dfn

def IsInternalBoundedFormula.dfn : Semisentence ℒₛₑₜ 3 := f“X n p.
  n ∈ !internalBoundedFormulaContexts.dfn X p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance internalSetMembershipBall.defined :
    ℒₛₑₜ-function₂[V] internalSetMembershipBall via internalSetMembershipBall.dfn :=
  ⟨fun e ↦ by simp [internalSetMembershipBall.dfn, internalSetMembershipBall, zero_def]⟩

instance internalSetMembershipBex.defined :
    ℒₛₑₜ-function₂[V] internalSetMembershipBex via internalSetMembershipBex.dfn :=
  ⟨fun e ↦ by simp [internalSetMembershipBex.dfn, internalSetMembershipBex, zero_def]⟩

instance internalBoundedFormulaStep.defined :
    ℒₛₑₜ-function₃[V] internalBoundedFormulaStep via internalBoundedFormulaStep.dfn := by
  refine ⟨fun e ↦ ?_⟩
  simp [internalBoundedFormulaStep.dfn]
  simp only [mem_ext_iff, internalBoundedFormulaStep, mem_sep_iff, internalBoundedFormulaStepBody,
    internalSetFormulaAndClause, internalSetFormulaOrClause, internalBoundedFormulaBallClause,
      internalBoundedFormulaBexClause]

instance internalBoundedFormulaContexts.defined :
    ℒₛₑₜ-function₂[V] internalBoundedFormulaContexts via internalBoundedFormulaContexts.dfn :=
  rankRecursion.parameter_defined internalBoundedFormulaStep internalBoundedFormulaStep.dfn

instance IsInternalBoundedFormula.defined :
    ℒₛₑₜ-relation₃[V] IsInternalBoundedFormula via IsInternalBoundedFormula.dfn :=
  ⟨fun e ↦ by simp [IsInternalBoundedFormula.dfn, IsInternalBoundedFormula]⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetCarrierTranslation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] in
private theorem carrierTranslation_definable_if {m : ℕ}
    {P : (Fin m → V) → Prop} {f g : (Fin m → V) → V}
    (hP : Language.Definable ℒₛₑₜ P)
    (hf : Language.DefinableFunction ℒₛₑₜ f)
    (hg : Language.DefinableFunction ℒₛₑₜ g) :
    Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ @ite V (P w) (Classical.propDecidable _) (f w) (g w)) := by
  have hR : Language.Definable ℒₛₑₜ (fun w : Fin (m + 1) → V ↦
      (P (w ·.succ) ∧ w 0 = f (w ·.succ)) ∨
        (¬ P (w ·.succ) ∧ w 0 = g (w ·.succ))) :=
    ((Language.Definable.retraction hP Fin.succ).and hf).or
      ((Language.Definable.retraction hP Fin.succ).not.and hg)
  apply Language.Definable.of_iff hR
  intro w
  classical
  change w 0 = (if P (w ·.succ) then f (w ·.succ) else g (w ·.succ)) ↔ _
  by_cases h : P (w ·.succ) <;> simp [h]

open Classical in
/-- Negative atomic carrier replacement is a fixed finite piece of
syntax, not a call to a recursive negation operation. -/
noncomputable def internalCarrierNAtom (k r t u : V) : V :=
  if t = internalSetFvar k then
    if r = (0 : V) ∧ u = internalSetFvar k then internalSetFalsum else internalSetVerum
  else if u = internalSetFvar k then
    if r = (1 : V) then internalSetFalsum else internalSetVerum
  else internalSetNRel r t u

instance internalCarrierNAtom.definable : ℒₛₑₜ-function₄[V] internalCarrierNAtom := by
  have hd : ℒₛₑₜ-relation₅[V] (fun z k r t u ↦
      (t = internalSetFvar k ∧ r = (0 : V) ∧ u = internalSetFvar k ∧ z = internalSetFalsum) ∨
      (t = internalSetFvar k ∧ ¬(r = (0 : V) ∧ u = internalSetFvar k) ∧ z = internalSetVerum) ∨
      (t ≠ internalSetFvar k ∧ u = internalSetFvar k ∧ r = (1 : V) ∧ z = internalSetFalsum) ∨
      (t ≠ internalSetFvar k ∧ u = internalSetFvar k ∧ r ≠ (1 : V) ∧ z = internalSetVerum) ∨
      (t ≠ internalSetFvar k ∧ u ≠ internalSetFvar k ∧ z = internalSetNRel r t u)) := by
    zdef
  apply hd.of_iff
  intro w
  classical
  change w 0 = internalCarrierNAtom (w 1) (w 2) (w 3) (w 4) ↔ _
  unfold internalCarrierNAtom
  split_ifs <;> simp_all

open Classical in
/-- A total raw native syntax step. Atomic payload projections are fixed;
compound children are read from the supplied lower-rank graph. Quantifier
constructors are preserved literally. There is no bounded-formula parsing,
semantic truth test, or implicit recursive compiler call in this step. -/
noncomputable def internalSetCarrierTranslationStep (k p H : V) : V :=
  if kpair.π₁ p = (0 : V) then
    internalCarrierAtom k (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))) else
  if kpair.π₁ p = (1 : V) then
    internalCarrierNAtom k (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))) else
  if kpair.π₁ p = (2 : V) then internalSetVerum else
  if kpair.π₁ p = (3 : V) then internalSetFalsum else
  if kpair.π₁ p = (4 : V) then
    internalSetAnd (H ‘ (kpair.π₁ (kpair.π₂ p))) (H ‘ (kpair.π₂ (kpair.π₂ p))) else
  if kpair.π₁ p = (5 : V) then
    internalSetOr (H ‘ (kpair.π₁ (kpair.π₂ p))) (H ‘ (kpair.π₂ (kpair.π₂ p))) else
  if kpair.π₁ p = (6 : V) then internalSetAll (H ‘ (kpair.π₂ p)) else
  if kpair.π₁ p = (7 : V) then internalSetExs (H ‘ (kpair.π₂ p)) else ∅

instance internalSetCarrierTranslationStep.definable :
    ℒₛₑₜ-function₃[V] internalSetCarrierTranslationStep := by
  unfold internalSetCarrierTranslationStep
  apply carrierTranslation_definable_if (by zdef)
  · exact Language.DefinableFunction₄.comp (F := internalCarrierAtom)
      (.projection 0) (by zdef) (by zdef) (by zdef)
  · apply carrierTranslation_definable_if (by zdef)
    · exact Language.DefinableFunction₄.comp (F := internalCarrierNAtom)
        (.projection 0) (by zdef) (by zdef) (by zdef)
    · apply carrierTranslation_definable_if (by zdef)
      · zdef
      · apply carrierTranslation_definable_if (by zdef)
        · zdef
        · apply carrierTranslation_definable_if (by zdef)
          · zdef
          · apply carrierTranslation_definable_if (by zdef)
            · zdef
            · apply carrierTranslation_definable_if (by zdef)
              · zdef
              · apply carrierTranslation_definable_if (by zdef) <;> zdef

private theorem carrierTranslationStep_partial_definable (k : V) :
    ℒₛₑₜ-function₂[V] (internalSetCarrierTranslationStep k) :=
  Language.DefinableFunction₃.comp (.const k) (.projection 0) (.projection 1)

private theorem carrierTranslationStep_rel (k r t u H : V) :
    internalSetCarrierTranslationStep k (internalSetRel r t u) H =
      internalCarrierAtom k r t u := by
  simp [internalSetCarrierTranslationStep, internalSetRel]

private theorem carrierTranslationStep_nrel (k r t u H : V) :
    internalSetCarrierTranslationStep k (internalSetNRel r t u) H =
      internalCarrierNAtom k r t u := by
  simp [internalSetCarrierTranslationStep, internalSetNRel]

private theorem carrierTranslationStep_verum (k H : V) :
    internalSetCarrierTranslationStep k internalSetVerum H = internalSetVerum := by
  simp [internalSetCarrierTranslationStep, internalSetVerum]

private theorem carrierTranslationStep_falsum (k H : V) :
    internalSetCarrierTranslationStep k internalSetFalsum H = internalSetFalsum := by
  simp [internalSetCarrierTranslationStep, internalSetFalsum]

private theorem carrierTranslationStep_and (k p q H : V) :
    internalSetCarrierTranslationStep k (internalSetAnd p q) H =
      internalSetAnd (H ‘ p) (H ‘ q) := by
  simp [internalSetCarrierTranslationStep, internalSetAnd]

private theorem carrierTranslationStep_or (k p q H : V) :
    internalSetCarrierTranslationStep k (internalSetOr p q) H =
      internalSetOr (H ‘ p) (H ‘ q) := by
  simp [internalSetCarrierTranslationStep, internalSetOr]

private theorem carrierTranslationStep_all (k p H : V) :
    internalSetCarrierTranslationStep k (internalSetAll p) H =
      internalSetAll (H ‘ p) := by
  simp [internalSetCarrierTranslationStep, internalSetAll]

private theorem carrierTranslationStep_exs (k p H : V) :
    internalSetCarrierTranslationStep k (internalSetExs p) H =
      internalSetExs (H ‘ p) := by
  simp [internalSetCarrierTranslationStep, internalSetExs]


/-- The fixed negative piece agrees with native NNF negation on the
positive replacement, for every raw atom payload. -/
theorem internalCarrierNAtom_eq_neg (k r t u : V) :
    internalCarrierNAtom k r t u = internalSetNeg (internalCarrierAtom k r t u) := by
  unfold internalCarrierNAtom internalCarrierAtom
  split_ifs <;> simp only [internalSetNeg_verum, internalSetNeg_falsum, internalSetNeg_rel]

/-- A deterministic native carrier translation. Rank recursion is internal
to the ambient model, so native formula depths need not be standard. -/
noncomputable def internalSetCarrierTranslation (k p : V) : V :=
  rankRecursion (internalSetCarrierTranslationStep k)
    (by zdef) p

instance internalSetCarrierTranslation.definable :
    ℒₛₑₜ-function₂[V] internalSetCarrierTranslation :=
  rankRecursion_parameter_definable internalSetCarrierTranslationStep
    internalSetCarrierTranslationStep.definable

private noncomputable def carrierTranslationHistory (k p : V) : V :=
  classFunctionRestriction (internalSetCarrierTranslation k) (by zdef)
    (cumulativeHierarchy (rank p))

private theorem carrierTranslation_eq (k p : V) :
    internalSetCarrierTranslation k p =
      internalSetCarrierTranslationStep k p (carrierTranslationHistory k p) :=
  rankRecursion_eq (internalSetCarrierTranslationStep k)
    (carrierTranslationStep_partial_definable k) p

private theorem carrierTranslationHistory_value {k p c : V} (h : rank c ∈ rank p) :
    (carrierTranslationHistory k p) ‘ c = internalSetCarrierTranslation k c :=
  rankRecursion_history_value (internalSetCarrierTranslationStep k)
    (carrierTranslationStep_partial_definable k) h

@[simp] theorem internalSetCarrierTranslation_rel (k r t u : V) :
    internalSetCarrierTranslation k (internalSetRel r t u) =
      internalCarrierAtom k r t u := by
  rw [carrierTranslation_eq, carrierTranslationStep_rel]

@[simp] theorem internalSetCarrierTranslation_nrel (k r t u : V) :
    internalSetCarrierTranslation k (internalSetNRel r t u) =
      internalCarrierNAtom k r t u := by
  rw [carrierTranslation_eq, carrierTranslationStep_nrel]

@[simp] theorem internalSetCarrierTranslation_verum (k : V) :
    internalSetCarrierTranslation k (internalSetVerum : V) = internalSetVerum := by
  rw [carrierTranslation_eq, carrierTranslationStep_verum]

@[simp] theorem internalSetCarrierTranslation_falsum (k : V) :
    internalSetCarrierTranslation k (internalSetFalsum : V) = internalSetFalsum := by
  rw [carrierTranslation_eq, carrierTranslationStep_falsum]

@[simp] theorem internalSetCarrierTranslation_and (k p q : V) :
    internalSetCarrierTranslation k (internalSetAnd p q) =
      internalSetAnd (internalSetCarrierTranslation k p) (internalSetCarrierTranslation k q) := by
  rw [carrierTranslation_eq, carrierTranslationStep_and,
    carrierTranslationHistory_value (rank_lt_internalSetAnd_left p q),
    carrierTranslationHistory_value (rank_lt_internalSetAnd_right p q)]

@[simp] theorem internalSetCarrierTranslation_or (k p q : V) :
    internalSetCarrierTranslation k (internalSetOr p q) =
      internalSetOr (internalSetCarrierTranslation k p) (internalSetCarrierTranslation k q) := by
  rw [carrierTranslation_eq, carrierTranslationStep_or,
    carrierTranslationHistory_value (rank_lt_internalSetOr_left p q),
    carrierTranslationHistory_value (rank_lt_internalSetOr_right p q)]

@[simp] theorem internalSetCarrierTranslation_all (k p : V) :
    internalSetCarrierTranslation k (internalSetAll p) =
      internalSetAll (internalSetCarrierTranslation k p) := by
  rw [carrierTranslation_eq, carrierTranslationStep_all,
    carrierTranslationHistory_value (rank_lt_internalSetAll p)]

@[simp] theorem internalSetCarrierTranslation_exs (k p : V) :
    internalSetCarrierTranslation k (internalSetExs p) =
      internalSetExs (internalSetCarrierTranslation k p) := by
  rw [carrierTranslation_eq, carrierTranslationStep_exs,
    carrierTranslationHistory_value (rank_lt_internalSetExs p)]

end
end FFL.FirstOrder.SetTheory

/-! ### NativeFiniteTupleGraphs -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Finite external families of definable values form a definable native
set. This internalizes only the given finite family, not an arbitrary
external function or an arbitrary native context. -/
theorem quoteInternalFiniteSet_function_definable {α : Type*} {m : ℕ}
    (s : Finset α) (f : α → (Fin m → V) → V)
    (hf : ∀ i ∈ s, Language.DefinableFunction ℒₛₑₜ (f i)) :
    Language.DefinableFunction ℒₛₑₜ (fun w ↦ quoteInternalFiniteSet (fun i ↦ f i w) s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [quoteInternalFiniteSet_empty] using
      (Language.DefinableFunction.const (L := ℒₛₑₜ) (M := V) (k := m) (∅ : V))
  | @insert a s ha ih =>
    have hA := hf a (Finset.mem_insert_self a s)
    have hS := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [quoteInternalFiniteSet_insert] using
      (Language.DefinableFunction₂.comp (F := insert) hA hS)

/-- A carrier-independent graph for a fixed finite tuple. It does not
clip values to a selected carrier. The fixed outer arity is used for
primitive-operation templates; inner syntax arities remain native. -/
noncomputable def quoteNativeTuple {k : ℕ} (e : Fin k → V) : V :=
  quoteInternalFiniteSet (fun i : Fin k ↦ (⟨((i : ℕ) : V), e i⟩ₖ : V)) Finset.univ

theorem mem_quoteNativeTuple {k : ℕ} (e : Fin k → V) (p : V) :
    p ∈ quoteNativeTuple e ↔ ∃ i : Fin k, p = ⟨((i : ℕ) : V), e i⟩ₖ := by
  simp only [quoteNativeTuple, mem_quoteInternalFiniteSet, Finset.mem_univ, true_and]

theorem quoteNativeTuple_mem_function {A : V} {k : ℕ} (e : Fin k → V)
    (he : ∀ i, e i ∈ A) : quoteNativeTuple e ∈ A ^ (k : V) := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨i, rfl⟩ := (mem_quoteNativeTuple e p).mp hp
    exact kpair_mem_iff.mpr
      ⟨(mem_natCast_iff_exists_fin k _).mpr ⟨i, rfl⟩, he i⟩
  · intro j hj
    obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin k j).mp hj
    refine ⟨e i, (mem_quoteNativeTuple e _).mpr ⟨i, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨l, hl⟩ := (mem_quoteNativeTuple e _).mp hy
    have hIdx : (i : ℕ) = (l : ℕ) :=
      (SetSyntaxQuotation.natCode_eq_iff _ _).mp (kpair_inj hl).1
    have hil : i = l := Fin.ext hIdx
    exact (kpair_inj hl).2.trans (congrArg e hil.symm)

theorem quoteNativeTuple_valid {A : V} {k : ℕ} (e : Fin k → V)
    (he : ∀ i, e i ∈ A) :
    IsInternalAssignment A (k : V) (quoteNativeTuple e) :=
  ⟨ofNat_mem_ω k, quoteNativeTuple_mem_function e he⟩

theorem quoteNativeTuple_value {k : ℕ} (e : Fin k → V) (i : Fin k) :
    (quoteNativeTuple e) ‘ ((i : ℕ) : V) = e i := by
  let A := quoteInternalFiniteSet e Finset.univ
  have he : ∀ j, e j ∈ A := fun j ↦ mem_quoteInternalFiniteSet.mpr ⟨j, Finset.mem_univ j, rfl⟩
  exact value_eq_of_kpair_mem (quoteNativeTuple_mem_function e he)
    ((mem_quoteNativeTuple e _).mpr ⟨i, rfl⟩)

theorem quoteNativeTuple_function_definable {k m : ℕ}
    (f : Fin k → (Fin m → V) → V)
    (hf : ∀ i, Language.DefinableFunction ℒₛₑₜ (f i)) :
    Language.DefinableFunction ℒₛₑₜ (fun w ↦ quoteNativeTuple (fun i ↦ f i w)) := by
  apply quoteInternalFiniteSet_function_definable
  intro i _hi
  exact Language.DefinableFunction₂.comp (F := kpair)
    (Language.DefinableFunction.const ((i : ℕ) : V)) (hf i)

theorem quoteNativeTuple_eq_quoteInternalAssignment {A : V} {k : ℕ}
    (e : Fin k → V) (he : ∀ i, e i ∈ A) :
    quoteNativeTuple e = quoteInternalAssignment A e := by
  apply nativeFunction_eq_of_values (quoteNativeTuple_mem_function e he)
    (quoteInternalAssignment_valid e he).2
  intro j hj
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin k j).mp hj
  rw [quoteNativeTuple_value]
  exact (quoteInternalAssignment_value e he i).symm

/-- A raw native assignment of the fixed outer arity is this tuple graph
as soon as its values agree at every index of that finite outer template. -/
theorem eq_quoteNativeTuple_of_values {A w : V} {k : ℕ}
    (e : Fin k → V) (he : ∀ i, e i ∈ A) (hw : w ∈ A ^ (k : V))
    (hValues : ∀ i : Fin k, w ‘ ((i : ℕ) : V) = e i) :
    w = quoteNativeTuple e := by
  apply nativeFunction_eq_of_values hw (quoteNativeTuple_mem_function e he)
  intro j hj
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin k j).mp hj
  rw [quoteNativeTuple_value, hValues i]

/-- Evaluating a fixed finite tuple of native terms commutes with its
carrier-independent graph quotation. The terms and remaining context
may have arbitrary native depths and arities. -/
theorem internalSetSubstitutionValues_quoteNativeTuple {A X n ε v : V} {k : ℕ}
    (t : Fin k → V) (ht : ∀ i, IsInternalSetTerm X n (t i))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    internalSetSubstitutionValues A ε v (quoteNativeTuple t) =
      quoteNativeTuple (fun i ↦ internalSetTermValue ε v (t i)) := by
  have hT := quoteNativeTuple_mem_function t (fun i ↦ mem_internalSetTerms.mpr (ht i))
  apply eq_quoteNativeTuple_of_values (fun i ↦ internalSetTermValue ε v (t i))
    (fun i ↦ (ht i).value_mem hε hv)
    (internalSetSubstitutionValues_mem_function hT hε hv)
  intro i
  rw [internalSetSubstitutionValues_value hT hε hv
    ((mem_natCast_iff_exists_fin k _).mpr ⟨i, rfl⟩), quoteNativeTuple_value]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetCarrierTranslationCorrectness -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The fixed negative atomic replacement has no distinguished carrier
name in its target grammar. -/
theorem internalCarrierNAtom_formula {X k n r t u : V}
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm (insert k X) n t)
    (hu : IsInternalSetTerm (insert k X) n u) :
    IsInternalSetFormula X n (internalCarrierNAtom k r t u) := by
  rw [internalCarrierNAtom_eq_neg]
  exact (internalCarrierAtom_formula hr ht hu).neg

/-- Exact negative atomic semantics, with a raw source free graph. -/
theorem internalCarrierNAtom_eval {A X k n ε η v r t u : V}
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) (hε : ε ∈ A ^ X)
    (hCarrier : η ‘ k = A) (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i)
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTerm (insert k X) n t)
    (hu : IsInternalSetTerm (insert k X) n u) :
    InternalSetEval A X ε v (internalCarrierNAtom k r t u) ↔
      ¬ InternalSetAtomicTruth η v r t u := by
  rw [internalCarrierNAtom_eq_neg,
    internalSetEval_neg hv (internalCarrierAtom_formula hr ht hu)]
  exact not_congr (internalCarrierAtom_eval hA hv hε hCarrier hAgree hr ht hu)

private theorem translation_term_without_carrier {X k n t : V}
    (ht : IsInternalSetTerm (insert k X) n t) (hk : t ≠ internalSetFvar k) :
    IsInternalSetTerm X n t := by
  refine ⟨ht.1, ?_⟩
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact Or.inl ⟨i, hi, rfl⟩
  · rcases (show i = k ∨ i ∈ X from by simpa using hi) with rfl | hi
    · exact (hk rfl).elim
    · exact Or.inr ⟨i, hi, rfl⟩

private theorem translation_bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn, ?_⟩
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

private theorem translation_term_value_subset {A X k n ε η v t : V}
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) (hε : ε ∈ A ^ X)
    (hCarrier : η ‘ k = A) (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i)
    (ht : IsInternalSetTerm (insert k X) n t) :
    internalSetTermValue η v t ⊆ A := by
  by_cases htk : t = internalSetFvar k
  · subst t
    rw [internalSetTermValue_fvar, hCarrier]
  · have ht' := translation_term_without_carrier ht htk
    rw [ht'.value_eq_of_free_agree hAgree]
    exact hA.transitive _ (ht'.value_mem hε hv)

private theorem translation_ball_formula {X k n t p : V}
    (ht : IsInternalSetTerm (insert k X) n t)
    (hp : IsInternalSetFormula X (succ n) (internalSetCarrierTranslation k p)) :
    IsInternalSetFormula X n
      (internalSetCarrierTranslation k (internalSetMembershipBall t p)) := by
  have hz := translation_bound_zero (X := insert k X) ht.1
  have hg := internalCarrierNAtom_formula (by simp : (1 : V) ∈ (2 : V)) hz ht.shift
  rw [internalSetMembershipBall, internalSetCarrierTranslation_all,
    internalSetCarrierTranslation_or, internalSetCarrierTranslation_nrel]
  exact isInternalSetFormula_all_iff.mpr
    ⟨ht.1, isInternalSetFormula_or_iff.mpr ⟨hg, hp⟩⟩

private theorem translation_bex_formula {X k n t p : V}
    (ht : IsInternalSetTerm (insert k X) n t)
    (hp : IsInternalSetFormula X (succ n) (internalSetCarrierTranslation k p)) :
    IsInternalSetFormula X n
      (internalSetCarrierTranslation k (internalSetMembershipBex t p)) := by
  have hz := translation_bound_zero (X := insert k X) ht.1
  have hg := internalCarrierAtom_formula (by simp : (1 : V) ∈ (2 : V)) hz ht.shift
  rw [internalSetMembershipBex, internalSetCarrierTranslation_exs,
    internalSetCarrierTranslation_and, internalSetCarrierTranslation_rel]
  exact isInternalSetFormula_exs_iff.mpr
    ⟨ht.1, isInternalSetFormula_and_iff.mpr ⟨hg, hp⟩⟩

private theorem translation_ball_eval {A X k n ε η v t p : V}
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) (hε : ε ∈ A ^ X)
    (hCarrier : η ‘ k = A) (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i)
    (ht : IsInternalSetTerm (insert k X) n t)
    (hp : IsInternalSetFormula X (succ n) (internalSetCarrierTranslation k p)) :
    InternalSetEval A X ε v
        (internalSetCarrierTranslation k (internalSetMembershipBall t p)) ↔
      ∀ x ∈ A, x ∈ internalSetTermValue η v t →
        InternalSetEval A X ε (assignmentPrepend A n x v)
          (internalSetCarrierTranslation k p) := by
  have hz := translation_bound_zero (X := insert k X) ht.1
  have hg := internalCarrierNAtom_formula (by simp : (1 : V) ∈ (2 : V)) hz ht.shift
  rw [internalSetMembershipBall, internalSetCarrierTranslation_all,
    internalSetCarrierTranslation_or, internalSetCarrierTranslation_nrel,
    internalSetEval_all hv (isInternalSetFormula_or_iff.mpr ⟨hg, hp⟩)]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [internalSetEval_or (hv.prepend hx) hg hp,
    internalCarrierNAtom_eval hA (hv.prepend hx) hε hCarrier hAgree (by simp) hz ht.shift,
    internalSetAtomicTruth_mem, internalSetTermValue_bvar, assignmentPrepend_zero hv hx,
    internalSetTermValue_shift ht hv hx]
  simp only [← imp_iff_not_or]

private theorem translation_bex_eval {A X k n ε η v t p : V}
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) (hε : ε ∈ A ^ X)
    (hCarrier : η ‘ k = A) (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i)
    (ht : IsInternalSetTerm (insert k X) n t)
    (hp : IsInternalSetFormula X (succ n) (internalSetCarrierTranslation k p)) :
    InternalSetEval A X ε v
        (internalSetCarrierTranslation k (internalSetMembershipBex t p)) ↔
      ∃ x ∈ A, x ∈ internalSetTermValue η v t ∧
        InternalSetEval A X ε (assignmentPrepend A n x v)
          (internalSetCarrierTranslation k p) := by
  have hz := translation_bound_zero (X := insert k X) ht.1
  have hg := internalCarrierAtom_formula (by simp : (1 : V) ∈ (2 : V)) hz ht.shift
  rw [internalSetMembershipBex, internalSetCarrierTranslation_exs,
    internalSetCarrierTranslation_and, internalSetCarrierTranslation_rel,
    internalSetEval_exs hv (isInternalSetFormula_and_iff.mpr ⟨hg, hp⟩)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  rw [internalSetEval_and (hv.prepend hx) hg hp,
    internalCarrierAtom_eval hA (hv.prepend hx) hε hCarrier hAgree (by simp) hz ht.shift,
    internalSetAtomicTruth_mem, internalSetTermValue_bvar, assignmentPrepend_zero hv hx,
    internalSetTermValue_shift ht hv hx]

/-- Deterministic carrier translation removes the distinguished free name
from every native formula, not only from the membership-bounded fragment.
Only the syntactic assertion is made here for unrestricted quantifiers. -/
theorem IsInternalSetFormula.carrierTranslation_formula {X k n p : V}
    (hp : IsInternalSetFormula (insert k X) n p) :
    IsInternalSetFormula X n (internalSetCarrierTranslation k p) := by
  apply hp.induction
    (fun n p ↦ IsInternalSetFormula X n (internalSetCarrierTranslation k p))
    (by
      exact Language.DefinableRel₃.comp (P := IsInternalSetFormula)
        (.const X) (.projection 0)
        (Language.DefinableFunction₂.comp (F := internalSetCarrierTranslation)
          (.const k) (.projection 1)))
  · intro n r t u _hn hr ht hu
    rw [internalSetCarrierTranslation_rel]
    exact internalCarrierAtom_formula hr ht hu
  · intro n r t u _hn hr ht hu
    rw [internalSetCarrierTranslation_nrel]
    exact internalCarrierNAtom_formula hr ht hu
  · intro n hn
    rw [internalSetCarrierTranslation_verum]
    exact isInternalSetFormula_verum_iff.mpr hn
  · intro n hn
    rw [internalSetCarrierTranslation_falsum]
    exact isInternalSetFormula_falsum_iff.mpr hn
  · intro n p q _hp _hq ihp ihq
    rw [internalSetCarrierTranslation_and]
    exact isInternalSetFormula_and_iff.mpr ⟨ihp, ihq⟩
  · intro n p q _hp _hq ihp ihq
    rw [internalSetCarrierTranslation_or]
    exact isInternalSetFormula_or_iff.mpr ⟨ihp, ihq⟩
  · intro n p hn _hp ih
    rw [internalSetCarrierTranslation_all]
    exact isInternalSetFormula_all_iff.mpr ⟨hn, ih⟩
  · intro n p hn _hp ih
    rw [internalSetCarrierTranslation_exs]
    exact isInternalSetFormula_exs_iff.mpr ⟨hn, ih⟩

/-- The translated syntax is hereditarily finite whenever its remaining
free names are. The removed carrier name itself need not be hereditarily
finite, and no external standardness of the source context is assumed. -/
theorem IsInternalSetFormula.carrierTranslation_mem_cumulativeHierarchy_omega
    {X k n p : V} (hp : IsInternalSetFormula (insert k X) n p)
    (hX : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetCarrierTranslation k p ∈ cumulativeHierarchy (ω : V) :=
  hp.carrierTranslation_formula.mem_cumulativeHierarchy_omega_of_free_codes hX

/-- The deterministic raw translation is a genuine carrier-elimination
certificate on every native membership-bounded formula. The proof is native
bounded-formula induction, including internally nonstandard contexts and
depths. Raw quantifiers and their guards are preserved, not normalized by
testing semantic truth or by recognizing bounded syntax in the translator. -/
theorem IsInternalBoundedFormula.carrierTranslation {X k n p : V}
    (hp : IsInternalBoundedFormula (insert k X) n p) :
    IsInternalCarrierElimination k X n p (internalSetCarrierTranslation k p) := by
  apply hp.induction
    (fun n p ↦ IsInternalCarrierElimination k X n p (internalSetCarrierTranslation k p))
    (by
      exact Language.DefinableRel₅.comp (P := IsInternalCarrierElimination)
        (.const k) (.const X) (.projection 0) (.projection 1)
        (Language.DefinableFunction₂.comp (F := internalSetCarrierTranslation)
          (.const k) (.projection 1)))
  · intro n r t u _hn hr ht hu
    rw [internalSetCarrierTranslation_rel]
    refine ⟨internalCarrierAtom_formula hr ht hu, ?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_rel (hv.mono_carrier hAM) hr ht hu]
    exact (internalCarrierAtom_eval hA hv hε hCarrier hAgree hr ht hu).symm
  · intro n r t u _hn hr ht hu
    rw [internalSetCarrierTranslation_nrel]
    refine ⟨internalCarrierNAtom_formula hr ht hu, ?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_nrel (hv.mono_carrier hAM) hr ht hu]
    exact (internalCarrierNAtom_eval hA hv hε hCarrier hAgree hr ht hu).symm
  · intro n hn
    rw [internalSetCarrierTranslation_verum]
    refine ⟨isInternalSetFormula_verum_iff.mpr hn, ?_⟩
    intro A M ε η v _hA hAM hv _hε _hCarrier _hAgree
    exact iff_of_true (internalSetEval_verum (hv.mono_carrier hAM))
      (internalSetEval_verum hv)
  · intro n hn
    rw [internalSetCarrierTranslation_falsum]
    refine ⟨isInternalSetFormula_falsum_iff.mpr hn, ?_⟩
    intro A M ε η v _hA _hAM _hv _hε _hCarrier _hAgree
    exact iff_of_false (internalSetEval_falsum _ _ _ _) (internalSetEval_falsum _ _ _ _)
  · intro n p q hp hq ihp ihq
    rw [internalSetCarrierTranslation_and]
    refine ⟨isInternalSetFormula_and_iff.mpr ⟨ihp.1, ihq.1⟩, ?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_and (hv.mono_carrier hAM) hp.formula hq.formula,
      internalSetEval_and hv ihp.1 ihq.1]
    exact and_congr (ihp.2 A M ε η v hA hAM hv hε hCarrier hAgree)
      (ihq.2 A M ε η v hA hAM hv hε hCarrier hAgree)
  · intro n p q hp hq ihp ihq
    rw [internalSetCarrierTranslation_or]
    refine ⟨isInternalSetFormula_or_iff.mpr ⟨ihp.1, ihq.1⟩, ?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_or (hv.mono_carrier hAM) hp.formula hq.formula,
      internalSetEval_or hv ihp.1 ihq.1]
    exact or_congr (ihp.2 A M ε η v hA hAM hv hε hCarrier hAgree)
      (ihq.2 A M ε η v hA hAM hv hε hCarrier hAgree)
  · intro n t p ht hp ih
    refine ⟨translation_ball_formula ht ih.1, ?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_membershipBall (hv.mono_carrier hAM) ht hp.formula,
      translation_ball_eval hA hv hε hCarrier hAgree ht ih.1]
    constructor
    · intro h x hxA hxt
      have hx := h x (hAM _ hxA) hxt
      rw [assignmentPrepend_eq_of_subset hv hxA hAM] at hx
      exact (ih.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mp hx
    · intro h x _hxM hxt
      have hxA := translation_term_value_subset hA hv hε hCarrier hAgree ht x hxt
      rw [assignmentPrepend_eq_of_subset hv hxA hAM]
      exact (ih.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mpr
        (h x hxA hxt)
  · intro n t p ht hp ih
    refine ⟨translation_bex_formula ht ih.1, ?_⟩
    intro A M ε η v hA hAM hv hε hCarrier hAgree
    rw [internalSetEval_membershipBex (hv.mono_carrier hAM) ht hp.formula,
      translation_bex_eval hA hv hε hCarrier hAgree ht ih.1]
    constructor
    · rintro ⟨x, _hxM, hxt, hx⟩
      have hxA := translation_term_value_subset hA hv hε hCarrier hAgree ht x hxt
      rw [assignmentPrepend_eq_of_subset hv hxA hAM] at hx
      exact ⟨x, hxA, hxt, (ih.2 A M ε η _ hA hAM (hv.prepend hxA)
        hε hCarrier hAgree).mp hx⟩
    · rintro ⟨x, hxA, hxt, hx⟩
      refine ⟨x, hAM _ hxA, hxt, ?_⟩
      rw [assignmentPrepend_eq_of_subset hv hxA hAM]
      exact (ih.2 A M ε η _ hA hAM (hv.prepend hxA) hε hCarrier hAgree).mpr hx

/-- Literal target grammar for deterministic carrier translation. -/
theorem IsInternalBoundedFormula.carrierTranslation_formula {X k n p : V}
    (hp : IsInternalBoundedFormula (insert k X) n p) :
    IsInternalSetFormula X n (internalSetCarrierTranslation k p) :=
  hp.carrierTranslation.1

/-- Exact deterministic carrier translation between two set-sized
structures. Neither the larger structure nor the smaller one is required
to satisfy a set theory internally. -/
theorem internalSetEval_carrierTranslation {A M X k n ε η v p : V}
    (hp : IsInternalBoundedFormula (insert k X) n p)
    (hA : IsTransitive A) (hAM : A ⊆ M)
    (hv : IsInternalAssignment A n v) (hε : ε ∈ A ^ X)
    (hCarrier : η ‘ k = A) (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i) :
    InternalSetEval M (insert k X) η v p ↔
      InternalSetEval A X ε v (internalSetCarrierTranslation k p) :=
  hp.carrierTranslation.2 A M ε η v hA hAM hv hε hCarrier hAgree

end
end FFL.FirstOrder.SetTheory

/-! ### NativeFiniteTupleFormula -/

namespace FFL.FirstOrder.SetTheory
section

/-- A uniform parameter-free formula for the graph of the native tuple
constructor of any external arity k. The output is the first variable. -/
def quoteNativeTuple.dfn (k : ℕ) : Semisentence ℒₛₑₜ (k+1) :=
  ∀¹ ((“#0 ∈ #1” : Semisentence ℒₛₑₜ (k+2)) 🡘
    Matrix.disj (fun i : Fin k ↦ ∃¹ (((SetCodeExpr.nat i.val).name.subst ![#0]) ⋏
      kpair.dfn.subst ![#1, #0, Semiterm.bvar i.succ.succ.succ])))

instance quoteNativeTuple.defined {M : Type*} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (k :
  ℕ) :
    Defined (fun e : Fin (k+1) → M ↦ e 0 =
      quoteNativeTuple (e ·.succ)) (quoteNativeTuple.dfn k) := by
  refine ⟨fun e ↦ ?_⟩
  rw [mem_ext_iff]
  simp [quoteNativeTuple.dfn, Matrix.disj_hom_prop, mem_quoteNativeTuple]

end
end FFL.FirstOrder.SetTheory


namespace FFL.FirstOrder.Semiformula

lemma eval_rel₂ {L : Language} {M : Type*} [s : Tarski.Structure L M]
    {ξ : Type*} {n : ℕ} {b : Fin n → M} {f : ξ → M}
    {r : L.Rel 2} {t₁ t₂ : Semiterm L ξ n} :
    Eval (M := M) b f (rel r ![t₁, t₂]) ↔ s.rel r ![t₁.val b f, t₂.val b f] := by
  rw [eval_rel]
  apply iff_of_eq
  congr 1
  funext i
  exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i

lemma eval_nrel₂ {L : Language} {M : Type*} [s : Tarski.Structure L M]
    {ξ : Type*} {n : ℕ} {b : Fin n → M} {f : ξ → M}
    {r : L.Rel 2} {t₁ t₂ : Semiterm L ξ n} :
    Eval (M := M) b f (nrel r ![t₁, t₂]) ↔ ¬ s.rel r ![t₁.val b f, t₂.val b f] := by
  rw [eval_nrel]
  exact not_congr ((eval_rel (M := M) (b := b) (f := f)).symm.trans eval_rel₂)

end FFL.FirstOrder.Semiformula
