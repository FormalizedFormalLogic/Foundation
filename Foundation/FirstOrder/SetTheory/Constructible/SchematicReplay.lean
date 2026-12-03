module

public import Foundation.FirstOrder.LK.Basic
public import Foundation.FirstOrder.SetTheory.Constructible.BoundedSyntax
public import Foundation.FirstOrder.LK.Simplified
public import Foundation.FirstOrder.SetTheory.Constructible.ExpandedLanguage
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelSyntax
public import Foundation.FirstOrder.SetTheory.Constructible.Relativization
public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.HFBoundedProofs
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Substitution
public import Foundation.FirstOrder.SetTheory.Provability.SyntacticOps
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Foundation.FirstOrder.SetTheory.Provability.Tait
public import Foundation.FirstOrder.SetTheory.Provability.TaitAxioms
public import Foundation.FirstOrder.SetTheory.Provability.TaitEquality
public import Foundation.FirstOrder.SetTheory.Provability.ZFProvability
public import Foundation.FirstOrder.Syntax.Classical.Operator
public import Mathlib.Tactic.FinCases

/-!
# Expanded-Language Schematic Proof Replay and Predicate Iteration

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetNativeTupleInstantiation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A tuple at an arbitrary native successor arity is the prepend of its
head to its tail. The tail uses the existing successor-index graph. -/
theorem IsInternalAssignment.exists_prepend {A n b : V} (hn : n ∈ (ω : V))
    (hb : IsInternalAssignment A (succ n) b) :
    ∃ t ∈ A, ∃ v, IsInternalAssignment A n v ∧ b = assignmentPrepend A n t v := by
  let := IsOrdinal.nat hn
  have hzero : (0 : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  have hsucc {i : V} (hi : i ∈ n) : succ i ∈ succ n := by
    let := IsOrdinal.of_mem hi
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hi))
  have hread {i : V} (hi : i ∈ succ n) :=
    range_subset_of_mem_function hb.2 _ (value_mem_range hb.2 hi)
  let v := internalGodelAssignmentTail n b
  have htail : IsInternalAssignment A n v := by
    refine ⟨hn, mem_function.intro ?_ ?_⟩
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_classFunctionRestriction.mp hp
      exact kpair_mem_iff.mpr ⟨hi, hread (hsucc hi)⟩
    · intro i hi
      exact ⟨b ‘ (succ i), kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩, fun y hy ↦
        (kpair_mem_classFunctionRestriction.mp hy).2⟩
  refine ⟨b ‘ (0 : V), hread hzero, v, htail, ?_⟩
  apply function_ext hb.2 (htail.prepend (hread hzero)).2
  intro i hi y hy hiy
  have he := value_eq_of_kpair_mem hb.2 hiy
  apply pair_mem_assignmentPrepend.mpr
  refine ⟨⟨hi, hy⟩, ?_⟩
  rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
  · exact Or.inl ⟨rfl, he.symm⟩
  · exact Or.inr ⟨j, hj, rfl, he.symm.trans (internalGodelAssignmentTail_value hj).symm⟩

/-- Universal elimination for an arbitrary native tuple. Both its arity
and its terms may be nonstandard, and unrelated side formulas are retained. -/
theorem InternalSetTaitProvable.allClosure_elim_terms {T Γ n p b : V}
    (h : InternalSetTaitProvable T (insert (internalSetAllClosure p n) Γ))
    (hp : IsInternalSetFormula (ω : V) n p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    InternalSetTaitProvable T (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p)
      Γ) := by
  let P := fun n : V ↦ ∀ p b : V, IsInternalSetFormula (ω : V) n p →
    b ∈ internalSetTerms (ω : V) (0 : V) ^ n →
    InternalSetTaitProvable T (insert (internalSetAllClosure p n) Γ) →
    InternalSetTaitProvable T (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p) Γ)
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  have hh : ∀ k ∈ (ω : V), P k := by
    apply naturalNumber_induction (P := P) hP
    · intro q a hq ha h0
      rw [internalSetAllClosure_zero] at h0
      rw [internalSetSubst_eq_self hq (D := (ω : V))
        ⟨zero_mem_ω, ha, internalSetFreeIdentityMap_mem_function, subset_refl _,
          fun _ hi ↦ (not_mem_empty hi).elim, fun _ hi ↦ internalSetFreeIdentityMap_value hi⟩]
      exact h0
    · intro k hk ih q a hq ha h1
      rw [internalSetAllClosure_succ_commute q hk] at h1
      obtain ⟨t, ht, v, hv, rfl⟩ := (show IsInternalAssignment (internalSetTerms (ω : V) 0)
        (succ k) a from ⟨ω_succ_closed hk, ha⟩).exists_prepend hk
      exact (ih _ v (isInternalSetFormula_all_iff.mpr ⟨hk, hq⟩) hv.2 h1).all_elim_subst
        hq hv.2 (mem_internalSetTerms.mp ht)
  exact hh n hp.context_mem_omega p b hp hb h

/-- Closing the free variables, then instantiating the resulting bound
variables by b, is exactly the original matrix with the free action b. -/
theorem internalSetSubst_freeClosureBody_terms {k p b : V} (hk : k ∈ (ω : V))
    (hp : IsInternalSetFormula k (0 : V) p) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ k) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetFreeClosureBody p k) =
      internalSetSubst (ω : V) 0 ∅ b p := by
  apply internalSetSubst_comp hp (D₁ := k) (D₂ := ω) (D₃ := k)
  refine ⟨hk, zero_mem_ω, zero_mem_ω, (IsInternalAssignment.empty _).2,
    internalSetFreeClosureMap_mem_function hk,
    hb, internalSetFreeIdentityMap_mem_function, (IsInternalAssignment.empty _).2, hb,
    subset_refl _, empty_subset _, subset_refl _, fun _ hi ↦ (not_mem_empty hi).elim, ?_⟩
  intro i hi
  rw [internalSetFreeClosureMap_value hi, internalSetTermSubst_bvar]

/-- A recognized universal closure can therefore be used with any tuple
of open terms indexed by its native free-name bound. -/
theorem IsInternalSetUnivClosure.elim_terms {T Γ p q k b : V} (hq : IsInternalSetUnivClosure q p)
    (hk : IsInternalSetLeastFreeBound (0 : V) p k)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ k) (h : InternalSetTaitProvable T (insert q Γ)) :
    InternalSetTaitProvable T (insert (internalSetSubst (ω : V) 0 ∅ b p) Γ) := by
  have he : q = internalSetAllClosure (internalSetFreeClosureBody p k) k := hq.unique ⟨k, hk, rfl⟩
  rw [he] at h
  exact (internalSetSubst_freeClosureBody_terms hk.1 hk.2.1 hb) ▸
    h.allClosure_elim_terms ((hk.2.1.freeClosureBody hk.1).mono_free (empty_subset _)) hb

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetPredicateCalls -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Apply a native relation body to terms by simultaneous substitution, not
by evaluating a truth predicate. The only external bound is the number of arguments. -/
noncomputable def internalSetPredicateCall {r : ℕ} (X n p : V) (v : Fin r → V) : V :=
  internalSetSubst X n (quoteInternalAssignment (internalSetTerms X n) v) ∅ p

theorem IsInternalSetFormula.predicateCall {r : ℕ} {X n p : V} {v : Fin r → V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) (hn : n ∈ (ω : V))
    (hv : ∀ i, IsInternalSetTerm X n (v i)) :
    IsInternalSetFormula X n (internalSetPredicateCall X n p v) :=
  hp.subst hn (quoteInternalAssignment_valid v (fun i ↦ mem_internalSetTerms.mpr (hv i))).2
    (IsInternalAssignment.empty _).2

/-- The capture-avoidance square for an atomic predicate call. At any
native binder depth, rewriting the application is literally application
to the rewritten arguments, even when the body has nonstandard depth.
The lifted state's target context and the new tuple's context need not
be definitionally equal. -/
theorem internalSetSubstAt_predicateCall {r : ℕ} {X n p Z m b f k l : V} {v w : Fin r → V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) (hn : n ∈ (ω : V))
    (hk : k ∈ (ω : V)) (hM : internalSetSubstContextAt Z m b f k ∈ (ω : V))
    (hl : l ∈ (ω : V)) (hv : ∀ i, IsInternalSetTerm X n (v i))
    (hw : ∀ i, IsInternalSetTerm Z l (w i))
    (hb : internalSetSubstBoundAt Z m b f k ∈
      internalSetTerms Z (internalSetSubstContextAt Z m b f k) ^ n)
    (hf : internalSetSubstFreeAt Z m b f k ∈
      internalSetTerms Z (internalSetSubstContextAt Z m b f k) ^ X)
    (h : ∀ i, internalSetTermSubst (internalSetSubstBoundAt Z m b f k)
      (internalSetSubstFreeAt Z m b f k) (v i) = w i) :
    internalSetSubstAt Z m b f k (internalSetPredicateCall X n p v) =
      internalSetPredicateCall Z l p w := by
  have hV i := mem_internalSetTerms.mpr (hv i)
  have hW i := mem_internalSetTerms.mpr (hw i)
  unfold internalSetPredicateCall internalSetSubst
  apply internalSetSubstAt_comp (D₁ := (∅ : V)) (D₂ := X) (D₃ :=
    (∅ : V)) hp zero_mem_ω hk zero_mem_ω
  simp only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero]
  refine ⟨hn, hM, hl, (quoteInternalAssignment_valid v hV).2, (IsInternalAssignment.empty _).2,
    hb, hf, (quoteInternalAssignment_valid w hW).2, (IsInternalAssignment.empty _).2,
    subset_refl _, subset_refl _, subset_refl _, ?_, fun _ hx ↦ (not_mem_empty hx).elim⟩
  intro j hj
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin r j).mp hj
  exact (congrArg _ (quoteInternalAssignment_value v hV i)).trans
    ((h i).trans (quoteInternalAssignment_value w hW i).symm)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSatisfactionRecursion -/

namespace FFL.FirstOrder.SetTheory
section

/-- Tarski clauses for a graph of truth assignments. The guard on assignments
is needed even for the truth constant when the carrier is empty. -/
def internalSetTarskiLaws (F : Semisentence ℒₛₑₜ 5) : Sentence ℒₛₑₜ := f“
  ∀ A X E n, n ∈ !isω → ∀ v ∈ !function.dfn A n,
    (∀ r ∈ !((SetCodeExpr.nat 2).name), ∀ t u,
      !IsInternalSetTerm.dfn X n t → !IsInternalSetTerm.dfn X n u →
      ((v ∈ !F A X E (!internalSetRel.dfn r t u) ↔ !InternalSetAtomicTruth.dfn E v r t u) ∧
       (v ∈ !F A X E (!internalSetNRel.dfn r t u) ↔ ¬ !InternalSetAtomicTruth.dfn E v r t u))) ∧
    (v ∈ !F A X E (!internalSetVerum.dfn) ∧ v ∉ !F A X E (!internalSetFalsum.dfn)) ∧
    (∀ p q, !IsInternalSetFormula.dfn X n p → !IsInternalSetFormula.dfn X n q →
      ((v ∈ !F A X E (!internalSetAnd.dfn p q) ↔ (v ∈ !F A X E p ∧ v ∈ !F A X E q)) ∧
       (v ∈ !F A X E (!internalSetOr.dfn p q) ↔ (v ∈ !F A X E p ∨ v ∈ !F A X E q)))) ∧
    (∀ p, !IsInternalSetFormula.dfn X (!succ.dfn n) p →
      ((v ∈ !F A X E (!internalSetAll.dfn p) ↔ ∀ x ∈ A, !assignmentPrepend.dfn A n x v ∈
        !F A X E p) ∧
       (v ∈ !F A X E (!internalSetExs.dfn p) ↔ ∃ x ∈ A, !assignmentPrepend.dfn A n x v ∈
         !F A X E p)))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Relativized to typed formulas and admissible assignments, so no condition
on unrelated sets returned by a candidate implementation is needed. -/
def IsInternalSetTarskiEvaluation (F : V → V → V → V → V) : Prop :=
  ∀ A X E n v : V, IsInternalAssignment A n v →
    (∀ r ∈ (2 : V), ∀ t u : V, IsInternalSetTerm X n t → IsInternalSetTerm X n u →
      ((v ∈ F A X E (internalSetRel r t u) ↔ InternalSetAtomicTruth E v r t u) ∧
       (v ∈ F A X E (internalSetNRel r t u) ↔ ¬ InternalSetAtomicTruth E v r t u))) ∧
    (v ∈ F A X E internalSetVerum ∧ v ∉ F A X E internalSetFalsum) ∧
    (∀ p q : V, IsInternalSetFormula X n p → IsInternalSetFormula X n q →
      ((v ∈ F A X E (internalSetAnd p q) ↔ v ∈ F A X E p ∧ v ∈ F A X E q) ∧
       (v ∈ F A X E (internalSetOr p q) ↔ v ∈ F A X E p ∨ v ∈ F A X E q))) ∧
    (∀ p : V, IsInternalSetFormula X (succ n) p →
      ((v ∈ F A X E (internalSetAll p) ↔ ∀ x ∈ A, assignmentPrepend A n x v ∈ F A X E p) ∧
       (v ∈ F A X E (internalSetExs p) ↔ ∃ x ∈ A, assignmentPrepend A n x v ∈ F A X E p)))

theorem models_internalSetTarskiLaws (Φ : Semisentence ℒₛₑₜ 5) (F : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] F via Φ] :
    V↓[ℒₛₑₜ] ⊧ internalSetTarskiLaws Φ ↔ IsInternalSetTarskiEvaluation F := by
  have hAtom (e : Fin 10 → V) :
      V ⊧/e (InternalSetAtomicTruth.dfn.nestFormulae
        ![“#0 = #8”, “#0 = #5”, “#0 = #3”, “#0 = #2”, “#0 = #1”]) ↔
        InternalSetAtomicTruth (e 7) (e 4) (e 2) (e 1) (e 0) := by
    rw [Semiformula.eval_nestFormulae_of_eq ![e 7, e 4, e 2, e 1,
      e 0] (by simp [Fin.forall_fin_succ])]
    simp
  suffices
      (∀ A X E n : V, n ∈ (ω : V) → ∀ v ∈ A ^ n,
        (∀ r, r ∈ (2 : V) → ∀ t u, IsInternalSetTerm X n t → IsInternalSetTerm X n u →
          (v ∈ F A X E (internalSetRel r t u) ↔ InternalSetAtomicTruth E v r t u) ∧
          (v ∈ F A X E (internalSetNRel r t u) ↔ ¬ InternalSetAtomicTruth E v r t u)) ∧
        (v ∈ F A X E internalSetVerum ∧ v ∉ F A X E internalSetFalsum) ∧
        (∀ p q, IsInternalSetFormula X n p → IsInternalSetFormula X n q →
          (v ∈ F A X E (internalSetAnd p q) ↔ v ∈ F A X E p ∧ v ∈ F A X E q) ∧
          (v ∈ F A X E (internalSetOr p q) ↔ v ∈ F A X E p ∨ v ∈ F A X E q)) ∧
        (∀ p, IsInternalSetFormula X (succ n) p →
          (v ∈ F A X E (internalSetAll p) ↔ ∀ x ∈ A, assignmentPrepend A n x v ∈ F A X E p) ∧
          (v ∈ F A X E (internalSetExs p) ↔ ∃ x ∈ A, assignmentPrepend A n x v ∈ F A X E p))) ↔
      IsInternalSetTarskiEvaluation F by
    simpa [internalSetTarskiLaws, models_iff, hAtom] using this
  constructor
  · intro h A X E n v hv
    exact h A X E n hv.1 v hv.2
  · intro h A X E n hn v hv
    exact h A X E n v ⟨hn, hv⟩

theorem isInternalSetTarskiEvaluation_truthAssignments :
    IsInternalSetTarskiEvaluation (internalSetTruthAssignments (V := V)) := by
  intro A X E n v hv
  exact ⟨fun _ hr _ _ ht hu ↦
      ⟨internalSetEval_rel hv hr ht hu, internalSetEval_nrel hv hr ht hu⟩,
    ⟨internalSetEval_verum hv, internalSetEval_falsum A X E v⟩,
    fun _ _ hp hq ↦ ⟨internalSetEval_and hv hp hq, internalSetEval_or hv hp hq⟩,
    fun _ hp ↦ ⟨internalSetEval_all hv hp, internalSetEval_exs hv hp⟩⟩

theorem zf_proves_internalSetEval_tarskiLaws :
    𝗭𝗙 ⊢ internalSetTarskiLaws internalSetTruthAssignments.dfn := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact (models_internalSetTarskiLaws _ internalSetTruthAssignments).mpr
    isInternalSetTarskiEvaluation_truthAssignments

/-- Characterization by the eight typed clauses. The induction runs on the
model's own syntax, not on an external list of standard formulas. -/
theorem IsInternalSetTarskiEvaluation.agrees {F : V → V → V → V → V}
    (h : IsInternalSetTarskiEvaluation F) (hF : ℒₛₑₜ-function₄[V] F)
    {A X E n v p : V} (hp : IsInternalSetFormula X n p) (hv : IsInternalAssignment A n v) :
    v ∈ F A X E p ↔ InternalSetEval A X E v p := by
  let := hF
  let G := F A X E
  let : ℒₛₑₜ-function₁[V] G := Language.DefinableFunction₄.comp (F := F)
    (.const A) (.const X) (.const E) (.projection 0)
  suffices ∀ v : V, IsInternalAssignment A n v → (v ∈ G p ↔
    InternalSetEval A X E v p) from this v hv
  refine IsInternalSetFormula.induction (fun n p ↦ ∀ v : V, IsInternalAssignment A n v →
    (v ∈ G p ↔ InternalSetEval A X E v p))
    (by
      apply Language.Definable.all
      apply Language.Definable.imp
      · zdef
      apply Language.Definable.biconditional
      · zdef
      · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const A) (.const X) (.const E)
          (.projection 0) (.projection 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u _ hr ht hu v hv
    exact ((h A X E n v hv).1 r hr t u ht hu).1.trans (internalSetEval_rel hv hr ht hu).symm
  · intro n r t u _ hr ht hu v hv
    exact ((h A X E n v hv).1 r hr t u ht hu).2.trans (internalSetEval_nrel hv hr ht hu).symm
  · intro n _ v hv
    exact iff_of_true (h A X E n v hv).2.1.1 (internalSetEval_verum hv)
  · intro n _ v hv
    exact iff_of_false (h A X E n v hv).2.1.2 (internalSetEval_falsum A X E v)
  · intro n p q hp hq ih jh v hv
    exact (((h A X E n v hv).2.2.1 p q hp hq).1.trans (and_congr (ih v hv) (jh v hv))).trans
      (internalSetEval_and hv hp hq).symm
  · intro n p q hp hq ih jh v hv
    exact (((h A X E n v hv).2.2.1 p q hp hq).2.trans (or_congr (ih v hv) (jh v hv))).trans
      (internalSetEval_or hv hp hq).symm
  · intro n p _ hp ih v hv
    apply ((h A X E n v hv).2.2.2 p hp).1.trans
    rw [internalSetEval_all hv hp]
    exact forall_congr' fun x ↦ forall_congr' fun hx ↦ ih _ (hv.prepend hx)
  · intro n p _ hp ih v hv
    apply ((h A X E n v hv).2.2.2 p hp).2.trans
    rw [internalSetEval_exs hv hp]
    exact exists_congr fun x ↦ and_congr_right fun hx ↦ ih _ (hv.prepend hx)

theorem nativeZFProvable_internalSetEval_tarskiLaws :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V)
      (internalSetTarskiLaws internalSetTruthAssignments.dfn)) :=
  internalSetZFProvable_of_provable zf_proves_internalSetEval_tarskiLaws

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSchemaQuotationWithNames -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

open SetSyntaxQuotation
open InternalSetFormulaTemplate

/-- A fixed tuple of bound indices does not depend on the chosen coding of
free names. Neither injectivity nor external standardness of c is needed. -/
theorem internalSetBoundRename_quoteFormulaWithNames {ξ : Type*} {n m : ℕ}
    (σ : Fin n → Fin m) (c : ξ → V) (hc : ∀ i, c i ∈ (ω : V)) (φ : Semiformula ℒₛₑₜ ξ n) :
    internalSetBoundRename σ (quoteFormula setFuncCode setRelCode c φ) =
      quoteFormula setFuncCode setRelCode c
        (Rew.subst (fun i ↦ (.bvar (σ i) : Semiterm ℒₛₑₜ ξ m)) ▹ φ) := by
  let R := Rew.subst (fun i ↦ (.bvar (σ i) : Semiterm ℒₛₑₜ ξ m))
  have hR : IsInternalSetRewQuotation (ω : V) (ω : V) (m : V) c c R
      (internalSetBoundRenamingMap σ) internalSetFreeIdentityMap := by
    refine ⟨hc, internalSetBoundRenamingMap_mem_function σ,
      internalSetFreeIdentityMap_mem_function_context (ofNat_mem_ω m), ?_, ?_⟩
    · intro i
      simpa only [R, Rew.subst_bvar,
        quoteSetTerm_bvar] using internalSetBoundRenamingMap_value (V := V) σ i
    · intro i
      rw [internalSetFreeIdentityMap_value (hc i)]
      rfl
  exact internalSetSubst_quoteFormula c c R (ofNat_mem_ω m) hR φ

/-- Constructing the native matrix commutes with arbitrary reindexing of
the free variables in an external template operand. The resulting code can
use nonstandard native natural names or identify several distinct names. -/
theorem InternalSetFormulaTemplate.quoteFormulaWithNames {n m} (a : InternalSetFormulaTemplate n m)
    (c : ℕ → V) (hc : ∀ i, c i ∈ (ω : V)) (φ : Semiproposition ℒₛₑₜ n) :
    a.nativeValue (SetSyntaxQuotation.quoteFormula setFuncCode setRelCode c φ) =
      SetSyntaxQuotation.quoteFormula setFuncCode setRelCode c (a.instantiate φ) := by
  induction a with
  | rel r i j => simp [nativeValue, instantiate, internalSetRel, internalSetBvar]
  | hole σ => exact internalSetBoundRename_quoteFormulaWithNames σ c hc φ
  | neg a ih => simp only [nativeValue, instantiate, ih, internalSetNeg_quoteFormula]
  | and a b ih jh => simp only [nativeValue, instantiate, quoteSetFormula_and, ih, jh]
  | or a b ih jh => simp only [nativeValue, instantiate, quoteSetFormula_or, ih, jh]
  | all a ih => simp only [nativeValue, instantiate, quoteSetFormula_all, ih]
  | exs a ih => simp only [nativeValue, instantiate, quoteSetFormula_exs, ih]

theorem internalSetSeparationMatrix_quoteFormulaWithNames
    (c : ℕ → V) (hc : ∀ i, c i ∈ (ω : V)) (φ : Semiproposition ℒₛₑₜ 1) :
    internalSetSeparationMatrix (quoteFormula setFuncCode setRelCode c φ) =
      quoteFormula setFuncCode setRelCode c (separationTemplate.instantiate φ) :=
  separationTemplate.quoteFormulaWithNames c hc φ

theorem internalSetReplacementMatrix_quoteFormulaWithNames
    (c : ℕ → V) (hc : ∀ i, c i ∈ (ω : V)) (φ : Semiproposition ℒₛₑₜ 2) :
    internalSetReplacementMatrix (quoteFormula setFuncCode setRelCode c φ) =
      quoteFormula setFuncCode setRelCode c (replacementTemplate.instantiate φ) :=
  replacementTemplate.quoteFormulaWithNames c hc φ

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSchematicProofReplay -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A hygienic syntactic interpretation of a proof language in the native
set calculus. The atomic clauses may be arbitrary native formula codes,
not necessarily quotations; shift, opening and substitution specify
exactly the compatibility with eigenvariables needed to replay a proof. -/
structure NativeSetProofInterpretation (L : Language) (V : Type*) [SetStructure V]
    [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] where
  formula : {n : ℕ} → Semiproposition L n → V
  term : SyntacticTerm L → V
  open_formula (φ : Proposition L) : IsInternalSetOpenFormula (formula φ)
  open_term (t : SyntacticTerm L) : IsInternalSetTerm (ω : V) (0 : V) (term t)
  map_neg (φ : Proposition L) : formula (∼φ) = internalSetNeg (formula φ)
  map_verum : formula (⊤ : Proposition L) = internalSetVerum
  map_and (φ ψ : Proposition L) : formula (φ ⋏ ψ) = internalSetAnd (formula φ) (formula ψ)
  map_or (φ ψ : Proposition L) : formula (φ ⋎ ψ) = internalSetOr (formula φ) (formula ψ)
  map_all (φ : Semiproposition L 1) : formula (∀¹ φ) = internalSetAll (formula φ)
  map_exs (φ : Semiproposition L 1) : formula (∃¹ φ) = internalSetExs (formula φ)
  map_shift (φ : Proposition L) : formula (Rewriting.shift φ) =
    internalSetSyntacticShift (formula φ)
  map_free (φ : Semiproposition L 1) : formula (Rewriting.free φ) =
    internalSetSyntacticFree (formula φ)
  map_subst (φ : Semiproposition L 1) (t : SyntacticTerm L) :
    formula (φ/[t]) = internalSetSyntacticSubst (term t) (formula φ)

namespace NativeSetProofInterpretation
variable {L : Language} (I : NativeSetProofInterpretation L V)

/-- Map each member of an external finite sequent independently.
Distinct source formulas may have identical images. -/
noncomputable def sequent (Γ : Finset (Proposition L)) : V := quoteInternalFiniteSet I.formula Γ

@[simp] theorem mem_sequent {Γ : Finset (Proposition L)} {p : V} :
    p ∈ I.sequent Γ ↔ ∃ φ ∈ Γ, p = I.formula φ := mem_quoteInternalFiniteSet

theorem map_mem {Γ : Finset (Proposition L)} {φ : Proposition L} (hφ : φ ∈ Γ) :
    I.formula φ ∈ I.sequent Γ := I.mem_sequent.mpr ⟨φ, hφ, rfl⟩

theorem isSequent (Γ : Finset (Proposition L)) : IsInternalSetSequent (I.sequent Γ) := by
  refine ⟨quoteInternalFiniteSet_isFinite _ _, ?_⟩
  rintro p hp
  obtain ⟨φ, _, rfl⟩ := I.mem_sequent.mp hp
  exact I.open_formula φ

variable [L.DecidableEq]

@[simp] theorem sequent_insert (φ : Proposition L) (Γ : Finset (Proposition L)) :
    I.sequent (insert φ Γ) = insert (I.formula φ) (I.sequent Γ) :=
      quoteInternalFiniteSet_insert _ _ _

theorem sequent_shift (Γ : Finset (Proposition L)) :
    I.sequent (Γ.image Rewriting.shift) = internalSetShiftSequent (I.sequent Γ) := by
  ext p
  simp only [mem_sequent, Finset.mem_image, mem_internalSetShiftSequent]
  constructor
  · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    exact ⟨I.formula φ, ⟨φ, hφ, rfl⟩, I.map_shift φ⟩
  · rintro ⟨_, hp, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := hp
    exact ⟨Rewriting.shift φ, ⟨φ, hφ, rfl⟩, (I.map_shift φ).symm⟩

/-- Replay an external proof as an actual native proof, using arbitrary
native proofs for the translated theory axioms. Induction is over the
given derivation, never over the depth of the inserted predicate. -/
theorem replay {S : Theory L} {T : V} {Γ : Finset (Proposition L)}
    (hS : ∀ θ ∈ S, InternalSetTaitProvable T ({I.formula (θ : Proposition L)} : V))
    (d : LK2.Derivation S Γ) : InternalSetTaitProvable T (I.sequent Γ) := by
  induction d with
  | closed Γ φ hφ hn =>
    exact internalSetTaitProvable_closed (I.isSequent _) (I.map_mem hφ) (I.map_neg φ ▸ I.map_mem hn)
  | @axm Γ φ hAx hφ =>
    exact (hS _ hAx).weaken (I.isSequent _) (fun x hx ↦ (mem_singleton_iff.mp hx) ▸ I.map_mem hφ)
  | @verum Γ ht =>
    exact internalSetTaitProvable_verum (I.isSequent _) (I.map_verum ▸ I.map_mem ht)
  | @and Γ φ ψ ha _ _ hφ hψ =>
    rw [sequent_insert] at hφ hψ
    exact hφ.and_rule hψ (I.isSequent _) (I.map_and φ ψ ▸ I.map_mem ha)
  | @or Γ φ ψ ho _ h =>
    simp only [sequent_insert] at h
    exact h.or_rule (I.isSequent _) (I.map_or φ ψ ▸ I.map_mem ho)
  | @all Γ φ ha _ h =>
    rw [sequent_insert, sequent_shift, I.map_free] at h
    exact h.all_rule (I.isSequent _) (I.map_all φ ▸ I.map_mem ha)
  | @exs Γ φ he t _ h =>
    rw [sequent_insert, I.map_subst] at h
    exact h.exs_rule (I.isSequent _) (I.map_exs φ ▸ I.map_mem he) (I.open_term t)
  | @wk Δ Γ _ hSub h =>
    apply h.weaken (I.isSequent _)
    intro x hx
    obtain ⟨φ, hφ, rfl⟩ := I.mem_sequent.mp hx
    exact I.map_mem (hSub hφ)
  | @shift Γ _ h =>
    rw [sequent_shift]
    exact h.shift
  | @cut Γ φ _ _ hp hn =>
    rw [sequent_insert] at hp hn
    rw [I.map_neg] at hn
    exact hp.cut hn (I.isSequent _) (I.open_formula φ)

theorem replay_singleton {S : Theory L} {T : V} {φ : Proposition L}
    (hS : ∀ θ ∈ S, InternalSetTaitProvable T ({I.formula (θ : Proposition L)} : V))
    (hφ : Nonempty (S ⊢₂! φ)) : InternalSetTaitProvable T ({I.formula φ} : V) := by
  have he : I.sequent {φ} = ({I.formula φ} : V) := by ext; simp
  exact he ▸ I.replay hS hφ.some

/-- Plug the interpretation into a proof given in the ordinary theory API.
In particular the source language can contain an auxiliary predicate; the
target proof uses only the native language of sets. -/
theorem replay_theorem {S : Theory L} {T : V} {σ : Sentence L}
    (hS : ∀ θ ∈ S, InternalSetTaitProvable T ({I.formula (θ : Proposition L)} : V))
    (hσ : S ⊢ σ) : InternalSetTaitProvable T ({I.formula (σ : Proposition L)} : V) :=
  I.replay_singleton hS (provable_iff_derivable2.mp hσ)

end NativeSetProofInterpretation
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardedTupleInstantiation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Eliminate one interpreted binder. The proof that the witness is in
the interpreted domain is allowed to use the same side assumptions. -/
theorem InternalSetTaitProvable.guarded_all_elim_term {T Γ G p t : V}
    (h : InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetAll p)) Γ))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (ht : IsInternalSetTerm (ω : V) 0 t)
    (htG : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t G) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetSyntacticSubst t p))
      Γ) := by
  rw [internalSetRelativize_all] at h
  have hG' := hG.mono_free (empty_subset (ω : V))
  have h1 := h.all_elim_context (isInternalSetFormula_or_iff.mpr ⟨hG'.neg, hp.relativize hG'⟩) ht
  have heq : internalSetSyntacticSubst t (internalSetOr (internalSetNeg G) (internalSetRelativize
    G p)) =
      internalSetOr (internalSetSyntacticSubst t (internalSetNeg G))
        (internalSetSyntacticSubst t (internalSetRelativize G p)) :=
          internalSetSubstAt_or zero_mem_ω
  rw [heq, internalSetSyntacticSubst_neg t hG', internalSetSyntacticSubst_relativize hp hG ht] at h1
  exact h1.modusPonens_context htG

/-- Apply a relativized universal closure to any native tuple of terms for
which the domain guards have been proved. There is no need for a chosen
sequence of proofs: only the guard used at the current step is read. -/
theorem InternalSetTaitProvable.allClosure_elim_guarded_terms {T Γ n G p b : V}
    (h : InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetAllClosure p n)) Γ))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula (ω : V) n p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hts : ∀ i ∈ n, InternalSetTaitProvable T (insert (internalSetSyntacticSubst (b ‘ i) G) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRelativize G
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p)) Γ) := by
  let P := fun n : V ↦ ∀ p b : V, IsInternalSetFormula (ω : V) n p →
    b ∈ internalSetTerms (ω : V) (0 : V) ^ n →
    (∀ i ∈ n, InternalSetTaitProvable T (insert (internalSetSyntacticSubst (b ‘ i) G) Γ)) →
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetAllClosure p n)) Γ) →
    InternalSetTaitProvable T (insert (internalSetRelativize G
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p)) Γ)
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  have hh : ∀ k ∈ (ω : V), P k := by
    apply naturalNumber_induction (P := P) hP
    · intro q a hq ha _ h0
      rw [internalSetAllClosure_zero] at h0
      rw [internalSetSubst_eq_self hq (D := (ω : V))
        ⟨zero_mem_ω, ha, internalSetFreeIdentityMap_mem_function, subset_refl _,
          fun _ hi ↦ (not_mem_empty hi).elim, fun _ hi ↦ internalSetFreeIdentityMap_value hi⟩]
      exact h0
    · intro k hk ih q a hq ha hTerms h1
      let := IsOrdinal.nat hk
      obtain ⟨t, ht, v, hv, rfl⟩ := (show IsInternalAssignment (internalSetTerms (ω : V) 0)
        (succ k) a from ⟨ω_succ_closed hk, ha⟩).exists_prepend hk
      have hHead := hTerms (0 : V) (IsOrdinal.empty_mem_iff_nonempty.mpr ⟨k, mem_succ_self k⟩)
      rw [assignmentPrepend_zero hv ht] at hHead
      have hTail (i : V) (hi : i ∈ k) := by
        let := IsOrdinal.of_mem hi
        have hh := hTerms (succ i) (mem_succ_iff.mpr (IsOrdinal.subset_iff.mp
          (Ordinal.subset_succ_iff.mpr hi)))
        rw [assignmentPrepend_succ hv ht hi] at hh
        exact hh
      rw [internalSetAllClosure_succ_commute q hk] at h1
      have hAll := isInternalSetFormula_all_iff.mpr ⟨hk, hq⟩
      have h1' := ih _ v hAll hv.2 hTail h1
      let s := internalSetSubstAt (ω : V) 0 v internalSetFreeIdentityMap (1 : V) q
      have heq : internalSetSubst (ω : V) 0 v internalSetFreeIdentityMap (internalSetAll q) =
          internalSetAll s := internalSetSubstAt_all zero_mem_ω
      have hSub := hAll.subst zero_mem_ω hv.2 internalSetFreeIdentityMap_mem_function
      rw [heq] at h1' hSub
      have hElim := h1'.guarded_all_elim_term hG (isInternalSetFormula_all_iff.mp hSub).2
        (mem_internalSetTerms.mp ht) hHead
      have he : internalSetSyntacticSubst t s =
          internalSetSubst (ω : V) 0 (internalSetBoundCons k t v) internalSetFreeIdentityMap q :=
        internalSetSyntacticSubst_substBody hq hv.2 (mem_internalSetTerms.mp ht)
      rw [he] at hElim
      exact hElim
  exact hh n hp.context_mem_omega p b hp hb hts h

/-- Apply a closed interpreted axiom at a tuple of new, possibly
nonstandard parameters, retaining all guard proofs in the same context. -/
theorem IsInternalSetUnivClosure.elim_guarded_terms {T Γ G p q k b : V}
    (hq : IsInternalSetUnivClosure q p) (hk : IsInternalSetLeastFreeBound (0 : V) p k)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ k)
    (h : InternalSetTaitProvable T (insert (internalSetRelativize G q) Γ))
    (hts : ∀ i ∈ k, InternalSetTaitProvable T (insert (internalSetSyntacticSubst (b ‘ i) G) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetSubst (ω : V) 0 ∅ b
      p)) Γ) := by
  rw [hq.unique (show IsInternalSetUnivClosure (internalSetAllClosure (internalSetFreeClosureBody
    p k) k) p from ⟨k, hk, rfl⟩)] at h
  have hi := h.allClosure_elim_guarded_terms hG
    ((hk.2.1.freeClosureBody hk.1).mono_free (empty_subset _)) hb hts
  rwa [internalSetSubst_freeClosureBody_terms hk.1 hk.2.1 hb] at hi

/-- A native prefix of variable guards supplies all tuple guards when the
tuple uses only names below this prefix. Repetitions in the tuple are harmless. -/
theorem IsInternalSetUnivClosure.elim_guarded_terms_in_prefix {T G p q k b j : V}
    (hq : IsInternalSetUnivClosure q p) (hk : IsInternalSetLeastFreeBound (0 : V) p k)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ k)
    (hj : j ∈ (ω : V)) (hbj : ∀ i ∈ k, ∃ l ∈ j, b ‘ i = internalSetFvar l)
    (h : InternalSetTaitProvable T ({internalSetRelativize G q} : V)) :
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetSubst (ω : V) 0 ∅ b p))
      (internalSetGuardPrefix G j)) := by
  have hΓ := internalSetGuardPrefix_sequent hG hj
  have hWeak := h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent))
    (fun x hx ↦ mem_insert.mpr (Or.inl (mem_singleton_iff.mp hx)))
  apply hq.elim_guarded_terms hk hG hb hWeak
  intro i hi
  obtain ⟨l, hl, he⟩ := hbj i hi
  rw [he]
  have ht : IsInternalSetTerm (ω : V) 0 (internalSetFvar l) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, IsOrdinal.ω.transitive j hj l hl⟩
  exact internalSetTaitProvable_closed
    (hΓ.insert ((hG.mono_free (empty_subset _)).syntacticSubst ht))
    (mem_insert.mpr (Or.inl rfl)) (mem_insert.mpr (Or.inr (internalSetGuardAt_mem_guardPrefix G
      hl)))

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetZFOpenSchemaProofs -/

namespace FFL.FirstOrder.SetTheory
section

/-- Recognize the open matrices of the two ZF schemas before taking their
universal closure. The body is an arbitrary internal formula code. -/
def IsInternalSetZFSchemaMatrix.dfn : Semisentence ℒₛₑₜ 1 := f“m.
  (∃ p, !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat 1).name)) p ∧
    !internalSetSeparationMatrix.dfn m p) ∨
  (∃ p, !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat 2).name)) p ∧
    !internalSetReplacementMatrix.dfn m p)”

/-- A single sentence covering both raw matrices and every native
simultaneous substitution for their finite tuple of free variables. -/
def internalSetZFOpenSchemaProofs : Sentence ℒₛₑₜ := f“
  ∀ m, !IsInternalSetZFSchemaMatrix.dfn m →
    !InternalSetZFProvable.dfn m ∧
    (∀ k, !IsInternalSetLeastFreeBound.dfn (!isEmpty) m k →
      ∀ b ∈ !function.dfn (!internalSetTerms.dfn (!isω) (!isEmpty)) k,
        !InternalSetZFProvable.dfn
          (!internalSetSubstPackedAt.dfn (!kpair.dfn (!isω) (!kpair.dfn (!isEmpty) (!kpair.dfn
            (!isEmpty) b))) (!isEmpty) m))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def IsInternalSetZFSchemaMatrix (m : V) : Prop :=
  (∃ p, IsInternalSetFormula (ω : V) (1 : V) p ∧ m = internalSetSeparationMatrix p) ∨
  ∃ p, IsInternalSetFormula (ω : V) (2 : V) p ∧ m = internalSetReplacementMatrix p

instance IsInternalSetZFSchemaMatrix.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetZFSchemaMatrix via IsInternalSetZFSchemaMatrix.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetZFSchemaMatrix.dfn, IsInternalSetZFSchemaMatrix]⟩

theorem IsInternalSetZFSchemaMatrix.openFormula {m : V} (hm : IsInternalSetZFSchemaMatrix m) :
    IsInternalSetOpenFormula m := by
  rcases hm with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact hp.separationMatrix
  · exact hp.replacementMatrix

/-- The theory contains the closed axiom, not the matrix with its free
variables. This distinction matters when interpreting it in the checker. -/
theorem IsInternalSetZFSchemaMatrix.closure_mem_zf {m q : V} (hm : IsInternalSetZFSchemaMatrix m)
    (hq : IsInternalSetUnivClosure q m) : q ∈ (internalSetZFAxioms : V) := by
  apply mem_internalSetZFAxioms.mpr
  rcases hm with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact .inr (.inl ⟨p, hp, hq⟩)
  · exact .inr (.inr ⟨p, hp, hq⟩)

/-- Apply a native ambient schema axiom to arbitrary terms, including
nonstandard names and repetitions, by ordinary Tait universal elimination. -/
theorem IsInternalSetZFSchemaMatrix.zfProvable_subst {m k b : V} (hm :
  IsInternalSetZFSchemaMatrix m)
    (hk : IsInternalSetLeastFreeBound (0 : V) m k)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ k) :
    InternalSetZFProvable (internalSetSubst (ω : V) 0 ∅ b m) := by
  obtain ⟨q, hq, _⟩ := hm.openFormula.existsUnique_univClosure
  have hAx : InternalSetTaitProvable (internalSetZFAxioms : V) ({q} : V) :=
    internalSetTaitProvable_axiom
      (isInternalSetSequent_singleton_iff.mpr (hq.sentence.mono_free (empty_subset _)))
      (by simp) (hm.closure_mem_zf hq)
  have hAx' : InternalSetTaitProvable (internalSetZFAxioms : V) (insert q ∅) := by
    simpa only [insert_empty_eq] using hAx
  simpa only [insert_empty_eq, InternalSetZFProvable] using hq.elim_terms hk hb hAx'

theorem IsInternalSetZFSchemaMatrix.zfProvable {m : V} (hm : IsInternalSetZFSchemaMatrix m) :
    InternalSetZFProvable m := by
  obtain ⟨k, hk, _⟩ := hm.openFormula.existsUnique_leastFreeBound
  let b := internalSetFiniteFreeIdentityMap k
  have hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ k :=
    internalSetFiniteFreeIdentityMap_mem_function zero_mem_ω (fun i hi ↦
      IsOrdinal.ω.transitive k hk.1 i hi)
  have hId : internalSetSubst (ω : V) 0 ∅ b m = m := by
    apply internalSetSubst_eq_self hk.2.1 (D := k)
    exact ⟨zero_mem_ω, (IsInternalAssignment.empty _).2, hb, subset_refl _,
      fun _ hi ↦ (not_mem_empty hi).elim, fun _ hi ↦ internalSetFiniteFreeIdentityMap_value hi⟩
  exact hId ▸ hm.zfProvable_subst hk hb

/-- ZF proves this uniformly for its own native predicates and matrices.
No relativization to the proper class L is asserted here. -/
theorem zf_proves_internalSetZFOpenSchemaProofs : 𝗭𝗙 ⊢ internalSetZFOpenSchemaProofs := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  suffices ∀ m : M, IsInternalSetZFSchemaMatrix m →
      InternalSetZFProvable m ∧
        ∀ k : M, IsInternalSetLeastFreeBound (∅ : M) m k →
          ∀ b ∈ internalSetTerms (ω : M) (∅ : M) ^ k,
            InternalSetZFProvable
              (internalSetSubstPackedAt ⟨(ω : M), ⟨(∅ : M), ⟨(∅ : M), b⟩ₖ⟩ₖ⟩ₖ (∅ : M) m) by
    simpa [internalSetZFOpenSchemaProofs, models_iff] using this
  intro m hm
  refine ⟨hm.zfProvable, fun k hk b hb ↦ ?_⟩
  simpa only [internalSetSubst, internalSetSubstAt, zero_def] using hm.zfProvable_subst hk hb

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSatisfactionReplay -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Instantiate a fixed matrix by an internal tuple of open terms.
Parameter labels of those terms need not be external numerals. -/
noncomputable def nativeRuleInstance {n : ℕ} (b : V) (φ : Semisentence ℒₛₑₜ n) : V :=
  internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (quoteSetSemisentence φ)

theorem nativeRuleInstance_imp {n : ℕ} (b : V) (φ ψ : Semisentence ℒₛₑₜ n) :
    nativeRuleInstance b (φ 🡒 ψ) =
      internalSetImp (nativeRuleInstance b φ) (nativeRuleInstance b ψ) := by
  have hc : quoteSetSemisentence (V := V) (φ 🡒 ψ) =
    internalSetImp (quoteSetSemisentence φ) (quoteSetSemisentence ψ) :=
    (internalSetImp_quoteFormula Empty.elim φ ψ).symm
  unfold nativeRuleInstance
  rw [hc]
  change internalSetSubstAt _ _ _ _ (0 : V) (internalSetOr (internalSetNeg _) _) = _
  rw [internalSetSubstAt_or zero_mem_ω,
    internalSetSubstAt_neg (isInternalSetFormula_quoteSetSemisentence (ω : V) φ) zero_mem_ω]
  rfl

theorem nativeRuleInstance_and {n : ℕ} (b : V) (φ ψ : Semisentence ℒₛₑₜ n) :
    nativeRuleInstance b (φ ⋏ ψ) =
      internalSetAnd (nativeRuleInstance b φ) (nativeRuleInstance b ψ) :=
  internalSetSubstAt_and zero_mem_ω

/-- Use a fixed ZF derivation with arbitrary actual native terms under an
unchanged native side context, without decomposing its terms as quotations. -/
theorem nativeZFRule_replay {n : ℕ} {Γ b : V} (φ : Semisentence ℒₛₑₜ n)
    (h : 𝗭𝗙 ⊢ ∀¹* φ) (hΓ : IsInternalSetSequent Γ)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b φ) Γ) := by
  have hp := isInternalSetFormula_quoteSetSemisentence (ω : V) φ
  have hs := internalSetZFProvable_of_provable (V := V) h
  have hc : quoteSetSentence (V := V) (∀¹* φ) =
      internalSetAllClosure (quoteSetSemisentence φ) (n : V) :=
    (internalSetAllClosure_quoteFormula Empty.elim φ).symm
  change InternalSetTaitProvable _ ({quoteSetSentence (∀¹* φ)} : V) at hs
  have hs' := hs.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp hs.sequent)) (by
    intro p hp
    exact mem_insert.mpr (Or.inl (mem_singleton_iff.mp hp)))
  rw [hc] at hs'
  exact hs'.allClosure_elim_terms hp hb

/-- The operands are set variables, not quotations of the actual formulas.
Thus a proof of the constructor graph (for example from HF names) suffices
to identify the parent. A single layout A, X, E, n, v, parent, r, t, u is used;
unused slots may be filled with any open term. -/
inductive SetSatisfactionNode
  | rel | nrel | verum | falsum | and | or | all | exs

namespace SetSatisfactionNode

def common : Semisentence ℒₛₑₜ 9 := f“A X E n v p r t u. n ∈ !isω ∧ v ∈ !function.dfn A n”

def nodeData : SetSatisfactionNode → Semisentence ℒₛₑₜ 9
  | .rel =>
    f“A X E n v p r t u. !internalSetRel.dfn p r t u ∧ r ∈ !((SetCodeExpr.nat 2).name) ∧
      !IsInternalSetTerm.dfn X n t ∧ !IsInternalSetTerm.dfn X n u”
  | .nrel =>
    f“A X E n v p r t u. !internalSetNRel.dfn p r t u ∧ r ∈ !((SetCodeExpr.nat 2).name) ∧
      !IsInternalSetTerm.dfn X n t ∧ !IsInternalSetTerm.dfn X n u”
  | .verum => f“A X E n v p r t u. !internalSetVerum.dfn p”
  | .falsum => f“A X E n v p r t u. !internalSetFalsum.dfn p”
  | .and =>
    f“A X E n v p r t u. !internalSetAnd.dfn p t u ∧
      !IsInternalSetFormula.dfn X n t ∧ !IsInternalSetFormula.dfn X n u”
  | .or =>
    f“A X E n v p r t u. !internalSetOr.dfn p t u ∧
      !IsInternalSetFormula.dfn X n t ∧ !IsInternalSetFormula.dfn X n u”
  | .all =>
    f“A X E n v p r t u. !internalSetAll.dfn p u ∧ !IsInternalSetFormula.dfn X (!succ.dfn n) u”
  | .exs =>
    f“A X E n v p r t u. !internalSetExs.dfn p u ∧ !IsInternalSetFormula.dfn X (!succ.dfn n) u”

def guard (k : SetSatisfactionNode) := common ⋏ k.nodeData

def source : Semisentence ℒₛₑₜ 9 :=
  f“A X E n v p r t u. v ∈ !internalSetTruthAssignments.dfn A X E p”

def reduct : SetSatisfactionNode → Semisentence ℒₛₑₜ 9
  | .rel => “A X E n v p r t u. !InternalSetAtomicTruth.dfn E v r t u”
  | .nrel => “A X E n v p r t u. ¬ !InternalSetAtomicTruth.dfn E v r t u”
  | .verum => ⊤
  | .falsum => ⊥
  | .and =>
    f“A X E n v p r t u. v ∈ !internalSetTruthAssignments.dfn A X E t ∧
      v ∈ !internalSetTruthAssignments.dfn A X E u”
  | .or =>
    f“A X E n v p r t u. v ∈ !internalSetTruthAssignments.dfn A X E t ∨
      v ∈ !internalSetTruthAssignments.dfn A X E u”
  | .all =>
    f“A X E n v p r t u. ∀ x ∈ A,
      !assignmentPrepend.dfn A n x v ∈ !internalSetTruthAssignments.dfn A X E u”
  | .exs =>
    f“A X E n v p r t u. ∃ x ∈ A,
      !assignmentPrepend.dfn A n x v ∈ !internalSetTruthAssignments.dfn A X E u”

theorem zf_proves_step (k : SetSatisfactionNode) :
    𝗭𝗙 ⊢ ∀¹* (k.guard 🡒 (source 🡘 k.reduct)) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  cases k <;> simp only [models_iff, Semiformula.eval_allClosure] <;> intro e
  · suffices e 3 ∈ (ω : M) → e 4 ∈ (e 0) ^ (e 3) → e 5 = internalSetRel (e 6) (e 7) (e 8) →
        (e 6 = 0 ∨ e 6 = 1) → IsInternalSetTerm (e 1) (e 3) (e 7) →
        IsInternalSetTerm (e 1) (e 3) (e 8) →
        (e 4 ∈ internalSetTruthAssignments (e 0) (e 1) (e 2) (e 5) ↔
          InternalSetAtomicTruth (e 2) (e 4) (e 6) (e 7) (e 8)) by
      simpa [guard, common, nodeData, source, reduct] using this
    rintro hn hv he hr ht hu
    rw [he]
    exact internalSetEval_rel (show IsInternalAssignment _ _ _ from ⟨hn, hv⟩)
      (by simpa using hr) ht hu
  · suffices e 3 ∈ (ω : M) → e 4 ∈ (e 0) ^ (e 3) → e 5 = internalSetNRel (e 6) (e 7) (e 8) →
        (e 6 = 0 ∨ e 6 = 1) → IsInternalSetTerm (e 1) (e 3) (e 7) →
        IsInternalSetTerm (e 1) (e 3) (e 8) →
        (e 4 ∈ internalSetTruthAssignments (e 0) (e 1) (e 2) (e 5) ↔
          ¬InternalSetAtomicTruth (e 2) (e 4) (e 6) (e 7) (e 8)) by
      simpa [guard, common, nodeData, source, reduct] using this
    rintro hn hv he hr ht hu
    rw [he]
    exact internalSetEval_nrel (show IsInternalAssignment _ _ _ from ⟨hn, hv⟩)
      (by simpa using hr) ht hu
  · suffices e 3 ∈ (ω : M) → e 4 ∈ (e 0) ^ (e 3) → e 5 = (internalSetVerum : M) →
        e 4 ∈ internalSetTruthAssignments (e 0) (e 1) (e 2) (e 5) by
      simpa [guard, common, nodeData, source, reduct] using this
    rintro hn hv he
    rw [he]
    exact internalSetEval_verum (show IsInternalAssignment _ _ _ from ⟨hn, hv⟩)
  · suffices e 3 ∈ (ω : M) → e 4 ∈ (e 0) ^ (e 3) → e 5 = (internalSetFalsum : M) →
        e 4 ∉ internalSetTruthAssignments (e 0) (e 1) (e 2) (e 5) by
      simpa [guard, common, nodeData, source, reduct] using this
    rintro _ _ he
    rw [he]
    exact internalSetEval_falsum _ _ _ _
  · suffices e 3 ∈ (ω : M) → e 4 ∈ (e 0) ^ (e 3) → e 5 = internalSetAnd (e 7) (e 8) →
        IsInternalSetFormula (e 1) (e 3) (e 7) → IsInternalSetFormula (e 1) (e 3) (e 8) →
        (e 4 ∈ internalSetTruthAssignments (e 0) (e 1) (e 2) (e 5) ↔
          e 4 ∈ internalSetTruthAssignments (e 0) (e 1) (e 2) (e 7) ∧
          e 4 ∈ internalSetTruthAssignments (e 0) (e 1) (e 2) (e 8)) by
      simpa [guard, common, nodeData, source, reduct] using this
    rintro hn hv he ht hu
    rw [he]
    exact internalSetEval_and (show IsInternalAssignment _ _ _ from ⟨hn, hv⟩) ht hu
  · suffices e 3 ∈ (ω : M) → e 4 ∈ (e 0) ^ (e 3) → e 5 = internalSetOr (e 7) (e 8) →
        IsInternalSetFormula (e 1) (e 3) (e 7) → IsInternalSetFormula (e 1) (e 3) (e 8) →
        (e 4 ∈ internalSetTruthAssignments (e 0) (e 1) (e 2) (e 5) ↔
          e 4 ∈ internalSetTruthAssignments (e 0) (e 1) (e 2) (e 7) ∨
          e 4 ∈ internalSetTruthAssignments (e 0) (e 1) (e 2) (e 8)) by
      simpa [guard, common, nodeData, source, reduct] using this
    rintro hn hv he ht hu
    rw [he]
    exact internalSetEval_or (show IsInternalAssignment _ _ _ from ⟨hn, hv⟩) ht hu
  · suffices e 3 ∈ (ω : M) → e 4 ∈ (e 0) ^ (e 3) → e 5 = internalSetAll (e 8) →
        IsInternalSetFormula (e 1) (succ (e 3)) (e 8) →
        (e 4 ∈ internalSetTruthAssignments (e 0) (e 1) (e 2) (e 5) ↔
          ∀ x ∈ e 0, assignmentPrepend (e 0) (e 3) x (e 4) ∈
            internalSetTruthAssignments (e 0) (e 1) (e 2) (e 8)) by
      simpa [guard, common, nodeData, source, reduct] using this
    rintro hn hv he hu
    rw [he]
    exact internalSetEval_all (show IsInternalAssignment _ _ _ from ⟨hn, hv⟩) hu
  · suffices e 3 ∈ (ω : M) → e 4 ∈ (e 0) ^ (e 3) → e 5 = internalSetExs (e 8) →
        IsInternalSetFormula (e 1) (succ (e 3)) (e 8) →
        (e 4 ∈ internalSetTruthAssignments (e 0) (e 1) (e 2) (e 5) ↔
          ∃ x ∈ e 0, assignmentPrepend (e 0) (e 3) x (e 4) ∈
            internalSetTruthAssignments (e 0) (e 1) (e 2) (e 8)) by
      simpa [guard, common, nodeData, source, reduct] using this
    rintro hn hv he hu
    rw [he]
    exact internalSetEval_exs (show IsInternalAssignment _ _ _ from ⟨hn, hv⟩) hu

/-- A bidirectional *proof transformation*, not a semantic equivalence.
The proof of the typed constructor and assignment facts uses the same
native terms and context as both the input and the returned proof. -/
theorem replay {Γ b : V} (k : SetSatisfactionNode)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((9 : ℕ) : V))
    (hg : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b
      k.guard) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b source) Γ) ↔
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b k.reduct) Γ)
      := by
  have hΓ : IsInternalSetSequent Γ := hg.sequent.subset (by intro q hq; simp [hq])
  have h := nativeZFRule_replay _ k.zf_proves_step hΓ hb
  change InternalSetTaitProvable _ (insert (nativeRuleInstance b
    (k.guard 🡒 ((source 🡒 k.reduct) ⋏ (k.reduct 🡒 source)))) Γ) at h
  rw [nativeRuleInstance_imp, nativeRuleInstance_and, nativeRuleInstance_imp,
    nativeRuleInstance_imp] at h
  have both := h.modusPonens_context hg
  exact ⟨fun h ↦ both.and_elim_left_context.modusPonens_context h,
    fun h ↦ both.and_elim_right_context.modusPonens_context h⟩

end SetSatisfactionNode
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSatisfactionUniqueness -/

namespace FFL.FirstOrder.SetTheory
section

/-- Single-valued total graph, with the output in coordinate zero. -/
def internalSetTotalTruthGraph (Φ : Semisentence ℒₛₑₜ 5) : Sentence ℒₛₑₜ :=
  “∀ A X E p, ∃! y, !Φ y A X E p”

/-- Agreement is asserted only for admissible assignments and typed codes.
Values of a total graph outside that domain are unconstrained. -/
def internalSetTarskiAgreement (Φ : Semisentence ℒₛₑₜ 5) : Sentence ℒₛₑₜ := f“
  ∀ A X E n, n ∈ !isω → ∀ v ∈ !function.dfn A n, ∀ p,
    !IsInternalSetFormula.dfn X n p →
      (v ∈ !Φ A X E p ↔ v ∈ !internalSetTruthAssignments.dfn A X E p)”

variable {V : Type*} [SetStructure V] [Nonempty V]

theorem models_internalSetTotalTruthGraph (Φ : Semisentence ℒₛₑₜ 5) :
    V↓[ℒₛₑₜ] ⊧ internalSetTotalTruthGraph Φ ↔
      ∀ A X E p : V, ∃! y : V, V ⊧/![y, A, X, E, p] Φ := by
  simp [internalSetTotalTruthGraph, models_iff]

private theorem exists_truthFunction_of_totalGraph {Φ : Semisentence ℒₛₑₜ 5}
    (h : V↓[ℒₛₑₜ] ⊧ internalSetTotalTruthGraph Φ) :
    ∃ F : V → V → V → V → V, ℒₛₑₜ-function₄[V] F via Φ := by
  classical
  have ht := (models_internalSetTotalTruthGraph Φ).mp h
  let F (A X E p : V) := Classical.choose (ht A X E p)
  refine ⟨F, ⟨fun e ↦ ?_⟩⟩
  have hEq : ![e 0, e 1, e 2, e 3, e 4] = e := by
    funext i
    fin_cases i <;> rfl
  change (V ⊧/e Φ) ↔ e 0 = F (e 1) (e 2) (e 3) (e 4)
  have hF := Classical.choose_spec (ht (e 1) (e 2) (e 3) (e 4))
  constructor
  · intro h
    apply hF.2
    rwa [hEq]
  · intro he
    rw [← hEq]
    rw [he]
    exact hF.1

/-- An actual ZF uniqueness theorem for every proposed definable
implementation of set satisfaction. The theorem quantifies over native
formula codes, not just external quotations. -/
theorem zf_proves_internalSetTarskiUniqueness (Φ : Semisentence ℒₛₑₜ 5) :
    𝗭𝗙 ⊢ internalSetTotalTruthGraph Φ 🡒 (internalSetTarskiLaws Φ 🡒 internalSetTarskiAgreement Φ)
      := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simp only [Semantics.Imp.models_imply]
  intro hTot hLaws
  obtain ⟨F, hF⟩ := exists_truthFunction_of_totalGraph (V := M) hTot
  let := hF
  have hT := (models_internalSetTarskiLaws Φ F).mp hLaws
  suffices ∀ A X E n : M, n ∈ (ω : M) → ∀ v ∈ A ^ n, ∀ p : M, IsInternalSetFormula X n p →
      (v ∈ F A X E p ↔ v ∈ internalSetTruthAssignments A X E p) by
    simpa [internalSetTarskiAgreement, models_iff] using this
  intro A X E n hn v hv p hp
  exact hT.agrees hF.to_definable hp (show IsInternalAssignment A n v from ⟨hn, hv⟩)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelationalInterpretation -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation

/-- Changing the relation symbols does not change a variable term. -/
def setVariableTerm {L : Language} [L.Relational] {ξ : Type*} {n : ℕ} :
    Semiterm L ξ n → Semiterm ℒₛₑₜ ξ n
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .func f _ => isEmptyElim f

private theorem setVariableTerm_bShift {L : Language} [L.Relational] {ξ : Type*} {n : ℕ}
    (t : Semiterm L ξ n) : setVariableTerm (Rew.bShift t) = Rew.bShift (setVariableTerm t) := by
  cases t with
  | bvar => rfl
  | fvar => rfl
  | func f => exact isEmptyElim f

private theorem setVariableTerm_q {L : Language} [L.Relational] {ξ ζ : Type*} {n l : ℕ}
    (R : Rew L ξ n ζ l) (S : Rew ℒₛₑₜ ξ n ζ l)
    (h : ∀ t, setVariableTerm (R t) = S (setVariableTerm t))
    (t : Semiterm L ξ (n + 1)) : setVariableTerm (R.q t) = S.q (setVariableTerm t) := by
  cases t with
  | bvar i =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · change setVariableTerm (R.q (.bvar j.succ)) = S.q (.bvar j.succ)
      rw [Rew.q_bvar_succ, Rew.q_bvar_succ, setVariableTerm_bShift, h]
      rfl
  | fvar i =>
    change setVariableTerm (R.q (.fvar i)) = S.q (.fvar i)
    rw [Rew.q_fvar, Rew.q_fvar, setVariableTerm_bShift, h]
    rfl
  | func f => exact isEmptyElim f

/-- Relations are given by native formulas with the indicated arguments
and no implicit free names. All parameters of a schematic proof must be
passed as arguments: an eigenvariable must never shift a hidden name. -/
structure NativeSetRelationAssignment (L : Language) (V : Type*) [SetStructure V]
    [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] where
  body : {r : ℕ} → L.Rel r → V
  typed : ∀ {r : ℕ} (a : L.Rel r), IsInternalSetFormula (∅ : V) (r : V) (body a)

namespace NativeSetRelationAssignment
variable {L : Language} [L.Relational]
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "qt" => quoteTerm setFuncCode (natCode (V := V))

noncomputable def value (I : NativeSetRelationAssignment L V) :
    {n : ℕ} → Semiproposition L n → V
  | n, .rel a v => internalSetPredicateCall (ω : V) (n : V) (I.body a) (fun i ↦
    qt (setVariableTerm (v i)))
  | n, .nrel a v => internalSetNeg (internalSetPredicateCall (ω : V) (n : V) (I.body a) (fun i ↦
    qt (setVariableTerm (v i))))
  | _, .verum => internalSetVerum
  | _, .falsum => internalSetFalsum
  | _, .and p q => internalSetAnd (I.value p) (I.value q)
  | _, .or p q => internalSetOr (I.value p) (I.value q)
  | _, .all p => internalSetAll (I.value p)
  | _, .exs p => internalSetExs (I.value p)

variable (I : NativeSetRelationAssignment L V)

theorem value_formula {n : ℕ} (p : Semiproposition L n) : IsInternalSetFormula (ω : V) (n : V)
  (I.value p) := by
  induction p with
  | @rel n r a v => exact (I.typed a).predicateCall (ofNat_mem_ω n) (fun i ↦
    IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (v i)))
  | @nrel n r a v => exact ((I.typed a).predicateCall (ofNat_mem_ω n) (fun i ↦
    IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (v i)))).neg
  | verum => exact isInternalSetFormula_verum_iff.mpr (ofNat_mem_ω _)
  | falsum => exact isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω _)
  | and p q hp hq => exact isInternalSetFormula_and_iff.mpr ⟨hp, hq⟩
  | or p q hp hq => exact isInternalSetFormula_or_iff.mpr ⟨hp, hq⟩
  | all p hp => exact isInternalSetFormula_all_iff.mpr ⟨ofNat_mem_ω _, hp⟩
  | exs p hp => exact isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω _, hp⟩

theorem value_neg {n : ℕ} (p : Semiproposition L n) :
    I.value (∼p) = internalSetNeg (I.value p) := by
  induction p with
  | rel => rfl
  | nrel a v => exact (internalSetNeg_neg (I.value_formula (.rel a v))).symm
  | verum => exact internalSetNeg_verum.symm
  | falsum => exact internalSetNeg_falsum.symm
  | and p q hp hq => exact (congrArg₂ internalSetOr hp hq).trans (internalSetNeg_and _ _).symm
  | or p q hp hq => exact (congrArg₂ internalSetAnd hp hq).trans (internalSetNeg_or _ _).symm
  | all p hp => exact (congrArg internalSetExs hp).trans (internalSetNeg_all _).symm
  | exs p hp => exact (congrArg internalSetAll hp).trans (internalSetNeg_exs _).symm

/-- Simultaneous substitution commutes with interpreting predicates even
below quantifiers. The formula in a predicate slot is never decoded. -/
theorem substAt_value {n l : ℕ} (p : Semiproposition L n) (R : SyntacticRew L n l)
    (S : SyntacticRew ℒₛₑₜ n l) {m b f k : V} (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt ω m b f k ∈ (ω : V))
    (hR : IsInternalSetRewQuotation (ω : V) ω (internalSetSubstContextAt ω m b f k)
      natCode natCode S (internalSetSubstBoundAt ω m b f k) (internalSetSubstFreeAt ω m b f k))
    (hRS : ∀ t, setVariableTerm (R t) = S (setVariableTerm t)) :
    internalSetSubstAt (ω : V) m b f k (I.value p) = I.value (R ▹ p) := by
  induction p generalizing l k with
  | @rel n r a v =>
    apply internalSetSubstAt_predicateCall (I.typed a) (ofNat_mem_ω n) hk hm (ofNat_mem_ω l)
      (fun i ↦ IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (v i)))
      (fun i ↦ IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (R (v i)))) hR.bound
        hR.free
    exact fun i ↦ (hR.term (setVariableTerm (v i))).trans (congrArg _ (hRS (v i))).symm
  | @nrel n r a v =>
    change internalSetSubstAt _ _ _ _ _ (internalSetNeg (I.value (.rel a v))) = internalSetNeg _
    rw [internalSetSubstAt_neg (I.value_formula (.rel a v)) hk]
    apply congrArg internalSetNeg
    apply internalSetSubstAt_predicateCall (I.typed a) (ofNat_mem_ω n) hk hm (ofNat_mem_ω l)
      (fun i ↦ IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (v i)))
      (fun i ↦ IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (R (v i)))) hR.bound
        hR.free
    exact fun i ↦ (hR.term (setVariableTerm (v i))).trans (congrArg _ (hRS (v i))).symm
  | verum => exact internalSetSubstAt_verum hk
  | falsum => exact internalSetSubstAt_falsum hk
  | and p q hp hq => exact (internalSetSubstAt_and hk).trans (congrArg₂ internalSetAnd (hp R S hk
    hm hR hRS) (hq R S hk hm hR hRS))
  | or p q hp hq => exact (internalSetSubstAt_or hk).trans (congrArg₂ internalSetOr (hp R S hk hm
    hR hRS) (hq R S hk hm hR hRS))
  | all p ih =>
    apply (internalSetSubstAt_all hk).trans
    apply congrArg internalSetAll
    exact ih R.q S.q (ω_succ_closed hk)
      (by rw [internalSetSubstContextAt_succ _ _ _ _ hk]; exact ω_succ_closed hm)
      (hR.at_succ hk hm) (setVariableTerm_q R S hRS)
  | exs p ih =>
    apply (internalSetSubstAt_exs hk).trans
    apply congrArg internalSetExs
    exact ih R.q S.q (ω_succ_closed hk)
      (by rw [internalSetSubstContextAt_succ _ _ _ _ hk]; exact ω_succ_closed hm)
      (hR.at_succ hk hm) (setVariableTerm_q R S hRS)

end NativeSetRelationAssignment
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNativeRuleProjection -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Reindexing an arbitrary native formula and then opening its binders
is the same raw code as opening the original with the projected tuple.
No standardness of the formula, its free names or the terms is required. -/
theorem internalSetSubst_boundRename_project {n m : ℕ} (σ : Fin n → Fin m)
    {p b a : V} (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (ha : a ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V))
    (hRead : ∀ i : Fin n, b ‘ ((σ i).val : V) = a ‘ (i.val : V)) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetBoundRename σ p) =
      internalSetSubst (ω : V) 0 a internalSetFreeIdentityMap p := by
  apply internalSetSubst_comp hp (D₁ := ω) (D₂ := ω) (D₃ := ω)
  refine ⟨ofNat_mem_ω m, zero_mem_ω, zero_mem_ω, internalSetBoundRenamingMap_mem_function σ,
    internalSetFreeIdentityMap_mem_function_context (ofNat_mem_ω m), hb,
    internalSetFreeIdentityMap_mem_function, ha, internalSetFreeIdentityMap_mem_function,
    subset_refl _, subset_refl _, subset_refl _, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
    rw [internalSetBoundRenamingMap_value, internalSetTermSubst_bvar]
    exact hRead j
  · intro x hx
    rw [internalSetFreeIdentityMap_value hx, internalSetTermSubst_fvar]
    exact internalSetFreeIdentityMap_value hx

/-- Reverse weakening for a fixed rule used with a larger native tuple. -/
theorem nativeRuleInstance_project {n m : ℕ} (σ : Fin n → Fin m)
    (φ : Semisentence ℒₛₑₜ n) {b a : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (ha : a ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V))
    (hRead : ∀ i : Fin n, b ‘ ((σ i).val : V) = a ‘ (i.val : V)) :
    nativeRuleInstance b (Rew.subst (fun i ↦ (.bvar (σ i) : Semiterm ℒₛₑₜ Empty m)) ▹ φ) =
      nativeRuleInstance a φ := by
  unfold nativeRuleInstance quoteSetSemisentence
  rw [← internalSetBoundRename_quoteFormulaWithNames σ Empty.elim (fun i ↦ i.elim)]
  exact internalSetSubst_boundRename_project σ
    (isInternalSetFormula_quoteSetSemisentence (ω : V) φ) hb ha hRead

/-- Compile a bounded fact naming only the selected slots of a native
tuple. In particular unrelated slots may denote sets which are not HF. -/
theorem nativeRuleInstance_bounded_from_selected_names {n m : ℕ} (σ : Fin n → Fin m)
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ)
    {Γ b : V} (hΓ : IsInternalSetSequent Γ)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (c : Fin n → V) (he : V ⊧/(fun i ↦ internalSetHFDecode (c i)) φ)
    (hNames : ∀ i, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ ((σ i).val : V)) (internalSetHFName (c i))) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleInstance b
        (Rew.subst (fun i ↦ (.bvar (σ i) : Semiterm ℒₛₑₜ Empty m)) ▹ φ)) Γ) := by
  let t (i : Fin n) := b ‘ ((σ i).val : V)
  have ht (i : Fin n) : t i ∈ internalSetTerms (ω : V) (0 : V) :=
    range_subset_of_mem_function hb _ (value_mem_range hb
      ((mem_natCast_iff_exists_fin m _).mpr ⟨σ i, rfl⟩))
  rw [nativeRuleInstance_project σ φ hb (quoteInternalAssignment_valid t ht).2
    (fun i ↦ (quoteInternalAssignment_value t ht i).symm)]
  exact internalSetZFProvable_hf_membershipBounded_instances hφ c t he
    (fun i ↦ mem_internalSetTerms.mp (ht i)) hΓ hNames

namespace SetSatisfactionNode

/-- Exactly the syntax-code slots used by the constructor, omitting all
semantic parameters and the unused slots of the nine-variable rule. -/
def constructorArity : SetSatisfactionNode → ℕ
  | .rel | .nrel => 4
  | .verum | .falsum => 1
  | .and | .or => 3
  | .all | .exs => 2

def constructorSlots : (k : SetSatisfactionNode) → Fin k.constructorArity → Fin 9
  | .rel | .nrel => ![5, 6, 7, 8]
  | .verum | .falsum => ![5]
  | .and | .or => ![5, 7, 8]
  | .all | .exs => ![5, 8]

def constructorMatrix : (k : SetSatisfactionNode) → Semisentence ℒₛₑₜ k.constructorArity
  | .rel => boundedInternalSetRel
  | .nrel => boundedInternalSetNRel
  | .verum => boundedInternalSetVerum
  | .falsum => boundedInternalSetFalsum
  | .and => boundedInternalSetAnd
  | .or => boundedInternalSetOr
  | .all => boundedInternalSetAll
  | .exs => boundedInternalSetExs

theorem constructorMatrix_bounded (k : SetSatisfactionNode) : IsMembershipBounded
  k.constructorMatrix := by
  cases k
  exacts [boundedInternalSetRel_membershipBounded, boundedInternalSetNRel_membershipBounded,
    boundedInternalSetVerum_membershipBounded, boundedInternalSetFalsum_membershipBounded,
    boundedInternalSetAnd_membershipBounded, boundedInternalSetOr_membershipBounded,
    boundedInternalSetAll_membershipBounded, boundedInternalSetExs_membershipBounded]

def constructorPremise (k : SetSatisfactionNode) : Semisentence ℒₛₑₜ 9 :=
  Rew.subst (fun i ↦ (.bvar (k.constructorSlots i) : Semiterm ℒₛₑₜ Empty 9)) ▹ k.constructorMatrix

/-- Parent typing alone bounds the children and types the atomic terms;
these facts need not be separately supplied at each recursive step. -/
def parentTyped : Semisentence ℒₛₑₜ 9 :=
  f“A X E n v p r t u. !IsInternalSetFormula.dfn X n p”

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_constructorPremise (k : SetSatisfactionNode) (e : Fin 9 → V) :
    V ⊧/e k.constructorPremise ↔ V ⊧/(fun i ↦ e (k.constructorSlots i)) k.constructorMatrix := by
  change Semiformula.Eval e Empty.elim (Rew.subst _ ▹ _) ↔ _
  rw [Semiformula.eval_rew]
  have hb : Semiterm.val e Empty.elim ∘ Rew.subst
      (fun i ↦ (.bvar (k.constructorSlots i) : Semiterm ℒₛₑₜ Empty 9)) ∘ Semiterm.bvar =
      fun i ↦ e (k.constructorSlots i) := by
    funext i; rfl
  have hf : Semiterm.val e Empty.elim ∘ Rew.subst
      (fun i ↦ (.bvar (k.constructorSlots i) : Semiterm ℒₛₑₜ Empty 9)) ∘ Semiterm.fvar =
      Empty.elim := Empty.eq_elim _
  rw [hb, hf]

private theorem zf_constructor_guard (k : SetSatisfactionNode) :
    𝗭𝗙 ⊢ ∀¹* (k.constructorPremise 🡒 (parentTyped 🡒 (common 🡒 k.guard))) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  cases k <;> simp only [models_iff, Semiformula.eval_allClosure] <;> intro e
  · have h0 : M ⊧/e SetSatisfactionNode.rel.constructorPremise ↔
        e 5 = internalSetRel (e 6) (e 7) (e 8) :=
      (eval_constructorPremise .rel e).trans (eval_boundedInternalSetRel_iff _)
    suffices e 5 = internalSetRel (e 6) (e 7) (e 8) → IsInternalSetFormula (e 1) (e 3) (e 5) →
        M ⊧/e common → M ⊧/e common ∧ e 5 = internalSetRel (e 6) (e 7) (e 8) ∧
          (e 6 = 0 ∨ e 6 = 1) ∧ IsInternalSetTerm (e 1) (e 3) (e 7) ∧
          IsInternalSetTerm (e 1) (e 3) (e 8) by
      simpa [guard, nodeData, h0, parentTyped] using this
    intro he hParent hCommon
    exact ⟨hCommon, he, (by simpa [he] using hParent : _ ∧ _).2⟩
  · have h0 : M ⊧/e SetSatisfactionNode.nrel.constructorPremise ↔
        e 5 = internalSetNRel (e 6) (e 7) (e 8) :=
      (eval_constructorPremise .nrel e).trans (eval_boundedInternalSetNRel_iff _)
    suffices e 5 = internalSetNRel (e 6) (e 7) (e 8) → IsInternalSetFormula (e 1) (e 3) (e 5) →
        M ⊧/e common → M ⊧/e common ∧ e 5 = internalSetNRel (e 6) (e 7) (e 8) ∧
          (e 6 = 0 ∨ e 6 = 1) ∧ IsInternalSetTerm (e 1) (e 3) (e 7) ∧
          IsInternalSetTerm (e 1) (e 3) (e 8) by
      simpa [guard, nodeData, h0, parentTyped] using this
    intro he hParent hCommon
    exact ⟨hCommon, he, (by simpa [he] using hParent : _ ∧ _).2⟩
  · have h0 : M ⊧/e SetSatisfactionNode.verum.constructorPremise ↔
        e 5 = (internalSetVerum : M) :=
      (eval_constructorPremise .verum e).trans (eval_boundedInternalSetVerum_iff _)
    suffices e 5 = (internalSetVerum : M) → IsInternalSetFormula (e 1) (e 3) (e 5) →
        M ⊧/e common → M ⊧/e common ∧ e 5 = (internalSetVerum : M) by
      simpa [guard, nodeData, h0, parentTyped] using this
    exact fun he _ hCommon ↦ ⟨hCommon, he⟩
  · have h0 : M ⊧/e SetSatisfactionNode.falsum.constructorPremise ↔
        e 5 = (internalSetFalsum : M) :=
      (eval_constructorPremise .falsum e).trans (eval_boundedInternalSetFalsum_iff _)
    suffices e 5 = (internalSetFalsum : M) → IsInternalSetFormula (e 1) (e 3) (e 5) →
        M ⊧/e common → M ⊧/e common ∧ e 5 = (internalSetFalsum : M) by
      simpa [guard, nodeData, h0, parentTyped] using this
    exact fun he _ hCommon ↦ ⟨hCommon, he⟩
  · have h0 : M ⊧/e SetSatisfactionNode.and.constructorPremise ↔
        e 5 = internalSetAnd (e 7) (e 8) :=
      (eval_constructorPremise .and e).trans (eval_boundedInternalSetAnd_iff _)
    suffices e 5 = internalSetAnd (e 7) (e 8) → IsInternalSetFormula (e 1) (e 3) (e 5) →
        M ⊧/e common → M ⊧/e common ∧ e 5 = internalSetAnd (e 7) (e 8) ∧
          IsInternalSetFormula (e 1) (e 3) (e 7) ∧ IsInternalSetFormula (e 1) (e 3) (e 8) by
      simpa [guard, nodeData, h0, parentTyped] using this
    intro he hParent hCommon
    exact ⟨hCommon, he, by simpa [he] using hParent⟩
  · have h0 : M ⊧/e SetSatisfactionNode.or.constructorPremise ↔
        e 5 = internalSetOr (e 7) (e 8) :=
      (eval_constructorPremise .or e).trans (eval_boundedInternalSetOr_iff _)
    suffices e 5 = internalSetOr (e 7) (e 8) → IsInternalSetFormula (e 1) (e 3) (e 5) →
        M ⊧/e common → M ⊧/e common ∧ e 5 = internalSetOr (e 7) (e 8) ∧
          IsInternalSetFormula (e 1) (e 3) (e 7) ∧ IsInternalSetFormula (e 1) (e 3) (e 8) by
      simpa [guard, nodeData, h0, parentTyped] using this
    intro he hParent hCommon
    exact ⟨hCommon, he, by simpa [he] using hParent⟩
  · have h0 : M ⊧/e SetSatisfactionNode.all.constructorPremise ↔
        e 5 = internalSetAll (e 8) :=
      (eval_constructorPremise .all e).trans (eval_boundedInternalSetAll_iff _)
    suffices e 5 = internalSetAll (e 8) → IsInternalSetFormula (e 1) (e 3) (e 5) →
        M ⊧/e common → M ⊧/e common ∧ e 5 = internalSetAll (e 8) ∧
          IsInternalSetFormula (e 1) (succ (e 3)) (e 8) by
      simpa [guard, nodeData, h0, parentTyped] using this
    intro he hParent hCommon
    exact ⟨hCommon, he, (by simpa [he] using hParent : _ ∧ _).2⟩
  · have h0 : M ⊧/e SetSatisfactionNode.exs.constructorPremise ↔
        e 5 = internalSetExs (e 8) :=
      (eval_constructorPremise .exs e).trans (eval_boundedInternalSetExs_iff _)
    suffices e 5 = internalSetExs (e 8) → IsInternalSetFormula (e 1) (e 3) (e 5) →
        M ⊧/e common → M ⊧/e common ∧ e 5 = internalSetExs (e 8) ∧
          IsInternalSetFormula (e 1) (succ (e 3)) (e 8) by
      simpa [guard, nodeData, h0, parentTyped] using this
    intro he hParent hCommon
    exact ⟨hCommon, he, (by simpa [he] using hParent : _ ∧ _).2⟩

/-- Tarski proof replay on an actual native syntax tree. Only the
constructor's own arguments require HF names. The common assignment
and parent-formula typing certificates are separate native derivations. -/
theorem replay_of_constructor_names {Γ b : V} (k : SetSatisfactionNode)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((9 : ℕ) : V))
    (hc : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b common)
      Γ))
    (ht : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleInstance b parentTyped) Γ))
    (c : Fin k.constructorArity → V)
    (he : V ⊧/(fun i ↦ internalSetHFDecode (c i)) k.constructorMatrix)
    (hNames : ∀ i, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ ((k.constructorSlots i).val : V))
        (internalSetHFName (c i))) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b source) Γ) ↔
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b k.reduct) Γ)
      := by
  have hΓ : IsInternalSetSequent Γ := hc.sequent.subset (by intro q hq; simp [hq])
  have h := nativeZFRule_replay _ (zf_constructor_guard k) hΓ hb
  rw [nativeRuleInstance_imp, nativeRuleInstance_imp, nativeRuleInstance_imp] at h
  have hn := nativeRuleInstance_bounded_from_selected_names k.constructorSlots
    (k.constructorMatrix_bounded) hΓ hb c he hNames
  exact k.replay hb (((h.modusPonens_context hn).modusPonens_context ht).modusPonens_context hc)

end SetSatisfactionNode

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetExpandedLanguage -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The projection pattern for either of the two primitive binary relations. -/
noncomputable def nativePrimitiveRelationBody {r : ℕ} (R : Language.Set.Rel r) : V :=
  internalSetRel (setRelCode r R) (internalSetBvar (natCode 0)) (internalSetBvar (natCode 1))

theorem nativePrimitiveRelationBody_typed {r : ℕ} (R : Language.Set.Rel r) :
    IsInternalSetFormula (∅ : V) (r : V) (nativePrimitiveRelationBody R) := by
  have ht (i : Fin 2) : IsInternalSetTerm (∅ : V) (2 : V) (internalSetBvar (natCode i.val)) :=
    isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω 2, (natCode_mem_iff _ 2).mpr i.isLt⟩
  cases R <;> exact isInternalSetFormula_rel_iff.mpr ⟨ofNat_mem_ω 2, by simp [setRelCode], ht 0,
    ht 1⟩

/-- Instantiating a primitive relation is literally the original native atom. -/
theorem internalSetPredicateCall_primitive {X n : V} (R : Language.Set.Rel 2)
    (v : Fin 2 → V) (hv : ∀ i, IsInternalSetTerm X n (v i)) :
    internalSetPredicateCall X n (nativePrimitiveRelationBody R) v =
      internalSetRel (setRelCode 2 R) (v 0) (v 1) := by
  simp only [internalSetPredicateCall, nativePrimitiveRelationBody, internalSetSubst,
    internalSetSubstAt_rel zero_mem_ω, internalSetSubstBoundAt_zero, internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar]
  exact congrArg₂ _ (quoteInternalAssignment_value v (fun i ↦ mem_internalSetTerms.mpr (hv i)) 0)
    (quoteInternalAssignment_value v (fun i ↦ mem_internalSetTerms.mpr (hv i)) 1)

/-- The extra relations can be assigned arbitrary typed native formulas.
The two old relation symbols always keep their literal interpretation. -/
noncomputable def nativeSetExpansion {E : ℕ → Type}
    (P : {r : ℕ} → E r → V) (hP : ∀ {r} (e : E r), IsInternalSetFormula (∅ : V) (r : V) (P e)) :
    NativeSetRelationAssignment (Language.setWithRelations E) V where
  body := Sum.elim nativePrimitiveRelationBody P
  typed a := by
    rcases a with R | e
    · exact nativePrimitiveRelationBody_typed R
    · exact hP e

/-- The single-hole special case also accepts nonstandard-depth bodies. -/
noncomputable def nativeSetPredicateExpansion {r : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) :
    NativeSetRelationAssignment (Language.setWithRelations (Language.SingleSetRelation r)) V :=
  nativeSetExpansion (fun _ ↦ p) (fun a ↦ a.down ▸ hp)

theorem nativeSetPredicateExpansion_symbol {r : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) :
    (nativeSetPredicateExpansion hp).body (Language.singleSetRelationSymbol r) = p := rfl

variable {E : ℕ → Type} (P : {r : ℕ} → E r → V)
    (hP : ∀ {r} (e : E r), IsInternalSetFormula (∅ : V) (r : V) (P e))
local notation "qt" => quoteTerm setFuncCode (natCode (V := V))
local notation "qf" => quoteFormula setFuncCode setRelCode (natCode (V := V))

theorem nativeSetExpansion_value_rel {n : ℕ} (R : Language.Set.Rel 2)
    (v : Fin 2 → SyntacticSemiterm (Language.setWithRelations E) n) :
    (nativeSetExpansion P hP).value (.rel (Sum.inl R) v) =
      internalSetRel (setRelCode 2 R) (qt (setVariableTerm (v 0))) (qt (setVariableTerm (v 1))) :=
  internalSetPredicateCall_primitive R _ (fun i ↦
    IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (v i)))

private theorem forget_mapped_term {n : ℕ} (t : SyntacticSemiterm ℒₛₑₜ n) :
    setVariableTerm (Semiterm.lMap (Language.toSetWithRelations E) t) = t := by
  cases t with
  | bvar => rfl
  | fvar => rfl
  | func f => exact isEmptyElim f

private theorem expanded_relation {n : ℕ} (R : Language.Set.Rel n) :
    (Language.toSetWithRelations E).rel R = Sum.inl R := rfl

theorem nativeSetExpansion_value_nrel {n : ℕ} (R : Language.Set.Rel 2)
    (v : Fin 2 → SyntacticSemiterm (Language.setWithRelations E) n) :
    (nativeSetExpansion P hP).value (.nrel (Sum.inl R) v) =
      internalSetNRel (setRelCode 2 R) (qt (setVariableTerm (v 0))) (qt (setVariableTerm (v 1)))
        := by
  change internalSetNeg ((nativeSetExpansion P hP).value (.rel (Sum.inl R) v)) = _
  rw [nativeSetExpansion_value_rel, internalSetNeg_rel]

/-- Interpreting any embedded pure formula gives its usual code, not merely
an equivalent formula. The assigned predicates need not be quotations. -/
theorem nativeSetExpansion_value_lMap {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) :
    (nativeSetExpansion P hP).value (Semiformula.lMap (Language.toSetWithRelations E) φ) =
      qf φ := by
  induction φ with
  | @rel n k R v =>
    cases R <;> simp only [Semiformula.lMap_rel, expanded_relation,
      nativeSetExpansion_value_rel, quoteSetFormula_rel, Function.comp_apply, forget_mapped_term]
  | @nrel n k R v =>
    cases R <;> simp only [Semiformula.lMap_nrel, expanded_relation,
      nativeSetExpansion_value_nrel, quoteSetFormula_nrel, Function.comp_apply, forget_mapped_term]
  | verum => rfl
  | falsum => rfl
  | and φ ψ ih jh => exact congrArg₂ internalSetAnd ih jh
  | or φ ψ ih jh => exact congrArg₂ internalSetOr ih jh
  | all φ ih => exact congrArg internalSetAll ih
  | exs φ ih => exact congrArg internalSetExs ih

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelationalProofReplay -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
namespace NativeSetRelationAssignment
variable {L : Language} [L.Relational] {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (I : NativeSetRelationAssignment L V)
local notation "qt" => quoteTerm setFuncCode (natCode (V := V))

/-- For relational languages it is enough to give the two actions on
variables. The correctness of the simultaneous action beneath any number
of quantifiers follows from substitution fusion on the native bodies. -/
theorem subst_value_of_actions {n l : ℕ} (R : SyntacticRew L n l) (p : Semiproposition L n)
    {b f : V} (hb : b ∈ internalSetTerms (ω : V) (l : V) ^ (n : V))
    (hf : f ∈ internalSetTerms (ω : V) (l : V) ^ (ω : V))
    (hB : ∀ i : Fin n, b ‘ (i.val : V) = qt (setVariableTerm (R (.bvar i))))
    (hF : ∀ x : ℕ, f ‘ (x : V) = qt (setVariableTerm (R (.fvar x)))) :
    internalSetSubst (ω : V) (l : V) b f (I.value p) = I.value (R ▹ p) := by
  let S : SyntacticRew ℒₛₑₜ n l := Rew.bind
    (fun i ↦ setVariableTerm (R (.bvar i))) (fun x ↦ setVariableTerm (R (.fvar x)))
  have hRS (t : SyntacticSemiterm L n) : setVariableTerm (R t) = S (setVariableTerm t) := by
    cases t with
    | bvar => rfl
    | fvar => rfl
    | func g => exact isEmptyElim g
  have hS : IsInternalSetRewQuotation (ω : V) ω (l : V) natCode natCode S b f :=
    ⟨ofNat_mem_ω, hb, hf, hB, hF⟩
  exact I.substAt_value p R S zero_mem_ω (by simp) hS.at_zero hRS

/-- The actual Tait interpretation, including the eigenvariable, free-name
shift and term instantiation laws; there are no obligations on a relation
assignment other than typing its native bodies. -/
noncomputable def proofInterpretation : NativeSetProofInterpretation L V where
  formula := I.value
  term := fun t ↦ qt (setVariableTerm t)
  open_formula := I.value_formula
  open_term := fun t ↦ IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm t)
  map_neg := I.value_neg
  map_verum := rfl
  map_and _ _ := rfl
  map_or _ _ := rfl
  map_all _ := rfl
  map_exs _ := rfl
  map_shift p := by
    symm
    apply I.subst_value_of_actions Rew.shift p (IsInternalAssignment.empty _).2
      internalSetFreeShiftMap_mem_function (fun i ↦ Fin.elim0 i)
    intro x
    exact internalSetFreeShiftMap_value (ofNat_mem_ω x)
  map_free p := by
    symm
    apply I.subst_value_of_actions Rew.free p
      (internalSetBoundSingletonMap_mem_function (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,
        zero_mem_ω⟩))
      internalSetFreeShiftMap_mem_function
    · intro i
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst i
      exact internalSetBoundSingletonMap_value _
    · intro x
      exact internalSetFreeShiftMap_value (ofNat_mem_ω x)
  map_subst p t := by
    symm
    apply I.subst_value_of_actions (Rew.subst ![t]) p
      (internalSetBoundSingletonMap_mem_function (IsInternalSetTerm.quoteTerm _ ofNat_mem_ω
        (setVariableTerm t)))
      internalSetFreeIdentityMap_mem_function
    · intro i
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst i
      exact internalSetBoundSingletonMap_value _
    · intro x
      exact internalSetFreeIdentityMap_value (ofNat_mem_ω x)

/-- Uniform proof instantiation: the source proof is fixed but every
interpretation of its predicate symbols may have nonstandard logical depth. -/
theorem instantiate_proof [L.DecidableEq] {S : Theory L} {T : V} {σ : Sentence L}
    (hS : ∀ θ ∈ S, InternalSetTaitProvable T ({I.value (θ : Proposition L)} : V))
    (hσ : S ⊢ σ) : InternalSetTaitProvable T ({I.value (σ : Proposition L)} : V) :=
  I.proofInterpretation.replay_theorem hS hσ

end NativeSetRelationAssignment
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFWitnessedInstances -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Evidence for a membership-bounded matrix with a finite external
prefix of unrestricted existential quantifiers. The witnesses belong to
the model's HF, so they need not be externally finite or quotable. -/
inductive HFWitnessedInstance (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    {n : ℕ} → Semisentence ℒₛₑₜ n → (Fin n → V) → Prop
  | bounded {n} {φ : Semisentence ℒₛₑₜ n} {e : Fin n → V} (hφ : IsMembershipBounded φ)
      (h : V ⊧/e φ) : HFWitnessedInstance V φ e
  | exs {n} {φ : Semisentence ℒₛₑₜ (n + 1)} {e : Fin n → V} {d : V}
      (hd : d ∈ cumulativeHierarchy (ω : V)) (h : HFWitnessedInstance V φ (d :> e)) :
      HFWitnessedInstance V (∃¹ φ) e

namespace HFWitnessedInstance

/-- Eliminate the temporary HF names by actual existential inference
before discharging the name assumptions for the outer parameters. -/
theorem namedConsequences {n} {φ : Semisentence ℒₛₑₜ n} {e : Fin n → V}
    (h : HFWitnessedInstance V φ e) (C : V)
    (hc : (fun i : Fin n ↦ internalSetHFDecode (C ‘ (i.val : V))) = e) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
      (internalSetHFNameAssignment (n : V) C) (quoteSetSemisentence φ) := by
  induction h generalizing C with
  | bounded hφ h =>
    exact internalSetZFNamedConsequences_hf_membershipBounded hφ C (hc.symm ▸ h)
  | @exs n φ e d hd _ ih =>
    obtain ⟨D, _, hD⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hd
    have hC := internalSetHFDecode_rawPrepend_values (n := n) C D
    rw [hD, hc] at hC
    have hw := ih (internalSetRawAssignmentPrepend (n : V) D C) hC
    have hp : IsInternalSetFormula (∅ : V) (succ (n : V)) (quoteSetSemisentence φ) := by
      simpa only [num_succ_def] using isInternalSetFormula_quoteSetSemisentence (∅ : V) φ
    apply internalSetZFNamedConsequences_exs_hf (d := D) hp
    simpa only [num_succ_def] using hw

/-- Only parameters (not witnesses) need supplied positive naming
proofs, and the arbitrary native side context is left unchanged. -/
theorem nativeRule {n : ℕ} {φ : Semisentence ℒₛₑₜ n} {e : Fin n → V}
    (h : HFWitnessedInstance V φ e) (c : Fin n → V) (hc : ∀ i, internalSetHFDecode (c i) = e i)
    {b Γ : V} (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V))
    (hΓ : IsInternalSetSequent Γ)
    (hNames : ∀ i : Fin n, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ (i.val : V)) (internalSetHFName (c i))) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b φ) Γ) := by
  let A := quoteInternalFiniteSet c Finset.univ
  have hA (i : Fin n) : c i ∈ A := mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let C := quoteInternalAssignment A c
  have hRead (i : Fin n) : C ‘ (i.val : V) = c i := quoteInternalAssignment_value c hA i
  have hn := h.namedConsequences C (funext fun i ↦
    (congrArg internalSetHFDecode (hRead i)).trans (hc i))
  apply hn.of_instances (ofNat_mem_ω n) (fun _ hi ↦ internalSetHFNameAssignment_formula hi) hb hΓ
  intro i hi
  obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
  rw [internalSetHFNameAssignment_value hi, hRead]
  exact hNames j

end HFWitnessedInstance
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNamedTermReplay -/

namespace FFL.FirstOrder.SetTheory
section

/-- Instantiate a fixed rule at a finite list of actual native open
terms. The free labels of the terms need not be externally standard. -/
noncomputable def nativeRuleAt {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {n : ℕ} (w : Fin n → V) (φ : Semisentence ℒₛₑₜ n) : V :=
  nativeRuleInstance (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) w) φ

def projectRuleFormula {n m : ℕ} (σ : Fin n → Fin m) (φ : Semisentence ℒₛₑₜ n) :
    Semisentence ℒₛₑₜ m := Rew.subst (fun i ↦ (.bvar (σ i) : ClosedSemiterm ℒₛₑₜ m)) ▹ φ

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem nativeRuleAt_project {n m : ℕ} (w : Fin m → V)
    (hw : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (w i)) (σ : Fin n →
      Fin m) (φ : Semisentence ℒₛₑₜ n) :
    nativeRuleAt w (projectRuleFormula σ φ) = nativeRuleAt (w ∘ σ) φ := by
  let ht := fun i ↦ mem_internalSetTerms.mpr (hw i)
  let hs := fun i ↦ ht (σ i)
  apply nativeRuleInstance_project σ φ (quoteInternalAssignment_valid w ht).2
    (quoteInternalAssignment_valid (w ∘ σ) hs).2
  intro i
  exact (quoteInternalAssignment_value w ht (σ i)).trans (quoteInternalAssignment_value (w ∘ σ)
    hs i).symm

/-- In the set language the only terms are free and bound variables. -/
inductive NamedTermKind | bound | free

namespace NamedTermKind

noncomputable def code (k : NamedTermKind) (i : V) : V :=
  match k with
  | .bound => internalSetBvar i
  | .free => internalSetFvar i

def tag : NamedTermKind → ℕ | .bound => 0 | .free => 1

def stored : Fin 2 → Fin 5 := ![3, 4]
def lookup : NamedTermKind → Fin 3 → Fin 5
  | .bound => ![0, 2, 4]
  | .free => ![0, 1, 4]
def termValue : Fin 4 → Fin 5 := ![0, 1, 2, 3]

def ctor (k : NamedTermKind) : Semisentence ℒₛₑₜ 2 := boundedTaggedKPairGraph k.tag #0 #1

theorem eval_ctor (k : NamedTermKind) (e : Fin 2 → V) :
    V ⊧/e k.ctor ↔ e 0 = k.code (e 1) := by
  cases k <;> simp [ctor, tag, code, eval_boundedTaggedKPairGraph_iff, internalSetBvar,
    internalSetFvar]

/-- A term witness in slot 3 denotes its payload index in slot 4.
Bound variables read v, free variables read ε. Lookup is total, so no
extra object-level assumption on either assignment is needed. -/
theorem zf_lookup (k : NamedTermKind) :
    𝗭𝗙 ⊢ ∀¹* (projectRuleFormula stored k.ctor 🡒 (projectRuleFormula k.lookup value.dfn 🡒
      projectRuleFormula termValue internalSetTermValue.dfn)) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  cases k <;> simp only [models_iff, Semiformula.eval_allClosure] <;> intro e
  · suffices e 3 = internalSetBvar (e 4) → e 0 = (e 2) ‘ (e 4) →
        e 0 = internalSetTermValue (e 1) (e 2) (e 3) by
      simpa [projectRuleFormula, stored, lookup, termValue, eval_ctor, code] using this
    intro h1 h2; rw [h1, h2]; simp
  · suffices e 3 = internalSetFvar (e 4) → e 0 = (e 1) ‘ (e 4) →
        e 0 = internalSetTermValue (e 1) (e 2) (e 3) by
      simpa [projectRuleFormula, stored, lookup, termValue, eval_ctor, code] using this
    intro h1 h2; rw [h1, h2]; simp

/-- Replay at (out,ε,v,storedTerm,index), retaining the entire side
context. The conclusion is the four-argument term-value atom, with
no index carried into its argument list. -/
theorem replay (k : NamedTermKind) (w : Fin 5 → V)
    (hw : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (w i)) {Γ : V} (hΓ : IsInternalSetSequent Γ)
    (hCtor : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt (w ∘ stored)
      k.ctor) Γ))
    (hRead : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt (w ∘
      k.lookup) value.dfn) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleAt (w ∘ termValue) internalSetTermValue.dfn) Γ) := by
  let b := quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) w
  have hb := (quoteInternalAssignment_valid w (fun i ↦ mem_internalSetTerms.mpr (hw i))).2
  have h := nativeZFRule_replay _ k.zf_lookup hΓ hb
  rw [nativeRuleInstance_imp, nativeRuleInstance_imp] at h
  change InternalSetTaitProvable _ (insert (internalSetImp (nativeRuleAt w (projectRuleFormula
    stored k.ctor))
    (internalSetImp (nativeRuleAt w (projectRuleFormula k.lookup value.dfn))
      (nativeRuleAt w (projectRuleFormula termValue internalSetTermValue.dfn)))) Γ) at h
  rw [nativeRuleAt_project w hw stored, nativeRuleAt_project w hw k.lookup,
    nativeRuleAt_project w hw termValue] at h
  exact (h.modusPonens_context hCtor).modusPonens_context hRead

/-- Two supplied positive HF names identify the stored syntax and its
index. All other terms, including the value and both assignments, are
unrestricted; the assignment read itself must be an actual native proof. -/
theorem replay_of_names (k : NamedTermKind) (w : Fin 5 → V)
    (hw : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (w i)) {Γ : V} (hΓ : IsInternalSetSequent Γ)
    {ct ci : V} (hc : internalSetHFDecode ct = k.code (internalSetHFDecode ci))
    (ht : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (w 3) (internalSetHFName ct)) Γ))
    (hi : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (w 4) (internalSetHFName ci)) Γ))
    (hRead : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt (w ∘
      k.lookup) value.dfn) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleAt (w ∘ termValue) internalSetTermValue.dfn) Γ) := by
  apply k.replay w hw hΓ _ hRead
  apply internalSetZFProvable_hf_membershipBounded_instances
    (boundedTaggedKPairGraph_membershipBounded k.tag #0 #1) ![ct, ci] (w ∘ stored)
    ((k.eval_ctor _).mpr hc) (fun j ↦ hw (stored j)) hΓ
  intro j
  exact Fin.cases ht (fun j ↦ Fin.cases hi (fun j ↦ Fin.elim0 j) j) j

end NamedTermKind
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTemplateProjectionSupport -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable abbrev projectionTuple {n m : ℕ} (σ : Fin n → Fin m) : V :=
  quoteNativeTuple (fun i ↦ internalSetBvar ((σ i).val : V))

private theorem projectionTuple_typed {n m : ℕ} (σ : Fin n → Fin m) (D : V) :
    projectionTuple σ ∈ internalSetTerms D (m : V) ^ (n : V) :=
  quoteNativeTuple_mem_function _ (fun i ↦ mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr
    ⟨ofNat_mem_ω m, (mem_natCast_iff_exists_fin m _).mpr ⟨σ i, rfl⟩⟩))

private theorem boundRename_on {n m : ℕ} (σ : Fin n → Fin m) {D p : V} (hD : D ⊆
  (ω : V)) (hp : IsInternalSetFormula D (n : V) p) :
    internalSetBoundRename σ p =
      internalSetSubst D (m : V) (projectionTuple σ) (internalSetFreeIdentity D) p := by
  apply internalSetSubst_eq_of_agree hp (ofNat_mem_ω m) (ofNat_mem_ω m)
    (internalSetBoundRenamingMap_mem_function σ)
    (projectionTuple_typed σ D) (internalSetFreeIdentityMap_mem_function_context (ofNat_mem_ω m))
    (internalSetFreeIdentity_mem_function (ofNat_mem_ω m)) hD (subset_refl D)
  · intro j hj
    obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin n j).mp hj
    exact (internalSetBoundRenamingMap_value σ i).trans (quoteNativeTuple_value (fun j ↦
      internalSetBvar ((σ j).val : V)) i).symm
  · intro j hj
    exact (internalSetFreeIdentityMap_value (hD j hj)).trans (internalSetFreeIdentity_value hj).symm

theorem IsInternalSetFormula.boundRename_on {n m : ℕ} {D p : V} (hp : IsInternalSetFormula D (n :
  V) p)
    (hD : D ⊆ (ω : V)) (σ : Fin n →
      Fin m) : IsInternalSetFormula D (m : V) (internalSetBoundRename σ p) := by
  rw [SetTheory.boundRename_on σ hD hp]
  exact hp.subst (ofNat_mem_ω m) (projectionTuple_typed σ D)
    (internalSetFreeIdentity_mem_function (ofNat_mem_ω m))

/-- A renamed native predicate reads just the selected bound arguments;
all free names may be interpreted by any zero-context term map on D. -/
theorem internalSetSubst_boundRename_select {n m : ℕ} (σ : Fin n → Fin m) {D p b f : V}
    (hp : IsInternalSetFormula D (n : V) p) (hD : D ⊆ (ω : V))
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ (m : V)) (hf : f ∈ internalSetTerms (ω : V) 0 ^ D) :
    internalSetSubst (ω : V) 0 b f (internalSetBoundRename σ p) =
      internalSetSubst (ω : V) 0 (quoteNativeTuple (fun i ↦ b ‘ ((σ i).val : V))) f p := by
  rw [boundRename_on σ hD hp]
  apply internalSetSubst_comp hp (D₁ := D) (D₂ := D) (D₃ := D)
  have ht (i : Fin n) :=
    range_subset_of_mem_function hb _ (value_mem_range hb ((mem_natCast_iff_exists_fin m _).mpr
      ⟨σ i, rfl⟩))
  refine ⟨ofNat_mem_ω m, zero_mem_ω, zero_mem_ω, projectionTuple_typed σ D,
    internalSetFreeIdentity_mem_function (ofNat_mem_ω m),
    hb, hf, quoteNativeTuple_mem_function _ ht, hf, subset_refl _, subset_refl _, subset_refl _,
      ?_, ?_⟩
  · intro j hj
    obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin n j).mp hj
    change internalSetTermSubst b f ((quoteNativeTuple _) ‘ (i.val : V)) = _
    rw [quoteNativeTuple_value, internalSetTermSubst_bvar, quoteNativeTuple_value]
  · intro j hj; rw [internalSetFreeIdentity_value hj, internalSetTermSubst_fvar]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSchematicAtomNames -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation

/-- A numeral name for a variable term in any relational language. -/
def schematicTermCode {L : Language} [L.Relational] {n : ℕ} (t : SyntacticSemiterm L n) :
  SetCodeExpr :=
  match t with
  | .bvar i => .pair (.nat 0) (.nat i.val)
  | .fvar i => .pair (.nat 1) (.nat i)
  | .func f _ => isEmptyElim f

def schematicTermCarrier (n : ℕ) : Semisentence ℒₛₑₜ 1 :=
  f“T. !internalSetTerms.dfn T (!isω) (!((SetCodeExpr.nat n).name))”

def schematicTupleName {L : Language} [L.Relational] {n k : ℕ} (v : Fin k → SyntacticSemiterm L n) :
    Semisentence ℒₛₑₜ 1 :=
  quoteInternalAssignment.dfn (schematicTermCarrier n) (fun i ↦ schematicTermCode (v i))

def schematicPrimitiveAtomGraph {L : Language} [L.Relational] {n : ℕ} (R : Language.Set.Rel 2)
    (v : Fin 2 → SyntacticSemiterm L n) : Semisentence ℒₛₑₜ 2 :=
  f“q p. !internalSetRel.dfn q (!((setRelCodeExpr 2 R).name))
    (!((schematicTermCode (v 0)).name)) (!((schematicTermCode (v 1)).name))”

/-- The output is the encoded result of interpreting a positive atom. Only
the external atom and its argument tuple are compiled here; the input
predicate code remains a variable of the object language. -/
def schematicAtomGraph {r k n : ℕ}
    (a : (Language.setWithRelations (Language.SingleSetRelation r)).Rel k)
    (v : Fin k → SyntacticSemiterm (Language.setWithRelations (Language.SingleSetRelation r)) n) :
    Semisentence ℒₛₑₜ 2 :=
  match a with
  | Sum.inl .eq => schematicPrimitiveAtomGraph .eq v
  | Sum.inl .mem => schematicPrimitiveAtomGraph .mem v
  | Sum.inr _ => f“q p. !internalSetSubst.dfn q (!isω) (!((SetCodeExpr.nat n).name))
      (!(schematicTupleName v)) (!isEmpty) p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem value_schematicTermCode {L : Language} [L.Relational] {n : ℕ} (t :
  SyntacticSemiterm L n) :
    (schematicTermCode t).value (V := V) = quoteTerm setFuncCode natCode (setVariableTerm t) := by
  cases t with
  | bvar i => simp [schematicTermCode, SetCodeExpr.value, setVariableTerm]
  | fvar i => simp [schematicTermCode, SetCodeExpr.value, setVariableTerm, natCode]
  | func f _ => exact isEmptyElim f

instance schematicTermCarrier.defined (n : ℕ) :
    ℒₛₑₜ-function₀[V] (internalSetTerms (ω : V) (n : V)) via schematicTermCarrier n :=
  ⟨fun e ↦ by simp [schematicTermCarrier]⟩

instance schematicTupleName.defined {L : Language} [L.Relational] {n k : ℕ} (v : Fin k →
  SyntacticSemiterm L n) :
    ℒₛₑₜ-function₀[V] (quoteInternalAssignment (internalSetTerms (ω : V) (n : V))
      (fun i ↦ quoteTerm setFuncCode natCode (setVariableTerm (v i)))) via schematicTupleName v
        := by
  simpa only [schematicTupleName, value_schematicTermCode] using
    (quoteInternalAssignment.defined (internalSetTerms (ω : V) (n : V))
      (schematicTermCarrier n) (fun i ↦ schematicTermCode (v i)))


theorem eval_schematicAtomGraph {r k n : ℕ} {p : V} (hp : IsInternalSetFormula (∅ : V) (r : V) p)
    (a : (Language.setWithRelations (Language.SingleSetRelation r)).Rel k)
    (v : Fin k → SyntacticSemiterm (Language.setWithRelations (Language.SingleSetRelation r)) n)
    (e : Fin 2 → V) (he : e 1 = p) :
    V ⊧/e (schematicAtomGraph a v) ↔ e 0 = (nativeSetPredicateExpansion hp).value (.rel a v) := by
  rcases a with R | i
  · cases R <;>
      rw [show (nativeSetPredicateExpansion hp).value (.rel (Sum.inl _) v) = _ from
        nativeSetExpansion_value_rel (E := Language.SingleSetRelation r) (fun _ ↦ p)
          (fun i ↦ i.down ▸ hp) _ v] <;> simp [schematicAtomGraph, schematicPrimitiveAtomGraph]
  · change V ⊧/e (f“q p. !internalSetSubst.dfn q (!isω) (!((SetCodeExpr.nat n).name))
        (!(schematicTupleName v)) (!isEmpty) p” : Semisentence ℒₛₑₜ 2) ↔ _
    let b := quoteInternalAssignment (internalSetTerms (ω : V) (n : V))
          (fun j ↦ quoteTerm setFuncCode natCode (setVariableTerm (v j)))
    rw [Semiformula.eval_nestFormulae_of_eq ![e 0, (ω : V), (n : V), b, (∅ : V), p]
      (by simp [Fin.forall_fin_succ, he, b, isEmpty_iff_eq_empty])]
    simp [b, NativeSetRelationAssignment.value, nativeSetPredicateExpansion, nativeSetExpansion,
      internalSetPredicateCall]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetExpandedSchemaReplay -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation

/-- Instantiate a fixed set-theoretic formula pattern with a formula
of the expanded language (which may itself mention the new predicates). -/
def InternalSetFormulaTemplate.instantiateExpanded {E : ℕ → Type} {n : ℕ} :
    {m : ℕ} → InternalSetFormulaTemplate n m →
    Semiproposition (Language.setWithRelations E) n →
      Semiproposition (Language.setWithRelations E) m
  | _, .rel R i j, _ => .rel (Sum.inl R) ![#i, #j]
  | _, .hole σ, p => Rew.subst (fun i ↦ #(σ i)) ▹ p
  | _, .neg a, p => ∼(a.instantiateExpanded p)
  | _, .and a b, p => a.instantiateExpanded p ⋏ b.instantiateExpanded p
  | _, .or a b, p => a.instantiateExpanded p ⋎ b.instantiateExpanded p
  | _, .all a, p => ∀¹ (a.instantiateExpanded p)
  | _, .exs a, p => ∃¹ (a.instantiateExpanded p)

/-- A schematic proof may cite a pure ZF axiom or instances of the two
schemas in the expanded language. We use their open matrices; in
particular no assumption about preservation of a *least* parameter
bound is made when a substituted predicate ignores an argument. -/
inductive ExpandedSetZFSchema (E : ℕ → Type) : Proposition (Language.setWithRelations E) →
  Prop where
  | pure (θ : Sentence ℒₛₑₜ) (hθ : θ ∈ (𝗭𝗙 : Theory ℒₛₑₜ)) :
    ExpandedSetZFSchema E (Semiformula.lMap (Language.toSetWithRelations E) (θ : Proposition ℒₛₑₜ))
  | separation (φ : Semiproposition (Language.setWithRelations E) 1) :
    ExpandedSetZFSchema E (separationTemplate.instantiateExpanded φ)
  | replacement (φ : Semiproposition (Language.setWithRelations E) 2) :
    ExpandedSetZFSchema E (replacementTemplate.instantiateExpanded φ)

/-- A schema of open propositions over an expanded language. -/
abbrev ExpandedSchema (L : Language) := Set (Proposition L)

/-- The theory of universal closures of the open propositions in a schema. -/
def ExpandedSchema.toTheory {L : Language} (S : ExpandedSchema L) : Theory L :=
  {σ | ∃ φ ∈ S, σ = φ.univCl}

/-- The source theory at the level of open proof schemata. -/
def expandedSetZFAxioms (E : ℕ → Type) : ExpandedSchema (Language.setWithRelations E) :=
  Set.ofPred (ExpandedSetZFSchema E)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {E : ℕ → Type} (P : {r : ℕ} → E r → V)
    (hP : ∀ {r} (e : E r), IsInternalSetFormula (∅ : V) (r : V) (P e))

/-- The bound-variable rearrangements in a template commute even with
predicates of nonstandard native depth. -/
theorem NativeSetRelationAssignment.value_boundRename {L : Language} [L.Relational]
    (I : NativeSetRelationAssignment L V) {n m : ℕ} (σ : Fin n → Fin m) (φ : Semiproposition L n) :
    I.value (Rew.subst (fun i ↦ #(σ i)) ▹ φ) = internalSetBoundRename σ (I.value φ) := by
  symm
  apply I.substAt_value φ (Rew.subst (fun i ↦ #(σ i))) (Rew.subst (fun i ↦ #(σ i))) zero_mem_ω
  · simpa only [internalSetSubstContextAt_zero] using ofNat_mem_ω (V := V) m
  · simpa only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero]
      using (internalSetBoundRenamingMap_certificate (V := V) σ)
  · intro t
    cases t with
    | bvar => rfl
    | fvar => rfl
    | func f => exact isEmptyElim f

theorem InternalSetFormulaTemplate.value_instantiateExpanded {n m : ℕ} (a :
  InternalSetFormulaTemplate n m)
    (φ : Semiproposition (Language.setWithRelations E) n) :
    (nativeSetExpansion P hP).value (a.instantiateExpanded φ) =
      a.nativeValue ((nativeSetExpansion P hP).value φ) := by
  induction a with
  | rel R i j =>
    exact nativeSetExpansion_value_rel P hP R ![#i, #j]
  | hole σ => exact (nativeSetExpansion P hP).value_boundRename σ φ
  | neg a ih => exact ((nativeSetExpansion P hP).value_neg _).trans (congrArg internalSetNeg ih)
  | and a b ih jh => exact congrArg₂ internalSetAnd ih jh
  | or a b ih jh => exact congrArg₂ internalSetOr ih jh
  | all a ih => exact congrArg internalSetAll ih
  | exs a ih => exact congrArg internalSetExs ih

/-- A single native proof of the image of every *usable* axiom of the
schematic source, including the two schemas for expanded formulas. -/
theorem ExpandedSetZFSchema.provable_value {θ : Proposition (Language.setWithRelations E)}
    (hθ : ExpandedSetZFSchema E θ) : InternalSetZFProvable ((nativeSetExpansion P hP).value θ) := by
  cases hθ with
  | pure θ hθ =>
    rw [nativeSetExpansion_value_lMap, quoteFormula_coe_sentence]
    exact internalSetZFProvable_of_provable (Entailment.by_axm hθ)
  | separation φ =>
    rw [InternalSetFormulaTemplate.value_instantiateExpanded]
    exact IsInternalSetZFSchemaMatrix.zfProvable (Or.inl ⟨_,
      (nativeSetExpansion P hP).value_formula φ, rfl⟩)
  | replacement φ =>
    rw [InternalSetFormulaTemplate.value_instantiateExpanded]
    exact IsInternalSetZFSchemaMatrix.zfProvable (Or.inr ⟨_,
      (nativeSetExpansion P hP).value_formula φ, rfl⟩)

private theorem native_univCl_of_provable {L : Language} [L.Relational]
    (I : NativeSetRelationAssignment L V) {T : V} {φ : Proposition L}
    (h : InternalSetTaitProvable T ({I.value φ} : V)) :
    InternalSetTaitProvable T ({I.value (φ.univCl : Proposition L)} : V) := by
  rw [Semiformula.coe_univCl_eq_univCl', Semiformula.univCl']
  suffices ∀ m : ℕ, InternalSetTaitProvable T ({I.value (∀¹* Rew.fixitr 0 m ▹ φ)} : V) from
    this φ.fvSup
  intro m
  induction m with
  | zero => simpa using h
  | succ m ih =>
    simp only [LawfulSyntacticRewriting.allClosure_fixitr]
    set ψ := Rew.fix ▹ (∀¹* Rew.fixitr 0 m ▹ φ)
    have hψ : IsInternalSetFormula (ω : V) (1 : V) (I.value ψ) := I.value_formula ψ
    have hΓ : IsInternalSetSequent ({internalSetAll (I.value ψ)} : V) :=
      isInternalSetSequent_singleton_iff.mpr (isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω, hψ⟩)
    have hfree : I.value (Rew.free ▹ ψ) = internalSetSyntacticFree (I.value ψ) :=
      I.proofInterpretation.map_free ψ
    have hprem : InternalSetTaitProvable T ({internalSetSyntacticFree (I.value ψ)} : V) := by
      rw [← hfree]
      simpa [ψ] using ih
    exact (hprem.weaken (hΓ.shift.insert hψ.syntacticFree) (by simp)).all_rule hΓ (by simp)

/-- Sentence version: the source theory consists of the universal closures
of the open axioms. Close each axiom before interpreting it. -/
theorem expandedSetZFTheory_replay
    {σ : Sentence (Language.setWithRelations E)} (hσ : (expandedSetZFAxioms E).toTheory ⊢ σ) :
    InternalSetZFProvable ((nativeSetExpansion P hP).value (σ : Proposition _)) := by
  classical
  have : (Language.setWithRelations E).DecidableEq :=
    ⟨fun _ ↦ Classical.decEq _, fun _ ↦ Classical.decEq _⟩
  apply (nativeSetExpansion P hP).instantiate_proof (T := (internalSetZFAxioms : V)) _ hσ
  rintro _ ⟨φ, hφ, rfl⟩
  exact native_univCl_of_provable (nativeSetExpansion P hP)
    (ExpandedSetZFSchema.provable_value P hP hφ)

theorem expandedSinglePredicateZF_replay {r : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p)
    {σ : Sentence (Language.setWithRelations (Language.SingleSetRelation r))}
    (hσ : (expandedSetZFAxioms (Language.SingleSetRelation r)).toTheory ⊢ σ) :
    InternalSetZFProvable ((nativeSetPredicateExpansion hp).value (σ : Proposition _)) :=
  expandedSetZFTheory_replay (fun _ ↦ p) (fun a ↦ a.down ▸ hp) hσ

end
end FFL.FirstOrder.SetTheory

/-! ### ExpandedSetZFEquality -/

namespace FFL.FirstOrder.SetTheory
section
variable {E : ℕ → Type} {M : Type*} [Nonempty M]
variable [s : Tarski.Structure (Language.setWithRelations E) M]
variable [H : M↓[Language.setWithRelations E] ⊧* (expandedSetZFAxioms E).toTheory]

theorem expandedSetZF_models_open {φ : Proposition (Language.setWithRelations E)}
    (hφ : ExpandedSetZFSchema E φ) (f : ℕ → M) : Semiformula.Evalf (s := s) f φ := by
  have h : M↓[Language.setWithRelations E] ⊧ φ.univCl :=
    models_theory_iff.mp H _ ⟨φ, hφ, rfl⟩
  exact (Semiformula.eval_univCl (s := s) φ).mp h f

/-- The reduct is a ZF model even before identifying related elements. -/
theorem expandedSetZF_models_reduct :
    (s.lMap (Language.toSetWithRelations E)).toStruc ⊧* (𝗭𝗙 : Theory ℒₛₑₜ) := by
  constructor
  intro σ hσ
  let f : ℕ → M := fun _ ↦ Classical.ofNonempty
  have h := expandedSetZF_models_open (s := s) (ExpandedSetZFSchema.pure σ hσ) f
  have hr := Semiformula.eval_lMap.mp h
  simpa [models_iff] using hr

private theorem bvars_single {n : ℕ} (i : Fin n) :
    (fun x : Fin 1 ↦ (.bvar ((![i]) x) : SyntacticSemiterm (Language.setWithRelations E) n)) =
      ![#i] := by
  funext x
  exact Fin.cases rfl (fun j ↦ Fin.elim0 j) x

theorem separationTemplate_instantiateExpanded
    (φ : Semiproposition (Language.setWithRelations E) 1) :
    separationTemplate.instantiateExpanded φ = “∀ x, ∃ y, ∀ z, z ∈ y ↔ z ∈ x ∧ !φ z” := by
  simp only [separationTemplate, InternalSetFormulaTemplate.instantiateExpanded,
    InternalSetFormulaTemplate.iff,
    InternalSetFormulaTemplate.imp, bvars_single]
  rfl

/-- Separation for arbitrary formulas of the expanded language, in the
raw structure, with any assignment to parameters. -/
theorem expandedSetZF_separation (φ : Semiproposition (Language.setWithRelations E) 1) (f : ℕ → M)
    (X : M) :
    ∃ Y : M, ∀ z : M, s.rel (Sum.inl Language.Set.Rel.mem) ![z, Y] ↔
      s.rel (Sum.inl Language.Set.Rel.mem) ![z, X] ∧ Semiformula.Eval (s := s) ![z] f φ := by
  have h := expandedSetZF_models_open (ExpandedSetZFSchema.separation φ) f
  rw [separationTemplate_instantiateExpanded] at h
  have hmem (a b : M) : Semiformula.Operator.val (s := s) ![a, b] op(∈) ↔
      s.rel (Sum.inl Language.Set.Rel.mem) ![a, b] := by
    simp only [Semiformula.Operator.val, Semiformula.Operator.Mem.mem]; rfl
  have hAll : ∀ X : M, ∃ Y : M, ∀ z : M, s.rel (Sum.inl Language.Set.Rel.mem) ![z, Y] ↔
      s.rel (Sum.inl Language.Set.Rel.mem) ![z, X] ∧ Semiformula.Eval (s := s) ![z] f φ := by
    simpa [Semiformula.Evalf, hmem, Matrix.constant_eq_singleton] using h
  exact hAll X

/-- In a raw model, every unary definable predicate respects the possibly
nonliteral interpretation of equality. Separate inside a pair, then use
ordinary membership congruence on the resulting subset. -/
theorem expandedSetZF_unary_ext (φ : Semiproposition (Language.setWithRelations E) 1)
    (f : ℕ → M) {a b : M} (hab : s.rel (Sum.inl Language.Set.Rel.eq) ![a, b]) :
    Semiformula.Eval (s := s) ![a] f φ → Semiformula.Eval (s := s) ![b] f φ := by
  let : Tarski.Structure ℒₛₑₜ M := s.lMap (Language.toSetWithRelations E)
  let : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := expandedSetZF_models_reduct (s := s)
  let : M↓[ℒₛₑₜ] ⊧* (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ) :=
    ⟨fun θ hθ ↦ models_theory_iff.mp (inferInstance : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙) _
      (Or.inl (Or.inl (IsBasicSetTheoryAxiom.equality _ hθ)))⟩
  have hpair := models_theory_iff.mp (inferInstance : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙) _
    (Or.inl (Or.inl IsBasicSetTheoryAxiom.pairing))
  have hmem (a b : M) : Semiformula.Operator.val (L := ℒₛₑₜ) ![a, b] op(∈) ↔
      s.rel (Sum.inl Language.Set.Rel.mem) ![a, b] := by
    simp only [Semiformula.Operator.val, Semiformula.Operator.Mem.mem]; rfl
  have heq (a b : M) : Semiformula.Operator.val (L := ℒₛₑₜ) ![a, b] op(=) ↔
      s.rel (Sum.inl Language.Set.Rel.eq) ![a, b] := by
    simp only [Semiformula.Operator.val, Semiformula.Operator.Eq.eq]; rfl
  have hp : ∀ x y : M, ∃ z : M, ∀ w : M, s.rel (Sum.inl Language.Set.Rel.mem) ![w, z] ↔
      (s.rel (Sum.inl Language.Set.Rel.eq) ![w, x] ∨ s.rel (Sum.inl Language.Set.Rel.eq) ![w,
        y]) := by
    simpa [models_iff, hmem, heq] using hpair
  obtain ⟨X, hX⟩ := hp a b
  obtain ⟨Y, hY⟩ := expandedSetZF_separation φ f X
  have haX := (hX a).mpr (Or.inl (Tarski.Structure.Eq.eqv_refl (L := ℒₛₑₜ) a))
  have hYab : s.rel (Sum.inl Language.Set.Rel.mem) ![a, Y] ↔
    s.rel (Sum.inl Language.Set.Rel.mem) ![b, Y] := by
    apply Tarski.Structure.Eq.eqv_relExt (L := ℒₛₑₜ) Language.Set.Rel.mem (v := ![a, Y])
      (w := ![b, Y])
    intro i
    fin_cases i
    · exact hab
    · exact Tarski.Structure.Eq.eqv_refl (L := ℒₛₑₜ) Y
  exact fun ha ↦ ((hY b).mp (hYab.mp ((hY a).mpr ⟨haX, ha⟩))).2

/-- Changing one argument of any primitive relation to a related object
preserves its truth, because the corresponding section is unary definable. -/
private theorem expanded_rel_update {k : ℕ} (R : (Language.setWithRelations E).Rel k)
    (v : Fin k → M) (i : Fin k) (b : M) (h : s.rel (Sum.inl Language.Set.Rel.eq) ![v i, b]) :
    s.rel R v → s.rel R (Function.update v i b) := by
  let t (j : Fin k) : SyntacticSemiterm (Language.setWithRelations E) 1 :=
    if j = i then #0 else &(j.val)
  let φ : Semiproposition (Language.setWithRelations E) 1 := .rel R t
  let f (n : ℕ) := if h : n < k then v ⟨n, h⟩ else b
  have ev (x : M) : Semiformula.Eval (s := s) ![x] f φ ↔ s.rel R (Function.update v i x) := by
    rw [show φ = .rel R t from rfl, Semiformula.eval_rel]
    have ha : Semiterm.val (s := s) ![x] f ∘ t = Function.update v i x := by
      funext j
      by_cases he : j = i
      · subst j; simp [t]
      · simp [t, he, f, j.isLt]
    rw [ha]
  intro hv
  apply (ev b).mp
  apply expandedSetZF_unary_ext φ f h
  exact (ev (v i)).mpr (by simpa using hv)

theorem expandedSetZF_rel_ext {k : ℕ} (R : (Language.setWithRelations E).Rel k)
    {v w : Fin k → M} (h : ∀ i, s.rel (Sum.inl Language.Set.Rel.eq) ![v i, w i]) :
    s.rel R v → s.rel R w := by
  intro hv
  have step (F : Finset (Fin k)) : s.rel R (fun i ↦ if i ∈ F then w i else v i) := by
    induction F using Finset.induction_on with
    | empty => simpa using hv
    | @insert i F hi ih =>
      let t (j : Fin k) := if j ∈ F then w j else v j
      have hiw : s.rel (Sum.inl Language.Set.Rel.eq) ![t i, w i] := by
        simpa only [t, ite_eq_right hi] using h i
      have hh := expanded_rel_update R t i (w i) hiw ih
      have he : (fun j ↦ if j ∈ insert i F then w j else v j) = Function.update t i (w i) := by
        funext j
        by_cases e : j = i
        · subst j; simp
        · simp [e, t]
      exact he ▸ hh
  simpa using step Finset.univ

theorem expandedSetZF_models_equality :
    M↓[Language.setWithRelations E] ⊧* (𝗘𝗤 (Language.setWithRelations E) :
      Theory (Language.setWithRelations E)) := by
  let : Tarski.Structure ℒₛₑₜ M := s.lMap (Language.toSetWithRelations E)
  let : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := expandedSetZF_models_reduct (s := s)
  have hp {θ : Sentence ℒₛₑₜ} (hθ : θ ∈ (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ)) : M↓[ℒₛₑₜ] ⊧ θ :=
    models_theory_iff.mp (inferInstance : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙) _
      (Or.inl (Or.inl (IsBasicSetTheoryAxiom.equality _ hθ)))
  have heq₁ (a b : M) : Semiformula.Operator.val (L := ℒₛₑₜ) ![a, b] op(=) ↔
      s.rel (Sum.inl Language.Set.Rel.eq) ![a, b] := by
    simp only [Semiformula.Operator.val, Semiformula.Operator.Eq.eq]; rfl
  have heq₂ (v : Fin 2 → M) : Semiformula.Operator.val (s := s) v op(=) ↔
      s.rel (Sum.inl Language.Set.Rel.eq) ![v 0, v 1] := by
    rw [Matrix.fun_eq_vec_two v]
    simp only [Semiformula.Operator.val, Semiformula.Operator.Eq.eq]; rfl
  constructor
  intro σ hσ
  cases hσ with
  | refl =>
    simpa [models_iff, heq₁, heq₂] using hp Theory.IsEqAxiom.refl
  | symm =>
    simpa [models_iff, heq₁, heq₂] using hp Theory.IsEqAxiom.symm
  | trans =>
    simpa [models_iff, heq₁, heq₂] using hp Theory.IsEqAxiom.trans
  | funcExt f => exact isEmptyElim f
  | @relExt k R =>
    have he : ∀ m : Fin (k + k) → M,
        (∀ i : Fin k, s.rel (Sum.inl Language.Set.Rel.eq) ![m (i.addCast k), m (i.addNat k)]) →
        s.rel R (fun i ↦ m (i.addCast k)) → s.rel R (fun i ↦ m (i.addNat k)) :=
      fun _ h ↦ expandedSetZF_rel_ext R h
    simpa [models_iff, Semiformula.eval_rel, Function.comp_def, heq₂] using he

/-- No equality axioms for the new predicates need to be postulated.
Consequently proof by equality-normalized semantic completeness is valid
for the very same expanded theory used by native proof replay. -/
instance expandedSetZF_equality_subtheory (E : ℕ → Type) :
    (𝗘𝗤 (Language.setWithRelations E) : Theory (Language.setWithRelations E)) ⪯
      (expandedSetZFAxioms E).toTheory := by
  apply Entailment.WeakerThan.ofAxm!
  intro σ hσ
  apply Theory.Proof.complete.{0, 0}
  apply consequence_iff'.mpr
  intro M _ s hM
  exact models_theory_iff.mp (expandedSetZF_models_equality (s := s)) _ hσ

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSchematicReplaySentence -/

namespace FFL.FirstOrder.SetTheory
section

def unaryCodeGraph (f a : Semisentence ℒₛₑₜ 2) : Semisentence ℒₛₑₜ 2 :=
  f“q p. ∃ x, !a x p ∧ !f q x”

def binaryCodeGraph (f : Semisentence ℒₛₑₜ 3) (a b : Semisentence ℒₛₑₜ 2) :
    Semisentence ℒₛₑₜ 2 := f“q p. ∃ x y, !a x p ∧ !b y p ∧ !f q x y”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {r : ℕ}
local notation "S[" r "]" => Language.setWithRelations (Language.SingleSetRelation r)

/-- A parameter-free graph for interpreting a fixed schematic formula. The
recursion here is on the outer template only: p is a variable *of set theory*,
never an externally decoded formula. -/
def schematicFormulaGraph : {n : ℕ} → Semiproposition S[r] n → Semisentence ℒₛₑₜ 2
  | _, .rel a v => schematicAtomGraph a v
  | _, .nrel a v => unaryCodeGraph internalSetNeg.dfn (schematicAtomGraph a v)
  | _, .verum => f“q p. !internalSetVerum.dfn q”
  | _, .falsum => f“q p. !internalSetFalsum.dfn q”
  | _, .and a b => binaryCodeGraph internalSetAnd.dfn (schematicFormulaGraph a)
    (schematicFormulaGraph b)
  | _, .or a b => binaryCodeGraph internalSetOr.dfn (schematicFormulaGraph a)
    (schematicFormulaGraph b)
  | _, .all a => unaryCodeGraph internalSetAll.dfn (schematicFormulaGraph a)
  | _, .exs a => unaryCodeGraph internalSetExs.dfn (schematicFormulaGraph a)

theorem eval_schematicFormulaGraph {p : V} (hp : IsInternalSetFormula (∅ : V) (r : V) p)
    {n} (φ : Semiproposition S[r] n) (q : V) :
    V ⊧/![q, p] (schematicFormulaGraph φ) ↔ q = (nativeSetPredicateExpansion hp).value φ := by
  induction φ generalizing q with
  | rel a v => exact eval_schematicAtomGraph hp a v ![q, p] rfl
  | nrel a v =>
    have h (x : V) := eval_schematicAtomGraph hp a v ![x, p] rfl
    simp only [Matrix.cons_val_zero] at h
    simp [schematicFormulaGraph, unaryCodeGraph, h, NativeSetRelationAssignment.value]
  | verum => simp [schematicFormulaGraph, NativeSetRelationAssignment.value]
  | falsum => simp [schematicFormulaGraph, NativeSetRelationAssignment.value]
  | and a b ha hb => simp [schematicFormulaGraph, binaryCodeGraph, ha, hb,
    NativeSetRelationAssignment.value]
  | or a b ha hb => simp [schematicFormulaGraph, binaryCodeGraph, ha, hb,
    NativeSetRelationAssignment.value]
  | all a ha => simp [schematicFormulaGraph, unaryCodeGraph, ha, NativeSetRelationAssignment.value]
  | exs a ha => simp [schematicFormulaGraph, unaryCodeGraph, ha, NativeSetRelationAssignment.value]

/-- Uniform native proof existence after filling a relation symbol in σ.
The quantifier on p includes every well-formed native body of the indicated
arity, not only quotations of formulas of an externally fixed depth. -/
def schematicZFReplaySentence (σ : Sentence S[r]) : Sentence ℒₛₑₜ :=
  let G := schematicFormulaGraph (σ : Proposition S[r])
  f“∀ p, !IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat r).name)) p →
    ∃ q, !G q p ∧ !InternalSetZFProvable.dfn q”

theorem models_schematicZFReplaySentence (σ : Sentence S[r]) :
    V↓[ℒₛₑₜ] ⊧ schematicZFReplaySentence σ ↔
      ∀ p : V, ∀ hp : IsInternalSetFormula (∅ : V) (r : V) p,
        InternalSetZFProvable ((nativeSetPredicateExpansion hp).value (σ : Proposition _)) := by
  suffices (∀ p : V, IsInternalSetFormula (∅ : V) (r : V) p →
      ∃ q : V, V ⊧/![q, p] (schematicFormulaGraph (σ : Proposition S[r])) ∧
        InternalSetZFProvable q) ↔
      ∀ p : V, ∀ hp : IsInternalSetFormula (∅ : V) (r : V) p,
        InternalSetZFProvable ((nativeSetPredicateExpansion hp).value (σ : Proposition _)) by
    simpa [schematicZFReplaySentence, models_iff] using this
  constructor
  · intro h p hp
    obtain ⟨q, hq, hpr⟩ := h p hp
    exact (eval_schematicFormulaGraph hp _ q).mp hq ▸ hpr
  · intro h p hp
    exact ⟨_, (eval_schematicFormulaGraph hp _ _).mpr rfl, h p hp⟩

/-- The single object-theoretic ZF theorem corresponding to schematic
proof replay. No consistency, soundness, or ω-standardness assumption. -/
theorem zf_proves_schematicZFReplaySentence {σ : Sentence S[r]}
    (hσ : (expandedSetZFAxioms (Language.SingleSetRelation r)).toTheory ⊢ σ) :
    𝗭𝗙 ⊢ schematicZFReplaySentence σ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact (models_schematicZFReplaySentence σ).mpr (fun _ hp ↦ expandedSinglePredicateZF_replay hp hσ)

end
end FFL.FirstOrder.SetTheory

/-! ### ExpandedSetZFCompleteness -/

namespace FFL.FirstOrder.SetTheory
section

/-- Normalized equality and membership determine exactly the pure reduct.
No restriction is placed on the interpretations of the additional symbols. -/
theorem expandedSetZF_reduct_standard {E : ℕ → Type} {M : Type*}
    [SetStructure M] [s : Tarski.Structure (Language.setWithRelations E) M]
    [Tarski.Structure.Eq (Language.setWithRelations E) M]
    [Tarski.Structure.Mem (Language.setWithRelations E) M] :
    s.lMap (Language.toSetWithRelations E) = standardStructure M := by
  apply Tarski.Structure.ext
  · exact funext₃ fun _ f ↦ Empty.elim f
  · apply funext₃
    intro k r v
    cases r with
    | eq =>
      apply propext
      exact Tarski.Structure.eq_lang (L := Language.setWithRelations E) (v := v)
    | mem =>
      apply propext
      exact Tarski.Structure.mem_lang (L := Language.setWithRelations E) (v := v)

universe w in
/-- Completeness for expanded ZF can be used with the library's usual
set-theoretic models. Equality is normalized for the *expanded* language,
and the pure reduct is the genuine membership structure supplied to H. -/
theorem expandedSetZF_provable_of_models (E : ℕ → Type)
    (σ : Sentence (Language.setWithRelations E))
    (H : ∀ (M : Type w) [Nonempty M] [SetStructure M]
      [s : Tarski.Structure (Language.setWithRelations E) M]
      [Tarski.Structure.Eq (Language.setWithRelations E) M]
      [Tarski.Structure.Mem (Language.setWithRelations E) M]
      [M↓[Language.setWithRelations E] ⊧* (expandedSetZFAxioms E).toTheory] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
      s.lMap (Language.toSetWithRelations E) = standardStructure M →
        M↓[Language.setWithRelations E] ⊧ σ) :
    (expandedSetZFAxioms E).toTheory ⊢ σ := by
  apply Theory.Proof.complete_on_eq_models.{0, w} σ
  intro M hNonempty s hEq hMod
  let : SetStructure M := ⟨fun y x ↦ s.rel (Sum.inl Language.Set.Rel.mem) ![x, y]⟩
  let : Tarski.Structure.Mem (Language.setWithRelations E) M := ⟨fun _ _ ↦ Iff.rfl⟩
  have hr := expandedSetZF_reduct_standard (E := E) (M := M)
  have hZ := expandedSetZF_models_reduct (E := E) (M := M)
  rw [hr] at hZ
  let : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hZ
  exact H M hr

end
end FFL.FirstOrder.SetTheory

/-! ### ExpandedSetZFDefinableSchemas -/

namespace FFL.FirstOrder.SetTheory
section
variable {E : ℕ → Type} {V : Type*} [SetStructure V] [Nonempty V]
variable [s : Tarski.Structure (Language.setWithRelations E) V]
variable [V↓[Language.setWithRelations E] ⊧* (expandedSetZFAxioms E).toTheory]

private theorem two_slots {m : ℕ} (i j : Fin m) :
    (fun x : Fin 2 ↦ (.bvar ((![i, j]) x) : SyntacticSemiterm (Language.setWithRelations E) m)) =
      ![#i, #j] := by
  funext x
  exact Fin.cases rfl (fun y ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) y) x

theorem replacementTemplate_instantiateExpanded (φ : Semiproposition (Language.setWithRelations
  E) 2) :
    replacementTemplate.instantiateExpanded φ =
      “(∀ x, ∃! y, !φ x y) → ∀ X, ∃ Y, ∀ y, y ∈ Y ↔ ∃ x ∈ X, !φ x y” := by
  have hId :
      (Rew.subst (#0 :> fun i : Fin 1 ↦ #(BinderNotation.finSuccItr i 1)) :
        SyntacticRew (Language.setWithRelations E) 2 2) = Rew.id := by
    ext i
    · exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) j) i
    · rfl
  have hComp :
      (Rew.subst (#0 :> fun i : Fin 1 ↦ #(BinderNotation.finSuccItr i 2)) :
        SyntacticRew (Language.setWithRelations E) 2 3).comp (Rew.subst ![#1, #0]) =
          Rew.subst ![#2, #0] := by
    ext i
    · exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) j) i
    · rfl
  simp only [replacementTemplate, InternalSetFormulaTemplate.instantiateExpanded,
    InternalSetFormulaTemplate.iff, InternalSetFormulaTemplate.imp, two_slots]
  unfold Semiformula.existsUnique Semiformula.bexsMem
  simp only [← TransitiveRewriting.comp_app, hId, Rew.id_comp, hComp]
  rfl

omit [Nonempty V] in
theorem setExpansion_standardMem (hred : s.lMap (Language.toSetWithRelations E) =
  standardStructure V) :
    Tarski.Structure.Mem (Language.setWithRelations E) V := by
  constructor
  intro a b
  change (s.lMap (Language.toSetWithRelations E)).rel Language.Set.Rel.mem ![a, b] ↔ a ∈ b
  rw [hred]
  rfl

omit [Nonempty V] in
theorem setExpansion_standardEq (hred : s.lMap (Language.toSetWithRelations E) =
  standardStructure V) :
    Tarski.Structure.Eq (Language.setWithRelations E) V := by
  constructor
  intro a b
  change (s.lMap (Language.toSetWithRelations E)).rel Language.Set.Rel.eq ![a, b] ↔ a = b
  rw [hred]
  rfl

/-- Separation for an arbitrary predicate definable with parameters in
the expansion. No pure set-language definition of the predicate is used. -/
theorem expandedSetZF_separation_definable (hred : s.lMap (Language.toSetWithRelations E) =
  standardStructure V)
    (X : V) (P : V → Prop) (hP : (Language.setWithRelations E).DefinablePred P) :
    ∃ Y : V, ∀ z : V, z ∈ Y ↔ z ∈ X ∧ P z := by
  classical
  let : Inhabited V := Classical.inhabited_of_nonempty inferInstance
  let : Tarski.Structure.Mem (Language.setWithRelations E) V := setExpansion_standardMem hred
  obtain ⟨φ, hφ⟩ := hP
  let ψ := (Rew.rewriteMap φ.idxOfFVar) ▹ φ
  have hm (a b : V) : s.rel (Sum.inl Language.Set.Rel.mem) ![a, b] ↔ a ∈ b :=
    Tarski.Structure.Mem.mem (L := Language.setWithRelations E) a b
  simpa [hm, ψ, Semiformula.eval_rewriteMap, Matrix.constant_eq_singleton, hφ.iff] using
    expandedSetZF_separation (s := s) ψ φ.enumerateFVar X

/-- Global-functionality form directly extracted from the open expansion
schema. Parameters, as well as interpretations of relation symbols, vary. -/
theorem expandedSetZF_replacement_definable_total (hred : s.lMap (Language.toSetWithRelations E)
  = standardStructure V)
    (R : V → V → Prop) (hR : (Language.setWithRelations E).DefinableRel R) (hTotal : ∀ x : V,
      ∃! y : V, R x y)
    (X : V) : ∃ Y : V, ∀ y, y ∈ Y ↔ ∃ x ∈ X, R x y := by
  classical
  let : Inhabited V := Classical.inhabited_of_nonempty inferInstance
  let : Tarski.Structure.Eq (Language.setWithRelations E) V := setExpansion_standardEq hred
  let : Tarski.Structure.Mem (Language.setWithRelations E) V := setExpansion_standardMem hred
  obtain ⟨φ, hφ⟩ := hR
  let ψ := (Rew.rewriteMap φ.idxOfFVar) ▹ φ
  have h := expandedSetZF_models_open (s := s) (ExpandedSetZFSchema.replacement ψ) φ.enumerateFVar
  rw [replacementTemplate_instantiateExpanded] at h
  have hm : (∀ x : V, ∃! y : V, R x y) → ∀ D : V, ∃ Y : V, ∀ y, y ∈ Y ↔ ∃ x ∈ D, R x y := by
    simpa [Semiformula.Evalf, ψ, Semiformula.eval_rewriteMap, Matrix.constant_eq_singleton,
      Matrix.comp_vecCons', hφ.iff] using h
  exact hm hTotal X

/-- Replacement only needs uniqueness on the specified set X. Outside X
the defining relation is totalized by a single dummy value. -/
theorem expandedSetZF_replacement_definable (hred : s.lMap (Language.toSetWithRelations E) =
  standardStructure V)
    (X : V) (R : V → V → Prop) (hR : (Language.setWithRelations E).DefinableRel R)
    (hUnique : ∀ x ∈ X, ∃! y : V, R x y) : ∃ Y : V, ∀ y, y ∈ Y ↔ ∃ x ∈ X, R x y := by
  classical
  let : Tarski.Structure.Eq (Language.setWithRelations E) V := setExpansion_standardEq hred
  let : Tarski.Structure.Mem (Language.setWithRelations E) V := setExpansion_standardMem hred
  let c : V := Classical.ofNonempty
  let S (x y : V) := (x ∈ X ∧ R x y) ∨ (x ∉ X ∧ y = c)
  have hS : (Language.setWithRelations E).DefinableRel S := by
    let := hR
    unfold S
    zdef
  have hTotal (x : V) : ∃! y, S x y := by
    by_cases hx : x ∈ X
    · simpa [S, hx] using hUnique x hx
    · simp [S, hx]
  obtain ⟨Y, hY⟩ := expandedSetZF_replacement_definable_total hred S hS hTotal X
  exact ⟨Y, fun y ↦ (hY y).trans (exists_congr fun x ↦ and_congr_right fun hx ↦ by simp [S, hx])⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetParametricExpansionGraph -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {E : ℕ → Type}
local notation "L" => Language.setWithRelations E

/-- A single parameter z can supply any number of independently computed
predicate bodies; only the outer template is traversed by Lean. -/
def parametricAtomGraph (G : {k : ℕ} → E k → Semisentence ℒₛₑₜ 2)
    {n k : ℕ} (a : (Language.setWithRelations E).Rel k) (v : Fin k →
      SyntacticSemiterm L n) : Semisentence ℒₛₑₜ 2 :=
  match a with
  | .inl .eq => schematicPrimitiveAtomGraph .eq v
  | .inl .mem => schematicPrimitiveAtomGraph .mem v
  | .inr s => f“q z. ∃ p, !(G s) p z ∧ !internalSetSubst.dfn q (!isω)
      (!((SetCodeExpr.nat n).name)) (!(schematicTupleName v)) (!isEmpty) p”

def parametricExpansionGraph (G : {k : ℕ} → E k → Semisentence ℒₛₑₜ 2) :
    {n : ℕ} → Semiproposition L n → Semisentence ℒₛₑₜ 2
  | _, .rel a v => parametricAtomGraph G a v
  | _, .nrel a v => unaryCodeGraph internalSetNeg.dfn (parametricAtomGraph G a v)
  | _, .verum => f“q z. !internalSetVerum.dfn q”
  | _, .falsum => f“q z. !internalSetFalsum.dfn q”
  | _, .and a b => binaryCodeGraph internalSetAnd.dfn (parametricExpansionGraph G a)
    (parametricExpansionGraph G b)
  | _, .or a b => binaryCodeGraph internalSetOr.dfn (parametricExpansionGraph G a)
    (parametricExpansionGraph G b)
  | _, .all a => unaryCodeGraph internalSetAll.dfn (parametricExpansionGraph G a)
  | _, .exs a => unaryCodeGraph internalSetExs.dfn (parametricExpansionGraph G a)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (G : {k : ℕ} → E k → Semisentence ℒₛₑₜ 2) {z : V} (P : {k : ℕ} → E k → V)
    (hP : ∀ {k} (a : E k), IsInternalSetFormula (∅ : V) (k : V) (P a))
    (hG : ∀ {k} (a : E k) (p : V), (V ⊧/![p, z] (G a)) ↔ p = P a)

include hG

theorem eval_parametricAtomGraph {n k : ℕ} (a : (Language.setWithRelations E).Rel k) (v : Fin k →
  SyntacticSemiterm L n) (q : V) :
    V ⊧/![q, z] (parametricAtomGraph G a v) ↔ q = (nativeSetExpansion P hP).value (.rel a v) := by
  cases a with
  | inl R =>
    cases R <;> rw [nativeSetExpansion_value_rel] <;> simp [parametricAtomGraph,
      schematicPrimitiveAtomGraph]
  | inr s =>
    let b := quoteInternalAssignment (internalSetTerms (ω : V) (n : V))
      (fun j ↦ quoteTerm setFuncCode natCode (setVariableTerm (v j)))
    have h0 : V ⊧/![q, z] (parametricAtomGraph (E := E) G (.inr s) v) ↔
        Semiformula.Evalb (M := V) ![P s, q, z]
          (Semiformula.nestFormulae internalSetSubst.dfn
            ![“#0 = #2”, Semiformula.nestFormulaeFunc isω ![],
              Semiformula.nestFormulaeFunc (SetCodeExpr.nat n).name ![],
              Semiformula.nestFormulaeFunc (schematicTupleName v) ![],
              Semiformula.nestFormulaeFunc isEmpty ![], “#0 = #1”]) := by
      simp [parametricAtomGraph, hG]
    rw [h0, Semiformula.eval_nestFormulae_of_eq ![q, (ω : V), (n : V), b, (∅ : V), P s]
      (by simp [Fin.forall_fin_succ, b])]
    simp [b, NativeSetRelationAssignment.value, nativeSetExpansion, internalSetPredicateCall]

/-- Extensional assumptions are needed only on the individual slot lookup
graphs at z. The result is equality of syntax codes, not just satisfaction. -/
theorem eval_parametricExpansionGraph {n} (φ : Semiproposition L n) (q : V) :
    V ⊧/![q, z] (parametricExpansionGraph G φ) ↔ q = (nativeSetExpansion P hP).value φ := by
  induction φ generalizing q with
  | rel a v => exact eval_parametricAtomGraph G P hP hG a v q
  | nrel a v =>
    simp [parametricExpansionGraph, unaryCodeGraph, eval_parametricAtomGraph G P hP hG,
      NativeSetRelationAssignment.value]
  | verum => simp [parametricExpansionGraph, NativeSetRelationAssignment.value]
  | falsum => simp [parametricExpansionGraph, NativeSetRelationAssignment.value]
  | and _ _ ha hb => simp [parametricExpansionGraph, binaryCodeGraph, ha, hb,
    NativeSetRelationAssignment.value]
  | or _ _ ha hb => simp [parametricExpansionGraph, binaryCodeGraph, ha, hb,
    NativeSetRelationAssignment.value]
  | all _ ha => simp [parametricExpansionGraph, unaryCodeGraph, ha,
    NativeSetRelationAssignment.value]
  | exs _ ha => simp [parametricExpansionGraph, unaryCodeGraph, ha,
    NativeSetRelationAssignment.value]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSchematicPredicateIteration -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A native predicate call is independent of the *target* name set as
long as each argument is well typed in both targets. -/
theorem internalSetPredicateCall_eq_of_typed {r : ℕ} {X Y n p : V} {v : Fin r → V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) (hn : n ∈ (ω : V))
    (hX : ∀ i, IsInternalSetTerm X n (v i)) (hY : ∀ i, IsInternalSetTerm Y n (v i)) :
    internalSetPredicateCall X n p v = internalSetPredicateCall Y n p v := by
  have hx i := mem_internalSetTerms.mpr (hX i)
  have hy i := mem_internalSetTerms.mpr (hY i)
  apply internalSetSubst_eq_of_agree hp hn hn
    (quoteInternalAssignment_valid v hx).2 (quoteInternalAssignment_valid v hy).2
    (IsInternalAssignment.empty _).2 (IsInternalAssignment.empty _).2 (subset_refl _)
      (subset_refl _)
  · intro j hj
    obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin r j).mp hj
    exact (quoteInternalAssignment_value v hx i).trans (quoteInternalAssignment_value v hy i).symm
  · exact fun _ h ↦ (not_mem_empty h).elim

private theorem closedTerm_typed {L : Language} [L.Relational] {n : ℕ} (X : V) (t :
  ClosedSemiterm L n) :
    IsInternalSetTerm X (n : V) (quoteTerm setFuncCode (natCode (V := V))
      (setVariableTerm (Rew.emb (ξ := ℕ) t))) := by
  cases t with
  | bvar i =>
    exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω n, (mem_natCast_iff_exists_fin n _).mpr ⟨i,
      rfl⟩⟩
  | fvar x => exact x.elim
  | func f _ => exact isEmptyElim f

/-- On a parameter-free template the ordinary proof-replay interpreter
produces a parameter-free formula, not just a formula over ω. Its
bound arity is preserved. The input relation bodies can be nonstandard. -/
theorem NativeSetRelationAssignment.value_semisentence_formula {L : Language} [L.Relational]
    (I : NativeSetRelationAssignment L V) {n : ℕ} (φ : Semisentence L n) :
    IsInternalSetFormula (∅ : V) (n : V) (I.value (φ : Semiproposition L n)) := by
  have atom {m k : ℕ} (a : L.Rel k) (v : Fin k → ClosedSemiterm L m) :
      IsInternalSetFormula (∅ : V) (m : V) (I.value ((Semiformula.rel a v : Semisentence L m) :
        Semiproposition L m)) := by
    change IsInternalSetFormula _ _ (internalSetPredicateCall (ω : V) _ _ _)
    simp only [Function.comp_apply]
    rw [internalSetPredicateCall_eq_of_typed (I.typed a) (ofNat_mem_ω m)
      (fun i ↦ closedTerm_typed (ω : V) (v i)) (fun i ↦ closedTerm_typed (∅ : V) (v i))]
    exact (I.typed a).predicateCall (ofNat_mem_ω m) (fun i ↦ closedTerm_typed (∅ : V) (v i))
  induction φ with
  | rel a v => exact atom a v
  | nrel a v => exact (atom a v).neg
  | verum => exact isInternalSetFormula_verum_iff.mpr (ofNat_mem_ω _)
  | falsum => exact isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω _)
  | and p q hp hq => exact isInternalSetFormula_and_iff.mpr ⟨hp, hq⟩
  | or p q hp hq => exact isInternalSetFormula_or_iff.mpr ⟨hp, hq⟩
  | all p hp =>
    change IsInternalSetFormula _ _ (I.value (Rew.emb ▹ (∀¹ p)))
    rw [Rewriting.app_all, Rew.q_emb]
    exact isInternalSetFormula_all_iff.mpr ⟨ofNat_mem_ω _, hp⟩
  | exs p hp =>
    change IsInternalSetFormula _ _ (I.value (Rew.emb ▹ (∃¹ p)))
    rw [Rewriting.app_exs, Rew.q_emb]
    exact isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω _, hp⟩

variable {r n : ℕ}
local notation "S[" r "]" => Language.setWithRelations (Language.SingleSetRelation r)

/-- Totalized outside well-formed inputs, so the fixed graph can drive
native ω-recursion without making any choices of output codes. -/
noncomputable def schematicPredicateStep (φ : Semisentence S[r] n) (p : V) : V := by
  classical
  exact if hp : IsInternalSetFormula (∅ : V) (r : V) p then
    (nativeSetPredicateExpansion hp).value (φ : Semiproposition S[r] n) else ∅

theorem schematicPredicateStep_eq (φ : Semisentence S[r] n) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) :
    schematicPredicateStep φ p =
      (nativeSetPredicateExpansion hp).value (φ : Semiproposition S[r] n) := by
  simp [schematicPredicateStep, hp]

theorem schematicPredicateStep_typed (φ : Semisentence S[r] n) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) :
    IsInternalSetFormula (∅ : V) (n : V) (schematicPredicateStep φ p) :=
  schematicPredicateStep_eq φ hp ▸ (nativeSetPredicateExpansion hp).value_semisentence_formula φ

def schematicPredicateStep.dfn (φ : Semisentence S[r] n) : Semisentence ℒₛₑₜ 2 :=
  let G := schematicFormulaGraph (φ : Semiproposition S[r] n)
  f“q p. (!IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat r).name)) p ∧ !G q p) ∨
    (¬ !IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat r).name)) p ∧ q = !isEmpty)”

instance schematicPredicateStep.defined (φ : Semisentence S[r] n) :
    ℒₛₑₜ-function₁[V] (schematicPredicateStep φ) via schematicPredicateStep.dfn φ := by
  refine ⟨fun e ↦ ?_⟩
  have he : e = ![e 0, e 1] := Matrix.fun_eq_vec_two e
  rw [he]
  by_cases hp : IsInternalSetFormula (∅ : V) (r : V) (e 1)
  · simp [schematicPredicateStep.dfn, hp, eval_schematicFormulaGraph hp,
    schematicPredicateStep_eq φ hp]
  · simp [schematicPredicateStep.dfn, hp, schematicPredicateStep]

instance schematicPredicateStep.definable (φ : Semisentence S[r] n) :
    ℒₛₑₜ-function₁[V] (schematicPredicateStep φ) := (schematicPredicateStep.defined φ).to_definable

/-- One graph inside the model, including all its nonstandard natural
indices. Every row is a closed-in-free-names predicate with r arguments. -/
noncomputable def schematicPredicateIteration (φ : Semisentence S[r] r) (p : V) : V :=
  omegaClassIteration (schematicPredicateStep φ) (schematicPredicateStep.definable φ) p

theorem schematicPredicateIteration_spec (φ : Semisentence S[r] r) (p : V) :
    IsOmegaClassIteration (schematicPredicateStep φ) p (schematicPredicateIteration φ p) :=
  omegaClassIteration_spec _ _ _

theorem schematicPredicateIteration_typed (φ : Semisentence S[r] r) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) :
    ∀ k ∈ (ω : V),
      IsInternalSetFormula (∅ : V) (r : V) (value (schematicPredicateIteration φ p) k) := by
  let g := schematicPredicateIteration φ p
  have hg := schematicPredicateIteration_spec φ p
  change ∀ k ∈ (ω : V), IsInternalSetFormula (∅ : V) (r : V) (g ‘ k)
  apply naturalNumber_induction (P := fun k ↦
    IsInternalSetFormula (∅ : V) (r : V) (g ‘ k)) (by zdef)
  · simpa only [g, hg.2.2.1] using hp
  · intro k hk ih
    change IsInternalSetFormula _ _ (value (schematicPredicateIteration φ p) (succ k))
    rw [hg.2.2.2 k hk]
    exact schematicPredicateStep_typed φ ih

theorem schematicPredicateIteration_succ (φ : Semisentence S[r] r) {p k : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) (hk : k ∈ (ω : V)) :
    value (schematicPredicateIteration φ p) (succ k) =
      (nativeSetPredicateExpansion (schematicPredicateIteration_typed φ hp k hk)).value
        (φ : Semiproposition S[r] r) :=
  ((schematicPredicateIteration_spec φ p).2.2.2 k hk).trans
    (schematicPredicateStep_eq _ (schematicPredicateIteration_typed φ hp k hk))

/-- A parameter-free name for the iteration graph. The graph covers
the actual ω of the model, rather than only codes named by numerals. -/
def schematicPredicateIteration.dfn (φ : Semisentence S[r] r) : Semisentence ℒₛₑₜ 2 := f“g p.
  !IsFunction.dfn g ∧ !domain.dfn g = !isω ∧ !value.dfn g (!isEmpty) = p ∧
  ∀ k ∈ !isω, !(schematicPredicateStep.dfn φ) (!value.dfn g (!succ.dfn k)) (!value.dfn g k)”

instance schematicPredicateIteration.defined (φ : Semisentence S[r] r) :
    ℒₛₑₜ-function₁[V] (schematicPredicateIteration φ) via schematicPredicateIteration.dfn φ := by
  refine ⟨fun e ↦ ?_⟩
  have heval : V ⊧/e (schematicPredicateIteration.dfn φ) ↔
      IsOmegaClassIteration (schematicPredicateStep φ) (e 1) (e 0) := by
    simp [schematicPredicateIteration.dfn, IsOmegaClassIteration, show (∅ : V) = 0 from rfl]
  rw [heval]
  exact ⟨fun h ↦ h.unique (schematicPredicateIteration_spec φ (e 1)),
    fun h ↦ h ▸ schematicPredicateIteration_spec φ (e 1)⟩

instance schematicPredicateIteration.definable (φ : Semisentence S[r] r) :
    ℒₛₑₜ-function₁[V] (schematicPredicateIteration φ) :=
      (schematicPredicateIteration.defined φ).to_definable

/-- Actual object-level ZF uniformity, available to proof replay. All
inputs and every index of the iteration are native (not metatheoretic). -/
def schematicPredicateIterationSentence (φ : Semisentence S[r] r) : Sentence ℒₛₑₜ :=
  let G := schematicFormulaGraph (φ : Semiproposition S[r] r)
  f“∀ p, !IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat r).name)) p →
    ∃ g, !(schematicPredicateIteration.dfn φ) g p ∧ ∀ k ∈ !isω,
      !IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat r).name)) (!value.dfn g k) ∧
      !G (!value.dfn g (!succ.dfn k)) (!value.dfn g k)”

theorem zf_proves_schematicPredicateIterationSentence (φ : Semisentence S[r] r) :
    𝗭𝗙 ⊢ schematicPredicateIterationSentence φ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  suffices ∀ p : M, IsInternalSetFormula (∅ : M) (r : M) p → ∀ k ∈ (ω : M),
      IsInternalSetFormula (∅ : M) (r : M) (value (schematicPredicateIteration φ p) k) ∧
      M ⊧/![value (schematicPredicateIteration φ p) (succ k),
        value (schematicPredicateIteration φ p) k]
        (schematicFormulaGraph (φ : Semiproposition S[r] r)) by
    simpa [models_iff, schematicPredicateIterationSentence] using this
  intro p hp k hk
  have h := schematicPredicateIteration_typed φ hp k hk
  exact ⟨h, (eval_schematicFormulaGraph h _ _).mpr (schematicPredicateIteration_succ φ hp hk)⟩

theorem nativeZFProvable_schematicPredicateIterationSentence (φ : Semisentence S[r] r) :
    InternalSetZFProvable (quoteSetSentence (V := V) (schematicPredicateIterationSentence φ)) :=
  internalSetZFProvable_of_provable (zf_proves_schematicPredicateIterationSentence φ)

end
end FFL.FirstOrder.SetTheory

/-! ### ExpandedSetZFOmegaIteration -/

namespace FFL.FirstOrder.SetTheory
section
variable {E : ℕ → Type} {V : Type*} [SetStructure V] [Nonempty V]
variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "L" => Language.setWithRelations E

section
variable [s : Tarski.Structure (Language.setWithRelations E) V]
variable [V↓[Language.setWithRelations E] ⊧* (expandedSetZFAxioms E).toTheory]

/-- Ordinary induction on the internal naturals for any expansion-definable
property. Separation produces an inductive set inside ω. -/
theorem expandedSetZF_natural_induction
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (P : V → Prop) (hP : (Language.setWithRelations E).DefinablePred P) (h0 : P 0)
    (hs : ∀ n ∈ (ω : V), P n → P (succ n)) : ∀ n ∈ (ω : V), P n := by
  obtain ⟨D, hD⟩ := expandedSetZF_separation_definable hred (ω : V) P hP
  have hI : IsInductive D :=
    ⟨(hD 0).mpr ⟨zero_mem_ω, h0⟩, fun n hn ↦
      (hD _).mpr ⟨ω_succ_closed ((hD n).mp hn).1, hs n ((hD n).mp hn).1 ((hD n).mp hn).2⟩⟩
  exact fun n hn ↦ ((hD n).mp (hI.ω_subset n hn)).2

end

private def FiniteHistory (F : V → V) (a n h : V) : Prop :=
  h ∈ range h ^ succ n ∧ h ‘ (0 : V) = a ∧ ∀ i ∈ n, h ‘ (succ i) = F (h ‘ i)

private theorem zeroHistory (F : V → V) (a : V) : ∃ h, FiniteHistory F a 0 h := by
  let h := functionAppend (∅ : V) (0 : V) a
  have he : (∅ : V) ∈ ({a} : V) ^ (0 : V) := by simp [mem_function_iff, zero_def]
  have ha : a ∈ ({a} : V) := by simp
  exact ⟨h, mem_function_range_of_mem_function (functionAppend_mem_function he ha),
    functionAppend_value_last he ha, fun _ hi ↦ (not_mem_empty hi).elim⟩

private theorem extendHistory {F : V → V} {a n h : V} (hn : n ∈
  (ω : V)) (hh : FiniteHistory F a n h) :
    ∃ g, FiniteHistory F a (succ n) g ∧ g ‘ (succ n) = F (h ‘ n) := by
  let y := F (h ‘ n)
  let W := insert y (range h)
  have hy : y ∈ W := mem_insert.mpr (.inl rfl)
  have hf : h ∈ W ^ succ n := mem_function_of_mem_function_of_subset hh.1 (fun _ hx ↦
    mem_insert.mpr (.inr hx))
  let g := functionAppend h (succ n) y
  have hlast : g ‘ (succ n) = y := functionAppend_value_last hf hy
  have hold {i : V} (hi : i ∈ succ n) : g ‘ i = h ‘ i := functionAppend_value_old hf hy hi
  let := IsOrdinal.nat hn
  have hz : (0 : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  refine ⟨g, ⟨mem_function_range_of_mem_function (functionAppend_mem_function hf hy),
    (hold hz).trans hh.2.1, ?_⟩, hlast⟩
  intro i hi
  rcases mem_succ_iff.mp hi with rfl | hi
  · exact hlast.trans (congrArg F (hold (mem_succ_self _)).symm)
  · let := (IsOrdinal.nat hn).of_mem hi
    have hsi : succ i ∈ succ n :=
      mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hi))
    rw [hold hsi, hold (mem_succ_iff.mpr (.inr hi)), hh.2.2 _ hi]

/-- Comparison uses pure induction on two already existing set graphs;
the operation does not need to be definable in the reduct. -/
private theorem agreeHistory {F : V → V} {a n h g : V} (hn : n ∈ (ω : V))
    (hh : FiniteHistory F a n h) (hg : FiniteHistory F a n g) : h ‘ n = g ‘ n := by
  have hOrd := IsOrdinal.nat hn
  have H : ∀ i ∈ (ω : V), i ∈ succ n → h ‘ i = g ‘ i := by
    apply naturalNumber_induction (P := fun i ↦ i ∈ succ n → h ‘ i = g ‘ i) (by zdef)
    · exact fun _ ↦ hh.2.1.trans hg.2.1.symm
    · intro i _ ih hs
      have hin : i ∈ n := by
        rcases mem_succ_iff.mp hs with h | h
        · exact h ▸ mem_succ_self i
        · exact hOrd.transitive _ h i (mem_succ_self i)
      rw [hh.2.2 _ hin, hg.2.2 _ hin, ih (mem_succ_iff.mpr (.inr hin))]
  exact H n hn (mem_succ_self n)

section
variable [s : Tarski.Structure (Language.setWithRelations E) V]
variable [V↓[Language.setWithRelations E] ⊧* (expandedSetZFAxioms E).toTheory]

/-- Native ω-iteration of any total expansion-definable operation. Its
graph is a set in the reduct even when the operation is not reduct-definable. -/
theorem expandedSetZF_exists_omega_iteration
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (F : V → V) (hF : L-function₁[V] F) (a : V) : ∃ f, IsOmegaClassIteration F a f := by
  let : Tarski.Structure.Eq L V := setExpansion_standardEq hred
  let : Tarski.Structure.Mem L V := setExpansion_standardMem hred
  let := hF
  let : L-function₁[V] range := definable_in_setExpansion hred range.definable
  let : L-function₂[V] (· ^ ·) := definable_in_setExpansion hred function.definable
  let : L-function₁[V] succ := definable_in_setExpansion hred succ.definable
  let : L-function₂[V] value := definable_in_setExpansion hred value.definable
  let : L-function₂[V] kpair := definable_in_setExpansion hred kpair.definable
  let : L-relation[V] (FiniteHistory F a) := by unfold FiniteHistory; zdef
  have hExists : ∀ n ∈ (ω : V), ∃ h, FiniteHistory F a n h := by
    refine expandedSetZF_natural_induction hred (fun n ↦ ∃ h, FiniteHistory F a n h)
      (by zdef) (zeroHistory F a) ?_
    rintro n hn ⟨h, hh⟩
    obtain ⟨g, hg, _⟩ := extendHistory hn hh
    exact ⟨g, hg⟩
  let R (n q : V) := ∃ h, FiniteHistory F a n h ∧ q = ⟨n, h ‘ n⟩ₖ
  have hR : L-relation[V] R := by unfold R; zdef
  have hu (n : V) (hn : n ∈ (ω : V)) : ∃! q, R n q := by
    obtain ⟨h, hh⟩ := hExists n hn
    refine ⟨_, ⟨h, hh, rfl⟩, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    rw [agreeHistory hn hg hh]
  obtain ⟨f, hf⟩ := expandedSetZF_replacement_definable hred (ω : V) R hR hu
  have pair_iff (n y : V) (hn : n ∈ (ω : V)) :
      ⟨n, y⟩ₖ ∈ f ↔ ∃ h, FiniteHistory F a n h ∧ y = h ‘ n := by
    constructor
    · intro hmem
      obtain ⟨m, _, h, hh, he⟩ := (hf _).mp hmem
      obtain ⟨rfl, hy⟩ := kpair_inj he
      exact ⟨h, hh, hy⟩
    · rintro ⟨h, hh, rfl⟩
      exact (hf _).mpr ⟨n, hn, h, hh, rfl⟩
  have hfFn : f ∈ range f ^ (ω : V) := by
    apply mem_function.intro
    · intro q hq
      obtain ⟨n, hn, h, _, rfl⟩ := (hf q).mp hq
      exact kpair_mem_iff.mpr ⟨hn, mem_range_of_kpair_mem hq⟩
    · intro n hn
      obtain ⟨h, hh⟩ := hExists n hn
      refine ⟨_, (pair_iff n _ hn).mpr ⟨h, hh, rfl⟩, ?_⟩
      intro y hy
      obtain ⟨g, hg, rfl⟩ := (pair_iff n y hn).mp hy
      exact agreeHistory hn hg hh
  have val {n h : V} (hn : n ∈ (ω : V)) (hh : FiniteHistory F a n h) : f ‘ n = h ‘ n :=
    value_eq_of_kpair_mem hfFn ((pair_iff n _ hn).mpr ⟨h, hh, rfl⟩)
  obtain ⟨h0, hz⟩ := zeroHistory F a
  refine ⟨f, IsFunction.of_mem hfFn, domain_eq_of_mem_function hfFn,
    (val zero_mem_ω hz).trans hz.2.1, ?_⟩
  intro n hn
  obtain ⟨h, hh⟩ := hExists n hn
  obtain ⟨g, hg, hgn⟩ := extendHistory hn hh
  rw [val (ω_succ_closed hn) hg, val hn hh, hgn]

/-- An arbitrarily late limit closed along the successive bounds. After
obtaining its iteration graph, all remaining induction is pure set theory. -/
theorem expandedSetZF_exists_limit_of_ordinal_step
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (g : V → V) (hg : L-function₁[V] g)
    (hStep : ∀ α, IsOrdinal α → IsOrdinal (g α) ∧ α ∈ g α) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧
      ∀ α ∈ δ, ∃ ξ ∈ δ, α ⊆ ξ ∧ g ξ ∈ δ := by
  obtain ⟨f, hf, hDom, hZero, hNext⟩ := expandedSetZF_exists_omega_iteration hred g hg β
  let := hf
  have hff : f ∈ (range f) ^ (ω : V) := by
    rw [← hDom]
    exact IsFunction.mem_function f
  have hOrd : ∀ n ∈ (ω : V), IsOrdinal (f ‘ n) := by
    apply naturalNumber_induction (P := fun n ↦ IsOrdinal (f ‘ n)) (by zdef)
    · exact hZero.symm ▸ hβ
    · intro n hn ih
      rw [hNext n hn]
      exact (hStep _ ih).1
  have hInc n (hn : n ∈ (ω : V)) : f ‘ n ∈ f ‘ (succ n) := by
    rw [hNext n hn]
    exact (hStep _ (hOrd n hn)).2
  let δ := ⋃ˢ range f
  have hRangeOrd : ∀ ξ ∈ range f, IsOrdinal ξ := by
    intro ξ hξ
    obtain ⟨n, hnξ⟩ := mem_range_iff.mp hξ
    have hn := (mem_of_mem_functions hff hnξ).1
    exact (value_eq_of_kpair_mem hff hnξ) ▸ hOrd n hn
  have hδOrd : IsOrdinal δ := IsOrdinal.sUnion hRangeOrd
  have hMem n (hn : n ∈ (ω : V)) : f ‘ n ∈ δ :=
    mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hff (ω_succ_closed hn), hInc n hn⟩
  have hδLim : IsLimitOrdinal δ := by
    refine ⟨hδOrd, ?_, ?_⟩
    · intro hδ
      have hz := hMem 0 zero_mem_ω
      rw [hδ] at hz
      exact not_mem_empty (by simpa only [zero_def] using hz)
    · intro γ hγ
      obtain ⟨ξ, hξ, hγξ⟩ := mem_sUnion_iff.mp hγ
      obtain ⟨n, hnξ⟩ := mem_range_iff.mp hξ
      have hn := (mem_of_mem_functions hff hnξ).1
      have hξEq : ξ = f ‘ n := (value_eq_of_kpair_mem hff hnξ).symm
      let := hδOrd.of_mem hγ
      let := hOrd n hn
      have hSub : succ γ ⊆ f ‘ n := Ordinal.subset_succ_iff.mpr (hξEq ▸ hγξ)
      have hNextMem : f ‘ (succ n) ∈ δ := hMem (succ n) (ω_succ_closed hn)
      have hSub' : f ‘ n ∈ f ‘ (succ n) := hInc n hn
      exact hδOrd.transitive _ hNextMem _
        (by
          rcases IsOrdinal.subset_iff.mp hSub with hEq | hLt
          · exact hEq ▸ hSub'
          · exact (hOrd (succ n) (ω_succ_closed hn)).transitive _ hSub' _ hLt)
  refine ⟨δ, hδLim, hZero ▸ hMem 0 zero_mem_ω, ?_⟩
  intro α hα
  obtain ⟨ξ, hξ, hαξ⟩ := mem_sUnion_iff.mp hα
  obtain ⟨n, hnξ⟩ := mem_range_iff.mp hξ
  have hn := (mem_of_mem_functions hff hnξ).1
  have hEq := value_eq_of_kpair_mem hff hnξ
  refine ⟨ξ, hEq ▸ hMem n hn, (hRangeOrd ξ hξ).transitive α hαξ, ?_⟩
  rw [← hEq, ← hNext n hn]
  exact hMem (succ n) (ω_succ_closed hn)

end
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSchematicPredicateComposition -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {r n : ℕ}
local notation "S[" r "]" => Language.setWithRelations (Language.SingleSetRelation r)

def replaceFreshAtom {ξ : Type*} {k n : ℕ} (body : Semisentence S[r] r)
    (a : S[r].Rel k) (v : Fin k → Semiterm S[r] ξ n) : Semiformula S[r] ξ n :=
  match a with
  | .inl R => .rel (.inl R) v
  | .inr h => (Semiformula.Operator.mk body).operator (fun i ↦ v (i.cast h.down))

/-- Substitute a closed template for the fresh relation, without
changing bound/free variables or the interpretation of membership/equality.
Arguments to the template are substituted capture-avoidantly. -/
def replaceFreshRelation {ξ : Type*} (body : Semisentence S[r] r) :
    {n : ℕ} → Semiformula S[r] ξ n → Semiformula S[r] ξ n
  | _, .rel a v => replaceFreshAtom body a v
  | _, .nrel a v => ∼(replaceFreshAtom body a v)
  | _, .verum => ⊤
  | _, .falsum => ⊥
  | _, .and p q => replaceFreshRelation body p ⋏ replaceFreshRelation body q
  | _, .or p q => replaceFreshRelation body p ⋎ replaceFreshRelation body q
  | _, .all p => ∀¹ (replaceFreshRelation body p)
  | _, .exs p => ∃¹ (replaceFreshRelation body p)

/-- Reinterpret just the distinguished relation in an existing structure. -/
@[instance_reducible] def freshRelationStructure {M : Type*}
    (s : Tarski.Structure S[r] M) (P : (Fin r → M) → Prop) :
    Tarski.Structure S[r] M where
  func := s.func
  rel := fun _ a v ↦ match a with
    | .inl R => s.rel (.inl R) v
    | .inr h => P (fun i ↦ v (i.cast h.down))

/-- Reinterpreting the fresh symbol does not change the pure set reduct. -/
theorem freshRelationStructure_reduct {M : Type*}
    (s : Tarski.Structure S[r] M) (P : (Fin r → M) → Prop) :
    (freshRelationStructure s P).lMap (Language.toSetWithRelations (Language.SingleSetRelation r)) =
      s.lMap (Language.toSetWithRelations (Language.SingleSetRelation r)) := rfl

private theorem val_freshRelationStructure {M ξ : Type*}
    (s : Tarski.Structure S[r] M) (P : (Fin r → M) → Prop)
    {n : ℕ} (e : Fin n → M) (ε : ξ → M) (t : Semiterm S[r] ξ n) :
    t.val (s := freshRelationStructure s P) e ε = t.val (s := s) e ε := by
  cases t with
  | bvar => rfl
  | fvar => rfl
  | func f _ => exact isEmptyElim f

theorem eval_replaceFreshRelation {M ξ : Type*}
    (s : Tarski.Structure S[r] M) (body : Semisentence S[r] r)
    {n : ℕ} (φ : Semiformula S[r] ξ n) (e : Fin n → M) (ε : ξ → M) :
    Semiformula.Eval (s := s) e ε (replaceFreshRelation body φ) ↔
      Semiformula.Eval (s := freshRelationStructure s (fun v ↦
        Semiformula.Eval (s := s) v Empty.elim body)) e ε φ := by
  let s' := freshRelationStructure s (fun v ↦ Semiformula.Eval (s := s) v Empty.elim body)
  have atom {n k : ℕ} (a : S[r].Rel k) (v : Fin k → Semiterm S[r] ξ n) (e : Fin n → M) :
      Semiformula.Eval (s := s) e ε (replaceFreshAtom body a v) ↔
        s'.rel a (fun i ↦ (v i).val (s := s') e ε) := by
    simp only [s', val_freshRelationStructure]
    cases a with
    | inl R => rfl
    | inr h => exact Semiformula.eval_operator
  induction φ with
  | rel a v => exact atom a v e
  | nrel a v =>
    change Semiformula.Eval (s := s) e ε (∼(replaceFreshAtom body a v)) ↔ ¬ _
    simpa using not_congr (atom a v e)
  | verum => rfl
  | falsum => rfl
  | and p q hp hq => exact and_congr (hp e) (hq e)
  | or p q hp hq => exact or_congr (hp e) (hq e)
  | all p hp => exact forall_congr' (fun w ↦ hp (w :> e))
  | exs p hp => exact exists_congr (fun w ↦ hp (w :> e))

private theorem emb_replaceFreshAtom {k n : ℕ} (body : Semisentence S[r] r) (a : S[r].Rel k)
    (v : Fin k → ClosedSemiterm S[r] n) :
    Rewriting.emb (ξ := ℕ) (replaceFreshAtom body a v) =
      replaceFreshAtom body a (fun i ↦ Rew.emb (v i)) := by
  cases a with
  | inl R => rfl
  | inr h =>
    obtain ⟨rfl⟩ := h
    change Rewriting.emb ((Rewriting.emb body : Semisentence _ r) ⇜ v) =
      Rewriting.emb body ⇜ (fun i ↦ Rew.emb (v i))
    have hid : (Rewriting.emb body : Semisentence _ r) = body := by simp [Rewriting.emb]
    rw [hid]
    exact Rewriting.emb_subst_eq_subst_emb body v

/-- Filling the slot in a semisentence and then embedding it among formulas
with free names introduces no names. -/
theorem coe_replaceFreshRelation (body : Semisentence S[r] r) {n : ℕ} (φ : Semisentence S[r] n) :
    ((replaceFreshRelation body φ : Semisentence S[r] n) : Semiproposition S[r] n) =
      replaceFreshRelation body (φ : Semiproposition S[r] n) := by
  induction φ with
  | rel a v => exact emb_replaceFreshAtom body a v
  | nrel a v =>
    change Rew.emb ▹ ∼(replaceFreshAtom body a v) = ∼(_)
    exact (Semiformula.rewAux_neg Rew.emb _).trans (congrArg (∼·) (emb_replaceFreshAtom body a v))
  | verum => rfl
  | falsum => rfl
  | and p q hp hq => exact congrArg₂ (· ⋏ ·) hp hq
  | or p q hp hq => exact congrArg₂ (· ⋎ ·) hp hq
  | all p hp =>
    change Rew.emb ▹ (∀¹ _) = replaceFreshRelation body (Rew.emb ▹ (∀¹ p))
    rw [Rewriting.app_all, Rewriting.app_all, Rew.q_emb]
    exact congrArg (∀¹ ·) hp
  | exs p hp =>
    change Rew.emb ▹ (∃¹ _) = replaceFreshRelation body (Rew.emb ▹ (∃¹ p))
    rw [Rewriting.app_exs, Rewriting.app_exs, Rew.q_emb]
    exact congrArg (∃¹ ·) hp

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native interpretation of a closed external template applied to terms
is *literally* the native predicate call of its interpreted code. -/
theorem NativeSetRelationAssignment.value_operator {L : Language} [L.Relational]
    (I : NativeSetRelationAssignment L V) {n k : ℕ} (body : Semisentence L k)
    (v : Fin k → SyntacticSemiterm L n) :
    I.value ((Semiformula.Operator.mk body).operator v) = internalSetPredicateCall (ω : V) (n : V)
      (I.value (body : Semiproposition L k))
      (fun i ↦ quoteTerm setFuncCode natCode (setVariableTerm (v i))) := by
  let vs := fun i ↦ quoteTerm setFuncCode (natCode (V := V)) (setVariableTerm (v i))
  have ht i : vs i ∈ internalSetTerms (ω : V) (n : V) :=
    mem_internalSetTerms.mpr (IsInternalSetTerm.quoteTerm _ ofNat_mem_ω (setVariableTerm (v i)))
  let b := quoteInternalAssignment (internalSetTerms (ω : V) (n : V)) vs
  have hb := (quoteInternalAssignment_valid vs ht).2
  have hf := internalSetFreeIdentityMap_mem_function_context (V := V) (ofNat_mem_ω n)
  trans internalSetSubst (ω : V) (n : V) b internalSetFreeIdentityMap (I.value (body :
    Semiproposition L k))
  · symm
    exact I.subst_value_of_actions (Rew.subst v) _ hb hf
      (fun i ↦ quoteInternalAssignment_value vs ht i) (fun j ↦
        internalSetFreeIdentityMap_value (ofNat_mem_ω j))
  · exact internalSetSubst_eq_of_agree (I.value_semisentence_formula body) (ofNat_mem_ω n)
      (ofNat_mem_ω n) hb hb hf (IsInternalAssignment.empty _).2 (empty_subset _) (subset_refl _)
      (fun _ _ ↦ rfl) (fun _ h ↦ (not_mem_empty h).elim)

theorem nativeSetPredicateExpansion_value_replaceFreshRelation {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) (body : Semisentence S[r] r)
    {n : ℕ} (φ : Semiproposition S[r] n) :
    (nativeSetPredicateExpansion hp).value (replaceFreshRelation body φ) =
      (nativeSetPredicateExpansion ((nativeSetPredicateExpansion hp).value_semisentence_formula
        body)).value φ := by
  let I := nativeSetPredicateExpansion hp
  let J := nativeSetPredicateExpansion (I.value_semisentence_formula body)
  have atom {n k : ℕ} (a : S[r].Rel k) (v : Fin k → SyntacticSemiterm S[r] n) :
      I.value (replaceFreshAtom body a v) = J.value (.rel a v) := by
    cases a with
    | inl R => rfl
    | inr h =>
      obtain ⟨rfl⟩ := h
      exact I.value_operator body v
  induction φ with
  | rel a v => exact atom a v
  | nrel a v => exact (I.value_neg _).trans (congrArg internalSetNeg (atom a v))
  | verum => rfl
  | falsum => rfl
  | and p q hp hq => exact congrArg₂ internalSetAnd hp hq
  | or p q hp hq => exact congrArg₂ internalSetOr hp hq
  | all p hp => exact congrArg internalSetAll hp
  | exs p hp => exact congrArg internalSetExs hp

theorem nativeSetPredicateExpansion_value_replaceFreshRelation_semisentence {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) (body : Semisentence S[r] r)
    {n : ℕ} (φ : Semisentence S[r] n) :
    (nativeSetPredicateExpansion hp).value
      ((replaceFreshRelation body φ : Semisentence S[r] n) : Semiproposition S[r] n) =
      (nativeSetPredicateExpansion ((nativeSetPredicateExpansion hp).value_semisentence_formula
        body)).value
        (φ : Semiproposition S[r] n) := by
  rw [coe_replaceFreshRelation]
  exact nativeSetPredicateExpansion_value_replaceFreshRelation hp body _

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSchematicPredicateSemantics -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Evaluation of a simultaneous predicate call computes the values of
its arguments before evaluating its possibly nonstandard native body.
The set carrier need not be nonempty or transitive. -/
theorem internalSetEval_predicateCall {k : ℕ} {A X n ε v p : V} {t : Fin k → V}
    (hp : IsInternalSetFormula (∅ : V) (k : V) p) (ht : ∀ i, IsInternalSetTerm X n (t i))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v (internalSetPredicateCall X n p t) ↔
      InternalSetEval A ∅ ∅ (quoteInternalAssignment A (fun i ↦
        internalSetTermValue ε v (t i))) p := by
  have ht' i := mem_internalSetTerms.mpr (ht i)
  have hb := (quoteInternalAssignment_valid t ht').2
  have ha i := (ht i).value_mem hε hv
  rw [internalSetPredicateCall,
    internalSetEval_subst hp hv.1 hb (IsInternalAssignment.empty _).2 hε hv,
    internalSetSubstitutionValues_empty]
  have eq := (internalSetSubstitutionValues_assignment (ofNat_mem_ω k) hb hε hv).ext_fin
    (quoteInternalAssignment_valid _ ha) (fun i ↦
      (internalSetSubstitutionValues_value hb hε hv ((mem_natCast_iff_exists_fin k _).mpr ⟨i,
        rfl⟩)).trans
      ((congrArg (internalSetTermValue ε v) (quoteInternalAssignment_value t ht' i)).trans
        (quoteInternalAssignment_value _ ha i).symm))
  rw [eq]

/-- Quotation of a valuation already living in the subtype carrier. -/
noncomputable def quoteNativeSetTuple (A : V) {n : ℕ} (e : Fin n → {x : V // x ∈ A}) : V :=
  quoteInternalAssignment A (fun i ↦ (e i).1)

theorem quoteNativeSetTuple_valid {A : V} {n : ℕ} (e : Fin n → {x : V // x ∈ A}) :
    IsInternalAssignment A (n : V) (quoteNativeSetTuple A e) :=
  quoteInternalAssignment_valid _ (fun i ↦ (e i).2)

theorem quoteNativeSetTuple_cons {A : V} {n : ℕ} (a : {x : V // x ∈ A}) (e : Fin n →
  {x : V // x ∈ A}) :
    quoteNativeSetTuple A (a :> e) = assignmentPrepend A (n : V) a.1 (quoteNativeSetTuple A e) := by
  unfold quoteNativeSetTuple
  have h : (fun i ↦ ((a :> e) i).1) = (a.1 :> (fun i ↦ (e i).1)) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h, quoteInternalAssignment_cons]

private theorem nativeClosedTerm {L : Language} [L.Relational] {A : V}
    (s : Tarski.Structure L {x : V // x ∈ A})
    {n : ℕ} (t : ClosedSemiterm L n) (e : Fin n → {x : V // x ∈ A}) :
    let u := quoteTerm setFuncCode (natCode (V := V)) (setVariableTerm (Rew.emb (ξ := ℕ) t))
    IsInternalSetTerm (∅ : V) (n : V) u ∧ internalSetTermValue ∅ (quoteNativeSetTuple A e) u =
      (t.val (s := s) e Empty.elim).1 := by
  cases t with
  | bvar i =>
    exact ⟨isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω n,
      (mem_natCast_iff_exists_fin n _).mpr ⟨i, rfl⟩⟩,
      (internalSetTermValue_bvar _ _ _).trans (quoteInternalAssignment_value _ (fun i ↦ (e i).2) i)⟩
  | fvar x => exact x.elim
  | func f _ => exact isEmptyElim f

private theorem eval_nativeAtom {L : Language} [L.Relational]
    (I : NativeSetRelationAssignment L V) (A : V) (s : Tarski.Structure L {x : V // x ∈ A})
    (hRel : ∀ {k : ℕ} (a : L.Rel k) (v : Fin k → {x : V // x ∈ A}),
      InternalSetEval A ∅ ∅ (quoteNativeSetTuple A v) (I.body a) ↔ s.rel a v)
    {n k : ℕ} (a : L.Rel k) (t : Fin k → ClosedSemiterm L n) (v : Fin n → {x : V // x ∈ A}) :
      InternalSetEval A ∅ ∅ (quoteNativeSetTuple A v)
        (I.value ((Semiformula.rel a t : Semisentence L n) : Semiproposition L n)) ↔
      s.rel a (fun i ↦ (t i).val (s := s) v Empty.elim) := by
    let u := fun i ↦ quoteTerm setFuncCode (natCode (V := V)) (setVariableTerm (Rew.emb (ξ :=
      ℕ) (t i)))
    have ht (X : V) (i : Fin k) : IsInternalSetTerm X (n : V) (u i) := by
      have h := (nativeClosedTerm s (t i) v).1
      exact h.mono_free (empty_subset _)
    change InternalSetEval _ _ _ _ (internalSetPredicateCall ω (n : V) (I.body a) u) ↔ _
    rw [internalSetPredicateCall_eq_of_typed (I.typed a) (ofNat_mem_ω n) (ht ω) (ht ∅),
      internalSetEval_predicateCall (I.typed a) (ht ∅) (IsInternalAssignment.empty A).2
        (quoteNativeSetTuple_valid v)]
    have eq := funext (fun i ↦ (nativeClosedTerm s (t i) v).2)
    change InternalSetEval _ _ _ (quoteInternalAssignment A
      (fun i ↦ internalSetTermValue ∅ (quoteNativeSetTuple A v) (u i))) _ ↔ _
    rw [show (fun i ↦ internalSetTermValue ∅ (quoteNativeSetTuple A v) (u i)) = _ from eq]
    exact hRel a _

/-- Any relational structure on the subtype carrier denoting the assigned
native predicates agrees with native interpretation on every closed template. -/
theorem NativeSetRelationAssignment.eval_value_semisentence {L : Language} [L.Relational]
    (I : NativeSetRelationAssignment L V) (A : V) (s : Tarski.Structure L {x : V // x ∈ A})
    (hRel : ∀ {k : ℕ} (a : L.Rel k) (v : Fin k → {x : V // x ∈ A}),
      InternalSetEval A ∅ ∅ (quoteNativeSetTuple A v) (I.body a) ↔ s.rel a v)
    {n : ℕ} (φ : Semisentence L n) (e : Fin n → {x : V // x ∈ A}) :
    InternalSetEval A ∅ ∅ (quoteNativeSetTuple A e) (I.value (φ : Semiproposition L n)) ↔
      Semiformula.Eval (s := s) e Empty.elim φ := by
  induction φ with
  | rel a t => exact eval_nativeAtom I A s hRel a t e
  | nrel a t =>
    exact (internalSetEval_neg (ε := (∅ : V)) (quoteNativeSetTuple_valid e)
      (I.value_semisentence_formula (.rel a t))).trans (not_congr (eval_nativeAtom I A s hRel a t
        e))
  | verum => exact iff_of_true (internalSetEval_verum (quoteNativeSetTuple_valid e)) trivial
  | falsum => exact iff_of_false (internalSetEval_falsum _ _ _ _) id
  | and p q ih jh =>
    exact (internalSetEval_and (ε :=
      (∅ : V)) (quoteNativeSetTuple_valid e) (I.value_semisentence_formula p)
        (I.value_semisentence_formula q)).trans (and_congr (ih e) (jh e))
  | or p q ih jh =>
    exact (internalSetEval_or (ε :=
      (∅ : V)) (quoteNativeSetTuple_valid e) (I.value_semisentence_formula p)
        (I.value_semisentence_formula q)).trans (or_congr (ih e) (jh e))
  | all p ih =>
    change InternalSetEval _ _ _ _ (I.value (Rew.emb ▹ (∀¹ p))) ↔ ∀ a, _
    rw [Rewriting.app_all, Rew.q_emb]
    change InternalSetEval _ _ _ _ (internalSetAll _) ↔ _
    rw [internalSetEval_all (quoteNativeSetTuple_valid e) (I.value_semisentence_formula p)]
    constructor
    · intro h a
      apply (ih (a :> e)).mp
      rw [quoteNativeSetTuple_cons]
      exact h a.1 a.2
    · intro h a ha
      have h' := (ih (⟨a, ha⟩ :> e)).mpr (h ⟨a, ha⟩)
      rwa [quoteNativeSetTuple_cons] at h'
  | exs p ih =>
    change InternalSetEval _ _ _ _ (I.value (Rew.emb ▹ (∃¹ p))) ↔ ∃ a, _
    rw [Rewriting.app_exs, Rew.q_emb]
    change InternalSetEval _ _ _ _ (internalSetExs _) ↔ _
    rw [internalSetEval_exs (quoteNativeSetTuple_valid e) (I.value_semisentence_formula p)]
    constructor
    · rintro ⟨a, ha, h⟩
      refine ⟨⟨a, ha⟩, (ih (⟨a, ha⟩ :> e)).mp ?_⟩
      rwa [quoteNativeSetTuple_cons]
    · rintro ⟨a, h⟩
      refine ⟨a.1, a.2, ?_⟩
      have h' := (ih (a :> e)).mpr h
      rwa [quoteNativeSetTuple_cons] at h'

variable {r n : ℕ}
local notation "S[" r "]" => Language.setWithRelations (Language.SingleSetRelation r)

/-- Actual equality and membership on the set carrier, expanded by the
native r-place relation evaluated there. Even the empty set is allowed. -/
@[instance_reducible]
def nativePredicateSetStructure (A p : V) : Tarski.Structure S[r] {x : V // x ∈ A} where
  func := fun _ f ↦ isEmptyElim f
  rel := fun _ a v ↦ match a with
    | .inl .eq => v 0 = v 1
    | .inl .mem => (v 0).1 ∈ (v 1).1
    | .inr h => InternalSetEval A ∅ ∅ (quoteNativeSetTuple A (fun i : Fin r ↦ v (i.cast h.down))) p

theorem internalSetEval_schematicPredicateStep_iff {p : V} (hp : IsInternalSetFormula (∅ : V) (r
  : V) p)
    (A : V) (φ : Semisentence S[r] n) (e : Fin n → {x : V // x ∈ A}) :
    InternalSetEval A ∅ ∅ (quoteNativeSetTuple A e) (schematicPredicateStep φ p) ↔
      Semiformula.Eval (s := nativePredicateSetStructure A p) e Empty.elim φ := by
  rw [schematicPredicateStep_eq φ hp]
  apply (nativeSetPredicateExpansion hp).eval_value_semisentence
  intro k a v
  cases a with
  | inr h => obtain ⟨rfl⟩ := h; rfl
  | inl R =>
    have prim (R : Language.Set.Rel 2) (v : Fin 2 → {x : V // x ∈ A}) :
        InternalSetEval A ∅ ∅ (quoteNativeSetTuple A v) (nativePrimitiveRelationBody R) ↔
        InternalSetAtomicTruth (∅ : V) (quoteNativeSetTuple A v) (setRelCode 2 R)
          (internalSetBvar (natCode 0)) (internalSetBvar (natCode 1)) := by
      apply internalSetEval_rel (quoteNativeSetTuple_valid v)
      · cases R <;> simp [setRelCode]
      · exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω 2, by simp [natCode]⟩
      · exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω 2, by simp [natCode]⟩
    cases R <;> refine (prim _ v).trans ?_
    all_goals
      have h0 : value (quoteNativeSetTuple A v) (natCode 0) = (v 0).1 :=
        quoteInternalAssignment_value _ (fun i ↦ (v i).2) 0
      have h1 : value (quoteNativeSetTuple A v) (natCode 1) = (v 1).1 :=
        quoteInternalAssignment_value _ (fun i ↦ (v i).2) 1
      simp only [setRelCode, internalSetAtomicTruth_eq, internalSetAtomicTruth_mem,
        internalSetTermValue_bvar, h0, h1]
    · exact Subtype.ext_iff.symm
    · rfl

theorem internalSetEval_schematicPredicateStep_assignment_iff {p A v : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p) (φ : Semisentence S[r] n)
    (hv : IsInternalAssignment A (n : V) v) :
    InternalSetEval A ∅ ∅ v (schematicPredicateStep φ p) ↔
      Semiformula.Eval (s := nativePredicateSetStructure A p)
        (fun i ↦ ⟨v ‘ ((i : ℕ) : V), hv.value_mem_fin i⟩)
        Empty.elim φ := by
  simpa only [quoteNativeSetTuple, quoteInternalAssignment_eta hv] using
    internalSetEval_schematicPredicateStep_iff hp A φ (fun i ↦ ⟨_, hv.value_mem_fin i⟩)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSchematicProofIteration -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {r : ℕ}
local notation "S[" r "]" => Language.setWithRelations (Language.SingleSetRelation r)

/-- Interpreting an implication of closed schematic sentences gives the literal
native implication, so native modus ponens applies to the resulting codes. -/
theorem NativeSetRelationAssignment.value_sentence_imp {L : Language} [L.Relational]
    (I : NativeSetRelationAssignment L V) (σ τ : Sentence L) :
    I.value ((σ 🡒 τ : Sentence L) : Proposition L) =
      internalSetImp (I.value (σ : Proposition L)) (I.value (τ : Proposition L)) := by
  change I.value (Rew.emb ▹ (∼σ ⋎ τ)) = _
  simp only [LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg]
  exact congrArg₂ internalSetOr (I.value_neg _) rfl

/-- Proof existence is a *definable* induction property. Proofs of a
base and each one-step implication yield proofs at every *internal* index,
not just those reached by an external Lean iteration. -/
theorem provable_along_schematicPredicateIteration
    (F : Semisentence S[r] r) (H : Sentence S[r]) {b : V}
    (hb : IsInternalSetFormula (∅ : V) (r : V) b)
    (h0 : InternalSetZFProvable (schematicPredicateStep H b))
    (hnext : ∀ x : V, IsInternalSetFormula (∅ : V) (r : V) x →
      InternalSetZFProvable (internalSetImp (schematicPredicateStep H x) (schematicPredicateStep
        H (schematicPredicateStep F x)))) :
    ∀ k ∈ (ω : V),
      InternalSetZFProvable (schematicPredicateStep H (value (schematicPredicateIteration F b)
        k)) := by
  let g := schematicPredicateIteration F b
  have hg := schematicPredicateIteration_spec F b
  apply naturalNumber_induction (P := fun k ↦
    InternalSetZFProvable (schematicPredicateStep H (value g k))) (by
    exact Language.DefinablePred.comp (P := InternalSetZFProvable)
      (Language.DefinableFunction₁.comp (F := schematicPredicateStep H)
        (Language.DefinableFunction₂.comp (F := value) (.const g) (.projection 0))))
  · simpa only [g, hg.2.2.1] using h0
  · intro k hk ih
    change InternalSetZFProvable (schematicPredicateStep H (value (schematicPredicateIteration F
      b) (succ k)))
    rw [hg.2.2.2 k hk]
    exact (hnext _ (schematicPredicateIteration_typed F hb k hk)).modusPonens ih

/-- The seed template may itself have a native predicate parameter. A
single object-language quantifier covers the whole native iteration. -/
def schematicProgramInvariantSentence (seed step : Semisentence S[r] r)
    (test : Sentence S[r]) : Sentence ℒₛₑₜ := f“
  ∀ p, !IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat r).name)) p →
    ∀ k ∈ !isω, !InternalSetZFProvable.dfn (!(schematicPredicateStep.dfn test)
      (!value.dfn (!(schematicPredicateIteration.dfn step) (!(schematicPredicateStep.dfn seed)
        p)) k))”

theorem models_schematicProgramInvariantSentence (seed step : Semisentence S[r] r) (test :
  Sentence S[r]) :
    V↓[ℒₛₑₜ] ⊧ schematicProgramInvariantSentence seed step test ↔
    ∀ p : V, IsInternalSetFormula (∅ : V) (r : V) p → ∀ k ∈ (ω : V),
      InternalSetZFProvable (schematicPredicateStep test (value
        (schematicPredicateIteration step (schematicPredicateStep seed p)) k)) := by
  simp [schematicProgramInvariantSentence, models_iff]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetMixedPredicateComposition -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {E F : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

def mixedVariableTerm {ξ : Type*} {n : ℕ} : Semiterm L[E] ξ n → Semiterm L[F] ξ n
  | .bvar i => .bvar i
  | .fvar i => .fvar i
  | .func f _ => isEmptyElim f

private theorem setVariableTerm_mixed {ξ : Type*} {n : ℕ} (t : Semiterm L[E] ξ n) :
    setVariableTerm (mixedVariableTerm (F := F) t) = setVariableTerm t := by
  cases t with | bvar => rfl | fvar => rfl | func f _ => exact isEmptyElim f

def replaceSetRelationsAtom {ξ : Type*} {n k} (B : {r : ℕ} → E r → Semisentence L[F] r)
    (a : L[E].Rel k) (v : Fin k → Semiterm L[E] ξ n) : Semiformula L[F] ξ n :=
  match a with
  | .inl R => .rel (.inl R) (fun i ↦ mixedVariableTerm (v i))
  | .inr j => (Semiformula.Operator.mk (B j)).operator (fun i ↦ mixedVariableTerm (v i))

/-- Simultaneously substitute templates for relations of any arities, possibly
into a different expanded language. The rewritten arguments remain variables. -/
def replaceSetRelations {ξ : Type*} (B : {r : ℕ} → E r → Semisentence L[F] r) :
    {n : ℕ} → Semiformula L[E] ξ n → Semiformula L[F] ξ n
  | _, .rel a v => replaceSetRelationsAtom B a v
  | _, .nrel a v => ∼(replaceSetRelationsAtom B a v)
  | _, .verum => ⊤
  | _, .falsum => ⊥
  | _, .and a b => replaceSetRelations B a ⋏ replaceSetRelations B b
  | _, .or a b => replaceSetRelations B a ⋎ replaceSetRelations B b
  | _, .all a => ∀¹ (replaceSetRelations B a)
  | _, .exs a => ∃¹ (replaceSetRelations B a)

def setRelationSatisfies (Q : {k : ℕ} → E k → Prop) {k : ℕ} : L[E].Rel k → Prop
  | .inl _ => True
  | .inr i => Q i

/-- Only symbols actually present in the formula are relevant. In particular
a proof can ignore an unmentioned slot whose native code need not be the
interpretation of any external template. -/
def setRelationsSatisfy {ξ : Type*} (Q : {k : ℕ} → E k → Prop) :
    {n : ℕ} → Semiformula L[E] ξ n → Prop
  | _, .rel a _ | _, .nrel a _ => setRelationSatisfies Q a
  | _, .verum | _, .falsum => True
  | _, .and a b | _, .or a b => setRelationsSatisfy Q a ∧ setRelationsSatisfy Q b
  | _, .all a | _, .exs a => setRelationsSatisfy Q a

@[instance_reducible]
def mixedRelationStructure {M : Type*} (s : Tarski.Structure L[F] M)
    (Q : {k : ℕ} → E k → (Fin k → M) → Prop) : Tarski.Structure L[E] M where
  func := s.func
  rel := fun _ a v ↦ match a with | .inl R => s.rel (.inl R) v | .inr j => Q j v

theorem mixedRelationStructure_reduct {M : Type*} (s : Tarski.Structure L[F] M)
    (Q : {k : ℕ} → E k → (Fin k → M) → Prop) :
    (mixedRelationStructure s Q).lMap (Language.toSetWithRelations E) =
      s.lMap (Language.toSetWithRelations F) := rfl

private theorem mixedVariableTerm_val {M ξ : Type*} (s : Tarski.Structure L[F] M)
    (Q : {k : ℕ} → E k → (Fin k → M) → Prop) {n} (t : Semiterm L[E] ξ n) (e : Fin n → M) (ε : ξ →
      M) :
    (mixedVariableTerm t).val (s := s) e ε = t.val (s := mixedRelationStructure s Q) e ε := by
  cases t with | bvar => rfl | fvar => rfl | func f _ => exact isEmptyElim f

theorem eval_replaceSetRelations {M ξ : Type*} (s : Tarski.Structure L[F] M)
    (B : {k : ℕ} → E k → Semisentence L[F] k) {n} (φ : Semiformula L[E] ξ n) (e : Fin n →
      M) (ε : ξ → M) :
    Semiformula.Eval (s := s) e ε (replaceSetRelations B φ) ↔
      Semiformula.Eval (s := mixedRelationStructure s (fun j x ↦
        Semiformula.Eval (s := s) x Empty.elim (B j))) e ε φ := by
  let Q {k : ℕ} (j : E k) (x : Fin k → M) := Semiformula.Eval (s := s) x Empty.elim (B j)
  let s' := mixedRelationStructure s Q
  have atom {n k} (a : L[E].Rel k) (v : Fin k → Semiterm L[E] ξ n) (e : Fin n → M) :
      Semiformula.Eval (s := s) e ε (replaceSetRelationsAtom B a v) ↔ s'.rel a (fun i ↦
        (v i).val (s := s') e ε) := by
    have hv : (fun i ↦ (mixedVariableTerm (v i)).val (s := s) e ε) =
        (fun i ↦ (v i).val (s := s') e ε) :=
      funext (fun i ↦ mixedVariableTerm_val s Q (v i) e ε)
    cases a with
    | inl R => exact (congrArg (s.rel (.inl R)) hv).to_iff
    | inr j =>
      apply Semiformula.eval_operator.trans
      exact (congrArg (Q j) hv).to_iff
  induction φ with
  | rel a v => exact atom a v e
  | nrel a v =>
    change Semiformula.Eval (s := s) e ε (∼(replaceSetRelationsAtom B a v)) ↔ ¬ _
    simpa using not_congr (atom a v e)
  | verum => rfl
  | falsum => rfl
  | and a b h k => exact and_congr (h e) (k e)
  | or a b h k => exact or_congr (h e) (k e)
  | all a h => exact forall_congr' (fun x ↦ h (x :> e))
  | exs a h => exact exists_congr (fun x ↦ h (x :> e))

private theorem mixedVariableTerm_emb {n} (t : ClosedSemiterm L[E] n) :
    Rew.emb (ξ := ℕ) (mixedVariableTerm (F := F) t) = mixedVariableTerm (Rew.emb t) := by
  cases t with | bvar => rfl | fvar i => exact i.elim | func f _ => exact isEmptyElim f

private theorem emb_replaceSetRelationsAtom (B : {r : ℕ} → E r → Semisentence L[F] r)
    {k n} (a : L[E].Rel k) (v : Fin k → ClosedSemiterm L[E] n) :
    Rewriting.emb (ξ := ℕ) (replaceSetRelationsAtom B a v) = replaceSetRelationsAtom B a (fun i ↦
      Rew.emb (v i)) := by
  have h := funext (fun i ↦ mixedVariableTerm_emb (F := F) (v i))
  cases a with
  | inl R => exact congrArg (Semiformula.rel (L := L[F]) (Sum.inl R)) h
  | inr j =>
    change Rewriting.emb ((Rewriting.emb (B j) : Semisentence _ k) ⇜ _) = Rewriting.emb (B j) ⇜ _
    have hid : (Rewriting.emb (B j) : Semisentence _ k) = B j := by simp [Rewriting.emb]
    rw [hid, Rewriting.emb_subst_eq_subst_emb, h]

theorem coe_replaceSetRelations (B : {r : ℕ} → E r → Semisentence L[F] r) {n : ℕ}
    (φ : Semisentence L[E] n) :
    ((replaceSetRelations B φ : Semisentence L[F] n) : Semiproposition L[F] n) =
      replaceSetRelations B (φ : Semiproposition L[E] n) := by
  induction φ with
  | rel a v => exact emb_replaceSetRelationsAtom B a v
  | nrel a v =>
    change Rew.emb ▹ ∼(replaceSetRelationsAtom B a v) = ∼(_)
    exact (Semiformula.rewAux_neg Rew.emb _).trans (congrArg (∼·) (emb_replaceSetRelationsAtom B
      a v))
  | verum => rfl
  | falsum => rfl
  | and p q h k => exact congrArg₂ (· ⋏ ·) h k
  | or p q h k => exact congrArg₂ (· ⋎ ·) h k
  | all p h =>
    change Rew.emb ▹ (∀¹ _) = replaceSetRelations B (Rew.emb ▹ (∀¹ p))
    simp only [Rewriting.app_all, Rew.q_emb]
    exact congrArg (∀¹ ·) h
  | exs p h =>
    change Rew.emb ▹ (∃¹ _) = replaceSetRelations B (Rew.emb ▹ (∃¹ p))
    simp only [Rewriting.app_exs, Rew.q_emb]
    exact congrArg (∃¹ ·) h

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Literal equality of native syntax, including at binders and for nonstandard
slot bodies. Agreement is needed only on the source formula's support. -/
theorem nativeSetExpansion_value_replaceSetRelations
    (B : {k : ℕ} → E k → Semisentence L[F] k) (Q : {k : ℕ} → E k → Prop)
    (src : {k : ℕ} → E k → V) (hs : ∀ {k} (i : E k), IsInternalSetFormula (∅ : V) (k : V) (src i))
    (dst : {k : ℕ} → F k → V) (ht : ∀ {k} (i : F k), IsInternalSetFormula (∅ : V) (k : V) (dst i))
    (hAgree : ∀ {k} (i : E k), Q i →
      (nativeSetExpansion dst ht).value (B i : Semiproposition L[F] k) = src i)
    {n} (φ : Semiproposition L[E] n) :
    setRelationsSatisfy Q φ → (nativeSetExpansion dst ht).value (replaceSetRelations B φ) =
      (nativeSetExpansion src hs).value φ := by
  let I := nativeSetExpansion dst ht
  let J := nativeSetExpansion src hs
  have atom {n k} (a : L[E].Rel k) (v : Fin k →
    SyntacticSemiterm L[E] n) (H : setRelationSatisfies Q a) :
      I.value (replaceSetRelationsAtom B a v) = J.value (.rel a v) := by
    cases a with
    | inl R =>
      change internalSetPredicateCall _ _ _ (fun i ↦
        quoteTerm _ _ (setVariableTerm (mixedVariableTerm (F := F) (v i)))) = _
      rw [show (fun i ↦ quoteTerm setFuncCode (natCode (V :=
        V)) (setVariableTerm (mixedVariableTerm (F := F) (v i)))) =
        (fun i ↦ quoteTerm setFuncCode natCode (setVariableTerm (v i))) from
          funext (fun i ↦ congrArg (quoteTerm _ _) (setVariableTerm_mixed (F := F) (v i)))]
      rfl
    | inr j =>
      apply (I.value_operator (B j) _).trans
      change internalSetPredicateCall _ _ (I.value (B j : Semiproposition L[F] k)) _ =
        internalSetPredicateCall _ _ (src j) _
      rw [show I.value (B j : Semiproposition L[F] k) = src j from hAgree j H]
      exact congrArg (internalSetPredicateCall (ω : V) (n : V) (src j))
        (funext (fun i ↦ congrArg (quoteTerm _ _) (setVariableTerm_mixed (F := F) (v i))))
  induction φ with
  | rel a v => exact atom a v
  | nrel a v => exact fun h ↦ (I.value_neg _).trans (congrArg internalSetNeg (atom a v h))
  | verum => exact fun _ ↦ rfl
  | falsum => exact fun _ ↦ rfl
  | and a b h k => exact fun hs ↦ congrArg₂ internalSetAnd (h hs.1) (k hs.2)
  | or a b h k => exact fun hs ↦ congrArg₂ internalSetOr (h hs.1) (k hs.2)
  | all a h => exact fun hs ↦ congrArg internalSetAll (h hs)
  | exs a h => exact fun hs ↦ congrArg internalSetExs (h hs)

/-- The common case of collapsing any supported family of symbols to one
native hole. The hole code itself is never decoded as external syntax. -/
theorem nativeSetPredicateExpansion_value_replaceSetRelations {r : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (r : V) p)
    (B : {k : ℕ} → E k → Semisentence L[Language.SingleSetRelation r] k) (Q : {k : ℕ} → E k → Prop)
    (src : {k : ℕ} → E k → V) (hs : ∀ {k} (i : E k), IsInternalSetFormula (∅ : V) (k : V) (src i))
    (hAgree : ∀ {k} (i : E k), Q i → schematicPredicateStep (B i) p = src i)
    {n} (φ : Semisentence L[E] n) (hSupport : setRelationsSatisfy Q (φ : Semiproposition L[E] n)) :
    (nativeSetPredicateExpansion hp).value ((replaceSetRelations B φ : Semisentence
      L[Language.SingleSetRelation r] n) :
      Semiproposition L[Language.SingleSetRelation r] n) =
        (nativeSetExpansion src hs).value (φ : Semiproposition L[E] n) := by
  rw [coe_replaceSetRelations]
  exact nativeSetExpansion_value_replaceSetRelations B Q src hs (fun {_} (_ :
    Language.SingleSetRelation r _) ↦ p)
    (fun i ↦ i.down ▸ hp) (fun i hi ↦
      (schematicPredicateStep_eq (B i) hp).symm.trans (hAgree i hi)) _ hSupport

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSchematicProgramInvariant -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {r n : ℕ}
local notation "S[" r "]" => Language.setWithRelations (Language.SingleSetRelation r)

theorem schematicPredicateStep_compose (F : Semisentence S[r] r) (H : Semisentence S[r] n)
    {p : V} (hp : IsInternalSetFormula (∅ : V) (r : V) p) :
    schematicPredicateStep (replaceFreshRelation F H) p =
      schematicPredicateStep H (schematicPredicateStep F p) := by
  rw [schematicPredicateStep_eq (replaceFreshRelation F H) hp, schematicPredicateStep_eq F hp,
    schematicPredicateStep_eq H ((nativeSetPredicateExpansion hp).value_semisentence_formula F)]
  exact nativeSetPredicateExpansion_value_replaceFreshRelation_semisentence hp F H

/-- Promote two fixed schematic derivations to a single object-theoretic
theorem giving a native proof for every row of a native ω-iteration. Neither
the seed parameter nor the number of iterations is bounded externally. -/
theorem zf_proves_schematicProgramInvariantSentence
    (seed step : Semisentence S[r] r) (test : Sentence S[r])
    (hbase : (expandedSetZFAxioms (Language.SingleSetRelation r)).toTheory ⊢ replaceFreshRelation
      seed test)
    (hstep : (expandedSetZFAxioms (Language.SingleSetRelation r)).toTheory ⊢ test 🡒
      replaceFreshRelation step test) :
    𝗭𝗙 ⊢ schematicProgramInvariantSentence seed step test := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  apply (models_schematicProgramInvariantSentence ..).mpr
  intro p hp
  apply provable_along_schematicPredicateIteration step test (schematicPredicateStep_typed seed hp)
  · rw [← schematicPredicateStep_compose seed test hp, schematicPredicateStep_eq _ hp]
    exact expandedSinglePredicateZF_replay hp hbase
  · intro x hx
    rw [← schematicPredicateStep_compose step test hx, schematicPredicateStep_eq test hx,
      schematicPredicateStep_eq (replaceFreshRelation step test) hx,
      ← NativeSetRelationAssignment.value_sentence_imp]
    exact expandedSinglePredicateZF_replay hx hstep

/-- A schematic consequence of the invariant is itself provable at every
native iteration index. This avoids rerunning the induction when extracting
different consequences (for example truth clauses and schema witnesses). -/
theorem zf_proves_schematicProgramInvariant_consequence
    (seed step : Semisentence S[r] r) {test out : Sentence S[r]}
    (hInv : 𝗭𝗙 ⊢ schematicProgramInvariantSentence seed step test)
    (hout : (expandedSetZFAxioms (Language.SingleSetRelation r)).toTheory ⊢ test 🡒 out) :
    𝗭𝗙 ⊢ schematicProgramInvariantSentence seed step out := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  have h := (models_schematicProgramInvariantSentence ..).mp
    (models_of_provable (M := M) inferInstance hInv)
  apply (models_schematicProgramInvariantSentence ..).mpr
  intro p hp k hk
  have ht := schematicPredicateIteration_typed step (schematicPredicateStep_typed seed hp) k hk
  have himp := expandedSinglePredicateZF_replay ht hout
  rw [NativeSetRelationAssignment.value_sentence_imp] at himp
  rw [schematicPredicateStep_eq _ ht]
  exact himp.modusPonens (schematicPredicateStep_eq _ ht ▸ h p hp k hk)

end
end FFL.FirstOrder.SetTheory
