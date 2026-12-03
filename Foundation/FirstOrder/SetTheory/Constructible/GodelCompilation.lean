module

public import Foundation.FirstOrder.SetTheory.Constructible.BoundedFunctions
public import Foundation.FirstOrder.SetTheory.Constructible.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Constructible.DeterministicBodies
public import Foundation.FirstOrder.SetTheory.Constructible.GodelOperations
public import Foundation.FirstOrder.SetTheory.Constructible.GodelReindexing
public import Foundation.FirstOrder.SetTheory.Constructible.GuardedHistory
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelSyntax
public import Foundation.FirstOrder.SetTheory.Provability.HFRecursion
public import Mathlib.Tactic.FinCases

/-!
# Internal Gödel Expression Body Compilation and Histories

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalGodelOperationSubstitutionCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/- Supplied operation substitution uses the existing deterministic compiler.
   The opcode is native data; only the five literal branch labels are external.
   The seed is an ordinary parameter and need not be hereditarily finite. -/

private def suppliedOperationWitness (φ : Fin 5 → Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 6 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    (boundedInternalSetGuardedHistoryOutputWitness (φ i)).subst ![#0, #2, #3, #4, #5]

private theorem supplied_disj_bounded {r n : ℕ} (φ : Fin r → Semisentence ℒₛₑₜ n)
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.disj φ) := by
  induction r with
  | zero => exact .falsum
  | succ r ih => exact .or (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

private theorem suppliedOperationWitness_bounded (φ : Fin 5 → Semisentence ℒₛₑₜ 6)
    (hφ : ∀ i, IsMembershipBounded (φ i)) :
    IsMembershipBounded (suppliedOperationWitness φ) :=
  supplied_disj_bounded _ (fun i ↦ .and (boundedNumeralGraph_membershipBounded _ _)
    ((boundedInternalSetGuardedHistoryOutputWitness_membershipBounded (hφ i)).subst _))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem eval_suppliedOperationWitness_iff (φ : Fin 5 → Semisentence ℒₛₑₜ 6)
    (e : Fin 6 → V) :
    V ⊧/e (suppliedOperationWitness φ) ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0, e 2, e 3, e 4, e 5] (boundedInternalSetGuardedHistoryOutputWitness (φ i)) := by
  have hSub (i : Fin 5) :
      V ⊧/e ((boundedInternalSetGuardedHistoryOutputWitness (φ i)).subst ![#0, #2, #3, #4, #5]) ↔
        V ⊧/![e 0, e 2, e 3, e 4, e 5] (boundedInternalSetGuardedHistoryOutputWitness (φ i)) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val e Empty.elim ∘
        (![#0, #2, #3, #4, #5] : Fin 5 → Semiterm ℒₛₑₜ Empty 6) = ![e 0, e 2, e 3, e 4, e 5] := by
      funext j
      fin_cases j <;> rfl
    rw [hEnv]
  simp only [suppliedOperationWitness, Matrix.disj_hom_prop,
    LogicalConnective.HomClass.map_and, eval_boundedNumeralGraph_iff, Semiterm.val_bvar,
      LogicalConnective.Prop.and_eq, hSub]

open Classical in
/-- Explicit finite opcode dispatch on the actual guarded output. Invalid
labels return fixed false syntax; accepted witnesses always have valid labels. -/
private noncomputable def suppliedOperationOutput
    (G : Fin 5 → V → V → V → V) (o q d p : V) : V :=
  if o = 0 then G 0 q d p else if o = 1 then G 1 q d p
    else if o = 2 then G 2 q d p else if o = 3 then G 3 q d p
    else if o = 4 then G 4 q d p else internalSetFalsum

private theorem suppliedOperationOutput_eq_fixed
    (G : Fin 5 → V → V → V → V) (i : Fin 5) (q d p : V) :
    suppliedOperationOutput G (i.val : V) q d p = G i q d p := by
  have hNe (a b : ℕ) (h : a ≠ b) : (a : V) ≠ (b : V) :=
    (SetSyntaxQuotation.natCode_eq_iff a b).not.mpr h
  fin_cases i
  · change suppliedOperationOutput G (0 : V) q d p = G 0 q d p
    unfold suppliedOperationOutput
    rw [ite_eq_left rfl]
  · change suppliedOperationOutput G (1 : V) q d p = G 1 q d p
    have h0 : (1 : V) ≠ (0 : V) := hNe 1 0 (by decide)
    unfold suppliedOperationOutput
    rw [ite_eq_right h0, ite_eq_left rfl]
  · change suppliedOperationOutput G (2 : V) q d p = G 2 q d p
    have h0 : (2 : V) ≠ (0 : V) := hNe 2 0 (by decide)
    have h1 : (2 : V) ≠ (1 : V) := hNe 2 1 (by decide)
    unfold suppliedOperationOutput
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left rfl]
  · change suppliedOperationOutput G (3 : V) q d p = G 3 q d p
    have h0 : (3 : V) ≠ (0 : V) := hNe 3 0 (by decide)
    have h1 : (3 : V) ≠ (1 : V) := hNe 3 1 (by decide)
    have h2 : (3 : V) ≠ (2 : V) := hNe 3 2 (by decide)
    unfold suppliedOperationOutput
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]
  · change suppliedOperationOutput G (4 : V) q d p = G 4 q d p
    have h0 : (4 : V) ≠ (0 : V) := hNe 4 0 (by decide)
    have h1 : (4 : V) ≠ (1 : V) := hNe 4 1 (by decide)
    have h2 : (4 : V) ≠ (2 : V) := hNe 4 2 (by decide)
    have h3 : (4 : V) ≠ (3 : V) := hNe 4 3 (by decide)
    unfold suppliedOperationOutput
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left rfl]

open Classical in
omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem supplied_operation_ite_definable {m : ℕ}
    (P : (Fin m → V) → Prop) (f g : (Fin m → V) → V)
    (hP : Language.Definable ℒₛₑₜ P)
    (hf : Language.DefinableFunction ℒₛₑₜ f)
    (hg : Language.DefinableFunction ℒₛₑₜ g) :
    Language.DefinableFunction ℒₛₑₜ (fun v ↦ if P v then f v else g v) := by
  apply (((hP.retraction Fin.succ).and hf).or
    ((hP.retraction Fin.succ).not.and hg)).of_iff
  intro v
  by_cases h : P (v ·.succ) <;> simp only [h, ite_true, ite_false, true_and, false_and,
    not_true_eq_false, not_false_eq_true, or_false, false_or]

private theorem suppliedOperationOutput_definable
    (G : Fin 5 → V → V → V → V)
    (hG : ∀ i, ℒₛₑₜ-function₃[V] (G i)) :
    ℒₛₑₜ-function₄[V] (suppliedOperationOutput G) := by
  have hBranch (i : Fin 5) : Language.DefinableFunction ℒₛₑₜ
      (fun v : Fin 4 → V ↦ G i (v 1) (v 2) (v 3)) := by
    let := hG i
    exact Language.DefinableFunction₃.comp (F := G i)
      (.projection 1) (.projection 2) (.projection 3)
  have hTest (a : V) : Language.Definable ℒₛₑₜ (fun v : Fin 4 → V ↦ v 0 = a) :=
    Language.DefinableRel.comp (.projection 0) (.const a)
  exact supplied_operation_ite_definable _ _ _ (hTest 0) (hBranch 0)
    (supplied_operation_ite_definable _ _ _ (hTest 1) (hBranch 1)
      (supplied_operation_ite_definable _ _ _ (hTest 2) (hBranch 2)
        (supplied_operation_ite_definable _ _ _ (hTest 3) (hBranch 3)
          (supplied_operation_ite_definable _ _ _ (hTest 4) (hBranch 4) (.const
            internalSetFalsum)))))

open Classical in
/-- The supplied binary operation compiler, on one requested native depth. -/
noncomputable def internalGodelBinaryOperationSubstitution (o q d p : V) : V :=
  if o = 0 then
    internalSetGuardedEliminationPackedAt (internalGodelSuppliedBinaryEnumeratorFixed 0) q d p
  else if o = 1 then
    internalSetGuardedEliminationPackedAt (internalGodelSuppliedBinaryEnumeratorFixed 1) q d p
  else if o = 2 then
    internalSetGuardedEliminationPackedAt (internalGodelSuppliedBinaryEnumeratorFixed 2) q d p
  else if o = 3 then
    internalSetGuardedEliminationPackedAt (internalGodelSuppliedBinaryEnumeratorFixed 3) q d p
  else if o = 4 then
    internalSetGuardedEliminationPackedAt (internalGodelSuppliedBinaryEnumeratorFixed 4) q d p
  else internalSetFalsum

instance internalGodelBinaryOperationSubstitution.definable :
    ℒₛₑₜ-function₄[V] internalGodelBinaryOperationSubstitution :=
  suppliedOperationOutput_definable
    (fun i ↦ internalSetGuardedEliminationPackedAt (internalGodelSuppliedBinaryEnumeratorFixed i))
    (fun i ↦ internalSetGuardedEliminationPackedAt.definable
      (E := internalGodelSuppliedBinaryEnumeratorFixed i))

theorem internalGodelBinaryOperationSubstitution_eq_fixed (i : Fin 5) (q d p : V) :
    internalGodelBinaryOperationSubstitution (i.val : V) q d p =
      internalSetGuardedEliminationPackedAt (internalGodelSuppliedBinaryEnumeratorFixed i) q d p :=
  suppliedOperationOutput_eq_fixed
    (fun i ↦ internalSetGuardedEliminationPackedAt (internalGodelSuppliedBinaryEnumeratorFixed
      i)) i q d p

/-- Literal six-variable matrix in the order y,opcode,seed,source,depth,W.
It rejects invalid labels, and contains the whole sparse-history certificate. -/
def boundedInternalGodelBinaryOperationSubstitutionWitness : Semisentence ℒₛₑₜ 6 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    (boundedInternalSetGuardedHistoryOutputWitness
      (boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness i)).subst ![#0, #2, #3, #4, #5]

theorem boundedInternalGodelBinaryOperationSubstitutionWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelBinaryOperationSubstitutionWitness :=
  suppliedOperationWitness_bounded boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness
    boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness_membershipBounded

theorem eval_boundedInternalGodelBinaryOperationSubstitutionWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelBinaryOperationSubstitutionWitness ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0, e 2, e 3, e 4, e 5]
          (boundedInternalSetGuardedHistoryOutputWitness
            (boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness i)) :=
  eval_suppliedOperationWitness_iff boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness e

/-- Raw soundness has no seed typing or HF premise and identifies the full
actual syntax output, not merely a semantically equivalent formula. -/
theorem boundedInternalGodelBinaryOperationSubstitutionWitness_sound {y o q p d W : V}
    (h : V ⊧/![y, o, q, p, d, W] boundedInternalGodelBinaryOperationSubstitutionWitness) :
    o ∈ (5 : V) ∧ p ∈ cumulativeHierarchy (ω : V) ∧ d ∈ (ω : V) ∧
      y = internalGodelBinaryOperationSubstitution o q d p := by
  obtain ⟨i, rfl, h⟩ := (eval_boundedInternalGodelBinaryOperationSubstitutionWitness_iff _).mp h
  obtain ⟨hp, hd, hy⟩ := boundedInternalSetGuardedHistoryOutputWitness_sound_of_boundedSource
    (internalGodelSuppliedBinaryEnumeratorFixed_boundedSourceProduction i) h
  exact ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i, rfl⟩, hp, hd,
    (internalGodelBinaryOperationSubstitution_eq_fixed i q d p).symm ▸ hy⟩

/-- Bounded output grammar at every native depth, independently of finite
production support. The original source grammar is retained, not promoted. -/
theorem internalGodelBinaryOperationSubstitution_boundedAt {o s X n t d p : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p) :
    IsInternalBoundedFormula X
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
      (internalGodelBinaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) d
        p) := by
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  rw [internalGodelBinaryOperationSubstitution_eq_fixed]
  exact internalSetGuardedElimination_boundedAt
    (internalGodelSuppliedBinaryEnumeratorFixed_deterministic i) hn ht hd hp

/-- Actual output HF requires only pointwise ordinary-name HF; neither the
marker nor the whole names set is required to be HF by this theorem. -/
theorem internalGodelBinaryOperationSubstitution_mem_cumulativeHierarchy_omega {o s X n t d p : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalGodelBinaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) d p ∈
      cumulativeHierarchy (ω : V) :=
  (internalGodelBinaryOperationSubstitution_boundedAt ho hn ht hd
    hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

/-- Completeness retains typed bounded source, actual tail HF and native
depth. Neither marker HF nor any local set theory is assumed. -/
theorem internalGodelBinaryOperationSubstitution_complete {o s X n t p d : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelBinaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n
        t) d p,
        o, internalSetGuardedEliminationSeed s X n t, p, d,
          W] boundedInternalGodelBinaryOperationSubstitutionWitness := by
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  obtain ⟨W, hW, h⟩ := internalSetGuardedHistoryOutput_complete_of_boundedSource
    (internalGodelSuppliedBinaryEnumeratorFixed_boundedSourceProduction i)
      (internalGodelSuppliedBinaryEnumeratorFixed_deterministic i)
    hn ht hTail hpHF hd hp
  refine ⟨W, hW, (eval_boundedInternalGodelBinaryOperationSubstitutionWitness_iff _).mpr ⟨i, rfl,
    ?_⟩⟩
  simpa only [internalGodelBinaryOperationSubstitution_eq_fixed,
    internalSetGuardedEliminationAt, Matrix.cons_val] using h

theorem internalGodelBinaryOperationSubstitution_eq_iff_hf_bounded_certificate {o s X n t p d : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (y : V) :
    y = internalGodelBinaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) d p ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, o, internalSetGuardedEliminationSeed s X n t, p, d,
          W] boundedInternalGodelBinaryOperationSubstitutionWitness := by
  constructor
  · rintro rfl
    exact internalGodelBinaryOperationSubstitution_complete ho hn ht hTail hpHF hd hp
  · rintro ⟨W, _hW, h⟩
    exact (boundedInternalGodelBinaryOperationSubstitutionWitness_sound h).2.2.2

/-- The depth-zero compiler removes exactly the distinguished free hole.
Ordinary free names are unchanged; only operation argument bound variables lift. -/
theorem internalGodelBinaryOperationSubstitution_eliminates {o s X n t p : V}
    (ho : o ∈ (5 : V)) (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) :
    IsInternalSetOperationElimination
      (fun w ↦ internalGodelBinaryValue o (w ‘ 0) (w ‘ 1))
      s X n t p (internalGodelBinaryOperationSubstitution o (internalSetGuardedEliminationSeed s
        X n t) 0 p) := by
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  let : ℒₛₑₜ-function₁[V] (fun w : V ↦ internalGodelBinaryValue (i.val : V) (w ‘ 0) (w ‘ 1)) :=
    Language.DefinableFunction₃.comp (.const (i.val : V)) (by zdef) (by zdef)
  rw [internalGodelBinaryOperationSubstitution_eq_fixed]
  exact internalSetGuardedElimination_eliminates
    (internalGodelSuppliedBinaryEnumeratorFixed_deterministic i) hp ht

/-- Existential closure only of the finite history support, not of a syntax
program or a semantic choice of formula. Parameters y, opcode, seed, source, depth. -/
def internalGodelBinaryOperationSubstitutionVerifier : Semisentence ℒₛₑₜ 5 :=
  ∃¹ (boundedInternalGodelBinaryOperationSubstitutionWitness.subst ![#1, #2, #3, #4, #5, #0])

theorem evalInSet_internalGodelBinaryOperationSubstitutionVerifier_sound {M : V}
    (hM : IsTransitive M) (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelBinaryOperationSubstitutionVerifier →
      e 1 ∈ (5 : V) ∧ e 3 ∈ cumulativeHierarchy (ω : V) ∧ e 4 ∈ (ω : V) ∧
        e 0 = internalGodelBinaryOperationSubstitution (e 1) (e 2) (e 4) (e 3) := by
  intro h
  simp only [internalGodelBinaryOperationSubstitutionVerifier, evalInSet_exs_iff] at h
  obtain ⟨W, hW, hBody⟩ := h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hActual :=
    ((boundedInternalGodelBinaryOperationSubstitutionWitness_membershipBounded.subst
      _).evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mp hBody
  rw [Semiformula.eval_substs] at hActual
  have hArgs : Semiterm.val (W :> e) Empty.elim ∘
      (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6) =
      ![e 0, e 1, e 2, e 3, e 4, W] := by
    funext i
    fin_cases i <;> rfl
  rw [hArgs] at hActual
  exact boundedInternalGodelBinaryOperationSubstitutionWitness_sound hActual

theorem evalInSet_internalGodelBinaryOperationSubstitutionVerifier_of_hf_subset {M s X n t : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M) (ho : e 1 ∈ (5 : V))
    (hSeed : e 2 = internalSetGuardedEliminationSeed s X n t)
    (hn : n ∈ (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hTail : kpair.π₂ (e 2) ∈ cumulativeHierarchy (ω : V))
    (hpHF : e 3 ∈ cumulativeHierarchy (ω : V)) (hd : e 4 ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (e 2) (e 4)) (e 3)) :
    evalInSet M e Empty.elim internalGodelBinaryOperationSubstitutionVerifier ↔
      e 0 = internalGodelBinaryOperationSubstitution (e 1) (e 2) (e 4) (e 3) := by
  constructor
  · intro h
    exact (evalInSet_internalGodelBinaryOperationSubstitutionVerifier_sound hM e he h).2.2.2
  · intro hy
    have hTail' : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈
        cumulativeHierarchy (ω : V) := hSeed ▸ hTail
    have hp' : IsInternalBoundedFormula (insert s X)
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) (e
          4)) (e 3) :=
      hSeed ▸ hp
    obtain ⟨W, hW, hAccept⟩ :=
      (internalGodelBinaryOperationSubstitution_eq_iff_hf_bounded_certificate
      ho hn ht hTail' hpHF hd hp' (e 0)).mp (hSeed ▸ hy)
    rw [← hSeed] at hAccept
    have hActual : V ⊧/(W :> e) (boundedInternalGodelBinaryOperationSubstitutionWitness.subst
      ![#1, #2, #3, #4, #5, #0]) := by
      rw [Semiformula.eval_substs]
      have hArgs : Semiterm.val (W :> e) Empty.elim ∘
          (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6) =
          ![e 0, e 1, e 2, e 3, e 4, W] := by
        funext i
        fin_cases i <;> rfl
      rw [hArgs]
      exact hAccept
    simp only [internalGodelBinaryOperationSubstitutionVerifier, evalInSet_exs_iff]
    refine ⟨W, hHF _ hW, ?_⟩
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    exact ((boundedInternalGodelBinaryOperationSubstitutionWitness_membershipBounded.subst
      _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mpr hActual

open Classical in
/-- The supplied unary operation compiler, on one requested native depth. -/
noncomputable def internalGodelUnaryOperationSubstitution (o q d p : V) : V :=
  if o = 0 then
    internalSetGuardedEliminationPackedAt (internalGodelSuppliedUnaryEnumeratorFixed 0) q d p
  else if o = 1 then
    internalSetGuardedEliminationPackedAt (internalGodelSuppliedUnaryEnumeratorFixed 1) q d p
  else if o = 2 then
    internalSetGuardedEliminationPackedAt (internalGodelSuppliedUnaryEnumeratorFixed 2) q d p
  else if o = 3 then
    internalSetGuardedEliminationPackedAt (internalGodelSuppliedUnaryEnumeratorFixed 3) q d p
  else if o = 4 then
    internalSetGuardedEliminationPackedAt (internalGodelSuppliedUnaryEnumeratorFixed 4) q d p
  else internalSetFalsum

instance internalGodelUnaryOperationSubstitution.definable :
    ℒₛₑₜ-function₄[V] internalGodelUnaryOperationSubstitution :=
  suppliedOperationOutput_definable
    (fun i ↦ internalSetGuardedEliminationPackedAt (internalGodelSuppliedUnaryEnumeratorFixed i))
    (fun i ↦ internalSetGuardedEliminationPackedAt.definable
      (E := internalGodelSuppliedUnaryEnumeratorFixed i))

theorem internalGodelUnaryOperationSubstitution_eq_fixed (i : Fin 5) (q d p : V) :
    internalGodelUnaryOperationSubstitution (i.val : V) q d p =
      internalSetGuardedEliminationPackedAt (internalGodelSuppliedUnaryEnumeratorFixed i) q d p :=
  suppliedOperationOutput_eq_fixed
    (fun i ↦ internalSetGuardedEliminationPackedAt (internalGodelSuppliedUnaryEnumeratorFixed i))
      i q d p

/-- Literal six-variable matrix in the order y,opcode,seed,source,depth,W.
It rejects invalid labels, and contains the whole sparse-history certificate. -/
def boundedInternalGodelUnaryOperationSubstitutionWitness : Semisentence ℒₛₑₜ 6 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    (boundedInternalSetGuardedHistoryOutputWitness
      (boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness i)).subst ![#0, #2, #3, #4, #5]

theorem boundedInternalGodelUnaryOperationSubstitutionWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelUnaryOperationSubstitutionWitness :=
  suppliedOperationWitness_bounded boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness
    boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness_membershipBounded

theorem eval_boundedInternalGodelUnaryOperationSubstitutionWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelUnaryOperationSubstitutionWitness ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0, e 2, e 3, e 4, e 5]
          (boundedInternalSetGuardedHistoryOutputWitness
            (boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness i)) :=
  eval_suppliedOperationWitness_iff boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness e

/-- Raw soundness has no seed typing or HF premise and identifies the full
actual syntax output, not merely a semantically equivalent formula. -/
theorem boundedInternalGodelUnaryOperationSubstitutionWitness_sound {y o q p d W : V}
    (h : V ⊧/![y, o, q, p, d, W] boundedInternalGodelUnaryOperationSubstitutionWitness) :
    o ∈ (5 : V) ∧ p ∈ cumulativeHierarchy (ω : V) ∧ d ∈ (ω : V) ∧
      y = internalGodelUnaryOperationSubstitution o q d p := by
  obtain ⟨i, rfl, h⟩ := (eval_boundedInternalGodelUnaryOperationSubstitutionWitness_iff _).mp h
  obtain ⟨hp, hd, hy⟩ := boundedInternalSetGuardedHistoryOutputWitness_sound_of_boundedSource
    (internalGodelSuppliedUnaryEnumeratorFixed_boundedSourceProduction i) h
  exact ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i, rfl⟩, hp, hd,
    (internalGodelUnaryOperationSubstitution_eq_fixed i q d p).symm ▸ hy⟩

/-- Bounded output grammar at every native depth, independently of finite
production support. The original source grammar is retained, not promoted. -/
theorem internalGodelUnaryOperationSubstitution_boundedAt {o s X n t d p : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p) :
    IsInternalBoundedFormula X
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
      (internalGodelUnaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) d p)
        := by
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  rw [internalGodelUnaryOperationSubstitution_eq_fixed]
  exact internalSetGuardedElimination_boundedAt
    (internalGodelSuppliedUnaryEnumeratorFixed_deterministic i) hn ht hd hp

/-- Actual output HF requires only pointwise ordinary-name HF; neither the
marker nor the whole names set is required to be HF by this theorem. -/
theorem internalGodelUnaryOperationSubstitution_mem_cumulativeHierarchy_omega {o s X n t d p : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalGodelUnaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) d p ∈
      cumulativeHierarchy (ω : V) :=
  (internalGodelUnaryOperationSubstitution_boundedAt ho hn ht hd
    hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

/-- Completeness retains typed bounded source, actual tail HF and native
depth. Neither marker HF nor any local set theory is assumed. -/
theorem internalGodelUnaryOperationSubstitution_complete {o s X n t p d : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelUnaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t)
        d p,
        o, internalSetGuardedEliminationSeed s X n t, p, d,
          W] boundedInternalGodelUnaryOperationSubstitutionWitness := by
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  obtain ⟨W, hW, h⟩ := internalSetGuardedHistoryOutput_complete_of_boundedSource
    (internalGodelSuppliedUnaryEnumeratorFixed_boundedSourceProduction i)
      (internalGodelSuppliedUnaryEnumeratorFixed_deterministic i)
    hn ht hTail hpHF hd hp
  refine ⟨W, hW, (eval_boundedInternalGodelUnaryOperationSubstitutionWitness_iff _).mpr ⟨i, rfl,
    ?_⟩⟩
  simpa only [internalGodelUnaryOperationSubstitution_eq_fixed,
    internalSetGuardedEliminationAt, Matrix.cons_val] using h

theorem internalGodelUnaryOperationSubstitution_eq_iff_hf_bounded_certificate {o s X n t p d : V}
    (ho : o ∈ (5 : V)) (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (y : V) :
    y = internalGodelUnaryOperationSubstitution o (internalSetGuardedEliminationSeed s X n t) d p ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, o, internalSetGuardedEliminationSeed s X n t, p, d,
          W] boundedInternalGodelUnaryOperationSubstitutionWitness := by
  constructor
  · rintro rfl
    exact internalGodelUnaryOperationSubstitution_complete ho hn ht hTail hpHF hd hp
  · rintro ⟨W, _hW, h⟩
    exact (boundedInternalGodelUnaryOperationSubstitutionWitness_sound h).2.2.2

/-- The depth-zero compiler removes exactly the distinguished free hole.
Ordinary free names are unchanged; only operation argument bound variables lift. -/
theorem internalGodelUnaryOperationSubstitution_eliminates {o s X n t p : V}
    (ho : o ∈ (5 : V)) (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ (1 : V)) :
    IsInternalSetOperationElimination
      (fun w ↦ internalGodelUnaryValue o (w ‘ 0))
      s X n t p (internalGodelUnaryOperationSubstitution o (internalSetGuardedEliminationSeed s X
        n t) 0 p) := by
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  let : ℒₛₑₜ-function₁[V] (fun w : V ↦ internalGodelUnaryValue (i.val : V) (w ‘ 0)) :=
    Language.DefinableFunction₂.comp (.const (i.val : V)) (by zdef)
  rw [internalGodelUnaryOperationSubstitution_eq_fixed]
  exact internalSetGuardedElimination_eliminates
    (internalGodelSuppliedUnaryEnumeratorFixed_deterministic i) hp ht

/-- Existential closure only of the finite history support, not of a syntax
program or a semantic choice of formula. Parameters y, opcode, seed, source, depth. -/
def internalGodelUnaryOperationSubstitutionVerifier : Semisentence ℒₛₑₜ 5 :=
  ∃¹ (boundedInternalGodelUnaryOperationSubstitutionWitness.subst ![#1, #2, #3, #4, #5, #0])

theorem evalInSet_internalGodelUnaryOperationSubstitutionVerifier_sound {M : V}
    (hM : IsTransitive M) (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelUnaryOperationSubstitutionVerifier →
      e 1 ∈ (5 : V) ∧ e 3 ∈ cumulativeHierarchy (ω : V) ∧ e 4 ∈ (ω : V) ∧
        e 0 = internalGodelUnaryOperationSubstitution (e 1) (e 2) (e 4) (e 3) := by
  intro h
  simp only [internalGodelUnaryOperationSubstitutionVerifier, evalInSet_exs_iff] at h
  obtain ⟨W, hW, hBody⟩ := h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hActual :=
    ((boundedInternalGodelUnaryOperationSubstitutionWitness_membershipBounded.subst _).evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mp hBody
  rw [Semiformula.eval_substs] at hActual
  have hArgs : Semiterm.val (W :> e) Empty.elim ∘
      (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6) =
      ![e 0, e 1, e 2, e 3, e 4, W] := by
    funext i
    fin_cases i <;> rfl
  rw [hArgs] at hActual
  exact boundedInternalGodelUnaryOperationSubstitutionWitness_sound hActual

theorem evalInSet_internalGodelUnaryOperationSubstitutionVerifier_of_hf_subset {M s X n t : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M) (ho : e 1 ∈ (5 : V))
    (hSeed : e 2 = internalSetGuardedEliminationSeed s X n t)
    (hn : n ∈ (ω : V)) (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hTail : kpair.π₂ (e 2) ∈ cumulativeHierarchy (ω : V))
    (hpHF : e 3 ∈ cumulativeHierarchy (ω : V)) (hd : e 4 ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (e 2) (e 4)) (e 3)) :
    evalInSet M e Empty.elim internalGodelUnaryOperationSubstitutionVerifier ↔
      e 0 = internalGodelUnaryOperationSubstitution (e 1) (e 2) (e 4) (e 3) := by
  constructor
  · intro h
    exact (evalInSet_internalGodelUnaryOperationSubstitutionVerifier_sound hM e he h).2.2.2
  · intro hy
    have hTail' : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈
        cumulativeHierarchy (ω : V) := hSeed ▸ hTail
    have hp' : IsInternalBoundedFormula (insert s X)
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) (e
          4)) (e 3) :=
      hSeed ▸ hp
    obtain ⟨W, hW, hAccept⟩ :=
      (internalGodelUnaryOperationSubstitution_eq_iff_hf_bounded_certificate
      ho hn ht hTail' hpHF hd hp' (e 0)).mp (hSeed ▸ hy)
    rw [← hSeed] at hAccept
    have hActual : V ⊧/(W :> e) (boundedInternalGodelUnaryOperationSubstitutionWitness.subst
      ![#1, #2, #3, #4, #5, #0]) := by
      rw [Semiformula.eval_substs]
      have hArgs : Semiterm.val (W :> e) Empty.elim ∘
          (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6) =
          ![e 0, e 1, e 2, e 3, e 4, W] := by
        funext i
        fin_cases i <;> rfl
      rw [hArgs]
      exact hAccept
    simp only [internalGodelUnaryOperationSubstitutionVerifier, evalInSet_exs_iff]
    refine ⟨W, hHF _ hW, ?_⟩
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    exact ((boundedInternalGodelUnaryOperationSubstitutionWitness_membershipBounded.subst
      _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mpr hActual

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelSuppliedBodies -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The actual primitive bound-output compiler, using the fresh marker X.
No syntax is selected from semantic correctness or a production certificate. -/
noncomputable def internalGodelSuppliedBinaryBody (o X n t p : V) : V :=
  internalGodelBinaryOperationSubstitution o (internalSetGuardedEliminationSeed X X n t) 0
    (internalSetDeterministicBodySource X n p)

instance internalGodelSuppliedBinaryBody.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalGodelSuppliedBinaryBody (V := V)) := by
  unfold internalGodelSuppliedBinaryBody
  exact Language.DefinableFunction₄.comp (F := internalGodelBinaryOperationSubstitution)
    (.projection 0)
    (Language.DefinableFunction₄.comp (F := internalSetGuardedEliminationSeed)
      (.projection 1) (.projection 1) (.projection 2) (.projection 3))
    (.const 0)
    (Language.DefinableFunction₃.comp (F := internalSetDeterministicBodySource)
      (.projection 1) (.projection 2) (.projection 4))

theorem internalGodelSuppliedBinaryBody_eq_fixed (i : Fin 5) (X n t p : V) :
    internalGodelSuppliedBinaryBody (i.val : V) X n t p =
      internalSetDeterministicBodyElimination (internalGodelSuppliedBinaryEnumeratorFixed i)
        X n t p := by
  unfold internalGodelSuppliedBinaryBody
  rw [internalGodelBinaryOperationSubstitution_eq_fixed]
  rfl

/-- Primitive semantics are global: no HF assumption on names, maps or
source syntax is needed. Definability of the concrete operation is internal. -/
theorem internalGodelSuppliedBinaryBody_deterministic {o : V} (ho : o ∈ (5 : V)) :
    IsInternalSetDeterministicBody (2 : V)
      (fun w ↦ internalGodelBinaryValue o (w ‘ 0) (w ‘ 1))
      (internalGodelSuppliedBinaryBody o) := by
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  let : ℒₛₑₜ-function₁[V]
      (fun w : V ↦ internalGodelBinaryValue (i.val : V) (w ‘ 0) (w ‘ 1)) :=
    Language.DefinableFunction₃.comp (.const (i.val : V)) (by zdef) (by zdef)
  have h := IsInternalSetDeterministicBody.of_enumerator
    (internalGodelSuppliedBinaryEnumeratorFixed_deterministic (V := V) i)
  refine ⟨h.value_mem, ?_⟩
  intro X n t p ht hp
  rw [internalGodelSuppliedBinaryBody_eq_fixed]
  exact h.eliminates ht hp

noncomputable def internalGodelSuppliedUnaryBody (o X n t p : V) : V :=
  internalGodelUnaryOperationSubstitution o (internalSetGuardedEliminationSeed X X n t) 0
    (internalSetDeterministicBodySource X n p)

instance internalGodelSuppliedUnaryBody.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalGodelSuppliedUnaryBody (V := V)) := by
  unfold internalGodelSuppliedUnaryBody
  exact Language.DefinableFunction₄.comp (F := internalGodelUnaryOperationSubstitution)
    (.projection 0)
    (Language.DefinableFunction₄.comp (F := internalSetGuardedEliminationSeed)
      (.projection 1) (.projection 1) (.projection 2) (.projection 3))
    (.const 0)
    (Language.DefinableFunction₃.comp (F := internalSetDeterministicBodySource)
      (.projection 1) (.projection 2) (.projection 4))

theorem internalGodelSuppliedUnaryBody_eq_fixed (i : Fin 5) (X n t p : V) :
    internalGodelSuppliedUnaryBody (i.val : V) X n t p =
      internalSetDeterministicBodyElimination (internalGodelSuppliedUnaryEnumeratorFixed i)
        X n t p := by
  unfold internalGodelSuppliedUnaryBody
  rw [internalGodelUnaryOperationSubstitution_eq_fixed]
  rfl

theorem internalGodelSuppliedUnaryBody_deterministic {o : V} (ho : o ∈ (5 : V)) :
    IsInternalSetDeterministicBody (1 : V)
      (fun w ↦ internalGodelUnaryValue o (w ‘ 0)) (internalGodelSuppliedUnaryBody o) := by
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  let : ℒₛₑₜ-function₁[V] (fun w : V ↦ internalGodelUnaryValue (i.val : V) (w ‘ 0)) :=
    Language.DefinableFunction₂.comp (.const (i.val : V)) (by zdef)
  have h := IsInternalSetDeterministicBody.of_enumerator
    (internalGodelSuppliedUnaryEnumeratorFixed_deterministic (V := V) i)
  refine ⟨h.value_mem, ?_⟩
  intro X n t p ht hp
  rw [internalGodelSuppliedUnaryBody_eq_fixed]
  exact h.eliminates ht hp

/-- Binary composition at one fixed ordinary-name context. Child
correctness is required only at this X, never promoted to a global body
contract. The actual intermediate prefix is [b, a], read as [a, b]. -/
theorem internalGodelSuppliedBodies_binaryComposition_eliminates_at
    {k X : V} {F G0 G1 : V → V} {BF B0 B1 : V → V → V → V → V}
    (hF : IsInternalSetDeterministicBody (2 : V) F BF)
    (h0Mem : ∀ M w : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → G0 w ∈ M)
    (h1Mem : ∀ M w : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → G1 w ∈ M)
    (h0 : ∀ {n t p : V}, t ∈ internalSetTerms X n ^ k →
      IsInternalBoundedFormula X (succ n) p →
      IsInternalSetBoundedFunctionElimination G0 X n t p (B0 X n t p))
    (h1 : ∀ {n t p : V}, t ∈ internalSetTerms X n ^ k →
      IsInternalBoundedFormula X (succ n) p →
      IsInternalSetBoundedFunctionElimination G1 X n t p (B1 X n t p))
    {n t p : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination
      (fun w ↦ F (internalSetBinaryArgumentMap (G0 w) (G1 w))) X n t p
      (internalSetBinaryBodyComposition BF B0 B1 X n t p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  have htl := internalSetNativeMapLift_mem_function ht 1
  have hBody := internalSetBoundedBodyLift_bounded hn hp 2
  have hOuter := hF.eliminates (internalSetBinaryBoundArgumentMap_mem_function hn) hBody
  have hMiddle := h1 htl hOuter.1
  have hFirst := h0 ht hMiddle.1
  refine ⟨hFirst.1, ?_⟩
  intro M ε v hM hC hε hv
  let w := internalSetSubstitutionValues M ε v t
  let a := G0 w
  let b := G1 w
  have hw : w ∈ M ^ k := internalSetSubstitutionValues_mem_function ht hε hv
  have ha : a ∈ M := h0Mem M w hM hC hw
  have hb : b ∈ M := h1Mem M w hM hC hw
  have hpref : ∀ i : Fin 2, (![b, a] : Fin 2 → V) i ∈ M :=
    Fin.cases hb (Fin.cases ha (fun i ↦ Fin.elim0 i))
  have hvp := internalAssignmentPrefix_valid hv hpref
  have heFirst := hFirst.2 M ε v hM hC hε hv
  have heMiddle := hMiddle.2 M ε (assignmentPrepend M n a v) hM hC hε (hv.prepend ha)
  have hLiftValues : internalSetSubstitutionValues M ε (assignmentPrepend M n a v)
      (internalSetNativeMapLift X n 1 t) = w :=
    internalSetSubstitutionValues_shiftMap ht hε hv ha
  rw [hLiftValues] at heMiddle
  have heOuter := hOuter.2 M ε (internalAssignmentPrefix M n ![b, a] v) hM hC hε hvp
  rw [internalSetSubstitutionValues_binaryBoundArgumentMap hε hv ha hb] at heOuter
  have hz : F (internalSetBinaryArgumentMap a b) ∈ M :=
    hF.value_mem M _ hM hC
      ((internalSetBinaryArgumentMap_mem_function_iff M a b).mpr ⟨ha, hb⟩)
  exact heFirst.trans (heMiddle.trans (heOuter.trans
    (internalSetEval_boundedBodyLift hp.formula hε hv hz hpref)))

/-- Unary composition uses the one-element identity prefix, not the
reversed map used by binary composition. Ordinary names do not shift. -/
noncomputable def internalGodelSuppliedUnaryBodyComposition
    (BF B : V → V → V → V → V) (X n t p : V) : V :=
  B X n t (BF X (succ n) (internalSetComponentArgumentMap 1)
    (internalSetBoundedBodyLift 1 X n p))

instance internalGodelSuppliedUnaryBodyComposition.definable
    (BF B : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] BF] [ℒₛₑₜ-function₄[V] B] :
    ℒₛₑₜ-function₄[V] (internalGodelSuppliedUnaryBodyComposition BF B) := by
  let : ℒₛₑₜ-function₃[V] (internalSetBoundedBodyLift 1) :=
    internalSetBoundedBodyLift_function_definable 1
  unfold internalGodelSuppliedUnaryBodyComposition
  exact Language.DefinableFunction₄.comp (F := B) (.projection 0) (.projection 1) (.projection 2)
    (Language.DefinableFunction₄.comp (F := BF) (.projection 0)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 1)) (.const _)
      (Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 1)
        (.projection 0) (.projection 1) (.projection 3)))

theorem internalGodelSuppliedBodies_unaryComposition_eliminates_at
    {k X : V} {F G : V → V} {BF B : V → V → V → V → V}
    (hF : IsInternalSetDeterministicBody (1 : V) F BF)
    (hMem : ∀ M w : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → G w ∈ M)
    (hB : ∀ {n t p : V}, t ∈ internalSetTerms X n ^ k →
      IsInternalBoundedFormula X (succ n) p →
      IsInternalSetBoundedFunctionElimination G X n t p (B X n t p))
    {n t p : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination
      (fun w ↦ F (quoteNativeTuple ![G w])) X n t p
      (internalGodelSuppliedUnaryBodyComposition BF B X n t p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  have hOuter := internalSetComponentBody_bounded hF hn hp
  have hFirst := hB ht hOuter
  refine ⟨hFirst.1, ?_⟩
  intro M ε v hM hC hε hv
  let w := internalSetSubstitutionValues M ε v t
  let a := G w
  have hw : w ∈ M ^ k := internalSetSubstitutionValues_mem_function ht hε hv
  have ha : a ∈ M := hMem M w hM hC hw
  have hPref : ∀ i : Fin 1, (![a] : Fin 1 → V) i ∈ M :=
    Fin.cases ha (fun i ↦ Fin.elim0 i)
  have he := hFirst.2 M ε v hM hC hε hv
  exact he.trans (eval_internalSetComponentBody hF hp hM hC hε hv ![a] hPref)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelExpressionBodyCompilation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A query row records only native context, argument terms and continuation.
The ordinary free-name set remains a parameter of the table. -/
noncomputable def internalGodelBodyCompileState (n t p : V) : V := ⟨n, ⟨t, p⟩ₖ⟩ₖ

instance internalGodelBodyCompileState.definable :
    ℒₛₑₜ-function₃[V] internalGodelBodyCompileState := by
  unfold internalGodelBodyCompileState
  exact Language.DefinableFunction₂.comp (F := kpair) (.projection 0)
    (Language.DefinableFunction₂.comp (F := kpair) (.projection 1) (.projection 2))

theorem internalGodelBodyCompileState_mem_cumulativeHierarchy_omega {n t p : V}
    (hn : n ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalGodelBodyCompileState n t p ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hn
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy ht hp)

open Classical in
/-- One raw row of the set-valued expression fold. Child histories contain
entire tables, not Lean functions. A recursive query outside their HF domain
retains the native lookup default. Exact constructor tests reject malformed
local shapes; no semantic syntax witness is selected. -/
noncomputable def internalGodelBodyCompileAt (X c H state : V) : V :=
  let n := kpair.π₁ state
  let t := kpair.π₁ (kpair.π₂ state)
  let p := kpair.π₂ (kpair.π₂ state)
  if internalGodelVariableNode c then
    internalSetBoundedInstantiateBody X n (t ‘ (kpair.π₂ c)) p
  else if internalGodelBinaryNode c then
    let o := kpair.π₁ (kpair.π₂ c)
    let a := kpair.π₁ (kpair.π₂ (kpair.π₂ c))
    let b := kpair.π₂ (kpair.π₂ (kpair.π₂ c))
    let P := internalGodelSuppliedBinaryBody o X (internalSetNativeContext 2 n)
      internalSetBinaryBoundArgumentMap (internalSetBoundedBodyLift 2 X n p)
    let Q := (H ‘ b) ‘ (internalGodelBodyCompileState (succ n)
      (internalSetNativeMapLift X n 1 t) P)
    (H ‘ a) ‘ (internalGodelBodyCompileState n t Q)
  else if internalGodelUnaryNode c then
    let o := kpair.π₁ (kpair.π₂ c)
    let a := kpair.π₂ (kpair.π₂ c)
    let P := internalGodelSuppliedUnaryBody o X (succ n)
      (internalSetComponentArgumentMap 1) (internalSetBoundedBodyLift 1 X n p)
    (H ‘ a) ‘ (internalGodelBodyCompileState n t P)
  else internalSetFalsum

open Classical in
omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem bodyCompile_definable_if {m : ℕ}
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
  change w 0 = (if P (w ·.succ) then f (w ·.succ) else g (w ·.succ)) ↔ _
  by_cases h : P (w ·.succ) <;> simp only [h, ite_true, ite_false, true_and, false_and,
    not_true_eq_false, not_false_eq_true, or_false, false_or]

instance internalGodelBodyCompileAt.definable :
    ℒₛₑₜ-function₄[V] internalGodelBodyCompileAt := by
  let := internalSetNativeContext_function_definable (V := V) 2
  let := internalSetBoundedBodyLift_function_definable (V := V) 1
  let := internalSetBoundedBodyLift_function_definable (V := V) 2
  let := internalSetNativeMapLift_function_definable (V := V) 1
  let := internalSetBoundedInstantiateBody_function_definable (V := V)
  have hX : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦ w 0) := .projection 0
  have hH : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦ w 2) := .projection 2
  have hN : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦ kpair.π₁ (w 3)) :=
    Language.DefinableFunction₁.comp (F := kpair.π₁) (.projection 3)
  have hTail : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦ kpair.π₂ (w 3)) :=
    Language.DefinableFunction₁.comp (F := kpair.π₂) (.projection 3)
  have hT := Language.DefinableFunction₁.comp (F := kpair.π₁) hTail
  have hP := Language.DefinableFunction₁.comp (F := kpair.π₂) hTail
  have hRest : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦ kpair.π₂ (w 1)) :=
    Language.DefinableFunction₁.comp (F := kpair.π₂) (.projection 1)
  have hOp := Language.DefinableFunction₁.comp (F := kpair.π₁) hRest
  have hKids := Language.DefinableFunction₁.comp (F := kpair.π₂) hRest
  have hLeft := Language.DefinableFunction₁.comp (F := kpair.π₁) hKids
  have hRight := Language.DefinableFunction₁.comp (F := kpair.π₂) hKids
  have hN1 := Language.DefinableFunction₁.comp (F := succ) hN
  have hN2 := Language.DefinableFunction₁.comp (F := internalSetNativeContext 2) hN
  have hLift1 := Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 1) hX hN hP
  have hLift2 := Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 2) hX hN hP
  have hMap := Language.DefinableFunction₃.comp
    (F := fun X n t ↦ internalSetNativeMapLift X n 1 t) hX hN hT
  have hVar := Language.DefinableFunction₄.comp (F := internalSetBoundedInstantiateBody) hX hN
    (Language.DefinableFunction₂.comp (F := value) hT hRest) hP
  have hPrimBinary := Language.DefinableFunction₅.comp
    (F := internalGodelSuppliedBinaryBody) hOp hX hN2
    (.const (internalSetBinaryBoundArgumentMap (V := V))) hLift2
  have hBinaryRight := Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := value) hH hRight)
    (Language.DefinableFunction₃.comp (F := internalGodelBodyCompileState) hN1 hMap hPrimBinary)
  have hBinary := Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := value) hH hLeft)
    (Language.DefinableFunction₃.comp (F := internalGodelBodyCompileState) hN hT hBinaryRight)
  have hPrimUnary := Language.DefinableFunction₅.comp
    (F := internalGodelSuppliedUnaryBody) hOp hX hN1
    (.const (internalSetComponentArgumentMap (V := V) 1)) hLift1
  have hUnary := Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := value) hH hKids)
    (Language.DefinableFunction₃.comp (F := internalGodelBodyCompileState) hN hT hPrimUnary)
  have hVarNode : Language.Definable ℒₛₑₜ
      (fun w : Fin 4 → V ↦ internalGodelVariableNode (w 1)) :=
    Language.DefinablePred.comp (.projection 1)
  have hBinaryNode : Language.Definable ℒₛₑₜ
      (fun w : Fin 4 → V ↦ internalGodelBinaryNode (w 1)) :=
    Language.DefinablePred.comp (.projection 1)
  have hUnaryNode : Language.Definable ℒₛₑₜ
      (fun w : Fin 4 → V ↦ internalGodelUnaryNode (w 1)) :=
    Language.DefinablePred.comp (.projection 1)
  unfold internalGodelBodyCompileAt
  exact bodyCompile_definable_if hVarNode hVar
    (bodyCompile_definable_if hBinaryNode hBinary
      (bodyCompile_definable_if hUnaryNode hUnary (.const internalSetFalsum)))

/-- Each rank-recursive value is a set graph with domain HF. This is not
a claim that the graph itself, or every raw output row, belongs to HF. -/
noncomputable def internalGodelBodyCompileStep (X c H : V) : V :=
  classFunctionRestriction (internalGodelBodyCompileAt X c H)
    (Language.DefinableFunction₄.comp (F := internalGodelBodyCompileAt)
      (.const X) (.const c) (.const H) (.projection 0))
    (cumulativeHierarchy (ω : V))

instance internalGodelBodyCompileStep.definable :
    ℒₛₑₜ-function₃[V] internalGodelBodyCompileStep := by
  have hAt : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 6 → V ↦
      internalGodelBodyCompileAt (w 3) (w 4) (w 5) (w 0)) :=
    Language.DefinableFunction₄.comp (F := internalGodelBodyCompileAt)
      (.projection 3) (.projection 4) (.projection 5) (.projection 0)
  have hPair : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 6 → V ↦
      ⟨w 0, internalGodelBodyCompileAt (w 3) (w 4) (w 5) (w 0)⟩ₖ) :=
    Language.DefinableFunction₂.comp (F := kpair) (.projection 0) hAt
  have hEq := Language.DefinableRel.comp (P := Eq) (.projection 1) hPair
  have hMem : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      w 0 ∈ cumulativeHierarchy (ω : V)) := by zdef
  have hLeft : Language.Definable ℒₛₑₜ (fun w : Fin 5 → V ↦ w 0 ∈ w 1) := by zdef
  have hd : ℒₛₑₜ-relation₄[V] (fun f X c H ↦ ∀ a : V, a ∈ f ↔
      ∃ state ∈ cumulativeHierarchy (ω : V), a = ⟨state,
        internalGodelBodyCompileAt X c H state⟩ₖ) := by
    exact (hLeft.biconditional ((hMem.and hEq).exs)).all
  apply hd.of_iff
  intro w
  change w 0 = internalGodelBodyCompileStep (w 1) (w 2) (w 3) ↔ _
  simp only [internalGodelBodyCompileStep, mem_ext_iff, mem_classFunctionRestriction]

theorem internalGodelBodyCompileStep_isFunction (X c H : V) :
    IsFunction (internalGodelBodyCompileStep X c H) := classFunctionRestriction.isFunction _ _ _

theorem internalGodelBodyCompileStep_domain (X c H : V) :
    domain (internalGodelBodyCompileStep X c H) = cumulativeHierarchy (ω : V) :=
  domain_classFunctionRestriction _ _ _

theorem internalGodelBodyCompileStep_value (X c H : V) {state : V}
    (hState : state ∈ cumulativeHierarchy (ω : V)) :
    (internalGodelBodyCompileStep X c H) ‘ state = internalGodelBodyCompileAt X c H state :=
  value_eq_of_kpair_mem (classFunctionRestriction.isFunction _ _ _).mem_function
    (kpair_mem_classFunctionRestriction.mpr ⟨hState, rfl⟩)

/-- Internal rank recursion produces a table of query rows for each native
expression. No conversion to an externally finite syntax tree occurs. -/
noncomputable def internalGodelBodyCompileTable (X c : V) : V :=
  rankRecursion (internalGodelBodyCompileStep X)
    (Language.DefinableFunction₃.comp (F := internalGodelBodyCompileStep)
      (.const X) (.projection 0) (.projection 1)) c

instance internalGodelBodyCompileTable.definable :
    ℒₛₑₜ-function₂[V] internalGodelBodyCompileTable :=
  rankRecursion_parameter_definable internalGodelBodyCompileStep
    internalGodelBodyCompileStep.definable

theorem internalGodelBodyCompileTable_eq (X c : V) :
    internalGodelBodyCompileTable X c = internalGodelBodyCompileStep X c
      (classFunctionRestriction (internalGodelBodyCompileTable X)
        (Language.DefinableFunction₂.comp (F := internalGodelBodyCompileTable)
          (.const X) (.projection 0)) (cumulativeHierarchy (rank c))) :=
  rankRecursion_eq _ _ _

theorem internalGodelBodyCompileTable_isFunction (X c : V) :
    IsFunction (internalGodelBodyCompileTable X c) := by
  rw [internalGodelBodyCompileTable_eq]
  exact internalGodelBodyCompileStep_isFunction _ _ _

theorem internalGodelBodyCompileTable_domain (X c : V) :
    domain (internalGodelBodyCompileTable X c) = cumulativeHierarchy (ω : V) := by
  rw [internalGodelBodyCompileTable_eq, internalGodelBodyCompileStep_domain]

/-- The actual reference program is native table lookup. A malformed or
non-HF query retains the ordinary total lookup behavior. -/
noncomputable def internalGodelBodyCompile (X c n t p : V) : V :=
  (internalGodelBodyCompileTable X c) ‘ (internalGodelBodyCompileState n t p)

instance internalGodelBodyCompile.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalGodelBodyCompile (V := V)) := by
  unfold internalGodelBodyCompile
  exact Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := internalGodelBodyCompileTable)
      (.projection 0) (.projection 1))
    (Language.DefinableFunction₃.comp (F := internalGodelBodyCompileState)
      (.projection 2) (.projection 3) (.projection 4))

/-- The lower-rank history contains each complete predecessor table, so
constructor equations do not require separate HF hypotheses on child queries. -/
theorem internalGodelBodyCompileTable_history_value (X : V) {a c : V}
    (h : rank a ∈ rank c) :
    (classFunctionRestriction (internalGodelBodyCompileTable X)
      (Language.DefinableFunction₂.comp (F := internalGodelBodyCompileTable)
        (.const X) (.projection 0)) (cumulativeHierarchy (rank c))) ‘ a =
      internalGodelBodyCompileTable X a :=
  rankRecursion_history_value (internalGodelBodyCompileStep X) _ h

theorem internalGodelBodyCompile_of_state_not_mem_cumulativeHierarchy_omega
    (X c n t p : V)
    (hState : internalGodelBodyCompileState n t p ∉ cumulativeHierarchy (ω : V)) :
    internalGodelBodyCompile X c n t p = ∅ := by
  apply subset_antisymm ?_ (empty_subset _)
  intro z hz
  change z ∈ (internalGodelBodyCompileTable X c) ‘ (internalGodelBodyCompileState n t p) at hz
  unfold value at hz
  obtain ⟨_, y, _, hy⟩ := mem_sep_iff.mp hz
  exact (hState (by
    rw [← internalGodelBodyCompileTable_domain X c]
    exact mem_domain_of_kpair_mem hy)).elim

theorem internalGodelBodyCompile_var (X i n t p : V)
    (hState : internalGodelBodyCompileState n t p ∈ cumulativeHierarchy (ω : V)) :
    internalGodelBodyCompile X (internalGodelVar i) n t p =
      internalSetBoundedInstantiateBody X n (t ‘ i) p := by
  unfold internalGodelBodyCompile
  rw [internalGodelBodyCompileTable_eq, internalGodelBodyCompileStep_value _ _ _ hState]
  simp only [internalGodelBodyCompileAt, internalGodelBodyCompileState,
    internalGodelVariableNode, internalGodelVar, kpair.π₁_kpair, kpair.π₂_kpair, ite_true]

theorem internalGodelBodyCompile_binary (X o a b n t p : V)
    (hState : internalGodelBodyCompileState n t p ∈ cumulativeHierarchy (ω : V)) :
    internalGodelBodyCompile X (internalGodelBinary o a b) n t p =
      internalGodelBodyCompile X a n t
        (internalGodelBodyCompile X b (succ n) (internalSetNativeMapLift X n 1 t)
          (internalGodelSuppliedBinaryBody o X (internalSetNativeContext 2 n)
            internalSetBinaryBoundArgumentMap (internalSetBoundedBodyLift 2 X n p))) := by
  unfold internalGodelBodyCompile
  rw [internalGodelBodyCompileTable_eq, internalGodelBodyCompileStep_value _ _ _ hState]
  have h10 : (1 : V) ≠ 0 := one_ne_zero
  simp only [internalGodelBodyCompileAt, internalGodelBodyCompileState,
    internalGodelVariableNode, internalGodelBinaryNode, internalGodelBinary, internalGodelVar,
    kpair.π₁_kpair, kpair.π₂_kpair, kpair_iff, h10, false_and, ite_false, ite_true]
  have hLeft := internalGodelBodyCompileTable_history_value X (rank_lt_internalGodelBinary_left o
    a b)
  have hRight := internalGodelBodyCompileTable_history_value X (rank_lt_internalGodelBinary_right
    o a b)
  simp only [internalGodelBinary] at hLeft hRight
  rw [hLeft, hRight]

theorem internalGodelBodyCompile_unary (X o a n t p : V)
    (hState : internalGodelBodyCompileState n t p ∈ cumulativeHierarchy (ω : V)) :
    internalGodelBodyCompile X (internalGodelUnary o a) n t p =
      internalGodelBodyCompile X a n t
        (internalGodelSuppliedUnaryBody o X (succ n) (internalSetComponentArgumentMap 1)
          (internalSetBoundedBodyLift 1 X n p)) := by
  unfold internalGodelBodyCompile
  rw [internalGodelBodyCompileTable_eq, internalGodelBodyCompileStep_value _ _ _ hState]
  have h20 : (2 : V) ≠ 0 :=
    (SetSyntaxQuotation.natCode_eq_iff 2 0).not.mpr (by decide)
  have h21 : (2 : V) ≠ 1 :=
    (SetSyntaxQuotation.natCode_eq_iff 2 1).not.mpr (by decide)
  simp only [internalGodelBodyCompileAt, internalGodelBodyCompileState,
    internalGodelVariableNode, internalGodelBinaryNode, internalGodelUnaryNode,
    internalGodelUnary, internalGodelBinary, internalGodelVar,
    kpair.π₁_kpair, kpair.π₂_kpair, kpair_iff, h20, h21, false_and, true_and, ite_false, ite_true]
  have hChild := internalGodelBodyCompileTable_history_value X (rank_lt_internalGodelUnary o a)
  simp only [internalGodelUnary] at hChild
  rw [hChild]

theorem internalGodelBodyCompile_of_not_node (X c n t p : V)
    (hState : internalGodelBodyCompileState n t p ∈ cumulativeHierarchy (ω : V))
    (hv : ¬internalGodelVariableNode c) (hb : ¬internalGodelBinaryNode c)
    (hu : ¬internalGodelUnaryNode c) :
    internalGodelBodyCompile X c n t p = internalSetFalsum := by
  unfold internalGodelBodyCompile
  rw [internalGodelBodyCompileTable_eq, internalGodelBodyCompileStep_value _ _ _ hState]
  simp only [internalGodelBodyCompileAt, hv, hb, hu, ite_false]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelExpressionPrimitiveCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Literal fixed-label body certificates. The inherited producer is
used only with bounded source completeness, including for the five
primitives which do not have a full-source enumerator producer. -/
def boundedInternalGodelSuppliedBinaryBodyFixedWitness (i : Fin 5) :
    Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetDeterministicBodyWitness
    (boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness i)

def boundedInternalGodelSuppliedUnaryBodyFixedWitness (i : Fin 5) :
    Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetDeterministicBodyWitness
    (boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness i)

theorem boundedInternalGodelSuppliedBinaryBodyFixedWitness_membershipBounded (i : Fin 5) :
    IsMembershipBounded (boundedInternalGodelSuppliedBinaryBodyFixedWitness i) :=
  boundedInternalSetDeterministicBodyWitness_membershipBounded
    (boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness_membershipBounded i)

theorem boundedInternalGodelSuppliedUnaryBodyFixedWitness_membershipBounded (i : Fin 5) :
    IsMembershipBounded (boundedInternalGodelSuppliedUnaryBodyFixedWitness i) :=
  boundedInternalSetDeterministicBodyWitness_membershipBounded
    (boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness_membershipBounded i)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem primitiveBody_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

section Generic
variable {k : V} {E : V → V → V → V → V}
variable [ℒₛₑₜ-function₄[V] E] {φ : Semisentence ℒₛₑₜ 6}

private theorem primitiveBody_sound (hP : IsInternalSetBoundedSourceProduction k E φ)
    {y X n t p W : V}
    (h : V ⊧/![y, X, n, t, p, W] (boundedInternalSetDeterministicBodyWitness φ)) :
    y = internalSetDeterministicBodyElimination E X n t p := by
  obtain ⟨Y, _hY, one, _hOne, hole, _hHole, source, _hSource, nt, _hnt, tail, _hTail,
    seed, _hSeed, zero, _hZero, WI, _hWI, WG, _hWG, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hInst,
      hGuard⟩ :=
    (eval_boundedInternalSetDeterministicBodyWitness_iff φ ![y, X, n, t, p, W]).mp h
  have hSource := (boundedInternalSetBodyInstantiationWitness_sound hInst).2.2.2
  have hOutput :=
    (boundedInternalSetGuardedHistoryOutputWitness_sound_of_boundedSource hP hGuard).2.2
  rw [hSource] at hOutput
  exact hOutput

private theorem primitiveBody_complete
    {F : V → V} (hP : IsInternalSetBoundedSourceProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalSetDeterministicBodyElimination E X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetDeterministicBodyElimination E X n t p, X, n, t, p, W]
          (boundedInternalSetDeterministicBodyWitness φ) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  have hY : insert X X ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hX hX
  have hHole : IsInternalSetTerm (insert X X) n (internalSetFvar X) :=
    isInternalSetTerm_fvar_iff.mpr ⟨hn, by simp⟩
  have hpY : IsInternalBoundedFormula (insert X X) (succ n) p :=
    hp.mono_free (fun i hi ↦ by simp [hi])
  let source := internalSetDeterministicBodySource X n p
  let nt := ⟨n, t⟩ₖ
  let tail := ⟨X, nt⟩ₖ
  let seed := internalSetGuardedEliminationSeed X X n t
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hn
  have hnt : nt ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hnHF htHF
  have hTail : tail ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hX hnt
  have hSeed : seed ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hX hTail
  have hSource : source ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedInstantiateBody_mem_cumulativeHierarchy_omega hY hHole hpY.formula
  obtain ⟨WI, hWI, hInst⟩ :=
    exists_hf_boundedInternalSetBodyInstantiationWitness hY hHole hpY.formula
  have hSourceTyped : IsInternalBoundedFormula (insert X X)
      (internalSetGuardedEliminationContextAt seed (0 : V)) source := by
    simpa only [internalSetGuardedEliminationContextAt_zero, seed,
      internalSetGuardedEliminationSeed,
      kpair.π₁_kpair, kpair.π₂_kpair] using internalSetDeterministicBodySource_bounded hp
  have hTail' : kpair.π₂ seed ∈ cumulativeHierarchy (ω : V) := by
    simpa only [seed, internalSetGuardedEliminationSeed, kpair.π₂_kpair] using hTail
  obtain ⟨WG, hWG, hGuard⟩ :=
    internalSetGuardedHistoryOutput_complete_of_boundedSource hP hE hn ht hTail' hSource
      zero_mem_ω hSourceTyped
  let values : Fin 10 → V := ![insert X X, (1 : V), internalSetFvar X, source, nt, tail, seed,
    (0 : V), WI, WG]
  have hOne : (1 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1)
  have hHoleHF := internalSetFvar_mem_cumulativeHierarchy_omega hX
  have hZero : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hY, hOne, hHoleHF, hSource, hnt, hTail, hSeed, hZero, hWI, hWG, fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hMem (i : Fin 10) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hOut := (internalSetDeterministicBodyElimination_bounded hE ht
    hp).formula.mem_cumulativeHierarchy_omega_of_free_codes
    ((cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX)
  refine ⟨hOut, W, primitiveBody_finite_hf values hValues, ?_⟩
  apply (eval_boundedInternalSetDeterministicBodyWitness_iff φ _).mpr
  exact ⟨insert X X, hMem 0, (1 : V), hMem 1, internalSetFvar X, hMem 2, source, hMem 3,
    nt, hMem 4, tail, hMem 5, seed, hMem 6, (0 : V), hMem 7, WI, hMem 8, WG, hMem 9,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hInst, hGuard⟩


/-- Systematic one-way weak-source body adapter. It uses the unchanged
literal body matrix and never upgrades bounded-source production to
full-source production. No zdef of F is required. -/
theorem internalGodelPrimitiveBody_production {F : V → V}
    (hP : IsInternalSetBoundedSourceProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) :
    IsInternalSetBoundedSourceProduction k (internalSetDeterministicBodyElimination E)
      (boundedInternalSetDeterministicBodyWitness φ) := by
  refine ⟨boundedInternalSetDeterministicBodyWitness_membershipBounded hP.bounded,
    fun h ↦ primitiveBody_sound hP h,
    fun hCD h ↦ boundedInternalSetDeterministicBodyWitness_mono_support hCD h, ?_⟩
  intro X n t p hX ht htHF hp
  exact primitiveBody_complete hP hE hX ht htHF hp

end Generic

theorem internalGodelSuppliedBinaryBody_fixedProduction (i : Fin 5) :
    IsInternalSetBoundedSourceProduction (2 : V) (internalGodelSuppliedBinaryBody (i.val : V))
      (boundedInternalGodelSuppliedBinaryBodyFixedWitness i) := by
  have hEq : internalGodelSuppliedBinaryBody (i.val : V) =
      internalSetDeterministicBodyElimination (internalGodelSuppliedBinaryEnumeratorFixed i) := by
    funext X n t p
    exact internalGodelSuppliedBinaryBody_eq_fixed i X n t p
  rw [hEq]
  exact internalGodelPrimitiveBody_production
    (internalGodelSuppliedBinaryEnumeratorFixed_boundedSourceProduction i)
    (internalGodelSuppliedBinaryEnumeratorFixed_deterministic i)

theorem internalGodelSuppliedUnaryBody_fixedProduction (i : Fin 5) :
    IsInternalSetBoundedSourceProduction (1 : V) (internalGodelSuppliedUnaryBody (i.val : V))
      (boundedInternalGodelSuppliedUnaryBodyFixedWitness i) := by
  have hEq : internalGodelSuppliedUnaryBody (i.val : V) =
      internalSetDeterministicBodyElimination (internalGodelSuppliedUnaryEnumeratorFixed i) := by
    funext X n t p
    exact internalGodelSuppliedUnaryBody_eq_fixed i X n t p
  rw [hEq]
  exact internalGodelPrimitiveBody_production
    (internalGodelSuppliedUnaryEnumeratorFixed_boundedSourceProduction i)
    (internalGodelSuppliedUnaryEnumeratorFixed_deterministic i)

private def primitiveBodyUniformWitness (φ : Fin 5 → Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 7 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    ((φ i).subst ![#0, #2, #3, #4, #5, #6])

private theorem primitiveBodyUniformWitness_bounded (φ : Fin 5 → Semisentence ℒₛₑₜ 6)
    (hφ : ∀ i, IsMembershipBounded (φ i)) :
    IsMembershipBounded (primitiveBodyUniformWitness φ) := by
  have hDisj {m l : ℕ} (ψ : Fin m → Semisentence ℒₛₑₜ l)
      (hψ : ∀ i, IsMembershipBounded (ψ i)) : IsMembershipBounded (Matrix.disj ψ) := by
    induction m with
    | zero => exact .falsum
    | succ m ih => exact .or (hψ 0) (ih (fun i ↦ ψ i.succ) (fun i ↦ hψ i.succ))
  exact hDisj _ (fun i ↦ .and (boundedNumeralGraph_membershipBounded _ _)
    ((hφ i).subst _))

private theorem primitiveBodyUniformWitness_eval
    (φ : Fin 5 → Semisentence ℒₛₑₜ 6) (e : Fin 7 → V) :
    V ⊧/e (primitiveBodyUniformWitness φ) ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0, e 2, e 3, e 4, e 5, e 6] (φ i) := by
  have hSub (i : Fin 5) :
      V ⊧/e ((φ i).subst ![#0, #2, #3, #4, #5, #6]) ↔
        V ⊧/![e 0, e 2, e 3, e 4, e 5, e 6] (φ i) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val e Empty.elim ∘
        (![#0, #2, #3, #4, #5, #6] : Fin 6 → Semiterm ℒₛₑₜ Empty 7) =
        ![e 0, e 2, e 3, e 4, e 5, e 6] := by
      funext j
      fin_cases j <;> rfl
    rw [hEnv]
  simp only [primitiveBodyUniformWitness, Matrix.disj_hom_prop,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedNumeralGraph_iff, Semiterm.val_bvar, hSub]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem primitiveBodyUniformView_mono
    (codes : Fin 5 → V) (φ : Fin 5 → Semisentence ℒₛₑₜ 6)
    (ψ : Semisentence ℒₛₑₜ 7)
    (hView : ∀ e : Fin 7 → V, (V ⊧/e ψ) ↔
      ∃ i : Fin 5, e 1 = codes i ∧ V ⊧/![e 0, e 2, e 3, e 4, e 5, e 6] (φ i))
    (hMono : ∀ i : Fin 5, ∀ y X n t p C D : V, C ⊆ D →
      (V ⊧/![y, X, n, t, p, C] (φ i)) → (V ⊧/![y, X, n, t, p, D] (φ i)))
    (y o X n t p C D : V) (hCD : C ⊆ D)
    (h : V ⊧/![y, o, X, n, t, p, C] ψ) : V ⊧/![y, o, X, n, t, p, D] ψ := by
  have hData := (hView (show Fin 7 → V from ![y, o, X, n, t, p, C])).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨i, hi, hLeaf⟩ := hData
  have hLeafD : V ⊧/![y, X, n, t, p, D] (φ i) := hMono i y X n t p C D hCD hLeaf
  apply (hView (show Fin 7 → V from ![y, o, X, n, t, p, D])).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨i, hi, hLeafD⟩

/-- Uniform native-opcode body matrix in order y,o,X,n,t,p,C.
It checks literal syntax production, not semantic equivalence. -/
def boundedInternalGodelSuppliedBinaryBodyWitness : Semisentence ℒₛₑₜ 7 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    ((boundedInternalGodelSuppliedBinaryBodyFixedWitness i).subst ![#0, #2, #3, #4, #5, #6])

def boundedInternalGodelSuppliedUnaryBodyWitness : Semisentence ℒₛₑₜ 7 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    ((boundedInternalGodelSuppliedUnaryBodyFixedWitness i).subst ![#0, #2, #3, #4, #5, #6])

theorem boundedInternalGodelSuppliedBinaryBodyWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelSuppliedBinaryBodyWitness :=
  primitiveBodyUniformWitness_bounded boundedInternalGodelSuppliedBinaryBodyFixedWitness
    boundedInternalGodelSuppliedBinaryBodyFixedWitness_membershipBounded

theorem boundedInternalGodelSuppliedUnaryBodyWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelSuppliedUnaryBodyWitness :=
  primitiveBodyUniformWitness_bounded boundedInternalGodelSuppliedUnaryBodyFixedWitness
    boundedInternalGodelSuppliedUnaryBodyFixedWitness_membershipBounded

theorem eval_boundedInternalGodelSuppliedBinaryBodyWitness_iff (e : Fin 7 → V) :
    V ⊧/e boundedInternalGodelSuppliedBinaryBodyWitness ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0, e 2, e 3, e 4, e 5,
          e 6] (boundedInternalGodelSuppliedBinaryBodyFixedWitness i) :=
  primitiveBodyUniformWitness_eval boundedInternalGodelSuppliedBinaryBodyFixedWitness e

theorem eval_boundedInternalGodelSuppliedUnaryBodyWitness_iff (e : Fin 7 → V) :
    V ⊧/e boundedInternalGodelSuppliedUnaryBodyWitness ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0, e 2, e 3, e 4, e 5, e 6] (boundedInternalGodelSuppliedUnaryBodyFixedWitness i) :=
  primitiveBodyUniformWitness_eval boundedInternalGodelSuppliedUnaryBodyFixedWitness e

theorem boundedInternalGodelSuppliedBinaryBodyWitness_sound {y o X n t p C : V}
    (h : V ⊧/![y, o, X, n, t, p, C] boundedInternalGodelSuppliedBinaryBodyWitness) :
    o ∈ (5 : V) ∧ y = internalGodelSuppliedBinaryBody o X n t p := by
  obtain ⟨i, rfl, h⟩ :=
    (eval_boundedInternalGodelSuppliedBinaryBodyWitness_iff ![y, o, X, n, t, p, C]).mp h
  exact ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i, rfl⟩,
    (internalGodelSuppliedBinaryBody_fixedProduction (V := V) i).sound h⟩

theorem boundedInternalGodelSuppliedUnaryBodyWitness_sound {y o X n t p C : V}
    (h : V ⊧/![y, o, X, n, t, p, C] boundedInternalGodelSuppliedUnaryBodyWitness) :
    o ∈ (5 : V) ∧ y = internalGodelSuppliedUnaryBody o X n t p := by
  obtain ⟨i, rfl, h⟩ :=
    (eval_boundedInternalGodelSuppliedUnaryBodyWitness_iff ![y, o, X, n, t, p, C]).mp h
  exact ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i, rfl⟩,
    (internalGodelSuppliedUnaryBody_fixedProduction (V := V) i).sound h⟩

theorem boundedInternalGodelSuppliedBinaryBodyWitness_mono_support
    {y o X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, o, X, n, t, p, C] boundedInternalGodelSuppliedBinaryBodyWitness) :
    V ⊧/![y, o, X, n, t, p, D] boundedInternalGodelSuppliedBinaryBodyWitness := by
  refine primitiveBodyUniformView_mono (V := V) (fun i ↦ (i.val : V))
    boundedInternalGodelSuppliedBinaryBodyFixedWitness boundedInternalGodelSuppliedBinaryBodyWitness
    (fun e ↦ eval_boundedInternalGodelSuppliedBinaryBodyWitness_iff (V := V) e)
    ?_ y o X n t p C D hCD h
  intro i y X n t p C D hCD h
  exact (internalGodelSuppliedBinaryBody_fixedProduction (V := V) i).mono
    (y := y) (X := X) (n := n) (t := t) (p := p) (C := C) (D := D) hCD h

theorem boundedInternalGodelSuppliedUnaryBodyWitness_mono_support
    {y o X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, o, X, n, t, p, C] boundedInternalGodelSuppliedUnaryBodyWitness) :
    V ⊧/![y, o, X, n, t, p, D] boundedInternalGodelSuppliedUnaryBodyWitness := by
  refine primitiveBodyUniformView_mono (V := V) (fun i ↦ (i.val : V))
    boundedInternalGodelSuppliedUnaryBodyFixedWitness boundedInternalGodelSuppliedUnaryBodyWitness
    (fun e ↦ eval_boundedInternalGodelSuppliedUnaryBodyWitness_iff (V := V) e)
    ?_ y o X n t p C D hCD h
  intro i y X n t p C D hCD h
  exact (internalGodelSuppliedUnaryBody_fixedProduction (V := V) i).mono
    (y := y) (X := X) (n := n) (t := t) (p := p) (C := C) (D := D) hCD h

/-- Finite native primitive arity supplies actual mapHF; no assertion
that an arbitrary typed map at an infinite arity is HF is used. -/
theorem internalGodelSuppliedBinaryBody_complete {o X n t p : V}
    (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelSuppliedBinaryBody o X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelSuppliedBinaryBody o X n t p, o, X, n, t, p, C]
          boundedInternalGodelSuppliedBinaryBodyWitness := by
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  have htHF := internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX (ofNat_mem_ω 2) ht
  obtain ⟨hy, C, hC, h⟩ := (internalGodelSuppliedBinaryBody_fixedProduction (V :=
    V) i).complete hX ht htHF hp
  exact ⟨hy, C, hC, (eval_boundedInternalGodelSuppliedBinaryBodyWitness_iff
    ![internalGodelSuppliedBinaryBody (i.val : V) X n t p, (i.val : V), X, n, t, p, C]).mpr ⟨i,
      rfl, h⟩⟩

theorem internalGodelSuppliedUnaryBody_complete {o X n t p : V}
    (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelSuppliedUnaryBody o X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelSuppliedUnaryBody o X n t p, o, X, n, t, p, C]
          boundedInternalGodelSuppliedUnaryBodyWitness := by
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  have htHF := internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX (ofNat_mem_ω 1) ht
  obtain ⟨hy, C, hC, h⟩ := (internalGodelSuppliedUnaryBody_fixedProduction (V :=
    V) i).complete hX ht htHF hp
  exact ⟨hy, C, hC, (eval_boundedInternalGodelSuppliedUnaryBodyWitness_iff
    ![internalGodelSuppliedUnaryBody (i.val : V) X n t p, (i.val : V), X, n, t, p, C]).mpr ⟨i,
      rfl, h⟩⟩

theorem internalGodelSuppliedBinaryBody_eq_iff_hf_bounded_certificate
    {o X n t p : V} (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelSuppliedBinaryBody o X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, o, X, n, t, p, C] boundedInternalGodelSuppliedBinaryBodyWitness := by
  constructor
  · rintro rfl
    exact (internalGodelSuppliedBinaryBody_complete ho hX ht hp).2
  · rintro ⟨C, _hC, h⟩
    exact (boundedInternalGodelSuppliedBinaryBodyWitness_sound h).2

theorem internalGodelSuppliedUnaryBody_eq_iff_hf_bounded_certificate
    {o X n t p : V} (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelSuppliedUnaryBody o X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, o, X, n, t, p, C] boundedInternalGodelSuppliedUnaryBodyWitness := by
  constructor
  · rintro rfl
    exact (internalGodelSuppliedUnaryBody_complete ho hX ht hp).2
  · rintro ⟨C, _hC, h⟩
    exact (boundedInternalGodelSuppliedUnaryBodyWitness_sound h).2

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelExpressionBodyCorrectness -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Correctness of the actual table-lookup compiler at HF ordinary names.
The table itself is a set-valued reference object, not an HF certificate. -/
def IsInternalGodelBodyCompilationCorrect (k c : V) : Prop :=
  ∀ X n t p : V, X ∈ cumulativeHierarchy (ω : V) →
    t ∈ internalSetTerms X n ^ k → IsInternalBoundedFormula X (succ n) p →
    IsInternalSetBoundedFunctionElimination (fun w ↦ internalGodelEval w c)
      X n t p (internalGodelBodyCompile X c n t p)

instance IsInternalGodelBodyCompilationCorrect.definable :
    ℒₛₑₜ-relation[V] (IsInternalGodelBodyCompilationCorrect (V := V)) := by
  let F : V → V → V := fun c w ↦ internalGodelEval w c
  let : ℒₛₑₜ-function₂[V] F :=
    Language.DefinableFunction₂.comp (F := internalGodelEval) (.projection 1) (.projection 0)
  unfold IsInternalGodelBodyCompilationCorrect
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
      · exact Language.Definable.substitution
          (f := ![(fun v : Fin 6 → V ↦ v 5), (fun v ↦ v 3), (fun v ↦ v 2),
            (fun v ↦ v 1), (fun v ↦ v 0),
            (fun v ↦ internalGodelBodyCompile (v 3) (v 5) (v 2) (v 1) (v 0))])
          (IsInternalSetBoundedFunctionElimination.definable_family F) (by
            intro i
            exact Fin.cases (.projection 5) (fun i ↦ Fin.cases (.projection 3) (fun i ↦
              Fin.cases (.projection 2) (fun i ↦ Fin.cases (.projection 1) (fun i ↦
                Fin.cases (.projection 0) (fun i ↦ Fin.cases
                  (Language.DefinableFunction₅.comp (F := internalGodelBodyCompile)
                    (.projection 3) (.projection 5) (.projection 2) (.projection 1) (.projection 0))
                  (fun j ↦ Fin.elim0 j) i) i) i) i) i) i)

/-- A typed query lies in the actual reference table domain. The proof
uses native finite arity, not an external enumeration of the input code. -/
theorem internalGodelBodyCompileState_mem_of_typed {k X n t p : V}
    (hk : k ∈ (ω : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelBodyCompileState n t p ∈ cumulativeHierarchy (ω : V) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  exact internalGodelBodyCompileState_mem_cumulativeHierarchy_omega
    (mem_cumulativeHierarchy_omega_of_mem_omega hn)
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX hk ht)
    (hp.formula.mem_cumulativeHierarchy_omega_of_free_codes
      (fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx))

/-- The genuine native expression fold compiles every native expression.
Child contracts are used only at the same fixed name set X. -/
theorem internalGodelBodyCompile_correct {k c : V}
    (hc : IsInternalGodelExpression k c) : IsInternalGodelBodyCompilationCorrect k c := by
  apply IsInternalGodelExpression.induction IsInternalGodelBodyCompilationCorrect
    IsInternalGodelBodyCompilationCorrect.definable ?_ ?_ ?_ hc
  · intro k i hk hi X n t p hX ht hp
    rw [internalGodelBodyCompile_var X i n t p
      (internalGodelBodyCompileState_mem_of_typed hk hX ht hp)]
    have hti : IsInternalSetTerm X n (t ‘ i) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht hi))
    refine ⟨internalSetBoundedInstantiateBody_bounded hti hp, ?_⟩
    intro M ε v _hM _hC hε hv
    rw [internalSetEval_boundedInstantiateBody hti hp.formula hε hv]
    change InternalSetEval M X ε
        (assignmentPrepend M n (internalSetTermValue ε v (t ‘ i)) v) p ↔
      InternalSetEval M X ε
        (assignmentPrepend M n (internalGodelEval (internalSetSubstitutionValues M ε v t)
          (internalGodelVar i)) v) p
    rw [internalGodelEval_var, internalSetSubstitutionValues_value ht hε hv hi]
  · intro k o a b ho ha hb ihA ihB X n t p hX ht hp
    rw [internalGodelBodyCompile_binary X o a b n t p
      (internalGodelBodyCompileState_mem_of_typed ha.arity_mem_omega hX ht hp)]
    have h := internalGodelSuppliedBodies_binaryComposition_eliminates_at
      (k := k) (X := X)
      (F := fun w ↦ internalGodelBinaryValue o (w ‘ 0) (w ‘ 1))
      (G0 := fun w ↦ internalGodelEval w a) (G1 := fun w ↦ internalGodelEval w b)
      (BF := internalGodelSuppliedBinaryBody o)
      (B0 := fun X n t p ↦ internalGodelBodyCompile X a n t p)
      (B1 := fun X n t p ↦ internalGodelBodyCompile X b n t p)
      (internalGodelSuppliedBinaryBody_deterministic ho)
      (fun M w _hM hC hw ↦ ha.eval_mem_closedSet hC w
        (fun i hi ↦ range_subset_of_mem_function hw _ (value_mem_range hw hi)))
      (fun M w _hM hC hw ↦ hb.eval_mem_closedSet hC w
        (fun i hi ↦ range_subset_of_mem_function hw _ (value_mem_range hw hi)))
      (fun {_n _t _p} ht hp ↦ ihA X _n _t _p hX ht hp)
      (fun {_n _t _p} ht hp ↦ ihB X _n _t _p hX ht hp) ht hp
    have hEq : (fun w : V ↦ internalGodelBinaryValue o
        ((internalSetBinaryArgumentMap (internalGodelEval w a) (internalGodelEval w b)) ‘ 0)
        ((internalSetBinaryArgumentMap (internalGodelEval w a) (internalGodelEval w b)) ‘ 1)) =
        (fun w : V ↦ internalGodelEval w (internalGodelBinary o a b)) := by
      funext w
      rw [internalSetBinaryArgumentMap_zero, internalSetBinaryArgumentMap_one,
        internalGodelEval_binary]
    rw [hEq] at h
    exact h
  · intro k o a ho ha ih X n t p hX ht hp
    rw [internalGodelBodyCompile_unary X o a n t p
      (internalGodelBodyCompileState_mem_of_typed ha.arity_mem_omega hX ht hp)]
    have h := internalGodelSuppliedBodies_unaryComposition_eliminates_at
      (k := k) (X := X)
      (F := fun w ↦ internalGodelUnaryValue o (w ‘ 0))
      (G := fun w ↦ internalGodelEval w a)
      (BF := internalGodelSuppliedUnaryBody o)
      (B := fun X n t p ↦ internalGodelBodyCompile X a n t p)
      (internalGodelSuppliedUnaryBody_deterministic ho)
      (fun M w _hM hC hw ↦ ha.eval_mem_closedSet hC w
        (fun i hi ↦ range_subset_of_mem_function hw _ (value_mem_range hw hi)))
      (fun {_n _t _p} ht hp ↦ ih X _n _t _p hX ht hp) ht hp
    have hEq : (fun w : V ↦ internalGodelUnaryValue o
        ((quoteNativeTuple ![internalGodelEval w a]) ‘ 0)) =
        (fun w : V ↦ internalGodelEval w (internalGodelUnary o a)) := by
      funext w
      have h0 : (quoteNativeTuple ![internalGodelEval w a]) ‘ (0 : V) = internalGodelEval w a :=
        quoteNativeTuple_value ![internalGodelEval w a] 0
      rw [h0, internalGodelEval_unary]
    rw [hEq] at h
    exact h

theorem internalGodelBodyCompile_eliminates {k c X n t p : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination (fun w ↦ internalGodelEval w c)
      X n t p (internalGodelBodyCompile X c n t p) :=
  internalGodelBodyCompile_correct hc X n t p hX ht hp

theorem internalGodelBodyCompile_bounded {k c X n t p : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelBodyCompile X c n t p) :=
  (internalGodelBodyCompile_eliminates hc hX ht hp).1

theorem internalGodelBodyCompile_mem_cumulativeHierarchy_omega {k c X n t p : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelBodyCompile X c n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalGodelBodyCompile_bounded hc hX ht hp).formula.mem_cumulativeHierarchy_omega_of_free_codes
    (fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx)

theorem internalGodelBodyCompile_eval {k c X n t p M ε v : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelBodyCompile X c n t p) ↔
      InternalSetEval M X ε
        (assignmentPrepend M n (internalGodelEval (internalSetSubstitutionValues M ε v t) c) v) p :=
  (internalGodelBodyCompile_eliminates hc hX ht hp).2 M ε v hM hC hε hv

private theorem compiledEquality_inputTerms_definable :
    ℒₛₑₜ-function₁[V] (internalGodelParameterInputTerms (V := V)) := by
  unfold internalGodelParameterInputTerms internalSetTermCons
  exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
    (Language.DefinableFunction₂.comp (F := internalSetTerms) (.const ({0} : V)) (.projection 0))
    (.projection 0) (.const (internalSetFvar (0 : V)))
    (Language.DefinableFunction₁.comp (F := internalSetBoundIdentity) (.projection 0))

/-- Named full-output equality. The intermediate prefix is [d,c,tail],
so the final literal equality atom reads [1, 0]. There is no dummy input. -/
noncomputable def internalGodelEqualityCompile (n c d : V) : V :=
  internalGodelBodyCompile ({0} : V) c n (internalGodelParameterInputTerms n)
    (internalGodelBodyCompile ({0} : V) d (succ n)
      (internalSetNativeMapLift ({0} : V) n 1 (internalGodelParameterInputTerms n))
      (internalSetRel 0 (internalSetBvar 1) (internalSetBvar 0)))

instance internalGodelEqualityCompile.definable :
    ℒₛₑₜ-function₃[V] internalGodelEqualityCompile := by
  let := compiledEquality_inputTerms_definable (V := V)
  let := internalSetNativeMapLift_function_definable (V := V) 1
  unfold internalGodelEqualityCompile
  exact Language.DefinableFunction₅.comp (F := internalGodelBodyCompile)
    (.const ({0} : V)) (.projection 1) (.projection 0)
    (Language.DefinableFunction₁.comp (F := internalGodelParameterInputTerms) (.projection 0))
    (Language.DefinableFunction₅.comp (F := internalGodelBodyCompile)
      (.const ({0} : V)) (.projection 2)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 0))
      (Language.DefinableFunction₃.comp (F := fun X n t ↦ internalSetNativeMapLift X n 1 t)
        (.const ({0} : V)) (.projection 0)
        (Language.DefinableFunction₁.comp (F := internalGodelParameterInputTerms) (.projection 0)))
      (.const (internalSetRel 0 (internalSetBvar 1) (internalSetBvar 0))))

theorem internalGodelEqualityCompile_isEqualityFormula {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    IsInternalGodelEqualityFormula n c d (internalGodelEqualityCompile n c d) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive _ hc.arity_mem_omega _ (mem_succ_self n)
  have hX : ({0} : V) ∈ cumulativeHierarchy (ω : V) := by
    rw [← one_def]
    exact mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1)
  have h0 : IsInternalSetTerm ({0} : V) (internalSetNativeContext 2 n) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2, internalSetNativeContext_prefixIndex hn (0 : Fin 2)⟩
  have h1 : IsInternalSetTerm ({0} : V) (internalSetNativeContext 2 n) (internalSetBvar (1 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2, internalSetNativeContext_prefixIndex hn (1 : Fin 2)⟩
  have hr : (0 : V) ∈ (2 : V) := by simp
  have hp : IsInternalBoundedFormula ({0} : V) (internalSetNativeContext 2 n)
      (internalSetRel 0 (internalSetBvar 1) (internalSetBvar 0)) := .rel hr h1 h0
  have ht := internalGodelParameterInputTerms_mem_function hn
  have htL := internalSetNativeMapLift_mem_function ht 1
  have hD := internalGodelBodyCompile_eliminates hd hX htL hp
  have hC := internalGodelBodyCompile_eliminates hc hX ht hD.1
  refine ⟨hC.1, ?_⟩
  intro M η v hM hClosed hη hv
  let w := internalSetSubstitutionValues M η v (internalGodelParameterInputTerms n)
  let a := internalGodelEval w c
  let b := internalGodelEval w d
  have hw : w ∈ M ^ succ n := internalSetSubstitutionValues_mem_function ht hη hv
  have ha : a ∈ M := hc.eval_mem_closedSet hClosed w
    (fun i hi ↦ range_subset_of_mem_function hw _ (value_mem_range hw hi))
  have hb : b ∈ M := hd.eval_mem_closedSet hClosed w
    (fun i hi ↦ range_subset_of_mem_function hw _ (value_mem_range hw hi))
  have heC := hC.2 M η v hM hClosed hη hv
  have heD := hD.2 M η (assignmentPrepend M n a v) hM hClosed hη (hv.prepend ha)
  have hShift : internalSetSubstitutionValues M η (assignmentPrepend M n a v)
      (internalSetNativeMapLift ({0} : V) n 1 (internalGodelParameterInputTerms n)) = w :=
    internalSetSubstitutionValues_shiftMap ht hη hv ha
  rw [hShift] at heD
  have hAtom : InternalSetEval M ({0} : V) η
      (assignmentPrepend M (succ n) b (assignmentPrepend M n a v))
      (internalSetRel 0 (internalSetBvar 1) (internalSetBvar 0)) ↔ a = b := by
    rw [internalSetEval_rel ((hv.prepend ha).prepend hb) hr h1 h0,
      internalSetAtomicTruth_eq, internalSetTermValue_bvar, internalSetTermValue_bvar]
    have hi : (0 : V) ∈ succ n := by
      let := IsOrdinal.nat hn
      simpa only [zero_def] using
        (IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩ : (∅ : V) ∈ succ n)
    have hOne := assignmentPrepend_succ (hv.prepend ha) hb hi
    change (assignmentPrepend M (succ n) b (assignmentPrepend M n a v)) ‘ (1 : V) =
      (assignmentPrepend M n a v) ‘ (0 : V) at hOne
    rw [hOne, assignmentPrepend_zero hv ha, assignmentPrepend_zero (hv.prepend ha) hb]
  exact heC.trans (heD.trans hAtom)

/-- Deterministic carrier elimination AFTER full output comparison.
No expression output is assumed to lie in the original carrier. -/
noncomputable def internalGodelSetEqualityCompile (n c d : V) : V :=
  internalSetCarrierTranslation 0 (internalGodelEqualityCompile n c d)

instance internalGodelSetEqualityCompile.definable :
    ℒₛₑₜ-function₃[V] internalGodelSetEqualityCompile := by
  unfold internalGodelSetEqualityCompile
  exact Language.DefinableFunction₂.comp (F := internalSetCarrierTranslation) (.const 0)
    (Language.DefinableFunction₃.comp (F := internalGodelEqualityCompile)
      (.projection 0) (.projection 1) (.projection 2))

theorem internalGodelSetEqualityCompile_formula {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    IsInternalSetFormula (∅ : V) n (internalGodelSetEqualityCompile n c d) := by
  have hp := (internalGodelEqualityCompile_isEqualityFormula hc hd).1
  have hNames : (insert (0 : V) (∅ : V)) = ({0} : V) := by ext i; simp
  exact (hNames.symm ▸ hp : IsInternalBoundedFormula (insert (0 : V) ∅) n _).carrierTranslation.1

theorem internalGodelSetEqualityCompile_eval {n c d A v : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d)
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) :
    InternalSetEval A ∅ ∅ v (internalGodelSetEqualityCompile n c d) ↔
      internalGodelEval (internalGodelInputAssignment A n v) c =
        internalGodelEval (internalGodelInputAssignment A n v) d := by
  have hp := internalGodelEqualityCompile_isEqualityFormula hc hd
  have hNames : (insert (0 : V) (∅ : V)) = ({0} : V) := by ext i; simp
  have hp' : IsInternalBoundedFormula (insert (0 : V) (∅ : V)) n
      (internalGodelEqualityCompile n c d) := hNames.symm ▸ hp.1
  obtain ⟨M, hSeed, hM, hClosed⟩ := exists_transitive_godel_closed_hull ({A} : V)
  have hAMem : A ∈ M := hSeed A (mem_singleton_iff.mpr rfl)
  have hAM : A ⊆ M := hM.transitive A hAMem
  let η := quoteNativeTuple ![A]
  have hη : η ∈ M ^ ({0} : V) := by
    rw [← one_def]
    exact quoteNativeTuple_mem_function ![A] (Fin.cases hAMem (fun i ↦ Fin.elim0 i))
  have hCarrier : η ‘ (0 : V) = A := quoteNativeTuple_value ![A] 0
  have hFree : (∅ : V) ∈ A ^ (∅ : V) := (IsInternalAssignment.empty A).2
  have hElim := hp'.carrierTranslation.2 A M ∅ η v hA hAM hv hFree hCarrier
    (fun i hi ↦ False.elim (not_mem_empty hi))
  rw [hNames] at hElim
  have hSem := hp.2 M η v hM hClosed hη (hv.mono_carrier hAM)
  rw [internalGodelParameterInputTerms_values hv hAM hη hCarrier] at hSem
  exact hElim.symm.trans hSem

theorem internalGodelSetEqualityCompile_mem_cumulativeHierarchy_omega {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    internalGodelSetEqualityCompile n c d ∈ cumulativeHierarchy (ω : V) :=
  (internalGodelSetEqualityCompile_formula hc hd).mem_cumulativeHierarchy_omega_of_free_codes
    (empty_subset _)

theorem internalGodelSetEqualityCompile_in_satisfaction {n c d A v : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d)
    (hA : IsTransitive A) (hv : IsInternalAssignment A n v) :
    (⟨internalGodelSetEqualityCompile n c d, v⟩ₖ : V) ∈ nativeClosedAssignmentSatisfaction A ↔
      internalGodelEval (internalGodelInputAssignment A n v) c =
        internalGodelEval (internalGodelInputAssignment A n v) d :=
  kpair_mem_nativeClosedAssignmentSatisfaction_iff.trans
    (internalGodelSetEqualityCompile_eval hc hd hA hv)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelExpressionHistoryBounded -/

namespace FFL.FirstOrder.SetTheory
section

/-- A literal graph of a call record. Arguments are r,c,n,t,p,y,C:
the record, expression, context, argument map, continuation, result, and
a support for the intermediate pairs. -/
def boundedInternalGodelCallGraph : Semisentence ℒₛₑₜ 7 :=
  boundedWitnessBlock 3 #6
    (boundedKPairGraph #0 #6 #7 ⋏
      (boundedKPairGraph #1 #5 #0 ⋏
        (boundedKPairGraph #2 #1 #8 ⋏ boundedKPairGraph #3 #4 #2)))

theorem boundedInternalGodelCallGraph_membershipBounded :
    IsMembershipBounded boundedInternalGodelCallGraph :=
  boundedWitnessBlock_membershipBounded _
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (boundedKPairGraph_membershipBounded _ _ _)
        (.and (boundedKPairGraph_membershipBounded _ _ _)
          (boundedKPairGraph_membershipBounded _ _ _))))

/-- Actual call membership, with H in place of the record coordinate. -/
def boundedInternalGodelCallIn : Semisentence ℒₛₑₜ 7 :=
  membershipBex #0 (boundedInternalGodelCallGraph.subst ![#0, #2, #3, #4, #5, #6, #7])

theorem boundedInternalGodelCallIn_membershipBounded :
    IsMembershipBounded boundedInternalGodelCallIn :=
  .bex _ (boundedInternalGodelCallGraph_membershipBounded.subst _)

/-- All rows of H must decode and pass the supplied local matrix.
Outer arguments X, H, C; the local matrix uses X, H, c, n, t, p, y, C. -/
def boundedInternalGodelHistoryRows (φ : Semisentence ℒₛₑₜ 8) : Semisentence ℒₛₑₜ 3 :=
  membershipBall #1 (boundedWitnessBlock 5 #3
    ((boundedInternalGodelCallGraph.subst ![#5, #0, #1, #2, #3, #4, #8]) ⋏
      φ.subst ![#6, #7, #0, #1, #2, #3, #4, #8]))

theorem boundedInternalGodelHistoryRows_membershipBounded {φ : Semisentence ℒₛₑₜ 8}
    (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalGodelHistoryRows φ) :=
  .ball _ (boundedWitnessBlock_membershipBounded _
    (.and (boundedInternalGodelCallGraph_membershipBounded.subst _) (hφ.subst _)))

/-- A whole-history matrix with a requested actual row and a separate
HF certificate for H. Arguments X, c, n, t, p, y, H, C, d, A, B, f. -/
def boundedInternalGodelHistoryCore (φ : Semisentence ℒₛₑₜ 8) : Semisentence ℒₛₑₜ 12 :=
  boundedHFDecodeWitness.subst ![#6, #8, #9, #10, #11] ⋏
    ((boundedInternalGodelHistoryRows φ).subst ![#0, #6, #7] ⋏
      boundedInternalGodelCallIn.subst ![#6, #1, #2, #3, #4, #5, #7])

theorem boundedInternalGodelHistoryCore_membershipBounded {φ : Semisentence ℒₛₑₜ 8}
    (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalGodelHistoryCore φ) :=
  .and (boundedHFDecodeWitness_membershipBounded.subst _)
    (.and ((boundedInternalGodelHistoryRows_membershipBounded hφ).subst _)
      (boundedInternalGodelCallIn_membershipBounded.subst _))

/-- All six checking objects are in the single witness W. Arguments
X, c, n, t, p, y, W. The full reference table is not one of the objects. -/
def boundedInternalGodelHistoryWitness (φ : Semisentence ℒₛₑₜ 8) : Semisentence ℒₛₑₜ 7 :=
  boundedWitnessBlock 6 #6
    ((boundedInternalGodelHistoryCore φ).subst ![#6, #7, #8, #9, #10, #11, #0, #1, #2, #3, #4, #5])

theorem boundedInternalGodelHistoryWitness_membershipBounded {φ : Semisentence ℒₛₑₜ 8}
    (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalGodelHistoryWitness φ) :=
  boundedWitnessBlock_membershipBounded _ ((boundedInternalGodelHistoryCore_membershipBounded
    hφ).subst _)

def internalGodelHistoryVerifier (φ : Semisentence ℒₛₑₜ 8) : Semisentence ℒₛₑₜ 6 :=
  ∃¹ (boundedInternalGodelHistoryWitness φ).subst ![#1, #2, #3, #4, #5, #6, #0]

theorem internalGodelHistoryVerifier_sigmaOne {φ : Semisentence ℒₛₑₜ 8}
    (hφ : IsMembershipBounded φ) : IsLevyFormula 𝚺 1 (internalGodelHistoryVerifier φ) :=
  (IsLevyFormula.of_bounded 𝚷 ((boundedInternalGodelHistoryWitness_membershipBounded hφ).subst
    _)).sigma

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] in
private theorem call_val_terms_cons {ξ : Type*} {n j : ℕ} (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiterm.val e ε ∘ (t :> v) = (t.val e ε :> Semiterm.val e ε ∘ v) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] in
private theorem call_val_terms_empty {ξ : Type*} {n : ℕ} (e : Fin n → V) (ε : ξ → V) :
    Semiterm.val e ε ∘ (![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) = ![] :=
  Subsingleton.elim _ _

/-- The support guard contains only the three intermediate pairs. -/
theorem eval_boundedInternalGodelCallGraph_iff (e : Fin 7 → V) :
    V ⊧/e boundedInternalGodelCallGraph ↔
      ⟨e 3, e 4⟩ₖ ∈ e 6 ∧
      ⟨e 2, ⟨e 3, e 4⟩ₖ⟩ₖ ∈ e 6 ∧
      ⟨⟨e 2, ⟨e 3, e 4⟩ₖ⟩ₖ, e 5⟩ₖ ∈ e 6 ∧
      e 0 = ⟨e 1, ⟨⟨e 2, ⟨e 3, e 4⟩ₖ⟩ₖ, e 5⟩ₖ⟩ₖ := by
  unfold boundedInternalGodelCallGraph
  rw [eval_boundedWitnessBlock]
  constructor
  · rintro ⟨w, hw, h⟩
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
      eval_boundedKPairGraph_iff, Semiterm.val_bvar] at h
    have hEq : w 0 = ⟨e 3, e 4⟩ₖ ∧ w 1 = ⟨e 2, w 0⟩ₖ ∧
        w 2 = ⟨w 1, e 5⟩ₖ ∧ e 0 = ⟨e 1, w 2⟩ₖ := h
    obtain ⟨h0, h1, h2, hr⟩ := hEq
    exact ⟨by simpa only [Semiterm.val_bvar, h0] using hw 0,
      by simpa only [Semiterm.val_bvar, h1, h0] using hw 1,
      by simpa only [Semiterm.val_bvar, h2, h1, h0] using hw 2,
      by simpa only [h2, h1, h0] using hr⟩
  · rintro ⟨ha, hb, hc, hr⟩
    refine ⟨![⟨e 3, e 4⟩ₖ, ⟨e 2, ⟨e 3, e 4⟩ₖ⟩ₖ, ⟨⟨e 2, ⟨e 3, e 4⟩ₖ⟩ₖ, e 5⟩ₖ],
      Fin.cases ha (Fin.cases hb (Fin.cases hc (fun i ↦ Fin.elim0 i))), ?_⟩
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
      eval_boundedKPairGraph_iff, Semiterm.val_bvar]
    exact ⟨rfl, rfl, rfl, hr⟩

theorem eval_boundedInternalGodelCallIn_iff (e : Fin 7 → V) :
    V ⊧/e boundedInternalGodelCallIn ↔
      ⟨e 3, e 4⟩ₖ ∈ e 6 ∧
      ⟨e 2, ⟨e 3, e 4⟩ₖ⟩ₖ ∈ e 6 ∧
      ⟨⟨e 2, ⟨e 3, e 4⟩ₖ⟩ₖ, e 5⟩ₖ ∈ e 6 ∧
      ⟨e 1, ⟨⟨e 2, ⟨e 3, e 4⟩ₖ⟩ₖ, e 5⟩ₖ⟩ₖ ∈ e 0 := by
  simp only [boundedInternalGodelCallIn, eval_membershipBex, Semiformula.eval_substs,
    call_val_terms_cons, call_val_terms_empty, Semiterm.val_bvar, Matrix.cons_val,
    eval_boundedInternalGodelCallGraph_iff]
  constructor
  · rintro ⟨r, hr, ha, hb, hc, rfl⟩
    exact ⟨ha, hb, hc, hr⟩
  · rintro ⟨ha, hb, hc, hr⟩
    exact ⟨_, hr, ha, hb, hc, rfl⟩

omit [Nonempty V] in
theorem eval_boundedInternalGodelHistoryRows_iff (φ : Semisentence ℒₛₑₜ 8) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalGodelHistoryRows φ) ↔
      ∀ r ∈ e 1, ∃ c ∈ e 2, ∃ n ∈ e 2, ∃ t ∈ e 2, ∃ p ∈ e 2, ∃ y ∈ e 2,
        (V ⊧/![r, c, n, t, p, y, e 2] boundedInternalGodelCallGraph) ∧
        (V ⊧/![e 0, e 1, c, n, t, p, y, e 2] φ) := by
  simp only [boundedInternalGodelHistoryRows, eval_membershipBall, Semiterm.val_bvar]
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro _
  rw [eval_boundedWitnessBlock]
  have hApp (w : Fin 5 → V) :
      Semiterm.val (Matrix.appendr w (r :> e)) Empty.elim ∘
        (![#5, #0, #1, #2, #3, #4, #8] : Fin 7 → Semiterm ℒₛₑₜ Empty 9) =
        ![r, w 0, w 1, w 2, w 3, w 4, e 2] ∧
      Semiterm.val (Matrix.appendr w (r :> e)) Empty.elim ∘
        (![#6, #7, #0, #1, #2, #3, #4, #8] : Fin 8 → Semiterm ℒₛₑₜ Empty 9) =
        ![e 0, e 1, w 0, w 1, w 2, w 3, w 4, e 2] :=
    ⟨by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl⟩
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w 0, hw 0, w 1, hw 1, w 2, hw 2, w 3, hw 3, w 4, hw 4, ?_⟩
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
      Semiformula.eval_substs, (hApp w).1, (hApp w).2] at h
    exact h
  · rintro ⟨c, hc, n, hn, t, ht, p, hp, y, hy, h⟩
    refine ⟨![c, n, t, p, y], Fin.cases hc (Fin.cases hn (Fin.cases ht (Fin.cases hp
      (Fin.cases hy (fun i ↦ Fin.elim0 i))))), ?_⟩
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
      Semiformula.eval_substs, (hApp ![c, n, t, p, y]).1, (hApp ![c, n, t, p, y]).2]
    exact h

omit [Nonempty V] in
theorem eval_boundedInternalGodelHistoryCore_iff (φ : Semisentence ℒₛₑₜ 8) (e : Fin 12 → V) :
    V ⊧/e (boundedInternalGodelHistoryCore φ) ↔
      (V ⊧/![e 6, e 8, e 9, e 10, e 11] boundedHFDecodeWitness) ∧
      (V ⊧/![e 0, e 6, e 7] (boundedInternalGodelHistoryRows φ)) ∧
      (V ⊧/![e 6, e 1, e 2, e 3, e 4, e 5, e 7] boundedInternalGodelCallIn) := by
  simp only [boundedInternalGodelHistoryCore, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, Semiformula.eval_substs, call_val_terms_cons,
    call_val_terms_empty, Semiterm.val_bvar]

omit [Nonempty V] in
theorem eval_boundedInternalGodelHistoryWitness_iff (φ : Semisentence ℒₛₑₜ 8) (e : Fin 7 → V) :
    V ⊧/e (boundedInternalGodelHistoryWitness φ) ↔
      ∃ w : Fin 6 → V, (∀ i, w i ∈ e 6) ∧
      V ⊧/![e 0, e 1, e 2, e 3, e 4, e 5, w 0, w 1, w 2, w 3, w 4, w 5]
        (boundedInternalGodelHistoryCore φ) := by
  simp only [boundedInternalGodelHistoryWitness, eval_boundedWitnessBlock, Semiterm.val_bvar]
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  rw [Semiformula.eval_substs]
  have hEnv : Semiterm.val (Matrix.appendr w e) Empty.elim ∘
      (![#6, #7, #8, #9, #10, #11, #0, #1, #2, #3, #4, #5] : Fin 12 → Semiterm ℒₛₑₜ Empty 13) =
      ![e 0, e 1, e 2, e 3, e 4, e 5, w 0, w 1, w 2, w 3, w 4, w 5] := by
    funext i; fin_cases i <;> rfl
  rw [hEnv]

omit [Nonempty V] in
/-- Unrestricted quantification occurs only at the single outer witness.
The rest of the verifier transfers over transitive sets. -/
theorem evalInSet_internalGodelHistoryVerifier_iff
    {φ : Semisentence ℒₛₑₜ 8} (hφ : IsMembershipBounded φ)
    {M : V} (hM : IsTransitive M) (e : Fin 6 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalGodelHistoryVerifier φ) ↔
      ∃ W ∈ M, V ⊧/![e 0, e 1, e 2, e 3, e 4, e 5, W] (boundedInternalGodelHistoryWitness φ) := by
  simp only [internalGodelHistoryVerifier, evalInSet_exs_iff]
  apply exists_congr
  intro W
  apply and_congr_right
  intro hW
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hBounded := (boundedInternalGodelHistoryWitness_membershipBounded hφ).subst
    (![#1, #2, #3, #4, #5, #6, #0] : Fin 7 → Semiterm ℒₛₑₜ Empty 7)
  rw [hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i),
    Semiformula.eval_substs]
  have hVec : Semiterm.val (W :> e) Empty.elim ∘
      (![#1, #2, #3, #4, #5, #6, #0] : Fin 7 → Semiterm ℒₛₑₜ Empty 7) =
      ![e 0, e 1, e 2, e 3, e 4, e 5, W] := by
    funext i; fin_cases i <;> rfl
  rw [hVec]


/-- An accepted history supplies actual HF rows, regardless of whether
the outside witness or the local support were assumed HF. -/
theorem boundedInternalGodelHistoryWitness_unpack (φ : Semisentence ℒₛₑₜ 8)
    {X c n t p y W : V}
    (h : V ⊧/![X, c, n, t, p, y, W] (boundedInternalGodelHistoryWitness φ)) :
    ∃ H ∈ cumulativeHierarchy (ω : V), ∃ C,
      (⟨c, ⟨internalGodelBodyCompileState n t p, y⟩ₖ⟩ₖ : V) ∈ H ∧
      ∀ r ∈ H, ∃ a m u q z, r = (⟨a, ⟨internalGodelBodyCompileState m u q, z⟩ₖ⟩ₖ : V) ∧
        V ⊧/![X, H, a, m, u, q, z, C] φ := by
  obtain ⟨w, _hw, hCore⟩ := (eval_boundedInternalGodelHistoryWitness_iff φ _).mp h
  obtain ⟨hDecode, hRows, hRoot⟩ := (eval_boundedInternalGodelHistoryCore_iff φ _).mp hCore
  refine ⟨w 0, boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega hDecode, w 1, ?_, ?_⟩
  · exact ((eval_boundedInternalGodelCallIn_iff _).mp hRoot).2.2.2
  · intro r hr
    obtain ⟨a, _ha, m, _hm, u, _hu, q, _hq, z, _hz, hRecord, hLocal⟩ :=
      (eval_boundedInternalGodelHistoryRows_iff φ _).mp hRows r hr
    exact ⟨a, m, u, q, z, ((eval_boundedInternalGodelCallGraph_iff _).mp hRecord).2.2.2, hLocal⟩

/-- It suffices to pack a literal local check of each row and a root
lookup with their shared HF support; no functionhood is required of H. -/
theorem exists_hf_boundedInternalGodelHistoryWitness (φ : Semisentence ℒₛₑₜ 8)
    {X c n t p y H C : V}
    (hH : H ∈ cumulativeHierarchy (ω : V)) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hRows : V ⊧/![X, H, C] (boundedInternalGodelHistoryRows φ))
    (hRoot : V ⊧/![H, c, n, t, p, y, C] boundedInternalGodelCallIn) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X, c, n, t, p, y, W] (boundedInternalGodelHistoryWitness φ) := by
  obtain ⟨d, hd, A, hA, B, hB, f, hf, hDecode⟩ := exists_hf_boundedHFMembershipWitness hH
  let w : Fin 6 → V := ![H, C, d, A, B, f]
  let W := quoteInternalFiniteSet w Finset.univ
  have hw : ∀ i, w i ∈ cumulativeHierarchy (ω : V) :=
    Fin.cases hH (Fin.cases hC (Fin.cases hd (Fin.cases hA (Fin.cases hB
      (Fin.cases hf (fun i ↦ Fin.elim0 i))))))
  refine ⟨W, (quoteInternalFiniteSet_isFinite w Finset.univ).mem_cumulativeHierarchy_omega ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact hw i
  · apply (eval_boundedInternalGodelHistoryWitness_iff φ _).mpr
    refine ⟨w, fun i ↦ mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩
    exact (eval_boundedInternalGodelHistoryCore_iff φ _).mpr ⟨hDecode, hRows, hRoot⟩

end
end FFL.FirstOrder.SetTheory
