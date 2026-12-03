module

public import Foundation.FirstOrder.SetTheory.Constructible.AtomicConsumers
public import Foundation.FirstOrder.SetTheory.Constructible.GuardedElimination
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSubstSteps
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Mathlib.Tactic.FinCases

/-!
# Guarded Production and History Certificates

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetGuardedProductionCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- An actual guarded step, with native state iteration and the current
step checked by literal bounded matrices. Arguments are y, q, p, H, d, C.
The hole is extracted through a member of the seed rather than through C:
an HF witness container therefore does not impose HF on the hole marker.
The seed is required to be a pair, but no grammar assumption is made by
this syntax. In particular accepted malformed sources still have exact
raw output. -/
def boundedInternalSetGuardedEliminationStepWitness
    (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #1 (membershipBex #0
    (membershipBex #7 (membershipBex #8 (membershipBex #9 (membershipBex #10
      (boundedKPairGraph #7 #4 #3 ⋏
        (boundedPi1Graph #2 #3 ⋏
          (boundedInternalSetGuardedStateWitness.subst ![#1, #0, #7, #10, #11] ⋏
            (boundedInternalSetGuardedEliminationCurrentStepWitness φ).subst
              ![#6, #4, #2, #1, #0, #8, #9, #10, #11]))))))))

theorem boundedInternalSetGuardedEliminationStepWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetGuardedEliminationStepWitness φ) :=
  .bex #1 (.bex #0 (.bex #7 (.bex #8 (.bex #9 (.bex #10
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (boundedPi1Graph_membershipBounded _ _)
        (.and (boundedInternalSetGuardedStateWitness_membershipBounded.subst _)
          ((boundedInternalSetGuardedEliminationCurrentStepWitness_membershipBounded hφ).subst
            _)))))))))

/-- One unrestricted support witness; the checking matrix itself is
membership-bounded. This certifies one actual step, not an entire sparse
recursion graph. -/
def internalSetGuardedEliminationStepVerifier
    (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 5 :=
  ∃¹ (boundedInternalSetGuardedEliminationStepWitness φ).subst ![#1, #2, #3, #4, #5, #0]

theorem internalSetGuardedEliminationStepVerifier_sigmaOne
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsLevyFormula 𝚺 1 (internalSetGuardedEliminationStepVerifier φ) :=
  (IsLevyFormula.of_bounded 𝚷
    ((boundedInternalSetGuardedEliminationStepWitness_membershipBounded hφ).subst _)).sigma

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetGuardedEliminationStepWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetGuardedEliminationStepWitness φ) ↔
      ∃ a ∈ e 1, ∃ s ∈ a, ∃ tail ∈ e 5, ∃ X ∈ e 5, ∃ N ∈ e 5, ∃ b ∈ e 5,
        e 1 = ⟨s, tail⟩ₖ ∧ X = kpair.π₁ tail ∧
          (V ⊧/![N, b, e 1, e 4, e 5] boundedInternalSetGuardedStateWitness) ∧
            V ⊧/![e 0, s, X, N, b, e 2, e 3, e 4, e 5]
              (boundedInternalSetGuardedEliminationCurrentStepWitness φ) := by
  have hState (ρ : Fin 12 → V) :
      V ⊧/ρ (boundedInternalSetGuardedStateWitness.subst ![#1, #0, #7, #10, #11]) ↔
        V ⊧/![ρ 1, ρ 0, ρ 7, ρ 10, ρ 11] boundedInternalSetGuardedStateWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#1, #0, #7, #10, #11] : Fin 5 → Semiterm ℒₛₑₜ Empty 12) =
        ![ρ 1, ρ 0, ρ 7, ρ 10, ρ 11] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hStep (ρ : Fin 12 → V) :
      V ⊧/ρ ((boundedInternalSetGuardedEliminationCurrentStepWitness φ).subst
        ![#6, #4, #2, #1, #0, #8, #9, #10, #11]) ↔
          V ⊧/![ρ 6, ρ 4, ρ 2, ρ 1, ρ 0, ρ 8, ρ 9, ρ 10, ρ 11]
            (boundedInternalSetGuardedEliminationCurrentStepWitness φ) := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#6, #4, #2, #1, #0, #8, #9, #10, #11] : Fin 9 → Semiterm ℒₛₑₜ Empty 12) =
          ![ρ 6, ρ 4, ρ 2, ρ 1, ρ 0, ρ 8, ρ 9, ρ 10, ρ 11] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetGuardedEliminationStepWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar, Matrix.cons_val, eval_boundedKPairGraph_iff,
    eval_boundedPi1Graph_iff, hState, hStep]

attribute [local irreducible] boundedInternalSetGuardedEliminationStepWitness

variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

/-- Exact raw soundness does not assume source grammar, a functional
history, a semantic enumerator, or HF on the seed or any input. -/
theorem boundedInternalSetGuardedEliminationStepWitness_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {y q p H d C : V}
    (h : V ⊧/![y, q, p, H, d, C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    d ∈ (ω : V) ∧ y = internalSetGuardedEliminationStepAt E q p H d := by
  have hData := (eval_boundedInternalSetGuardedEliminationStepWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨a, _ha, s, _hs, tail, _hTail, X, _hX, N, _hN, b, _hb, hq, hXEq, hState, hStep⟩ := hData
  have hStateEq := boundedInternalSetGuardedStateWitness_sound hState
  have hValue := boundedInternalSetGuardedEliminationCurrentStepWitness_sound hP hStep
  refine ⟨hStateEq.1, ?_⟩
  rw [hValue, hStateEq.2.1, hStateEq.2.2, hXEq]
  have hsEq : kpair.π₁ q = s := by simp only [hq, kpair.π₁_kpair]
  have htEq : kpair.π₂ q = tail := by simp only [hq, kpair.π₂_kpair]
  rw [← hsEq, ← htEq]
  exact internalSetGuardedEliminationCurrentStep_eq_stepAt E q p H d

theorem boundedInternalSetGuardedEliminationStepWitness_mono_support
    (hP : IsInternalSetEnumeratorProduction k E φ) {y q p H d C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, q, p, H, d, C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    V ⊧/![y, q, p, H, d, D] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  have hData := (eval_boundedInternalSetGuardedEliminationStepWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨a, ha, s, hs, tail, hTail, X, hX, N, hN, b, hb, hq, hXEq, hState, hStep⟩ := hData
  apply (eval_boundedInternalSetGuardedEliminationStepWitness_iff φ ![y, q, p, H, d, D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨a, ha, s, hs, tail, hCD _ hTail, X, hCD _ hX, N, hCD _ hN, b, hCD _ hb, hq, hXEq,
    boundedInternalSetGuardedStateWitness_mono_support hCD hState,
    boundedInternalSetGuardedEliminationCurrentStepWitness_mono_support hP hCD hStep⟩

/-- Agreement is needed only at the actual recursive reads. A binder's
read is its body (three second projections), at the successor depth; the
guard is not treated as a recursively compiled source. This is a bridge
for a supplied sparse history, not a claim that this one-step matrix
checks all of that history's rows. -/
theorem boundedInternalSetGuardedEliminationStepWitness_eq_packedAt
    [ℒₛₑₜ-function₄[V] E] (hP : IsInternalSetEnumeratorProduction k E φ)
    {y q p H d C : V}
    (h : V ⊧/![y, q, p, H, d, C] (boundedInternalSetGuardedEliminationStepWitness φ))
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hAgree : ∀ a l, internalSetGuardedEliminationRead a l p d →
      (H ‘ a) ‘ l = internalSetGuardedEliminationPackedAt E q l a) :
    y = internalSetGuardedEliminationPackedAt E q d p := by
  obtain ⟨hd, hy⟩ := boundedInternalSetGuardedEliminationStepWitness_sound hP h
  exact hy.trans (internalSetGuardedEliminationPackedAt_eq_of_read_agreement E hp hd hAgree).symm

private theorem p0_guarded_production_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

/-- Actual packed-seed completeness retains sourceHF and the ordinary
data-tailHF bound. It does not require HF of the seed or its hole marker,
does not assume an externally standard finite arity, and does not collect
the complete omega-indexed table. The actual current mapHF is obtained
from the native state certificate. Recursive values and the binder body's
grammar are explicit premises rather than inferred from outputHF. -/
theorem internalSetGuardedEliminationStep_complete_of_reads
    (hP : IsInternalSetEnumeratorProduction k E φ) {s X n t q p H d : V}
    (hSeed : q = internalSetGuardedEliminationSeed s X n t)
    (hTail : kpair.π₂ q ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X) (internalSetGuardedEliminationContextAt q d) p)
    (hpHF : p ∈ cumulativeHierarchy (ω : V))
    (hb : internalSetGuardedEliminationTermsAt q d ∈
      internalSetTerms X (internalSetGuardedEliminationContextAt q d) ^ k)
    (hReadHF : ∀ a l, internalSetGuardedEliminationRead a l p d →
      (H ‘ a) ‘ l ∈ cumulativeHierarchy (ω : V))
    (hBody : (kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) →
      IsInternalSetFormula X (succ (internalSetGuardedEliminationContextAt q d))
        ((H ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d))) :
    internalSetGuardedEliminationStepAt E q p H d ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetGuardedEliminationStepAt E q p H d, q, p, H, d, C]
          (boundedInternalSetGuardedEliminationStepWitness φ) := by
  let N := internalSetGuardedEliminationContextAt q d
  let b := internalSetGuardedEliminationTermsAt q d
  obtain ⟨hN, hbHF, CS, hCS, hState⟩ := internalSetGuardedState_complete hTail hd
  have hsEq : kpair.π₁ q = s := by
    simp only [hSeed, internalSetGuardedEliminationSeed, kpair.π₁_kpair]
  have hXEq : kpair.π₁ (kpair.π₂ q) = X := by
    simp only [hSeed, internalSetGuardedEliminationSeed, kpair.π₁_kpair, kpair.π₂_kpair]
  have hX : X ∈ cumulativeHierarchy (ω : V) :=
    hXEq ▸ IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hTail
  have hEq : internalSetGuardedEliminationCurrentStep E s X N b p H d =
      internalSetGuardedEliminationStepAt E q p H d := by
    simpa only [hsEq, hXEq] using internalSetGuardedEliminationCurrentStep_eq_stepAt E q p H d
  obtain ⟨hOutput, CT, hCT, hStep⟩ :=
    internalSetGuardedEliminationCurrentStep_complete_of_reads hP hX hp hpHF hd hb hbHF hReadHF
      hBody
  rw [hEq] at hOutput hStep
  let values : Fin 4 → V := ![kpair.π₂ q, X, N, b]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hTail, hX, hN, hbHF, fun i ↦ Fin.elim0 i⟩
  let C := (CS ∪ CT) ∪ quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCS hCT)
      (p0_guarded_production_finite_hf values hValues)
  have hCSSub : CS ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))
  have hCTSub : CT ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have hMem (i : Fin 4) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hPair : q = ⟨s, kpair.π₂ q⟩ₖ := by
    simp only [hSeed, internalSetGuardedEliminationSeed, kpair.π₂_kpair]
  have hA : ({s} : V) ∈ q := by
    rw [hPair]
    simp [kpair]
  refine ⟨hOutput, C, hC, ?_⟩
  apply (eval_boundedInternalSetGuardedEliminationStepWitness_iff φ
    ![internalSetGuardedEliminationStepAt E q p H d, q, p, H, d, C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨{s}, hA, s, mem_singleton_iff.mpr rfl, kpair.π₂ q, hMem 0, X, hMem 1,
    N, hMem 2, b, hMem 3, hPair, hXEq.symm,
    boundedInternalSetGuardedStateWitness_mono_support hCSSub hState,
    boundedInternalSetGuardedEliminationCurrentStepWitness_mono_support hP hCTSub hStep⟩

theorem internalSetGuardedEliminationStep_eq_iff_hf_bounded_certificate
    (hP : IsInternalSetEnumeratorProduction k E φ) {s X n t q p H d : V}
    (hSeed : q = internalSetGuardedEliminationSeed s X n t)
    (hTail : kpair.π₂ q ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X) (internalSetGuardedEliminationContextAt q d) p)
    (hpHF : p ∈ cumulativeHierarchy (ω : V))
    (hb : internalSetGuardedEliminationTermsAt q d ∈
      internalSetTerms X (internalSetGuardedEliminationContextAt q d) ^ k)
    (hReadHF : ∀ a l, internalSetGuardedEliminationRead a l p d →
      (H ‘ a) ‘ l ∈ cumulativeHierarchy (ω : V))
    (hBody : (kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) →
      IsInternalSetFormula X (succ (internalSetGuardedEliminationContextAt q d))
        ((H ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d))) (y : V) :
    y = internalSetGuardedEliminationStepAt E q p H d ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, q, p, H, d, C] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  constructor
  · rintro rfl
    exact (internalSetGuardedEliminationStep_complete_of_reads hP hSeed hTail hd hp hpHF hb
      hReadHF hBody).2
  · rintro ⟨_C, _hC, h⟩
    exact (boundedInternalSetGuardedEliminationStepWitness_sound hP h).2

/-- The only transfer used is the proved absoluteness of this literal
membership-bounded matrix. No local ZF or blanket Sigma-one transfer is
assumed, and the carrier need not contain HF for soundness. -/
theorem evalInSet_internalSetGuardedEliminationStepVerifier_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {M : V} (hM : IsTransitive M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetGuardedEliminationStepVerifier φ) →
      e 4 ∈ (ω : V) ∧ e 0 = internalSetGuardedEliminationStepAt E (e 1) (e 2) (e 3) (e 4) := by
  intro h
  simp only [internalSetGuardedEliminationStepVerifier, evalInSet_exs_iff] at h
  obtain ⟨C, hC, hBody⟩ := h
  have hEnv : ∀ i, (C :> e) i ∈ M := Fin.cases hC he
  have hBounded :=
    (boundedInternalSetGuardedEliminationStepWitness_membershipBounded hP.bounded).subst
    (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mp hBody
  rw [Semiformula.eval_substs] at hActual
  have hArgs : Semiterm.val (C :> e) Empty.elim ∘
      (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6) =
      ![e 0, e 1, e 2, e 3, e 4, C] := by
    funext i
    fin_cases i <;> rfl
  rw [hArgs] at hActual
  exact boundedInternalSetGuardedEliminationStepWitness_sound hP hActual

/-- HF inclusion supplies the actual local certificate. Only that
membership-bounded matrix is transferred; the transitive carrier is not
required to model ZF or to be a particular hierarchy stage. This statement
is one-step exactness under the explicit actual packed-seed and read guards. -/
theorem evalInSet_internalSetGuardedEliminationStepVerifier_of_hf_subset
    (hP : IsInternalSetEnumeratorProduction k E φ) {M s X n t : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M)
    (hSeed : e 1 = internalSetGuardedEliminationSeed s X n t)
    (hTail : kpair.π₂ (e 1) ∈ cumulativeHierarchy (ω : V)) (hd : e 4 ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (e 1) (e 4)) (e 2))
    (hpHF : e 2 ∈ cumulativeHierarchy (ω : V))
    (hb : internalSetGuardedEliminationTermsAt (e 1) (e 4) ∈
      internalSetTerms X (internalSetGuardedEliminationContextAt (e 1) (e 4)) ^ k)
    (hReadHF : ∀ a l, internalSetGuardedEliminationRead a l (e 2) (e 4) →
      ((e 3) ‘ a) ‘ l ∈ cumulativeHierarchy (ω : V))
    (hBody : (kpair.π₁ (e 2) = (6 : V) ∨ kpair.π₁ (e 2) = (7 : V)) →
      IsInternalSetFormula X (succ (internalSetGuardedEliminationContextAt (e 1) (e 4)))
        (((e 3) ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ (e 2))))) ‘ (succ (e 4)))) :
    evalInSet M e Empty.elim (internalSetGuardedEliminationStepVerifier φ) ↔
      e 0 = internalSetGuardedEliminationStepAt E (e 1) (e 2) (e 3) (e 4) := by
  constructor
  · intro h
    exact (evalInSet_internalSetGuardedEliminationStepVerifier_sound hP hM e he h).2
  · intro hy
    obtain ⟨C, hC, hAccept⟩ :=
      (internalSetGuardedEliminationStep_eq_iff_hf_bounded_certificate hP hSeed hTail hd hp hpHF
        hb hReadHF hBody (e 0)).mp hy
    have hActual : V ⊧/(C :> e)
        ((boundedInternalSetGuardedEliminationStepWitness φ).subst ![#1, #2, #3, #4, #5, #0]) := by
      rw [Semiformula.eval_substs]
      have hArgs : Semiterm.val (C :> e) Empty.elim ∘
          (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6) =
          ![e 0, e 1, e 2, e 3, e 4, C] := by
        funext i
        fin_cases i <;> rfl
      rw [hArgs]
      exact hAccept
    simp only [internalSetGuardedEliminationStepVerifier, evalInSet_exs_iff]
    refine ⟨C, hHF _ hC, ?_⟩
    have hEnv : ∀ i, (C :> e) i ∈ M := Fin.cases (hHF _ hC) he
    exact (((boundedInternalSetGuardedEliminationStepWitness_membershipBounded hP.bounded).subst
      _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mpr hActual

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedStepConsumers -/

namespace FFL.FirstOrder.SetTheory
section

/- The old literal matrices and actual guarded step are unchanged.
   Only bounded-source producers are consumed. Binder completion retains
   an explicit bounded actual-read body, sourceHF and actual-mapHF. -/
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem leaf_eval {m j : ℕ} (ψ : Semisentence ℒₛₑₜ m)
    (σ : Fin m → Fin j) (e : Fin j → V) :
    V ⊧/e (ψ.subst (fun i ↦ #(σ i))) ↔ V ⊧/(fun i ↦ e (σ i)) ψ := by
  rw [Semiformula.eval_substs]
  rfl

private theorem atom_eval (ψ : Semisentence ℒₛₑₜ 9) (y s X N b a H d C : V) :
    V ⊧/![y, s, X, N, b, a, H, d, C] (boundedInternalSetGuardedAtomStep ψ) ↔
      ∃ q ∈ C, ∃ r ∈ C, ∃ v ∈ C, ∃ z ∈ C, ∃ w ∈ C, ∃ u ∈ C,
        q = kpair.π₂ a ∧ r = kpair.π₁ q ∧ v = kpair.π₂ q ∧
          z = kpair.π₁ v ∧ w = kpair.π₂ v ∧ u = kpair.π₁ w ∧
          V ⊧/![y, s, X, N, r, z, u, b, C] ψ := by
  have hLeaf (ρ : Fin 15 → V) :
      V ⊧/ρ (ψ.subst ![#6, #7, #8, #9, #4, #2, #0, #10, #14]) ↔
        V ⊧/![ρ 6, ρ 7, ρ 8, ρ 9, ρ 4, ρ 2, ρ 0, ρ 10, ρ 14] ψ := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#6, #7, #8, #9, #4, #2, #0, #10, #14] : Fin 9 → Semiterm ℒₛₑₜ Empty 15) =
        ![ρ 6, ρ 7, ρ 8, ρ 9, ρ 4, ρ 2, ρ 0, ρ 10, ρ 14] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetGuardedAtomStep, eval_membershipBex, Semiterm.val_bvar,
    Matrix.cons_val,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedPi1Graph_iff, eval_boundedPi2Graph_iff, hLeaf]

open Classical in
private theorem binder_eval (all : Bool) (φ : Semisentence ℒₛₑₜ 6)
    (y s X N b a H d C : V) :
    V ⊧/![y, s, X, N, b, a, H, d, C] (boundedInternalSetGuardedBinderStep all φ) ↔
      ∃ v ∈ C, ∃ g ∈ C, ∃ q ∈ C, ∃ l ∈ C, ∃ w ∈ C,
        ∃ g₁ ∈ C, ∃ g₂ ∈ C, ∃ g₃ ∈ C, ∃ g₄ ∈ C, ∃ u ∈ C,
          v = kpair.π₂ a ∧ g = kpair.π₁ v ∧ q = kpair.π₂ v ∧ l = succ d ∧
          w = (H ‘ q) ‘ l ∧ g₁ = kpair.π₂ g ∧ g₂ = kpair.π₂ g₁ ∧
          g₃ = kpair.π₂ g₂ ∧ g₄ = kpair.π₂ g₃ ∧ u = kpair.π₁ g₄ ∧
          (if u = internalSetFvar s then
            V ⊧/![y, X, N, b, w, C] (if all then boundedInternalSetEnumeratorBallWitness φ else φ)
          else ∃ j ∈ C, j = (if all then internalSetOr g w else internalSetAnd g w) ∧
            y = (if all then internalSetAll j else internalSetExs j)) := by
  have hCall (ρ : Fin 19 → V) :
      V ⊧/ρ ((if all then boundedInternalSetEnumeratorBallWitness φ else φ).subst
        ![#10, #12, #13, #14, #5, #18]) ↔
      V ⊧/![ρ 10, ρ 12, ρ 13, ρ 14, ρ 5, ρ 18]
        (if all then boundedInternalSetEnumeratorBallWitness φ else φ) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#10, #12, #13, #14, #5, #18] : Fin 6 → Semiterm ℒₛₑₜ Empty 19) =
        ![ρ 10, ρ 12, ρ 13, ρ 14, ρ 5, ρ 18] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hLookup (ρ : Fin 19 → V) :
      V ⊧/ρ (boundedNestedValue.subst ![#5, #16, #7, #6]) ↔
        ρ 5 = ((ρ 16) ‘ (ρ 7)) ‘ (ρ 6) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘ (![#5, #16, #7, #6] : Fin 4 → Semiterm ℒₛₑₜ Empty 19) =
        ![ρ 5, ρ 16, ρ 7, ρ 6] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv, eval_boundedNestedValue_iff]
    rfl
  simp only [boundedInternalSetGuardedBinderStep, eval_membershipBex, Semiterm.val_bvar,
    Matrix.cons_val,
      LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
      eval_boundedPi1Graph_iff, eval_boundedPi2Graph_iff, eval_boundedInsertGraph_iff,
      eval_boundedSetSyntaxProductionCase_if, eval_boundedTaggedKPairGraph_iff,
      eval_boundedInternalSetBinaryGraph_iff, hCall, hLookup, internalSetFvar, cast_one_def,
        SetTheory.succ, internalSetOr, internalSetAnd,
      internalSetAll, internalSetExs]
  cases all <;> rfl


attribute [local irreducible] boundedInternalSetGuardedAtomStep boundedInternalSetGuardedBinderStep

open Classical in
private def currentBranch (φ : Semisentence ℒₛₑₜ 6) (y s X N b p H d C : V) : Prop :=
  if kpair.π₁ p = (0 : V) then
    V ⊧/![y, s, X, N, b, kpair.π₂ p, H, d,
      C] (boundedInternalSetGuardedAtomStep (boundedInternalSetEnumeratorAtomWitness φ)) else
  if kpair.π₁ p = (1 : V) then
    V ⊧/![y, s, X, N, b, kpair.π₂ p, H, d,
      C] (boundedInternalSetGuardedAtomStep (boundedInternalSetEnumeratorNAtomWitness φ)) else
  if kpair.π₁ p = (2 : V) then y = internalSetVerum else
  if kpair.π₁ p = (3 : V) then y = internalSetFalsum else
  if kpair.π₁ p = (4 : V) then
    V ⊧/![y, kpair.π₂ p, H, d, C] (boundedInternalSetSubstBinaryStep 4) else
  if kpair.π₁ p = (5 : V) then
    V ⊧/![y, kpair.π₂ p, H, d, C] (boundedInternalSetSubstBinaryStep 5) else
  if kpair.π₁ p = (6 : V) then
    V ⊧/![y, s, X, N, b, kpair.π₂ p, H, d, C] (boundedInternalSetGuardedBinderStep true φ) else
  if kpair.π₁ p = (7 : V) then
    V ⊧/![y, s, X, N, b, kpair.π₂ p, H, d,
      C] (boundedInternalSetGuardedBinderStep false φ) else y = ∅

open Classical in
private theorem step_eval (φ : Semisentence ℒₛₑₜ 6) (y s X N b p H d C : V) :
    V ⊧/![y, s, X, N, b, p, H, d, C] (boundedInternalSetGuardedEliminationCurrentStepWitness φ) ↔
      kpair.π₁ p ∈ C ∧ kpair.π₂ p ∈ C ∧ currentBranch φ y s X N b p H d C := by
  have hNine (ψ : Semisentence ℒₛₑₜ 9) (ρ : Fin 11 → V) :
      V ⊧/ρ (ψ.subst ![#2, #3, #4, #5, #6, #0, #8, #9, #10]) ↔
        V ⊧/![ρ 2, ρ 3, ρ 4, ρ 5, ρ 6, ρ 0, ρ 8, ρ 9, ρ 10] ψ := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#2, #3, #4, #5, #6, #0, #8, #9, #10] : Fin 9 → Semiterm ℒₛₑₜ Empty 11) =
        ![ρ 2, ρ 3, ρ 4, ρ 5, ρ 6, ρ 0, ρ 8, ρ 9, ρ 10] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hFive (ψ : Semisentence ℒₛₑₜ 5) (ρ : Fin 11 → V) :
      V ⊧/ρ (ψ.subst ![#2, #0, #8, #9, #10]) ↔ V ⊧/![ρ 2, ρ 0, ρ 8, ρ 9, ρ 10] ψ := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#2, #0, #8, #9, #10] : Fin 5 → Semiterm ℒₛₑₜ Empty 11) =
        ![ρ 2, ρ 0, ρ 8, ρ 9, ρ 10] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hData : V ⊧/![y, s, X, N, b, p, H, d,
    C] (boundedInternalSetGuardedEliminationCurrentStepWitness φ) ↔
      ∃ tag ∈ C, ∃ a ∈ C, tag = kpair.π₁ p ∧ a = kpair.π₂ p ∧
        (if tag = (0 : V) then V ⊧/![y, s, X, N, b, a, H, d, C]
          (boundedInternalSetGuardedAtomStep (boundedInternalSetEnumeratorAtomWitness φ)) else
        if tag = (1 : V) then V ⊧/![y, s, X, N, b, a, H, d, C]
          (boundedInternalSetGuardedAtomStep (boundedInternalSetEnumeratorNAtomWitness φ)) else
        if tag = (2 : V) then y = internalSetVerum else
        if tag = (3 : V) then y = internalSetFalsum else
        if tag = (4 : V) then V ⊧/![y, a, H, d, C] (boundedInternalSetSubstBinaryStep 4) else
        if tag = (5 : V) then V ⊧/![y, a, H, d, C] (boundedInternalSetSubstBinaryStep 5) else
        if tag = (6 : V) then V ⊧/![y, s, X, N, b, a, H, d,
          C] (boundedInternalSetGuardedBinderStep true φ) else
        if tag = (7 : V) then V ⊧/![y, s, X, N, b, a, H, d,
          C] (boundedInternalSetGuardedBinderStep false φ) else y = ∅) := by
    simp only [boundedInternalSetGuardedEliminationCurrentStepWitness, eval_membershipBex,
      Semiterm.val_bvar, Matrix.cons_val, LogicalConnective.HomClass.map_and,
        LogicalConnective.Prop.and_eq,
      eval_boundedPi1Graph_iff, eval_boundedPi2Graph_iff, eval_boundedSetSyntaxProductionCase_if,
      eval_boundedNumeralGraph_iff, eval_boundedInternalSetVerumGraph_iff,
      eval_boundedInternalSetFalsumGraph_iff, hNine, hFive, cast_zero_def, zero_def]
    rfl
  rw [hData]
  constructor
  · rintro ⟨_, ht, _, ha, rfl, rfl, h⟩
    exact ⟨ht, ha, h⟩
  · rintro ⟨ht, ha, h⟩
    exact ⟨_, ht, _, ha, rfl, rfl, h⟩

attribute [local irreducible] boundedInternalSetGuardedEliminationCurrentStepWitness

variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

private theorem atom_sound {ψ : Semisentence ℒₛₑₜ 9}
    {y s X N b a H d C : V}
    (h : V ⊧/![y, s, X, N, b, a, H, d, C] (boundedInternalSetGuardedAtomStep ψ)) :
    V ⊧/![y, s, X, N, kpair.π₁ (kpair.π₂ a), kpair.π₁ (kpair.π₂ (kpair.π₂ a)),
      kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ a))), b, C] ψ := by
  obtain ⟨q, _hq, r, _hr, v, _hv, z, _hz, w, _hw, u, _hu, rfl, rfl, rfl, rfl, rfl, rfl, hCall⟩ :=
    (atom_eval ψ y s X N b a H d C).mp h
  exact hCall

private theorem atom_mono {ψ : Semisentence ℒₛₑₜ 9} {y s X N b a H d C D : V}
    (hCD : C ⊆ D)
    (hψ : ∀ r z u, (V ⊧/![y, s, X, N, r, z, u, b, C] ψ) → V ⊧/![y, s, X, N, r, z, u, b, D] ψ)
    (h : V ⊧/![y, s, X, N, b, a, H, d, C] (boundedInternalSetGuardedAtomStep ψ)) :
    V ⊧/![y, s, X, N, b, a, H, d, D] (boundedInternalSetGuardedAtomStep ψ) := by
  obtain ⟨q, hq, r, hr, v, hv, z, hz, w, hw, u, hu, hQ, hR, hV, hZ, hW, hU, hCall⟩ :=
    (atom_eval ψ y s X N b a H d C).mp h
  exact (atom_eval ψ y s X N b a H d D).mpr
    ⟨q, hCD _ hq, r, hCD _ hr, v, hCD _ hv, z, hCD _ hz, w, hCD _ hw, u, hCD _ hu,
      hQ, hR, hV, hZ, hW, hU, hψ r z u hCall⟩

open Classical in
private noncomputable def binderResult (all : Bool) (E : V → V → V → V → V)
    (s X N b a H d : V) : V :=
  let g := kpair.π₁ (kpair.π₂ a)
  let w := (H ‘ (kpair.π₂ (kpair.π₂ a))) ‘ (succ d)
  if kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ g)))) = internalSetFvar s then
    if all then internalSetEnumeratorBall E X N b w else E X N b w
  else if all then internalSetAll (internalSetOr g w) else internalSetExs (internalSetAnd g w)

private theorem binder_sound (hP : IsInternalSetBoundedSourceProduction k E φ)
    (all : Bool) {y s X N b a H d C : V}
    (h : V ⊧/![y, s, X, N, b, a, H, d, C] (boundedInternalSetGuardedBinderStep all φ)) :
    y = binderResult all E s X N b a H d := by
  obtain ⟨v, _hv, g, _hg, q, _hq, l, _hl, w, _hw, g₁, _h₁, g₂, _h₂, g₃, _h₃, g₄, _h₄, u, _hu,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCall⟩ :=
      (binder_eval all φ y s X N b a H d C).mp h
  unfold binderResult
  by_cases hHole : kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂
      (kpair.π₁ (kpair.π₂ a)))))) = internalSetFvar s
  · simp only [ite_eq_left hHole] at hCall ⊢
    cases all
    · exact hP.sound hCall
    · exact boundedInternalSetEnumeratorBallWitness_sound_of_boundedSource hP hCall
  · simp only [ite_eq_right hHole] at hCall ⊢
    obtain ⟨j, _hj, rfl, hy⟩ := hCall
    cases all <;> exact hy

private theorem binder_mono (hP : IsInternalSetBoundedSourceProduction k E φ)
    (all : Bool) {y s X N b a H d C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, s, X, N, b, a, H, d, C] (boundedInternalSetGuardedBinderStep all φ)) :
    V ⊧/![y, s, X, N, b, a, H, d, D] (boundedInternalSetGuardedBinderStep all φ) := by
  obtain ⟨v, hv, g, hg, q, hq, l, hl, w, hw, g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, u, hu,
    hV, hG, hQ, hL, hW, h₁', h₂', h₃', h₄', hU, hCall⟩ := (binder_eval all φ y s X N b a H d C).mp h
  apply (binder_eval all φ y s X N b a H d D).mpr
  refine ⟨v, hCD _ hv, g, hCD _ hg, q, hCD _ hq, l, hCD _ hl, w, hCD _ hw,
    g₁, hCD _ h₁, g₂, hCD _ h₂, g₃, hCD _ h₃, g₄, hCD _ h₄, u, hCD _ hu,
    hV, hG, hQ, hL, hW, h₁', h₂', h₃', h₄', hU, ?_⟩
  by_cases hHole : u = internalSetFvar s
  · simp only [ite_eq_left hHole] at hCall ⊢
    cases all
    · exact hP.mono hCD hCall
    · exact boundedInternalSetEnumeratorBallWitness_mono_support_of_boundedSource hP hCD hCall
  · simp only [ite_eq_right hHole] at hCall ⊢
    obtain ⟨j, hj, hJ, hy⟩ := hCall
    exact ⟨j, hCD _ hj, hJ, hy⟩

/-- Every accepted raw row gives the exact current-state step.
No grammar, HF, source-marker or history-function premise is hidden. -/
theorem boundedInternalSetGuardedEliminationCurrentStepWitness_sound_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y s X N b p H d C : V}
    (h : V ⊧/![y, s, X, N, b, p, H, d,
      C] (boundedInternalSetGuardedEliminationCurrentStepWitness φ)) :
    y = internalSetGuardedEliminationCurrentStep E s X N b p H d := by
  have hData := ((step_eval φ y s X N b p H d C).mp h).2.2
  unfold currentBranch at hData
  unfold internalSetGuardedEliminationCurrentStep
  split_ifs at hData ⊢ with h0 h1 h2 h3 h4 h5 h6 h7
  · exact boundedInternalSetEnumeratorAtomWitness_sound_of_boundedSource hP (atom_sound hData)
  · exact boundedInternalSetEnumeratorNAtomWitness_sound_of_boundedSource hP (atom_sound hData)
  · exact hData
  · exact hData
  · exact ((eval_boundedInternalSetSubstBinaryStep_iff 4 _).mp hData).2.2.2.2
  · exact ((eval_boundedInternalSetSubstBinaryStep_iff 5 _).mp hData).2.2.2.2
  · exact binder_sound hP true hData
  · exact binder_sound hP false hData
  · exact hData

private theorem branch_mono
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y s X N b p H d C D : V}
    (hCD : C ⊆ D)
    (hData : currentBranch φ y s X N b p H d C) :
    currentBranch φ y s X N b p H d D := by
  unfold currentBranch at hData ⊢
  split_ifs at hData ⊢ with h0 h1 h2 h3 h4 h5 h6 h7
  · exact atom_mono hCD (fun r z u ↦
    boundedInternalSetEnumeratorAtomWitness_mono_support_of_boundedSource hP hCD) hData
  · exact atom_mono hCD (fun r z u ↦
    boundedInternalSetEnumeratorNAtomWitness_mono_support_of_boundedSource hP hCD) hData
  · exact hData
  · exact hData
  · obtain ⟨hl, hr, hv, hw, hy⟩ := (eval_boundedInternalSetSubstBinaryStep_iff 4 _).mp hData
    exact (eval_boundedInternalSetSubstBinaryStep_iff 4 _).mpr
      ⟨hCD _ hl, hCD _ hr, hCD _ hv, hCD _ hw, hy⟩
  · obtain ⟨hl, hr, hv, hw, hy⟩ := (eval_boundedInternalSetSubstBinaryStep_iff 5 _).mp hData
    exact (eval_boundedInternalSetSubstBinaryStep_iff 5 _).mpr
      ⟨hCD _ hl, hCD _ hr, hCD _ hv, hCD _ hw, hy⟩
  · exact binder_mono hP true hCD hData
  · exact binder_mono hP false hCD hData
  · exact hData



/-- All local certificates survive arbitrary enlargement of the outer
support. No transitivity condition is placed on that outer support. -/
theorem boundedInternalSetGuardedEliminationCurrentStepWitness_mono_support_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y s X N b p H d C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y, s, X, N, b, p, H, d,
      C] (boundedInternalSetGuardedEliminationCurrentStepWitness φ)) :
    V ⊧/![y, s, X, N, b, p, H, d,
      D] (boundedInternalSetGuardedEliminationCurrentStepWitness φ) := by
  obtain ⟨ht, ha, hData⟩ := (step_eval φ y s X N b p H d C).mp h
  exact (step_eval φ y s X N b p H d D).mpr
    ⟨hCD _ ht, hCD _ ha, branch_mono hP hCD hData⟩

private theorem finite_hf {m : ℕ} (a : Fin m → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

private theorem binary_hf (tag : ℕ) {a b : V}
    (ha : a ∈ cumulativeHierarchy (ω : V)) (hb : b ∈ cumulativeHierarchy (ω : V)) :
    (⟨(tag : V), ⟨a, b⟩ₖ⟩ₖ : V) ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω tag))
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy ha hb)

private theorem unary_hf (tag : ℕ) {a : V} (ha : a ∈ cumulativeHierarchy (ω : V)) :
    (⟨(tag : V), a⟩ₖ : V) ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω tag)) ha

private theorem atom_complete {ψ : Semisentence ℒₛₑₜ 9}
    {y s X N b a H d C : V} (ha : a ∈ cumulativeHierarchy (ω : V))
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hMono : ∀ D, C ⊆ D →
      (V ⊧/![y, s, X, N, kpair.π₁ (kpair.π₂ a), kpair.π₁ (kpair.π₂ (kpair.π₂ a)),
        kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ a))), b, D] ψ)) :
    ∃ D ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, s, X, N, b, a, H, d, D] (boundedInternalSetGuardedAtomStep ψ) := by
  let q := kpair.π₂ a
  let r := kpair.π₁ q
  let v := kpair.π₂ q
  let z := kpair.π₁ v
  let w := kpair.π₂ v
  let u := kpair.π₁ w
  have hq := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
  have hr := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hq
  have hv := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hq
  have hz := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hv
  have hw := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hv
  have hu := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hw
  let a₀ : Fin 6 → V := ![q, r, v, z, w, u]
  let D := C ∪ quoteInternalFiniteSet a₀ Finset.univ
  have hCD : C ⊆ D := fun _ hx ↦ mem_union_iff.mpr (.inl hx)
  have hMem (i : Fin 6) : a₀ i ∈ D :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hFinite : quoteInternalFiniteSet a₀ Finset.univ ∈ cumulativeHierarchy (ω : V) :=
    finite_hf a₀ (by
      simp only [a₀, Fin.forall_fin_succ]
      exact ⟨hq, hr, hv, hz, hw, hu, fun i ↦ Fin.elim0 i⟩)
  refine ⟨D, isLimitOrdinal_omega.union_mem_cumulativeHierarchy hC hFinite, ?_⟩
  exact (atom_eval ψ y s X N b a H d D).mpr
    ⟨q, hMem 0, r, hMem 1, v, hMem 2, z, hMem 3, w, hMem 4, u, hMem 5,
      rfl, rfl, rfl, rfl, rfl, rfl, hMono D hCD⟩

private theorem binder_complete (hP : IsInternalSetBoundedSourceProduction k E φ) (all : Bool)
    {s X N b a H d : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ internalSetTerms X N ^ k) (hbHF : b ∈ cumulativeHierarchy (ω : V))
    (ha : a ∈ cumulativeHierarchy (ω : V))
    (hd : d ∈ (ω : V))
    (hw : ((H ‘ (kpair.π₂ (kpair.π₂ a))) ‘ (succ d)) ∈ cumulativeHierarchy (ω : V))
    (hBody : IsInternalBoundedFormula X (succ N) ((H ‘ (kpair.π₂ (kpair.π₂ a))) ‘ (succ d))) :
    binderResult all E s X N b a H d ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![binderResult all E s X N b a H d, s, X, N, b, a, H, d, C]
          (boundedInternalSetGuardedBinderStep all φ) := by
  let v := kpair.π₂ a
  let g := kpair.π₁ v
  let q := kpair.π₂ v
  let w := (H ‘ q) ‘ (succ d)
  let g₁ := kpair.π₂ g
  let g₂ := kpair.π₂ g₁
  let g₃ := kpair.π₂ g₂
  let g₄ := kpair.π₂ g₃
  let u := kpair.π₁ g₄
  have hUeq : u = kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂
      (kpair.π₁ (kpair.π₂ a)))))) := rfl
  let j := if all then internalSetOr g w else internalSetAnd g w
  have hv := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
  have hg := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hv
  have hq := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hv
  have h₁ := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hg
  have h₂ := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy h₁
  have h₃ := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy h₂
  have h₄ := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy h₃
  have hu := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy h₄
  have hj : j ∈ cumulativeHierarchy (ω : V) := by
    cases all
    · exact binary_hf 4 hg hw
    · exact binary_hf 5 hg hw
  classical
  have hResult : binderResult all E s X N b a H d ∈ cumulativeHierarchy (ω : V) ∧
      ∃ A ∈ cumulativeHierarchy (ω : V),
        if u = internalSetFvar s then
          V ⊧/![binderResult all E s X N b a H d, X, N, b, w, A]
            (if all then boundedInternalSetEnumeratorBallWitness φ else φ)
        else True := by
    by_cases hHole : u = internalSetFvar s
    · cases all
      · simpa only [binderResult, ← hUeq, ite_eq_left hHole, Bool.false_eq_true, ite_false]
          using hP.complete hX hb hbHF hBody
      · simpa only [binderResult, ← hUeq, ite_eq_left hHole, ite_true]
          using internalSetEnumeratorBall_complete_of_boundedSource hP hX hb hbHF hBody
    · refine ⟨?_, ∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
      by simp only [ite_eq_right hHole]⟩
      cases all
      · exact (show internalSetExs (internalSetAnd g w) ∈ cumulativeHierarchy (ω : V) from
          unary_hf 7 hj) |> fun h ↦ by simpa only [binderResult, ← hUeq, ite_eq_right hHole,
            ite_false, Bool.false_eq_true] using h
      · exact (show internalSetAll (internalSetOr g w) ∈ cumulativeHierarchy (ω : V) from
          unary_hf 6 hj) |> fun h ↦ by simpa only [binderResult, ← hUeq, ite_eq_right hHole,
            ite_true] using h
  obtain ⟨hOut, A, hA, hCall⟩ := hResult
  let a₀ : Fin 11 → V := ![v, g, q, succ d, w, g₁, g₂, g₃, g₄, u, j]
  let C := A ∪ quoteInternalFiniteSet a₀ Finset.univ
  have hAC : A ⊆ C := fun _ hx ↦ mem_union_iff.mpr (.inl hx)
  have hMem (i : Fin 11) : a₀ i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hFinite : quoteInternalFiniteSet a₀ Finset.univ ∈ cumulativeHierarchy (ω : V) :=
    finite_hf a₀ (by
      simp only [a₀, Fin.forall_fin_succ]
      exact ⟨hv, hg, hq, mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hd),
        hw, h₁, h₂, h₃, h₄, hu, hj, fun i ↦ Fin.elim0 i⟩)
  refine ⟨hOut, C, isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hFinite, ?_⟩
  apply (binder_eval all φ _ s X N b a H d C).mpr
  refine ⟨v, hMem 0, g, hMem 1, q, hMem 2, succ d, hMem 3, w, hMem 4,
    g₁, hMem 5, g₂, hMem 6, g₃, hMem 7, g₄, hMem 8, u, hMem 9,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  by_cases hHole : u = internalSetFvar s
  · simp only [ite_eq_left hHole] at hCall ⊢
    cases all
    · exact hP.mono hAC hCall
    · exact boundedInternalSetEnumeratorBallWitness_mono_support_of_boundedSource hP hAC hCall
  · simp only [ite_eq_right hHole]
    refine ⟨j, hMem 10, rfl, ?_⟩
    cases all <;> simp only [binderResult, ← hUeq, ite_eq_right hHole, ite_true, ite_false,
      Bool.false_eq_true]
    <;> rfl



private theorem complete_top (hP : IsInternalSetBoundedSourceProduction k E φ)
    {y s X N b p H d C : V} (hp : p ∈ cumulativeHierarchy (ω : V))
    (hy : y ∈ cumulativeHierarchy (ω : V)) (hC : C ∈ cumulativeHierarchy (ω : V))
    (hBranch : currentBranch φ y s X N b p H d C) :
    y ∈ cumulativeHierarchy (ω : V) ∧ ∃ D ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, s, X, N, b, p, H, d,
        D] (boundedInternalSetGuardedEliminationCurrentStepWitness φ) := by
  let a : Fin 2 → V := ![kpair.π₁ p, kpair.π₂ p]
  let D := C ∪ quoteInternalFiniteSet a Finset.univ
  have hCD : C ⊆ D := fun _ hx ↦ mem_union_iff.mpr (.inl hx)
  have hMem (i : Fin 2) : a i ∈ D :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hFinite : quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
    finite_hf a (by
      simp only [a, Fin.forall_fin_succ]
      exact ⟨IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hp,
        IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp, fun i ↦ Fin.elim0 i⟩)
  exact ⟨hy, D, isLimitOrdinal_omega.union_mem_cumulativeHierarchy hC hFinite,
    (step_eval φ y s X N b p H d D).mpr ⟨hMem 0, hMem 1, branch_mono hP hCD hBranch⟩⟩

/-- Guarded actual-HF completeness uses the source code and actual read
values explicitly. Only a binder read needs output grammar, to invoke the
given enumerator. The full history, marker, and seed need not be HF. -/
theorem internalSetGuardedEliminationCurrentStep_complete_of_reads_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {s X N b p H d : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula (insert s X) N p)
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hb : b ∈ internalSetTerms X N ^ k) (hbHF : b ∈ cumulativeHierarchy (ω : V))
    (hReadHF : ∀ q l, internalSetGuardedEliminationRead q l p d →
      (H ‘ q) ‘ l ∈ cumulativeHierarchy (ω : V))
    (hBody : (kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) →
      IsInternalBoundedFormula X (succ N)
        ((H ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d))) :
    internalSetGuardedEliminationCurrentStep E s X N b p H d ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetGuardedEliminationCurrentStep E s X N b p H d, s, X, N, b, p, H, d, C]
          (boundedInternalSetGuardedEliminationCurrentStepWitness φ) := by
  rcases hp.cases with h | h | h | h | h | h | h | h
  · obtain ⟨r, z, u, rfl, _hr, hz, hu⟩ := h
    have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hpHF
    have hrHF : r ∈ cumulativeHierarchy (ω : V) := by
      simpa only [internalSetRel, kpair.π₁_kpair, kpair.π₂_kpair] using
        IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy
          (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha)
    obtain ⟨hy, C, hC, hCall⟩ :=
      internalSetEnumeratorAtom_complete_of_mapHF_of_boundedSource hP hX hrHF hz hu hb hbHF
    obtain ⟨D, hD, hLeaf⟩ := atom_complete ha hC (fun D hCD ↦ by
      simpa only [internalSetRel, kpair.π₁_kpair, kpair.π₂_kpair] using
        boundedInternalSetEnumeratorAtomWitness_mono_support_of_boundedSource hP hCD hCall)
    have hBranch : currentBranch φ (internalSetEnumeratorAtom E s X N r z u b)
        s X N b (internalSetRel r z u) H d D := by
      simpa [currentBranch, internalSetRel] using hLeaf
    simpa [internalSetGuardedEliminationCurrentStep, internalSetRel] using
      complete_top hP hpHF hy hD hBranch
  · obtain ⟨r, z, u, rfl, _hr, hz, hu⟩ := h
    have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hpHF
    have hrHF : r ∈ cumulativeHierarchy (ω : V) := by
      simpa only [internalSetNRel, kpair.π₁_kpair, kpair.π₂_kpair] using
        IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy
          (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha)
    obtain ⟨hy, C, hC, hCall⟩ :=
      internalSetEnumeratorNAtom_complete_of_mapHF_of_boundedSource hP hX hrHF hz hu hb hbHF
    obtain ⟨D, hD, hLeaf⟩ := atom_complete ha hC (fun D hCD ↦ by
      simpa only [internalSetNRel, kpair.π₁_kpair, kpair.π₂_kpair] using
        boundedInternalSetEnumeratorNAtomWitness_mono_support_of_boundedSource hP hCD hCall)
    have hBranch : currentBranch φ (internalSetEnumeratorNAtom E s X N r z u b)
        s X N b (internalSetNRel r z u) H d D := by
      simpa [currentBranch, internalSetNRel] using hLeaf
    simpa [internalSetGuardedEliminationCurrentStep, internalSetNRel] using
      complete_top hP hpHF hy hD hBranch
  · subst p
    have hBranch : currentBranch φ internalSetVerum s X N b internalSetVerum H d ∅ := by
      simp [currentBranch, internalSetVerum]
    simpa [internalSetGuardedEliminationCurrentStep, internalSetVerum] using
      complete_top hP hpHF internalSetVerum_mem_cumulativeHierarchy_omega
        isLimitOrdinal_omega.empty_mem_cumulativeHierarchy hBranch
  · subst p
    have hBranch : currentBranch φ internalSetFalsum s X N b internalSetFalsum H d ∅ := by
      simp [currentBranch, internalSetFalsum]
    simpa [internalSetGuardedEliminationCurrentStep, internalSetFalsum] using
      complete_top hP hpHF internalSetFalsum_mem_cumulativeHierarchy_omega
        isLimitOrdinal_omega.empty_mem_cumulativeHierarchy hBranch
  · obtain ⟨a, c, rfl, _ha, _hc⟩ := h
    have hLeft := hReadHF a d (by simp [internalSetGuardedEliminationRead, internalSetAnd])
    have hRight := hReadHF c d (by simp [internalSetGuardedEliminationRead, internalSetAnd])
    have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hpHF
    have hA := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ha
    have hB := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
    simp only [internalSetAnd, kpair.π₁_kpair, kpair.π₂_kpair] at hA hB
    let v : Fin 4 → V := ![a, c, (H ‘ a) ‘ d, (H ‘ c) ‘ d]
    let C := quoteInternalFiniteSet v Finset.univ
    have hMem (i : Fin 4) : v i ∈ C :=
      mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hC : C ∈ cumulativeHierarchy (ω : V) := finite_hf v (by
      simp only [v, Fin.forall_fin_succ]
      exact ⟨hA, hB, hLeft, hRight, fun i ↦ Fin.elim0 i⟩)
    have hLeaf : V ⊧/![internalSetAnd ((H ‘ a) ‘ d) ((H ‘ c) ‘ d), ⟨a, c⟩ₖ, H, d, C]
        (boundedInternalSetSubstBinaryStep 4) :=
      (eval_boundedInternalSetSubstBinaryStep_iff 4 _).mpr
        ⟨by simpa [v] using hMem 0, by simpa [v] using hMem 1, by simpa [v] using hMem 2,
          by simpa [v] using hMem 3, by simp [internalSetAnd]⟩
    have hBranch : currentBranch φ (internalSetAnd ((H ‘ a) ‘ d) ((H ‘ c) ‘ d))
        s X N b (internalSetAnd a c) H d C := by
      simpa [currentBranch, internalSetAnd] using hLeaf
    simpa [internalSetGuardedEliminationCurrentStep, internalSetAnd] using
      complete_top hP hpHF (binary_hf 4 hLeft hRight) hC hBranch
  · obtain ⟨a, c, rfl, _ha, _hc⟩ := h
    have hLeft := hReadHF a d (by simp [internalSetGuardedEliminationRead, internalSetOr])
    have hRight := hReadHF c d (by simp [internalSetGuardedEliminationRead, internalSetOr])
    have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hpHF
    have hA := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ha
    have hB := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
    simp only [internalSetOr, kpair.π₁_kpair, kpair.π₂_kpair] at hA hB
    let v : Fin 4 → V := ![a, c, (H ‘ a) ‘ d, (H ‘ c) ‘ d]
    let C := quoteInternalFiniteSet v Finset.univ
    have hMem (i : Fin 4) : v i ∈ C :=
      mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hC : C ∈ cumulativeHierarchy (ω : V) := finite_hf v (by
      simp only [v, Fin.forall_fin_succ]
      exact ⟨hA, hB, hLeft, hRight, fun i ↦ Fin.elim0 i⟩)
    have hLeaf : V ⊧/![internalSetOr ((H ‘ a) ‘ d) ((H ‘ c) ‘ d), ⟨a, c⟩ₖ, H, d, C]
        (boundedInternalSetSubstBinaryStep 5) :=
      (eval_boundedInternalSetSubstBinaryStep_iff 5 _).mpr
        ⟨by simpa [v] using hMem 0, by simpa [v] using hMem 1, by simpa [v] using hMem 2,
          by simpa [v] using hMem 3, by simp [internalSetOr]⟩
    have hBranch : currentBranch φ (internalSetOr ((H ‘ a) ‘ d) ((H ‘ c) ‘ d))
        s X N b (internalSetOr a c) H d C := by
      simpa [currentBranch, internalSetOr] using hLeaf
    simpa [internalSetGuardedEliminationCurrentStep, internalSetOr] using
      complete_top hP hpHF (binary_hf 5 hLeft hRight) hC hBranch
  · obtain ⟨u, a, rfl, _hu, _ha⟩ := h
    have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hpHF
    have hw := hReadHF a (succ d) (by
      simp [internalSetGuardedEliminationRead, internalSetMembershipBall, internalSetAll,
        internalSetOr])
    have hBody' := hBody (by simp [internalSetMembershipBall, internalSetAll])
    obtain ⟨hy, C, hC, hLeaf⟩ := binder_complete hP true hX hb hbHF ha hd
      (by simpa [internalSetMembershipBall, internalSetAll, internalSetOr] using hw) hBody'
    have hBranch : currentBranch φ
        (binderResult true E s X N b (kpair.π₂ (internalSetMembershipBall u a)) H d)
        s X N b (internalSetMembershipBall u a) H d C := by
      simpa [currentBranch, internalSetMembershipBall, internalSetAll] using hLeaf
    simpa [internalSetGuardedEliminationCurrentStep, binderResult, internalSetMembershipBall,
      internalSetAll, internalSetOr] using complete_top hP hpHF hy hC hBranch
  · obtain ⟨u, a, rfl, _hu, _ha⟩ := h
    have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hpHF
    have hw := hReadHF a (succ d) (by
      simp [internalSetGuardedEliminationRead, internalSetMembershipBex, internalSetExs,
        internalSetAnd])
    have hBody' := hBody (by simp [internalSetMembershipBex, internalSetExs])
    obtain ⟨hy, C, hC, hLeaf⟩ := binder_complete hP false hX hb hbHF ha hd
      (by simpa [internalSetMembershipBex, internalSetExs, internalSetAnd] using hw) hBody'
    have hBranch : currentBranch φ
        (binderResult false E s X N b (kpair.π₂ (internalSetMembershipBex u a)) H d)
        s X N b (internalSetMembershipBex u a) H d C := by
      simpa [currentBranch, internalSetMembershipBex, internalSetExs] using hLeaf
    simpa [internalSetGuardedEliminationCurrentStep, binderResult, internalSetMembershipBex,
      internalSetExs, internalSetAnd] using complete_top hP hpHF hy hC hBranch



attribute [local irreducible] boundedInternalSetGuardedEliminationStepWitness

/-- Exact raw soundness does not assume source grammar, a functional
history, a semantic enumerator, or HF on the seed or any input. -/
theorem boundedInternalSetGuardedEliminationStepWitness_sound_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y q p H d C : V}
    (h : V ⊧/![y, q, p, H, d, C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    d ∈ (ω : V) ∧ y = internalSetGuardedEliminationStepAt E q p H d := by
  have hData := (eval_boundedInternalSetGuardedEliminationStepWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨a, _ha, s, _hs, tail, _hTail, X, _hX, N, _hN, b, _hb, hq, hXEq, hState, hStep⟩ := hData
  have hStateEq := boundedInternalSetGuardedStateWitness_sound hState
  have hValue := boundedInternalSetGuardedEliminationCurrentStepWitness_sound_of_boundedSource hP
    hStep
  refine ⟨hStateEq.1, ?_⟩
  rw [hValue, hStateEq.2.1, hStateEq.2.2, hXEq]
  have hsEq : kpair.π₁ q = s := by simp only [hq, kpair.π₁_kpair]
  have htEq : kpair.π₂ q = tail := by simp only [hq, kpair.π₂_kpair]
  rw [← hsEq, ← htEq]
  exact internalSetGuardedEliminationCurrentStep_eq_stepAt E q p H d

theorem boundedInternalSetGuardedEliminationStepWitness_mono_support_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y q p H d C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, q, p, H, d, C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    V ⊧/![y, q, p, H, d, D] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  have hData := (eval_boundedInternalSetGuardedEliminationStepWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨a, ha, s, hs, tail, hTail, X, hX, N, hN, b, hb, hq, hXEq, hState, hStep⟩ := hData
  apply (eval_boundedInternalSetGuardedEliminationStepWitness_iff φ ![y, q, p, H, d, D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨a, ha, s, hs, tail, hCD _ hTail, X, hCD _ hX, N, hCD _ hN, b, hCD _ hb, hq, hXEq,
    boundedInternalSetGuardedStateWitness_mono_support hCD hState,
    boundedInternalSetGuardedEliminationCurrentStepWitness_mono_support_of_boundedSource hP hCD
      hStep⟩

/-- Agreement is needed only at the actual recursive reads. A binder's
read is its body (three second projections), at the successor depth; the
guard is not treated as a recursively compiled source. This is a bridge
for a supplied sparse history, not a claim that this one-step matrix
checks all of that history's rows. -/
theorem boundedInternalSetGuardedEliminationStepWitness_eq_packedAt_of_boundedSource
    [ℒₛₑₜ-function₄[V] E] (hP : IsInternalSetBoundedSourceProduction k E φ)
    {y q p H d C : V}
    (h : V ⊧/![y, q, p, H, d, C] (boundedInternalSetGuardedEliminationStepWitness φ))
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hAgree : ∀ a l, internalSetGuardedEliminationRead a l p d →
      (H ‘ a) ‘ l = internalSetGuardedEliminationPackedAt E q l a) :
    y = internalSetGuardedEliminationPackedAt E q d p := by
  obtain ⟨hd, hy⟩ := boundedInternalSetGuardedEliminationStepWitness_sound_of_boundedSource hP h
  exact hy.trans (internalSetGuardedEliminationPackedAt_eq_of_read_agreement E hp hd hAgree).symm

private theorem p1_guarded_production_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

/-- Actual packed-seed completeness retains sourceHF and the ordinary
data-tailHF bound. It does not require HF of the seed or its hole marker,
does not assume an externally standard finite arity, and does not collect
the complete omega-indexed table. The actual current mapHF is obtained
from the native state certificate. Recursive values and the binder body's
grammar are explicit premises rather than inferred from outputHF. -/
theorem internalSetGuardedEliminationStep_complete_of_reads_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {s X n t q p H d : V}
    (hSeed : q = internalSetGuardedEliminationSeed s X n t)
    (hTail : kpair.π₂ q ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X) (internalSetGuardedEliminationContextAt q d) p)
    (hpHF : p ∈ cumulativeHierarchy (ω : V))
    (hb : internalSetGuardedEliminationTermsAt q d ∈
      internalSetTerms X (internalSetGuardedEliminationContextAt q d) ^ k)
    (hReadHF : ∀ a l, internalSetGuardedEliminationRead a l p d →
      (H ‘ a) ‘ l ∈ cumulativeHierarchy (ω : V))
    (hBody : (kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) →
      IsInternalBoundedFormula X (succ (internalSetGuardedEliminationContextAt q d))
        ((H ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d))) :
    internalSetGuardedEliminationStepAt E q p H d ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetGuardedEliminationStepAt E q p H d, q, p, H, d, C]
          (boundedInternalSetGuardedEliminationStepWitness φ) := by
  let N := internalSetGuardedEliminationContextAt q d
  let b := internalSetGuardedEliminationTermsAt q d
  obtain ⟨hN, hbHF, CS, hCS, hState⟩ := internalSetGuardedState_complete hTail hd
  have hsEq : kpair.π₁ q = s := by
    simp only [hSeed, internalSetGuardedEliminationSeed, kpair.π₁_kpair]
  have hXEq : kpair.π₁ (kpair.π₂ q) = X := by
    simp only [hSeed, internalSetGuardedEliminationSeed, kpair.π₁_kpair, kpair.π₂_kpair]
  have hX : X ∈ cumulativeHierarchy (ω : V) :=
    hXEq ▸ IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hTail
  have hEq : internalSetGuardedEliminationCurrentStep E s X N b p H d =
      internalSetGuardedEliminationStepAt E q p H d := by
    simpa only [hsEq, hXEq] using internalSetGuardedEliminationCurrentStep_eq_stepAt E q p H d
  obtain ⟨hOutput, CT, hCT, hStep⟩ :=
    internalSetGuardedEliminationCurrentStep_complete_of_reads_of_boundedSource hP hX hp hpHF hd
      hb hbHF hReadHF hBody
  rw [hEq] at hOutput hStep
  let values : Fin 4 → V := ![kpair.π₂ q, X, N, b]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hTail, hX, hN, hbHF, fun i ↦ Fin.elim0 i⟩
  let C := (CS ∪ CT) ∪ quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCS hCT)
      (p1_guarded_production_finite_hf values hValues)
  have hCSSub : CS ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))
  have hCTSub : CT ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have hMem (i : Fin 4) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hPair : q = ⟨s, kpair.π₂ q⟩ₖ := by
    simp only [hSeed, internalSetGuardedEliminationSeed, kpair.π₂_kpair]
  have hA : ({s} : V) ∈ q := by
    rw [hPair]
    simp [kpair]
  refine ⟨hOutput, C, hC, ?_⟩
  apply (eval_boundedInternalSetGuardedEliminationStepWitness_iff φ
    ![internalSetGuardedEliminationStepAt E q p H d, q, p, H, d, C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨{s}, hA, s, mem_singleton_iff.mpr rfl, kpair.π₂ q, hMem 0, X, hMem 1,
    N, hMem 2, b, hMem 3, hPair, hXEq.symm,
    boundedInternalSetGuardedStateWitness_mono_support hCSSub hState,
    boundedInternalSetGuardedEliminationCurrentStepWitness_mono_support_of_boundedSource hP
      hCTSub hStep⟩

theorem internalSetGuardedEliminationStep_eq_iff_hf_bounded_certificate_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {s X n t q p H d : V}
    (hSeed : q = internalSetGuardedEliminationSeed s X n t)
    (hTail : kpair.π₂ q ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X) (internalSetGuardedEliminationContextAt q d) p)
    (hpHF : p ∈ cumulativeHierarchy (ω : V))
    (hb : internalSetGuardedEliminationTermsAt q d ∈
      internalSetTerms X (internalSetGuardedEliminationContextAt q d) ^ k)
    (hReadHF : ∀ a l, internalSetGuardedEliminationRead a l p d →
      (H ‘ a) ‘ l ∈ cumulativeHierarchy (ω : V))
    (hBody : (kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) →
      IsInternalBoundedFormula X (succ (internalSetGuardedEliminationContextAt q d))
        ((H ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d))) (y : V) :
    y = internalSetGuardedEliminationStepAt E q p H d ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, q, p, H, d, C] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  constructor
  · rintro rfl
    exact (internalSetGuardedEliminationStep_complete_of_reads_of_boundedSource hP hSeed hTail hd
      hp hpHF hb hReadHF hBody).2
  · rintro ⟨_C, _hC, h⟩
    exact (boundedInternalSetGuardedEliminationStepWitness_sound_of_boundedSource hP h).2

/-- The only transfer used is the proved absoluteness of this literal
membership-bounded matrix. No local ZF or blanket Sigma-one transfer is
assumed, and the carrier need not contain HF for soundness. -/
theorem evalInSet_internalSetGuardedEliminationStepVerifier_sound_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {M : V} (hM : IsTransitive M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetGuardedEliminationStepVerifier φ) →
      e 4 ∈ (ω : V) ∧ e 0 = internalSetGuardedEliminationStepAt E (e 1) (e 2) (e 3) (e 4) := by
  intro h
  simp only [internalSetGuardedEliminationStepVerifier, evalInSet_exs_iff] at h
  obtain ⟨C, hC, hBody⟩ := h
  have hEnv : ∀ i, (C :> e) i ∈ M := Fin.cases hC he
  have hBounded :=
    (boundedInternalSetGuardedEliminationStepWitness_membershipBounded hP.bounded).subst
    (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mp hBody
  rw [Semiformula.eval_substs] at hActual
  have hArgs : Semiterm.val (C :> e) Empty.elim ∘
      (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6) =
      ![e 0, e 1, e 2, e 3, e 4, C] := by
    funext i
    fin_cases i <;> rfl
  rw [hArgs] at hActual
  exact boundedInternalSetGuardedEliminationStepWitness_sound_of_boundedSource hP hActual

/-- HF inclusion supplies the actual local certificate. Only that
membership-bounded matrix is transferred; the transitive carrier is not
required to model ZF or to be a particular hierarchy stage. This statement
is one-step exactness under the explicit actual packed-seed and read guards. -/
theorem evalInSet_internalSetGuardedEliminationStepVerifier_of_hf_subset_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {M s X n t : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M)
    (hSeed : e 1 = internalSetGuardedEliminationSeed s X n t)
    (hTail : kpair.π₂ (e 1) ∈ cumulativeHierarchy (ω : V)) (hd : e 4 ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (e 1) (e 4)) (e 2))
    (hpHF : e 2 ∈ cumulativeHierarchy (ω : V))
    (hb : internalSetGuardedEliminationTermsAt (e 1) (e 4) ∈
      internalSetTerms X (internalSetGuardedEliminationContextAt (e 1) (e 4)) ^ k)
    (hReadHF : ∀ a l, internalSetGuardedEliminationRead a l (e 2) (e 4) →
      ((e 3) ‘ a) ‘ l ∈ cumulativeHierarchy (ω : V))
    (hBody : (kpair.π₁ (e 2) = (6 : V) ∨ kpair.π₁ (e 2) = (7 : V)) →
      IsInternalBoundedFormula X (succ (internalSetGuardedEliminationContextAt (e 1) (e 4)))
        (((e 3) ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ (e 2))))) ‘ (succ (e 4)))) :
    evalInSet M e Empty.elim (internalSetGuardedEliminationStepVerifier φ) ↔
      e 0 = internalSetGuardedEliminationStepAt E (e 1) (e 2) (e 3) (e 4) := by
  constructor
  · intro h
    exact (evalInSet_internalSetGuardedEliminationStepVerifier_sound_of_boundedSource hP hM e he
      h).2
  · intro hy
    obtain ⟨C, hC, hAccept⟩ :=
      (internalSetGuardedEliminationStep_eq_iff_hf_bounded_certificate_of_boundedSource hP hSeed
        hTail hd hp hpHF
        hb hReadHF hBody (e 0)).mp hy
    have hActual : V ⊧/(C :> e)
        ((boundedInternalSetGuardedEliminationStepWitness φ).subst ![#1, #2, #3, #4, #5, #0]) := by
      rw [Semiformula.eval_substs]
      have hArgs : Semiterm.val (C :> e) Empty.elim ∘
          (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6) =
          ![e 0, e 1, e 2, e 3, e 4, C] := by
        funext i
        fin_cases i <;> rfl
      rw [hArgs]
      exact hAccept
    simp only [internalSetGuardedEliminationStepVerifier, evalInSet_exs_iff]
    refine ⟨C, hHF _ hC, ?_⟩
    have hEnv : ∀ i, (C :> e) i ∈ M := Fin.cases (hHF _ hC) he
    exact (((boundedInternalSetGuardedEliminationStepWitness_membershipBounded hP.bounded).subst
      _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mpr hActual


end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardedHistoryBounded -/

namespace FFL.FirstOrder.SetTheory
section

/-- Literal verification of every actual row of a sparse guarded
computation. Arguments are h, q, A, B, C. The transitive support C bounds
nodes, results, row sets, exact inner domains and local certificates.
The seed q is a parameter, not a member of C. No source grammar or HF
test is hidden here, and an empty history may have an arbitrary seed.
Native-natural indices are supplied by the accepted one-step matrix,
rather than checked a second time by an independent natural-number test. -/
def boundedInternalSetGuardedHistory (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 5 :=
  IsTransitive.dfn.subst ![#4] ⋏
    isSubsetOf.subst ![#2, #4] ⋏ isSubsetOf.subst ![#3, #4] ⋏
    boundedIndexedFunctionGraph #0 #2 #3 #4 ⋏
    membershipBall #2 (membershipBall #5 (membershipBall #6
      ((boundedPairMemGraph #3 #2 #1 ⋏ boundedDomainGraph #0 #1) 🡒
        membershipBall #0
          (boundedInternalSetGuardedReadClosed.subst ![#4, #3, #0, #8] ⋏
            membershipBall #7
              (boundedPairMemGraph #3 #1 #0 🡒
                (boundedInternalSetGuardedEliminationStepWitness φ).subst ![#0, #6, #4, #5, #1,
                  #9])))))

theorem boundedInternalSetGuardedHistory_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetGuardedHistory φ) :=
  .and (isTransitive_membershipBounded.subst _)
    (.and (isSubsetOf_membershipBounded.subst _)
      (.and (isSubsetOf_membershipBounded.subst _)
        (.and (boundedIndexedFunctionGraph_membershipBounded _ _ _ _)
          (.ball #2 (.ball #5 (.ball #6
            ((IsMembershipBounded.and (boundedPairMemGraph_membershipBounded _ _ _)
              (boundedDomainGraph_membershipBounded _ _)).imp
              (.ball #0 (.and (boundedInternalSetGuardedReadClosed_membershipBounded.subst _)
                (.ball #7 ((boundedPairMemGraph_membershipBounded _ _ _).imp
                  ((boundedInternalSetGuardedEliminationStepWitness_membershipBounded hφ).subst
                    _))))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetGuardedHistory_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetGuardedHistory φ) ↔
      IsTransitive (e 4) ∧ e 2 ⊆ e 4 ∧ e 3 ⊆ e 4 ∧
        (V ⊧/![e 0, e 2, e 3, e 4] boundedIndexedFunction) ∧
        ∀ p ∈ e 2, ∀ r ∈ e 4, ∀ D ∈ e 4, ⟨p, r⟩ₖ ∈ e 0 → D = domain r →
          ∀ d ∈ D, (V ⊧/![e 0, p, d, e 4] boundedInternalSetGuardedReadClosed) ∧
            ∀ y ∈ e 3, ⟨d, y⟩ₖ ∈ r →
              V ⊧/![y, e 1, p, e 0, d,
                e 4] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  have hTrans : V ⊧/e (IsTransitive.dfn.subst ![#4]) ↔ IsTransitive (e 4) := by simp
  have hA : V ⊧/e (isSubsetOf.subst ![#2, #4]) ↔ e 2 ⊆ e 4 := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val e Empty.elim ∘ (![#2, #4] : Fin 2 → Semiterm ℒₛₑₜ Empty 5) =
        ![e 2, e 4] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
    simp
  have hB : V ⊧/e (isSubsetOf.subst ![#3, #4]) ↔ e 3 ⊆ e 4 := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val e Empty.elim ∘ (![#3, #4] : Fin 2 → Semiterm ℒₛₑₜ Empty 5) =
        ![e 3, e 4] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
    simp
  have hIndexed : V ⊧/e (boundedIndexedFunctionGraph #0 #2 #3 #4) ↔
      V ⊧/![e 0, e 2, e 3, e 4] boundedIndexedFunction := by
    simp only [eval_boundedIndexedFunctionGraph_iff, eval_boundedIndexedFunction_iff,
      Semiterm.val_bvar, Matrix.cons_val]
  have hRead (ρ : Fin 9 → V) :
      V ⊧/ρ (boundedInternalSetGuardedReadClosed.subst ![#4, #3, #0, #8]) ↔
        V ⊧/![ρ 4, ρ 3, ρ 0, ρ 8] boundedInternalSetGuardedReadClosed := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘ (![#4, #3, #0, #8] : Fin 4 → Semiterm ℒₛₑₜ Empty 9) =
        ![ρ 4, ρ 3, ρ 0, ρ 8] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hStep (ρ : Fin 10 → V) :
      V ⊧/ρ ((boundedInternalSetGuardedEliminationStepWitness φ).subst ![#0, #6, #4, #5, #1, #9]) ↔
        V ⊧/![ρ 0, ρ 6, ρ 4, ρ 5, ρ 1,
          ρ 9] (boundedInternalSetGuardedEliminationStepWitness φ) := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#0, #6, #4, #5, #1, #9] : Fin 6 → Semiterm ℒₛₑₜ Empty 10) =
        ![ρ 0, ρ 6, ρ 4, ρ 5, ρ 1, ρ 9] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetGuardedHistory, LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.and_eq,
      LogicalConnective.Prop.arrow_eq, and_imp,
    eval_membershipBall, Semiterm.val_bvar, Matrix.cons_val, eval_boundedPairMemGraph_iff,
    eval_boundedDomainGraph_iff, hTrans, hA, hB, hIndexed, hRead, hStep]

attribute [local irreducible] boundedInternalSetGuardedHistory

/-- Local certificate extraction uses actual outer and inner rows.
It needs neither enumerator soundness nor HF of any support or input. -/
theorem boundedInternalSetGuardedHistory_local {φ : Semisentence ℒₛₑₜ 6}
    {h q A B C p d : V}
    (hAccept : V ⊧/![h, q, A, B, C] (boundedInternalSetGuardedHistory φ))
    (hp : p ∈ A) (hd : d ∈ domain (h ‘ p)) :
    (V ⊧/![p, d, C] boundedInternalSetGuardedReadSupport) ∧
      V ⊧/![(h ‘ p) ‘ d, q, p, h, d, C] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  obtain ⟨_hTrans, _hAC, _hBC, hIndexed, hRows⟩ :=
    (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hIndexed).1
  obtain ⟨r, hr, D, hD, y, hy, hpr, hDom, hdy, hValue⟩ := boundedIndexedFunction_pair hIndexed hp hd
  have hrEq : h ‘ p = r := value_eq_of_kpair_mem hOuter hpr
  have hdD : d ∈ D := by simpa only [hDom, ← hrEq] using hd
  obtain ⟨hRead, hSteps⟩ := hRows p hp r hr D hD hpr hDom d hdD
  have hSupport := ((eval_boundedInternalSetGuardedReadClosed_iff _).mp hRead).1
  exact ⟨hSupport, hValue ▸ hSteps y hy hdy⟩

variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

/-- Raw soundness is an actual sparse recurrence and native depth
statement, with no HF, grammar, semantic-enumerator or seed-shape premise.
This is not yet an equality with the reference native recursion. -/
theorem boundedInternalSetGuardedHistory_sound_raw
    (hP : IsInternalSetEnumeratorProduction k E φ) {h q A B C : V}
    (hAccept : V ⊧/![h, q, A, B, C] (boundedInternalSetGuardedHistory φ)) :
    IsIndexedLocalRecursionGraph internalSetGuardedEliminationRead
      (internalSetGuardedEliminationStepAt E q) h ∧
      ∀ p ∈ domain h, domain (h ‘ p) ⊆ (ω : V) := by
  obtain ⟨hTrans, _hAC, _hBC, hIndexed, hRows⟩ :=
    (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hIndexed).1
  have hDomain : domain h = A := domain_eq_of_mem_function hOuter
  have hAt (p : V) (hp : p ∈ A) (d : V) (hd : d ∈ domain (h ‘ p)) :
      d ∈ (ω : V) ∧
        (∀ a l, internalSetGuardedEliminationRead a l p d →
          a ∈ domain h ∧ l ∈ domain (h ‘ a)) ∧
        ⟨d, internalSetGuardedEliminationStepAt E q p h d⟩ₖ ∈ h ‘ p := by
    obtain ⟨r, hr, D, hD, y, hy, hpr, hDom, hdy, _hValue⟩ :=
      boundedIndexedFunction_pair hIndexed hp hd
    have hrEq : h ‘ p = r := value_eq_of_kpair_mem hOuter hpr
    have hdD : d ∈ D := by simpa only [hDom, ← hrEq] using hd
    obtain ⟨hRead, hSteps⟩ := hRows p hp r hr D hD hpr hDom d hdD
    have hdC : d ∈ C := hTrans.transitive D hD d hdD
    obtain ⟨hdNat, hStep⟩ :=
      boundedInternalSetGuardedEliminationStepWitness_sound hP (hSteps y hy hdy)
    exact ⟨hdNat, boundedInternalSetGuardedReadClosed_sound hOuter hdC hRead,
      hrEq.symm ▸ (hStep ▸ hdy)⟩
  refine ⟨⟨IsFunction.of_mem hOuter, ?_⟩, ?_⟩
  · intro p hp
    have hpA : p ∈ A := hDomain ▸ hp
    refine ⟨IsFunction.of_mem (boundedIndexedFunction_row hIndexed hpA).2.2, ?_⟩
    intro d hd
    exact (hAt p hpA d hd).2
  · intro p hp d hd
    exact (hAt p (hDomain ▸ hp) d hd).1

/-- HF of the support supplies HF of the actual source-node domain.
The seed remains outside this bound and need not itself be HF. -/
theorem boundedInternalSetGuardedHistory_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {h q A B C : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hAccept : V ⊧/![h, q, A, B, C] (boundedInternalSetGuardedHistory φ)) :
    IsInternalSetGuardedEliminationSparseGraph E q h := by
  obtain ⟨_hTrans, hAC, _hBC, hIndexed, _hRows⟩ :=
    (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
  have hDomain : domain h = A :=
    domain_eq_of_mem_function ((eval_boundedIndexedFunction_iff _).mp hIndexed).1
  obtain ⟨hRaw, hNat⟩ := boundedInternalSetGuardedHistory_sound_raw hP hAccept
  refine ⟨hRaw, ?_, hNat⟩
  intro p hp
  exact (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive C hC p (hAC p (hDomain ▸ hp))

/-- A raw sparse graph is accepted once its actual read and step
certificates fit the supplied support. No HF, source grammar, native
standardness or enumerator correctness premise is needed for this direction. -/
theorem boundedInternalSetGuardedHistory_complete {h q A B C : V}
    (hh : IsIndexedLocalRecursionGraph internalSetGuardedEliminationRead
      (internalSetGuardedEliminationStepAt E q) h)
    (hIndexed : V ⊧/![h, A, B, C] boundedIndexedFunction)
    (hTrans : IsTransitive C) (hAC : A ⊆ C) (hBC : B ⊆ C)
    (hLocal : ∀ p ∈ A, ∀ d ∈ domain (h ‘ p),
      (V ⊧/![p, d, C] boundedInternalSetGuardedReadSupport) ∧
        V ⊧/![(h ‘ p) ‘ d, q, p, h, d, C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    V ⊧/![h, q, A, B, C] (boundedInternalSetGuardedHistory φ) := by
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hIndexed).1
  have hDomain : domain h = A := domain_eq_of_mem_function hOuter
  apply (eval_boundedInternalSetGuardedHistory_iff φ _).mpr
  refine ⟨hTrans, hAC, hBC, hIndexed, ?_⟩
  intro p hp r _hr D _hD hpr hD d hd
  have hrEq : h ‘ p = r := value_eq_of_kpair_mem hOuter hpr
  have hdRow : d ∈ domain (h ‘ p) := by simpa only [hrEq, ← hD] using hd
  have hpDom : p ∈ domain h := hDomain.symm ▸ hp
  have hRow := (hh.2 p hpDom).2 d hdRow
  obtain ⟨hSupport, hStep⟩ := hLocal p hp d hdRow
  refine ⟨boundedInternalSetGuardedReadClosed_complete hOuter hSupport hRow.1, ?_⟩
  intro y _hy hdy
  have hRowFun := (boundedIndexedFunction_row hIndexed hp).2.2
  have hValue : (h ‘ p) ‘ d = y := value_eq_of_kpair_mem hRowFun (hrEq.symm ▸ hdy)
  exact hValue ▸ hStep

theorem boundedInternalSetGuardedHistory_iff
    (hP : IsInternalSetEnumeratorProduction k E φ) (h q A B C : V) :
    (V ⊧/![h, q, A, B, C] (boundedInternalSetGuardedHistory φ)) ↔
      IsTransitive C ∧ A ⊆ C ∧ B ⊆ C ∧
        (V ⊧/![h, A, B, C] boundedIndexedFunction) ∧
        IsIndexedLocalRecursionGraph internalSetGuardedEliminationRead
          (internalSetGuardedEliminationStepAt E q) h ∧
        ∀ p ∈ A, ∀ d ∈ domain (h ‘ p),
          (V ⊧/![p, d, C] boundedInternalSetGuardedReadSupport) ∧
            V ⊧/![(h ‘ p) ‘ d, q, p, h, d,
              C] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  constructor
  · intro hAccept
    obtain ⟨hTrans, hAC, hBC, hIndexed, _hRows⟩ :=
      (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
    exact ⟨hTrans, hAC, hBC, hIndexed, (boundedInternalSetGuardedHistory_sound_raw hP hAccept).1,
      fun p hp d hd ↦ boundedInternalSetGuardedHistory_local hAccept hp hd⟩
  · rintro ⟨hTrans, hAC, hBC, hIndexed, hRaw, hLocal⟩
    exact boundedInternalSetGuardedHistory_complete hRaw hIndexed hTrans hAC hBC hLocal

/-- The checker explicitly requires transitivity, so enlargement must
supply that property for the new support. No HF property is required,
and no arbitrary raw totalized lookup is asserted monotone. -/
theorem boundedInternalSetGuardedHistory_mono_support
    (hP : IsInternalSetEnumeratorProduction k E φ) {h q A B C D : V}
    (hCD : C ⊆ D) (hTransD : IsTransitive D)
    (hAccept : V ⊧/![h, q, A, B, C] (boundedInternalSetGuardedHistory φ)) :
    V ⊧/![h, q, A, B, D] (boundedInternalSetGuardedHistory φ) := by
  obtain ⟨_hTrans, hAC, hBC, hIndexed, _hRows⟩ :=
    (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
  have hIndexedD : V ⊧/![h, A, B, D] boundedIndexedFunction :=
    boundedIndexedFunction_mono_support (subset_refl B) hCD hIndexed
  apply boundedInternalSetGuardedHistory_complete
    (boundedInternalSetGuardedHistory_sound_raw hP hAccept).1 hIndexedD hTransD
    (fun p hp ↦ hCD p (hAC p hp)) (fun y hy ↦ hCD y (hBC y hy))
  intro p hp d hd
  obtain ⟨hSupport, hStep⟩ := boundedInternalSetGuardedHistory_local hAccept hp hd
  exact ⟨boundedInternalSetGuardedReadSupport_mono hCD hSupport,
    boundedInternalSetGuardedEliminationStepWitness_mono_support hP hCD hStep⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardedHistoryTyped -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every actual stored source row is typed at its own native depth.
This predicate does not impose typing at absent node/depth pairs. -/
def IsInternalSetGuardedEliminationTypedHistory (Y seed h : V) : Prop :=
  ∀ p ∈ domain h, ∀ d ∈ domain (h ‘ p),
    IsInternalBoundedFormula Y (internalSetGuardedEliminationContextAt seed d) p

variable (E : V → V → V → V → V) [ℒₛₑₜ-function₄[V] E]

/-- The actual reference computation restricted to a supplied requested
pair domain. No semantic witness or complete omega-indexed row is selected.
Typing and dependency closure are hypotheses of the subsequent theorems,
not modifications of this deterministic native restriction. -/
noncomputable def internalSetGuardedEliminationTypedRestriction (seed D : V) : V :=
  indexedLocalRecursionRestriction
    (fun p d ↦ internalSetGuardedEliminationPackedAt E seed d p)
    (Language.DefinableFunction₃.comp (F := internalSetGuardedEliminationPackedAt E)
      (.const seed) (.projection 1) (.projection 0)) D

theorem internalSetGuardedEliminationTypedRestriction_domain (seed D : V) :
    domain (internalSetGuardedEliminationTypedRestriction E seed D) = domain D := by
  unfold internalSetGuardedEliminationTypedRestriction
  exact indexedLocalRecursionRestriction_domain _ _ _

theorem internalSetGuardedEliminationTypedRestriction_row_domain
    {seed D p : V} (hp : p ∈ domain D) :
    domain ((internalSetGuardedEliminationTypedRestriction E seed D) ‘ p) =
      indexedLocalRecursionFiber D p := by
  unfold internalSetGuardedEliminationTypedRestriction
  exact indexedLocalRecursionRestriction_row_domain _ _ hp

theorem internalSetGuardedEliminationTypedRestriction_value
    {seed D p d : V} (hpd : ⟨p, d⟩ₖ ∈ D) :
    ((internalSetGuardedEliminationTypedRestriction E seed D) ‘ p) ‘ d =
      internalSetGuardedEliminationPackedAt E seed d p := by
  unfold internalSetGuardedEliminationTypedRestriction
  exact indexedLocalRecursionRestriction_value _ _ hpd

theorem internalSetGuardedEliminationTypedRestriction_pair
    {seed D p d : V} (hpd : ⟨p, d⟩ₖ ∈ D) :
    ∃ r, ⟨p, r⟩ₖ ∈ internalSetGuardedEliminationTypedRestriction E seed D ∧
      ⟨d, internalSetGuardedEliminationPackedAt E seed d p⟩ₖ ∈ r := by
  unfold internalSetGuardedEliminationTypedRestriction
  exact indexedLocalRecursionRestriction_pair _ _ hpd

/-- Exact fiber domains retain the source typing of every requested pair. -/
theorem internalSetGuardedEliminationTypedRestriction_typed
    {Y seed D : V} (hTyped : IsInternalSetGuardedEliminationTypedDependencyDomain Y seed D) :
    IsInternalSetGuardedEliminationTypedHistory Y seed
      (internalSetGuardedEliminationTypedRestriction E seed D) := by
  intro p hp d hd
  have hpD : p ∈ domain D := (internalSetGuardedEliminationTypedRestriction_domain E seed D) ▸ hp
  have hpd : ⟨p, d⟩ₖ ∈ D := mem_indexedLocalRecursionFiber.mp
    ((internalSetGuardedEliminationTypedRestriction_row_domain E hpD) ▸ hd)
  exact hTyped.2 p d hpd

/-- HF requires both an actual HF pair domain and pointwise HF reference
outputs on that domain. It is not inferred from a support bound. -/
theorem internalSetGuardedEliminationTypedRestriction_mem_cumulativeHierarchy_omega
    {seed D : V} (hD : D ∈ cumulativeHierarchy (ω : V))
    (hValues : ∀ p d, ⟨p, d⟩ₖ ∈ D →
      internalSetGuardedEliminationPackedAt E seed d p ∈ cumulativeHierarchy (ω : V)) :
    internalSetGuardedEliminationTypedRestriction E seed D ∈ cumulativeHierarchy (ω : V) := by
  unfold internalSetGuardedEliminationTypedRestriction
  exact indexedLocalRecursionRestriction_mem_cumulativeHierarchy_omega _ _ hD hValues

/-- Sparse graph soundness depends only on the raw dependency domain;
no semantic correctness of the supplied enumerator is needed. -/
theorem internalSetGuardedEliminationTypedRestriction_sparse
    {seed D : V} (hDom : IsInternalSetGuardedEliminationDependencyDomain D) :
    IsInternalSetGuardedEliminationSparseGraph E seed
      (internalSetGuardedEliminationTypedRestriction E seed D) := by
  let G := fun p d : V ↦ internalSetGuardedEliminationPackedAt E seed d p
  let hG : ℒₛₑₜ-function₂[V] G :=
    Language.DefinableFunction₃.comp (F := internalSetGuardedEliminationPackedAt E)
      (.const seed) (.projection 1) (.projection 0)
  change IsInternalSetGuardedEliminationSparseGraph E seed
    (indexedLocalRecursionRestriction G hG D)
  have hParts {p d : V} (hpd : ⟨p, d⟩ₖ ∈ D) :
      p ∈ cumulativeHierarchy (ω : V) ∧ d ∈ (ω : V) :=
    kpair_mem_iff.mp (hDom.1 _ hpd)
  refine ⟨indexedLocalRecursionRestriction_isGraph _ _ G hG D hDom.2 ?_, ?_, ?_⟩
  · intro p d hpd H hAgree
    exact internalSetGuardedEliminationPackedAt_eq_of_read_agreement E
      (hParts hpd).1 (hParts hpd).2 hAgree
  · intro p hp
    have hpD : p ∈ domain D := (indexedLocalRecursionRestriction_domain G hG D) ▸ hp
    obtain ⟨d, hpd⟩ := mem_domain_iff.mp hpD
    exact (hParts hpd).1
  · intro p hp d hd
    have hpD : p ∈ domain D := (indexedLocalRecursionRestriction_domain G hG D) ▸ hp
    exact (hParts (mem_indexedLocalRecursionFiber.mp
      ((indexedLocalRecursionRestriction_row_domain G hG hpD) ▸ hd))).2

variable {E}
variable {k : V} {F : V → V}

/-- A typed source has an actual HF sparse history whose source typing
is retained on every actual row. The domain is constructed by the prior
fixed Separation trim and the history is the explicit restriction above.
Only pointwise HF ordinary names are needed here, not a marker-HF bound. -/
theorem exists_hf_internalSetGuardedEliminationTypedHistoryAt
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V),
      IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n t) h ∧
      IsInternalSetGuardedEliminationTypedHistory (insert s X) (internalSetGuardedEliminationSeed
        s X n t) h ∧
      ∃ r, ⟨p, r⟩ₖ ∈ h ∧ ⟨d, internalSetGuardedEliminationAt E s X n t d p⟩ₖ ∈ r := by
  obtain ⟨D, hD, hTyped, hRoot⟩ :=
    exists_hf_internalSetGuardedEliminationTypedDependencyDomain hpHF hd hp
  have hValues : ∀ q l, ⟨q, l⟩ₖ ∈ D →
      internalSetGuardedEliminationPackedAt E (internalSetGuardedEliminationSeed s X n t) l q ∈
        cumulativeHierarchy (ω : V) := by
    intro q l hql
    have hl : l ∈ (ω : V) := (kpair_mem_iff.mp (hTyped.1.1 _ hql)).2
    exact internalSetGuardedElimination_mem_cumulativeHierarchy_omegaAt hE hn ht hl
      (hTyped.2 q l hql) hNames
  exact ⟨internalSetGuardedEliminationTypedRestriction E (internalSetGuardedEliminationSeed s X n
    t) D,
    internalSetGuardedEliminationTypedRestriction_mem_cumulativeHierarchy_omega E hD hValues,
    internalSetGuardedEliminationTypedRestriction_sparse E hTyped.1,
    internalSetGuardedEliminationTypedRestriction_typed E hTyped,
    internalSetGuardedEliminationTypedRestriction_pair E hRoot⟩

/-- Every stored output of a typed sparse history has the native bounded
output grammar, without zdef of the semantic operation F. -/
theorem internalSetGuardedEliminationTypedHistory_value_bounded
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t h p d : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hh : IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n
      t) h)
    (hTyped : IsInternalSetGuardedEliminationTypedHistory (insert s X)
      (internalSetGuardedEliminationSeed s X n t) h)
    (hp : p ∈ domain h) (hd : d ∈ domain (h ‘ p)) :
    IsInternalBoundedFormula X
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
      ((h ‘ p) ‘ d) := by
  rw [hh.value_eq hp hd]
  exact internalSetGuardedElimination_boundedAt hE hn ht (hh.2.2 p hp d hd) (hTyped p hp d hd)

/-- The exact per-row guards needed by the one-step production theorem.
Only the actual history is HF; no complete depth table, marker-HF bound,
or current-map-HF assumption is substituted for a typing premise. -/
theorem internalSetGuardedEliminationTypedHistory_row_guards
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t h p d : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hh : IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n
      t) h)
    (hTyped : IsInternalSetGuardedEliminationTypedHistory (insert s X)
      (internalSetGuardedEliminationSeed s X n t) h)
    (hHF : h ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ domain h) (hd : d ∈ domain (h ‘ p)) :
    p ∈ cumulativeHierarchy (ω : V) ∧ d ∈ (ω : V) ∧
      IsInternalBoundedFormula (insert s X)
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p ∧
      internalSetGuardedEliminationTermsAt (internalSetGuardedEliminationSeed s X n t) d ∈
        internalSetTerms X
          (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
            ^ k ∧
      (∀ a l, internalSetGuardedEliminationRead a l p d →
        (h ‘ a) ‘ l ∈ cumulativeHierarchy (ω : V)) ∧
      ((kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) →
        IsInternalSetFormula X
          (succ (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n
            t) d))
          ((h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d))) := by
  have hdNat := hh.2.2 p hp d hd
  refine ⟨hh.2.1 p hp, hdNat, hTyped p hp d hd,
    internalSetGuardedEliminationTermsAt_mem_function hn ht hdNat, ?_, ?_⟩
  · intro a l _hRead
    exact IsOrdinal.ω.value_mem_cumulativeHierarchy
      (IsOrdinal.ω.value_mem_cumulativeHierarchy hHF a) l
  · intro hTag
    have hRead : internalSetGuardedEliminationRead
        (kpair.π₂ (kpair.π₂ (kpair.π₂ p))) (succ d) p d :=
      Or.inr ⟨hTag, rfl, rfl⟩
    obtain ⟨hChild, hNext⟩ := ((hh.1.2 p hp).2 d hd).1 _ _ hRead
    have hFull := (internalSetGuardedEliminationTypedHistory_value_bounded hE hn ht hh hTyped
      hChild hNext).formula
    rw [internalSetGuardedEliminationContextAt_succ _ hdNat] at hFull
    exact hFull

/-- One actual HF typed sparse history carries an HF local step
certificate at every actual row. SourceHF and read-value typing are
derived from the retained typed domain, never from mere supportHF.
The data-tailHF premise may bound X, n, t without bounding the hole marker. -/
theorem exists_hf_internalSetGuardedHistory_row_certificates
    {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V),
      IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n t) h ∧
      (∃ r, ⟨p, r⟩ₖ ∈ h ∧ ⟨d, internalSetGuardedEliminationAt E s X n t d p⟩ₖ ∈ r) ∧
      ∀ a ∈ domain h, ∀ l ∈ domain (h ‘ a), ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![(h ‘ a) ‘ l, internalSetGuardedEliminationSeed s X n t, a, h, l, C]
          (boundedInternalSetGuardedEliminationStepWitness φ) := by
  obtain ⟨h, hHF, hh, hTyped, hRoot⟩ :=
    exists_hf_internalSetGuardedEliminationTypedHistoryAt hE hn ht hpHF hd hp hNames
  refine ⟨h, hHF, hh, hRoot, ?_⟩
  intro a ha l hl
  obtain ⟨haHF, hlNat, haTyped, hMap, hReadHF, hBody⟩ :=
    internalSetGuardedEliminationTypedHistory_row_guards hE hn ht hh hTyped hHF ha hl
  obtain ⟨_hOutput, C, hC, hAccept⟩ :=
    internalSetGuardedEliminationStep_complete_of_reads hP rfl hTail hlNat haTyped haHF hMap
      hReadHF hBody
  have hValue : (h ‘ a) ‘ l =
      internalSetGuardedEliminationStepAt E (internalSetGuardedEliminationSeed s X n t) a h l :=
    value_eq_of_kpair_mem (hh.1.2 a ha).1.mem_function ((hh.1.2 a ha).2 l hl).2
  exact ⟨C, hC, hValue.symm ▸ hAccept⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardedHistoryBounds -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem guarded_history_eval_definable {n l : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (a : (Fin l → V) → Fin n → V)
    (ha : ∀ i, Language.DefinableFunction ℒₛₑₜ (fun v ↦ a v i)) :
    Language.Definable ℒₛₑₜ (fun v : Fin l → V ↦ V ⊧/(a v) φ) := by
  have hφ : Defined (fun e : Fin n → V ↦ V ⊧/e φ) φ := ⟨fun _ ↦ Iff.rfl⟩
  exact Language.Definable.substitution hφ.to_definable ha

/-- The indexing product also contains unused pairs. They impose no
certificate obligation. The seed is a parameter, not an HF support requirement. -/
private def GuardedHistoryLocalAccepted (φ : Semisentence ℒₛₑₜ 6) (h q A i C : V) : Prop :=
  (kpair.π₁ i ∈ A ∧ kpair.π₂ i ∈ domain (h ‘ (kpair.π₁ i))) →
    (V ⊧/![kpair.π₁ i, kpair.π₂ i, C] boundedInternalSetGuardedReadSupport) ∧
      V ⊧/![(h ‘ (kpair.π₁ i)) ‘ (kpair.π₂ i), q, kpair.π₁ i, h, kpair.π₂ i, C]
        (boundedInternalSetGuardedEliminationStepWitness φ)

private theorem guardedHistoryLocalAccepted_definable (φ : Semisentence ℒₛₑₜ 6) (h q A : V) :
    ℒₛₑₜ-relation[V] (GuardedHistoryLocalAccepted φ h q A) := by
  have hRead : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      V ⊧/![kpair.π₁ (v 0), kpair.π₂ (v 0), v 1] boundedInternalSetGuardedReadSupport) :=
    guarded_history_eval_definable boundedInternalSetGuardedReadSupport
      (fun v ↦ ![kpair.π₁ (v 0), kpair.π₂ (v 0), v 1]) (by
        simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
        exact ⟨by zdef, by zdef, by zdef, fun i ↦ Fin.elim0 i⟩)
  have hStep : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      V ⊧/![(h ‘ (kpair.π₁ (v 0))) ‘ (kpair.π₂ (v 0)), q, kpair.π₁ (v 0), h, kpair.π₂ (v 0), v 1]
        (boundedInternalSetGuardedEliminationStepWitness φ)) :=
    guarded_history_eval_definable (boundedInternalSetGuardedEliminationStepWitness φ)
      (fun v ↦ ![(h ‘ (kpair.π₁ (v 0))) ‘ (kpair.π₂ (v 0)),
        q, kpair.π₁ (v 0), h, kpair.π₂ (v 0), v 1]) (by
          simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
          exact ⟨by zdef, by zdef, by zdef, by zdef,
            by zdef, by zdef, fun i ↦ Fin.elim0 i⟩)
  exact Language.Definable.imp (by zdef) (Language.Definable.and hRead hStep)

private theorem guardedHistoryLocalAccepted_mono {k : V} {E : V → V → V → V → V}
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetEnumeratorProduction k E φ)
    {h q A i C D : V} (hCD : C ⊆ D)
    (hAccept : GuardedHistoryLocalAccepted φ h q A i C) :
    GuardedHistoryLocalAccepted φ h q A i D := by
  intro hActual
  obtain ⟨hRead, hStep⟩ := hAccept hActual
  exact ⟨boundedInternalSetGuardedReadSupport_mono hCD hRead,
    boundedInternalSetGuardedEliminationStepWitness_mono_support hP hCD hStep⟩

/-- Pointwise HF certificates at actual stored rows amalgamate into one
HF support by native finite definable choice. No external enumeration of
native syntax or full omega-indexed table is used. Source, map, read and
binder-body guards are needed by the caller producing the pointwise
certificates; this theorem does not infer them from HF of the output. -/
theorem exists_hf_internalSetGuardedHistoryLocalSupport
    {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetEnumeratorProduction k E φ) {q h : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E q h)
    (hHF : h ∈ cumulativeHierarchy (ω : V))
    (hLocal : ∀ p ∈ domain h, ∀ d ∈ domain (h ‘ p),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![(h ‘ p) ‘ d, q, p, h, d, C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      ∀ p ∈ domain h, ∀ d ∈ domain (h ‘ p),
        (V ⊧/![p, d, C] boundedInternalSetGuardedReadSupport) ∧
          V ⊧/![(h ‘ p) ‘ d, q, p, h, d,
            C] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  let A := domain h
  -- This existing index-bound operation is generic in the nested history.
  let D := A ×ˢ internalSetSubstHistoryIndexBound h
  have hD : D ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
      (IsOrdinal.ω.domain_mem_cumulativeHierarchy hHF)
      (internalSetSubstHistoryIndexBound_mem_cumulativeHierarchy_omega hHF)
  have hTotal : ∀ i ∈ D, ∃ C ∈ cumulativeHierarchy (ω : V),
      GuardedHistoryLocalAccepted φ h q A i C := by
    intro i _hi
    classical
    by_cases hActual : kpair.π₁ i ∈ A ∧ kpair.π₂ i ∈ domain (h ‘ (kpair.π₁ i))
    · have hp : kpair.π₁ i ∈ cumulativeHierarchy (ω : V) := hh.2.1 _ hActual.1
      have hd : kpair.π₂ i ∈ (ω : V) := hh.2.2 _ hActual.1 _ hActual.2
      obtain ⟨R, hR, hRead⟩ := exists_hf_boundedInternalSetGuardedReadSupport hp
        (mem_cumulativeHierarchy_omega_of_mem_omega hd)
      obtain ⟨S, hS, hStep⟩ := hLocal _ hActual.1 _ hActual.2
      refine ⟨R ∪ S, isLimitOrdinal_omega.union_mem_cumulativeHierarchy hR hS, ?_⟩
      intro _hActual
      exact ⟨boundedInternalSetGuardedReadSupport_mono
        (fun x hx ↦ mem_union_iff.mpr (.inl hx)) hRead,
        boundedInternalSetGuardedEliminationStepWitness_mono_support hP
          (fun x hx ↦ mem_union_iff.mpr (.inr hx)) hStep⟩
    · exact ⟨∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy, fun hi ↦ (hActual hi).elim⟩
  obtain ⟨C, hC, hAll⟩ := exists_hf_common_support (GuardedHistoryLocalAccepted φ h q A)
    (guardedHistoryLocalAccepted_definable φ h q A) (isFinite_of_mem_cumulativeHierarchy_omega hD)
    (fun _ _ _ _ hCD hAccept ↦ guardedHistoryLocalAccepted_mono hP hCD hAccept) hTotal
  refine ⟨C, hC, ?_⟩
  intro p hp d hd
  have hPair : ⟨p, d⟩ₖ ∈ D :=
    kpair_mem_iff.mpr ⟨hp, mem_internalSetSubstHistoryIndexBound hh.1.1 hp hd⟩
  have hAccepted := hAll ⟨p, d⟩ₖ hPair
  have hGuard : kpair.π₁ ⟨p, d⟩ₖ ∈ A ∧
      kpair.π₂ ⟨p, d⟩ₖ ∈ domain (h ‘ (kpair.π₁ ⟨p, d⟩ₖ)) := by
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using And.intro hp hd
  simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hAccepted hGuard

/-- A supplied HF sparse graph with actual HF one-step certificates has
a literal whole-history certificate. The support bounds rows, domains,
read intermediates and all step witnesses, without requiring seed membership. -/
theorem exists_hf_boundedInternalSetGuardedHistory
    {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetEnumeratorProduction k E φ) {q h : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E q h)
    (hHF : h ∈ cumulativeHierarchy (ω : V))
    (hLocal : ∀ p ∈ domain h, ∀ d ∈ domain (h ‘ p),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![(h ‘ p) ‘ d, q, p, h, d, C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![h, q, A, B, C] (boundedInternalSetGuardedHistory φ) := by
  obtain ⟨L, hL, hLocal⟩ := exists_hf_internalSetGuardedHistoryLocalSupport hP hh hHF hLocal
  let A := domain h
  let B := indexedFunctionValuesBound h
  let C₀ := indexedFunctionRowsBound h
  have hA : A ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.domain_mem_cumulativeHierarchy hHF
  have hB : B ∈ cumulativeHierarchy (ω : V) :=
    indexedFunctionValuesBound_mem_cumulativeHierarchy_omega hHF
  have hC₀ : C₀ ∈ cumulativeHierarchy (ω : V) :=
    indexedFunctionRowsBound_mem_cumulativeHierarchy_omega hHF
  let S := ((A ∪ B) ∪ C₀) ∪ L
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB) hC₀) hL
  obtain ⟨C, hC, hTrans, hSC⟩ := exists_hf_transitive_support hS
  have hSC' : S ⊆ C := hTrans.transitive S hSC
  have hAC : A ⊆ C := subset_trans (by intro x hx; simp [S, hx]) hSC'
  have hBC : B ⊆ C := subset_trans (by intro x hx; simp [S, hx]) hSC'
  have hC₀C : C₀ ⊆ C := subset_trans (by intro x hx; simp [S, hx]) hSC'
  have hLC : L ⊆ C := subset_trans (by intro x hx; simp [S, hx]) hSC'
  have hIndexed₀ : V ⊧/![h, A, B, C₀] boundedIndexedFunction :=
    boundedIndexedFunction_canonical hh.1.1 (fun p hp ↦ (hh.1.2 p hp).1)
  have hIndexed : V ⊧/![h, A, B, C] boundedIndexedFunction :=
    boundedIndexedFunction_mono_support (subset_refl B) hC₀C hIndexed₀
  refine ⟨A, hA, B, hB, C, hC, ?_⟩
  apply boundedInternalSetGuardedHistory_complete hh.1 hIndexed hTrans hAC hBC
  intro p hp d hd
  obtain ⟨hRead, hStep⟩ := hLocal p hp d hd
  exact ⟨boundedInternalSetGuardedReadSupport_mono hLC hRead,
    boundedInternalSetGuardedEliminationStepWitness_mono_support hP hLC hStep⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardedHistoryCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Whole sparse-history verification, an actual requested row, and an
HF decoder for the common support. Arguments y, q, p, d, h, A, B, C, c, D, E, f.
The seed remains a parameter and need not be HF. -/
def boundedInternalSetGuardedHistoryOutputCore (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 12 :=
  (boundedInternalSetGuardedHistory φ).subst ![#4, #1, #5, #6, #7] ⋏
    boundedHFDecodeWitness.subst ![#7, #8, #9, #10, #11] ⋏
      membershipBex #7 (boundedPairMemGraph #5 #3 #0 ⋏ boundedPairMemGraph #0 #4 #1)

theorem boundedInternalSetGuardedHistoryOutputCore_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetGuardedHistoryOutputCore φ) :=
  .and ((boundedInternalSetGuardedHistory_membershipBounded hφ).subst _)
    (.and (boundedHFDecodeWitness_membershipBounded.subst _)
      (.bex #7 (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (boundedPairMemGraph_membershipBounded _ _ _))))

/-- All eight actual histories/support/decoder auxiliaries are bounded
by W. Only the leading support W in the verifier is unrestricted. -/
def boundedInternalSetGuardedHistoryOutputWitness (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (membershipBex #8 (membershipBex #9 (membershipBex #10 (membershipBex #11
      ((boundedInternalSetGuardedHistoryOutputCore φ).subst
        ![#8, #9, #10, #11, #7, #6, #5, #4, #3, #2, #1, #0]))))))))

theorem boundedInternalSetGuardedHistoryOutputWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetGuardedHistoryOutputWitness φ) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11
    ((boundedInternalSetGuardedHistoryOutputCore_membershipBounded hφ).subst _))))))))

/-- A literal Sigma-one verifier for a requested whole sparse computation. -/
def internalSetGuardedHistoryOutputVerifier (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 4 :=
  ∃¹ (boundedInternalSetGuardedHistoryOutputWitness φ).subst ![#1, #2, #3, #4, #0]

theorem internalSetGuardedHistoryOutputVerifier_sigmaOne
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsLevyFormula 𝚺 1 (internalSetGuardedHistoryOutputVerifier φ) :=
  (IsLevyFormula.of_bounded 𝚷
    ((boundedInternalSetGuardedHistoryOutputWitness_membershipBounded hφ).subst _)).sigma

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem p5_val_terms_cons {ξ : Type*} {n j : ℕ} (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiterm.val e ε ∘ (t :> v) = (t.val e ε :> Semiterm.val e ε ∘ v) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem p5_val_terms_empty {ξ : Type*} {n : ℕ} (e : Fin n → V) (ε : ξ → V) :
    Semiterm.val e ε ∘ (![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalSetGuardedHistoryOutputCore_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 12 → V) :
    V ⊧/e (boundedInternalSetGuardedHistoryOutputCore φ) ↔
      (V ⊧/![e 4, e 1, e 5, e 6, e 7] (boundedInternalSetGuardedHistory φ)) ∧
        (V ⊧/![e 7, e 8, e 9, e 10, e 11] boundedHFDecodeWitness) ∧
          ∃ r ∈ e 7, ⟨e 2, r⟩ₖ ∈ e 4 ∧ ⟨e 3, e 0⟩ₖ ∈ r := by
  simp only [boundedInternalSetGuardedHistoryOutputCore,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    Semiformula.eval_substs, eval_membershipBex, eval_boundedPairMemGraph_iff,
    Semiterm.val_bvar, Matrix.cons_val, p5_val_terms_cons, p5_val_terms_empty]

attribute [local irreducible] boundedInternalSetGuardedHistoryOutputCore

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetGuardedHistoryOutputWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetGuardedHistoryOutputWitness φ) ↔
      ∃ h ∈ e 4, ∃ A ∈ e 4, ∃ B ∈ e 4, ∃ C ∈ e 4,
        ∃ c ∈ e 4, ∃ D ∈ e 4, ∃ E ∈ e 4, ∃ f ∈ e 4,
          V ⊧/![e 0, e 1, e 2, e 3, h, A, B, C, c, D, E, f]
            (boundedInternalSetGuardedHistoryOutputCore φ) := by
  simp only [boundedInternalSetGuardedHistoryOutputWitness, eval_membershipBex,
    Semiformula.eval_substs, Semiterm.val_bvar, Matrix.cons_val, p5_val_terms_cons,
      p5_val_terms_empty]

attribute [local irreducible] boundedInternalSetGuardedHistoryOutputWitness

/-- Decoding the actual common support prevents an arbitrary infinite
source from being smuggled into a purported finite computation. Every
requested outer and inner row is checked rather than using a default lookup. -/
theorem boundedInternalSetGuardedHistoryOutputCore_sound
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetEnumeratorProduction k E φ)
    (e : Fin 12 → V)
    (h : V ⊧/e (boundedInternalSetGuardedHistoryOutputCore φ)) :
    e 2 ∈ cumulativeHierarchy (ω : V) ∧ e 3 ∈ (ω : V) ∧
      e 0 = internalSetGuardedEliminationPackedAt E (e 1) (e 3) (e 2) := by
  obtain ⟨hHistory, hHF, r, _hr, hpr, hdy⟩ :=
    (eval_boundedInternalSetGuardedHistoryOutputCore_iff φ e).mp h
  have hSparse := boundedInternalSetGuardedHistory_sound hP
    (boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega hHF) hHistory
  have hp := mem_domain_of_kpair_mem hpr
  have hr : (e 4) ‘ (e 2) = r := value_eq_of_kpair_mem hSparse.1.1.mem_function hpr
  have hd : e 3 ∈ domain ((e 4) ‘ (e 2)) :=
    hr.symm ▸ mem_domain_of_kpair_mem hdy
  exact ⟨hSparse.2.1 _ hp, hSparse.2.2 _ hp _ hd, hSparse.row_pair_eq hpr hdy⟩

theorem boundedInternalSetGuardedHistoryOutputWitness_sound
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetEnumeratorProduction k E φ)
    {y q p d W : V}
    (h : V ⊧/![y, q, p, d, W] (boundedInternalSetGuardedHistoryOutputWitness φ)) :
    p ∈ cumulativeHierarchy (ω : V) ∧ d ∈ (ω : V) ∧
      y = internalSetGuardedEliminationPackedAt E q d p := by
  obtain ⟨h, _hh, A, _hA, B, _hB, C, _hC, c, _hc, D, _hD, Z, _hZ, f, _hf, hCore⟩ :=
    (eval_boundedInternalSetGuardedHistoryOutputWitness_iff φ _).mp h
  exact boundedInternalSetGuardedHistoryOutputCore_sound hP _ hCore

private theorem guarded_history_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

/-- Whole-history existence from actual pointwise productions, without
requiring HF of the seed or its marker. Source/read/body assumptions must
be discharged by the pointwise producer, not inferred from this packaging. -/
theorem exists_hf_boundedInternalSetGuardedHistoryOutputWitness
    {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetEnumeratorProduction k E φ) {y q p d h r : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E q h)
    (hHF : h ∈ cumulativeHierarchy (ω : V))
    (hpr : ⟨p, r⟩ₖ ∈ h) (hdy : ⟨d, y⟩ₖ ∈ r)
    (hLocal : ∀ a ∈ domain h, ∀ l ∈ domain (h ‘ a),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![(h ‘ a) ‘ l, q, a, h, l, C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, q, p, d, W] (boundedInternalSetGuardedHistoryOutputWitness φ) := by
  obtain ⟨A, hA, B, hB, C, hC, hHistory⟩ :=
    exists_hf_boundedInternalSetGuardedHistory hP hh hHF hLocal
  obtain ⟨c, hc, D, hD, Z, hZ, f, hf, hDecode⟩ := exists_hf_boundedHFMembershipWitness hC
  let values : Fin 8 → V := ![h, A, B, C, c, D, Z, f]
  let W := quoteInternalFiniteSet values Finset.univ
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hHF, hA, hB, hC, hc, hD, hZ, hf, fun i ↦ Fin.elim0 i⟩
  have hMem (i : Fin 8) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hIndexed : V ⊧/![h, A, B, C] boundedIndexedFunction :=
    ((eval_boundedInternalSetGuardedHistory_iff φ _).mp hHistory).2.2.2.1
  have hrC : r ∈ C := (boundedIndexedFunction_actual_row hIndexed hpr).2.1
  refine ⟨W, guarded_history_finite_hf values hValues, ?_⟩
  apply (eval_boundedInternalSetGuardedHistoryOutputWitness_iff φ _).mpr
  refine ⟨h, hMem 0, A, hMem 1, B, hMem 2, C, hMem 3, c, hMem 4, D, hMem 5, Z, hMem 6, f, hMem 7,
    ?_⟩
  exact (eval_boundedInternalSetGuardedHistoryOutputCore_iff φ _).mpr
    ⟨hHistory, hDecode, r, hrC, hpr, hdy⟩

/-- Structural soundness transfers only the literal bounded matrix.
It needs actual parameters in a transitive carrier, not local ZF or HF
inclusion in that carrier. Ambient native recursion uses zdef of E. -/
theorem evalInSet_internalSetGuardedHistoryOutputVerifier_sound
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetEnumeratorProduction k E φ)
    {M : V} (hM : IsTransitive M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetGuardedHistoryOutputVerifier φ) →
      e 2 ∈ cumulativeHierarchy (ω : V) ∧ e 3 ∈ (ω : V) ∧
        e 0 = internalSetGuardedEliminationPackedAt E (e 1) (e 3) (e 2) := by
  intro h
  simp only [internalSetGuardedHistoryOutputVerifier, evalInSet_exs_iff] at h
  obtain ⟨W, hW, hBody⟩ := h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hBounded :=
    (boundedInternalSetGuardedHistoryOutputWitness_membershipBounded hP.bounded).subst
    (![#1, #2, #3, #4, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mp hBody
  rw [Semiformula.eval_substs] at hActual
  have hArgs : Semiterm.val (W :> e) Empty.elim ∘
      (![#1, #2, #3, #4, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5) = ![e 0, e 1, e 2, e 3, W] := by
    funext i
    fin_cases i <;> rfl
  rw [hArgs] at hActual
  exact boundedInternalSetGuardedHistoryOutputWitness_sound hP hActual


/-- A typed native source has a whole literal sparse certificate. The
ordinary-data tail is HF; neither the hole marker nor the whole seed is required to be HF.
Definability of E is for ambient native recursion, not syntax selection. -/
theorem internalSetGuardedHistoryOutput_complete
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {F : V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetGuardedEliminationAt E s X n t d p,
        internalSetGuardedEliminationSeed s X n t, p, d, W]
        (boundedInternalSetGuardedHistoryOutputWitness φ) := by
  have hX : X ∈ cumulativeHierarchy (ω : V) := by
    simpa only [internalSetGuardedEliminationSeed, kpair.π₁_kpair, kpair.π₂_kpair] using
      IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hTail
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX
  obtain ⟨h, hHF, hh, ⟨r, hpr, hdy⟩, hRows⟩ :=
    exists_hf_internalSetGuardedHistory_row_certificates hP hE hn ht hTail hpHF hd hp hNames
  exact exists_hf_boundedInternalSetGuardedHistoryOutputWitness hP hh hHF hpr hdy hRows

theorem internalSetGuardedHistoryOutput_eq_iff_hf_bounded_certificate
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {F : V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (y : V) :
    y = internalSetGuardedEliminationAt E s X n t d p ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, internalSetGuardedEliminationSeed s X n t, p, d, W]
          (boundedInternalSetGuardedHistoryOutputWitness φ) := by
  constructor
  · rintro rfl
    exact internalSetGuardedHistoryOutput_complete hP hE hn ht hTail hpHF hd hp
  · rintro ⟨W, _hW, h⟩
    exact (boundedInternalSetGuardedHistoryOutputWitness_sound hP h).2.2

/-- Exact local verification is obtained from the actual HF certificate.
Only a bounded formula is transferred. The carrier may be any transitive
set containing HF and the actual parameters; local ZF is not required. -/
theorem evalInSet_internalSetGuardedHistoryOutputVerifier_of_hf_subset
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {F : V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {M s X n t : V} (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M)
    (hSeed : e 1 = internalSetGuardedEliminationSeed s X n t)
    (hn : n ∈ (ω : V)) (ht : t ∈ internalSetTerms X n ^ k)
    (hTail : kpair.π₂ (e 1) ∈ cumulativeHierarchy (ω : V))
    (hpHF : e 2 ∈ cumulativeHierarchy (ω : V)) (hd : e 3 ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (e 1) (e 3)) (e 2)) :
    evalInSet M e Empty.elim (internalSetGuardedHistoryOutputVerifier φ) ↔
      e 0 = internalSetGuardedEliminationPackedAt E (e 1) (e 3) (e 2) := by
  constructor
  · intro h
    exact (evalInSet_internalSetGuardedHistoryOutputVerifier_sound hP hM e he h).2.2
  · intro hy
    have hTail' : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈
        cumulativeHierarchy (ω : V) := hSeed ▸ hTail
    have hp' : IsInternalBoundedFormula (insert s X)
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) (e
          3)) (e 2) :=
      hSeed ▸ hp
    have hy' : e 0 = internalSetGuardedEliminationAt E s X n t (e 3) (e 2) := by
      simpa only [internalSetGuardedEliminationAt, hSeed] using hy
    obtain ⟨W, hW, hAccept⟩ :=
      (internalSetGuardedHistoryOutput_eq_iff_hf_bounded_certificate hP hE hn ht hTail' hpHF hd
        hp' (e 0)).mp hy'
    rw [← hSeed] at hAccept
    have hActual : V ⊧/(W :> e)
        ((boundedInternalSetGuardedHistoryOutputWitness φ).subst ![#1, #2, #3, #4, #0]) := by
      rw [Semiformula.eval_substs]
      have hArgs : Semiterm.val (W :> e) Empty.elim ∘
          (![#1, #2, #3, #4, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5) = ![e 0, e 1, e 2, e 3, W] := by
        funext i
        fin_cases i <;> rfl
      rw [hArgs]
      exact hAccept
    simp only [internalSetGuardedHistoryOutputVerifier, evalInSet_exs_iff]
    refine ⟨W, hHF _ hW, ?_⟩
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    exact (((boundedInternalSetGuardedHistoryOutputWitness_membershipBounded hP.bounded).subst
      _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mpr hActual

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedHistoryConsumers -/

namespace FFL.FirstOrder.SetTheory
section

/- Literal sparse-history consumers of a bounded-source producer.
   Old matrices and stronger APIs are unchanged. Actual typed child results
   retain bounded grammar; HF never substitutes for that grammar. -/
attribute [local irreducible] boundedInternalSetGuardedHistory
  boundedInternalSetGuardedHistoryOutputCore boundedInternalSetGuardedHistoryOutputWitness
  boundedInternalSetGuardedEliminationStepWitness

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {k : V} {E : V → V → V → V → V} {F : V → V}
variable {φ : Semisentence ℒₛₑₜ 6}

theorem boundedInternalSetGuardedHistory_sound_raw_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {h q A B C : V}
    (hAccept : V ⊧/![h, q, A, B, C] (boundedInternalSetGuardedHistory φ)) :
    IsIndexedLocalRecursionGraph internalSetGuardedEliminationRead
      (internalSetGuardedEliminationStepAt E q) h ∧
      ∀ p ∈ domain h, domain (h ‘ p) ⊆ (ω : V) := by
  obtain ⟨hTrans, _hAC, _hBC, hIndexed, hRows⟩ :=
    (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hIndexed).1
  have hDomain : domain h = A := domain_eq_of_mem_function hOuter
  have hAt (p : V) (hp : p ∈ A) (d : V) (hd : d ∈ domain (h ‘ p)) :
      d ∈ (ω : V) ∧
        (∀ a l, internalSetGuardedEliminationRead a l p d →
          a ∈ domain h ∧ l ∈ domain (h ‘ a)) ∧
        ⟨d, internalSetGuardedEliminationStepAt E q p h d⟩ₖ ∈ h ‘ p := by
    obtain ⟨r, hr, D, hD, y, hy, hpr, hDom, hdy, _hValue⟩ :=
      boundedIndexedFunction_pair hIndexed hp hd
    have hrEq : h ‘ p = r := value_eq_of_kpair_mem hOuter hpr
    have hdD : d ∈ D := by simpa only [hDom, ← hrEq] using hd
    obtain ⟨hRead, hSteps⟩ := hRows p hp r hr D hD hpr hDom d hdD
    have hdC : d ∈ C := hTrans.transitive D hD d hdD
    obtain ⟨hdNat, hStep⟩ :=
      boundedInternalSetGuardedEliminationStepWitness_sound_of_boundedSource hP (hSteps y hy hdy)
    exact ⟨hdNat, boundedInternalSetGuardedReadClosed_sound hOuter hdC hRead,
      hrEq.symm ▸ (hStep ▸ hdy)⟩
  refine ⟨⟨IsFunction.of_mem hOuter, ?_⟩, ?_⟩
  · intro p hp
    have hpA : p ∈ A := hDomain ▸ hp
    refine ⟨IsFunction.of_mem (boundedIndexedFunction_row hIndexed hpA).2.2, ?_⟩
    intro d hd
    exact (hAt p hpA d hd).2
  · intro p hp d hd
    exact (hAt p (hDomain ▸ hp) d hd).1


theorem boundedInternalSetGuardedHistory_sound_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {h q A B C : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hAccept : V ⊧/![h, q, A, B, C] (boundedInternalSetGuardedHistory φ)) :
    IsInternalSetGuardedEliminationSparseGraph E q h := by
  obtain ⟨_hTrans, hAC, _hBC, hIndexed, _hRows⟩ :=
    (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
  have hDomain : domain h = A :=
    domain_eq_of_mem_function ((eval_boundedIndexedFunction_iff _).mp hIndexed).1
  obtain ⟨hRaw, hNat⟩ := boundedInternalSetGuardedHistory_sound_raw_of_boundedSource hP hAccept
  refine ⟨hRaw, ?_, hNat⟩
  intro p hp
  exact (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive C hC p (hAC p (hDomain ▸ hp))


theorem boundedInternalSetGuardedHistory_iff_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (h q A B C : V) :
    (V ⊧/![h, q, A, B, C] (boundedInternalSetGuardedHistory φ)) ↔
      IsTransitive C ∧ A ⊆ C ∧ B ⊆ C ∧
        (V ⊧/![h, A, B, C] boundedIndexedFunction) ∧
        IsIndexedLocalRecursionGraph internalSetGuardedEliminationRead
          (internalSetGuardedEliminationStepAt E q) h ∧
        ∀ p ∈ A, ∀ d ∈ domain (h ‘ p),
          (V ⊧/![p, d, C] boundedInternalSetGuardedReadSupport) ∧
            V ⊧/![(h ‘ p) ‘ d, q, p, h, d,
              C] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  constructor
  · intro hAccept
    obtain ⟨hTrans, hAC, hBC, hIndexed, _hRows⟩ :=
      (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
    exact ⟨hTrans, hAC, hBC, hIndexed,
      (boundedInternalSetGuardedHistory_sound_raw_of_boundedSource hP hAccept).1,
      fun p hp d hd ↦ boundedInternalSetGuardedHistory_local hAccept hp hd⟩
  · rintro ⟨hTrans, hAC, hBC, hIndexed, hRaw, hLocal⟩
    exact boundedInternalSetGuardedHistory_complete hRaw hIndexed hTrans hAC hBC hLocal


theorem boundedInternalSetGuardedHistory_mono_support_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {h q A B C D : V}
    (hCD : C ⊆ D) (hTransD : IsTransitive D)
    (hAccept : V ⊧/![h, q, A, B, C] (boundedInternalSetGuardedHistory φ)) :
    V ⊧/![h, q, A, B, D] (boundedInternalSetGuardedHistory φ) := by
  obtain ⟨_hTrans, hAC, hBC, hIndexed, _hRows⟩ :=
    (eval_boundedInternalSetGuardedHistory_iff φ _).mp hAccept
  have hIndexedD : V ⊧/![h, A, B, D] boundedIndexedFunction :=
    boundedIndexedFunction_mono_support (subset_refl B) hCD hIndexed
  apply boundedInternalSetGuardedHistory_complete
    (boundedInternalSetGuardedHistory_sound_raw_of_boundedSource hP hAccept).1 hIndexedD hTransD
    (fun p hp ↦ hCD p (hAC p hp)) (fun y hy ↦ hCD y (hBC y hy))
  intro p hp d hd
  obtain ⟨hSupport, hStep⟩ := boundedInternalSetGuardedHistory_local hAccept hp hd
  exact ⟨boundedInternalSetGuardedReadSupport_mono hCD hSupport,
    boundedInternalSetGuardedEliminationStepWitness_mono_support_of_boundedSource hP hCD hStep⟩


omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem bounded_history_eval_definable {n l : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (a : (Fin l → V) → Fin n → V)
    (ha : ∀ i, Language.DefinableFunction ℒₛₑₜ (fun v ↦ a v i)) :
    Language.Definable ℒₛₑₜ (fun v : Fin l → V ↦ V ⊧/(a v) φ) := by
  have hφ : Defined (fun e : Fin n → V ↦ V ⊧/e φ) φ := ⟨fun _ ↦ Iff.rfl⟩
  exact Language.Definable.substitution hφ.to_definable ha

/-- The indexing product also contains unused pairs. They impose no
certificate obligation. The seed is a parameter, not an HF support requirement. -/
private def BoundedHistoryLocalAccepted (φ : Semisentence ℒₛₑₜ 6) (h q A i C : V) : Prop :=
  (kpair.π₁ i ∈ A ∧ kpair.π₂ i ∈ domain (h ‘ (kpair.π₁ i))) →
    (V ⊧/![kpair.π₁ i, kpair.π₂ i, C] boundedInternalSetGuardedReadSupport) ∧
      V ⊧/![(h ‘ (kpair.π₁ i)) ‘ (kpair.π₂ i), q, kpair.π₁ i, h, kpair.π₂ i, C]
        (boundedInternalSetGuardedEliminationStepWitness φ)

private theorem boundedHistoryLocalAccepted_definable (φ : Semisentence ℒₛₑₜ 6) (h q A : V) :
    ℒₛₑₜ-relation[V] (BoundedHistoryLocalAccepted φ h q A) := by
  have hRead : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      V ⊧/![kpair.π₁ (v 0), kpair.π₂ (v 0), v 1] boundedInternalSetGuardedReadSupport) :=
    bounded_history_eval_definable boundedInternalSetGuardedReadSupport
      (fun v ↦ ![kpair.π₁ (v 0), kpair.π₂ (v 0), v 1]) (by
        simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
        exact ⟨by zdef, by zdef, by zdef, fun i ↦ Fin.elim0 i⟩)
  have hStep : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      V ⊧/![(h ‘ (kpair.π₁ (v 0))) ‘ (kpair.π₂ (v 0)), q, kpair.π₁ (v 0), h, kpair.π₂ (v 0), v 1]
        (boundedInternalSetGuardedEliminationStepWitness φ)) :=
    bounded_history_eval_definable (boundedInternalSetGuardedEliminationStepWitness φ)
      (fun v ↦ ![(h ‘ (kpair.π₁ (v 0))) ‘ (kpair.π₂ (v 0)),
        q, kpair.π₁ (v 0), h, kpair.π₂ (v 0), v 1]) (by
          simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
          exact ⟨by zdef, by zdef, by zdef, by zdef,
            by zdef, by zdef, fun i ↦ Fin.elim0 i⟩)
  exact Language.Definable.imp (by zdef) (Language.Definable.and hRead hStep)

private theorem boundedHistoryLocalAccepted_mono {k : V} {E : V → V → V → V → V}
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetBoundedSourceProduction k E φ)
    {h q A i C D : V} (hCD : C ⊆ D)
    (hAccept : BoundedHistoryLocalAccepted φ h q A i C) :
    BoundedHistoryLocalAccepted φ h q A i D := by
  intro hActual
  obtain ⟨hRead, hStep⟩ := hAccept hActual
  exact ⟨boundedInternalSetGuardedReadSupport_mono hCD hRead,
    boundedInternalSetGuardedEliminationStepWitness_mono_support_of_boundedSource hP hCD hStep⟩

/-- Pointwise HF certificates at actual stored rows amalgamate into one
HF support by native finite definable choice. No external enumeration of
native syntax or full omega-indexed table is used. Source, map, read and
binder-body guards are needed by the caller producing the pointwise
certificates; this theorem does not infer them from HF of the output. -/
theorem exists_hf_internalSetGuardedHistoryLocalSupport_of_boundedSource
    {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction k E φ) {q h : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E q h)
    (hHF : h ∈ cumulativeHierarchy (ω : V))
    (hLocal : ∀ p ∈ domain h, ∀ d ∈ domain (h ‘ p),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![(h ‘ p) ‘ d, q, p, h, d, C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      ∀ p ∈ domain h, ∀ d ∈ domain (h ‘ p),
        (V ⊧/![p, d, C] boundedInternalSetGuardedReadSupport) ∧
          V ⊧/![(h ‘ p) ‘ d, q, p, h, d,
            C] (boundedInternalSetGuardedEliminationStepWitness φ) := by
  let A := domain h
  -- This existing index-bound operation is generic in the nested history.
  let D := A ×ˢ internalSetSubstHistoryIndexBound h
  have hD : D ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
      (IsOrdinal.ω.domain_mem_cumulativeHierarchy hHF)
      (internalSetSubstHistoryIndexBound_mem_cumulativeHierarchy_omega hHF)
  have hTotal : ∀ i ∈ D, ∃ C ∈ cumulativeHierarchy (ω : V),
      BoundedHistoryLocalAccepted φ h q A i C := by
    intro i _hi
    classical
    by_cases hActual : kpair.π₁ i ∈ A ∧ kpair.π₂ i ∈ domain (h ‘ (kpair.π₁ i))
    · have hp : kpair.π₁ i ∈ cumulativeHierarchy (ω : V) := hh.2.1 _ hActual.1
      have hd : kpair.π₂ i ∈ (ω : V) := hh.2.2 _ hActual.1 _ hActual.2
      obtain ⟨R, hR, hRead⟩ := exists_hf_boundedInternalSetGuardedReadSupport hp
        (mem_cumulativeHierarchy_omega_of_mem_omega hd)
      obtain ⟨S, hS, hStep⟩ := hLocal _ hActual.1 _ hActual.2
      refine ⟨R ∪ S, isLimitOrdinal_omega.union_mem_cumulativeHierarchy hR hS, ?_⟩
      intro _hActual
      exact ⟨boundedInternalSetGuardedReadSupport_mono
        (fun x hx ↦ mem_union_iff.mpr (.inl hx)) hRead,
        boundedInternalSetGuardedEliminationStepWitness_mono_support_of_boundedSource hP
          (fun x hx ↦ mem_union_iff.mpr (.inr hx)) hStep⟩
    · exact ⟨∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy, fun hi ↦ (hActual hi).elim⟩
  obtain ⟨C, hC, hAll⟩ := exists_hf_common_support (BoundedHistoryLocalAccepted φ h q A)
    (boundedHistoryLocalAccepted_definable φ h q A) (isFinite_of_mem_cumulativeHierarchy_omega hD)
    (fun _ _ _ _ hCD hAccept ↦ boundedHistoryLocalAccepted_mono hP hCD hAccept) hTotal
  refine ⟨C, hC, ?_⟩
  intro p hp d hd
  have hPair : ⟨p, d⟩ₖ ∈ D :=
    kpair_mem_iff.mpr ⟨hp, mem_internalSetSubstHistoryIndexBound hh.1.1 hp hd⟩
  have hAccepted := hAll ⟨p, d⟩ₖ hPair
  have hGuard : kpair.π₁ ⟨p, d⟩ₖ ∈ A ∧
      kpair.π₂ ⟨p, d⟩ₖ ∈ domain (h ‘ (kpair.π₁ ⟨p, d⟩ₖ)) := by
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using And.intro hp hd
  simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hAccepted hGuard

/-- A supplied HF sparse graph with actual HF one-step certificates has
a literal whole-history certificate. The support bounds rows, domains,
read intermediates and all step witnesses, without requiring seed membership. -/
theorem exists_hf_boundedInternalSetGuardedHistory_of_boundedSource
    {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction k E φ) {q h : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E q h)
    (hHF : h ∈ cumulativeHierarchy (ω : V))
    (hLocal : ∀ p ∈ domain h, ∀ d ∈ domain (h ‘ p),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![(h ‘ p) ‘ d, q, p, h, d, C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![h, q, A, B, C] (boundedInternalSetGuardedHistory φ) := by
  obtain ⟨L, hL, hLocal⟩ :=
    exists_hf_internalSetGuardedHistoryLocalSupport_of_boundedSource hP hh hHF hLocal
  let A := domain h
  let B := indexedFunctionValuesBound h
  let C₀ := indexedFunctionRowsBound h
  have hA : A ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.domain_mem_cumulativeHierarchy hHF
  have hB : B ∈ cumulativeHierarchy (ω : V) :=
    indexedFunctionValuesBound_mem_cumulativeHierarchy_omega hHF
  have hC₀ : C₀ ∈ cumulativeHierarchy (ω : V) :=
    indexedFunctionRowsBound_mem_cumulativeHierarchy_omega hHF
  let S := ((A ∪ B) ∪ C₀) ∪ L
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB) hC₀) hL
  obtain ⟨C, hC, hTrans, hSC⟩ := exists_hf_transitive_support hS
  have hSC' : S ⊆ C := hTrans.transitive S hSC
  have hAC : A ⊆ C := subset_trans (by intro x hx; simp [S, hx]) hSC'
  have hBC : B ⊆ C := subset_trans (by intro x hx; simp [S, hx]) hSC'
  have hC₀C : C₀ ⊆ C := subset_trans (by intro x hx; simp [S, hx]) hSC'
  have hLC : L ⊆ C := subset_trans (by intro x hx; simp [S, hx]) hSC'
  have hIndexed₀ : V ⊧/![h, A, B, C₀] boundedIndexedFunction :=
    boundedIndexedFunction_canonical hh.1.1 (fun p hp ↦ (hh.1.2 p hp).1)
  have hIndexed : V ⊧/![h, A, B, C] boundedIndexedFunction :=
    boundedIndexedFunction_mono_support (subset_refl B) hC₀C hIndexed₀
  refine ⟨A, hA, B, hB, C, hC, ?_⟩
  apply boundedInternalSetGuardedHistory_complete hh.1 hIndexed hTrans hAC hBC
  intro p hp d hd
  obtain ⟨hRead, hStep⟩ := hLocal p hp d hd
  exact ⟨boundedInternalSetGuardedReadSupport_mono hLC hRead,
    boundedInternalSetGuardedEliminationStepWitness_mono_support_of_boundedSource hP hLC hStep⟩



theorem internalSetGuardedEliminationTypedHistory_row_guards_of_boundedSource
    [ℒₛₑₜ-function₄[V] E]
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t h p d : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hh : IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n
      t) h)
    (hTyped : IsInternalSetGuardedEliminationTypedHistory (insert s X)
      (internalSetGuardedEliminationSeed s X n t) h)
    (hHF : h ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ domain h) (hd : d ∈ domain (h ‘ p)) :
    p ∈ cumulativeHierarchy (ω : V) ∧ d ∈ (ω : V) ∧
      IsInternalBoundedFormula (insert s X)
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p ∧
      internalSetGuardedEliminationTermsAt (internalSetGuardedEliminationSeed s X n t) d ∈
        internalSetTerms X
          (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
            ^ k ∧
      (∀ a l, internalSetGuardedEliminationRead a l p d →
        (h ‘ a) ‘ l ∈ cumulativeHierarchy (ω : V)) ∧
      ((kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) →
        IsInternalBoundedFormula X
          (succ (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n
            t) d))
          ((h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d))) := by
  have hdNat := hh.2.2 p hp d hd
  refine ⟨hh.2.1 p hp, hdNat, hTyped p hp d hd,
    internalSetGuardedEliminationTermsAt_mem_function hn ht hdNat, ?_, ?_⟩
  · intro a l _hRead
    exact IsOrdinal.ω.value_mem_cumulativeHierarchy
      (IsOrdinal.ω.value_mem_cumulativeHierarchy hHF a) l
  · intro hTag
    have hRead : internalSetGuardedEliminationRead
        (kpair.π₂ (kpair.π₂ (kpair.π₂ p))) (succ d) p d :=
      Or.inr ⟨hTag, rfl, rfl⟩
    obtain ⟨hChild, hNext⟩ := ((hh.1.2 p hp).2 d hd).1 _ _ hRead
    have hBounded :=
      internalSetGuardedEliminationTypedHistory_value_bounded hE hn ht hh hTyped hChild hNext
    rw [internalSetGuardedEliminationContextAt_succ _ hdNat] at hBounded
    exact hBounded


theorem exists_hf_internalSetGuardedHistory_row_certificates_of_boundedSource
    [ℒₛₑₜ-function₄[V] E]
    {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V),
      IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n t) h ∧
      (∃ r, ⟨p, r⟩ₖ ∈ h ∧ ⟨d, internalSetGuardedEliminationAt E s X n t d p⟩ₖ ∈ r) ∧
      ∀ a ∈ domain h, ∀ l ∈ domain (h ‘ a), ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![(h ‘ a) ‘ l, internalSetGuardedEliminationSeed s X n t, a, h, l, C]
          (boundedInternalSetGuardedEliminationStepWitness φ) := by
  obtain ⟨h, hHF, hh, hTyped, hRoot⟩ :=
    exists_hf_internalSetGuardedEliminationTypedHistoryAt hE hn ht hpHF hd hp hNames
  refine ⟨h, hHF, hh, hRoot, ?_⟩
  intro a ha l hl
  obtain ⟨haHF, hlNat, haTyped, hMap, hReadHF, hBody⟩ :=
    internalSetGuardedEliminationTypedHistory_row_guards_of_boundedSource hE hn ht hh hTyped hHF
      ha hl
  obtain ⟨_hOutput, C, hC, hAccept⟩ :=
    internalSetGuardedEliminationStep_complete_of_reads_of_boundedSource hP rfl hTail hlNat
      haTyped haHF hMap hReadHF hBody
  have hValue : (h ‘ a) ‘ l =
      internalSetGuardedEliminationStepAt E (internalSetGuardedEliminationSeed s X n t) a h l :=
    value_eq_of_kpair_mem (hh.1.2 a ha).1.mem_function ((hh.1.2 a ha).2 l hl).2
  exact ⟨C, hC, hValue.symm ▸ hAccept⟩


private theorem bounded_history_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

theorem boundedInternalSetGuardedHistoryOutputCore_sound_of_boundedSource
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetBoundedSourceProduction k E φ)
    (e : Fin 12 → V)
    (h : V ⊧/e (boundedInternalSetGuardedHistoryOutputCore φ)) :
    e 2 ∈ cumulativeHierarchy (ω : V) ∧ e 3 ∈ (ω : V) ∧
      e 0 = internalSetGuardedEliminationPackedAt E (e 1) (e 3) (e 2) := by
  obtain ⟨hHistory, hHF, r, _hr, hpr, hdy⟩ :=
    (eval_boundedInternalSetGuardedHistoryOutputCore_iff φ e).mp h
  have hSparse := boundedInternalSetGuardedHistory_sound_of_boundedSource hP
    (boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega hHF) hHistory
  have hp := mem_domain_of_kpair_mem hpr
  have hr : (e 4) ‘ (e 2) = r := value_eq_of_kpair_mem hSparse.1.1.mem_function hpr
  have hd : e 3 ∈ domain ((e 4) ‘ (e 2)) :=
    hr.symm ▸ mem_domain_of_kpair_mem hdy
  exact ⟨hSparse.2.1 _ hp, hSparse.2.2 _ hp _ hd, hSparse.row_pair_eq hpr hdy⟩


theorem boundedInternalSetGuardedHistoryOutputWitness_sound_of_boundedSource
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetBoundedSourceProduction k E φ)
    {y q p d W : V}
    (h : V ⊧/![y, q, p, d, W] (boundedInternalSetGuardedHistoryOutputWitness φ)) :
    p ∈ cumulativeHierarchy (ω : V) ∧ d ∈ (ω : V) ∧
      y = internalSetGuardedEliminationPackedAt E q d p := by
  obtain ⟨h, _hh, A, _hA, B, _hB, C, _hC, c, _hc, D, _hD, Z, _hZ, f, _hf, hCore⟩ :=
    (eval_boundedInternalSetGuardedHistoryOutputWitness_iff φ _).mp h
  exact boundedInternalSetGuardedHistoryOutputCore_sound_of_boundedSource hP _ hCore


theorem exists_hf_boundedInternalSetGuardedHistoryOutputWitness_of_boundedSource
    {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y q p d h r : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E q h)
    (hHF : h ∈ cumulativeHierarchy (ω : V))
    (hpr : ⟨p, r⟩ₖ ∈ h) (hdy : ⟨d, y⟩ₖ ∈ r)
    (hLocal : ∀ a ∈ domain h, ∀ l ∈ domain (h ‘ a),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![(h ‘ a) ‘ l, q, a, h, l, C] (boundedInternalSetGuardedEliminationStepWitness φ)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, q, p, d, W] (boundedInternalSetGuardedHistoryOutputWitness φ) := by
  obtain ⟨A, hA, B, hB, C, hC, hHistory⟩ :=
    exists_hf_boundedInternalSetGuardedHistory_of_boundedSource hP hh hHF hLocal
  obtain ⟨c, hc, D, hD, Z, hZ, f, hf, hDecode⟩ := exists_hf_boundedHFMembershipWitness hC
  let values : Fin 8 → V := ![h, A, B, C, c, D, Z, f]
  let W := quoteInternalFiniteSet values Finset.univ
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hHF, hA, hB, hC, hc, hD, hZ, hf, fun i ↦ Fin.elim0 i⟩
  have hMem (i : Fin 8) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hIndexed : V ⊧/![h, A, B, C] boundedIndexedFunction :=
    ((eval_boundedInternalSetGuardedHistory_iff φ _).mp hHistory).2.2.2.1
  have hrC : r ∈ C := (boundedIndexedFunction_actual_row hIndexed hpr).2.1
  refine ⟨W, bounded_history_finite_hf values hValues, ?_⟩
  apply (eval_boundedInternalSetGuardedHistoryOutputWitness_iff φ _).mpr
  refine ⟨h, hMem 0, A, hMem 1, B, hMem 2, C, hMem 3, c, hMem 4, D, hMem 5, Z, hMem 6, f, hMem 7,
    ?_⟩
  exact (eval_boundedInternalSetGuardedHistoryOutputCore_iff φ _).mpr
    ⟨hHistory, hDecode, r, hrC, hpr, hdy⟩


theorem evalInSet_internalSetGuardedHistoryOutputVerifier_sound_of_boundedSource
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {φ : Semisentence ℒₛₑₜ 6} (hP : IsInternalSetBoundedSourceProduction k E φ)
    {M : V} (hM : IsTransitive M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetGuardedHistoryOutputVerifier φ) →
      e 2 ∈ cumulativeHierarchy (ω : V) ∧ e 3 ∈ (ω : V) ∧
        e 0 = internalSetGuardedEliminationPackedAt E (e 1) (e 3) (e 2) := by
  intro h
  simp only [internalSetGuardedHistoryOutputVerifier, evalInSet_exs_iff] at h
  obtain ⟨W, hW, hBody⟩ := h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hBounded :=
    (boundedInternalSetGuardedHistoryOutputWitness_membershipBounded hP.bounded).subst
    (![#1, #2, #3, #4, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mp hBody
  rw [Semiformula.eval_substs] at hActual
  have hArgs : Semiterm.val (W :> e) Empty.elim ∘
      (![#1, #2, #3, #4, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5) = ![e 0, e 1, e 2, e 3, W] := by
    funext i
    fin_cases i <;> rfl
  rw [hArgs] at hActual
  exact boundedInternalSetGuardedHistoryOutputWitness_sound_of_boundedSource hP hActual



theorem internalSetGuardedHistoryOutput_complete_of_boundedSource
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {F : V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetGuardedEliminationAt E s X n t d p,
        internalSetGuardedEliminationSeed s X n t, p, d, W]
        (boundedInternalSetGuardedHistoryOutputWitness φ) := by
  have hX : X ∈ cumulativeHierarchy (ω : V) := by
    simpa only [internalSetGuardedEliminationSeed, kpair.π₁_kpair, kpair.π₂_kpair] using
      IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hTail
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX
  obtain ⟨h, hHF, hh, ⟨r, hpr, hdy⟩, hRows⟩ :=
    exists_hf_internalSetGuardedHistory_row_certificates_of_boundedSource hP hE hn ht hTail hpHF
      hd hp hNames
  exact exists_hf_boundedInternalSetGuardedHistoryOutputWitness_of_boundedSource hP hh hHF hpr
    hdy hRows


theorem internalSetGuardedHistoryOutput_eq_iff_hf_bounded_certificate_of_boundedSource
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {F : V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hTail : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈ cumulativeHierarchy (ω : V))
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (y : V) :
    y = internalSetGuardedEliminationAt E s X n t d p ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, internalSetGuardedEliminationSeed s X n t, p, d, W]
          (boundedInternalSetGuardedHistoryOutputWitness φ) := by
  constructor
  · rintro rfl
    exact internalSetGuardedHistoryOutput_complete_of_boundedSource hP hE hn ht hTail hpHF hd hp
  · rintro ⟨W, _hW, h⟩
    exact (boundedInternalSetGuardedHistoryOutputWitness_sound_of_boundedSource hP h).2.2


theorem evalInSet_internalSetGuardedHistoryOutputVerifier_of_hf_subset_of_boundedSource
    {k : V} {E : V → V → V → V → V} [ℒₛₑₜ-function₄[V] E]
    {F : V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {M s X n t : V} (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M)
    (hSeed : e 1 = internalSetGuardedEliminationSeed s X n t)
    (hn : n ∈ (ω : V)) (ht : t ∈ internalSetTerms X n ^ k)
    (hTail : kpair.π₂ (e 1) ∈ cumulativeHierarchy (ω : V))
    (hpHF : e 2 ∈ cumulativeHierarchy (ω : V)) (hd : e 3 ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (e 1) (e 3)) (e 2)) :
    evalInSet M e Empty.elim (internalSetGuardedHistoryOutputVerifier φ) ↔
      e 0 = internalSetGuardedEliminationPackedAt E (e 1) (e 3) (e 2) := by
  constructor
  · intro h
    exact (evalInSet_internalSetGuardedHistoryOutputVerifier_sound_of_boundedSource hP hM e he
      h).2.2
  · intro hy
    have hTail' : kpair.π₂ (internalSetGuardedEliminationSeed s X n t) ∈
        cumulativeHierarchy (ω : V) := hSeed ▸ hTail
    have hp' : IsInternalBoundedFormula (insert s X)
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) (e
          3)) (e 2) :=
      hSeed ▸ hp
    have hy' : e 0 = internalSetGuardedEliminationAt E s X n t (e 3) (e 2) := by
      simpa only [internalSetGuardedEliminationAt, hSeed] using hy
    obtain ⟨W, hW, hAccept⟩ :=
      (internalSetGuardedHistoryOutput_eq_iff_hf_bounded_certificate_of_boundedSource hP hE hn ht
        hTail' hpHF hd hp' (e 0)).mp hy'
    rw [← hSeed] at hAccept
    have hActual : V ⊧/(W :> e)
        ((boundedInternalSetGuardedHistoryOutputWitness φ).subst ![#1, #2, #3, #4, #0]) := by
      rw [Semiformula.eval_substs]
      have hArgs : Semiterm.val (W :> e) Empty.elim ∘
          (![#1, #2, #3, #4, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5) = ![e 0, e 1, e 2, e 3, W] := by
        funext i
        fin_cases i <;> rfl
      rw [hArgs]
      exact hAccept
    simp only [internalSetGuardedHistoryOutputVerifier, evalInSet_exs_iff]
    refine ⟨W, hHF _ hW, ?_⟩
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    exact (((boundedInternalSetGuardedHistoryOutputWitness_membershipBounded hP.bounded).subst
      _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mpr hActual

end
end FFL.FirstOrder.SetTheory
