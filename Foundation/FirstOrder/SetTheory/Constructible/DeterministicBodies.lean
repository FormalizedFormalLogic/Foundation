module

public import Foundation.FirstOrder.SetTheory.Constructible.BodyCertificates
public import Foundation.FirstOrder.SetTheory.Constructible.DeterministicEnumeration
public import Foundation.FirstOrder.SetTheory.Constructible.EnumeratorCertificates
public import Foundation.FirstOrder.SetTheory.Constructible.EnumeratorGraphs
public import Foundation.FirstOrder.SetTheory.Constructible.GuardedElimination
public import Foundation.FirstOrder.SetTheory.Constructible.GuardedHistory
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelClosure
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelSyntax
public import Foundation.FirstOrder.SetTheory.Constructible.TermCertificates
public import Foundation.FirstOrder.SetTheory.Provability.BoundedOps
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSyntax
public import Mathlib.Tactic.FinCases

/-!
# Deterministic Body Composition and Supplied Gödel Enumerators

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetDeterministicBodyCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Literal production of the named bound-output body compiler.
Arguments y, X, n, t, p, W. The ten auxiliaries are the enlarged free context,
one, hole code, instantiated source, argument pair, seed tail, seed,
zero, and actual instantiation/guarded certificate supports. Both inner
supports remain literal; no semantic formula witness is selected. -/
def boundedInternalSetDeterministicBodyWitness (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
    (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12
      (membershipBex #13 (membershipBex #14
        (boundedInsertGraph #9 #11 #11 ⋏
          boundedNumeralGraph 1 #8 ⋏ boundedKPairGraph #7 #8 #11 ⋏
            boundedKPairGraph #5 #12 #13 ⋏ boundedKPairGraph #4 #11 #5 ⋏
              boundedKPairGraph #3 #11 #4 ⋏ boundedNumeralGraph 0 #2 ⋏
                boundedInternalSetBodyInstantiationWitness.subst ![#6, #9, #12, #7, #14, #1] ⋏
                  (boundedInternalSetGuardedHistoryOutputWitness φ).subst
                    ![#10, #3, #6, #2, #0]))))))))))

theorem boundedInternalSetDeterministicBodyWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetDeterministicBodyWitness φ) :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12
    (.bex #13 (.bex #14
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedNumeralGraph_membershipBounded _ _)
          (.and (boundedKPairGraph_membershipBounded _ _ _)
            (.and (boundedKPairGraph_membershipBounded _ _ _)
              (.and (boundedKPairGraph_membershipBounded _ _ _)
                (.and (boundedKPairGraph_membershipBounded _ _ _)
                  (.and (boundedNumeralGraph_membershipBounded _ _)
                    (.and (boundedInternalSetBodyInstantiationWitness_membershipBounded.subst _)
                      ((boundedInternalSetGuardedHistoryOutputWitness_membershipBounded hφ).subst
                        _))))))))))))))))))

def internalSetDeterministicBodyVerifier (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 5 :=
  ∃¹ (boundedInternalSetDeterministicBodyWitness φ).subst ![#1, #2, #3, #4, #5, #0]

theorem internalSetDeterministicBodyVerifier_sigmaOne
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsLevyFormula 𝚺 1 (internalSetDeterministicBodyVerifier φ) :=
  (IsLevyFormula.of_bounded 𝚷
    ((boundedInternalSetDeterministicBodyWitness_membershipBounded hφ).subst _)).sigma

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetDeterministicBodyWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetDeterministicBodyWitness φ) ↔
      ∃ Y ∈ e 5, ∃ one ∈ e 5, ∃ hole ∈ e 5, ∃ source ∈ e 5,
        ∃ nt ∈ e 5, ∃ tail ∈ e 5, ∃ seed ∈ e 5, ∃ zero ∈ e 5,
          ∃ WI ∈ e 5, ∃ WG ∈ e 5,
            Y = insert (e 1) (e 1) ∧ one = (1 : V) ∧ hole = ⟨one, e 1⟩ₖ ∧
              nt = ⟨e 2, e 3⟩ₖ ∧ tail = ⟨e 1, nt⟩ₖ ∧ seed = ⟨e 1, tail⟩ₖ ∧ zero = (0 : V) ∧
                (V ⊧/![source, Y, e 2, hole, e 4, WI] boundedInternalSetBodyInstantiationWitness) ∧
                  V ⊧/![e 0, seed, source, zero,
                    WG] (boundedInternalSetGuardedHistoryOutputWitness φ) := by
  have hInst (ρ : Fin 16 → V) :
      V ⊧/ρ (boundedInternalSetBodyInstantiationWitness.subst ![#6, #9, #12, #7, #14, #1]) ↔
        V ⊧/![ρ 6, ρ 9, ρ 12, ρ 7, ρ 14, ρ 1] boundedInternalSetBodyInstantiationWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#6, #9, #12, #7, #14, #1] : Fin 6 → Semiterm ℒₛₑₜ Empty 16) =
        ![ρ 6, ρ 9, ρ 12, ρ 7, ρ 14, ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hGuard (ρ : Fin 16 → V) :
      V ⊧/ρ ((boundedInternalSetGuardedHistoryOutputWitness φ).subst ![#10, #3, #6, #2, #0]) ↔
        V ⊧/![ρ 10, ρ 3, ρ 6, ρ 2, ρ 0] (boundedInternalSetGuardedHistoryOutputWitness φ) := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#10, #3, #6, #2, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 16) =
        ![ρ 10, ρ 3, ρ 6, ρ 2, ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetDeterministicBodyWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar, Matrix.cons_val, hInst, hGuard,
    eval_boundedInsertGraph_iff, eval_boundedNumeralGraph_iff, eval_boundedKPairGraph_iff,
    cast_zero_def, cast_one_def]

attribute [local irreducible] boundedInternalSetDeterministicBodyWitness

variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
variable [ℒₛₑₜ-function₄[V] E]

/-- Exact raw soundness uses the two actual literal certificates, not
semantic existence or deterministic correctness of an operation. -/
theorem boundedInternalSetDeterministicBodyWitness_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n t p W : V}
    (h : V ⊧/![y, X, n, t, p, W] (boundedInternalSetDeterministicBodyWitness φ)) :
    y = internalSetDeterministicBodyElimination E X n t p := by
  obtain ⟨Y, _hY, one, _hOne, hole, _hHole, source, _hSource, nt, _hnt, tail, _hTail,
    seed, _hSeed, zero, _hZero, WI, _hWI, WG, _hWG, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hInst,
      hGuard⟩ :=
    (eval_boundedInternalSetDeterministicBodyWitness_iff φ _).mp h
  have hSource := (boundedInternalSetBodyInstantiationWitness_sound hInst).2.2.2
  have hOutput := (boundedInternalSetGuardedHistoryOutputWitness_sound hP hGuard).2.2
  rw [hSource] at hOutput
  exact hOutput

/-- Arbitrary enlargement of the outer support preserves the original
inner certificates exactly; it does not need enlarged-support transitivity. -/
theorem boundedInternalSetDeterministicBodyWitness_mono_support
    {y X n t p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y, X, n, t, p, W] (boundedInternalSetDeterministicBodyWitness φ)) :
    V ⊧/![y, X, n, t, p, D] (boundedInternalSetDeterministicBodyWitness φ) := by
  obtain ⟨Y, hY, one, hOne, hole, hHole, source, hSource, nt, hnt, tail, hTail,
    seed, hSeed, zero, hZero, WI, hWI, WG, hWG, hEq⟩ :=
    (eval_boundedInternalSetDeterministicBodyWitness_iff φ _).mp h
  exact (eval_boundedInternalSetDeterministicBodyWitness_iff φ _).mpr
    ⟨Y, hWD _ hY, one, hWD _ hOne, hole, hWD _ hHole, source, hWD _ hSource, nt, hWD _ hnt,
      tail, hWD _ hTail, seed, hWD _ hSeed, zero, hWD _ hZero, WI, hWD _ hWI, WG, hWD _ hWG, hEq⟩

private theorem body_certificate_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

/-- Completeness retains actual mapHF for arbitrary native arity.
It is not inferred from typing (in particular when the arity is infinite).
The source is bounded; no full-source production contract is asserted. -/
theorem internalSetDeterministicBody_complete
    {F : V → V} (hP : IsInternalSetEnumeratorProduction k E φ)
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
    internalSetGuardedHistoryOutput_complete hP hE hn ht hTail' hSource zero_mem_ω hSourceTyped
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
  refine ⟨hOut, W, body_certificate_finite_hf values hValues, ?_⟩
  apply (eval_boundedInternalSetDeterministicBodyWitness_iff φ _).mpr
  exact ⟨insert X X, hMem 0, (1 : V), hMem 1, internalSetFvar X, hMem 2, source, hMem 3,
    nt, hMem 4, tail, hMem 5, seed, hMem 6, (0 : V), hMem 7, WI, hMem 8, WG, hMem 9,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hInst, hGuard⟩

/-- The stronger existing enumerator contract is an input. The constructed
body compiler itself is packaged only with bounded-source completeness. -/
theorem internalSetDeterministicBodyElimination_production
    {F : V → V} (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) :
    IsInternalSetBoundedSourceProduction k (internalSetDeterministicBodyElimination E)
      (boundedInternalSetDeterministicBodyWitness φ) := by
  refine ⟨boundedInternalSetDeterministicBodyWitness_membershipBounded hP.bounded,
    fun h ↦ boundedInternalSetDeterministicBodyWitness_sound hP h,
    fun hWD h ↦ boundedInternalSetDeterministicBodyWitness_mono_support hWD h, ?_⟩
  intro X n t p hX ht htHF hp
  exact internalSetDeterministicBody_complete hP hE hX ht htHF hp

theorem internalSetDeterministicBody_eq_iff_hf_bounded_certificate
    {F : V → V} (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalSetDeterministicBodyElimination E X n t p ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, t, p, W] (boundedInternalSetDeterministicBodyWitness φ) :=
  (internalSetDeterministicBodyElimination_production hP hE).eq_iff_hf_certificate hX ht htHF hp y

/-- Local soundness uses only transfer of the literal bounded matrix.
No local ZF or semantic correctness of F is assumed. -/
theorem evalInSet_internalSetDeterministicBodyVerifier_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {M : V}
    (hM : IsTransitive M) (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetDeterministicBodyVerifier φ) →
      e 0 = internalSetDeterministicBodyElimination E (e 1) (e 2) (e 3) (e 4) := by
  intro h
  simp only [internalSetDeterministicBodyVerifier, evalInSet_exs_iff] at h
  obtain ⟨W, hW, hBody⟩ := h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hBounded := (boundedInternalSetDeterministicBodyWitness_membershipBounded hP.bounded).subst
    (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mp hBody
  rw [Semiformula.eval_substs] at hActual
  have hArgs : Semiterm.val (W :> e) Empty.elim ∘
      (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6) =
      ![e 0, e 1, e 2, e 3, e 4, W] := by
    funext i
    fin_cases i <;> rfl
  rw [hArgs] at hActual
  exact boundedInternalSetDeterministicBodyWitness_sound hP hActual

theorem evalInSet_internalSetDeterministicBodyVerifier_of_hf_subset
    {F : V → V} (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) {M : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M)
    (hX : e 1 ∈ cumulativeHierarchy (ω : V))
    (ht : e 3 ∈ internalSetTerms (e 1) (e 2) ^ k)
    (htHF : e 3 ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula (e 1) (succ (e 2)) (e 4)) :
    evalInSet M e Empty.elim (internalSetDeterministicBodyVerifier φ) ↔
      e 0 = internalSetDeterministicBodyElimination E (e 1) (e 2) (e 3) (e 4) := by
  constructor
  · exact evalInSet_internalSetDeterministicBodyVerifier_sound hP hM e he
  · intro hy
    obtain ⟨W, hW, hAccept⟩ :=
      (internalSetDeterministicBody_eq_iff_hf_bounded_certificate hP hE hX ht htHF hp (e 0)).mp hy
    have hActual : V ⊧/(W :> e)
        ((boundedInternalSetDeterministicBodyWitness φ).subst ![#1, #2, #3, #4, #5, #0]) := by
      rw [Semiformula.eval_substs]
      have hArgs : Semiterm.val (W :> e) Empty.elim ∘
          (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6) =
          ![e 0, e 1, e 2, e 3, e 4, W] := by
        funext i
        fin_cases i <;> rfl
      rw [hArgs]
      exact hAccept
    simp only [internalSetDeterministicBodyVerifier, evalInSet_exs_iff]
    refine ⟨W, hHF _ hW, ?_⟩
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    exact (((boundedInternalSetDeterministicBodyWitness_membershipBounded hP.bounded).subst
      _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)).mpr hActual

/-- A concrete named Doubleton body, not an existential certificate. -/
noncomputable def internalGodelDoubletonBody (X n t p : V) : V :=
  internalSetDeterministicBodyElimination internalGodelDoubletonEnumeration X n t p

instance internalGodelDoubletonBody.definable : ℒₛₑₜ-function₄[V] internalGodelDoubletonBody := by
  change ℒₛₑₜ-function₄[V] (internalSetDeterministicBodyElimination
    internalGodelDoubletonEnumeration)
  infer_instance

theorem internalGodelDoubletonBody_production :
    IsInternalSetBoundedSourceProduction (2 : V) internalGodelDoubletonBody
      (boundedInternalSetDeterministicBodyWitness
        boundedInternalGodelDoubletonEnumerationWitness) :=
  internalSetDeterministicBodyElimination_production internalGodelDoubletonEnumeration_production
    internalGodelDoubletonEnumeration_deterministic

theorem internalGodelDoubletonBody_eliminates {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination
      (fun w ↦ doubleton (w ‘ (0 : V)) (w ‘ (1 : V))) X n t p
      (internalGodelDoubletonBody X n t p) := by
  let : ℒₛₑₜ-function₁[V] (fun w : V ↦ doubleton (w ‘ (0 : V)) (w ‘ (1 : V))) := by
    zdef
  exact internalSetDeterministicBodyElimination_eliminates
    internalGodelDoubletonEnumeration_deterministic ht hp

theorem internalGodelDoubletonBody_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelDoubletonBody X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelDoubletonBody X n t p, X, n, t, p, W]
          (boundedInternalSetDeterministicBodyWitness
            boundedInternalGodelDoubletonEnumerationWitness) :=
  internalGodelDoubletonBody_production.complete_of_native_arity (ofNat_mem_ω 2) hX ht hp

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetDeterministicBodyComposition -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Semantic correctness of a supplied, named body transformer. The
output is the actual B, never an existentially selected formula. Raw
zdef and bounded production certificates remain separate data. -/
structure IsInternalSetDeterministicBody (k : V) (F : V → V)
    (B : V → V → V → V → V) : Prop where
  value_mem : ∀ M w : V, IsTransitive M →
    IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → F w ∈ M
  eliminates : ∀ {X n t p : V}, t ∈ internalSetTerms X n ^ k →
    IsInternalBoundedFormula X (succ n) p →
    IsInternalSetBoundedFunctionElimination F X n t p (B X n t p)

namespace IsInternalSetDeterministicBody
variable {k : V} {F G : V → V} {B : V → V → V → V → V}

theorem bounded (hB : IsInternalSetDeterministicBody k F B) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (B X n t p) := (hB.eliminates ht hp).1

theorem eval (hB : IsInternalSetDeterministicBody k F B) {X n t p M ε v : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (B X n t p) ↔
      InternalSetEval M X ε
        (assignmentPrepend M n (F (internalSetSubstitutionValues M ε v t)) v) p :=
  (hB.eliminates ht hp).2 M ε v hM hC hε hv

/-- Extensional equality changes only the semantic operation, not B. -/
theorem congr (hB : IsInternalSetDeterministicBody k F B) (hFG : ∀ w, F w = G w) :
    IsInternalSetDeterministicBody k G B := by
  have h : F = G := funext hFG
  exact h ▸ hB

/-- Only this adapter uses the zdef assumptions of the inherited
native guarded-elimination induction. They are not contract fields. -/
theorem of_enumerator {E : V → V → V → V → V}
    [ℒₛₑₜ-function₄[V] E] [ℒₛₑₜ-function₁[V] F]
    (hE : IsInternalSetDeterministicEnumerator k F E) :
    IsInternalSetDeterministicBody k F (internalSetDeterministicBodyElimination E) :=
  ⟨hE.value_mem, fun ht hp ↦ internalSetDeterministicBodyElimination_eliminates hE ht hp⟩

end IsInternalSetDeterministicBody

/-- Fixed binary body composition. Runtime prefix order is [b,a,tail]:
B0 introduces a, B1 introduces b, and BF reads [Bvar1, Bvar0] as [a, b].
BodyLift2 removes both intermediate slots after BF's output. -/
noncomputable def internalSetBinaryBodyComposition
    (BF B0 B1 : V → V → V → V → V) (X n t p : V) : V :=
  B0 X n t
    (B1 X (succ n) (internalSetNativeMapLift X n 1 t)
      (BF X (internalSetNativeContext 2 n) internalSetBinaryBoundArgumentMap
        (internalSetBoundedBodyLift 2 X n p)))

instance internalSetBinaryBodyComposition.definable
    (BF B0 B1 : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] BF] [ℒₛₑₜ-function₄[V] B0] [ℒₛₑₜ-function₄[V] B1] :
    ℒₛₑₜ-function₄[V] (internalSetBinaryBodyComposition BF B0 B1) := by
  let : ℒₛₑₜ-function₁[V] (internalSetNativeContext 2) :=
    internalSetNativeContext_function_definable 2
  let : ℒₛₑₜ-function₃[V] (fun X n t ↦ internalSetNativeMapLift X n 1 t) :=
    internalSetNativeMapLift_function_definable 1
  let : ℒₛₑₜ-function₃[V] (internalSetBoundedBodyLift 2) :=
    internalSetBoundedBodyLift_function_definable 2
  unfold internalSetBinaryBodyComposition
  exact Language.DefinableFunction₄.comp (F := B0) (.projection 0) (.projection 1) (.projection 2)
    (Language.DefinableFunction₄.comp (F := B1) (.projection 0)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 1))
      (Language.DefinableFunction₃.comp (F := fun X n t ↦ internalSetNativeMapLift X n 1 t)
        (.projection 0) (.projection 1) (.projection 2))
      (Language.DefinableFunction₄.comp (F := BF) (.projection 0)
        (Language.DefinableFunction₁.comp (F := internalSetNativeContext 2) (.projection 1))
        (.const _)
        (Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 2)
          (.projection 0) (.projection 1) (.projection 3))))

variable {k : V} {F G0 G1 : V → V} {BF B0 B1 : V → V → V → V → V}

/-- No semantic operation is required to be definable: the supplied
named body contracts already contain all semantic correctness needed. -/
theorem internalSetBinaryBodyComposition_eliminates
    (hF : IsInternalSetDeterministicBody (2 : V) F BF)
    (h0 : IsInternalSetDeterministicBody k G0 B0)
    (h1 : IsInternalSetDeterministicBody k G1 B1) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination
      (fun w ↦ F (internalSetBinaryArgumentMap (G0 w) (G1 w))) X n t p
      (internalSetBinaryBodyComposition BF B0 B1 X n t p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  have htl := internalSetNativeMapLift_mem_function ht 1
  have hBody := internalSetBoundedBodyLift_bounded hn hp 2
  have hOuter := hF.eliminates (internalSetBinaryBoundArgumentMap_mem_function hn) hBody
  have hMiddle := h1.eliminates htl hOuter.1
  have hFirst := h0.eliminates ht hMiddle.1
  refine ⟨hFirst.1, ?_⟩
  intro M ε v hM hC hε hv
  let w := internalSetSubstitutionValues M ε v t
  let a := G0 w
  let b := G1 w
  have hw : w ∈ M ^ k := internalSetSubstitutionValues_mem_function ht hε hv
  have ha : a ∈ M := h0.value_mem M w hM hC hw
  have hb : b ∈ M := h1.value_mem M w hM hC hw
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

theorem internalSetBinaryBodyComposition_bounded
    (hF : IsInternalSetDeterministicBody (2 : V) F BF)
    (h0 : IsInternalSetDeterministicBody k G0 B0)
    (h1 : IsInternalSetDeterministicBody k G1 B1) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalSetBinaryBodyComposition BF B0 B1 X n t p) :=
  (internalSetBinaryBodyComposition_eliminates hF h0 h1 ht hp).1

theorem internalSetBinaryBodyComposition_deterministic
    (hF : IsInternalSetDeterministicBody (2 : V) F BF)
    (h0 : IsInternalSetDeterministicBody k G0 B0)
    (h1 : IsInternalSetDeterministicBody k G1 B1) :
    IsInternalSetDeterministicBody k
      (fun w ↦ F (internalSetBinaryArgumentMap (G0 w) (G1 w)))
      (internalSetBinaryBodyComposition BF B0 B1) := by
  refine ⟨?_, fun ht hp ↦ internalSetBinaryBodyComposition_eliminates hF h0 h1 ht hp⟩
  intro M w hM hC hw
  exact hF.value_mem M _ hM hC ((internalSetBinaryArgumentMap_mem_function_iff M _ _).mpr
    ⟨h0.value_mem M w hM hC hw, h1.value_mem M w hM hC hw⟩)

/-- Pointwise ordinary-name HF suffices for output grammar HF. This is
not a sourceHF or finite production-certificate existence assertion. -/
theorem internalSetBinaryBodyComposition_mem_cumulativeHierarchy_omega
    (hF : IsInternalSetDeterministicBody (2 : V) F BF)
    (h0 : IsInternalSetDeterministicBody k G0 B0)
    (h1 : IsInternalSetDeterministicBody k G1 B1) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetBinaryBodyComposition BF B0 B1 X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetBinaryBodyComposition_bounded hF h0 h1 ht
    hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

theorem internalGodelDoubletonBody_deterministic :
    IsInternalSetDeterministicBody (2 : V)
      (fun w ↦ doubleton (w ‘ (0 : V)) (w ‘ (1 : V))) internalGodelDoubletonBody :=
  ⟨internalGodelDoubletonEnumeration_deterministic.value_mem,
    fun ht hp ↦ internalGodelDoubletonBody_eliminates ht hp⟩

/-- One actual Doubleton body call, with the first argument repeated.
Its native input still has arity two; no dummy coordinate is normalized. -/
noncomputable def internalGodelRepeatFirstDoubletonBody (X n t p : V) : V :=
  internalGodelDoubletonBody X n (internalSetBinaryRepeatArgumentMap t) p

instance internalGodelRepeatFirstDoubletonBody.definable :
    ℒₛₑₜ-function₄[V] internalGodelRepeatFirstDoubletonBody := by
  unfold internalGodelRepeatFirstDoubletonBody
  exact Language.DefinableFunction₄.comp (F := internalGodelDoubletonBody)
    (.projection 0) (.projection 1)
    (Language.DefinableFunction₁.comp (F := internalSetBinaryRepeatArgumentMap) (.projection 2))
    (.projection 3)

theorem internalGodelRepeatFirstDoubletonBody_deterministic :
    IsInternalSetDeterministicBody (2 : V)
      (fun w ↦ doubleton (w ‘ (0 : V)) (w ‘ (0 : V)))
      internalGodelRepeatFirstDoubletonBody := by
  refine ⟨?_, ?_⟩
  · intro M w hM hC hw
    simpa only [internalSetBinaryRepeatArgumentMap, internalSetBinaryArgumentMap_zero,
      internalSetBinaryArgumentMap_one] using
      internalGodelDoubletonBody_deterministic.value_mem M _ hM hC
        (internalSetBinaryRepeatArgumentMap_mem_function hw)
  · intro X n t p ht hp
    have hBody := internalGodelDoubletonBody_deterministic.eliminates
      (internalSetBinaryRepeatArgumentMap_mem_function ht) hp
    refine ⟨hBody.1, ?_⟩
    intro M ε v hM hC hε hv
    have h := hBody.2 M ε v hM hC hε hv
    rw [internalSetSubstitutionValues_binaryRepeatArgumentMap ht hε hv] at h
    simpa only [internalGodelRepeatFirstDoubletonBody, internalSetBinaryRepeatArgumentMap,
      internalSetBinaryArgumentMap_zero, internalSetBinaryArgumentMap_one] using h

/-- The named Kuratowski output body: exactly three actual Doubleton
body calls, with the fixed [b, a] intermediate layout above. -/
noncomputable def internalGodelKPairBody (X n t p : V) : V :=
  internalSetBinaryBodyComposition internalGodelDoubletonBody
    internalGodelRepeatFirstDoubletonBody internalGodelDoubletonBody X n t p

instance internalGodelKPairBody.definable : ℒₛₑₜ-function₄[V] internalGodelKPairBody := by
  unfold internalGodelKPairBody
  infer_instance

theorem internalGodelKPairBody_deterministic :
    IsInternalSetDeterministicBody (2 : V)
      (fun w ↦ ⟨w ‘ (0 : V), w ‘ (1 : V)⟩ₖ) internalGodelKPairBody := by
  apply (internalSetBinaryBodyComposition_deterministic internalGodelDoubletonBody_deterministic
    internalGodelRepeatFirstDoubletonBody_deterministic
      internalGodelDoubletonBody_deterministic).congr
  intro w
  rw [internalSetBinaryArgumentMap_zero, internalSetBinaryArgumentMap_one]
  unfold kpair
  rw [pair_eq_doubleton, pair_eq_doubleton]
  rfl

theorem internalGodelKPairBody_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelKPairBody X n t p) :=
  internalGodelKPairBody_deterministic.bounded ht hp

theorem internalGodelKPairBody_eliminates {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination (fun w ↦ ⟨w ‘ (0 : V), w ‘ (1 : V)⟩ₖ)
      X n t p (internalGodelKPairBody X n t p) :=
  internalGodelKPairBody_deterministic.eliminates ht hp

theorem internalGodelKPairBody_mem_cumulativeHierarchy_omega {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) (hp : IsInternalBoundedFormula X (succ n) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalGodelKPairBody X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalGodelKPairBody_bounded ht hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBinaryBodyCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Literal production of the fixed binary composition program. Arguments
are y, X, n, t, p, W. The thirteen auxiliaries are the next two contexts, lifted
source, reversed bound map, shifted input map, two intermediate bodies,
and the six unchanged inner certificate supports. -/
def boundedInternalSetBinaryBodyWitness
    (φF φ0 φ1 : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
    (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12
      (membershipBex #13 (membershipBex #14 (membershipBex #15 (membershipBex #16
        (membershipBex #17
          (boundedInsertGraph #12 #15 #15 ⋏ boundedInsertGraph #11 #12 #12 ⋏
            (boundedInternalSetBodyLiftWitness 2).subst ![#10, #14, #15, #17, #5] ⋏
              boundedInternalSetBinaryBoundArgumentMapWitness.subst ![#9, #4] ⋏
                boundedInternalSetShiftMapContainerWitness.subst ![#8, #14, #15, #16, #3] ⋏
                  φF.subst ![#7, #14, #11, #9, #10, #2] ⋏
                    φ1.subst ![#6, #14, #12, #8, #7, #1] ⋏
                      φ0.subst ![#13, #14, #15, #16, #6, #0])))))))))))))

theorem boundedInternalSetBinaryBodyWitness_membershipBounded
    {φF φ0 φ1 : Semisentence ℒₛₑₜ 6}
    (hF : IsMembershipBounded φF) (h0 : IsMembershipBounded φ0)
    (h1 : IsMembershipBounded φ1) :
    IsMembershipBounded (boundedInternalSetBinaryBodyWitness φF φ0 φ1) :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11
    (.bex #12 (.bex #13 (.bex #14 (.bex #15 (.bex #16 (.bex #17
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (.and ((boundedInternalSetBodyLiftWitness_membershipBounded 2).subst _)
            (.and (boundedInternalSetBinaryBoundArgumentMapWitness_membershipBounded.subst _)
              (.and (boundedInternalSetShiftMapContainerWitness_membershipBounded.subst _)
                (.and (hF.subst _) (.and (h1.subst _) (h0.subst _))))))))))))))))))))

/-- Literal production after repeating the first argument. Arguments
are y, X, n, t, p, W; the selected map and its two inner supports remain fixed. -/
def boundedInternalSetRepeatFirstBodyWitness (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedInternalSetBinaryRepeatArgumentMapWitness.subst ![#2, #6, #1] ⋏
      φ.subst ![#3, #4, #5, #2, #7, #0])))

theorem boundedInternalSetRepeatFirstBodyWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetRepeatFirstBodyWitness φ) :=
  .bex #5 (.bex #6 (.bex #7
    (.and (boundedInternalSetBinaryRepeatArgumentMapWitness_membershipBounded.subst _)
      (hφ.subst _))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetBinaryBodyWitness_iff
    (φF φ0 φ1 : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetBinaryBodyWitness φF φ0 φ1) ↔
      ∃ N ∈ e 5, ∃ NN ∈ e 5, ∃ L ∈ e 5, ∃ U ∈ e 5, ∃ S ∈ e 5,
        ∃ R ∈ e 5, ∃ Q ∈ e 5, ∃ WL ∈ e 5, ∃ WU ∈ e 5, ∃ WS ∈ e 5,
          ∃ WF ∈ e 5, ∃ W1 ∈ e 5, ∃ W0 ∈ e 5,
            N = succ (e 2) ∧ NN = succ N ∧
              (V ⊧/![L, e 1, e 2, e 4, WL] (boundedInternalSetBodyLiftWitness 2)) ∧
                (V ⊧/![U, WU] boundedInternalSetBinaryBoundArgumentMapWitness) ∧
                  (V ⊧/![S, e 1, e 2, e 3, WS] boundedInternalSetShiftMapContainerWitness) ∧
                    (V ⊧/![R, e 1, NN, U, L, WF] φF) ∧
                      (V ⊧/![Q, e 1, N, S, R, W1] φ1) ∧
                        V ⊧/![e 0, e 1, e 2, e 3, Q, W0] φ0 := by
  have hLift (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetBodyLiftWitness 2).subst ![#10, #14, #15, #17, #5]) ↔
        V ⊧/![ρ 10, ρ 14, ρ 15, ρ 17, ρ 5] (boundedInternalSetBodyLiftWitness 2) := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#10, #14, #15, #17, #5] : Fin 5 → Semiterm ℒₛₑₜ Empty 19) =
        ![ρ 10, ρ 14, ρ 15, ρ 17, ρ 5] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hBound (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetBinaryBoundArgumentMapWitness).subst ![#9, #4]) ↔
        V ⊧/![ρ 9, ρ 4] (boundedInternalSetBinaryBoundArgumentMapWitness) := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#9, #4] : Fin 2 → Semiterm ℒₛₑₜ Empty 19) = ![ρ 9, ρ 4] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hShift (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetShiftMapContainerWitness).subst ![#8, #14, #15, #16, #3]) ↔
        V ⊧/![ρ 8, ρ 14, ρ 15, ρ 16, ρ 3] (boundedInternalSetShiftMapContainerWitness) := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#8, #14, #15, #16, #3] : Fin 5 → Semiterm ℒₛₑₜ Empty 19) =
        ![ρ 8, ρ 14, ρ 15, ρ 16, ρ 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hF (ρ : Fin 19 → V) :
      V ⊧/ρ ((φF).subst ![#7, #14, #11, #9, #10, #2]) ↔
        V ⊧/![ρ 7, ρ 14, ρ 11, ρ 9, ρ 10, ρ 2] (φF) := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#7, #14, #11, #9, #10, #2] : Fin 6 → Semiterm ℒₛₑₜ Empty 19) =
        ![ρ 7, ρ 14, ρ 11, ρ 9, ρ 10, ρ 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have h1 (ρ : Fin 19 → V) :
      V ⊧/ρ ((φ1).subst ![#6, #14, #12, #8, #7, #1]) ↔
        V ⊧/![ρ 6, ρ 14, ρ 12, ρ 8, ρ 7, ρ 1] (φ1) := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#6, #14, #12, #8, #7, #1] : Fin 6 → Semiterm ℒₛₑₜ Empty 19) =
        ![ρ 6, ρ 14, ρ 12, ρ 8, ρ 7, ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have h0 (ρ : Fin 19 → V) :
      V ⊧/ρ ((φ0).subst ![#13, #14, #15, #16, #6, #0]) ↔
        V ⊧/![ρ 13, ρ 14, ρ 15, ρ 16, ρ 6, ρ 0] (φ0) := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#13, #14, #15, #16, #6, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 19) =
        ![ρ 13, ρ 14, ρ 15, ρ 16, ρ 6, ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetBinaryBodyWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar, Matrix.cons_val, hLift, hBound, hShift, hF, h1, h0,
    eval_boundedInsertGraph_iff, SetTheory.succ]

omit [Nonempty V] in
theorem eval_boundedInternalSetRepeatFirstBodyWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetRepeatFirstBodyWitness φ) ↔
      ∃ r ∈ e 5, ∃ WR ∈ e 5, ∃ WB ∈ e 5,
        (V ⊧/![r, e 3, WR] boundedInternalSetBinaryRepeatArgumentMapWitness) ∧
          V ⊧/![e 0, e 1, e 2, r, e 4, WB] φ := by
  have hMap (ρ : Fin 9 → V) :
      V ⊧/ρ (boundedInternalSetBinaryRepeatArgumentMapWitness.subst ![#2, #6, #1]) ↔
        V ⊧/![ρ 2, ρ 6, ρ 1] boundedInternalSetBinaryRepeatArgumentMapWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#2, #6, #1] : Fin 3 → Semiterm ℒₛₑₜ Empty 9) = ![ρ 2, ρ 6, ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hBody (ρ : Fin 9 → V) :
      V ⊧/ρ (φ.subst ![#3, #4, #5, #2, #7, #0]) ↔
        V ⊧/![ρ 3, ρ 4, ρ 5, ρ 2, ρ 7, ρ 0] φ := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#3, #4, #5, #2, #7, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 9) =
        ![ρ 3, ρ 4, ρ 5, ρ 2, ρ 7, ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetRepeatFirstBodyWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar, Matrix.cons_val, hMap, hBody]

attribute [local irreducible] boundedInternalSetBinaryBodyWitness
  boundedInternalSetRepeatFirstBodyWitness

variable {k : V} {BF B0 B1 : V → V → V → V → V}
variable {φF φ0 φ1 : Semisentence ℒₛₑₜ 6}

/-- Raw soundness fixes the complete output syntax without any semantic
operation, grammar, or deterministic-elimination hypothesis. -/
theorem boundedInternalSetBinaryBodyWitness_sound
    (hF : IsInternalSetBoundedSourceProduction (2 : V) BF φF)
    (h0 : IsInternalSetBoundedSourceProduction k B0 φ0)
    (h1 : IsInternalSetBoundedSourceProduction k B1 φ1)
    {y X n t p W : V}
    (h : V ⊧/![y, X, n, t, p, W] (boundedInternalSetBinaryBodyWitness φF φ0 φ1)) :
    y = internalSetBinaryBodyComposition BF B0 B1 X n t p := by
  obtain ⟨N, _hN, NN, _hNN, L, _hL, U, _hU, S, _hS, R, _hR, Q, _hQ,
    WL, _hWL, WU, _hWU, WS, _hWS, WF, _hWF, W1, _hW1, W0, _hW0,
    rfl, rfl, hLift, hBound, hShift, hOuter, hInner, hFinal⟩ :=
      (eval_boundedInternalSetBinaryBodyWitness_iff φF φ0 φ1 _).mp h
  have hL := (boundedInternalSetBodyLiftWitness_sound 2 hLift).2.2.2
  have hU := boundedInternalSetBinaryBoundArgumentMapWitness_sound hBound
  have hS := boundedInternalSetShiftMapContainerWitness_sound hShift
  have hR := hF.sound hOuter
  have hQ := h1.sound hInner
  have hy := h0.sound hFinal
  simpa only [internalSetBinaryBodyComposition, internalSetNativeContext,
    internalSetNativeMapLift, Matrix.cons_val, hL, hU, hS, hR, hQ] using hy

/-- Outer-support enlargement never rebuilds or enlarges an inner support. -/
theorem boundedInternalSetBinaryBodyWitness_mono_support
    {y X n t p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y, X, n, t, p, W] (boundedInternalSetBinaryBodyWitness φF φ0 φ1)) :
    V ⊧/![y, X, n, t, p, D] (boundedInternalSetBinaryBodyWitness φF φ0 φ1) := by
  obtain ⟨N, hN, NN, hNN, L, hL, U, hU, S, hS, R, hR, Q, hQ,
    WL, hWL, WU, hWU, WS, hWS, WF, hWF, W1, hW1, W0, hW0, hRest⟩ :=
      (eval_boundedInternalSetBinaryBodyWitness_iff φF φ0 φ1 _).mp h
  exact (eval_boundedInternalSetBinaryBodyWitness_iff φF φ0 φ1 _).mpr
    ⟨N, hWD _ hN, NN, hWD _ hNN, L, hWD _ hL, U, hWD _ hU, S, hWD _ hS,
      R, hWD _ hR, Q, hWD _ hQ, WL, hWD _ hWL, WU, hWD _ hWU, WS, hWD _ hWS,
      WF, hWD _ hWF, W1, hWD _ hW1, W0, hWD _ hW0, hRest⟩

theorem boundedInternalSetRepeatFirstBodyWitness_sound
    (hF : IsInternalSetBoundedSourceProduction (2 : V) BF φF)
    {y X n t p W : V}
    (h : V ⊧/![y, X, n, t, p, W] (boundedInternalSetRepeatFirstBodyWitness φF)) :
    y = BF X n (internalSetBinaryRepeatArgumentMap t) p := by
  obtain ⟨r, _hr, WR, _hWR, WB, _hWB, hMap, hBody⟩ :=
    (eval_boundedInternalSetRepeatFirstBodyWitness_iff φF _).mp h
  have hr := boundedInternalSetBinaryRepeatArgumentMapWitness_sound hMap
  simpa only [Matrix.cons_val, hr] using hF.sound hBody

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem boundedInternalSetRepeatFirstBodyWitness_mono_support
    {y X n t p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y, X, n, t, p, W] (boundedInternalSetRepeatFirstBodyWitness φF)) :
    V ⊧/![y, X, n, t, p, D] (boundedInternalSetRepeatFirstBodyWitness φF) := by
  obtain ⟨r, hr, WR, hWR, WB, hWB, hRest⟩ :=
    (eval_boundedInternalSetRepeatFirstBodyWitness_iff φF _).mp h
  exact (eval_boundedInternalSetRepeatFirstBodyWitness_iff φF _).mpr
    ⟨r, hWD _ hr, WR, hWD _ hWR, WB, hWD _ hWB, hRest⟩

private theorem binary_certificate_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

/-- Repeating a supplied argument map retains the bounded-source
production contract; no semantic body hypotheses are needed. -/
theorem internalSetRepeatFirstBody_production
    (hF : IsInternalSetBoundedSourceProduction (2 : V) BF φF) :
    IsInternalSetBoundedSourceProduction (2 : V)
      (fun X n t p ↦ BF X n (internalSetBinaryRepeatArgumentMap t) p)
      (boundedInternalSetRepeatFirstBodyWitness φF) := by
  refine ⟨boundedInternalSetRepeatFirstBodyWitness_membershipBounded hF.bounded,
    boundedInternalSetRepeatFirstBodyWitness_sound hF,
    boundedInternalSetRepeatFirstBodyWitness_mono_support, ?_⟩
  intro X n t p hX ht htHF hp
  have hr := internalSetBinaryRepeatArgumentMap_mem_function ht
  have hrHF := internalSetBinaryRepeatArgumentMap_mem_cumulativeHierarchy_omega htHF
  obtain ⟨hyHF, WB, hWB, hBody⟩ := hF.complete hX hr hrHF hp
  obtain ⟨WR, hWR, hMap⟩ := exists_hf_boundedInternalSetBinaryRepeatArgumentMapWitness htHF
  let values : Fin 3 → V := ![internalSetBinaryRepeatArgumentMap t, WR, WB]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hrHF, hWR, hWB, fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) := binary_certificate_finite_hf values hValues
  have hMem (i : Fin 3) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨hyHF, W, hW, (eval_boundedInternalSetRepeatFirstBodyWitness_iff φF _).mpr
    ⟨internalSetBinaryRepeatArgumentMap t, hMem 0, WR, hMem 1, WB, hMem 2, hMap, hBody⟩⟩

/-- Named binary composition preserves finite production for bounded
sources. Semantic body contracts supply only the two intermediate grammar
facts. The raw checker and its soundness remain independent of them. -/
theorem internalSetBinaryBodyComposition_production
    {F G1 : V → V}
    (hBF : IsInternalSetDeterministicBody (2 : V) F BF)
    (hB1 : IsInternalSetDeterministicBody k G1 B1)
    (hF : IsInternalSetBoundedSourceProduction (2 : V) BF φF)
    (h0 : IsInternalSetBoundedSourceProduction k B0 φ0)
    (h1 : IsInternalSetBoundedSourceProduction k B1 φ1) :
    IsInternalSetBoundedSourceProduction k (internalSetBinaryBodyComposition BF B0 B1)
      (boundedInternalSetBinaryBodyWitness φF φ0 φ1) := by
  refine ⟨boundedInternalSetBinaryBodyWitness_membershipBounded hF.bounded h0.bounded h1.bounded,
    boundedInternalSetBinaryBodyWitness_sound hF h0 h1,
    boundedInternalSetBinaryBodyWitness_mono_support, ?_⟩
  intro X n t p hX ht htHF hp
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hn
  have hN := ω_succ_closed hn
  have hNN := ω_succ_closed hN
  have hNHF := mem_cumulativeHierarchy_omega_of_mem_omega hN
  have hNNHF := mem_cumulativeHierarchy_omega_of_mem_omega hNN
  let L := internalSetBoundedBodyLift 2 X n p
  let U : V := internalSetBinaryBoundArgumentMap
  let S := internalSetShiftMap X n t
  let R := BF X (internalSetNativeContext 2 n) U L
  let Q := B1 X (succ n) S R
  have hL : IsInternalBoundedFormula X (succ (internalSetNativeContext 2 n)) L :=
    internalSetBoundedBodyLift_bounded hn hp 2
  have hU : U ∈ internalSetTerms X (internalSetNativeContext 2 n) ^ (2 : V) :=
    internalSetBinaryBoundArgumentMap_mem_function hn
  have hUHF : U ∈ cumulativeHierarchy (ω : V) :=
    internalSetBinaryBoundArgumentMap_mem_cumulativeHierarchy_omega
  have hS : S ∈ internalSetTerms X (succ n) ^ k := internalSetShiftMap_mem_function ht
  have hSHF : S ∈ cumulativeHierarchy (ω : V) :=
    internalSetShiftMap_mem_cumulativeHierarchy_omega hX hnHF htHF
  have hLHF : L ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega 2 hX hn hp.formula
  have hR : IsInternalBoundedFormula X (internalSetNativeContext 2 n) R := hBF.bounded hU hL
  have hQ : IsInternalBoundedFormula X (succ n) Q := hB1.bounded hS hR
  obtain ⟨hRHF, WF, hWF, hOuter⟩ := hF.complete hX hU hUHF hL
  obtain ⟨hQHF, W1, hW1, hInner⟩ := h1.complete hX hS hSHF hR
  obtain ⟨hyHF, W0, hW0, hFinal⟩ := h0.complete hX ht htHF hQ
  obtain ⟨WL, hWL, hLift⟩ := exists_hf_boundedInternalSetBodyLiftWitness 2 hX hn hp.formula
  obtain ⟨WU, hWU, hBound⟩ := exists_hf_boundedInternalSetBinaryBoundArgumentMapWitness (V := V)
  obtain ⟨WS, hWS, hShift⟩ := exists_hf_boundedInternalSetShiftMapContainerWitness hX hnHF htHF
  let values : Fin 13 → V :=
    ![succ n, succ (succ n), L, U, S, R, Q, WL, WU, WS, WF, W1, W0]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hNHF, hNNHF, hLHF, hUHF, hSHF, hRHF, hQHF, hWL, hWU, hWS, hWF, hW1, hW0,
      fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) := binary_certificate_finite_hf values hValues
  have hMem (i : Fin 13) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  change B0 X n t Q ∈ cumulativeHierarchy (ω : V) ∧
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![B0 X n t Q, X, n, t, p, W] (boundedInternalSetBinaryBodyWitness φF φ0 φ1)
  refine ⟨hyHF, W, hW, (eval_boundedInternalSetBinaryBodyWitness_iff φF φ0 φ1 _).mpr ?_⟩
  exact ⟨succ n, hMem 0, succ (succ n), hMem 1, L, hMem 2, U, hMem 3, S, hMem 4,
    R, hMem 5, Q, hMem 6, WL, hMem 7, WU, hMem 8, WS, hMem 9, WF, hMem 10, W1, hMem 11, W0, hMem 12,
    rfl, rfl, hLift, hBound, hShift, hOuter, hInner, hFinal⟩

theorem internalGodelRepeatFirstDoubletonBody_production :
    IsInternalSetBoundedSourceProduction (2 : V) internalGodelRepeatFirstDoubletonBody
      (boundedInternalSetRepeatFirstBodyWitness
        (boundedInternalSetDeterministicBodyWitness
          boundedInternalGodelDoubletonEnumerationWitness)) :=
  internalSetRepeatFirstBody_production internalGodelDoubletonBody_production

/-- The three explicit Doubleton calls produce the Kuratowski pair body.
This is a bounded-source producer, not a full-source enumerator. -/
theorem internalGodelKPairBody_production :
    IsInternalSetBoundedSourceProduction (2 : V) internalGodelKPairBody
      (boundedInternalSetBinaryBodyWitness
        (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)
        (boundedInternalSetRepeatFirstBodyWitness
          (boundedInternalSetDeterministicBodyWitness
            boundedInternalGodelDoubletonEnumerationWitness))
        (boundedInternalSetDeterministicBodyWitness
          boundedInternalGodelDoubletonEnumerationWitness)) :=
  internalSetBinaryBodyComposition_production
    internalGodelDoubletonBody_deterministic internalGodelDoubletonBody_deterministic
    internalGodelDoubletonBody_production internalGodelRepeatFirstDoubletonBody_production
    internalGodelDoubletonBody_production

theorem internalGodelKPairBody_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelKPairBody X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelKPairBody X n t p, X, n, t, p, W]
          (boundedInternalSetBinaryBodyWitness
            (boundedInternalSetDeterministicBodyWitness
              boundedInternalGodelDoubletonEnumerationWitness)
            (boundedInternalSetRepeatFirstBodyWitness
              (boundedInternalSetDeterministicBodyWitness
                boundedInternalGodelDoubletonEnumerationWitness))
            (boundedInternalSetDeterministicBodyWitness
              boundedInternalGodelDoubletonEnumerationWitness)) :=
  internalGodelKPairBody_production.complete_of_native_arity (ofNat_mem_ω 2) hX ht hp

theorem internalGodelKPairBody_eq_iff_hf_bounded_certificate {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelKPairBody X n t p ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, t, p, W]
          (boundedInternalSetBinaryBodyWitness
            (boundedInternalSetDeterministicBodyWitness
              boundedInternalGodelDoubletonEnumerationWitness)
            (boundedInternalSetRepeatFirstBodyWitness
              (boundedInternalSetDeterministicBodyWitness
                boundedInternalGodelDoubletonEnumerationWitness))
            (boundedInternalSetDeterministicBodyWitness
              boundedInternalGodelDoubletonEnumerationWitness)) :=
  internalGodelKPairBody_production.eq_iff_hf_certificate hX ht
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX (ofNat_mem_ω 2) ht) hp y

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetDeterministicBodyReindexing -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Reindex the operation's argument map, not the body's native bound
context. The supplied B is unchanged and no formula witness is selected. -/
noncomputable def internalSetBodyReindex {r : ℕ} (σ : Fin r → ℕ)
    (B : V → V → V → V → V) (X n t p : V) : V :=
  B X n (internalSetArgumentSelectionMap σ t) p

instance internalSetBodyReindex.definable {r : ℕ} (σ : Fin r → ℕ)
    (B : V → V → V → V → V) [ℒₛₑₜ-function₄[V] B] :
    ℒₛₑₜ-function₄[V] (internalSetBodyReindex σ B) := by
  unfold internalSetBodyReindex
  exact Language.DefinableFunction₄.comp (F := B) (.projection 0) (.projection 1)
    (Language.DefinableFunction₁.comp (F := internalSetArgumentSelectionMap σ) (.projection 2))
    (.projection 3)

/-- Semantic transport over a fixed finite selection from arbitrary
native arity. Correctness itself needs neither DefF nor DefB. -/
theorem internalSetBodyReindex_deterministic {r : ℕ} (σ : Fin r → ℕ)
    {k : V} {F : V → V} {B : V → V → V → V → V}
    (hB : IsInternalSetDeterministicBody (r : V) F B)
    (hσ : ∀ i, (σ i : V) ∈ k) :
    IsInternalSetDeterministicBody k (fun w ↦ F (internalSetArgumentSelectionMap σ w))
      (internalSetBodyReindex σ B) := by
  refine ⟨?_, ?_⟩
  · intro M w hM hC hw
    exact hB.value_mem M _ hM hC (internalSetArgumentSelectionMap_mem_function σ hw hσ)
  · intro X n t p ht hp
    have h := hB.eliminates (internalSetArgumentSelectionMap_mem_function σ ht hσ) hp
    refine ⟨h.1, ?_⟩
    intro M ε v hM hC hε hv
    have hEval := h.2 M ε v hM hC hε hv
    rw [internalSetSubstitutionValues_argumentSelectionMap σ ht hσ hε hv] at hEval
    exact hEval

theorem internalSetBodyReindex_bounded {r : ℕ} (σ : Fin r → ℕ)
    {k : V} {F : V → V} {B : V → V → V → V → V}
    (hB : IsInternalSetDeterministicBody (r : V) F B) (hσ : ∀ i, (σ i : V) ∈ k)
    {X n t p : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalSetBodyReindex σ B X n t p) :=
  (internalSetBodyReindex_deterministic σ hB hσ).bounded ht hp

theorem internalSetBodyReindex_eliminates {r : ℕ} (σ : Fin r → ℕ)
    {k : V} {F : V → V} {B : V → V → V → V → V}
    (hB : IsInternalSetDeterministicBody (r : V) F B) (hσ : ∀ i, (σ i : V) ∈ k)
    {X n t p : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination
      (fun w ↦ F (internalSetArgumentSelectionMap σ w)) X n t p
      (internalSetBodyReindex σ B X n t p) :=
  (internalSetBodyReindex_deterministic σ hB hσ).eliminates ht hp

/-- A fixed external index with arbitrary native input arity. The raw
lookup is total; its semantic contract separately requires index in arity. -/
noncomputable def internalSetProjectionBody (i : ℕ) (X n t p : V) : V :=
  internalSetBoundedInstantiateBody X n (t ‘ (i : V)) p

instance internalSetProjectionBody.definable (i : ℕ) :
    ℒₛₑₜ-function₄[V] (internalSetProjectionBody i) := by
  let : ℒₛₑₜ-function₄[V] internalSetBoundedInstantiateBody :=
    internalSetBoundedInstantiateBody_function_definable
  unfold internalSetProjectionBody
  exact Language.DefinableFunction₄.comp (F := internalSetBoundedInstantiateBody)
    (.projection 0) (.projection 1)
    (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (i : V)))
    (.projection 3)

theorem internalSetProjectionBody_deterministic (i : ℕ) {k : V} (hi : (i : V) ∈ k) :
    IsInternalSetDeterministicBody k (fun w ↦ w ‘ (i : V)) (internalSetProjectionBody i) := by
  refine ⟨?_, ?_⟩
  · intro M w _hM _hC hw
    exact range_subset_of_mem_function hw _ (value_mem_range hw hi)
  · intro X n t p ht hp
    have hTerm : IsInternalSetTerm X n (t ‘ (i : V)) :=
      mem_internalSetTerms.mp (range_subset_of_mem_function ht _ (value_mem_range ht hi))
    refine ⟨internalSetBoundedInstantiateBody_bounded hTerm hp, ?_⟩
    intro M ε v _hM _hC hε hv
    simpa only [internalSetProjectionBody, internalSetSubstitutionValues_value ht hε hv hi] using
      internalSetEval_boundedInstantiateBody hTerm hp.formula hε hv

/-- Normalize the operation only, retaining the exact reindexed pair
body program. This also handles repetitions and noninjective selectors. -/
theorem internalGodelKPairBodyReindex_deterministic (σ : Fin 2 → ℕ)
    {k : V} (hσ : ∀ i, (σ i : V) ∈ k) :
    IsInternalSetDeterministicBody k
      (fun w ↦ ⟨w ‘ (σ 0 : V), w ‘ (σ 1 : V)⟩ₖ)
      (internalSetBodyReindex σ internalGodelKPairBody) := by
  apply (internalSetBodyReindex_deterministic σ internalGodelKPairBody_deterministic hσ).congr
  intro w
  have h0 : (internalSetArgumentSelectionMap σ w) ‘ (0 : V) = w ‘ (σ 0 : V) :=
    internalSetArgumentSelectionMap_value σ w (0 : Fin 2)
  have h1 : (internalSetArgumentSelectionMap σ w) ‘ (1 : V) = w ‘ (σ 1 : V) :=
    internalSetArgumentSelectionMap_value σ w (1 : Fin 2)
  exact congrArg₂ (kpair (V := V)) h0 h1

private theorem body_reindex_finite_indices {r j : ℕ} (σ : Fin r → ℕ)
    (hσ : ∀ i, σ i < j) : ∀ i, (σ i : V) ∈ (j : V) :=
  fun i ↦ (SetSyntaxQuotation.natCode_mem_iff (σ i) j).mpr (hσ i)

/-- The left-nested triple output body, built from two actual KPair
body calls and the generic projection body. No output graph is selected. -/
noncomputable def internalGodelTripleBody (X n t p : V) : V :=
  internalSetBinaryBodyComposition internalGodelKPairBody
    (internalSetBodyReindex (![0, 1] : Fin 2 → ℕ) internalGodelKPairBody)
    (internalSetProjectionBody 2) X n t p

instance internalGodelTripleBody.definable : ℒₛₑₜ-function₄[V] internalGodelTripleBody := by
  unfold internalGodelTripleBody
  infer_instance

theorem internalGodelTripleBody_deterministic :
    IsInternalSetDeterministicBody (3 : V)
      (fun w ↦ ⟨⟨w ‘ (0 : V), w ‘ (1 : V)⟩ₖ, w ‘ (2 : V)⟩ₖ) internalGodelTripleBody := by
  have h01 : ∀ i : Fin 2, ((![0, 1] : Fin 2 → ℕ) i : V) ∈ (3 : V) := by
    exact body_reindex_finite_indices _ (by decide)
  have h2 : ((2 : ℕ) : V) ∈ (3 : V) :=
    (SetSyntaxQuotation.natCode_mem_iff 2 3).mpr (by decide)
  apply (internalSetBinaryBodyComposition_deterministic internalGodelKPairBody_deterministic
    (internalGodelKPairBodyReindex_deterministic (![0, 1] : Fin 2 → ℕ) h01)
    (internalSetProjectionBody_deterministic 2 h2)).congr
  intro w
  exact congrArg₂ (kpair (V := V))
    (internalSetBinaryArgumentMap_zero _ _) (internalSetBinaryArgumentMap_one _ _)

theorem internalGodelTripleBody_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (3 : V)) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelTripleBody X n t p) :=
  internalGodelTripleBody_deterministic.bounded ht hp

theorem internalGodelTripleBody_eliminates {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (3 : V)) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination
      (fun w ↦ ⟨⟨w ‘ (0 : V), w ‘ (1 : V)⟩ₖ, w ‘ (2 : V)⟩ₖ) X n t p
      (internalGodelTripleBody X n t p) := internalGodelTripleBody_deterministic.eliminates ht hp

theorem internalGodelTripleBody_mem_cumulativeHierarchy_omega {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (3 : V)) (hp : IsInternalBoundedFormula X (succ n) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalGodelTripleBody X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalGodelTripleBody_bounded ht hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

/-- Generic triple argument transport, with left nesting preserved. -/
theorem internalGodelTripleBodyReindex_deterministic (σ : Fin 3 → ℕ)
    {k : V} (hσ : ∀ i, (σ i : V) ∈ k) :
    IsInternalSetDeterministicBody k
      (fun w ↦ ⟨⟨w ‘ (σ 0 : V), w ‘ (σ 1 : V)⟩ₖ, w ‘ (σ 2 : V)⟩ₖ)
      (internalSetBodyReindex σ internalGodelTripleBody) := by
  apply (internalSetBodyReindex_deterministic σ internalGodelTripleBody_deterministic hσ).congr
  intro w
  have h0 : (internalSetArgumentSelectionMap σ w) ‘ (0 : V) = w ‘ (σ 0 : V) :=
    internalSetArgumentSelectionMap_value σ w (0 : Fin 3)
  have h1 : (internalSetArgumentSelectionMap σ w) ‘ (1 : V) = w ‘ (σ 1 : V) :=
    internalSetArgumentSelectionMap_value σ w (1 : Fin 3)
  have h2 : (internalSetArgumentSelectionMap σ w) ‘ (2 : V) = w ‘ (σ 2 : V) :=
    internalSetArgumentSelectionMap_value σ w (2 : Fin 3)
  exact congrArg₂ (kpair (V := V)) (congrArg₂ (kpair (V := V)) h0 h1) h2

/-- For a genuine pair-component input map [x,y]. ProductRows already
swaps its temporary [y, x] prefix, so this is not an extra product swap. -/
noncomputable def internalGodelSwappedPairBody (X n t p : V) : V :=
  internalSetBodyReindex (![1, 0] : Fin 2 → ℕ) internalGodelKPairBody X n t p

instance internalGodelSwappedPairBody.definable : ℒₛₑₜ-function₄[V] internalGodelSwappedPairBody
  := by
  unfold internalGodelSwappedPairBody
  infer_instance

theorem internalGodelSwappedPairBody_deterministic :
    IsInternalSetDeterministicBody (2 : V)
      (fun w ↦ ⟨w ‘ (1 : V), w ‘ (0 : V)⟩ₖ) internalGodelSwappedPairBody :=
  internalGodelKPairBodyReindex_deterministic (![1, 0] : Fin 2 → ℕ)
    (body_reindex_finite_indices _ (by decide))

/-- Input-map route [x,y,u,z] to [x,y,z], ignoring coordinate 2 only.
The bound tail n is unchanged. TripleRows already erases its temporary
bound slot by PrefixSubst[0, 1, 3]; that separate route is not doubled here. -/
noncomputable def internalGodelTripleErasedIntermediateBody (X n t p : V) : V :=
  internalSetBodyReindex (![0, 1, 3] : Fin 3 → ℕ) internalGodelTripleBody X n t p

instance internalGodelTripleErasedIntermediateBody.definable :
    ℒₛₑₜ-function₄[V] internalGodelTripleErasedIntermediateBody := by
  unfold internalGodelTripleErasedIntermediateBody
  infer_instance

theorem internalGodelTripleErasedIntermediateBody_deterministic :
    IsInternalSetDeterministicBody (4 : V)
      (fun w ↦ ⟨⟨w ‘ (0 : V), w ‘ (1 : V)⟩ₖ, w ‘ (3 : V)⟩ₖ)
      internalGodelTripleErasedIntermediateBody :=
  internalGodelTripleBodyReindex_deterministic (![0, 1, 3] : Fin 3 → ℕ)
    (body_reindex_finite_indices _ (by decide))

/-- Current TripleRows gives [x,y,z]; cycle output is <<z,x>,y>. -/
noncomputable def internalGodelTripleCycleBody (X n t p : V) : V :=
  internalSetBodyReindex (![2, 0, 1] : Fin 3 → ℕ) internalGodelTripleBody X n t p

instance internalGodelTripleCycleBody.definable : ℒₛₑₜ-function₄[V] internalGodelTripleCycleBody
  := by
  unfold internalGodelTripleCycleBody
  infer_instance

theorem internalGodelTripleCycleBody_deterministic :
    IsInternalSetDeterministicBody (3 : V)
      (fun w ↦ ⟨⟨w ‘ (2 : V), w ‘ (0 : V)⟩ₖ, w ‘ (1 : V)⟩ₖ) internalGodelTripleCycleBody :=
  internalGodelTripleBodyReindex_deterministic (![2, 0, 1] : Fin 3 → ℕ)
    (body_reindex_finite_indices _ (by decide))

/-- Current TripleRows gives [x,y,z]; swap output is <<x,z>,y>. -/
noncomputable def internalGodelTripleSwapBody (X n t p : V) : V :=
  internalSetBodyReindex (![0, 2, 1] : Fin 3 → ℕ) internalGodelTripleBody X n t p

instance internalGodelTripleSwapBody.definable : ℒₛₑₜ-function₄[V] internalGodelTripleSwapBody := by
  unfold internalGodelTripleSwapBody
  infer_instance

theorem internalGodelTripleSwapBody_deterministic :
    IsInternalSetDeterministicBody (3 : V)
      (fun w ↦ ⟨⟨w ‘ (0 : V), w ‘ (2 : V)⟩ₖ, w ‘ (1 : V)⟩ₖ) internalGodelTripleSwapBody :=
  internalGodelTripleBodyReindex_deterministic (![0, 2, 1] : Fin 3 → ℕ)
    (body_reindex_finite_indices _ (by decide))

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelComponentEnumerators -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Identity on a fixed fresh prefix, not the reversed binary composition
map. The native tail is absent from this finite argument map. -/
noncomputable def internalSetComponentArgumentMap (r : ℕ) : V :=
  internalSetFiniteTupleMap (fun i : Fin r ↦ internalSetBvar (i.val : V))

theorem internalSetComponentArgumentMap_mem_function (r : ℕ) {X n : V}
    (hn : n ∈ (ω : V)) :
    internalSetComponentArgumentMap r ∈
      internalSetTerms X (internalSetNativeContext r n) ^ (r : V) := by
  apply (internalSetFiniteTupleMap_mem_function_iff _ _).mpr
  intro i
  exact mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr
    ⟨internalSetNativeContext_mem_omega hn r, internalSetNativeContext_prefixIndex hn i⟩)

/-- Compile the supplied output body on the fresh components, then erase
those components from the continuation. No body is chosen from a semantic
existence theorem. Ordinary free names are left unchanged. -/
noncomputable def internalSetComponentBody (r : ℕ)
    (B : V → V → V → V → V) (X n p : V) : V :=
  B X (internalSetNativeContext r n) (internalSetComponentArgumentMap r)
    (internalSetBoundedBodyLift r X n p)

instance internalSetComponentBody.definable (r : ℕ)
    (B : V → V → V → V → V) [ℒₛₑₜ-function₄[V] B] :
    ℒₛₑₜ-function₃[V] (internalSetComponentBody r B) := by
  let := internalSetNativeContext_function_definable (V := V) r
  let := internalSetBoundedBodyLift_function_definable (V := V) r
  unfold internalSetComponentBody
  exact Language.DefinableFunction₄.comp (F := B) (.projection 0)
    (Language.DefinableFunction₁.comp (F := internalSetNativeContext r) (.projection 1))
    (.const _) (Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift r)
      (.projection 0) (.projection 1) (.projection 2))

theorem internalSetComponentBody_bounded {r : ℕ} {F : V → V}
    {B : V → V → V → V → V}
    (hB : IsInternalSetDeterministicBody (r : V) F B) {X n p : V}
    (hn : n ∈ (ω : V)) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X (internalSetNativeContext r n)
      (internalSetComponentBody r B X n p) :=
  hB.bounded (internalSetComponentArgumentMap_mem_function r hn)
    (internalSetBoundedBodyLift_bounded hn hp r)

theorem eval_internalSetComponentBody {r : ℕ} {F : V → V}
    {B : V → V → V → V → V}
    (hB : IsInternalSetDeterministicBody (r : V) F B)
    {M X n p ε v : V} (hp : IsInternalBoundedFormula X (succ n) p)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v)
    (w : Fin r → V) (hw : ∀ i, w i ∈ M) :
    InternalSetEval M X ε (internalAssignmentPrefix M n w v)
      (internalSetComponentBody r B X n p) ↔
      InternalSetEval M X ε (assignmentPrepend M n (F (quoteNativeTuple w)) v) p := by
  have ht := internalSetComponentArgumentMap_mem_function (X := X) r hv.1
  have hLift := internalSetBoundedBodyLift_bounded hv.1 hp r
  have hPref := internalAssignmentPrefix_valid hv hw
  have h := hB.eval ht hLift hM hC hε hPref
  have hTerms : ∀ i : Fin r,
      IsInternalSetTerm X (internalSetNativeContext r n) (internalSetBvar (i.val : V)) :=
    fun i ↦ isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hv.1 r, internalSetNativeContext_prefixIndex hv.1 i⟩
  have he : internalSetSubstitutionValues M ε (internalAssignmentPrefix M n w v)
      (internalSetComponentArgumentMap r) = quoteNativeTuple w := by
    change internalSetSubstitutionValues M ε (internalAssignmentPrefix M n w v)
      (quoteNativeTuple (fun i : Fin r ↦ internalSetBvar (i.val : V))) = _
    rw [internalSetSubstitutionValues_quoteNativeTuple _ hTerms hε hPref]
    congr 1
    funext i
    rw [internalSetTermValue_bvar, internalAssignmentPrefix_value hv hw]
  rw [he] at h
  have hz := hB.value_mem M _ hM hC (quoteNativeTuple_mem_function w hw)
  exact h.trans (internalSetEval_boundedBodyLift hp.formula hε hv hz hw)

private theorem component_pair_eval {g : V → V → V}
    {B : V → V → V → V → V}
    (hB : IsInternalSetDeterministicBody (2 : V)
      (fun w ↦ g (w ‘ (0 : V)) (w ‘ (1 : V))) B)
    {M X n p ε v x y : V} (hp : IsInternalBoundedFormula X (succ n) p)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) (hx : x ∈ M) (hy : y ∈ M) :
    InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y] v)
      (internalSetComponentBody 2 B X n p) ↔
      InternalSetEval M X ε (assignmentPrepend M n (g x y) v) p := by
  have hw : ∀ i : Fin 2, (![x, y] : Fin 2 → V) i ∈ M :=
    Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i))
  have h := eval_internalSetComponentBody hB hp hM hC hε hv ![x, y] hw
  have h0 : (quoteNativeTuple ![x, y]) ‘ (0 : V) = x := quoteNativeTuple_value ![x, y] 0
  have h1 : (quoteNativeTuple ![x, y]) ‘ (1 : V) = y := quoteNativeTuple_value ![x, y] 1
  simpa only [h0, h1] using h

private theorem component_closed_pair {M x y : V}
    (hC : IsClosedUnderGodelOperations (fun a ↦ a ∈ M)) (hx : x ∈ M) (hy : y ∈ M) :
    (⟨x, y⟩ₖ : V) ∈ M := by
  have h := hC.doubleton (hC.doubleton hx hx) (hC.doubleton hx hy)
  have he : doubleton (doubleton x x) (doubleton x y) = (⟨x, y⟩ₖ : V) := by
    unfold kpair
    rw [pair_eq_doubleton, pair_eq_doubleton]
    rfl
  exact he ▸ h

private theorem component_pair_members {M x y : V}
    (hM : IsTransitive M) (hxy : (⟨x, y⟩ₖ : V) ∈ M) : x ∈ M ∧ y ∈ M := by
  have hd : doubleton x y ∈ (⟨x, y⟩ₖ : V) := by simp [kpair, ← pair_eq_doubleton]
  have hD := hM.transitive _ hxy _ hd
  exact ⟨hM.transitive _ hD _ (by simp), hM.transitive _ hD _ (by simp)⟩

/-- ProductRows already presents [x,y]. The ordinary pair body is used,
not the swapped pair body and not the reversed composition argument map. -/
noncomputable def internalGodelProdEnumeration (X n t p : V) : V :=
  internalGodelProductRowsEnumeration X n t
    (internalSetComponentBody 2 internalGodelKPairBody X n p)

instance internalGodelProdEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelProdEnumeration := by
  unfold internalGodelProdEnumeration
  exact Language.DefinableFunction₄.comp (F := internalGodelProductRowsEnumeration)
    (.projection 0) (.projection 1) (.projection 2)
    (Language.DefinableFunction₃.comp (F := internalSetComponentBody 2 internalGodelKPairBody)
      (.projection 0) (.projection 1) (.projection 3))

theorem internalGodelProdEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ (w ‘ (0 : V)) ×ˢ (w ‘ (1 : V))) internalGodelProdEnumeration := by
  refine ⟨internalGodelProdPresentation.value_mem, ?_, ?_⟩
  · intro X n t p ht hp
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (2 : V))))
    exact internalGodelProductRowsEnumeration_bounded ht
      (internalSetComponentBody_bounded internalGodelKPairBody_deterministic ht0.1 hp)
  · intro X n t p ht hp M ε v hM hC hε hv
    have hb := internalSetComponentBody_bounded internalGodelKPairBody_deterministic hv.1 hp
    unfold internalGodelProdEnumeration
    rw [eval_internalGodelProductRowsEnumeration ht hb hε hv]
    constructor
    · rintro ⟨x, hx, hxt, y, hy, hyt, hp'⟩
      exact ⟨⟨x, y⟩ₖ, component_closed_pair hC hx hy, kpair_mem_iff.mpr ⟨hxt, hyt⟩,
        (component_pair_eval internalGodelKPairBody_deterministic hp hM hC hε hv hx hy).mp hp'⟩
    · rintro ⟨a, _ha, ha, hpa⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp ha
      have hw := internalSetSubstitutionValues_mem_function ht hε hv
      have hxM := hM.transitive _
        (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (0 : V) ∈ (2 : V)))) _ hx
      have hyM := hM.transitive _
        (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (1 : V) ∈ (2 : V)))) _ hy
      exact ⟨x, hxM, hx, y, hyM, hy,
        (component_pair_eval internalGodelKPairBody_deterministic hp hM hC hε hv hxM hyM).mpr hpa⟩

/-- Only genuine input pairs are enumerated. Reversal occurs once, in
the supplied swapped-pair output body. -/
noncomputable def internalGodelInverseEnumeration (X n t p : V) : V :=
  internalSetPairRowsEnumeration X n (t ‘ (0 : V))
    (internalSetComponentBody 2 internalGodelSwappedPairBody X n p)

instance internalGodelInverseEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelInverseEnumeration := by
  unfold internalGodelInverseEnumeration
  exact Language.DefinableFunction₄.comp (F := internalSetPairRowsEnumeration)
    (.projection 0) (.projection 1)
    (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
    (Language.DefinableFunction₃.comp (F := internalSetComponentBody 2 internalGodelSwappedPairBody)
      (.projection 0) (.projection 1) (.projection 3))

theorem internalGodelInverseEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ inverse (w ‘ (0 : V))) internalGodelInverseEnumeration := by
  refine ⟨internalGodelInversePresentation.value_mem, ?_, ?_⟩
  · intro X n t p ht hp
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (1 : V))))
    exact internalSetPairRowsEnumeration_bounded ht0
      (internalSetComponentBody_bounded internalGodelSwappedPairBody_deterministic ht0.1 hp)
  · intro X n t p ht hp M ε v hM hC hε hv
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (1 : V))))
    have hb := internalSetComponentBody_bounded internalGodelSwappedPairBody_deterministic hv.1 hp
    unfold internalGodelInverseEnumeration
    rw [eval_internalSetPairRowsEnumeration ht0 hb hM hε hv]
    change _ ↔ ∃ a ∈ M, a ∈ inverse ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∧ _
    rw [internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (1 : V))]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, hp'⟩
      exact ⟨⟨y, x⟩ₖ, component_closed_pair hC hy hx, mem_inverse_iff.mpr ⟨x, y, hxy, rfl⟩,
        (component_pair_eval (g := fun x y : V ↦ (⟨y, x⟩ₖ : V))
          (B := internalGodelSwappedPairBody) internalGodelSwappedPairBody_deterministic hp hM hC
            hε hv hx hy).mp hp'⟩
    · rintro ⟨a, _ha, ha, hpa⟩
      obtain ⟨x, y, hxy, rfl⟩ := mem_inverse_iff.mp ha
      obtain ⟨hx, hy⟩ := component_pair_members hM (hM.transitive _ (ht0.value_mem hε hv) _ hxy)
      exact ⟨x, hx, y, hy, hxy,
        (component_pair_eval (g := fun x y : V ↦ (⟨y, x⟩ₖ : V))
          (B := internalGodelSwappedPairBody) internalGodelSwappedPairBody_deterministic hp hM hC
            hε hv hx hy).mpr hpa⟩

private noncomputable def componentTripleOutput (cycle : Bool) (x y z : V) : V :=
  if cycle then ⟨⟨z, x⟩ₖ, y⟩ₖ else ⟨⟨x, z⟩ₖ, y⟩ₖ

noncomputable def internalGodelTriplePermutationBody (cycle : Bool) : V → V → V → V → V :=
  if cycle then internalGodelTripleCycleBody else internalGodelTripleSwapBody

private theorem componentTripleBody_deterministic (cycle : Bool) :
    IsInternalSetDeterministicBody (3 : V)
      (fun w ↦ componentTripleOutput cycle (w ‘ (0 : V)) (w ‘ (1 : V)) (w ‘ (2 : V)))
      (internalGodelTriplePermutationBody cycle) := by
  cases cycle
  · exact internalGodelTripleSwapBody_deterministic
  · exact internalGodelTripleCycleBody_deterministic

/-- TripleRows already removes its temporary pair slot and presents
[x, y, z]. Only the chosen output permutation remains to be applied. -/
noncomputable def internalGodelTriplePermutationEnumeration (cycle : Bool) (X n t p : V) : V :=
  internalSetTripleRowsEnumeration X n (t ‘ (0 : V))
    (internalSetComponentBody 3 (internalGodelTriplePermutationBody cycle) X n p)

instance internalGodelTriplePermutationEnumeration.definable (cycle : Bool) :
    ℒₛₑₜ-function₄[V] (internalGodelTriplePermutationEnumeration cycle) := by
  have : ℒₛₑₜ-function₄[V] (internalGodelTriplePermutationBody (V := V) cycle) := by
    cases cycle
    · change ℒₛₑₜ-function₄[V] internalGodelTripleSwapBody
      infer_instance
    · change ℒₛₑₜ-function₄[V] internalGodelTripleCycleBody
      infer_instance
  unfold internalGodelTriplePermutationEnumeration
  exact Language.DefinableFunction₄.comp (F := internalSetTripleRowsEnumeration)
    (.projection 0) (.projection 1)
    (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
    (Language.DefinableFunction₃.comp (F :=
      internalSetComponentBody 3 (internalGodelTriplePermutationBody cycle))
      (.projection 0) (.projection 1) (.projection 3))

theorem internalGodelTriplePermutationEnumeration_deterministic (cycle : Bool) :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ if cycle then tripleCycle (w ‘ (0 : V)) else tripleSwap (w ‘ (0 : V)))
      (internalGodelTriplePermutationEnumeration cycle) := by
  have hB := componentTripleBody_deterministic (V := V) cycle
  refine ⟨(internalGodelTriplePermutationPresentation cycle).value_mem, ?_, ?_⟩
  · intro X n t p ht hp
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (1 : V))))
    exact internalSetTripleRowsEnumeration_bounded ht0
      (internalSetComponentBody_bounded (r := 3) hB ht0.1 hp)
  · intro X n t p ht hp M ε v hM hC hε hv
    have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (1 : V))))
    have hb := internalSetComponentBody_bounded (r := 3) hB hv.1 hp
    have heBody (x y z : V) (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) :
        InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y, z] v)
          (internalSetComponentBody 3 (internalGodelTriplePermutationBody cycle) X n p) ↔
        InternalSetEval M X ε
          (assignmentPrepend M n (componentTripleOutput cycle x y z) v) p := by
      have hw : ∀ i : Fin 3, (![x, y, z] : Fin 3 → V) i ∈ M :=
        Fin.cases hx (Fin.cases hy (Fin.cases hz (fun i ↦ Fin.elim0 i)))
      have h := eval_internalSetComponentBody hB hp hM hC hε hv ![x, y, z] hw
      have h0 : (quoteNativeTuple ![x, y, z]) ‘ (0 : V) = x := quoteNativeTuple_value ![x, y, z] 0
      have h1 : (quoteNativeTuple ![x, y, z]) ‘ (1 : V) = y := quoteNativeTuple_value ![x, y, z] 1
      have h2 : (quoteNativeTuple ![x, y, z]) ‘ (2 : V) = z := quoteNativeTuple_value ![x, y, z] 2
      simpa only [h0, h1, h2] using h
    unfold internalGodelTriplePermutationEnumeration
    rw [eval_internalSetTripleRowsEnumeration ht0 hb hM hε hv]
    change _ ↔ ∃ a ∈ M, a ∈
      (if cycle then tripleCycle ((internalSetSubstitutionValues M ε v t) ‘ (0 : V))
       else tripleSwap ((internalSetSubstitutionValues M ε v t) ‘ (0 : V))) ∧ _
    rw [internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (1 : V))]
    constructor
    · rintro ⟨x, hx, y, hy, z, hz, hxyz, hp'⟩
      have ho : componentTripleOutput cycle x y z ∈ M := by
        cases cycle
        · exact component_closed_pair hC (component_closed_pair hC hx hz) hy
        · exact component_closed_pair hC (component_closed_pair hC hz hx) hy
      refine ⟨componentTripleOutput cycle x y z, ho, ?_, (heBody x y z hx hy hz).mp hp'⟩
      cases cycle
      · exact mem_tripleSwap_iff.mpr ⟨x, y, z, hxyz, rfl⟩
      · exact mem_tripleCycle_iff.mpr ⟨x, y, z, hxyz, rfl⟩
    · rintro ⟨a, _ha, ha, hpa⟩
      have hData : ∃ x y z, (⟨⟨x, y⟩ₖ, z⟩ₖ : V) ∈ internalSetTermValue ε v (t ‘ (0 : V)) ∧
          a = componentTripleOutput cycle x y z := by
        cases cycle
        · exact mem_tripleSwap_iff.mp ha
        · exact mem_tripleCycle_iff.mp ha
      obtain ⟨x, y, z, hxyz, rfl⟩ := hData
      obtain ⟨hxy, hz⟩ := component_pair_members hM (hM.transitive _ (ht0.value_mem hε hv) _ hxyz)
      obtain ⟨hx, hy⟩ := component_pair_members hM hxy
      exact ⟨x, hx, y, hy, z, hz, hxyz, (heBody x y z hx hy hz).mpr hpa⟩

noncomputable def internalGodelTripleCycleEnumeration : V → V → V → V → V :=
  internalGodelTriplePermutationEnumeration true

noncomputable def internalGodelTripleSwapEnumeration : V → V → V → V → V :=
  internalGodelTriplePermutationEnumeration false

instance internalGodelTripleCycleEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelTripleCycleEnumeration := by
  unfold internalGodelTripleCycleEnumeration
  infer_instance

instance internalGodelTripleSwapEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelTripleSwapEnumeration := by
  unfold internalGodelTripleSwapEnumeration
  infer_instance

theorem internalGodelTripleCycleEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ tripleCycle (w ‘ (0 : V))) internalGodelTripleCycleEnumeration :=
  internalGodelTriplePermutationEnumeration_deterministic true

theorem internalGodelTripleSwapEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ tripleSwap (w ‘ (0 : V))) internalGodelTripleSwapEnumeration :=
  internalGodelTriplePermutationEnumeration_deterministic false

/-- Output grammar gives HF from pointwise HF names. This is not the
existence of a finite production certificate for the enumerator. -/
theorem internalSetDeterministicEnumerator_output_mem_cumulativeHierarchy_omega
    {k : V} {F : V → V} {E : V → V → V → V → V}
    (hE : IsInternalSetDeterministicEnumerator k F E) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    E X n t p ∈ cumulativeHierarchy (ω : V) :=
  (hE.bounded ht hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFiniteBodyCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Literal production after a fixed finite selection of the input map.
Arguments are y, X, n, t, p, W. The actual selected map and both inner supports
are kept unchanged under enlargement of the outer support. -/
def boundedInternalSetBodyReindexWitness {r : ℕ} (σ : Fin r → ℕ)
    (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7
    ((boundedInternalSetArgumentSelectionMapWitness σ).subst ![#2, #6, #1] ⋏
      φ.subst ![#3, #4, #5, #2, #7, #0])))

theorem boundedInternalSetBodyReindexWitness_membershipBounded {r : ℕ}
    (σ : Fin r → ℕ) {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetBodyReindexWitness σ φ) :=
  .bex #5 (.bex #6 (.bex #7
    (.and ((boundedInternalSetArgumentSelectionMapWitness_membershipBounded σ).subst _)
      (hφ.subst _))))

/-- The fixed native numeral, actual total lookup, and actual body
instantiation support certify projection. Raw soundness has no input guard. -/
def boundedInternalSetProjectionBodyWitness (i : ℕ) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedNumeralGraph i #2 ⋏ boundedValueGraph #1 #6 #2 ⋏
      boundedInternalSetBodyInstantiationWitness.subst ![#3, #4, #5, #1, #7, #0])))

theorem boundedInternalSetProjectionBodyWitness_membershipBounded (i : ℕ) :
    IsMembershipBounded (boundedInternalSetProjectionBodyWitness i) :=
  .bex #5 (.bex #6 (.bex #7
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedValueGraph_membershipBounded _ _ _)
        (boundedInternalSetBodyInstantiationWitness_membershipBounded.subst _)))))

local notation "φKPairBody" =>
  boundedInternalSetBinaryBodyWitness
    (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)
    (boundedInternalSetRepeatFirstBodyWitness
      (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness))
    (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)

/-- Actual left-nested triple-body production: two named KPair calls,
one fixed coordinate selection, and the primitive third projection. -/
def boundedInternalGodelTripleBodyWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetBinaryBodyWitness φKPairBody
    (boundedInternalSetBodyReindexWitness (![0, 1] : Fin 2 → ℕ) φKPairBody)
    (boundedInternalSetProjectionBodyWitness 2)

theorem boundedInternalGodelTripleBodyWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelTripleBodyWitness := by
  have hD := boundedInternalSetDeterministicBodyWitness_membershipBounded
    boundedInternalGodelDoubletonEnumerationWitness_membershipBounded
  have hP := boundedInternalSetBinaryBodyWitness_membershipBounded hD
    (boundedInternalSetRepeatFirstBodyWitness_membershipBounded hD) hD
  exact boundedInternalSetBinaryBodyWitness_membershipBounded hP
    (boundedInternalSetBodyReindexWitness_membershipBounded _ hP)
    (boundedInternalSetProjectionBodyWitness_membershipBounded 2)

variable {V : Type*} [SetStructure V]

theorem eval_boundedInternalSetBodyReindexWitness_iff {r : ℕ}
    (σ : Fin r → ℕ) (φ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetBodyReindexWitness σ φ) ↔
      ∃ s ∈ e 5, ∃ WS ∈ e 5, ∃ WB ∈ e 5,
        (V ⊧/![s, e 3, WS] (boundedInternalSetArgumentSelectionMapWitness σ)) ∧
          V ⊧/![e 0, e 1, e 2, s, e 4, WB] φ := by
  have hMap (ρ : Fin 9 → V) :
      V ⊧/ρ ((boundedInternalSetArgumentSelectionMapWitness σ).subst ![#2, #6, #1]) ↔
        V ⊧/![ρ 2, ρ 6, ρ 1] (boundedInternalSetArgumentSelectionMapWitness σ) := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#2, #6, #1] : Fin 3 → Semiterm ℒₛₑₜ Empty 9) = ![ρ 2, ρ 6, ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hBody (ρ : Fin 9 → V) :
      V ⊧/ρ (φ.subst ![#3, #4, #5, #2, #7, #0]) ↔
        V ⊧/![ρ 3, ρ 4, ρ 5, ρ 2, ρ 7, ρ 0] φ := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#3, #4, #5, #2, #7, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 9) =
        ![ρ 3, ρ 4, ρ 5, ρ 2, ρ 7, ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetBodyReindexWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar, Matrix.cons_val, hMap, hBody]

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetProjectionBodyWitness_iff (i : ℕ) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetProjectionBodyWitness i) ↔
      ∃ j ∈ e 5, ∃ u ∈ e 5, ∃ WI ∈ e 5,
        j = (i : V) ∧ u = (e 3) ‘ j ∧
          V ⊧/![e 0, e 1, e 2, u, e 4, WI] boundedInternalSetBodyInstantiationWitness := by
  have hBody (ρ : Fin 9 → V) :
      V ⊧/ρ (boundedInternalSetBodyInstantiationWitness.subst ![#3, #4, #5, #1, #7, #0]) ↔
        V ⊧/![ρ 3, ρ 4, ρ 5, ρ 1, ρ 7, ρ 0] boundedInternalSetBodyInstantiationWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#3, #4, #5, #1, #7, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 9) =
        ![ρ 3, ρ 4, ρ 5, ρ 1, ρ 7, ρ 0] := by
      funext j
      fin_cases j <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetProjectionBodyWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar, Matrix.cons_val, hBody,
    eval_boundedNumeralGraph_iff, eval_boundedValueGraph_iff]

attribute [local irreducible] boundedInternalSetBodyReindexWitness
  boundedInternalSetProjectionBodyWitness

variable {r : ℕ} {k : V} {B : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

theorem boundedInternalSetBodyReindexWitness_sound (σ : Fin r → ℕ)
    (hP : IsInternalSetBoundedSourceProduction (r : V) B φ) {y X n t p W : V}
    (h : V ⊧/![y, X, n, t, p, W] (boundedInternalSetBodyReindexWitness σ φ)) :
    y = internalSetBodyReindex σ B X n t p := by
  obtain ⟨s, _hs, WS, _hWS, WB, _hWB, hMap, hBody⟩ :=
    (eval_boundedInternalSetBodyReindexWitness_iff σ φ _).mp h
  have hs := boundedInternalSetArgumentSelectionMapWitness_sound σ hMap
  simpa only [internalSetBodyReindex, Matrix.cons_val, hs] using hP.sound hBody

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem boundedInternalSetBodyReindexWitness_mono_support (σ : Fin r → ℕ)
    {y X n t p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y, X, n, t, p, W] (boundedInternalSetBodyReindexWitness σ φ)) :
    V ⊧/![y, X, n, t, p, D] (boundedInternalSetBodyReindexWitness σ φ) := by
  obtain ⟨s, hs, WS, hWS, WB, hWB, hRest⟩ :=
    (eval_boundedInternalSetBodyReindexWitness_iff σ φ _).mp h
  exact (eval_boundedInternalSetBodyReindexWitness_iff σ φ _).mpr
    ⟨s, hWD _ hs, WS, hWD _ hWS, WB, hWD _ hWB, hRest⟩

theorem boundedInternalSetProjectionBodyWitness_sound (i : ℕ) {y X n t p W : V}
    (h : V ⊧/![y, X, n, t, p, W] (boundedInternalSetProjectionBodyWitness i)) :
    y = internalSetProjectionBody i X n t p := by
  obtain ⟨j, _hj, u, _hu, WI, _hWI, rfl, rfl, hInst⟩ :=
    (eval_boundedInternalSetProjectionBodyWitness_iff i _).mp h
  exact (boundedInternalSetBodyInstantiationWitness_sound hInst).2.2.2

theorem boundedInternalSetProjectionBodyWitness_mono_support (i : ℕ)
    {y X n t p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y, X, n, t, p, W] (boundedInternalSetProjectionBodyWitness i)) :
    V ⊧/![y, X, n, t, p, D] (boundedInternalSetProjectionBodyWitness i) := by
  obtain ⟨j, hj, u, hu, WI, hWI, hRest⟩ :=
    (eval_boundedInternalSetProjectionBodyWitness_iff i _).mp h
  exact (eval_boundedInternalSetProjectionBodyWitness_iff i _).mpr
    ⟨j, hWD _ hj, u, hWD _ hu, WI, hWD _ hWI, hRest⟩

private theorem finite_body_certificate_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

private theorem finite_body_reindex_pack (σ : Fin r → ℕ) {y X n t p : V}
    (hMapHF : internalSetArgumentSelectionMap σ t ∈ cumulativeHierarchy (ω : V))
    (hBody : ∃ WB ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, X, n, internalSetArgumentSelectionMap σ t, p, WB] φ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, X, n, t, p, W] (boundedInternalSetBodyReindexWitness σ φ) := by
  obtain ⟨WB, hWB, hAccept⟩ := hBody
  obtain ⟨WS, hWS, hMap⟩ := exists_hf_boundedInternalSetArgumentSelectionMapWitness σ t
  let values : Fin 3 → V := ![internalSetArgumentSelectionMap σ t, WS, WB]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hMapHF, hWS, hWB, fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) := finite_body_certificate_hf values hValues
  have hMem (i : Fin 3) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨W, hW, (eval_boundedInternalSetBodyReindexWitness_iff σ φ _).mpr
    ⟨internalSetArgumentSelectionMap σ t, hMem 0, WS, hMem 1, WB, hMem 2, hMap, hAccept⟩⟩

/-- Only the finite selected map must be HF. Its typing at fixed finite
output arity proves this from whole-XHF, without HF of the original map. -/
theorem internalSetBodyReindex_complete (σ : Fin r → ℕ)
    (hP : IsInternalSetBoundedSourceProduction (r : V) B φ)
    (hσ : ∀ i, (σ i : V) ∈ k) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalSetBodyReindex σ B X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetBodyReindex σ B X n t p, X, n, t, p, W]
          (boundedInternalSetBodyReindexWitness σ φ) := by
  have hMap := internalSetArgumentSelectionMap_mem_function σ ht hσ
  have hMapHF := internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX (ofNat_mem_ω r) hMap
  obtain ⟨hyHF, WB, hWB, hAccept⟩ := hP.complete hX hMap hMapHF hp
  exact ⟨hyHF, finite_body_reindex_pack σ hMapHF ⟨WB, hWB, hAccept⟩⟩

theorem internalSetBodyReindex_production (σ : Fin r → ℕ)
    (hP : IsInternalSetBoundedSourceProduction (r : V) B φ)
    (hσ : ∀ i, (σ i : V) ∈ k) :
    IsInternalSetBoundedSourceProduction k (internalSetBodyReindex σ B)
      (boundedInternalSetBodyReindexWitness σ φ) := by
  refine ⟨boundedInternalSetBodyReindexWitness_membershipBounded σ hP.bounded,
    boundedInternalSetBodyReindexWitness_sound σ hP,
    boundedInternalSetBodyReindexWitness_mono_support σ, ?_⟩
  intro X n t p hX ht _htHF hp
  exact internalSetBodyReindex_complete σ hP hσ hX ht hp

/-- This preserves an independently supplied full-source syntax contract.
It does not promote a bounded-source producer or assert element-enumerator
semantics for the supplied syntax function. -/
theorem internalSetBodyReindex_full_production (σ : Fin r → ℕ)
    (hP : IsInternalSetEnumeratorProduction (r : V) B φ)
    (hσ : ∀ i, (σ i : V) ∈ k) :
    IsInternalSetEnumeratorProduction k (internalSetBodyReindex σ B)
      (boundedInternalSetBodyReindexWitness σ φ) := by
  refine ⟨boundedInternalSetBodyReindexWitness_membershipBounded σ hP.bounded,
    boundedInternalSetBodyReindexWitness_sound σ (.of_enumerator hP),
    boundedInternalSetBodyReindexWitness_mono_support σ, ?_⟩
  intro X n t p hX ht hp
  have hMap := internalSetArgumentSelectionMap_mem_function σ ht hσ
  have hMapHF := internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX (ofNat_mem_ω r) hMap
  obtain ⟨hyHF, WB, hWB, hAccept⟩ := hP.complete hX hMap hp
  exact ⟨hyHF, finite_body_reindex_pack σ hMapHF ⟨WB, hWB, hAccept⟩⟩

/-- Projection syntax production works for full native source grammar.
The selected term is HF from typing and whole-XHF; the original map may
have arbitrary native arity and need not itself be HF. -/
theorem internalSetProjectionBody_complete (i : ℕ) (hi : (i : V) ∈ k)
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p) :
    internalSetProjectionBody i X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetProjectionBody i X n t p, X, n, t, p, W]
          (boundedInternalSetProjectionBodyWitness i) := by
  have hu : IsInternalSetTerm X n (t ‘ (i : V)) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function ht _ (value_mem_range ht hi))
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx
  have huHF := hu.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hiHF : (i : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω i)
  obtain ⟨WI, hWI, hInst⟩ := exists_hf_boundedInternalSetBodyInstantiationWitness hX hu hp
  let values : Fin 3 → V := ![(i : V), t ‘ (i : V), WI]
  have hValues : ∀ j, values j ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hiHF, huHF, hWI, fun j ↦ Fin.elim0 j⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) := finite_body_certificate_hf values hValues
  have hMem (j : Fin 3) : values j ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨j, Finset.mem_univ j, rfl⟩
  refine ⟨internalSetBoundedInstantiateBody_mem_cumulativeHierarchy_omega hX hu hp,
    W, hW, (eval_boundedInternalSetProjectionBodyWitness_iff i _).mpr ?_⟩
  exact ⟨(i : V), hMem 0, t ‘ (i : V), hMem 1, WI, hMem 2, rfl, rfl, hInst⟩

/-- Full-source syntax production only: the contract name does not
provide an element-enumerator semantic specification. -/
theorem internalSetProjectionBody_full_production (i : ℕ) (hi : (i : V) ∈ k) :
    IsInternalSetEnumeratorProduction k (internalSetProjectionBody i)
      (boundedInternalSetProjectionBodyWitness i) := by
  refine ⟨boundedInternalSetProjectionBodyWitness_membershipBounded i,
    boundedInternalSetProjectionBodyWitness_sound i,
    boundedInternalSetProjectionBodyWitness_mono_support i, ?_⟩
  intro X n t p hX ht hp
  exact internalSetProjectionBody_complete i hi hX ht hp

theorem internalSetProjectionBody_production (i : ℕ) (hi : (i : V) ∈ k) :
    IsInternalSetBoundedSourceProduction k (internalSetProjectionBody i)
      (boundedInternalSetProjectionBodyWitness i) :=
  .of_enumerator (internalSetProjectionBody_full_production i hi)

private theorem finite_body_indices {r j : ℕ} (σ : Fin r → ℕ)
    (hσ : ∀ i, σ i < j) : ∀ i, (σ i : V) ∈ (j : V) :=
  fun i ↦ (SetSyntaxQuotation.natCode_mem_iff (σ i) j).mpr (hσ i)

/-- The triple is still a bounded-source producer. Its primitive
projection has a stronger syntax contract, not a stronger triple contract. -/
theorem internalGodelTripleBody_production :
    IsInternalSetBoundedSourceProduction (3 : V) internalGodelTripleBody
      boundedInternalGodelTripleBodyWitness := by
  have h01 : ∀ i : Fin 2, ((![0, 1] : Fin 2 → ℕ) i : V) ∈ (3 : V) := by
    exact finite_body_indices _ (by decide)
  have h2 : ((2 : ℕ) : V) ∈ (3 : V) :=
    (SetSyntaxQuotation.natCode_mem_iff 2 3).mpr (by decide)
  exact internalSetBinaryBodyComposition_production
    internalGodelKPairBody_deterministic (internalSetProjectionBody_deterministic 2 h2)
    internalGodelKPairBody_production
    (internalSetBodyReindex_production (![0, 1] : Fin 2 → ℕ) internalGodelKPairBody_production h01)
    (internalSetProjectionBody_production 2 h2)

theorem internalGodelTripleBody_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (3 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelTripleBody X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelTripleBody X n t p, X, n, t, p,
          W] boundedInternalGodelTripleBodyWitness :=
  internalGodelTripleBody_production.complete_of_native_arity (ofNat_mem_ω 3) hX ht hp

theorem internalGodelTripleBody_eq_iff_hf_bounded_certificate {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (3 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelTripleBody X n t p ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, t, p, W] boundedInternalGodelTripleBodyWitness :=
  internalGodelTripleBody_production.eq_iff_hf_certificate hX ht
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX (ofNat_mem_ω 3) ht) hp y

/-- Component-map permutation, not an extra swap of ProductRows' bound
prefix. ProductRows already presents its supplied body with [x, y]. -/
theorem internalGodelSwappedPairBody_production :
    IsInternalSetBoundedSourceProduction (2 : V) internalGodelSwappedPairBody
      (boundedInternalSetBodyReindexWitness (![1, 0] : Fin 2 → ℕ) φKPairBody) :=
  internalSetBodyReindex_production (![1, 0] : Fin 2 → ℕ) internalGodelKPairBody_production
    (finite_body_indices _ (by decide))

/-- The input-map route erases only coordinate2; it is not applied again
to a TripleRows prefix whose temporary bound coordinate was already erased. -/
theorem internalGodelTripleErasedIntermediateBody_production :
    IsInternalSetBoundedSourceProduction (4 : V) internalGodelTripleErasedIntermediateBody
      (boundedInternalSetBodyReindexWitness (![0, 1, 3] : Fin 3 →
        ℕ) boundedInternalGodelTripleBodyWitness) :=
  internalSetBodyReindex_production (![0, 1, 3] : Fin 3 → ℕ) internalGodelTripleBody_production
    (finite_body_indices _ (by decide))

theorem internalGodelTripleCycleBody_production :
    IsInternalSetBoundedSourceProduction (3 : V) internalGodelTripleCycleBody
      (boundedInternalSetBodyReindexWitness (![2, 0, 1] : Fin 3 →
        ℕ) boundedInternalGodelTripleBodyWitness) :=
  internalSetBodyReindex_production (![2, 0, 1] : Fin 3 → ℕ) internalGodelTripleBody_production
    (finite_body_indices _ (by decide))

theorem internalGodelTripleSwapBody_production :
    IsInternalSetBoundedSourceProduction (3 : V) internalGodelTripleSwapBody
      (boundedInternalSetBodyReindexWitness (![0, 2, 1] : Fin 3 →
        ℕ) boundedInternalGodelTripleBodyWitness) :=
  internalSetBodyReindex_production (![0, 2, 1] : Fin 3 → ℕ) internalGodelTripleBody_production
    (finite_body_indices _ (by decide))

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetComponentBodyCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- The unchanged identity component map is a closed finite literal.
The support coordinate is unused, including at external arity zero. -/
def boundedInternalSetComponentArgumentMapWitness (r : ℕ) : Semisentence ℒₛₑₜ 2 :=
  boundedSetCodeExprFiniteSetGraph
    (internalSetClosedBoundRenamingEntryExpr (id : Fin r → Fin r)) #0

theorem boundedInternalSetComponentArgumentMapWitness_membershipBounded (r : ℕ) :
    IsMembershipBounded (boundedInternalSetComponentArgumentMapWitness r) :=
  boundedSetCodeExprFiniteSetGraph_membershipBounded _ _

/-- Arguments y,X,n,p,C. The five bounded auxiliaries are the actual
fresh context, constant component map, lifted continuation, and the two
unchanged local certificate supports. No body is selected semantically. -/
def boundedInternalSetComponentBodyWitness (r : ℕ)
    (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8
      (boundedInternalSetFixedContextGraph r #4 #7 ⋏
        (boundedInternalSetComponentArgumentMapWitness r).subst ![#3, #9] ⋏
        (boundedInternalSetBodyLiftWitness r).subst ![#2, #6, #7, #8, #1] ⋏
        φ.subst ![#5, #6, #4, #3, #2, #0])))))

theorem boundedInternalSetComponentBodyWitness_membershipBounded (r : ℕ)
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetComponentBodyWitness r φ) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8
    (.and (boundedInternalSetFixedContextGraph_membershipBounded r #4 #7)
      (.and ((boundedInternalSetComponentArgumentMapWitness_membershipBounded r).subst ![#3, #9])
        (.and ((boundedInternalSetBodyLiftWitness_membershipBounded r).subst ![#2, #6, #7, #8, #1])
          (hφ.subst ![#5, #6, #4, #3, #2, #0]))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetComponentArgumentMapWitness_iff (r : ℕ) (e : Fin 2 → V) :
    V ⊧/e (boundedInternalSetComponentArgumentMapWitness r) ↔
      e 0 = internalSetComponentArgumentMap r := by
  have hRows :
      (fun i : Fin r ↦
        (internalSetClosedBoundRenamingEntryExpr (id : Fin r → Fin r) i).value (V := V)) =
      (fun i : Fin r ↦ (⟨(i.val : V), internalSetBvar (i.val : V)⟩ₖ : V)) := by
    funext i
    simp only [internalSetClosedBoundRenamingEntryExpr, SetCodeExpr.value, SetCodeExpr.value_nat,
      internalSetBvar]
    rfl
  unfold boundedInternalSetComponentArgumentMapWitness
  rw [eval_boundedSetCodeExprFiniteSetGraph_iff, hRows]
  rfl

theorem boundedInternalSetComponentArgumentMapWitness_sound (r : ℕ) {b C : V}
    (h : V ⊧/![b, C] (boundedInternalSetComponentArgumentMapWitness r)) :
    b = internalSetComponentArgumentMap r :=
  (eval_boundedInternalSetComponentArgumentMapWitness_iff r ![b, C]).mp h

theorem boundedInternalSetComponentArgumentMapWitness_mono_support (r : ℕ) {b C D : V}
    (_hCD : C ⊆ D)
    (h : V ⊧/![b, C] (boundedInternalSetComponentArgumentMapWitness r)) :
    V ⊧/![b, D] (boundedInternalSetComponentArgumentMapWitness r) :=
  (eval_boundedInternalSetComponentArgumentMapWitness_iff r ![b, D]).mpr
    ((eval_boundedInternalSetComponentArgumentMapWitness_iff r ![b, C]).mp h)

theorem boundedInternalSetComponentArgumentMapWitness_complete (r : ℕ) (C : V) :
    V ⊧/![internalSetComponentArgumentMap r, C]
      (boundedInternalSetComponentArgumentMapWitness r) :=
  (eval_boundedInternalSetComponentArgumentMapWitness_iff r _).mpr rfl

theorem eval_boundedInternalSetComponentBodyWitness_iff (r : ℕ)
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetComponentBodyWitness r φ) ↔
      ∃ N ∈ e 4, ∃ b ∈ e 4, ∃ L ∈ e 4, ∃ WL ∈ e 4, ∃ WB ∈ e 4,
        N = internalSetNativeContext r (e 2) ∧
          b = internalSetComponentArgumentMap r ∧
          (V ⊧/![L, e 1, e 2, e 3, WL] (boundedInternalSetBodyLiftWitness r)) ∧
          V ⊧/![e 0, e 1, N, b, L, WB] φ := by
  have hMap (ρ : Fin 10 → V) :
      V ⊧/ρ ((boundedInternalSetComponentArgumentMapWitness r).subst ![#3, #9]) ↔
      V ⊧/![ρ 3, ρ 9] (boundedInternalSetComponentArgumentMapWitness r) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘ (![#3, #9] : Fin 2 → Semiterm ℒₛₑₜ Empty 10) =
        ![ρ 3, ρ 9] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hLift (ρ : Fin 10 → V) :
      V ⊧/ρ ((boundedInternalSetBodyLiftWitness r).subst ![#2, #6, #7, #8, #1]) ↔
      V ⊧/![ρ 2, ρ 6, ρ 7, ρ 8, ρ 1] (boundedInternalSetBodyLiftWitness r) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#2, #6, #7, #8, #1] : Fin 5 → Semiterm ℒₛₑₜ Empty 10) = ![ρ 2, ρ 6, ρ 7, ρ 8, ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hBody (ρ : Fin 10 → V) :
      V ⊧/ρ (φ.subst ![#5, #6, #4, #3, #2, #0]) ↔
      V ⊧/![ρ 5, ρ 6, ρ 4, ρ 3, ρ 2, ρ 0] φ := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#5, #6, #4, #3, #2, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 10) =
        ![ρ 5, ρ 6, ρ 4, ρ 3, ρ 2, ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetComponentBodyWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedInternalSetFixedContextGraph_iff, hMap, hLift, hBody,
    eval_boundedInternalSetComponentArgumentMapWitness_iff, Semiterm.val_bvar, Matrix.cons_val]

attribute [local irreducible] boundedInternalSetComponentBodyWitness

/-- Outer support transport leaves both actual child certificates
unchanged. No body producer, formula guard, or child monotonicity is used. -/
theorem boundedInternalSetComponentBodyWitness_mono_support (r : ℕ)
    (φ : Semisentence ℒₛₑₜ 6) {y X n p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, p, C] (boundedInternalSetComponentBodyWitness r φ)) :
    V ⊧/![y, X, n, p, D] (boundedInternalSetComponentBodyWitness r φ) := by
  obtain ⟨N, hN, b, hb, L, hL, WL, hWL, WB, hWB, hRest⟩ :=
    (eval_boundedInternalSetComponentBodyWitness_iff r φ ![y, X, n, p, C]).mp h
  exact (eval_boundedInternalSetComponentBodyWitness_iff r φ ![y, X, n, p, D]).mpr
    ⟨N, hCD _ hN, b, hCD _ hb, L, hCD _ hL, WL, hCD _ hWL, WB, hCD _ hWB, hRest⟩


theorem internalSetComponentArgumentMap_mem_cumulativeHierarchy_omega (r : ℕ) :
    (internalSetComponentArgumentMap r : V) ∈ cumulativeHierarchy (ω : V) :=
  internalSetFiniteTupleMap_mem_cumulativeHierarchy_omega
    (fun i : Fin r ↦ internalSetBvar_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) i.val)))

theorem exists_hf_boundedInternalSetComponentArgumentMapWitness (r : ℕ) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetComponentArgumentMap r, C]
        (boundedInternalSetComponentArgumentMapWitness r) :=
  ⟨∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
    boundedInternalSetComponentArgumentMapWitness_complete r ∅⟩

theorem boundedInternalSetComponentBodyWitness_sound (r : ℕ)
    {B : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction (r : V) B φ) {y X n p C : V}
    (h : V ⊧/![y, X, n, p, C] (boundedInternalSetComponentBodyWitness r φ)) :
    y = internalSetComponentBody r B X n p := by
  obtain ⟨N, _hN, b, _hb, L, _hL, WL, _hWL, WB, _hWB, heN, heb, hLift, hBody⟩ :=
    (eval_boundedInternalSetComponentBodyWitness_iff r φ ![y, X, n, p, C]).mp h
  have heL := (boundedInternalSetBodyLiftWitness_sound r hLift).2.2.2
  have heY := hP.sound hBody
  rw [heN, heb, heL] at heY
  exact heY

/-- This is bounded-source production only. The constant actual map has
an independent HF bound; no source or output is bounded merely because a
certificate support is HF. No semantic F or zdef of B is assumed. -/
theorem internalSetComponentBody_complete (r : ℕ)
    {B : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction (r : V) B φ) {X n p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalSetComponentBody r B X n p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetComponentBody r B X n p, X, n, p, C]
          (boundedInternalSetComponentBodyWitness r φ) := by
  let N := internalSetNativeContext r n
  let b : V := internalSetComponentArgumentMap r
  let L := internalSetBoundedBodyLift r X n p
  have hN := mem_cumulativeHierarchy_omega_of_mem_omega
    (internalSetNativeContext_mem_omega hn r)
  have hb := internalSetComponentArgumentMap_mem_cumulativeHierarchy_omega (V := V) r
  have hL := internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega r hX hn hp.formula
  have hbTyped := internalSetComponentArgumentMap_mem_function (X := X) r hn
  have hLBounded := internalSetBoundedBodyLift_bounded hn hp r
  obtain ⟨hy, WB, hWB, hAcceptB⟩ := hP.complete hX hbTyped hb hLBounded
  obtain ⟨WL, hWL, hAcceptL⟩ := exists_hf_boundedInternalSetBodyLiftWitness r hX hn hp.formula
  let values : Fin 5 → V := ![N, b, L, WL, WB]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hN, hb, hL, hWL, hWB, fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro z hz
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hz
      exact hValues i)
  have hMem (i : Fin 5) : values i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨hy, C, hC, (eval_boundedInternalSetComponentBodyWitness_iff r φ
      ![internalSetComponentBody r B X n p, X, n, p, C]).mpr
    ⟨N, hMem 0, b, hMem 1, L, hMem 2, WL, hMem 3, WB, hMem 4, rfl, rfl, hAcceptL, hAcceptB⟩⟩

theorem exists_hf_boundedInternalSetComponentBodyWitness (r : ℕ)
    {B : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction (r : V) B φ) {X n p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetComponentBody r B X n p, X, n, p, C]
        (boundedInternalSetComponentBodyWitness r φ) :=
  (internalSetComponentBody_complete r hP hX hn hp).2

theorem internalSetComponentBody_eq_iff_hf_bounded_certificate (r : ℕ)
    {B : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}
    (hP : IsInternalSetBoundedSourceProduction (r : V) B φ) {X n p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalSetComponentBody r B X n p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, p, C] (boundedInternalSetComponentBodyWitness r φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetComponentBodyWitness r hP hX hn hp
  · rintro ⟨C, _hC, h⟩
    exact boundedInternalSetComponentBodyWitness_sound r hP h

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelRelationalEnumeratorCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Compose an explicit component-body certificate with an explicit row
certificate. The body and both local supports are retained literally.
Arguments are output, X, n, input, continuation, outer support. -/
def boundedInternalSetComponentRowsWitness (φ : Semisentence ℒₛₑₜ 5)
    (ρ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7
    (φ.subst ![#2, #4, #5, #7, #1] ⋏ ρ.subst ![#3, #4, #5, #6, #2, #0])))

theorem boundedInternalSetComponentRowsWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 5} {ρ : Semisentence ℒₛₑₜ 6}
    (hφ : IsMembershipBounded φ) (hρ : IsMembershipBounded ρ) :
    IsMembershipBounded (boundedInternalSetComponentRowsWitness φ ρ) :=
  .bex #5 (.bex #6 (.bex #7 (.and (hφ.subst _) (hρ.subst _))))

/-- The unary input route checks the actual total lookup at zero before
passing that term to the row certificate. No function-typing guard is
used for raw soundness. Both child supports remain independent capsules. -/
def boundedInternalSetUnaryComponentRowsWitness (φ : Semisentence ℒₛₑₜ 5)
    (ρ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
    (boundedNumeralGraph 0 #4 ⋏ boundedValueGraph #3 #8 #4 ⋏
      φ.subst ![#2, #6, #7, #9, #1] ⋏ ρ.subst ![#5, #6, #7, #3, #2, #0])))))

theorem boundedInternalSetUnaryComponentRowsWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 5} {ρ : Semisentence ℒₛₑₜ 6}
    (hφ : IsMembershipBounded φ) (hρ : IsMembershipBounded ρ) :
    IsMembershipBounded (boundedInternalSetUnaryComponentRowsWitness φ ρ) :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedValueGraph_membershipBounded _ _ _)
        (.and (hφ.subst _) (hρ.subst _))))))))

variable {V : Type*} [SetStructure V]

theorem eval_boundedInternalSetComponentRowsWitness_iff
    (φ : Semisentence ℒₛₑₜ 5) (ρ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetComponentRowsWitness φ ρ) ↔
      ∃ q ∈ e 5, ∃ WB ∈ e 5, ∃ WR ∈ e 5,
        (V ⊧/![q, e 1, e 2, e 4, WB] φ) ∧
        V ⊧/![e 0, e 1, e 2, e 3, q, WR] ρ := by
  have hBody (a : Fin 9 → V) :
      V ⊧/a (φ.subst ![#2, #4, #5, #7, #1]) ↔ V ⊧/![a 2, a 4, a 5, a 7, a 1] φ := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val a Empty.elim ∘
        (![#2, #4, #5, #7, #1] : Fin 5 → Semiterm ℒₛₑₜ Empty 9) =
        ![a 2, a 4, a 5, a 7, a 1] := by funext i; fin_cases i <;> rfl
    rw [hArgs]
  have hRows (a : Fin 9 → V) :
      V ⊧/a (ρ.subst ![#3, #4, #5, #6, #2, #0]) ↔ V ⊧/![a 3, a 4, a 5, a 6, a 2, a 0] ρ := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val a Empty.elim ∘
        (![#3, #4, #5, #6, #2, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 9) =
        ![a 3, a 4, a 5, a 6, a 2, a 0] := by funext i; fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetComponentRowsWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar, Matrix.cons_val, hBody, hRows]

theorem boundedInternalSetComponentRowsWitness_mono_support
    (φ : Semisentence ℒₛₑₜ 5) (ρ : Semisentence ℒₛₑₜ 6) {y X n t p C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y, X, n, t, p, C] (boundedInternalSetComponentRowsWitness φ ρ)) :
    V ⊧/![y, X, n, t, p, D] (boundedInternalSetComponentRowsWitness φ ρ) := by
  have hData := (eval_boundedInternalSetComponentRowsWitness_iff φ ρ ![y, X, n, t, p, C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨q, hq, WB, hWB, WR, hWR, hBody, hRows⟩ := hData
  apply (eval_boundedInternalSetComponentRowsWitness_iff φ ρ ![y, X, n, t, p, D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨q, hCD _ hq, WB, hCD _ hWB, WR, hCD _ hWR, hBody, hRows⟩

theorem boundedInternalSetComponentRowsWitness_sound
    {φ : Semisentence ℒₛₑₜ 5} {ρ : Semisentence ℒₛₑₜ 6}
    {body : V → V → V → V} {rows : V → V → V → V → V}
    (hBody : ∀ {q X n p C : V}, (V ⊧/![q, X, n, p, C] φ) → q = body X n p)
    (hRows : ∀ {y X n t p C : V}, (V ⊧/![y, X, n, t, p, C] ρ) → y = rows X n t p)
    {y X n t p C : V} (h : V ⊧/![y, X, n, t, p, C] (boundedInternalSetComponentRowsWitness φ ρ)) :
    y = rows X n t (body X n p) := by
  have hData := (eval_boundedInternalSetComponentRowsWitness_iff φ ρ ![y, X, n, t, p, C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨q, _hq, WB, _hWB, WR, _hWR, hB, hR⟩ := hData
  exact (hRows hR).trans (congrArg (rows X n t) (hBody hB))

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetUnaryComponentRowsWitness_iff
    (φ : Semisentence ℒₛₑₜ 5) (ρ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetUnaryComponentRowsWitness φ ρ) ↔
      ∃ z ∈ e 5, ∃ u ∈ e 5, ∃ q ∈ e 5, ∃ WB ∈ e 5, ∃ WR ∈ e 5,
        z = (0 : V) ∧ u = (e 3) ‘ z ∧
        (V ⊧/![q, e 1, e 2, e 4, WB] φ) ∧ V ⊧/![e 0, e 1, e 2, u, q, WR] ρ := by
  have hBody (a : Fin 11 → V) :
      V ⊧/a (φ.subst ![#2, #6, #7, #9, #1]) ↔ V ⊧/![a 2, a 6, a 7, a 9, a 1] φ := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val a Empty.elim ∘
        (![#2, #6, #7, #9, #1] : Fin 5 → Semiterm ℒₛₑₜ Empty 11) =
        ![a 2, a 6, a 7, a 9, a 1] := by funext i; fin_cases i <;> rfl
    rw [hArgs]
  have hRows (a : Fin 11 → V) :
      V ⊧/a (ρ.subst ![#5, #6, #7, #3, #2, #0]) ↔ V ⊧/![a 5, a 6, a 7, a 3, a 2, a 0] ρ := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val a Empty.elim ∘
        (![#5, #6, #7, #3, #2, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 11) =
        ![a 5, a 6, a 7, a 3, a 2, a 0] := by funext i; fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetUnaryComponentRowsWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    Semiterm.val_bvar, Matrix.cons_val, eval_boundedNumeralGraph_iff, eval_boundedValueGraph_iff,
    hBody, hRows, cast_zero_def]

theorem boundedInternalSetUnaryComponentRowsWitness_mono_support
    (φ : Semisentence ℒₛₑₜ 5) (ρ : Semisentence ℒₛₑₜ 6) {y X n t p C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y, X, n, t, p, C] (boundedInternalSetUnaryComponentRowsWitness φ ρ)) :
    V ⊧/![y, X, n, t, p, D] (boundedInternalSetUnaryComponentRowsWitness φ ρ) := by
  have hData := (eval_boundedInternalSetUnaryComponentRowsWitness_iff φ ρ ![y, X, n, t, p, C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨z, hz, u, hu, q, hq, WB, hWB, WR, hWR, hRest⟩ := hData
  apply (eval_boundedInternalSetUnaryComponentRowsWitness_iff φ ρ ![y, X, n, t, p, D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨z, hCD _ hz, u, hCD _ hu, q, hCD _ hq, WB, hCD _ hWB, WR, hCD _ hWR, hRest⟩

theorem boundedInternalSetUnaryComponentRowsWitness_sound
    {φ : Semisentence ℒₛₑₜ 5} {ρ : Semisentence ℒₛₑₜ 6}
    {body : V → V → V → V} {rows : V → V → V → V → V}
    (hBody : ∀ {q X n p C : V}, (V ⊧/![q, X, n, p, C] φ) → q = body X n p)
    (hRows : ∀ {y X n t p C : V}, (V ⊧/![y, X, n, t, p, C] ρ) → y = rows X n t p)
    {y X n t p C : V} (h : V ⊧/![y, X, n, t, p,
      C] (boundedInternalSetUnaryComponentRowsWitness φ ρ)) :
    y = rows X n (t ‘ (0 : V)) (body X n p) := by
  have hData := (eval_boundedInternalSetUnaryComponentRowsWitness_iff φ ρ ![y, X, n, t, p, C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨z, _hz, u, _hu, q, _hq, WB, _hWB, WR, _hWR, hzEq, huEq, hB, hR⟩ := hData
  have hu : u = t ‘ (0 : V) := huEq.trans (congrArg (fun a ↦ t ‘ a) hzEq)
  exact (hRows hR).trans (congrArg₂ (rows X n) hu (hBody hB))

attribute [local irreducible] boundedInternalSetComponentRowsWitness
  boundedInternalSetUnaryComponentRowsWitness

local notation "φKPairBody" =>
  boundedInternalSetBinaryBodyWitness
    (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)
    (boundedInternalSetRepeatFirstBodyWitness
      (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness))
    (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)

local notation "φCycleBody" =>
  boundedInternalSetBodyReindexWitness (![2, 0, 1] : Fin 3 →
    ℕ) boundedInternalGodelTripleBodyWitness

local notation "φSwapBody" =>
  boundedInternalSetBodyReindexWitness (![0, 2, 1] : Fin 3 →
    ℕ) boundedInternalGodelTripleBodyWitness

private theorem relational_kpair_membershipBounded : IsMembershipBounded φKPairBody := by
  have hD := boundedInternalSetDeterministicBodyWitness_membershipBounded
    boundedInternalGodelDoubletonEnumerationWitness_membershipBounded
  exact boundedInternalSetBinaryBodyWitness_membershipBounded hD
    (boundedInternalSetRepeatFirstBodyWitness_membershipBounded hD) hD

/-- ProductRows already supplies [x,y], so the output body is the
ordinary pair body. No second swap is inserted. -/
def boundedInternalGodelProdEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetComponentRowsWitness
    (boundedInternalSetComponentBodyWitness 2 φKPairBody)
    boundedInternalGodelProductRowsEnumerationWitness

theorem boundedInternalGodelProdEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelProdEnumerationWitness :=
  boundedInternalSetComponentRowsWitness_membershipBounded
    (boundedInternalSetComponentBodyWitness_membershipBounded 2 relational_kpair_membershipBounded)
    boundedInternalGodelProductRowsEnumerationWitness_membershipBounded

/-- Inverse checks one actual input lookup and reverses the pair once,
in the supplied swapped-pair output body. -/
def boundedInternalGodelInverseEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetUnaryComponentRowsWitness
    (boundedInternalSetComponentBodyWitness 2
      (boundedInternalSetBodyReindexWitness (![1, 0] : Fin 2 → ℕ) φKPairBody))
    boundedInternalSetPairRowsEnumerationWitness

theorem boundedInternalGodelInverseEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelInverseEnumerationWitness :=
  boundedInternalSetUnaryComponentRowsWitness_membershipBounded
    (boundedInternalSetComponentBodyWitness_membershipBounded 2
      (boundedInternalSetBodyReindexWitness_membershipBounded _ relational_kpair_membershipBounded))
    boundedInternalSetPairRowsEnumerationWitness_membershipBounded

/-- TripleRows already erases its intermediate pair slot by [0,1,3].
These bodies consume [x, y, z] directly, preserving left nesting. -/
def boundedInternalGodelTriplePermutationEnumerationWitness (cycle : Bool) :
    Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetUnaryComponentRowsWitness
    (boundedInternalSetComponentBodyWitness 3 (if cycle then φCycleBody else φSwapBody))
    boundedInternalSetTripleRowsEnumerationWitness

theorem boundedInternalGodelTriplePermutationEnumerationWitness_membershipBounded (cycle : Bool) :
    IsMembershipBounded (boundedInternalGodelTriplePermutationEnumerationWitness cycle) := by
  apply boundedInternalSetUnaryComponentRowsWitness_membershipBounded
  · apply boundedInternalSetComponentBodyWitness_membershipBounded 3
    cases cycle
    · exact boundedInternalSetBodyReindexWitness_membershipBounded _
        boundedInternalGodelTripleBodyWitness_membershipBounded
    · exact boundedInternalSetBodyReindexWitness_membershipBounded _
        boundedInternalGodelTripleBodyWitness_membershipBounded
  · exact boundedInternalSetTripleRowsEnumerationWitness_membershipBounded

def boundedInternalGodelTripleCycleEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInternalGodelTriplePermutationEnumerationWitness true

def boundedInternalGodelTripleSwapEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInternalGodelTriplePermutationEnumerationWitness false

theorem boundedInternalGodelTripleCycleEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelTripleCycleEnumerationWitness :=
  boundedInternalGodelTriplePermutationEnumerationWitness_membershipBounded true

theorem boundedInternalGodelTripleSwapEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelTripleSwapEnumerationWitness :=
  boundedInternalGodelTriplePermutationEnumerationWitness_membershipBounded false


private theorem relational_finite_hf {m : ℕ} (a : Fin m → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

private theorem relational_component_rows_complete
    (φ : Semisentence ℒₛₑₜ 5) (ρ : Semisentence ℒₛₑₜ 6)
    {y X n t p q WB WR : V}
    (hq : q ∈ cumulativeHierarchy (ω : V))
    (hWB : WB ∈ cumulativeHierarchy (ω : V)) (hWR : WR ∈ cumulativeHierarchy (ω : V))
    (hy : y ∈ cumulativeHierarchy (ω : V))
    (hBody : V ⊧/![q, X, n, p, WB] φ) (hRows : V ⊧/![y, X, n, t, q, WR] ρ) :
    y ∈ cumulativeHierarchy (ω : V) ∧ ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, X, n, t, p, C] (boundedInternalSetComponentRowsWitness φ ρ) := by
  let a : Fin 3 → V := ![q, WB, WR]
  have ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hq, hWB, hWR, fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet a Finset.univ
  have hMem (i : Fin 3) : a i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨hy, C, relational_finite_hf a ha,
    (eval_boundedInternalSetComponentRowsWitness_iff φ ρ ![y, X, n, t, p, C]).mpr
      ⟨q, hMem 0, WB, hMem 1, WR, hMem 2, hBody, hRows⟩⟩

private theorem relational_unary_component_rows_complete
    (φ : Semisentence ℒₛₑₜ 5) (ρ : Semisentence ℒₛₑₜ 6)
    {y X n t p u q WB WR : V} (huEq : u = t ‘ (0 : V))
    (hu : u ∈ cumulativeHierarchy (ω : V)) (hq : q ∈ cumulativeHierarchy (ω : V))
    (hWB : WB ∈ cumulativeHierarchy (ω : V)) (hWR : WR ∈ cumulativeHierarchy (ω : V))
    (hy : y ∈ cumulativeHierarchy (ω : V))
    (hBody : V ⊧/![q, X, n, p, WB] φ) (hRows : V ⊧/![y, X, n, u, q, WR] ρ) :
    y ∈ cumulativeHierarchy (ω : V) ∧ ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, X, n, t, p, C] (boundedInternalSetUnaryComponentRowsWitness φ ρ) := by
  let a : Fin 5 → V := ![0, u, q, WB, WR]
  have ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω,
      hu, hq, hWB, hWR, fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet a Finset.univ
  have hMem (i : Fin 5) : a i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨hy, C, relational_finite_hf a ha,
    (eval_boundedInternalSetUnaryComponentRowsWitness_iff φ ρ ![y, X, n, t, p, C]).mpr
      ⟨0, hMem 0, u, hMem 1, q, hMem 2, WB, hMem 3, WR, hMem 4, rfl, huEq, hBody, hRows⟩⟩

private theorem relational_tail_mem_omega {X n p : V}
    (hp : IsInternalBoundedFormula X (succ n) p) : n ∈ (ω : V) :=
  IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)

private theorem relational_zero_term {X n t : V} (ht : t ∈ internalSetTerms X n ^ (1 : V)) :
    IsInternalSetTerm X n (t ‘ (0 : V)) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function ht _
    (value_mem_range ht (by simp : (0 : V) ∈ (1 : V))))

private theorem relational_names_hf {X : V} (hX : X ∈ cumulativeHierarchy (ω : V)) :
    X ⊆ cumulativeHierarchy (ω : V) :=
  fun _ hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive _ hX _ hx

private theorem relational_triple_body_production (cycle : Bool) :
    IsInternalSetBoundedSourceProduction (3 : V) (internalGodelTriplePermutationBody cycle)
      (if cycle then φCycleBody else φSwapBody) := by
  cases cycle
  · exact internalGodelTripleSwapBody_production
  · exact internalGodelTripleCycleBody_production

private theorem relational_triple_component_bounded (cycle : Bool) {X n p : V}
    (hn : n ∈ (ω : V)) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X (internalSetNativeContext 3 n)
      (internalSetComponentBody 3 (internalGodelTriplePermutationBody cycle) X n p) := by
  cases cycle
  · exact internalSetComponentBody_bounded internalGodelTripleSwapBody_deterministic hn hp
  · exact internalSetComponentBody_bounded internalGodelTripleCycleBody_deterministic hn hp

/-- Finite input arity permits this stronger convenience statement:
the original input map need not separately be assumed HF. Source bodies
remain membership-bounded; no full-source promotion is asserted. -/
theorem internalGodelProdEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelProdEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelProdEnumeration X n t p, X, n, t, p, C]
          boundedInternalGodelProdEnumerationWitness := by
  have hn := relational_tail_mem_omega hp
  obtain ⟨hq, WB, hWB, hBody⟩ := internalSetComponentBody_complete 2
    internalGodelKPairBody_production hX hn hp
  have hGrammar := internalSetComponentBody_bounded internalGodelKPairBody_deterministic hn hp
  obtain ⟨hy, WR, hWR, hRows⟩ := internalGodelProductRowsEnumeration_complete hX ht hGrammar.formula
  exact relational_component_rows_complete _ _ hq hWB hWR hy hBody hRows

theorem internalGodelInverseEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelInverseEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelInverseEnumeration X n t p, X, n, t, p, C]
          boundedInternalGodelInverseEnumerationWitness := by
  have hn := relational_tail_mem_omega hp
  have hu := relational_zero_term ht
  obtain ⟨hq, WB, hWB, hBody⟩ := internalSetComponentBody_complete 2
    internalGodelSwappedPairBody_production hX hn hp
  have hGrammar := internalSetComponentBody_bounded internalGodelSwappedPairBody_deterministic hn hp
  obtain ⟨hy, WR, hWR, hRows⟩ := internalSetPairRowsEnumeration_complete hX hu hGrammar.formula
  exact relational_unary_component_rows_complete _ _ rfl
    (hu.mem_cumulativeHierarchy_omega_of_free_codes (relational_names_hf hX)) hq hWB hWR hy hBody
      hRows

theorem internalGodelTriplePermutationEnumeration_complete (cycle : Bool) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelTriplePermutationEnumeration cycle X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelTriplePermutationEnumeration cycle X n t p, X, n, t, p, C]
          (boundedInternalGodelTriplePermutationEnumerationWitness cycle) := by
  have hn := relational_tail_mem_omega hp
  have hu := relational_zero_term ht
  obtain ⟨hq, WB, hWB, hBody⟩ := internalSetComponentBody_complete 3
    (relational_triple_body_production cycle) hX hn hp
  have hGrammar := relational_triple_component_bounded cycle hn hp
  obtain ⟨hy, WR, hWR, hRows⟩ := internalSetTripleRowsEnumeration_complete hX hu hGrammar.formula
  exact relational_unary_component_rows_complete _ _ rfl
    (hu.mem_cumulativeHierarchy_omega_of_free_codes (relational_names_hf hX)) hq hWB hWR hy hBody
      hRows

theorem internalGodelTripleCycleEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelTripleCycleEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelTripleCycleEnumeration X n t p, X, n, t, p, C]
          boundedInternalGodelTripleCycleEnumerationWitness :=
  internalGodelTriplePermutationEnumeration_complete true hX ht hp

theorem internalGodelTripleSwapEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelTripleSwapEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelTripleSwapEnumeration X n t p, X, n, t, p, C]
          boundedInternalGodelTripleSwapEnumerationWitness :=
  internalGodelTriplePermutationEnumeration_complete false hX ht hp

/-- The syntax producer and the earlier deterministic semantics refer
to the same named enumerator. This contract only covers bounded sources. -/
theorem internalGodelProdEnumeration_boundedSourceProduction :
    IsInternalSetBoundedSourceProduction (2 : V) internalGodelProdEnumeration
      boundedInternalGodelProdEnumerationWitness := by
  refine ⟨boundedInternalGodelProdEnumerationWitness_membershipBounded, ?_, ?_, ?_⟩
  · intro y X n t p C h
    exact boundedInternalSetComponentRowsWitness_sound
      (boundedInternalSetComponentBodyWitness_sound 2 internalGodelKPairBody_production)
      boundedInternalGodelProductRowsEnumerationWitness_sound h
  · intro y X n t p C D hCD h
    exact boundedInternalSetComponentRowsWitness_mono_support _ _ hCD h
  · intro X n t p hX ht _htHF hp
    exact internalGodelProdEnumeration_complete hX ht hp

theorem internalGodelInverseEnumeration_boundedSourceProduction :
    IsInternalSetBoundedSourceProduction (1 : V) internalGodelInverseEnumeration
      boundedInternalGodelInverseEnumerationWitness := by
  refine ⟨boundedInternalGodelInverseEnumerationWitness_membershipBounded, ?_, ?_, ?_⟩
  · intro y X n t p C h
    exact boundedInternalSetUnaryComponentRowsWitness_sound
      (boundedInternalSetComponentBodyWitness_sound 2 internalGodelSwappedPairBody_production)
      boundedInternalSetPairRowsEnumerationWitness_sound h
  · intro y X n t p C D hCD h
    exact boundedInternalSetUnaryComponentRowsWitness_mono_support _ _ hCD h
  · intro X n t p hX ht _htHF hp
    exact internalGodelInverseEnumeration_complete hX ht hp

theorem internalGodelTriplePermutationEnumeration_boundedSourceProduction (cycle : Bool) :
    IsInternalSetBoundedSourceProduction (1 : V) (internalGodelTriplePermutationEnumeration cycle)
      (boundedInternalGodelTriplePermutationEnumerationWitness cycle) := by
  refine ⟨boundedInternalGodelTriplePermutationEnumerationWitness_membershipBounded cycle, ?_,
    ?_, ?_⟩
  · intro y X n t p C h
    exact boundedInternalSetUnaryComponentRowsWitness_sound
      (boundedInternalSetComponentBodyWitness_sound 3 (relational_triple_body_production cycle))
      boundedInternalSetTripleRowsEnumerationWitness_sound h
  · intro y X n t p C D hCD h
    exact boundedInternalSetUnaryComponentRowsWitness_mono_support _ _ hCD h
  · intro X n t p hX ht _htHF hp
    exact internalGodelTriplePermutationEnumeration_complete cycle hX ht hp

theorem internalGodelTripleCycleEnumeration_boundedSourceProduction :
    IsInternalSetBoundedSourceProduction (1 : V) internalGodelTripleCycleEnumeration
      boundedInternalGodelTripleCycleEnumerationWitness :=
  internalGodelTriplePermutationEnumeration_boundedSourceProduction true

theorem internalGodelTripleSwapEnumeration_boundedSourceProduction :
    IsInternalSetBoundedSourceProduction (1 : V) internalGodelTripleSwapEnumeration
      boundedInternalGodelTripleSwapEnumerationWitness :=
  internalGodelTriplePermutationEnumeration_boundedSourceProduction false

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelMembershipRestrictionEnumeration -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Product rows already present the components as [x,y]. Test x ∈ y
before compiling the ordinary pair output; no additional swap occurs. -/
noncomputable def internalGodelMembershipRestrictionEnumeration (X n t p : V) : V :=
  internalGodelProductRowsEnumeration X n t
    (internalSetAnd (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V)))
      (internalSetComponentBody 2 internalGodelKPairBody X n p))

instance internalGodelMembershipRestrictionEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelMembershipRestrictionEnumeration := by
  unfold internalGodelMembershipRestrictionEnumeration
  exact Language.DefinableFunction₄.comp (F := internalGodelProductRowsEnumeration)
    (.projection 0) (.projection 1) (.projection 2)
    (Language.DefinableFunction₂.comp (F := internalSetAnd)
      (.const (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V))))
      (Language.DefinableFunction₃.comp (F := internalSetComponentBody 2 internalGodelKPairBody)
        (.projection 0) (.projection 1) (.projection 3)))

private theorem restriction_component_terms {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (0 : V)) ∧
      IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (1 : V)) := by
  have h (i : Fin 2) : IsInternalSetTerm X (internalSetNativeContext 2 n)
      (internalSetBvar (i.val : V)) := isInternalSetTerm_bvar_iff.mpr
    ⟨internalSetNativeContext_mem_omega hn 2, internalSetNativeContext_prefixIndex hn i⟩
  exact ⟨by simpa only [Fin.val_zero, cast_zero_def] using h 0,
    by simpa only [Fin.val_one, cast_one_def] using h 1⟩

private theorem restriction_filter_bounded {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalBoundedFormula X (internalSetNativeContext 2 n)
      (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V))) := by
  obtain ⟨h0, h1⟩ := restriction_component_terms (X := X) hn
  exact .rel (by simp : (1 : V) ∈ (2 : V)) h0 h1

private theorem restriction_closed_pair {M x y : V}
    (hC : IsClosedUnderGodelOperations (fun a ↦ a ∈ M)) (hx : x ∈ M) (hy : y ∈ M) :
    (⟨x, y⟩ₖ : V) ∈ M := by
  have h := hC.doubleton (hC.doubleton hx hx) (hC.doubleton hx hy)
  have he : doubleton (doubleton x x) (doubleton x y) = (⟨x, y⟩ₖ : V) := by
    unfold kpair
    rw [pair_eq_doubleton, pair_eq_doubleton]
    rfl
  exact he ▸ h

private theorem restriction_component_eval {M X n p ε v x y : V}
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun a ↦ a ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) (hx : x ∈ M) (hy : y ∈ M) :
    InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y] v)
      (internalSetAnd (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V)))
        (internalSetComponentBody 2 internalGodelKPairBody X n p)) ↔
      x ∈ y ∧ InternalSetEval M X ε (assignmentPrepend M n (⟨x, y⟩ₖ : V) v) p := by
  have hw : ∀ i : Fin 2, (![x, y] : Fin 2 → V) i ∈ M :=
    Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i))
  have hPref := internalAssignmentPrefix_valid hv hw
  have hBody := internalSetComponentBody_bounded internalGodelKPairBody_deterministic hv.1 hp
  have hFilter := restriction_filter_bounded (X := X) hv.1
  obtain ⟨h0, h1⟩ := restriction_component_terms (X := X) hv.1
  have heFilter :
      InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y] v)
        (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V))) ↔ x ∈ y := by
    rw [internalSetEval_rel hPref (by simp : (1 : V) ∈ (2 : V)) h0 h1,
      internalSetAtomicTruth_mem, internalSetTermValue_bvar, internalSetTermValue_bvar]
    have he0 := internalAssignmentPrefix_value hv hw (0 : Fin 2)
    have he1 := internalAssignmentPrefix_value hv hw (1 : Fin 2)
    simpa only [cast_zero_def, cast_one_def, Matrix.cons_val] using
      (show ((internalAssignmentPrefix M n ![x, y] v) ‘ (0 : V) ∈
          (internalAssignmentPrefix M n ![x, y] v) ‘ (1 : V)) ↔ x ∈ y by
        rw [show (internalAssignmentPrefix M n ![x, y] v) ‘ (0 : V) = x from he0,
          show (internalAssignmentPrefix M n ![x, y] v) ‘ (1 : V) = y from he1])
  have heBody := eval_internalSetComponentBody internalGodelKPairBody_deterministic
    hp hM hC hε hv ![x, y] hw
  have he0 : (quoteNativeTuple ![x, y]) ‘ (0 : V) = x := quoteNativeTuple_value ![x, y] 0
  have he1 : (quoteNativeTuple ![x, y]) ‘ (1 : V) = y := quoteNativeTuple_value ![x, y] 1
  rw [internalSetEval_and hPref hFilter.formula hBody.formula, heFilter]
  simpa only [he0, he1] using and_congr Iff.rfl heBody

theorem internalGodelMembershipRestrictionEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ membershipRestriction (w ‘ (0 : V)) (w ‘ (1 : V)))
      internalGodelMembershipRestrictionEnumeration := by
  refine ⟨internalGodelMembershipRestrictionPresentation.value_mem, ?_, ?_⟩
  · intro X n t p ht hp
    have hn : n ∈ (ω : V) :=
      IsOrdinal.ω.transitive _ hp.formula.context_mem_omega _ (mem_succ_self n)
    exact internalGodelProductRowsEnumeration_bounded ht
      ((restriction_filter_bounded (X := X) hn).and
        (internalSetComponentBody_bounded internalGodelKPairBody_deterministic hn hp))
  · intro X n t p ht hp M ε v hM hC hε hv
    have hBody := (restriction_filter_bounded (X := X) hv.1).and
      (internalSetComponentBody_bounded internalGodelKPairBody_deterministic hv.1 hp)
    unfold internalGodelMembershipRestrictionEnumeration
    rw [eval_internalGodelProductRowsEnumeration ht hBody hε hv]
    constructor
    · rintro ⟨x, hx, hxt, y, hy, hyt, hBoth⟩
      obtain ⟨hxy, hp'⟩ := (restriction_component_eval hp hM hC hε hv hx hy).mp hBoth
      exact ⟨⟨x, y⟩ₖ, restriction_closed_pair hC hx hy,
        kpair_mem_membershipRestriction_iff.mpr ⟨hxt, hyt, hxy⟩, hp'⟩
    · rintro ⟨a, _ha, ha, hpa⟩
      obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_membershipRestriction_iff.mp ha
      have hw := internalSetSubstitutionValues_mem_function ht hε hv
      have hxM := hM.transitive _
        (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (0 : V) ∈ (2 : V)))) _ hx
      have hyM := hM.transitive _
        (range_subset_of_mem_function hw _ (value_mem_range hw (by simp : (1 : V) ∈ (2 : V)))) _ hy
      exact ⟨x, hxM, hx, y, hyM, hy,
        (restriction_component_eval hp hM hC hε hv hxM hyM).mpr ⟨hxy, hpa⟩⟩

/-- A closed finite expression for Rel1(Bvar0)(Bvar1). -/
private def restrictionFilterExpr : SetCodeExpr :=
  .pair (.nat 0) (.pair (.nat 2) (.pair (.nat 1)
    (.pair (.pair (.nat 0) (.nat 0)) (.pair (.pair (.nat 0) (.nat 1)) .empty))))

private theorem restrictionFilterExpr_value :
    restrictionFilterExpr.value (V := V) =
      internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V)) := by
  simp only [restrictionFilterExpr, SetCodeExpr.value, SetCodeExpr.value_nat,
    internalSetRel, internalSetBvar, cast_zero_def, cast_one_def]
  rfl

private def restrictionRowsWitness (φ : Semisentence ℒₛₑₜ 5)
    (ρ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
    (φ.subst ![#4, #6, #7, #9, #1] ⋏
      boundedSetCodeExprGraph restrictionFilterExpr #3 ⋏
      boundedInternalSetAndGraph #2 #3 #4 ⋏
      ρ.subst ![#5, #6, #7, #8, #2, #0])))))

private theorem restrictionRowsWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 5} {ρ : Semisentence ℒₛₑₜ 6}
    (hφ : IsMembershipBounded φ) (hρ : IsMembershipBounded ρ) :
    IsMembershipBounded (restrictionRowsWitness φ ρ) :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.and (hφ.subst ![#4, #6, #7, #9, #1])
      (.and (boundedSetCodeExprGraph_membershipBounded _ _)
        (.and (boundedInternalSetAndGraph_membershipBounded _ _ _)
          (hρ.subst ![#5, #6, #7, #8, #2, #0]))))))))

private theorem restrictionRowsWitness_eval (φ : Semisentence ℒₛₑₜ 5)
    (ρ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (restrictionRowsWitness φ ρ) ↔
      ∃ q ∈ e 5, ∃ f ∈ e 5, ∃ Q ∈ e 5, ∃ WB ∈ e 5, ∃ WR ∈ e 5,
        (V ⊧/![q, e 1, e 2, e 4, WB] φ) ∧
        f = internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V)) ∧
        Q = internalSetAnd f q ∧ V ⊧/![e 0, e 1, e 2, e 3, Q, WR] ρ := by
  have hBody (a : Fin 11 → V) :
      V ⊧/a (φ.subst ![#4, #6, #7, #9, #1]) ↔ V ⊧/![a 4, a 6, a 7, a 9, a 1] φ := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val a Empty.elim ∘
        (![#4, #6, #7, #9, #1] : Fin 5 → Semiterm ℒₛₑₜ Empty 11) =
        ![a 4, a 6, a 7, a 9, a 1] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hRows (a : Fin 11 → V) :
      V ⊧/a (ρ.subst ![#5, #6, #7, #8, #2, #0]) ↔ V ⊧/![a 5, a 6, a 7, a 8, a 2, a 0] ρ := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val a Empty.elim ∘
        (![#5, #6, #7, #8, #2, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 11) =
        ![a 5, a 6, a 7, a 8, a 2, a 0] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  simp only [restrictionRowsWitness, eval_membershipBex, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, Semiterm.val_bvar, Matrix.cons_val, hBody, hRows,
    eval_boundedSetCodeExprGraph_iff, restrictionFilterExpr_value,
      eval_boundedInternalSetAndGraph_iff]

local notation "φKPairBody" =>
  boundedInternalSetBinaryBodyWitness
    (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)
    (boundedInternalSetRepeatFirstBodyWitness
      (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness))
    (boundedInternalSetDeterministicBodyWitness boundedInternalGodelDoubletonEnumerationWitness)

local notation "φComponent" => boundedInternalSetComponentBodyWitness 2 φKPairBody

/-- Arguments y,X,n,t,p,C. The five auxiliaries are the ordinary component
body, fixed membership filter, their conjunction, and unchanged body/row
support capsules. Every accepted output is the actual native program. -/
def boundedInternalGodelMembershipRestrictionEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
    ((φComponent).subst ![#4, #6, #7, #9, #1] ⋏
      boundedSetCodeExprGraph
        (.pair (.nat 0) (.pair (.nat 2) (.pair (.nat 1)
          (.pair (.pair (.nat 0) (.nat 0)) (.pair (.pair (.nat 0) (.nat 1)) .empty))))) #3 ⋏
      boundedInternalSetAndGraph #2 #3 #4 ⋏
      boundedInternalGodelProductRowsEnumerationWitness.subst ![#5, #6, #7, #8, #2, #0])))))

theorem boundedInternalGodelMembershipRestrictionEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelMembershipRestrictionEnumerationWitness := by
  have hD := boundedInternalSetDeterministicBodyWitness_membershipBounded
    boundedInternalGodelDoubletonEnumerationWitness_membershipBounded
  have hPair := boundedInternalSetBinaryBodyWitness_membershipBounded hD
    (boundedInternalSetRepeatFirstBodyWitness_membershipBounded hD) hD
  exact restrictionRowsWitness_membershipBounded
    (boundedInternalSetComponentBodyWitness_membershipBounded 2 hPair)
    boundedInternalGodelProductRowsEnumerationWitness_membershipBounded

theorem eval_boundedInternalGodelMembershipRestrictionEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelMembershipRestrictionEnumerationWitness ↔
      ∃ q ∈ e 5, ∃ f ∈ e 5, ∃ Q ∈ e 5, ∃ WB ∈ e 5, ∃ WR ∈ e 5,
        (V ⊧/![q, e 1, e 2, e 4, WB] φComponent) ∧
        f = internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V)) ∧
        Q = internalSetAnd f q ∧
        V ⊧/![e 0, e 1, e 2, e 3, Q, WR] boundedInternalGodelProductRowsEnumerationWitness :=
  restrictionRowsWitness_eval _ _ e

attribute [local irreducible] boundedInternalGodelMembershipRestrictionEnumerationWitness
  restrictionRowsWitness

/-- Both inner support capsules are kept unchanged; no child producer or
child monotonicity is needed for arbitrary outer support enlargement. -/
theorem boundedInternalGodelMembershipRestrictionEnumerationWitness_mono_support
    {y X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalGodelMembershipRestrictionEnumerationWitness) :
    V ⊧/![y, X, n, t, p, D] boundedInternalGodelMembershipRestrictionEnumerationWitness := by
  have hData := (eval_boundedInternalGodelMembershipRestrictionEnumerationWitness_iff ![y, X, n,
    t, p, C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨q, hq, f, hf, Q, hQ, WB, hWB, WR, hWR, hRest⟩ := hData
  apply (eval_boundedInternalGodelMembershipRestrictionEnumerationWitness_iff ![y, X, n, t, p,
    D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨q, hCD _ hq, f, hCD _ hf, Q, hCD _ hQ, WB, hCD _ hWB, WR, hCD _ hWR, hRest⟩

theorem boundedInternalGodelMembershipRestrictionEnumerationWitness_sound {y X n t p C : V}
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalGodelMembershipRestrictionEnumerationWitness) :
    y = internalGodelMembershipRestrictionEnumeration X n t p := by
  have hData := (eval_boundedInternalGodelMembershipRestrictionEnumerationWitness_iff ![y, X, n,
    t, p, C]).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨q, _hq, f, _hf, Q, _hQ, WB, _hWB, WR, _hWR, hBody, hf, hQ, hRows⟩ := hData
  have heBody := boundedInternalSetComponentBodyWitness_sound 2 internalGodelKPairBody_production
    hBody
  have heRows := boundedInternalGodelProductRowsEnumerationWitness_sound hRows
  exact heRows.trans (congrArg (internalGodelProductRowsEnumeration X n t)
    (hQ.trans (congrArg₂ internalSetAnd hf heBody)))

private theorem restriction_finite_hf {m : ℕ} (a : Fin m → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

/-- Only bounded source continuations are promised. Finite arity two
makes a separate HF premise on the original argument map unnecessary. -/
theorem internalGodelMembershipRestrictionEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelMembershipRestrictionEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelMembershipRestrictionEnumeration X n t p, X, n, t, p, C]
          boundedInternalGodelMembershipRestrictionEnumerationWitness := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive _ hp.formula.context_mem_omega _ (mem_succ_self n)
  let q := internalSetComponentBody 2 internalGodelKPairBody X n p
  let f := internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetBvar (1 : V))
  let Q := internalSetAnd f q
  obtain ⟨hq, WB, hWB, hBody⟩ := internalSetComponentBody_complete 2
    internalGodelKPairBody_production hX hn hp
  have hf : f ∈ cumulativeHierarchy (ω : V) := by
    dsimp only [f]
    rw [← restrictionFilterExpr_value]
    exact SetCodeExpr.value_mem_cumulativeHierarchy_omega (V := V) restrictionFilterExpr
  have hQ : Q ∈ cumulativeHierarchy (ω : V) := internalSetAnd_mem_cumulativeHierarchy_omega hf hq
  have hGrammar := (restriction_filter_bounded (X := X) hn).and
    (internalSetComponentBody_bounded internalGodelKPairBody_deterministic hn hp)
  obtain ⟨hy, WR, hWR, hRows⟩ := internalGodelProductRowsEnumeration_complete hX ht hGrammar.formula
  let a : Fin 5 → V := ![q, f, Q, WB, WR]
  have ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hq, hf, hQ, hWB, hWR, fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet a Finset.univ
  have hMem (i : Fin 5) : a i ∈ C := mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  refine ⟨hy, C, restriction_finite_hf a ha, ?_⟩
  apply (eval_boundedInternalGodelMembershipRestrictionEnumerationWitness_iff
    ![internalGodelMembershipRestrictionEnumeration X n t p, X, n, t, p, C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨q, hMem 0, f, hMem 1, Q, hMem 2, WB, hMem 3, WR, hMem 4, hBody, rfl, rfl, hRows⟩

theorem internalGodelMembershipRestrictionEnumeration_boundedSourceProduction :
    IsInternalSetBoundedSourceProduction (2 : V) internalGodelMembershipRestrictionEnumeration
      boundedInternalGodelMembershipRestrictionEnumerationWitness := by
  refine ⟨boundedInternalGodelMembershipRestrictionEnumerationWitness_membershipBounded,
    boundedInternalGodelMembershipRestrictionEnumerationWitness_sound,
    boundedInternalGodelMembershipRestrictionEnumerationWitness_mono_support, ?_⟩
  intro X n t p hX ht _htHF hp
  exact internalGodelMembershipRestrictionEnumeration_complete hX ht hp

theorem internalGodelMembershipRestrictionEnumeration_eq_iff_hf_bounded_certificate {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelMembershipRestrictionEnumeration X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, t, p, C] boundedInternalGodelMembershipRestrictionEnumerationWitness := by
  constructor
  · rintro rfl
    exact (internalGodelMembershipRestrictionEnumeration_complete hX ht hp).2
  · rintro ⟨C, _hC, h⟩
    exact boundedInternalGodelMembershipRestrictionEnumerationWitness_sound h

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelSuppliedEnumerators -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Literal supplied compilers in the existing binary opcode order.
No compiler is extracted from an existential semantic certificate. -/
noncomputable def internalGodelSuppliedBinaryEnumeratorFixed
    (i : Fin 5) : V → V → V → V → V :=
  ![internalGodelDoubletonEnumeration, internalGodelProdEnumeration,
    internalGodelMembershipRestrictionEnumeration, internalGodelDiffEnumeration,
    internalGodelInterEnumeration] i

/-- The existing unary order is union, domain, inverse, cycle, swap. -/
noncomputable def internalGodelSuppliedUnaryEnumeratorFixed
    (i : Fin 5) : V → V → V → V → V :=
  ![internalGodelSUnionEnumeration, internalGodelDomainEnumeration,
    internalGodelInverseEnumeration, internalGodelTripleCycleEnumeration,
    internalGodelTripleSwapEnumeration] i

/-- Fixed finite syntax data paired literally with the binary compilers. -/
def boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness
    (i : Fin 5) : Semisentence ℒₛₑₜ 6 :=
  ![boundedInternalGodelDoubletonEnumerationWitness, boundedInternalGodelProdEnumerationWitness,
    boundedInternalGodelMembershipRestrictionEnumerationWitness,
    boundedInternalGodelSubsetEnumerationWitness false,
    boundedInternalGodelSubsetEnumerationWitness true] i

/-- Fixed finite syntax data paired literally with the unary compilers. -/
def boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness
    (i : Fin 5) : Semisentence ℒₛₑₜ 6 :=
  ![boundedInternalGodelSUnionEnumerationWitness, boundedInternalGodelDomainEnumerationWitness,
    boundedInternalGodelInverseEnumerationWitness,
      boundedInternalGodelTripleCycleEnumerationWitness,
    boundedInternalGodelTripleSwapEnumerationWitness] i

theorem boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness_membershipBounded (i : Fin 5) :
    IsMembershipBounded (boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness i) := by
  fin_cases i
  · exact boundedInternalGodelDoubletonEnumerationWitness_membershipBounded
  · exact boundedInternalGodelProdEnumerationWitness_membershipBounded
  · exact boundedInternalGodelMembershipRestrictionEnumerationWitness_membershipBounded
  · exact boundedInternalGodelSubsetEnumerationWitness_membershipBounded false
  · exact boundedInternalGodelSubsetEnumerationWitness_membershipBounded true

theorem boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness_membershipBounded (i : Fin 5) :
    IsMembershipBounded (boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness i) := by
  fin_cases i
  · exact boundedInternalGodelSUnionEnumerationWitness_membershipBounded
  · exact boundedInternalGodelDomainEnumerationWitness_membershipBounded
  · exact boundedInternalGodelInverseEnumerationWitness_membershipBounded
  · exact boundedInternalGodelTripleCycleEnumerationWitness_membershipBounded
  · exact boundedInternalGodelTripleSwapEnumerationWitness_membershipBounded

instance internalGodelSuppliedBinaryEnumeratorFixed.definable (i : Fin 5) :
    ℒₛₑₜ-function₄[V] (internalGodelSuppliedBinaryEnumeratorFixed i) := by
  fin_cases i
  · exact internalGodelDoubletonEnumeration.definable
  · exact internalGodelProdEnumeration.definable
  · exact internalGodelMembershipRestrictionEnumeration.definable
  · exact internalGodelDiffEnumeration.definable
  · exact internalGodelInterEnumeration.definable

instance internalGodelSuppliedUnaryEnumeratorFixed.definable (i : Fin 5) :
    ℒₛₑₜ-function₄[V] (internalGodelSuppliedUnaryEnumeratorFixed i) := by
  fin_cases i
  · exact internalGodelSUnionEnumeration.definable
  · exact internalGodelDomainEnumeration.definable
  · exact internalGodelInverseEnumeration.definable
  · exact internalGodelTripleCycleEnumeration.definable
  · exact internalGodelTripleSwapEnumeration.definable

theorem internalGodelSuppliedBinaryEnumeratorFixed_deterministic (i : Fin 5) :
    IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ internalGodelBinaryValue (i.val : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
      (internalGodelSuppliedBinaryEnumeratorFixed i) := by
  fin_cases i
  · change IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ internalGodelBinaryValue (0 : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
        internalGodelDoubletonEnumeration
    simpa only [internalGodelBinaryValue_zero] using
      internalGodelDoubletonEnumeration_deterministic (V := V)
  · change IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ internalGodelBinaryValue (1 : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
        internalGodelProdEnumeration
    simpa only [internalGodelBinaryValue_one] using internalGodelProdEnumeration_deterministic (V
      := V)
  · change IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ internalGodelBinaryValue (2 : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
        internalGodelMembershipRestrictionEnumeration
    simpa only [internalGodelBinaryValue_two] using
      internalGodelMembershipRestrictionEnumeration_deterministic (V := V)
  · change IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ internalGodelBinaryValue (3 : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
        internalGodelDiffEnumeration
    simpa only [internalGodelBinaryValue_three] using internalGodelDiffEnumeration_deterministic
      (V := V)
  · change IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ internalGodelBinaryValue (4 : V) (w ‘ (0 : V)) (w ‘ (1 : V)))
        internalGodelInterEnumeration
    simpa only [internalGodelBinaryValue_four] using internalGodelInterEnumeration_deterministic
      (V := V)

theorem internalGodelSuppliedUnaryEnumeratorFixed_deterministic (i : Fin 5) :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ internalGodelUnaryValue (i.val : V) (w ‘ (0 : V)))
      (internalGodelSuppliedUnaryEnumeratorFixed i) := by
  fin_cases i
  · change IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ internalGodelUnaryValue (0 : V) (w ‘ (0 : V))) internalGodelSUnionEnumeration
    simpa only [internalGodelUnaryValue_zero] using internalGodelSUnionEnumeration_deterministic
      (V := V)
  · change IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ internalGodelUnaryValue (1 : V) (w ‘ (0 : V))) internalGodelDomainEnumeration
    simpa only [internalGodelUnaryValue_one] using internalGodelDomainEnumeration_deterministic
      (V := V)
  · change IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ internalGodelUnaryValue (2 : V) (w ‘ (0 : V))) internalGodelInverseEnumeration
    simpa only [internalGodelUnaryValue_two] using internalGodelInverseEnumeration_deterministic
      (V := V)
  · change IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ internalGodelUnaryValue (3 : V) (w ‘ (0 : V))) internalGodelTripleCycleEnumeration
    simpa only [internalGodelUnaryValue_three] using
      internalGodelTripleCycleEnumeration_deterministic (V := V)
  · change IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ internalGodelUnaryValue (4 : V) (w ‘ (0 : V))) internalGodelTripleSwapEnumeration
    simpa only [internalGodelUnaryValue_four] using
      internalGodelTripleSwapEnumeration_deterministic (V := V)

/-- All ten entries have bounded-source production. The original five
full-source producers enter only through the one-way forgetting adapter. -/
theorem internalGodelSuppliedBinaryEnumeratorFixed_boundedSourceProduction (i : Fin 5) :
    IsInternalSetBoundedSourceProduction (2 : V)
      (internalGodelSuppliedBinaryEnumeratorFixed i)
      (boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness i) := by
  fin_cases i
  · exact IsInternalSetBoundedSourceProduction.of_enumerator
      internalGodelDoubletonEnumeration_production
  · exact internalGodelProdEnumeration_boundedSourceProduction
  · exact internalGodelMembershipRestrictionEnumeration_boundedSourceProduction
  · exact IsInternalSetBoundedSourceProduction.of_enumerator
      internalGodelDiffEnumeration_production
  · exact IsInternalSetBoundedSourceProduction.of_enumerator
      internalGodelInterEnumeration_production

theorem internalGodelSuppliedUnaryEnumeratorFixed_boundedSourceProduction (i : Fin 5) :
    IsInternalSetBoundedSourceProduction (1 : V)
      (internalGodelSuppliedUnaryEnumeratorFixed i)
      (boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness i) := by
  fin_cases i
  · exact IsInternalSetBoundedSourceProduction.of_enumerator
      internalGodelSUnionEnumeration_production
  · exact IsInternalSetBoundedSourceProduction.of_enumerator
      internalGodelDomainEnumeration_production
  · exact internalGodelInverseEnumeration_boundedSourceProduction
  · exact internalGodelTripleCycleEnumeration_boundedSourceProduction
  · exact internalGodelTripleSwapEnumeration_boundedSourceProduction

open Classical in
private noncomputable def suppliedDispatchFive (E : Fin 5 → V → V → V → V → V)
    (o X n t p : V) : V :=
  if o = 0 then E 0 X n t p else if o = 1 then E 1 X n t p
  else if o = 2 then E 2 X n t p else if o = 3 then E 3 X n t p
  else if o = 4 then E 4 X n t p else internalSetFalsum

open Classical in
omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem supplied_ite_definable {m : ℕ}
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

private theorem suppliedDispatchFive_definable
    (E : Fin 5 → V → V → V → V → V)
    (hE : ∀ i, ℒₛₑₜ-function₄[V] (E i)) :
    Language.DefinableFunction₅ ℒₛₑₜ (suppliedDispatchFive E) := by
  have hBranch (i : Fin 5) :
      Language.DefinableFunction ℒₛₑₜ
        (fun v : Fin 5 → V ↦ E i (v 1) (v 2) (v 3) (v 4)) := by
    let := hE i
    exact Language.DefinableFunction₄.comp (F := E i)
      (.projection 1) (.projection 2) (.projection 3) (.projection 4)
  have hTest (a : V) :
      Language.Definable ℒₛₑₜ (fun v : Fin 5 → V ↦ v 0 = a) :=
    Language.DefinableRel.comp (.projection 0) (.const a)
  exact supplied_ite_definable _ _ _ (hTest 0) (hBranch 0)
    (supplied_ite_definable _ _ _ (hTest 1) (hBranch 1)
      (supplied_ite_definable _ _ _ (hTest 2) (hBranch 2)
        (supplied_ite_definable _ _ _ (hTest 3) (hBranch 3)
          (supplied_ite_definable _ _ _ (hTest 4) (hBranch 4) (.const internalSetFalsum)))))

private theorem suppliedDispatchFive_eq_fixed
    (E : Fin 5 → V → V → V → V → V) (i : Fin 5) :
    suppliedDispatchFive E (i.val : V) = E i := by
  have hNe (a b : ℕ) (h : a ≠ b) : (a : V) ≠ (b : V) :=
    (SetSyntaxQuotation.natCode_eq_iff a b).not.mpr h
  fin_cases i
  · change suppliedDispatchFive E (0 : V) = E 0
    funext X n t p
    unfold suppliedDispatchFive
    rw [ite_eq_left rfl]
  · change suppliedDispatchFive E (1 : V) = E 1
    funext X n t p
    have h0 : (1 : V) ≠ (0 : V) := hNe 1 0 (by decide)
    unfold suppliedDispatchFive
    rw [ite_eq_right h0, ite_eq_left rfl]
  · change suppliedDispatchFive E (2 : V) = E 2
    funext X n t p
    have h0 : (2 : V) ≠ (0 : V) := hNe 2 0 (by decide)
    have h1 : (2 : V) ≠ (1 : V) := hNe 2 1 (by decide)
    unfold suppliedDispatchFive
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left rfl]
  · change suppliedDispatchFive E (3 : V) = E 3
    funext X n t p
    have h0 : (3 : V) ≠ (0 : V) := hNe 3 0 (by decide)
    have h1 : (3 : V) ≠ (1 : V) := hNe 3 1 (by decide)
    have h2 : (3 : V) ≠ (2 : V) := hNe 3 2 (by decide)
    unfold suppliedDispatchFive
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl]
  · change suppliedDispatchFive E (4 : V) = E 4
    funext X n t p
    have h0 : (4 : V) ≠ (0 : V) := hNe 4 0 (by decide)
    have h1 : (4 : V) ≠ (1 : V) := hNe 4 1 (by decide)
    have h2 : (4 : V) ≠ (2 : V) := hNe 4 2 (by decide)
    have h3 : (4 : V) ≠ (3 : V) := hNe 4 3 (by decide)
    unfold suppliedDispatchFive
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left rfl]

open Classical in
/-- Total native opcode dispatch. Invalid raw labels return native false;
the literal production matrix below deliberately rejects those labels. -/
noncomputable def internalGodelSuppliedBinaryEnumerator (o X n t p : V) : V :=
  if o = 0 then internalGodelSuppliedBinaryEnumeratorFixed 0 X n t p
  else if o = 1 then internalGodelSuppliedBinaryEnumeratorFixed 1 X n t p
  else if o = 2 then internalGodelSuppliedBinaryEnumeratorFixed 2 X n t p
  else if o = 3 then internalGodelSuppliedBinaryEnumeratorFixed 3 X n t p
  else if o = 4 then internalGodelSuppliedBinaryEnumeratorFixed 4 X n t p
  else internalSetFalsum

open Classical in
noncomputable def internalGodelSuppliedUnaryEnumerator (o X n t p : V) : V :=
  if o = 0 then internalGodelSuppliedUnaryEnumeratorFixed 0 X n t p
  else if o = 1 then internalGodelSuppliedUnaryEnumeratorFixed 1 X n t p
  else if o = 2 then internalGodelSuppliedUnaryEnumeratorFixed 2 X n t p
  else if o = 3 then internalGodelSuppliedUnaryEnumeratorFixed 3 X n t p
  else if o = 4 then internalGodelSuppliedUnaryEnumeratorFixed 4 X n t p
  else internalSetFalsum

instance internalGodelSuppliedBinaryEnumerator.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalGodelSuppliedBinaryEnumerator (V := V)) :=
  suppliedDispatchFive_definable _ (fun i ↦ internalGodelSuppliedBinaryEnumeratorFixed.definable i)

instance internalGodelSuppliedUnaryEnumerator.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalGodelSuppliedUnaryEnumerator (V := V)) :=
  suppliedDispatchFive_definable _ (fun i ↦ internalGodelSuppliedUnaryEnumeratorFixed.definable i)

theorem internalGodelSuppliedBinaryEnumerator_eq_fixed (i : Fin 5) :
    internalGodelSuppliedBinaryEnumerator (i.val : V) =
      internalGodelSuppliedBinaryEnumeratorFixed i :=
  suppliedDispatchFive_eq_fixed _ i

theorem internalGodelSuppliedUnaryEnumerator_eq_fixed (i : Fin 5) :
    internalGodelSuppliedUnaryEnumerator (i.val : V) =
      internalGodelSuppliedUnaryEnumeratorFixed i :=
  suppliedDispatchFive_eq_fixed _ i

theorem internalGodelSuppliedBinaryEnumerator_deterministic {o : V} (ho : o ∈ (5 : V)) :
    IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ internalGodelBinaryValue o (w ‘ (0 : V)) (w ‘ (1 : V)))
      (internalGodelSuppliedBinaryEnumerator o) := by
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  rw [internalGodelSuppliedBinaryEnumerator_eq_fixed]
  exact internalGodelSuppliedBinaryEnumeratorFixed_deterministic i

theorem internalGodelSuppliedUnaryEnumerator_deterministic {o : V} (ho : o ∈ (5 : V)) :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ internalGodelUnaryValue o (w ‘ (0 : V)))
      (internalGodelSuppliedUnaryEnumerator o) := by
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  rw [internalGodelSuppliedUnaryEnumerator_eq_fixed]
  exact internalGodelSuppliedUnaryEnumeratorFixed_deterministic i

private def suppliedUniformWitness (φ : Fin 5 → Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 7 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    ((φ i).subst ![#0, #2, #3, #4, #5, #6])

private theorem suppliedUniformWitness_bounded
    (φ : Fin 5 → Semisentence ℒₛₑₜ 6)
    (hφ : ∀ i, IsMembershipBounded (φ i)) :
    IsMembershipBounded (suppliedUniformWitness φ) := by
  have hDisj {m l : ℕ} (ψ : Fin m → Semisentence ℒₛₑₜ l)
      (hψ : ∀ i, IsMembershipBounded (ψ i)) : IsMembershipBounded (Matrix.disj ψ) := by
    induction m with
    | zero => exact .falsum
    | succ m ih => exact .or (hψ 0) (ih (fun i ↦ ψ i.succ) (fun i ↦ hψ i.succ))
  exact hDisj _ (fun i ↦ .and (boundedNumeralGraph_membershipBounded _ _)
    ((hφ i).subst _))

private theorem suppliedUniformWitness_eval
    (φ : Fin 5 → Semisentence ℒₛₑₜ 6) (e : Fin 7 → V) :
    V ⊧/e (suppliedUniformWitness φ) ↔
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
  simp only [suppliedUniformWitness, Matrix.disj_hom_prop,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, eval_boundedNumeralGraph_iff,
    Semiterm.val_bvar, hSub]


omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem suppliedUniformView_mono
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

/-- A uniform object-level label test, in order y,o,X,n,t,p,C.
Unlike a meta-level family, the native opcode is an actual matrix argument. -/
def boundedInternalGodelSuppliedBinaryEnumeratorWitness : Semisentence ℒₛₑₜ 7 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    ((boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness i).subst ![#0, #2, #3, #4, #5, #6])

def boundedInternalGodelSuppliedUnaryEnumeratorWitness : Semisentence ℒₛₑₜ 7 :=
  Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #1 ⋏
    ((boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness i).subst ![#0, #2, #3, #4, #5, #6])

theorem boundedInternalGodelSuppliedBinaryEnumeratorWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelSuppliedBinaryEnumeratorWitness :=
  suppliedUniformWitness_bounded boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness
    boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness_membershipBounded

theorem boundedInternalGodelSuppliedUnaryEnumeratorWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelSuppliedUnaryEnumeratorWitness :=
  suppliedUniformWitness_bounded boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness
    boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness_membershipBounded

theorem eval_boundedInternalGodelSuppliedBinaryEnumeratorWitness_iff (e : Fin 7 → V) :
    V ⊧/e boundedInternalGodelSuppliedBinaryEnumeratorWitness ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0, e 2, e 3, e 4, e 5, e 6]
          (boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness i) :=
  suppliedUniformWitness_eval boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness e

theorem eval_boundedInternalGodelSuppliedUnaryEnumeratorWitness_iff (e : Fin 7 → V) :
    V ⊧/e boundedInternalGodelSuppliedUnaryEnumeratorWitness ↔
      ∃ i : Fin 5, e 1 = (i.val : V) ∧
        V ⊧/![e 0, e 2, e 3, e 4, e 5, e 6]
          (boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness i) :=
  suppliedUniformWitness_eval boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness e

theorem boundedInternalGodelSuppliedBinaryEnumeratorWitness_sound {y o X n t p C : V}
    (h : V ⊧/![y, o, X, n, t, p, C] boundedInternalGodelSuppliedBinaryEnumeratorWitness) :
    o ∈ (5 : V) ∧ y = internalGodelSuppliedBinaryEnumerator o X n t p := by
  obtain ⟨i, rfl, h⟩ := (eval_boundedInternalGodelSuppliedBinaryEnumeratorWitness_iff ![y, o, X,
    n, t, p, C]).mp h
  refine ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i, rfl⟩, ?_⟩
  rw [internalGodelSuppliedBinaryEnumerator_eq_fixed]
  exact (internalGodelSuppliedBinaryEnumeratorFixed_boundedSourceProduction i).sound h

theorem boundedInternalGodelSuppliedUnaryEnumeratorWitness_sound {y o X n t p C : V}
    (h : V ⊧/![y, o, X, n, t, p, C] boundedInternalGodelSuppliedUnaryEnumeratorWitness) :
    o ∈ (5 : V) ∧ y = internalGodelSuppliedUnaryEnumerator o X n t p := by
  obtain ⟨i, rfl, h⟩ := (eval_boundedInternalGodelSuppliedUnaryEnumeratorWitness_iff ![y, o, X,
    n, t, p, C]).mp h
  refine ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i, rfl⟩, ?_⟩
  rw [internalGodelSuppliedUnaryEnumerator_eq_fixed]
  exact (internalGodelSuppliedUnaryEnumeratorFixed_boundedSourceProduction i).sound h

theorem boundedInternalGodelSuppliedBinaryEnumeratorWitness_mono_support
    {y o X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, o, X, n, t, p, C] boundedInternalGodelSuppliedBinaryEnumeratorWitness) :
    V ⊧/![y, o, X, n, t, p, D] boundedInternalGodelSuppliedBinaryEnumeratorWitness := by
  refine suppliedUniformView_mono (V := V) (fun i ↦ (i.val : V))
    boundedInternalGodelSuppliedBinaryEnumeratorFixedWitness
    boundedInternalGodelSuppliedBinaryEnumeratorWitness
    (fun e ↦ eval_boundedInternalGodelSuppliedBinaryEnumeratorWitness_iff (V := V) e)
    ?_ y o X n t p C D hCD h
  intro i y X n t p C D hCD h
  exact (internalGodelSuppliedBinaryEnumeratorFixed_boundedSourceProduction (V := V) i).mono
    (y := y) (X := X) (n := n) (t := t) (p := p) (C := C) (D := D) hCD h

theorem boundedInternalGodelSuppliedUnaryEnumeratorWitness_mono_support
    {y o X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, o, X, n, t, p, C] boundedInternalGodelSuppliedUnaryEnumeratorWitness) :
    V ⊧/![y, o, X, n, t, p, D] boundedInternalGodelSuppliedUnaryEnumeratorWitness := by
  refine suppliedUniformView_mono (V := V) (fun i ↦ (i.val : V))
    boundedInternalGodelSuppliedUnaryEnumeratorFixedWitness
    boundedInternalGodelSuppliedUnaryEnumeratorWitness
    (fun e ↦ eval_boundedInternalGodelSuppliedUnaryEnumeratorWitness_iff (V := V) e)
    ?_ y o X n t p C D hCD h
  intro i y X n t p C D hCD h
  exact (internalGodelSuppliedUnaryEnumeratorFixed_boundedSourceProduction (V := V) i).mono
    (y := y) (X := X) (n := n) (t := t) (p := p) (C := C) (D := D) hCD h

theorem internalGodelSuppliedBinaryEnumerator_complete {o X n t p : V}
    (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelSuppliedBinaryEnumerator o X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelSuppliedBinaryEnumerator o X n t p, o, X, n, t, p, C]
          boundedInternalGodelSuppliedBinaryEnumeratorWitness := by
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  rw [internalGodelSuppliedBinaryEnumerator_eq_fixed]
  obtain ⟨hy, C, hC, h⟩ :=
    (internalGodelSuppliedBinaryEnumeratorFixed_boundedSourceProduction i).complete hX ht htHF hp
  exact ⟨hy, C, hC, (eval_boundedInternalGodelSuppliedBinaryEnumeratorWitness_iff
    ![internalGodelSuppliedBinaryEnumeratorFixed i X n t p, (i.val : V), X, n, t, p, C]).mpr ⟨i,
      rfl, h⟩⟩

theorem internalGodelSuppliedUnaryEnumerator_complete {o X n t p : V}
    (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelSuppliedUnaryEnumerator o X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelSuppliedUnaryEnumerator o X n t p, o, X, n, t, p, C]
          boundedInternalGodelSuppliedUnaryEnumeratorWitness := by
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  rw [internalGodelSuppliedUnaryEnumerator_eq_fixed]
  obtain ⟨hy, C, hC, h⟩ :=
    (internalGodelSuppliedUnaryEnumeratorFixed_boundedSourceProduction i).complete hX ht htHF hp
  exact ⟨hy, C, hC, (eval_boundedInternalGodelSuppliedUnaryEnumeratorWitness_iff
    ![internalGodelSuppliedUnaryEnumeratorFixed i X n t p, (i.val : V), X, n, t, p, C]).mpr ⟨i,
      rfl, h⟩⟩

theorem internalGodelSuppliedBinaryEnumerator_eq_iff_hf_bounded_certificate
    {o X n t p : V} (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelSuppliedBinaryEnumerator o X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, o, X, n, t, p, C] boundedInternalGodelSuppliedBinaryEnumeratorWitness := by
  constructor
  · rintro rfl
    exact (internalGodelSuppliedBinaryEnumerator_complete ho hX ht htHF hp).2
  · rintro ⟨C, _hC, h⟩
    exact (boundedInternalGodelSuppliedBinaryEnumeratorWitness_sound
      (y := y) (o := o) (X := X) (n := n) (t := t) (p := p) (C := C) h).2

theorem internalGodelSuppliedUnaryEnumerator_eq_iff_hf_bounded_certificate
    {o X n t p : V} (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelSuppliedUnaryEnumerator o X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, o, X, n, t, p, C] boundedInternalGodelSuppliedUnaryEnumeratorWitness := by
  constructor
  · rintro rfl
    exact (internalGodelSuppliedUnaryEnumerator_complete ho hX ht htHF hp).2
  · rintro ⟨C, _hC, h⟩
    exact (boundedInternalGodelSuppliedUnaryEnumeratorWitness_sound
      (y := y) (o := o) (X := X) (n := n) (t := t) (p := p) (C := C) h).2

end
end FFL.FirstOrder.SetTheory
