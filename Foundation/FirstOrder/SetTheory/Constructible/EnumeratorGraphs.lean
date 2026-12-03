module

public import Foundation.FirstOrder.SetTheory.Constructible.BoundedFunctions
public import Foundation.FirstOrder.SetTheory.Constructible.DeterministicEnumeration
public import Foundation.FirstOrder.SetTheory.Constructible.EnumeratorCertificates
public import Foundation.FirstOrder.SetTheory.Constructible.TermCertificates
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSubst
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Mathlib.Tactic.FinCases

/-!
# Enumerator Wrapper, Graph, and Consumer Certificates

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetBoundedBodyProduction -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Production data for an explicit native syntax function on bounded
source bodies. The matrix has arguments y, X, n, t, p, C. Raw soundness and
outer-support monotonicity have no input guard. HF completeness retains
whole-X HF and actual mapHF, even when the native arity is arbitrary.
No semantic operation, output grammar or zdef is part of the data. -/
structure IsInternalSetBoundedSourceProduction (k : V)
    (B : V → V → V → V → V) (φ : Semisentence ℒₛₑₜ 6) : Prop where
  bounded : IsMembershipBounded φ
  sound : ∀ {y X n t p C : V}, (V ⊧/![y, X, n, t, p, C] φ) → y = B X n t p
  mono : ∀ {y X n t p C D : V}, C ⊆ D →
    (V ⊧/![y, X, n, t, p, C] φ) → (V ⊧/![y, X, n, t, p, D] φ)
  complete : ∀ {X n t p : V}, X ∈ cumulativeHierarchy (ω : V) →
    t ∈ internalSetTerms X n ^ k → t ∈ cumulativeHierarchy (ω : V) →
    IsInternalBoundedFormula X (succ n) p →
    B X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![B X n t p, X, n, t, p, C] φ

namespace IsInternalSetBoundedSourceProduction
variable {k : V} {B : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

theorem value_mem (hB : IsInternalSetBoundedSourceProduction k B φ)
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    B X n t p ∈ cumulativeHierarchy (ω : V) :=
  (hB.complete hX ht htHF hp).1

theorem exists_hf (hB : IsInternalSetBoundedSourceProduction k B φ)
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![B X n t p, X, n, t, p, C] φ :=
  (hB.complete hX ht htHF hp).2

theorem eq_iff_hf_certificate (hB : IsInternalSetBoundedSourceProduction k B φ)
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = B X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![y, X, n, t, p, C] φ := by
  constructor
  · rintro rfl
    exact hB.exists_hf hX ht htHF hp
  · rintro ⟨C, _hC, h⟩
    exact hB.sound h

/-- Native finite arity supplies the extra actual-map HF bound. This is
a convenience, not a restriction of the underlying production contract
to externally standard arities or a claim about arbitrary typed maps. -/
theorem complete_of_native_arity (hB : IsInternalSetBoundedSourceProduction k B φ)
    (hk : k ∈ (ω : V)) {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    B X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![B X n t p, X, n, t, p, C] φ :=
  hB.complete hX ht (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX hk ht) hp

/-- The existing full-source contract implies this bounded-source one.
The converse is not asserted, and the supplied syntax function and matrix
are unchanged. The stronger producer does not need the extra mapHF guard. -/
theorem of_enumerator (hB : IsInternalSetEnumeratorProduction k B φ) :
    IsInternalSetBoundedSourceProduction k B φ := by
  refine ⟨hB.bounded, hB.sound, hB.mono, ?_⟩
  intro X n t p hX ht _htHF hp
  exact hB.complete hX ht hp.formula

end IsInternalSetBoundedSourceProduction
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetEnumeratorWrapperCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Literal universal-enumeration production, in order y,X,n,t,p,C.
Both native negations and the given enumerator are checked explicitly. -/
def boundedInternalSetEnumeratorBallWitness (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6
    (boundedInternalSetNegContainerWitness.subst ![#1, #6, #7] ⋏
      φ.subst ![#0, #3, #4, #5, #1, #7] ⋏
      boundedInternalSetNegContainerWitness.subst ![#2, #0, #7]))

theorem boundedInternalSetEnumeratorBallWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetEnumeratorBallWitness φ) :=
  .bex #5 (.bex #6 (.and (boundedInternalSetNegContainerWitness_membershipBounded.subst _)
    (.and (hφ.subst _) (boundedInternalSetNegContainerWitness_membershipBounded.subst _))))

variable {V : Type*} [SetStructure V]

@[simp] theorem eval_boundedInternalSetEnumeratorBallWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetEnumeratorBallWitness φ) ↔
      ∃ q ∈ e 5, ∃ r ∈ e 5,
        (V ⊧/![q, e 4, e 5] boundedInternalSetNegContainerWitness) ∧
        (V ⊧/![r, e 1, e 2, e 3, q, e 5] φ) ∧
        (V ⊧/![e 0, r, e 5] boundedInternalSetNegContainerWitness) := by
  have hInner (ρ : Fin 8 → V) :
      V ⊧/ρ (boundedInternalSetNegContainerWitness.subst ![#1, #6, #7]) ↔
        V ⊧/![ρ 1, ρ 6, ρ 7] boundedInternalSetNegContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘ (![#1, #6, #7] : Fin 3 → Semiterm ℒₛₑₜ Empty 8) =
        ![ρ 1, ρ 6, ρ 7] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hCall (ρ : Fin 8 → V) :
      V ⊧/ρ (φ.subst ![#0, #3, #4, #5, #1, #7]) ↔
        V ⊧/![ρ 0, ρ 3, ρ 4, ρ 5, ρ 1, ρ 7] φ := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#0, #3, #4, #5, #1, #7] : Fin 6 → Semiterm ℒₛₑₜ Empty 8) =
        ![ρ 0, ρ 3, ρ 4, ρ 5, ρ 1, ρ 7] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hOuter (ρ : Fin 8 → V) :
      V ⊧/ρ (boundedInternalSetNegContainerWitness.subst ![#2, #0, #7]) ↔
        V ⊧/![ρ 2, ρ 0, ρ 7] boundedInternalSetNegContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘ (![#2, #0, #7] : Fin 3 → Semiterm ℒₛₑₜ Empty 8) =
        ![ρ 2, ρ 0, ρ 7] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetEnumeratorBallWitness, eval_membershipBex,
    Semiterm.val_bvar, Matrix.cons_val, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, hInner, hCall, hOuter]

attribute [local irreducible] boundedInternalSetEnumeratorBallWitness

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

theorem boundedInternalSetEnumeratorBallWitness_mono_support
    (hP : IsInternalSetEnumeratorProduction k E φ)
    {y X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, t, p, C] (boundedInternalSetEnumeratorBallWitness φ)) :
    V ⊧/![y, X, n, t, p, D] (boundedInternalSetEnumeratorBallWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorBallWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨q, hq, r, hr, hInner, hCall, hOuter⟩ := hData
  apply (eval_boundedInternalSetEnumeratorBallWitness_iff φ ![y, X, n, t, p, D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨q, hCD _ hq, r, hCD _ hr,
    boundedInternalSetNegContainerWitness_mono_support hCD hInner,
    hP.mono hCD hCall, boundedInternalSetNegContainerWitness_mono_support hCD hOuter⟩

theorem boundedInternalSetEnumeratorBallWitness_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n t p C : V}
    (h : V ⊧/![y, X, n, t, p, C] (boundedInternalSetEnumeratorBallWitness φ)) :
    y = internalSetEnumeratorBall E X n t p := by
  have hData := (eval_boundedInternalSetEnumeratorBallWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨q, _hq, r, _hr, hInner, hCall, hOuter⟩ := hData
  have hq := (boundedInternalSetNegContainerWitness_sound hInner).2
  have hr := hP.sound hCall
  have hy := (boundedInternalSetNegContainerWitness_sound hOuter).2
  simpa only [internalSetEnumeratorBall, hq, hr] using hy

private theorem wrapper_names_hf {X : V} (hX : X ∈ cumulativeHierarchy (ω : V)) :
    X ⊆ cumulativeHierarchy (ω : V) :=
  fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx

private theorem wrapper_finite_hf {m : ℕ} (v : Fin m → V)
    (hv : ∀ i, v i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet v Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite v Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact hv i)

/-- The production contract is closed under the actual native Ball
wrapper, including full native source formulas and arbitrary native arity. -/
theorem internalSetEnumeratorBall_complete
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p) :
    internalSetEnumeratorBall E X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorBall E X n t p, X, n, t, p, C]
          (boundedInternalSetEnumeratorBallWitness φ) := by
  let q := internalSetNeg p
  let r := E X n t q
  have hpHF := hp.mem_cumulativeHierarchy_omega_of_free_codes (wrapper_names_hf hX)
  have hq : q ∈ cumulativeHierarchy (ω : V) := internalSetNeg_mem_cumulativeHierarchy_omega hpHF
  obtain ⟨hr, CE, hCE, hCall⟩ := hP.complete hX ht hp.neg
  have hy : internalSetEnumeratorBall E X n t p ∈ cumulativeHierarchy (ω : V) :=
    internalSetNeg_mem_cumulativeHierarchy_omega hr
  obtain ⟨CI, hCI, hInner⟩ := exists_hf_boundedInternalSetNegContainerWitness hpHF
  obtain ⟨CO, hCO, hOuter⟩ := exists_hf_boundedInternalSetNegContainerWitness hr
  let values : Fin 2 → V := ![q, r]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hq, hr, fun i ↦ Fin.elim0 i⟩
  let S := quoteInternalFiniteSet values Finset.univ
  let C := ((CI ∪ CE) ∪ CO) ∪ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCI hCE) hCO)
      (wrapper_finite_hf values hValues)
  have hCIC : CI ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))))
  have hCEC : CE ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))))
  have hCOC : CO ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have hMem (i : Fin 2) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  refine ⟨hy, C, hC, ?_⟩
  apply (eval_boundedInternalSetEnumeratorBallWitness_iff φ
    ![internalSetEnumeratorBall E X n t p, X, n, t, p, C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨q, hMem 0, r, hMem 1, boundedInternalSetNegContainerWitness_mono_support hCIC hInner,
    hP.mono hCEC hCall, boundedInternalSetNegContainerWitness_mono_support hCOC hOuter⟩

theorem internalSetEnumeratorBall_mem_cumulativeHierarchy_omega
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p) :
    internalSetEnumeratorBall E X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorBall_complete hP hX ht hp).1

theorem exists_hf_boundedInternalSetEnumeratorBallWitness
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorBall E X n t p, X, n, t, p, C]
        (boundedInternalSetEnumeratorBallWitness φ) :=
  (internalSetEnumeratorBall_complete hP hX ht hp).2

theorem internalSetEnumeratorBall_eq_iff_hf_bounded_certificate
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p) (y : V) :
    y = internalSetEnumeratorBall E X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, t, p, C] (boundedInternalSetEnumeratorBallWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorBallWitness hP hX ht hp
  · rintro ⟨C, _hC, h⟩
    exact boundedInternalSetEnumeratorBallWitness_sound hP h

theorem IsInternalSetEnumeratorProduction.ball (hP : IsInternalSetEnumeratorProduction k E φ) :
    IsInternalSetEnumeratorProduction k (internalSetEnumeratorBall E)
      (boundedInternalSetEnumeratorBallWitness φ) := by
  refine ⟨boundedInternalSetEnumeratorBallWitness_membershipBounded hP.bounded,
    fun h ↦ boundedInternalSetEnumeratorBallWitness_sound hP h,
    fun hCD h ↦ boundedInternalSetEnumeratorBallWitness_mono_support hP hCD h, ?_⟩
  intro X n t p hX ht hp
  exact internalSetEnumeratorBall_complete hP hX ht hp

/-- Literal membership production, in order y,X,n,z,t,C. The equality
body is constructed, never selected from a semantic existence claim. -/
def boundedInternalSetEnumeratorMemWitness (φ : Semisentence ℒₛₑₜ 6) :
    Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
    (boundedNumeralGraph 0 #3 ⋏
      boundedTaggedKPairGraph 0 #2 #3 ⋏
      boundedInternalSetTermShiftContainerWitness.subst ![#1, #7, #9] ⋏
      boundedInternalSetRelGraph #0 #3 #1 #2 ⋏
      φ.subst ![#4, #5, #6, #8, #0, #9]))))

theorem boundedInternalSetEnumeratorMemWitness_membershipBounded
    {ψ : Semisentence ℒₛₑₜ 6} (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedInternalSetEnumeratorMemWitness ψ) :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
        (.and (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _)
          (.and (boundedInternalSetRelGraph_membershipBounded _ _ _ _) (hψ.subst _))))))))

@[simp] theorem eval_boundedInternalSetEnumeratorMemWitness_iff
    (ψ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetEnumeratorMemWitness ψ) ↔
      ∃ i ∈ e 5, ∃ b ∈ e 5, ∃ w ∈ e 5, ∃ p ∈ e 5,
        i = (0 : V) ∧ b = internalSetBvar i ∧
        (V ⊧/![w, e 3, e 5] boundedInternalSetTermShiftContainerWitness) ∧
        p = internalSetRel i w b ∧ (V ⊧/![e 0, e 1, e 2, e 4, p, e 5] ψ) := by
  have hShift (ρ : Fin 10 → V) :
      V ⊧/ρ (boundedInternalSetTermShiftContainerWitness.subst ![#1, #7, #9]) ↔
        V ⊧/![ρ 1, ρ 7, ρ 9] boundedInternalSetTermShiftContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘ (![#1, #7, #9] : Fin 3 → Semiterm ℒₛₑₜ Empty 10) =
        ![ρ 1, ρ 7, ρ 9] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hCall (ρ : Fin 10 → V) :
      V ⊧/ρ (ψ.subst ![#4, #5, #6, #8, #0, #9]) ↔
        V ⊧/![ρ 4, ρ 5, ρ 6, ρ 8, ρ 0, ρ 9] ψ := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#4, #5, #6, #8, #0, #9] : Fin 6 → Semiterm ℒₛₑₜ Empty 10) =
        ![ρ 4, ρ 5, ρ 6, ρ 8, ρ 0, ρ 9] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetEnumeratorMemWitness, eval_membershipBex,
    Semiterm.val_bvar, Matrix.cons_val, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_boundedNumeralGraph_iff,
    eval_boundedTaggedKPairGraph_iff, eval_boundedInternalSetRelGraph_iff,
    internalSetBvar, cast_zero_def, hShift, hCall]

attribute [local irreducible] boundedInternalSetEnumeratorMemWitness

theorem boundedInternalSetEnumeratorMemWitness_mono_support
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n z t C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorMemWitness φ)) :
    V ⊧/![y, X, n, z, t, D] (boundedInternalSetEnumeratorMemWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorMemWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨i, hi, b, hb, w, hw, p, hp, h0, hbEq, hShift, hpEq, hCall⟩ := hData
  apply (eval_boundedInternalSetEnumeratorMemWitness_iff φ ![y, X, n, z, t, D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨i, hCD _ hi, b, hCD _ hb, w, hCD _ hw, p, hCD _ hp, h0, hbEq,
    boundedInternalSetTermShiftContainerWitness_mono_support hCD hShift, hpEq, hP.mono hCD hCall⟩

theorem boundedInternalSetEnumeratorMemWitness_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n z t C : V}
    (h : V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorMemWitness φ)) :
    y = internalSetEnumeratorMem E X n z t := by
  have hData := (eval_boundedInternalSetEnumeratorMemWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨i, _hi, b, _hb, w, _hw, p, _hp, rfl, rfl, hShift, rfl, hCall⟩ := hData
  have hw := boundedInternalSetTermShiftContainerWitness_sound hShift
  simpa only [internalSetEnumeratorMem, hw] using hP.sound hCall

private theorem wrapper_bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn, ?_⟩
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

/-- The actual shifted equality body is well formed in succ n; no
semantic enumerator-correctness or zdef hypothesis is needed. -/
theorem internalSetEnumeratorMem_complete
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorMem E X n z t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorMem E X n z t, X, n, z, t, C]
          (boundedInternalSetEnumeratorMemWitness φ) := by
  let b := internalSetBvar (0 : V)
  let w := internalSetTermShift z
  let p := internalSetRel (0 : V) w b
  have hBody : IsInternalSetFormula X (succ n) p :=
    (IsInternalBoundedFormula.rel (by simp) hz.shift (wrapper_bound_zero hz.1)).formula
  obtain ⟨hy, CE, hCE, hCall⟩ := hP.complete hX ht hBody
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have hb : b ∈ cumulativeHierarchy (ω : V) := internalSetBvar_mem_cumulativeHierarchy_omega h0
  have hzHF := hz.mem_cumulativeHierarchy_omega_of_free_codes (wrapper_names_hf hX)
  have hw : w ∈ cumulativeHierarchy (ω : V) :=
    internalSetTermShift_mem_cumulativeHierarchy_omega hzHF
  have hp : p ∈ cumulativeHierarchy (ω : V) := internalSetRel_mem_cumulativeHierarchy_omega h0 hw hb
  obtain ⟨CS, hCS, hShift⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hzHF
  let values : Fin 4 → V := ![0, b, w, p]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨h0, hb, hw, hp, fun i ↦ Fin.elim0 i⟩
  let S := quoteInternalFiniteSet values Finset.univ
  let C := (CS ∪ CE) ∪ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCS hCE)
      (wrapper_finite_hf values hValues)
  have hCSC : CS ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))
  have hCEC : CE ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have hMem (i : Fin 4) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  refine ⟨hy, C, hC, ?_⟩
  apply (eval_boundedInternalSetEnumeratorMemWitness_iff φ
    ![internalSetEnumeratorMem E X n z t, X, n, z, t, C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨0, hMem 0, b, hMem 1, w, hMem 2, p, hMem 3, rfl, rfl,
    boundedInternalSetTermShiftContainerWitness_mono_support hCSC hShift, rfl, hP.mono hCEC hCall⟩

theorem internalSetEnumeratorMem_mem_cumulativeHierarchy_omega
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorMem E X n z t ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorMem_complete hP hX hz ht).1

theorem exists_hf_boundedInternalSetEnumeratorMemWitness
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorMem E X n z t, X, n, z, t, C]
        (boundedInternalSetEnumeratorMemWitness φ) :=
  (internalSetEnumeratorMem_complete hP hX hz ht).2

theorem internalSetEnumeratorMem_eq_iff_hf_bounded_certificate
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) (y : V) :
    y = internalSetEnumeratorMem E X n z t ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorMemWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorMemWitness hP hX hz ht
  · rintro ⟨C, _hC, h⟩
    exact boundedInternalSetEnumeratorMemWitness_sound hP h

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetEnumeratorGraphCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Normalize the four local shift-map auxiliaries inside an extensible
outer support. The inner transitive support is retained literally when
the outer support is enlarged. Arguments are shifted map, X, n, t, C. -/
def boundedInternalSetShiftMapContainerWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedInternalSetShiftMapWitness.subst ![#4, #5, #6, #7, #3, #2, #1, #0]))))

theorem boundedInternalSetShiftMapContainerWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetShiftMapContainerWitness :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7
    (boundedInternalSetShiftMapWitness_membershipBounded.subst _))))

/-- The fixed eleven-register graph-production core, before its register
values are membership-bounded by the common support. -/
def boundedInternalSetEnumeratorGraphCore (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 17 :=
  boundedInsertGraph #10 #13 #13 ⋏ boundedNumeralGraph 0 #9 ⋏
    boundedTaggedKPairGraph 0 #8 #9 ⋏
    boundedInternalSetShiftMapContainerWitness.subst ![#7, #12, #13, #15, #16] ⋏
    (boundedInternalSetEnumeratorMemWitness φ).subst ![#6, #12, #10, #8, #7, #16] ⋏
    boundedInternalSetMembershipBallWitness.subst ![#5, #14, #6, #16] ⋏
    boundedInternalSetTermShiftContainerWitness.subst ![#4, #14, #16] ⋏
    boundedNumeralGraph 1 #3 ⋏ boundedInternalSetNRelGraph #2 #3 #8 #4 ⋏
    φ.subst ![#1, #12, #13, #15, #2, #16] ⋏
    boundedInternalSetNegContainerWitness.subst ![#0, #1, #16] ⋏
    boundedInternalSetAndGraph #11 #5 #0

theorem boundedInternalSetEnumeratorGraphCore_membershipBounded {φ : Semisentence ℒₛₑₜ 6}
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (boundedInternalSetEnumeratorGraphCore φ) :=
  .and (boundedInsertGraph_membershipBounded _ _ _)
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
        (.and (boundedInternalSetShiftMapContainerWitness_membershipBounded.subst _)
          (.and ((boundedInternalSetEnumeratorMemWitness_membershipBounded hφ).subst _)
            (.and (boundedInternalSetMembershipBallWitness_membershipBounded.subst _)
              (.and (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _)
                (.and (boundedNumeralGraph_membershipBounded _ _)
                  (.and (boundedInternalSetNRelGraph_membershipBounded _ _ _ _)
                    (.and (hφ.subst _)
                      (.and (boundedInternalSetNegContainerWitness_membershipBounded.subst _)
                        (boundedInternalSetAndGraph_membershipBounded _ _ _)))))))))))

/-- Literal production of the unchanged full equality-graph wrapper.
Arguments are output, X, n, z, t, C. The eleven named intermediate values
follow the fixed raw program; no semantic formula is chosen. -/
def boundedInternalSetEnumeratorGraphWitness (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
    (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12
      (membershipBex #13 (membershipBex #14 (membershipBex #15
        (boundedInternalSetEnumeratorGraphCore φ)))))))))))

theorem boundedInternalSetEnumeratorGraphWitness_membershipBounded {φ : Semisentence ℒₛₑₜ 6}
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (boundedInternalSetEnumeratorGraphWitness
      φ) :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12
    (.bex #13 (.bex #14 (.bex #15 (boundedInternalSetEnumeratorGraphCore_membershipBounded
      hφ)))))))))))

variable {V : Type*} [SetStructure V]

private theorem val_terms_cons {ξ : Type*} {n k : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (v : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiterm.val e ε ∘ (t :> v) = (t.val e ε :> Semiterm.val e ε ∘ v) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem val_terms_nil {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    Semiterm.val e ε ∘ (![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalSetShiftMapContainerWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetShiftMapContainerWitness ↔
      ∃ D ∈ e 4, ∃ T ∈ e 4, ∃ N ∈ e 4, ∃ U ∈ e 4,
        V ⊧/![e 0, e 1, e 2, e 3, D, T, N, U] boundedInternalSetShiftMapWitness := by
  have hSub (ρ : Fin 9 → V) :
      V ⊧/ρ (boundedInternalSetShiftMapWitness.subst ![#4, #5, #6, #7, #3, #2, #1, #0]) ↔
        V ⊧/![ρ 4, ρ 5, ρ 6, ρ 7, ρ 3, ρ 2, ρ 1, ρ 0] boundedInternalSetShiftMapWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#4, #5, #6, #7, #3, #2, #1, #0] : Fin 8 → Semiterm ℒₛₑₜ Empty 9) =
        ![ρ 4, ρ 5, ρ 6, ρ 7, ρ 3, ρ 2, ρ 1, ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetShiftMapContainerWitness, eval_membershipBex,
    Semiterm.val_bvar, Matrix.cons_val, hSub]

theorem boundedInternalSetShiftMapContainerWitness_mono_support {w X n t C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![w, X, n, t, C] boundedInternalSetShiftMapContainerWitness) :
    V ⊧/![w, X, n, t, D] boundedInternalSetShiftMapContainerWitness := by
  obtain ⟨A, hA, T, hT, N, hN, U, hU, hBody⟩ :=
    (eval_boundedInternalSetShiftMapContainerWitness_iff _).mp h
  exact (eval_boundedInternalSetShiftMapContainerWitness_iff _).mpr
    ⟨A, hCD _ hA, T, hCD _ hT, N, hCD _ hN, U, hCD _ hU, hBody⟩

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem boundedInternalSetShiftMapContainerWitness_sound {w X n t C : V}
    (h : V ⊧/![w, X, n, t, C] boundedInternalSetShiftMapContainerWitness) :
    w = internalSetShiftMap X n t := by
  obtain ⟨_A, _hA, _T, _hT, _N, _hN, _U, _hU, hBody⟩ :=
    (eval_boundedInternalSetShiftMapContainerWitness_iff _).mp h
  exact boundedInternalSetShiftMapWitness_sound hBody


theorem exists_hf_boundedInternalSetShiftMapContainerWitness {X n t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetShiftMap X n t, X, n, t, C] boundedInternalSetShiftMapContainerWitness := by
  obtain ⟨D, hD, T, hT, N, hN, U, hU, hBody⟩ := exists_hf_boundedInternalSetShiftMapWitness hX hn ht
  let values : Fin 4 → V := ![D, T, N, U]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hD, hT, hN, hU, fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro z hz
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hz
      exact hValues i)
  have hMem (i : Fin 4) : values i ∈ C := mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨C, hC, (eval_boundedInternalSetShiftMapContainerWitness_iff _).mpr
    ⟨D, hMem 0, T, hMem 1, N, hMem 2, U, hMem 3, hBody⟩⟩

theorem internalSetShiftMap_eq_iff_hf_container_certificate {X n t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ cumulativeHierarchy (ω : V)) (w : V) :
    w = internalSetShiftMap X n t ↔ ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![w, X, n, t, C] boundedInternalSetShiftMapContainerWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetShiftMapContainerWitness hX hn ht
  · rintro ⟨_C, _hC, h⟩
    exact boundedInternalSetShiftMapContainerWitness_sound h

private theorem eval_boundedEnumeratorGraphCore_iff (φ : Semisentence ℒₛₑₜ 6)
    (e : Fin 17 → V) :
    V ⊧/e (boundedInternalSetEnumeratorGraphCore φ) ↔
      e 10 = succ (e 13) ∧ e 9 = (0 : V) ∧ e 8 = internalSetBvar (e 9) ∧
      (V ⊧/![e 7, e 12, e 13, e 15, e 16] boundedInternalSetShiftMapContainerWitness) ∧
      (V ⊧/![e 6, e 12, e 10, e 8, e 7, e 16] (boundedInternalSetEnumeratorMemWitness φ)) ∧
      (V ⊧/![e 5, e 14, e 6, e 16] boundedInternalSetMembershipBallWitness) ∧
      (V ⊧/![e 4, e 14, e 16] boundedInternalSetTermShiftContainerWitness) ∧
      e 3 = (1 : V) ∧ e 2 = internalSetNRel (e 3) (e 8) (e 4) ∧
      (V ⊧/![e 1, e 12, e 13, e 15, e 2, e 16] φ) ∧
      (V ⊧/![e 0, e 1, e 16] boundedInternalSetNegContainerWitness) ∧
      e 11 = internalSetAnd (e 5) (e 0) := by
  simp only [boundedInternalSetEnumeratorGraphCore, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, Semiformula.eval_substs, val_terms_cons, val_terms_nil,
    Semiterm.val_bvar, eval_boundedInsertGraph_iff, eval_boundedNumeralGraph_iff,
    eval_boundedTaggedKPairGraph_iff, eval_boundedInternalSetNRelGraph_iff,
    eval_boundedInternalSetAndGraph_iff, SetTheory.succ, internalSetBvar, cast_zero_def,
      cast_one_def]

theorem eval_boundedInternalSetEnumeratorGraphWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetEnumeratorGraphWitness φ) ↔
      ∃ N ∈ e 5, ∃ z0 ∈ e 5, ∃ b ∈ e 5, ∃ s ∈ e 5, ∃ q ∈ e 5,
        ∃ A ∈ e 5, ∃ sz ∈ e 5, ∃ o ∈ e 5, ∃ r ∈ e 5, ∃ v ∈ e 5, ∃ w ∈ e 5,
          N = succ (e 2) ∧ z0 = (0 : V) ∧ b = internalSetBvar z0 ∧
          (V ⊧/![s, e 1, e 2, e 4, e 5] boundedInternalSetShiftMapContainerWitness) ∧
          (V ⊧/![q, e 1, N, b, s, e 5] (boundedInternalSetEnumeratorMemWitness φ)) ∧
          (V ⊧/![A, e 3, q, e 5] boundedInternalSetMembershipBallWitness) ∧
          (V ⊧/![sz, e 3, e 5] boundedInternalSetTermShiftContainerWitness) ∧
          o = (1 : V) ∧ r = internalSetNRel o b sz ∧
          (V ⊧/![v, e 1, e 2, e 4, r, e 5] φ) ∧
          (V ⊧/![w, v, e 5] boundedInternalSetNegContainerWitness) ∧
          e 0 = internalSetAnd A w := by
  simp only [boundedInternalSetEnumeratorGraphWitness, eval_membershipBex,
    Semiterm.val_bvar, Matrix.cons_val, eval_boundedEnumeratorGraphCore_iff]

attribute [local irreducible] boundedInternalSetEnumeratorGraphWitness

variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

theorem boundedInternalSetEnumeratorGraphWitness_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n z t C : V}
    (h : V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorGraphWitness φ)) :
    y = internalSetEnumeratorGraph E X n z t := by
  have hData := (eval_boundedInternalSetEnumeratorGraphWitness_iff _ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨N, _hN, z0, _hz0, b, _hb, s, _hs, q, _hq, A, _hA, sz, _hsz, o, _ho, r, _hr, v, _hv, w,
    _hw,
      rfl, rfl, rfl, hS, hM, hA, hZS, rfl, rfl, hV, hW, hy⟩ := hData
  have hs := boundedInternalSetShiftMapContainerWitness_sound hS
  have hq := boundedInternalSetEnumeratorMemWitness_sound hP hM
  have hA := boundedInternalSetMembershipBallWitness_sound hA
  have hsz := boundedInternalSetTermShiftContainerWitness_sound hZS
  have hv := hP.sound hV
  have hw := (boundedInternalSetNegContainerWitness_sound hW).2
  simpa only [internalSetEnumeratorGraph, hs, hq, hA, hsz, hv, hw] using hy

theorem boundedInternalSetEnumeratorGraphWitness_mono_support
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n z t C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorGraphWitness φ)) :
    V ⊧/![y, X, n, z, t, D] (boundedInternalSetEnumeratorGraphWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorGraphWitness_iff _ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨N, hN, z0, hz0, b, hb, s, hs, q, hq, A, hA, sz, hsz, o, ho, r, hr, v, hv, w, hw,
      hNEq, h0, hbEq, hS, hM, hAeq, hZS, h1, hrEq, hV, hW, hy⟩ := hData
  apply (eval_boundedInternalSetEnumeratorGraphWitness_iff _ ![y, X, n, z, t, D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨N, hCD _ hN, z0, hCD _ hz0, b, hCD _ hb, s, hCD _ hs, q, hCD _ hq, A, hCD _ hA,
    sz, hCD _ hsz, o, hCD _ ho, r, hCD _ hr, v, hCD _ hv, w, hCD _ hw, hNEq, h0, hbEq,
    boundedInternalSetShiftMapContainerWitness_mono_support hCD hS,
    boundedInternalSetEnumeratorMemWitness_mono_support hP hCD hM,
    boundedInternalSetMembershipBallWitness_mono_support hCD hAeq,
    boundedInternalSetTermShiftContainerWitness_mono_support hCD hZS, h1, hrEq, hP.mono hCD hV,
    boundedInternalSetNegContainerWitness_mono_support hCD hW, hy⟩

private theorem graph_certificate_names_hf {X : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) : X ⊆ cumulativeHierarchy (ω : V) :=
  fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx

private theorem graph_certificate_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn, ?_⟩
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

private theorem graph_certificate_finite_hf {m : ℕ} (v : Fin m → V)
    (hv : ∀ i, v i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet v Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite v Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact hv i)

/-- The actual supplied map being HF is enough to construct the shifted
map certificate. No native arity assumption or semantic operation is
needed in this more general completion statement. -/
theorem internalSetEnumeratorGraph_complete_of_mapHF
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hz : IsInternalSetTerm X n z)
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorGraph E X n z t, X, n, z, t, C]
          (boundedInternalSetEnumeratorGraphWitness φ) := by
  let N := succ n
  let b := internalSetBvar (0 : V)
  let s := internalSetShiftMap X n t
  let q := internalSetEnumeratorMem E X N b s
  let A := internalSetMembershipBall z q
  let sz := internalSetTermShift z
  let r := internalSetNRel (1 : V) b sz
  let v := E X n t r
  let w := internalSetNeg v
  have hNames := graph_certificate_names_hf hX
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hz.1
  have hNω : N ∈ (ω : V) := ω_succ_closed hz.1
  have hN : N ∈ cumulativeHierarchy (ω : V) := mem_cumulativeHierarchy_omega_of_mem_omega hNω
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have h1 : (1 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega one_mem_ω
  have hbTerm : IsInternalSetTerm X N b := graph_certificate_zero hz.1
  have hb : b ∈ cumulativeHierarchy (ω : V) :=
    hbTerm.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hzHF := hz.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hszTerm : IsInternalSetTerm X N sz := hz.shift
  have hsz : sz ∈ cumulativeHierarchy (ω : V) :=
    hszTerm.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hs : s ∈ cumulativeHierarchy (ω : V) :=
    internalSetShiftMap_mem_cumulativeHierarchy_omega hX hnHF htHF
  have hsTyped : s ∈ internalSetTerms X N ^ k := internalSetShiftMap_mem_function ht
  obtain ⟨hq, CM, hCM, hM⟩ := internalSetEnumeratorMem_complete hP hX hbTerm hsTyped
  have hA : A ∈ cumulativeHierarchy (ω : V) :=
    internalSetMembershipBall_mem_cumulativeHierarchy_omega hzHF hq
  have hrTerm : IsInternalSetFormula X N r :=
    isInternalSetFormula_nrel_iff.mpr ⟨hNω, by simp, hbTerm, hszTerm⟩
  have hr : r ∈ cumulativeHierarchy (ω : V) :=
    hrTerm.mem_cumulativeHierarchy_omega_of_free_codes hNames
  obtain ⟨hv, CE, hCE, hE⟩ := hP.complete hX ht hrTerm
  have hw : w ∈ cumulativeHierarchy (ω : V) := internalSetNeg_mem_cumulativeHierarchy_omega hv
  have hOutput : internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) :=
    internalSetAnd_mem_cumulativeHierarchy_omega hA hw
  obtain ⟨CS, hCS, hS⟩ := exists_hf_boundedInternalSetShiftMapContainerWitness hX hnHF htHF
  obtain ⟨CA, hCA, hBall⟩ := exists_hf_boundedInternalSetMembershipBallWitness hzHF hq
  obtain ⟨CZ, hCZ, hShift⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hzHF
  obtain ⟨CW, hCW, hNeg⟩ := exists_hf_boundedInternalSetNegContainerWitness hv
  let supports : Fin 6 → V := ![CS, CM, CA, CZ, CE, CW]
  have hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hCS, hCM, hCA, hCZ, hCE, hCW, fun i ↦ Fin.elim0 i⟩
  let values : Fin 11 → V := ![N, 0, b, s, q, A, sz, 1, r, v, w]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hN, h0, hb, hs, hq, hA, hsz, h1, hr, hv, hw, fun i ↦ Fin.elim0 i⟩
  let U := quoteInternalFiniteSet supports Finset.univ
  let S := quoteInternalFiniteSet values Finset.univ
  let C := (⋃ˢ U) ∪ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.sUnion_mem_cumulativeHierarchy
        (graph_certificate_finite_hf supports hSupports))
      (graph_certificate_finite_hf values hValues)
  have hSub (i : Fin 6) : supports i ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_sUnion_iff.mpr
      ⟨supports i, mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩, hx⟩))
  have hMem (i : Fin 11) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  refine ⟨hOutput, C, hC, ?_⟩
  apply (eval_boundedInternalSetEnumeratorGraphWitness_iff _
    ![internalSetEnumeratorGraph E X n z t, X, n, z, t, C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨N, hMem 0, 0, hMem 1, b, hMem 2, s, hMem 3, q, hMem 4, A, hMem 5,
    sz, hMem 6, 1, hMem 7, r, hMem 8, v, hMem 9, w, hMem 10, rfl, rfl, rfl,
    boundedInternalSetShiftMapContainerWitness_mono_support (hSub 0) hS,
    boundedInternalSetEnumeratorMemWitness_mono_support hP (hSub 1) hM,
    boundedInternalSetMembershipBallWitness_mono_support (hSub 2) hBall,
    boundedInternalSetTermShiftContainerWitness_mono_support (hSub 3) hShift, rfl, rfl,
    hP.mono (hSub 4) hE, boundedInternalSetNegContainerWitness_mono_support (hSub 5) hNeg, rfl⟩

/-- Finite native arity supplies the required actual mapHF bound.
The arity is not identified with an externally standard natural. -/
theorem internalSetEnumeratorGraph_complete
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorGraph E X n z t, X, n, z, t, C]
          (boundedInternalSetEnumeratorGraphWitness φ) :=
  internalSetEnumeratorGraph_complete_of_mapHF hP hX hz ht
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX hk ht)

theorem internalSetEnumeratorGraph_mem_cumulativeHierarchy_omega
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorGraph_complete hP hk hX hz ht).1

theorem exists_hf_boundedInternalSetEnumeratorGraphWitness
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorGraph E X n z t, X, n, z, t, C]
        (boundedInternalSetEnumeratorGraphWitness φ) :=
  (internalSetEnumeratorGraph_complete hP hk hX hz ht).2

theorem internalSetEnumeratorGraph_eq_iff_hf_bounded_certificate
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) (y : V) :
    y = internalSetEnumeratorGraph E X n z t ↔ ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorGraphWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorGraphWitness hP hk hX hz ht
  · rintro ⟨_C, _hC, h⟩
    exact boundedInternalSetEnumeratorGraphWitness_sound hP h

/-- Grammar is supplied separately by the deterministic enumerator's
existing semantic contract, not inferred from the production contract. -/
theorem boundedInternalSetEnumeratorGraphWitness_output_bounded {F : V → V}
    (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) {y X n z t C : V}
    (h : V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorGraphWitness φ))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n y := by
  rw [boundedInternalSetEnumeratorGraphWitness_sound hP h]
  exact hE.graph_bounded hz ht

/-- The accepted literal graph expresses actual full ambient equality
when the supplied enumerator also has its independent semantic contract.
No zdef assumption on E or the operation F is used. -/
theorem eval_internalSetEnumeratorGraph_of_production_certificate {F : V → V}
    (hP : IsInternalSetEnumeratorProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) {y X n z t C M ε v : V}
    (h : V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorGraphWitness φ))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v y ↔
      internalSetTermValue ε v z = F (internalSetSubstitutionValues M ε v t) := by
  rw [boundedInternalSetEnumeratorGraphWitness_sound hP h]
  exact hE.graph_eval hz ht hM hC hε hv

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetAtomicEnumerationBranchCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Literal production of the left-hole, nonzero-relation atomic leaf.
Arguments are output, X, n, u, t, C. Five actual intermediates are named:
succ n, zero, bound zero, the shifted input map, and its equality graph. -/
def boundedInternalSetEnumeratorLeftMembershipBranchWitness
    (φ : Semisentence ℒₛₑₜ 6) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
    (boundedInsertGraph #4 #7 #7 ⋏ boundedNumeralGraph 0 #3 ⋏
      boundedTaggedKPairGraph 0 #2 #3 ⋏
      boundedInternalSetShiftMapContainerWitness.subst ![#1, #6, #7, #9, #10] ⋏
      (boundedInternalSetEnumeratorGraphWitness φ).subst ![#0, #6, #4, #2, #1, #10] ⋏
      boundedInternalSetMembershipBexWitness.subst ![#5, #8, #0, #10])))))

theorem boundedInternalSetEnumeratorLeftMembershipBranchWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
          (.and (boundedInternalSetShiftMapContainerWitness_membershipBounded.subst _)
            (.and ((boundedInternalSetEnumeratorGraphWitness_membershipBounded hφ).subst _)
              (boundedInternalSetMembershipBexWitness_membershipBounded.subst _))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedInternalSetEnumeratorLeftMembershipBranchWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) ↔
      ∃ N ∈ e 5, ∃ i ∈ e 5, ∃ b ∈ e 5, ∃ S ∈ e 5, ∃ G ∈ e 5,
        N = succ (e 2) ∧ i = (0 : V) ∧ b = internalSetBvar i ∧
        (V ⊧/![S, e 1, e 2, e 4, e 5] boundedInternalSetShiftMapContainerWitness) ∧
        (V ⊧/![G, e 1, N, b, S, e 5] (boundedInternalSetEnumeratorGraphWitness φ)) ∧
        (V ⊧/![e 0, e 3, G, e 5] boundedInternalSetMembershipBexWitness) := by
  have hMap (ρ : Fin 11 → V) :
      V ⊧/ρ (boundedInternalSetShiftMapContainerWitness.subst ![#1, #6, #7, #9, #10]) ↔
        V ⊧/![ρ 1, ρ 6, ρ 7, ρ 9, ρ 10] boundedInternalSetShiftMapContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#1, #6, #7, #9, #10] : Fin 5 → Semiterm ℒₛₑₜ Empty 11) =
        ![ρ 1, ρ 6, ρ 7, ρ 9, ρ 10] := by
      funext j
      fin_cases j <;> rfl
    rw [hEnv]
  have hGraph (ρ : Fin 11 → V) :
      V ⊧/ρ ((boundedInternalSetEnumeratorGraphWitness φ).subst ![#0, #6, #4, #2, #1, #10]) ↔
        V ⊧/![ρ 0, ρ 6, ρ 4, ρ 2, ρ 1, ρ 10] (boundedInternalSetEnumeratorGraphWitness φ) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#0, #6, #4, #2, #1, #10] : Fin 6 → Semiterm ℒₛₑₜ Empty 11) =
        ![ρ 0, ρ 6, ρ 4, ρ 2, ρ 1, ρ 10] := by
      funext j
      fin_cases j <;> rfl
    rw [hEnv]
  have hBex (ρ : Fin 11 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#5, #8, #0, #10]) ↔
        V ⊧/![ρ 5, ρ 8, ρ 0, ρ 10] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#5, #8, #0, #10] : Fin 4 → Semiterm ℒₛₑₜ Empty 11) =
        ![ρ 5, ρ 8, ρ 0, ρ 10] := by
      funext j
      fin_cases j <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetEnumeratorLeftMembershipBranchWitness, eval_membershipBex,
    Semiterm.val_bvar, Matrix.cons_val, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_boundedInsertGraph_iff,
    eval_boundedNumeralGraph_iff, eval_boundedTaggedKPairGraph_iff,
    SetTheory.succ, internalSetBvar, cast_zero_def, hMap, hGraph, hBex]

attribute [local irreducible] boundedInternalSetEnumeratorLeftMembershipBranchWitness


/-- The unchanged raw leaf of internalSetEnumeratorAtom when only the
left term is the hole and the relation tag is nonzero. No hole name or
relation tag is stored or reconstructed by this fixed syntax program. -/
noncomputable def internalSetEnumeratorLeftMembershipBranch
    (E : V → V → V → V → V) (X n u t : V) : V :=
  internalSetMembershipBex u
    (internalSetEnumeratorGraph E X (succ n) (internalSetBvar (0 : V))
      (internalSetShiftMap X n t))

variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

theorem boundedInternalSetEnumeratorLeftMembershipBranchWitness_sound
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n u t C : V}
    (h : V ⊧/![y, X, n, u, t, C] (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ)) :
    y = internalSetEnumeratorLeftMembershipBranch E X n u t := by
  have hData := (eval_boundedInternalSetEnumeratorLeftMembershipBranchWitness_iff _ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨N, _hN, i, _hi, b, _hb, S, _hS, G, _hG, rfl, rfl, rfl, hMap, hGraph, hBex⟩ := hData
  have hS := boundedInternalSetShiftMapContainerWitness_sound hMap
  have hG := boundedInternalSetEnumeratorGraphWitness_sound hP hGraph
  have hy := boundedInternalSetMembershipBexWitness_sound hBex
  simpa only [internalSetEnumeratorLeftMembershipBranch, hS, hG] using hy

theorem boundedInternalSetEnumeratorLeftMembershipBranchWitness_mono_support
    (hP : IsInternalSetEnumeratorProduction k E φ) {y X n u t C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, u, t, C] (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ)) :
    V ⊧/![y, X, n, u, t, D] (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorLeftMembershipBranchWitness_iff _ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨N, hN, i, hi, b, hb, S, hS, G, hG, hNEq, h0, hbEq, hMap, hGraph, hBex⟩ := hData
  apply (eval_boundedInternalSetEnumeratorLeftMembershipBranchWitness_iff _ ![y, X, n, u, t, D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨N, hCD _ hN, i, hCD _ hi, b, hCD _ hb, S, hCD _ hS, G, hCD _ hG, hNEq, h0, hbEq,
    boundedInternalSetShiftMapContainerWitness_mono_support hCD hMap,
    boundedInternalSetEnumeratorGraphWitness_mono_support hP hCD hGraph,
    boundedInternalSetMembershipBexWitness_mono_support hCD hBex⟩

private theorem left_branch_names_hf {X : V} (hX : X ∈ cumulativeHierarchy (ω : V)) :
    X ⊆ cumulativeHierarchy (ω : V) :=
  fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx

private theorem left_branch_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn, ?_⟩
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

private theorem left_branch_finite_hf {m : ℕ} (v : Fin m → V)
    (hv : ∀ j, v j ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet v Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite v Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨j, _hj, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact hv j)

/-- Actual input-mapHF suffices for the entire shifted graph leaf.
Whole ordinary-name-setHF is retained, but no hole marker or its HF
membership is a parameter of this certificate. -/
theorem internalSetEnumeratorLeftMembershipBranch_complete_of_mapHF
    (hP : IsInternalSetEnumeratorProduction k E φ) {X n u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hu : IsInternalSetTerm X n u)
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorLeftMembershipBranch E X n u t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorLeftMembershipBranch E X n u t, X, n, u, t, C]
          (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) := by
  let N := succ n
  let b := internalSetBvar (0 : V)
  let S := internalSetShiftMap X n t
  let G := internalSetEnumeratorGraph E X N b S
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hu.1
  have hN : N ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hu.1)
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have hbTerm : IsInternalSetTerm X N b := left_branch_zero hu.1
  have hb : b ∈ cumulativeHierarchy (ω : V) := internalSetBvar_mem_cumulativeHierarchy_omega h0
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    internalSetShiftMap_mem_cumulativeHierarchy_omega hX hnHF htHF
  have hSTyped : S ∈ internalSetTerms X N ^ k := internalSetShiftMap_mem_function ht
  obtain ⟨hG, CG, hCG, hGraph⟩ :=
    internalSetEnumeratorGraph_complete_of_mapHF hP hX hbTerm hSTyped hS
  have huHF := hu.mem_cumulativeHierarchy_omega_of_free_codes (left_branch_names_hf hX)
  have hOutput : internalSetEnumeratorLeftMembershipBranch E X n u t ∈
    cumulativeHierarchy (ω : V) :=
    internalSetMembershipBex_mem_cumulativeHierarchy_omega huHF hG
  obtain ⟨CS, hCS, hMap⟩ := exists_hf_boundedInternalSetShiftMapContainerWitness hX hnHF htHF
  obtain ⟨CB, hCB, hBex⟩ := exists_hf_boundedInternalSetMembershipBexWitness huHF hG
  let supports : Fin 3 → V := ![CS, CG, CB]
  have hSupports : ∀ j, supports j ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hCS, hCG, hCB, fun j ↦ Fin.elim0 j⟩
  let values : Fin 5 → V := ![N, 0, b, S, G]
  have hValues : ∀ j, values j ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hN, h0, hb, hS, hG, fun j ↦ Fin.elim0 j⟩
  let U := quoteInternalFiniteSet supports Finset.univ
  let F := quoteInternalFiniteSet values Finset.univ
  let C := (⋃ˢ U) ∪ F
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.sUnion_mem_cumulativeHierarchy (left_branch_finite_hf supports
        hSupports))
      (left_branch_finite_hf values hValues)
  have hSub (j : Fin 3) : supports j ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_sUnion_iff.mpr
      ⟨supports j, mem_quoteInternalFiniteSet.mpr ⟨j, Finset.mem_univ j, rfl⟩, hx⟩))
  have hMem (j : Fin 5) : values j ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨j, Finset.mem_univ j, rfl⟩))
  refine ⟨hOutput, C, hC, ?_⟩
  apply (eval_boundedInternalSetEnumeratorLeftMembershipBranchWitness_iff _
    ![internalSetEnumeratorLeftMembershipBranch E X n u t, X, n, u, t, C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨N, hMem 0, 0, hMem 1, b, hMem 2, S, hMem 3, G, hMem 4, rfl, rfl, rfl,
    boundedInternalSetShiftMapContainerWitness_mono_support (hSub 0) hMap,
    boundedInternalSetEnumeratorGraphWitness_mono_support hP (hSub 1) hGraph,
    boundedInternalSetMembershipBexWitness_mono_support (hSub 2) hBex⟩

theorem internalSetEnumeratorLeftMembershipBranch_complete
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V)) {X n u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hu : IsInternalSetTerm X n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorLeftMembershipBranch E X n u t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorLeftMembershipBranch E X n u t, X, n, u, t, C]
          (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) :=
  internalSetEnumeratorLeftMembershipBranch_complete_of_mapHF hP hX hu ht
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX hk ht)

theorem internalSetEnumeratorLeftMembershipBranch_mem_cumulativeHierarchy_omega
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V)) {X n u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hu : IsInternalSetTerm X n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorLeftMembershipBranch E X n u t ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorLeftMembershipBranch_complete hP hk hX hu ht).1

theorem exists_hf_boundedInternalSetEnumeratorLeftMembershipBranchWitness
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V)) {X n u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hu : IsInternalSetTerm X n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorLeftMembershipBranch E X n u t, X, n, u, t, C]
        (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) :=
  (internalSetEnumeratorLeftMembershipBranch_complete hP hk hX hu ht).2

theorem internalSetEnumeratorLeftMembershipBranch_eq_iff_hf_bounded_certificate
    (hP : IsInternalSetEnumeratorProduction k E φ) (hk : k ∈ (ω : V)) {X n u t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hu : IsInternalSetTerm X n u)
    (ht : t ∈ internalSetTerms X n ^ k) (y : V) :
    y = internalSetEnumeratorLeftMembershipBranch E X n u t ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, u, t, C] (boundedInternalSetEnumeratorLeftMembershipBranchWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorLeftMembershipBranchWitness hP hk hX hu ht
  · rintro ⟨_C, _hC, h⟩
    exact boundedInternalSetEnumeratorLeftMembershipBranchWitness_sound hP h

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBinaryArgumentMaps -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The unfiltered literal two-entry graph. No term carrier or semantic
choice is involved, even on malformed arguments. -/
noncomputable def internalSetBinaryArgumentMap (u v : V) : V :=
  internalSetFiniteTupleMap ![u, v]

theorem internalSetBinaryArgumentMap_eq_doubleton (u v : V) :
    internalSetBinaryArgumentMap u v = doubleton ⟨(0 : V), u⟩ₖ ⟨(1 : V), v⟩ₖ := by
  apply mem_ext_iff.mpr
  intro z
  simp [internalSetBinaryArgumentMap, mem_internalSetFiniteTupleMap, Fin.exists_fin_succ]

instance internalSetBinaryArgumentMap.definable :
    ℒₛₑₜ-function₂[V] internalSetBinaryArgumentMap := by
  have h : internalSetBinaryArgumentMap (V := V) =
      (fun u v ↦ doubleton ⟨(0 : V), u⟩ₖ ⟨(1 : V), v⟩ₖ) := by
    funext u v
    exact internalSetBinaryArgumentMap_eq_doubleton u v
  rw [h]
  exact Language.DefinableFunction₂.comp (F := doubleton)
    (Language.DefinableFunction₂.comp (F := kpair) (.const (0 : V)) (.projection 0))
    (Language.DefinableFunction₂.comp (F := kpair) (.const (1 : V)) (.projection 1))

theorem internalSetBinaryArgumentMap_mem_function_iff (A u v : V) :
    internalSetBinaryArgumentMap u v ∈ A ^ (2 : V) ↔ u ∈ A ∧ v ∈ A := by
  simpa only [internalSetBinaryArgumentMap, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.forall_fin_zero, and_true,
    show ((2 : ℕ) : V) = 2 from rfl] using
    (internalSetFiniteTupleMap_mem_function_iff (k := 2) A ![u, v])

theorem internalSetBinaryArgumentMap_zero (u v : V) :
    (internalSetBinaryArgumentMap u v) ‘ (0 : V) = u := by
  have hA : ∀ i : Fin 2, (![u, v] i) ∈ doubleton u v := by
    simp only [Fin.forall_fin_succ, Matrix.cons_val]
    simp
  rw [internalSetBinaryArgumentMap,
    internalSetFiniteTupleMap_eq_quoteInternalAssignment (doubleton u v) _ hA]
  exact quoteInternalAssignment_value ![u, v] hA (0 : Fin 2)

theorem internalSetBinaryArgumentMap_one (u v : V) :
    (internalSetBinaryArgumentMap u v) ‘ (1 : V) = v := by
  have hA : ∀ i : Fin 2, (![u, v] i) ∈ doubleton u v := by
    simp only [Fin.forall_fin_succ, Matrix.cons_val]
    simp
  rw [internalSetBinaryArgumentMap,
    internalSetFiniteTupleMap_eq_quoteInternalAssignment (doubleton u v) _ hA]
  exact quoteInternalAssignment_value ![u, v] hA (1 : Fin 2)

theorem internalSetBinaryArgumentMap_mem_cumulativeHierarchy_omega {u v : V}
    (hu : u ∈ cumulativeHierarchy (ω : V)) (hv : v ∈ cumulativeHierarchy (ω : V)) :
    internalSetBinaryArgumentMap u v ∈ cumulativeHierarchy (ω : V) :=
  internalSetFiniteTupleMap_mem_cumulativeHierarchy_omega (by
    simp only [Fin.forall_fin_succ, Matrix.cons_val]
    exact ⟨hu, hv, fun i ↦ Fin.elim0 i⟩)

/-- Substitution acts entrywise on this exact literal graph. -/
theorem internalSetSubstitutionValues_binaryArgumentMap {M X n ε v u w : V}
    (hu : IsInternalSetTerm X n u) (hw : IsInternalSetTerm X n w)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    internalSetSubstitutionValues M ε v (internalSetBinaryArgumentMap u w) =
      internalSetBinaryArgumentMap (internalSetTermValue ε v u) (internalSetTermValue ε v w) := by
  have ht : internalSetBinaryArgumentMap u w ∈ internalSetTerms X n ^ (2 : V) :=
    (internalSetBinaryArgumentMap_mem_function_iff _ _ _).mpr
      ⟨mem_internalSetTerms.mpr hu, mem_internalSetTerms.mpr hw⟩
  have hOut : internalSetBinaryArgumentMap (internalSetTermValue ε v u)
      (internalSetTermValue ε v w) ∈ M ^ (2 : V) :=
    (internalSetBinaryArgumentMap_mem_function_iff _ _ _).mpr
      ⟨hu.value_mem hε hv, hw.value_mem hε hv⟩
  apply nativeFunction_eq_of_values (internalSetSubstitutionValues_mem_function ht hε hv) hOut
  intro i hi
  obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin 2 i).mp hi
  fin_cases j
  · rw [internalSetSubstitutionValues_value ht hε hv hi]
    change internalSetTermValue ε v ((internalSetBinaryArgumentMap u w) ‘ (0 : V)) = _
    rw [internalSetBinaryArgumentMap_zero]
    exact (internalSetBinaryArgumentMap_zero _ _).symm
  · rw [internalSetSubstitutionValues_value ht hε hv hi]
    change internalSetTermValue ε v ((internalSetBinaryArgumentMap u w) ‘ (1 : V)) = _
    rw [internalSetBinaryArgumentMap_one]
    exact (internalSetBinaryArgumentMap_one _ _).symm

/-- The input order for a body under prefix [b,a] is [a,b]. -/
noncomputable def internalSetBinaryBoundArgumentMap : V :=
  internalSetBinaryArgumentMap (internalSetBvar (1 : V)) (internalSetBvar (0 : V))

theorem internalSetBinaryBoundArgumentMap_mem_function {X n : V} (hn : n ∈ (ω : V)) :
    (internalSetBinaryBoundArgumentMap : V) ∈
      internalSetTerms X (internalSetNativeContext 2 n) ^ (2 : V) := by
  apply (internalSetBinaryArgumentMap_mem_function_iff _ _ _).mpr
  constructor
  · exact mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2,
        internalSetNativeContext_prefixIndex hn (1 : Fin 2)⟩)
  · exact mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2,
        internalSetNativeContext_prefixIndex hn (0 : Fin 2)⟩)

theorem internalSetBinaryBoundArgumentMap_mem_cumulativeHierarchy_omega :
    (internalSetBinaryBoundArgumentMap : V) ∈ cumulativeHierarchy (ω : V) :=
  internalSetBinaryArgumentMap_mem_cumulativeHierarchy_omega
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0))
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1)))
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0))
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)))

theorem internalSetSubstitutionValues_binaryBoundArgumentMap {M X n ε v a b : V}
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) (ha : a ∈ M) (hb : b ∈ M) :
    internalSetSubstitutionValues M ε (internalAssignmentPrefix M n ![b, a] v)
      internalSetBinaryBoundArgumentMap = internalSetBinaryArgumentMap a b := by
  have hPrefix : ∀ i : Fin 2, (![b, a] i) ∈ M := by
    simp only [Fin.forall_fin_succ, Matrix.cons_val]
    exact ⟨hb, ha, fun i ↦ Fin.elim0 i⟩
  have h1 : IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (1 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hv.1 2,
        internalSetNativeContext_prefixIndex hv.1 (1 : Fin 2)⟩
  have h0 : IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hv.1 2,
        internalSetNativeContext_prefixIndex hv.1 (0 : Fin 2)⟩
  rw [internalSetBinaryBoundArgumentMap,
    internalSetSubstitutionValues_binaryArgumentMap h1 h0 hε (internalAssignmentPrefix_valid hv
      hPrefix),
    internalSetTermValue_bvar, internalSetTermValue_bvar]
  have hVal1 : (internalAssignmentPrefix M n ![b, a] v) ‘ (1 : V) = a :=
    internalAssignmentPrefix_value hv hPrefix (1 : Fin 2)
  have hVal0 : (internalAssignmentPrefix M n ![b, a] v) ‘ (0 : V) = b :=
    internalAssignmentPrefix_value hv hPrefix (0 : Fin 2)
  rw [hVal1, hVal0]

/-- Repeat the raw first argument. Total native lookup is retained on
malformed input maps too. -/
noncomputable def internalSetBinaryRepeatArgumentMap (t : V) : V :=
  internalSetBinaryArgumentMap (t ‘ (0 : V)) (t ‘ (0 : V))

instance internalSetBinaryRepeatArgumentMap.definable :
    ℒₛₑₜ-function₁[V] internalSetBinaryRepeatArgumentMap := by
  unfold internalSetBinaryRepeatArgumentMap
  exact Language.DefinableFunction₂.comp (F := internalSetBinaryArgumentMap)
    (Language.DefinableFunction₂.comp (F := value) (.projection 0) (.const (0 : V)))
    (Language.DefinableFunction₂.comp (F := value) (.projection 0) (.const (0 : V)))

theorem internalSetBinaryRepeatArgumentMap_mem_function {A t : V} (ht : t ∈ A ^ (2 : V)) :
    internalSetBinaryRepeatArgumentMap t ∈ A ^ (2 : V) := by
  have h0 : (0 : V) ∈ (2 : V) := by simp
  have hx := range_subset_of_mem_function ht _ (value_mem_range ht h0)
  exact (internalSetBinaryArgumentMap_mem_function_iff _ _ _).mpr ⟨hx, hx⟩

theorem internalSetBinaryRepeatArgumentMap_mem_cumulativeHierarchy_omega {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetBinaryRepeatArgumentMap t ∈ cumulativeHierarchy (ω : V) :=
  internalSetBinaryArgumentMap_mem_cumulativeHierarchy_omega
    (IsOrdinal.ω.value_mem_cumulativeHierarchy ht _) (IsOrdinal.ω.value_mem_cumulativeHierarchy
      ht _)

theorem internalSetSubstitutionValues_binaryRepeatArgumentMap {M X n ε v t : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) (hε : ε ∈ M ^ X)
    (hv : IsInternalAssignment M n v) :
    internalSetSubstitutionValues M ε v (internalSetBinaryRepeatArgumentMap t) =
      internalSetBinaryRepeatArgumentMap (internalSetSubstitutionValues M ε v t) := by
  have hi : (0 : V) ∈ (2 : V) := by simp
  have h0 : IsInternalSetTerm X n (t ‘ (0 : V)) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function ht _ (value_mem_range ht hi))
  rw [internalSetBinaryRepeatArgumentMap,
    internalSetSubstitutionValues_binaryArgumentMap h0 h0 hε hv,
    internalSetBinaryRepeatArgumentMap, internalSetSubstitutionValues_value ht hε hv hi]

/-- The existing intrinsic finite-tuple checker, specialized to two entries. -/
def boundedInternalSetBinaryArgumentMapWitness : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetFiniteTermMapWitness 2

theorem boundedInternalSetBinaryArgumentMapWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetBinaryArgumentMapWitness :=
  boundedInternalSetFiniteTermMapWitness_membershipBounded 2

theorem eval_boundedInternalSetBinaryArgumentMapWitness_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetBinaryArgumentMapWitness ↔
      e 0 = internalSetBinaryArgumentMap (e 1) (e 2) := by
  have hTuple : (fun i : Fin 2 ↦ e i.castSucc.succ) = ![e 1, e 2] := by
    funext i
    fin_cases i <;> rfl
  simp only [boundedInternalSetBinaryArgumentMapWitness,
    eval_boundedInternalSetFiniteTermMapWitness_iff, hTuple, internalSetBinaryArgumentMap]

theorem boundedInternalSetBinaryArgumentMapWitness_sound {b u v C : V}
    (h : V ⊧/![b, u, v, C] boundedInternalSetBinaryArgumentMapWitness) :
    b = internalSetBinaryArgumentMap u v :=
  (eval_boundedInternalSetBinaryArgumentMapWitness_iff _).mp h

/-- Literal constant input map for prefix [b,a]. The four auxiliaries
are 0, 1, Bvar1, Bvar0; no whole set of terms is named. -/
def boundedInternalSetBinaryBoundArgumentMapWitness : Semisentence ℒₛₑₜ 2 :=
  membershipBex #1 (membershipBex #2 (membershipBex #3 (membershipBex #4
    (boundedNumeralGraph 0 #3 ⋏ boundedNumeralGraph 1 #2 ⋏
      boundedTaggedKPairGraph 0 #1 #2 ⋏ boundedTaggedKPairGraph 0 #0 #3 ⋏
      boundedInternalSetFiniteTermMapGraph #4 ![#1, #0]))))

theorem boundedInternalSetBinaryBoundArgumentMapWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetBinaryBoundArgumentMapWitness :=
  .bex #1 (.bex #2 (.bex #3 (.bex #4
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
          (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
            (boundedInternalSetFiniteTermMapGraph_membershipBounded _ _))))))))

theorem eval_boundedInternalSetBinaryBoundArgumentMapWitness_iff (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetBinaryBoundArgumentMapWitness ↔
      ∃ i0 ∈ e 1, ∃ i1 ∈ e 1, ∃ u ∈ e 1, ∃ v ∈ e 1,
        i0 = (0 : V) ∧ i1 = (1 : V) ∧
          u = internalSetBvar i1 ∧ v = internalSetBvar i0 ∧
            e 0 = internalSetBinaryArgumentMap u v := by
  have hTuple (ρ : Fin 6 → V) :
      (fun i : Fin 2 ↦ ((![#1, #0] i : Semiterm ℒₛₑₜ Empty 6).val ρ Empty.elim)) =
        ![ρ 1, ρ 0] := by
    funext i
    fin_cases i <;> rfl
  simp only [boundedInternalSetBinaryBoundArgumentMapWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedNumeralGraph_iff, eval_boundedTaggedKPairGraph_iff,
    eval_boundedInternalSetFiniteTermMapGraph_iff, hTuple, Semiterm.val_bvar, Matrix.cons_val,
    internalSetBinaryArgumentMap, internalSetBvar]
  rfl

theorem boundedInternalSetBinaryBoundArgumentMapWitness_sound {b C : V}
    (h : V ⊧/![b, C] boundedInternalSetBinaryBoundArgumentMapWitness) :
    b = internalSetBinaryBoundArgumentMap := by
  obtain ⟨i0, _, i1, _, u, _, v, _, rfl, rfl, rfl, rfl, h⟩ :=
    (eval_boundedInternalSetBinaryBoundArgumentMapWitness_iff _).mp h
  exact h

theorem boundedInternalSetBinaryBoundArgumentMapWitness_mono_support {b C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![b, C] boundedInternalSetBinaryBoundArgumentMapWitness) :
    V ⊧/![b, D] boundedInternalSetBinaryBoundArgumentMapWitness := by
  obtain ⟨i0, hi0, i1, hi1, u, hu, v, hv, hData⟩ :=
    (eval_boundedInternalSetBinaryBoundArgumentMapWitness_iff _).mp h
  exact (eval_boundedInternalSetBinaryBoundArgumentMapWitness_iff _).mpr
    ⟨i0, hCD _ hi0, i1, hCD _ hi1, u, hCD _ hu, v, hCD _ hv, hData⟩

theorem exists_hf_boundedInternalSetBinaryBoundArgumentMapWitness :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBinaryBoundArgumentMap, C]
        boundedInternalSetBinaryBoundArgumentMapWitness := by
  let entries : Fin 4 → V := ![0, 1, internalSetBvar 1, internalSetBvar 0]
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)
  have h1 : (1 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1)
  have hEntries : ∀ i, entries i ∈ cumulativeHierarchy (ω : V) := by
    simp only [entries, Fin.forall_fin_succ, Matrix.cons_val]
    exact ⟨h0, h1, isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy h0 h1,
      isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy h0 h0, fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet entries Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite entries Finset.univ).mem_cumulativeHierarchy_omega (by
      intro z hz
      obtain ⟨i, _, rfl⟩ := mem_quoteInternalFiniteSet.mp hz
      exact hEntries i)
  have hMem (i : Fin 4) : entries i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨C, hC, (eval_boundedInternalSetBinaryBoundArgumentMapWitness_iff _).mpr
    ⟨0, hMem 0, 1, hMem 1, internalSetBvar 1, hMem 2, internalSetBvar 0, hMem 3,
      rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Total first lookup followed by the intrinsic repeated-entry graph.
Only the index 0 and its actual lookup result use the outer support. -/
def boundedInternalSetBinaryRepeatArgumentMapWitness : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3
    (boundedNumeralGraph 0 #1 ⋏ boundedValueGraph #0 #3 #1 ⋏
      boundedInternalSetFiniteTermMapGraph #2 ![#0, #0]))

theorem boundedInternalSetBinaryRepeatArgumentMapWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetBinaryRepeatArgumentMapWitness :=
  .bex #2 (.bex #3 (.and (boundedNumeralGraph_membershipBounded _ _)
    (.and (boundedValueGraph_membershipBounded _ _ _)
      (boundedInternalSetFiniteTermMapGraph_membershipBounded _ _))))

theorem eval_boundedInternalSetBinaryRepeatArgumentMapWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetBinaryRepeatArgumentMapWitness ↔
      ∃ i0 ∈ e 2, ∃ u ∈ e 2,
        i0 = (0 : V) ∧ u = (e 1) ‘ i0 ∧ e 0 = internalSetBinaryArgumentMap u u := by
  have hTuple (ρ : Fin 5 → V) :
      (fun i : Fin 2 ↦ ((![#0, #0] i : Semiterm ℒₛₑₜ Empty 5).val ρ Empty.elim)) =
        ![ρ 0, ρ 0] := by
    funext i
    fin_cases i <;> rfl
  simp only [boundedInternalSetBinaryRepeatArgumentMapWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedNumeralGraph_iff, eval_boundedValueGraph_iff,
    eval_boundedInternalSetFiniteTermMapGraph_iff, hTuple, Semiterm.val_bvar, Matrix.cons_val,
    internalSetBinaryArgumentMap]
  rfl

theorem boundedInternalSetBinaryRepeatArgumentMapWitness_sound {b t C : V}
    (h : V ⊧/![b, t, C] boundedInternalSetBinaryRepeatArgumentMapWitness) :
    b = internalSetBinaryRepeatArgumentMap t := by
  obtain ⟨i0, _, u, _, rfl, rfl, h⟩ :=
    (eval_boundedInternalSetBinaryRepeatArgumentMapWitness_iff _).mp h
  exact h

theorem boundedInternalSetBinaryRepeatArgumentMapWitness_mono_support {b t C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![b, t, C] boundedInternalSetBinaryRepeatArgumentMapWitness) :
    V ⊧/![b, t, D] boundedInternalSetBinaryRepeatArgumentMapWitness := by
  obtain ⟨i0, hi0, u, hu, hData⟩ :=
    (eval_boundedInternalSetBinaryRepeatArgumentMapWitness_iff _).mp h
  exact (eval_boundedInternalSetBinaryRepeatArgumentMapWitness_iff _).mpr
    ⟨i0, hCD _ hi0, u, hCD _ hu, hData⟩

theorem exists_hf_boundedInternalSetBinaryRepeatArgumentMapWitness {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBinaryRepeatArgumentMap t, t, C]
        boundedInternalSetBinaryRepeatArgumentMapWitness := by
  let u := t ‘ (0 : V)
  let C := doubleton (0 : V) u
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)
  have hu : u ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.value_mem_cumulativeHierarchy ht _
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy h0 hu
  exact ⟨C, hC, (eval_boundedInternalSetBinaryRepeatArgumentMapWitness_iff _).mpr
    ⟨0, by simp [C], u, by simp [C], rfl, rfl, rfl⟩⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedEnumeratorConsumers -/

namespace FFL.FirstOrder.SetTheory
section

/- These consumers reuse the existing literal matrices. Only their completeness
   contract is weakened to the actual bounded source calls. Syntax production,
   output grammar, and ambient semantic correctness remain separate. -/
attribute [local irreducible] boundedInternalSetEnumeratorBallWitness
  boundedInternalSetEnumeratorMemWitness boundedInternalSetEnumeratorGraphWitness

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

private theorem consumer_names_hf {X : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) : X ⊆ cumulativeHierarchy (ω : V) :=
  fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx

private theorem consumer_bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn, ?_⟩
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

theorem boundedInternalSetEnumeratorBallWitness_mono_support_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ)
    {y X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, t, p, C] (boundedInternalSetEnumeratorBallWitness φ)) :
    V ⊧/![y, X, n, t, p, D] (boundedInternalSetEnumeratorBallWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorBallWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨q, hq, r, hr, hInner, hCall, hOuter⟩ := hData
  apply (eval_boundedInternalSetEnumeratorBallWitness_iff φ ![y, X, n, t, p, D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨q, hCD _ hq, r, hCD _ hr,
    boundedInternalSetNegContainerWitness_mono_support hCD hInner,
    hP.mono hCD hCall, boundedInternalSetNegContainerWitness_mono_support hCD hOuter⟩


theorem boundedInternalSetEnumeratorBallWitness_sound_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y X n t p C : V}
    (h : V ⊧/![y, X, n, t, p, C] (boundedInternalSetEnumeratorBallWitness φ)) :
    y = internalSetEnumeratorBall E X n t p := by
  have hData := (eval_boundedInternalSetEnumeratorBallWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨q, _hq, r, _hr, hInner, hCall, hOuter⟩ := hData
  have hq := (boundedInternalSetNegContainerWitness_sound hInner).2
  have hr := hP.sound hCall
  have hy := (boundedInternalSetNegContainerWitness_sound hOuter).2
  simpa only [internalSetEnumeratorBall, hq, hr] using hy


theorem internalSetEnumeratorBall_complete_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalSetEnumeratorBall E X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorBall E X n t p, X, n, t, p, C]
          (boundedInternalSetEnumeratorBallWitness φ) := by
  let q := internalSetNeg p
  let r := E X n t q
  have hpHF := hp.formula.mem_cumulativeHierarchy_omega_of_free_codes (consumer_names_hf hX)
  have hq : q ∈ cumulativeHierarchy (ω : V) := internalSetNeg_mem_cumulativeHierarchy_omega hpHF
  obtain ⟨hr, CE, hCE, hCall⟩ := hP.complete hX ht htHF hp.neg
  have hy : internalSetEnumeratorBall E X n t p ∈ cumulativeHierarchy (ω : V) :=
    internalSetNeg_mem_cumulativeHierarchy_omega hr
  obtain ⟨CI, hCI, hInner⟩ := exists_hf_boundedInternalSetNegContainerWitness hpHF
  obtain ⟨CO, hCO, hOuter⟩ := exists_hf_boundedInternalSetNegContainerWitness hr
  let values : Fin 2 → V := ![q, r]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hq, hr, fun i ↦ Fin.elim0 i⟩
  let supports : Fin 3 → V := ![CI, CE, CO]
  have hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hCI, hCE, hCO, fun i ↦ Fin.elim0 i⟩
  obtain ⟨C, hC, hMem, hSub⟩ :=
    exists_hf_pairEnumerationContainer values supports hValues hSupports
  refine ⟨hy, C, hC, ?_⟩
  apply (eval_boundedInternalSetEnumeratorBallWitness_iff φ
    ![internalSetEnumeratorBall E X n t p, X, n, t, p, C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨q, hMem 0, r, hMem 1, boundedInternalSetNegContainerWitness_mono_support (hSub 0) hInner,
    hP.mono (hSub 1) hCall, boundedInternalSetNegContainerWitness_mono_support (hSub 2) hOuter⟩


theorem internalSetEnumeratorBall_mem_cumulativeHierarchy_omega_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    internalSetEnumeratorBall E X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorBall_complete_of_boundedSource hP hX ht htHF hp).1


theorem exists_hf_boundedInternalSetEnumeratorBallWitness_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorBall E X n t p, X, n, t, p, C]
        (boundedInternalSetEnumeratorBallWitness φ) :=
  (internalSetEnumeratorBall_complete_of_boundedSource hP hX ht htHF hp).2


theorem internalSetEnumeratorBall_eq_iff_hf_bounded_certificate_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalSetEnumeratorBall E X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, t, p, C] (boundedInternalSetEnumeratorBallWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorBallWitness_of_boundedSource hP hX ht htHF hp
  · rintro ⟨C, _hC, h⟩
    exact boundedInternalSetEnumeratorBallWitness_sound_of_boundedSource hP h


theorem internalSetEnumeratorBall_boundedSourceProduction (hP :
  IsInternalSetBoundedSourceProduction k E φ) :
    IsInternalSetBoundedSourceProduction k (internalSetEnumeratorBall E)
      (boundedInternalSetEnumeratorBallWitness φ) := by
  refine ⟨boundedInternalSetEnumeratorBallWitness_membershipBounded hP.bounded,
    fun h ↦ boundedInternalSetEnumeratorBallWitness_sound_of_boundedSource hP h,
    fun hCD h ↦ boundedInternalSetEnumeratorBallWitness_mono_support_of_boundedSource hP hCD h, ?_⟩
  intro X n t p hX ht htHF hp
  exact internalSetEnumeratorBall_complete_of_boundedSource hP hX ht htHF hp


theorem boundedInternalSetEnumeratorMemWitness_mono_support_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y X n z t C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorMemWitness φ)) :
    V ⊧/![y, X, n, z, t, D] (boundedInternalSetEnumeratorMemWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorMemWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨i, hi, b, hb, w, hw, p, hp, h0, hbEq, hShift, hpEq, hCall⟩ := hData
  apply (eval_boundedInternalSetEnumeratorMemWitness_iff φ ![y, X, n, z, t, D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨i, hCD _ hi, b, hCD _ hb, w, hCD _ hw, p, hCD _ hp, h0, hbEq,
    boundedInternalSetTermShiftContainerWitness_mono_support hCD hShift, hpEq, hP.mono hCD hCall⟩


theorem boundedInternalSetEnumeratorMemWitness_sound_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y X n z t C : V}
    (h : V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorMemWitness φ)) :
    y = internalSetEnumeratorMem E X n z t := by
  have hData := (eval_boundedInternalSetEnumeratorMemWitness_iff φ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨i, _hi, b, _hb, w, _hw, p, _hp, rfl, rfl, hShift, rfl, hCall⟩ := hData
  have hw := boundedInternalSetTermShiftContainerWitness_sound hShift
  simpa only [internalSetEnumeratorMem, hw] using hP.sound hCall


theorem internalSetEnumeratorMem_complete_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (htHF : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorMem E X n z t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorMem E X n z t, X, n, z, t, C]
          (boundedInternalSetEnumeratorMemWitness φ) := by
  let b := internalSetBvar (0 : V)
  let w := internalSetTermShift z
  let p := internalSetRel (0 : V) w b
  have hBody : IsInternalBoundedFormula X (succ n) p :=
    .rel (by simp) hz.shift (consumer_bound_zero hz.1)
  obtain ⟨hy, CE, hCE, hCall⟩ := hP.complete hX ht htHF hBody
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have hb : b ∈ cumulativeHierarchy (ω : V) := internalSetBvar_mem_cumulativeHierarchy_omega h0
  have hzHF := hz.mem_cumulativeHierarchy_omega_of_free_codes (consumer_names_hf hX)
  have hw : w ∈ cumulativeHierarchy (ω : V) :=
    internalSetTermShift_mem_cumulativeHierarchy_omega hzHF
  have hp : p ∈ cumulativeHierarchy (ω : V) := internalSetRel_mem_cumulativeHierarchy_omega h0 hw hb
  obtain ⟨CS, hCS, hShift⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hzHF
  let values : Fin 4 → V := ![0, b, w, p]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨h0, hb, hw, hp, fun i ↦ Fin.elim0 i⟩
  let supports : Fin 2 → V := ![CS, CE]
  have hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hCS, hCE, fun i ↦ Fin.elim0 i⟩
  obtain ⟨C, hC, hMem, hSub⟩ :=
    exists_hf_pairEnumerationContainer values supports hValues hSupports
  refine ⟨hy, C, hC, ?_⟩
  apply (eval_boundedInternalSetEnumeratorMemWitness_iff φ
    ![internalSetEnumeratorMem E X n z t, X, n, z, t, C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨0, hMem 0, b, hMem 1, w, hMem 2, p, hMem 3, rfl, rfl,
    boundedInternalSetTermShiftContainerWitness_mono_support (hSub 0) hShift, rfl,
      hP.mono (hSub 1) hCall⟩


theorem internalSetEnumeratorMem_mem_cumulativeHierarchy_omega_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (htHF : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorMem E X n z t ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorMem_complete_of_boundedSource hP hX hz ht htHF).1


theorem exists_hf_boundedInternalSetEnumeratorMemWitness_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (htHF : t ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorMem E X n z t, X, n, z, t, C]
        (boundedInternalSetEnumeratorMemWitness φ) :=
  (internalSetEnumeratorMem_complete_of_boundedSource hP hX hz ht htHF).2


theorem internalSetEnumeratorMem_eq_iff_hf_bounded_certificate_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (htHF : t ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetEnumeratorMem E X n z t ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorMemWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorMemWitness_of_boundedSource hP hX hz ht htHF
  · rintro ⟨C, _hC, h⟩
    exact boundedInternalSetEnumeratorMemWitness_sound_of_boundedSource hP h


theorem boundedInternalSetEnumeratorGraphWitness_sound_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y X n z t C : V}
    (h : V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorGraphWitness φ)) :
    y = internalSetEnumeratorGraph E X n z t := by
  have hData := (eval_boundedInternalSetEnumeratorGraphWitness_iff _ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨N, _hN, z0, _hz0, b, _hb, s, _hs, q, _hq, A, _hA, sz, _hsz, o, _ho, r, _hr, v, _hv, w,
    _hw,
      rfl, rfl, rfl, hS, hM, hA, hZS, rfl, rfl, hV, hW, hy⟩ := hData
  have hs := boundedInternalSetShiftMapContainerWitness_sound hS
  have hq := boundedInternalSetEnumeratorMemWitness_sound_of_boundedSource hP hM
  have hA := boundedInternalSetMembershipBallWitness_sound hA
  have hsz := boundedInternalSetTermShiftContainerWitness_sound hZS
  have hv := hP.sound hV
  have hw := (boundedInternalSetNegContainerWitness_sound hW).2
  simpa only [internalSetEnumeratorGraph, hs, hq, hA, hsz, hv, hw] using hy


theorem boundedInternalSetEnumeratorGraphWitness_mono_support_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {y X n z t C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorGraphWitness φ)) :
    V ⊧/![y, X, n, z, t, D] (boundedInternalSetEnumeratorGraphWitness φ) := by
  have hData := (eval_boundedInternalSetEnumeratorGraphWitness_iff _ _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨N, hN, z0, hz0, b, hb, s, hs, q, hq, A, hA, sz, hsz, o, ho, r, hr, v, hv, w, hw,
      hNEq, h0, hbEq, hS, hM, hAeq, hZS, h1, hrEq, hV, hW, hy⟩ := hData
  apply (eval_boundedInternalSetEnumeratorGraphWitness_iff _ ![y, X, n, z, t, D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨N, hCD _ hN, z0, hCD _ hz0, b, hCD _ hb, s, hCD _ hs, q, hCD _ hq, A, hCD _ hA,
    sz, hCD _ hsz, o, hCD _ ho, r, hCD _ hr, v, hCD _ hv, w, hCD _ hw, hNEq, h0, hbEq,
    boundedInternalSetShiftMapContainerWitness_mono_support hCD hS,
    boundedInternalSetEnumeratorMemWitness_mono_support_of_boundedSource hP hCD hM,
    boundedInternalSetMembershipBallWitness_mono_support hCD hAeq,
    boundedInternalSetTermShiftContainerWitness_mono_support hCD hZS, h1, hrEq, hP.mono hCD hV,
    boundedInternalSetNegContainerWitness_mono_support hCD hW, hy⟩


theorem internalSetEnumeratorGraph_complete_of_mapHF_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) {X n z t : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hz : IsInternalSetTerm X n z)
    (ht : t ∈ internalSetTerms X n ^ k) (htHF : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorGraph E X n z t, X, n, z, t, C]
          (boundedInternalSetEnumeratorGraphWitness φ) := by
  let N := succ n
  let b := internalSetBvar (0 : V)
  let s := internalSetShiftMap X n t
  let q := internalSetEnumeratorMem E X N b s
  let A := internalSetMembershipBall z q
  let sz := internalSetTermShift z
  let r := internalSetNRel (1 : V) b sz
  let v := E X n t r
  let w := internalSetNeg v
  have hNames := consumer_names_hf hX
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hz.1
  have hNω : N ∈ (ω : V) := ω_succ_closed hz.1
  have hN : N ∈ cumulativeHierarchy (ω : V) := mem_cumulativeHierarchy_omega_of_mem_omega hNω
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have h1 : (1 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega one_mem_ω
  have hbTerm : IsInternalSetTerm X N b := consumer_bound_zero hz.1
  have hb : b ∈ cumulativeHierarchy (ω : V) :=
    hbTerm.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hzHF := hz.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hszTerm : IsInternalSetTerm X N sz := hz.shift
  have hsz : sz ∈ cumulativeHierarchy (ω : V) :=
    hszTerm.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hs : s ∈ cumulativeHierarchy (ω : V) :=
    internalSetShiftMap_mem_cumulativeHierarchy_omega hX hnHF htHF
  have hsTyped : s ∈ internalSetTerms X N ^ k := internalSetShiftMap_mem_function ht
  obtain ⟨hq, CM, hCM, hM⟩ :=
    internalSetEnumeratorMem_complete_of_boundedSource hP hX hbTerm hsTyped hs
  have hA : A ∈ cumulativeHierarchy (ω : V) :=
    internalSetMembershipBall_mem_cumulativeHierarchy_omega hzHF hq
  have hrTerm : IsInternalBoundedFormula X N r :=
    .nrel (by simp) hbTerm hszTerm
  have hr : r ∈ cumulativeHierarchy (ω : V) :=
    hrTerm.formula.mem_cumulativeHierarchy_omega_of_free_codes hNames
  obtain ⟨hv, CE, hCE, hE⟩ := hP.complete hX ht htHF hrTerm
  have hw : w ∈ cumulativeHierarchy (ω : V) := internalSetNeg_mem_cumulativeHierarchy_omega hv
  have hOutput : internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) :=
    internalSetAnd_mem_cumulativeHierarchy_omega hA hw
  obtain ⟨CS, hCS, hS⟩ := exists_hf_boundedInternalSetShiftMapContainerWitness hX hnHF htHF
  obtain ⟨CA, hCA, hBall⟩ := exists_hf_boundedInternalSetMembershipBallWitness hzHF hq
  obtain ⟨CZ, hCZ, hShift⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hzHF
  obtain ⟨CW, hCW, hNeg⟩ := exists_hf_boundedInternalSetNegContainerWitness hv
  let supports : Fin 6 → V := ![CS, CM, CA, CZ, CE, CW]
  have hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hCS, hCM, hCA, hCZ, hCE, hCW, fun i ↦ Fin.elim0 i⟩
  let values : Fin 11 → V := ![N, 0, b, s, q, A, sz, 1, r, v, w]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hN, h0, hb, hs, hq, hA, hsz, h1, hr, hv, hw, fun i ↦ Fin.elim0 i⟩
  obtain ⟨C, hC, hMem, hSub⟩ :=
    exists_hf_pairEnumerationContainer values supports hValues hSupports
  refine ⟨hOutput, C, hC, ?_⟩
  apply (eval_boundedInternalSetEnumeratorGraphWitness_iff _
    ![internalSetEnumeratorGraph E X n z t, X, n, z, t, C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨N, hMem 0, 0, hMem 1, b, hMem 2, s, hMem 3, q, hMem 4, A, hMem 5,
    sz, hMem 6, 1, hMem 7, r, hMem 8, v, hMem 9, w, hMem 10, rfl, rfl, rfl,
    boundedInternalSetShiftMapContainerWitness_mono_support (hSub 0) hS,
    boundedInternalSetEnumeratorMemWitness_mono_support_of_boundedSource hP (hSub 1) hM,
    boundedInternalSetMembershipBallWitness_mono_support (hSub 2) hBall,
    boundedInternalSetTermShiftContainerWitness_mono_support (hSub 3) hShift, rfl, rfl,
    hP.mono (hSub 4) hE, boundedInternalSetNegContainerWitness_mono_support (hSub 5) hNeg, rfl⟩


theorem internalSetEnumeratorGraph_complete_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetEnumeratorGraph E X n z t, X, n, z, t, C]
          (boundedInternalSetEnumeratorGraphWitness φ) :=
  internalSetEnumeratorGraph_complete_of_mapHF_of_boundedSource hP hX hz ht
    (internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX hk ht)


theorem internalSetEnumeratorGraph_mem_cumulativeHierarchy_omega_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) :=
  (internalSetEnumeratorGraph_complete_of_boundedSource hP hk hX hz ht).1


theorem exists_hf_boundedInternalSetEnumeratorGraphWitness_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetEnumeratorGraph E X n z t, X, n, z, t, C]
        (boundedInternalSetEnumeratorGraphWitness φ) :=
  (internalSetEnumeratorGraph_complete_of_boundedSource hP hk hX hz ht).2


theorem internalSetEnumeratorGraph_eq_iff_hf_bounded_certificate_of_boundedSource
    (hP : IsInternalSetBoundedSourceProduction k E φ) (hk : k ∈ (ω : V))
    {X n z t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) (y : V) :
    y = internalSetEnumeratorGraph E X n z t ↔ ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorGraphWitness φ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetEnumeratorGraphWitness_of_boundedSource hP hk hX hz ht
  · rintro ⟨_C, _hC, h⟩
    exact boundedInternalSetEnumeratorGraphWitness_sound_of_boundedSource hP h


theorem boundedInternalSetEnumeratorGraphWitness_output_bounded_of_boundedSource {F : V → V}
    (hP : IsInternalSetBoundedSourceProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) {y X n z t C : V}
    (h : V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorGraphWitness φ))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n y := by
  rw [boundedInternalSetEnumeratorGraphWitness_sound_of_boundedSource hP h]
  exact hE.graph_bounded hz ht


theorem eval_internalSetEnumeratorGraph_of_production_certificate_of_boundedSource {F : V → V}
    (hP : IsInternalSetBoundedSourceProduction k E φ)
    (hE : IsInternalSetDeterministicEnumerator k F E) {y X n z t C M ε v : V}
    (h : V ⊧/![y, X, n, z, t, C] (boundedInternalSetEnumeratorGraphWitness φ))
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v y ↔
      internalSetTermValue ε v z = F (internalSetSubstitutionValues M ε v t) := by
  rw [boundedInternalSetEnumeratorGraphWitness_sound_of_boundedSource hP h]
  exact hE.graph_eval hz ht hM hC hε hv

end
end FFL.FirstOrder.SetTheory
