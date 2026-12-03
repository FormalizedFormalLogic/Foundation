module

public import Foundation.FirstOrder.SetTheory.Constructible.BodyCertificates
public import Foundation.FirstOrder.SetTheory.Constructible.DeterministicEnumeration
public import Foundation.FirstOrder.SetTheory.Constructible.TermCertificates
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Mathlib.Tactic.FinCases

/-!
# Pair, Lifted, and Higher-Row Enumerator Certificates

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

/-! ### InternalGodelLiftedEnumerationCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Exact production of the existing union enumerator. Arguments are
output, free names, native context, native input map, source body, support.
The support need not be transitive. -/
def boundedInternalGodelSUnionEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7
    (membershipBex #8 (membershipBex #9
      (boundedNumeralGraph 0 #4 ⋏
        boundedValueGraph #3 #8 #4 ⋏
        boundedTaggedKPairGraph 0 #2 #4 ⋏
        (boundedInternalSetBodyLiftWitness 1).subst ![#1, #6, #7, #9, #10] ⋏
        boundedInternalSetMembershipBexWitness.subst ![#0, #2, #1, #10] ⋏
        boundedInternalSetMembershipBexWitness.subst ![#5, #3, #0, #10])))))

theorem boundedInternalGodelSUnionEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelSUnionEnumerationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedValueGraph_membershipBounded _ _ _)
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
          (.and ((boundedInternalSetBodyLiftWitness_membershipBounded 1).subst _)
            (.and (boundedInternalSetMembershipBexWitness_membershipBounded.subst _)
              (boundedInternalSetMembershipBexWitness_membershipBounded.subst _))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedInternalGodelSUnionEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelSUnionEnumerationWitness ↔
      ∃ i ∈ e 5, ∃ a ∈ e 5, ∃ z ∈ e 5, ∃ L ∈ e 5, ∃ Q ∈ e 5,
        i = (0 : V) ∧ a = (e 3) ‘ i ∧ z = internalSetBvar i ∧
        (V ⊧/![L, e 1, e 2, e 4, e 5] (boundedInternalSetBodyLiftWitness 1)) ∧
        (V ⊧/![Q, z, L, e 5] boundedInternalSetMembershipBexWitness) ∧
        (V ⊧/![e 0, a, Q, e 5] boundedInternalSetMembershipBexWitness) := by
  have hLift (ρ : Fin 11 → V) :
      V ⊧/ρ ((boundedInternalSetBodyLiftWitness 1).subst ![#1, #6, #7, #9, #10]) ↔
        V ⊧/![ρ 1, ρ 6, ρ 7, ρ 9, ρ 10] (boundedInternalSetBodyLiftWitness 1) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#1, #6, #7, #9, #10] : Fin 5 → Semiterm ℒₛₑₜ Empty 11) =
        ![ρ 1, ρ 6, ρ 7, ρ 9, ρ 10] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hInner (ρ : Fin 11 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#0, #2, #1, #10]) ↔
        V ⊧/![ρ 0, ρ 2, ρ 1, ρ 10] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#0, #2, #1, #10] : Fin 4 → Semiterm ℒₛₑₜ Empty 11) = ![ρ 0, ρ 2, ρ 1, ρ 10] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hOuter (ρ : Fin 11 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#5, #3, #0, #10]) ↔
        V ⊧/![ρ 5, ρ 3, ρ 0, ρ 10] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#5, #3, #0, #10] : Fin 4 → Semiterm ℒₛₑₜ Empty 11) = ![ρ 5, ρ 3, ρ 0, ρ 10] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp [-Defined.eval_iff, boundedInternalGodelSUnionEnumerationWitness,
    eval_boundedNumeralGraph_iff, eval_boundedValueGraph_iff,
    eval_boundedTaggedKPairGraph_iff, internalSetBvar, hLift, hInner, hOuter]

theorem boundedInternalGodelSUnionEnumerationWitness_mono_support
    {y X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalGodelSUnionEnumerationWitness) :
    V ⊧/![y, X, n, t, p, D] boundedInternalGodelSUnionEnumerationWitness := by
  obtain ⟨i, hi, a, ha, z, hz, L, hL, Q, hQ, h0, hv, hzEq, hLift, hInner, hOuter⟩ :=
    (eval_boundedInternalGodelSUnionEnumerationWitness_iff _).mp h
  exact (eval_boundedInternalGodelSUnionEnumerationWitness_iff _).mpr
    ⟨i, hCD _ hi, a, hCD _ ha, z, hCD _ hz, L, hCD _ hL, Q, hCD _ hQ, h0, hv, hzEq,
      boundedInternalSetBodyLiftWitness_mono_support 1 hCD hLift,
      boundedInternalSetMembershipBexWitness_mono_support hCD hInner,
      boundedInternalSetMembershipBexWitness_mono_support hCD hOuter⟩


theorem boundedInternalGodelSUnionEnumerationWitness_sound {y X n t p C : V}
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalGodelSUnionEnumerationWitness) :
    y = internalGodelSUnionEnumeration X n t p := by
  obtain ⟨i, _hi, a, _ha, z, _hz, L, _hL, Q, _hQ, rfl, rfl, rfl, hLift, hInner, hOuter⟩ :=
    (eval_boundedInternalGodelSUnionEnumerationWitness_iff _).mp h
  have hL := (boundedInternalSetBodyLiftWitness_sound 1 hLift).2.2.2
  have hI := boundedInternalSetMembershipBexWitness_sound hInner
  have hO := boundedInternalSetMembershipBexWitness_sound hOuter
  simpa only [Matrix.cons_val, internalGodelSUnionEnumeration, hL, hI] using hO

theorem boundedInternalGodelSUnionEnumerationWitness_output_bounded {y X n t p C : V}
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalGodelSUnionEnumerationWitness)
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) : IsInternalBoundedFormula X n y := by
  rw [boundedInternalGodelSUnionEnumerationWitness_sound h]
  exact internalGodelSUnionEnumeration_bounded ht hp

private theorem lifted_unary_term {X n t : V}
    (ht : t ∈ internalSetTerms X n ^ (1 : V)) : IsInternalSetTerm X n (t ‘ (0 : V)) :=
  mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp)))

private theorem lifted_names_hf {X : V} (hX : X ∈ cumulativeHierarchy (ω : V)) :
    X ⊆ cumulativeHierarchy (ω : V) :=
  fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx

/-- Full native source grammar suffices; only the exact body lift, not
boundedness of the source body, is needed for the HF output claim. -/
theorem internalGodelSUnionEnumeration_mem_cumulativeHierarchy_omega
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    internalGodelSUnionEnumeration X n t p ∈ cumulativeHierarchy (ω : V) := by
  have ha := lifted_unary_term ht
  have hz : internalSetBvar (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    internalSetBvar_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
  exact internalSetMembershipBex_mem_cumulativeHierarchy_omega
    (ha.mem_cumulativeHierarchy_omega_of_free_codes (lifted_names_hf hX))
    (internalSetMembershipBex_mem_cumulativeHierarchy_omega hz
      (internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega 1 hX ha.1 hp))

theorem exists_hf_boundedInternalGodelSUnionEnumerationWitness
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelSUnionEnumeration X n t p, X, n, t, p, C]
        boundedInternalGodelSUnionEnumerationWitness := by
  let a := t ‘ (0 : V)
  let z := internalSetBvar (0 : V)
  let L := internalSetBoundedBodyLift 1 X n p
  let Q := internalSetMembershipBex z L
  have hTerm := lifted_unary_term ht
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have ha : a ∈ cumulativeHierarchy (ω : V) :=
    hTerm.mem_cumulativeHierarchy_omega_of_free_codes (lifted_names_hf hX)
  have hz : z ∈ cumulativeHierarchy (ω : V) :=
    internalSetBvar_mem_cumulativeHierarchy_omega h0
  have hL : L ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega 1 hX hTerm.1 hp
  have hQ : Q ∈ cumulativeHierarchy (ω : V) :=
    internalSetMembershipBex_mem_cumulativeHierarchy_omega hz hL
  obtain ⟨CL, hCL, hLift⟩ := exists_hf_boundedInternalSetBodyLiftWitness 1 hX hTerm.1 hp
  obtain ⟨CI, hCI, hInner⟩ := exists_hf_boundedInternalSetMembershipBexWitness hz hL
  obtain ⟨CO, hCO, hOuter⟩ := exists_hf_boundedInternalSetMembershipBexWitness ha hQ
  let values : Fin 5 → V := ![0, a, z, L, Q]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨h0, ha, hz, hL, hQ, fun i ↦ Fin.elim0 i⟩
  let S := quoteInternalFiniteSet values Finset.univ
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  let C := ((CL ∪ CI) ∪ CO) ∪ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCL hCI) hCO) hS
  have hCLC : CL ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))))
  have hCIC : CI ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))))
  have hCOC : CO ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have hMem (i : Fin 5) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  exact ⟨C, hC, (eval_boundedInternalGodelSUnionEnumerationWitness_iff _).mpr
    ⟨0, hMem 0, a, hMem 1, z, hMem 2, L, hMem 3, Q, hMem 4, rfl, rfl, rfl,
      boundedInternalSetBodyLiftWitness_mono_support 1 hCLC hLift,
      boundedInternalSetMembershipBexWitness_mono_support hCIC hInner,
      boundedInternalSetMembershipBexWitness_mono_support hCOC hOuter⟩⟩

theorem internalGodelSUnionEnumeration_eq_iff_hf_bounded_certificate
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalSetFormula X (succ n) p) (y : V) :
    y = internalGodelSUnionEnumeration X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, t, p, C] boundedInternalGodelSUnionEnumerationWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelSUnionEnumerationWitness hX ht hp
  · rintro ⟨C, _hC, h⟩
    exact boundedInternalGodelSUnionEnumerationWitness_sound h


/-- Exact production of the unchanged domain enumerator. The thirteen
auxiliaries are zero, the input lookup, bound zero, the lifted context,
three term shifts, the finite tuple map, test, body lift, conjunction,
and two inner quantifiers. Every auxiliary is in the common support. -/
def boundedInternalGodelDomainEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
    (membershipBex #10 (membershipBex #11 (membershipBex #12 (membershipBex #13 (membershipBex
      #14 (membershipBex #15 (membershipBex #16 (membershipBex #17 (boundedNumeralGraph 0 #12 ⋏
        boundedValueGraph #11 #16 #12 ⋏
        boundedTaggedKPairGraph 0 #10 #12 ⋏
        boundedInternalSetFixedContextGraph 3 #9 #15 ⋏
        boundedInternalSetTermShiftContainerWitness.subst ![#8, #11, #18] ⋏
        boundedInternalSetTermShiftContainerWitness.subst ![#7, #8, #18] ⋏
        boundedInternalSetTermShiftContainerWitness.subst ![#6, #7, #18] ⋏
        (boundedInternalSetFiniteTermMapWitness 2).subst ![#5, #10, #6, #18] ⋏
        (boundedInternalSetTemplateInstantiationWitness
          (boundedDomainMemGraph (#0 : Semiterm ℒₛₑₜ Empty 2) #1)).subst ![#4, #14, #9, #5, #18] ⋏
        (boundedInternalSetBodyLiftWitness 2).subst ![#3, #14, #15, #17, #18] ⋏
        boundedInternalSetAndGraph #2 #4 #3 ⋏
        boundedInternalSetMembershipBexWitness.subst ![#1, #10, #2, #18] ⋏
        boundedInternalSetMembershipBexWitness.subst ![#0, #10, #1, #18] ⋏
        boundedInternalSetMembershipBexWitness.subst ![#13, #11, #0, #18])))))))))))))

theorem boundedInternalGodelDomainEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelDomainEnumerationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12 (.bex #13 (.bex #14
    (.bex #15 (.bex #16 (.bex #17 ((.and (boundedNumeralGraph_membershipBounded _ _) (.and
      (boundedValueGraph_membershipBounded _ _ _) (.and
        (boundedTaggedKPairGraph_membershipBounded _ _ _) (.and
          (boundedInternalSetFixedContextGraph_membershipBounded _ _ _) (.and
            (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _) (.and
              (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _) (.and
                (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _) (.and
                  ((boundedInternalSetFiniteTermMapWitness_membershipBounded 2).subst _) (.and
                    ((boundedInternalSetTemplateInstantiationWitness_membershipBounded _).subst
                      _) (.and ((boundedInternalSetBodyLiftWitness_membershipBounded 2).subst _)
                        (.and (boundedInternalSetAndGraph_membershipBounded _ _ _) (.and
                          (boundedInternalSetMembershipBexWitness_membershipBounded.subst _)
                            (.and (boundedInternalSetMembershipBexWitness_membershipBounded.subst
                              _) (boundedInternalSetMembershipBexWitness_membershipBounded.subst
                                _)))))))))))))))))))))))))))

@[simp] theorem eval_boundedInternalGodelDomainEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelDomainEnumerationWitness ↔
      ∃ i ∈ e 5, ∃ a ∈ e 5, ∃ z ∈ e 5, ∃ N ∈ e 5,
        ∃ v1 ∈ e 5, ∃ v2 ∈ e 5, ∃ R ∈ e 5, ∃ b ∈ e 5,
          ∃ g ∈ e 5, ∃ L ∈ e 5, ∃ A ∈ e 5, ∃ Q2 ∈ e 5, ∃ Q1 ∈ e 5,
            i = (0 : V) ∧ a = (e 3) ‘ i ∧ z = internalSetBvar i ∧
            N = internalSetNativeContext 3 (e 2) ∧
            (V ⊧/![v1, a, e 5] boundedInternalSetTermShiftContainerWitness) ∧
            (V ⊧/![v2, v1, e 5] boundedInternalSetTermShiftContainerWitness) ∧
            (V ⊧/![R, v2, e 5] boundedInternalSetTermShiftContainerWitness) ∧
            (V ⊧/![b, z, R, e 5] (boundedInternalSetFiniteTermMapWitness 2)) ∧
            (V ⊧/![g, e 1, N, b, e 5] (boundedInternalSetTemplateInstantiationWitness
              (boundedDomainMemGraph (#0 : Semiterm ℒₛₑₜ Empty 2) #1))) ∧
            (V ⊧/![L, e 1, e 2, e 4, e 5] (boundedInternalSetBodyLiftWitness 2)) ∧
            A = internalSetAnd g L ∧
            (V ⊧/![Q2, z, A, e 5] boundedInternalSetMembershipBexWitness) ∧
            (V ⊧/![Q1, z, Q2, e 5] boundedInternalSetMembershipBexWitness) ∧
            (V ⊧/![e 0, a, Q1, e 5] boundedInternalSetMembershipBexWitness) := by
  have hS1 (ρ : Fin 19 → V) :
      V ⊧/ρ (boundedInternalSetTermShiftContainerWitness.subst ![#8, #11, #18]) ↔
        V ⊧/![ρ 8, ρ 11, ρ 18] boundedInternalSetTermShiftContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#8, #11, #18] : Fin 3 → Semiterm ℒₛₑₜ Empty 19) = ![ρ 8, ρ 11, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hS2 (ρ : Fin 19 → V) :
      V ⊧/ρ (boundedInternalSetTermShiftContainerWitness.subst ![#7, #8, #18]) ↔
        V ⊧/![ρ 7, ρ 8, ρ 18] boundedInternalSetTermShiftContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#7, #8, #18] : Fin 3 → Semiterm ℒₛₑₜ Empty 19) = ![ρ 7, ρ 8, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hS3 (ρ : Fin 19 → V) :
      V ⊧/ρ (boundedInternalSetTermShiftContainerWitness.subst ![#6, #7, #18]) ↔
        V ⊧/![ρ 6, ρ 7, ρ 18] boundedInternalSetTermShiftContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#6, #7, #18] : Fin 3 → Semiterm ℒₛₑₜ Empty 19) = ![ρ 6, ρ 7, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hB (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetFiniteTermMapWitness 2).subst ![#5, #10, #6, #18]) ↔
        V ⊧/![ρ 5, ρ 10, ρ 6, ρ 18] (boundedInternalSetFiniteTermMapWitness 2) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#5, #10, #6, #18] : Fin 4 → Semiterm ℒₛₑₜ Empty 19) = ![ρ 5, ρ 10, ρ 6, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hT (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetTemplateInstantiationWitness
        (boundedDomainMemGraph (#0 : Semiterm ℒₛₑₜ Empty 2) #1)).subst ![#4, #14, #9, #5, #18]) ↔
        V ⊧/![ρ 4, ρ 14, ρ 9, ρ 5, ρ 18] (boundedInternalSetTemplateInstantiationWitness
        (boundedDomainMemGraph (#0 : Semiterm ℒₛₑₜ Empty 2) #1)) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#4, #14, #9, #5, #18] : Fin 5 → Semiterm ℒₛₑₜ Empty 19) =
        ![ρ 4, ρ 14, ρ 9, ρ 5, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hLift (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetBodyLiftWitness 2).subst ![#3, #14, #15, #17, #18]) ↔
        V ⊧/![ρ 3, ρ 14, ρ 15, ρ 17, ρ 18] (boundedInternalSetBodyLiftWitness 2) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#3, #14, #15, #17, #18] : Fin 5 → Semiterm ℒₛₑₜ Empty 19) =
        ![ρ 3, ρ 14, ρ 15, ρ 17, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hQ2 (ρ : Fin 19 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#1, #10, #2, #18]) ↔
        V ⊧/![ρ 1, ρ 10, ρ 2, ρ 18] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#1, #10, #2, #18] : Fin 4 → Semiterm ℒₛₑₜ Empty 19) = ![ρ 1, ρ 10, ρ 2, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hQ1 (ρ : Fin 19 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#0, #10, #1, #18]) ↔
        V ⊧/![ρ 0, ρ 10, ρ 1, ρ 18] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#0, #10, #1, #18] : Fin 4 → Semiterm ℒₛₑₜ Empty 19) = ![ρ 0, ρ 10, ρ 1, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hO (ρ : Fin 19 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#13, #11, #0, #18]) ↔
        V ⊧/![ρ 13, ρ 11, ρ 0, ρ 18] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#13, #11, #0, #18] : Fin 4 → Semiterm ℒₛₑₜ Empty 19) = ![ρ 13, ρ 11, ρ 0, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalGodelDomainEnumerationWitness, eval_membershipBex,
    Semiterm.val_bvar, Matrix.cons_val, cast_zero_def,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedNumeralGraph_iff, eval_boundedValueGraph_iff,
    eval_boundedTaggedKPairGraph_iff, internalSetBvar,
    eval_boundedInternalSetFixedContextGraph_iff, eval_boundedInternalSetAndGraph_iff,
    hS1, hS2, hS3, hB, hT, hLift, hQ2, hQ1, hO]

attribute [local irreducible] boundedInternalGodelDomainEnumerationWitness

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem lifted_tuple2_environment (b z R C : V) :
    internalSetFiniteTermMapEnvironment b ![z, R] C = ![b, z, R, C] := by
  funext i
  fin_cases i <;> rfl

theorem boundedInternalGodelDomainEnumerationWitness_mono_support
    {y X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalGodelDomainEnumerationWitness) :
    V ⊧/![y, X, n, t, p, D] boundedInternalGodelDomainEnumerationWitness := by
  have hData := (eval_boundedInternalGodelDomainEnumerationWitness_iff _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨i, hi, a, ha, z, hz, N, hN, v1, hv1, v2, hv2, R, hR, b, hb, g, hg, L, hL, A, hA, Q2,
    hQ2, Q1, hQ1,
      h0, hv, hzEq, hNEq, hS1, hS2, hS3, hB, hT, hLift, hAEq, h2, h1, hO⟩ :=
    hData
  have hB' : V ⊧/![b, z, R, D] (boundedInternalSetFiniteTermMapWitness 2) := by
    have hBC : V ⊧/(internalSetFiniteTermMapEnvironment b ![z, R] C)
        (boundedInternalSetFiniteTermMapWitness 2) := by
      rw [lifted_tuple2_environment]
      exact hB
    have hBD := boundedInternalSetFiniteTermMapWitness_mono_support hCD hBC
    simpa only [lifted_tuple2_environment] using hBD
  apply (eval_boundedInternalGodelDomainEnumerationWitness_iff ![y, X, n, t, p, D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨i, hCD _ hi, a, hCD _ ha, z, hCD _ hz, N, hCD _ hN, v1, hCD _ hv1, v2, hCD _ hv2,
      R, hCD _ hR, b, hCD _ hb, g, hCD _ hg, L, hCD _ hL, A, hCD _ hA, Q2, hCD _ hQ2,
      Q1, hCD _ hQ1, h0, hv, hzEq, hNEq,
      boundedInternalSetTermShiftContainerWitness_mono_support hCD hS1,
      boundedInternalSetTermShiftContainerWitness_mono_support hCD hS2,
      boundedInternalSetTermShiftContainerWitness_mono_support hCD hS3, hB',
      boundedInternalSetTemplateInstantiationWitness_mono_support _ hCD hT,
      boundedInternalSetBodyLiftWitness_mono_support 2 hCD hLift, hAEq,
      boundedInternalSetMembershipBexWitness_mono_support hCD h2,
      boundedInternalSetMembershipBexWitness_mono_support hCD h1,
      boundedInternalSetMembershipBexWitness_mono_support hCD hO⟩

theorem boundedInternalGodelDomainEnumerationWitness_sound {y X n t p C : V}
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalGodelDomainEnumerationWitness) :
    y = internalGodelDomainEnumeration X n t p := by
  have hData := (eval_boundedInternalGodelDomainEnumerationWitness_iff _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨i, _hi, a, _ha, z, _hz, N, _hN, v1, _hv1, v2, _hv2, R, _hR, b, _hb, g, _hg, L, _hL, A,
    _hA,
      Q2, _hQ2, Q1, _hQ1, rfl, rfl, rfl, rfl, hS1, hS2, hS3, hB, hT, hLift, rfl, h2, h1, hO⟩ :=
    hData
  have hv1 := boundedInternalSetTermShiftContainerWitness_sound hS1
  have hv2 := boundedInternalSetTermShiftContainerWitness_sound hS2
  have hR := boundedInternalSetTermShiftContainerWitness_sound hS3
  have hData := boundedInternalSetTemplateInstantiationWitness_sound hT
  have hbQuote : b = quoteInternalAssignment
      (internalSetTerms X (internalSetNativeContext 3 n))
      ![internalSetBvar (0 : V), R] := by
    have hEq := boundedInternalSetFiniteTermMapWitness_eq_quoteInternalAssignment_of_mem_function
      (internalSetTerms X (internalSetNativeContext 3 n)) hData.2.2.1 hB
    exact hEq.trans (congrArg (quoteInternalAssignment _) (by funext j; fin_cases j <;> rfl))
  have hg : g = internalGodelDomainEnumerationTest X (internalSetNativeContext 3 n)
      (internalSetBvar (0 : V)) R := by
    rw [hbQuote] at hT
    exact boundedInternalSetTemplateInstantiationWitness_sound_of_quote hT
  have hL := (boundedInternalSetBodyLiftWitness_sound 2 hLift).2.2.2
  have hQ2 := boundedInternalSetMembershipBexWitness_sound h2
  have hQ1 := boundedInternalSetMembershipBexWitness_sound h1
  have hy := boundedInternalSetMembershipBexWitness_sound hO
  simpa only [internalGodelDomainEnumeration, internalSetNativeTermLift, hg, hL, hQ2, hQ1,
    hv1, hv2, hR] using hy

theorem boundedInternalGodelDomainEnumerationWitness_output_bounded {y X n t p C : V}
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalGodelDomainEnumerationWitness)
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) : IsInternalBoundedFormula X n y := by
  rw [boundedInternalGodelDomainEnumerationWitness_sound h]
  exact internalGodelDomainEnumeration_bounded ht hp


private theorem lifted_finite_hf {k : ℕ} (v : Fin k → V)
    (hv : ∀ i, v i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet v Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite v Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact hv i)

/-- Fixed-template packaging is independent of the particular enumerator.
The finite tuple is the actual unchanged quotation, not a chosen code. -/
private theorem lifted_template_hf_certificate {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) {X n : V} {w : Fin k → V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hw : ∀ i, IsInternalSetTerm X n (w i)) :
    quoteInternalAssignment (internalSetTerms X n) w ∈ cumulativeHierarchy (ω : V) ∧
      internalSetBoundedInstantiateFormula X n φ w ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetBoundedInstantiateFormula X n φ w, X, n,
          quoteInternalAssignment (internalSetTerms X n) w, C]
          (boundedInternalSetTemplateInstantiationWitness φ) := by
  have hEntries : ∀ i, w i ∈ internalSetTerms X n := fun i ↦ mem_internalSetTerms.mpr (hw i)
  have hbTyped := (quoteInternalAssignment_valid w hEntries).2
  have hbHF := quoteInternalAssignment_mem_cumulativeHierarchy_omega_of_entries
    (internalSetTerms X n) hEntries
    (fun i ↦ (hw i).mem_cumulativeHierarchy_omega_of_free_codes (lifted_names_hf hX))
  obtain ⟨C, hC, h⟩ := exists_hf_boundedInternalSetTemplateInstantiationWitness φ hX hn hbTyped
  exact ⟨hbHF, internalSetBoundedTemplateInstance_mem_cumulativeHierarchy_omega φ hX hn hbTyped,
    C, hC, h⟩

/-- HF completeness uses the exact fixed domain predicate, actual
native shifts and actual prefix substitution. The native source body
can contain unrestricted quantifiers. -/
theorem exists_hf_boundedInternalGodelDomainEnumerationWitness
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelDomainEnumeration X n t p, X, n, t, p, C]
        boundedInternalGodelDomainEnumerationWitness := by
  let a := t ‘ (0 : V)
  let z := internalSetBvar (0 : V)
  let N := internalSetNativeContext 3 n
  let v1 := internalSetTermShift a
  let v2 := internalSetTermShift v1
  let R := internalSetNativeTermLift 3 a
  let b := quoteInternalAssignment (internalSetTerms X N) ![z, R]
  let g := internalGodelDomainEnumerationTest X N z R
  let L := internalSetBoundedBodyLift 2 X n p
  let A := internalSetAnd g L
  let Q2 := internalSetMembershipBex z A
  let Q1 := internalSetMembershipBex z Q2
  have hTerm := lifted_unary_term ht
  have hNω : N ∈ (ω : V) := internalSetNativeContext_mem_omega hTerm.1 3
  have hzTerm : IsInternalSetTerm X N z :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨hNω, internalSetNativeContext_prefixIndex hTerm.1 (0 : Fin 3)⟩
  have hRTerm : IsInternalSetTerm X N R := hTerm.nativeLift 3
  have hEntries : ∀ i : Fin 2, (![z, R] : Fin 2 → V) i ∈ internalSetTerms X N := by
    simp only [Fin.forall_fin_succ]
    exact ⟨mem_internalSetTerms.mpr hzTerm, mem_internalSetTerms.mpr hRTerm,
      fun i ↦ Fin.elim0 i⟩
  obtain ⟨hb, hg, CT, hCT, hT⟩ := lifted_template_hf_certificate
    (boundedDomainMemGraph (#0 : Semiterm ℒₛₑₜ Empty 2) #1) hX hNω
    (w := ![z, R]) (Fin.cases hzTerm (Fin.cases hRTerm (fun i ↦ Fin.elim0 i)))
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have ha : a ∈ cumulativeHierarchy (ω : V) :=
    hTerm.mem_cumulativeHierarchy_omega_of_free_codes (lifted_names_hf hX)
  have hz : z ∈ cumulativeHierarchy (ω : V) :=
    internalSetBvar_mem_cumulativeHierarchy_omega h0
  have hN : N ∈ cumulativeHierarchy (ω : V) := mem_cumulativeHierarchy_omega_of_mem_omega hNω
  have hv1 : v1 ∈ cumulativeHierarchy (ω : V) :=
    internalSetTermShift_mem_cumulativeHierarchy_omega ha
  have hv2 : v2 ∈ cumulativeHierarchy (ω : V) :=
    internalSetTermShift_mem_cumulativeHierarchy_omega hv1
  have hR : R ∈ cumulativeHierarchy (ω : V) :=
    internalSetTermShift_mem_cumulativeHierarchy_omega hv2
  have hL : L ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega 2 hX hTerm.1 hp
  have hA : A ∈ cumulativeHierarchy (ω : V) := internalSetAnd_mem_cumulativeHierarchy_omega hg hL
  have hQ2 : Q2 ∈ cumulativeHierarchy (ω : V) :=
    internalSetMembershipBex_mem_cumulativeHierarchy_omega hz hA
  have hQ1 : Q1 ∈ cumulativeHierarchy (ω : V) :=
    internalSetMembershipBex_mem_cumulativeHierarchy_omega hz hQ2
  obtain ⟨CS1, hCS1, hS1⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness ha
  obtain ⟨CS2, hCS2, hS2⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hv1
  obtain ⟨CS3, hCS3, hS3⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hv2
  obtain ⟨CL, hCL, hLift⟩ := exists_hf_boundedInternalSetBodyLiftWitness 2 hX hTerm.1 hp
  obtain ⟨C2, hC2, h2⟩ := exists_hf_boundedInternalSetMembershipBexWitness hz hA
  obtain ⟨C1, hC1, h1⟩ := exists_hf_boundedInternalSetMembershipBexWitness hz hQ2
  obtain ⟨CO, hCO, hO⟩ := exists_hf_boundedInternalSetMembershipBexWitness ha hQ1
  let supports : Fin 8 → V := ![CS1, CS2, CS3, CT, CL, C2, C1, CO]
  have hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hCS1, hCS2, hCS3, hCT, hCL, hC2, hC1, hCO, fun i ↦ Fin.elim0 i⟩
  let values : Fin 13 → V := ![0, a, z, N, v1, v2, R, b, g, L, A, Q2, Q1]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨h0, ha, hz, hN, hv1, hv2, hR, hb, hg, hL, hA, hQ2, hQ1, fun i ↦ Fin.elim0 i⟩
  let S := quoteInternalFiniteSet values Finset.univ
  let U := quoteInternalFiniteSet supports Finset.univ
  let C := (⋃ˢ U) ∪ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.sUnion_mem_cumulativeHierarchy (lifted_finite_hf supports hSupports))
      (lifted_finite_hf values hValues)
  have hSub (i : Fin 8) : supports i ⊆ C := fun x hx ↦
    mem_union_iff.mpr (.inl (mem_sUnion_iff.mpr
      ⟨supports i, mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩, hx⟩))
  have hMem (i : Fin 13) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hB : V ⊧/![b, z, R, C] (boundedInternalSetFiniteTermMapWitness 2) := by
    have hbEq : b = internalSetFiniteTupleMap ![z, R] :=
      (internalSetFiniteTupleMap_eq_quoteInternalAssignment _ _ hEntries).symm
    rw [hbEq]
    rw [← lifted_tuple2_environment (internalSetFiniteTupleMap ![z, R]) z R C]
    exact boundedInternalSetFiniteTermMapWitness_complete ![z, R] C
  refine ⟨C, hC, ?_⟩
  apply (eval_boundedInternalGodelDomainEnumerationWitness_iff
    ![internalGodelDomainEnumeration X n t p, X, n, t, p, C]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨0, hMem 0, a, hMem 1, z, hMem 2, N, hMem 3, v1, hMem 4, v2, hMem 5, R, hMem 6, b, hMem 7,
      g, hMem 8, L, hMem 9, A, hMem 10, Q2, hMem 11, Q1, hMem 12, rfl, rfl, rfl, rfl,
      boundedInternalSetTermShiftContainerWitness_mono_support (hSub 0) hS1,
      boundedInternalSetTermShiftContainerWitness_mono_support (hSub 1) hS2,
      boundedInternalSetTermShiftContainerWitness_mono_support (hSub 2) hS3, hB,
      boundedInternalSetTemplateInstantiationWitness_mono_support _ (hSub 3) hT,
      boundedInternalSetBodyLiftWitness_mono_support 2 (hSub 4) hLift, rfl,
      boundedInternalSetMembershipBexWitness_mono_support (hSub 5) h2,
      boundedInternalSetMembershipBexWitness_mono_support (hSub 6) h1,
      boundedInternalSetMembershipBexWitness_mono_support (hSub 7) hO⟩

/-- The finite production support bounds the two immediate inputs to
the final constructor, so completeness also gives actual HF output. -/
theorem internalGodelDomainEnumeration_mem_cumulativeHierarchy_omega
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    internalGodelDomainEnumeration X n t p ∈ cumulativeHierarchy (ω : V) := by
  obtain ⟨C, hC, h⟩ := exists_hf_boundedInternalGodelDomainEnumerationWitness hX ht hp
  have hData := (eval_boundedInternalGodelDomainEnumerationWitness_iff _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨i, _hi, a, ha, z, _hz, N, _hN, v1, _hv1, v2, _hv2, R, _hR, b, _hb, g, _hg, L, _hL, A, _hA,
      Q2, _hQ2, Q1, hQ1, _h0, _hv, _hzEq, _hNEq, _hS1, _hS2, _hS3, _hB, _hT, _hLift, _hAeq,
      _h2, _h1, hO⟩ := hData
  have hy : internalGodelDomainEnumeration X n t p = internalSetMembershipBex a Q1 :=
    boundedInternalSetMembershipBexWitness_sound hO
  rw [hy]
  have hTrans := cumulativeHierarchy_isTransitive (V := V) IsOrdinal.ω
  exact internalSetMembershipBex_mem_cumulativeHierarchy_omega
    (hTrans.transitive C hC a ha) (hTrans.transitive C hC Q1 hQ1)

theorem internalGodelDomainEnumeration_eq_iff_hf_bounded_certificate
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalSetFormula X (succ n) p) (y : V) :
    y = internalGodelDomainEnumeration X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, t, p, C] boundedInternalGodelDomainEnumerationWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelDomainEnumerationWitness hX ht hp
  · rintro ⟨C, _hC, h⟩
    exact boundedInternalGodelDomainEnumerationWitness_sound h

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetPairEnumerationCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Fixed external iteration of the unchanged raw term shift. The
intermediate outputs and local shift supports lie in the common outer
container; no native formula tree is recursively decoded externally. -/
def boundedInternalSetNativeTermLiftWitness : ℕ → Semisentence ℒₛₑₜ 3
  | 0 => .rel Language.Eq.eq ![#0, #1]
  | k+1 => membershipBex #2
      ((boundedInternalSetNativeTermLiftWitness k).subst ![#0, #2, #3] ⋏
        boundedInternalSetTermShiftContainerWitness.subst ![#1, #0, #3])

theorem boundedInternalSetNativeTermLiftWitness_membershipBounded (k : ℕ) :
    IsMembershipBounded (boundedInternalSetNativeTermLiftWitness k) := by
  induction k with
  | zero => exact .rel _ _
  | succ k ih => exact .bex #2 (.and (ih.subst _)
      (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] in
theorem eval_boundedInternalSetNativeTermLiftWitness_succ_iff (k : ℕ) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetNativeTermLiftWitness (k+1)) ↔
      ∃ u ∈ e 2, (V ⊧/![u, e 1, e 2] (boundedInternalSetNativeTermLiftWitness k)) ∧
        (V ⊧/![e 0, u, e 2] boundedInternalSetTermShiftContainerWitness) := by
  have hInner (ρ : Fin 4 → V) :
      V ⊧/ρ ((boundedInternalSetNativeTermLiftWitness k).subst ![#0, #2, #3]) ↔
        V ⊧/![ρ 0, ρ 2, ρ 3] (boundedInternalSetNativeTermLiftWitness k) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘ (![#0, #2, #3] : Fin 3 → Semiterm ℒₛₑₜ Empty 4) =
        ![ρ 0, ρ 2, ρ 3] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hShift (ρ : Fin 4 → V) :
      V ⊧/ρ (boundedInternalSetTermShiftContainerWitness.subst ![#1, #0, #3]) ↔
        V ⊧/![ρ 1, ρ 0, ρ 3] boundedInternalSetTermShiftContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘ (![#1, #0, #3] : Fin 3 → Semiterm ℒₛₑₜ Empty 4) =
        ![ρ 1, ρ 0, ρ 3] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetNativeTermLiftWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, hInner, hShift,
    Semiterm.val_bvar, Matrix.cons_val]

theorem boundedInternalSetNativeTermLiftWitness_sound (k : ℕ) {y t C : V}
    (h : V ⊧/![y, t, C] (boundedInternalSetNativeTermLiftWitness k)) :
    y = internalSetNativeTermLift k t := by
  induction k generalizing y C with
  | zero =>
    change y = t at h
    exact h
  | succ k ih =>
    obtain ⟨u, _, hU, hS⟩ := (eval_boundedInternalSetNativeTermLiftWitness_succ_iff k _).mp h
    have hu := ih hU
    simpa only [Matrix.cons_val, internalSetNativeTermLift,
      hu] using boundedInternalSetTermShiftContainerWitness_sound hS

omit [Nonempty V] in
theorem boundedInternalSetNativeTermLiftWitness_mono_support (k : ℕ) {y t C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y, t, C] (boundedInternalSetNativeTermLiftWitness k)) :
    V ⊧/![y, t, D] (boundedInternalSetNativeTermLiftWitness k) := by
  induction k generalizing y C D with
  | zero =>
    change y = t at h ⊢
    exact h
  | succ k ih =>
    obtain ⟨u, hu, hU, hS⟩ := (eval_boundedInternalSetNativeTermLiftWitness_succ_iff k _).mp h
    exact (eval_boundedInternalSetNativeTermLiftWitness_succ_iff k _).mpr
      ⟨u, hCD _ hu, ih hCD hU, boundedInternalSetTermShiftContainerWitness_mono_support hCD hS⟩


/-- Full source grammar is preserved by a membership existential in
every native context. Bounded source grammar is a separate property. -/
theorem internalSetRowMembershipBex_formula {X n s p : V}
    (hs : IsInternalSetTerm X n s) (hp : IsInternalSetFormula X (succ n) p) :
    IsInternalSetFormula X n (internalSetMembershipBex s p) := by
  have h0 : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
    apply isInternalSetTerm_bvar_iff.mpr
    exact ⟨ω_succ_closed hs.1, by
      simpa only [internalSetNativeContext, Fin.val_zero, cast_zero_def] using
        internalSetNativeContext_prefixIndex hs.1 (0 : Fin 1)⟩
  exact isInternalSetFormula_exs_iff.mpr ⟨hs.1,
    isInternalSetFormula_and_iff.mpr
      ⟨isInternalSetFormula_rel_iff.mpr ⟨ω_succ_closed hs.1, by simp, h0, hs.shift⟩, hp⟩⟩

private theorem pair_finite_hf {m : ℕ} (a : Fin m → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

/-- One finite amalgamation handles actual syntax values and arbitrary
finite families of local supports. The result need not be transitive. -/
theorem exists_hf_pairEnumerationContainer {m l : ℕ} (a : Fin m → V) (W : Fin l → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V))
    (hW : ∀ i, W i ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), (∀ i, a i ∈ C) ∧ ∀ i, W i ⊆ C := by
  let A := quoteInternalFiniteSet a Finset.univ
  let S := quoteInternalFiniteSet W Finset.univ
  let C := A ∪ ⋃ˢ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy (pair_finite_hf a ha)
      (isLimitOrdinal_omega.sUnion_mem_cumulativeHierarchy (pair_finite_hf W hW))
  refine ⟨C, hC, ?_, ?_⟩
  · intro i
    exact mem_union_iff.mpr (.inl (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  · intro i x hx
    exact mem_union_iff.mpr (.inr (mem_sUnion_iff.mpr
      ⟨W i, mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩, hx⟩))

theorem internalSetNativeTermLift_mem_cumulativeHierarchy_omega (k : ℕ) {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetNativeTermLift k t ∈ cumulativeHierarchy (ω : V) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact internalSetTermShift_mem_cumulativeHierarchy_omega ih

theorem exists_hf_boundedInternalSetNativeTermLiftWitness (k : ℕ) {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetNativeTermLift k t, t, C] (boundedInternalSetNativeTermLiftWitness k) := by
  induction k with
  | zero =>
    exact ⟨∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy, by change t = t; rfl⟩
  | succ k ih =>
    obtain ⟨A, hA, hPrev⟩ := ih
    have hu := internalSetNativeTermLift_mem_cumulativeHierarchy_omega k ht
    obtain ⟨B, hB, hShift⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hu
    obtain ⟨C, hC, hMem, hSub⟩ := exists_hf_pairEnumerationContainer
      ![internalSetNativeTermLift k t] ![A, B]
      (by simpa only [Fin.forall_fin_succ, Matrix.cons_val] using ⟨hu, fun i ↦ Fin.elim0 i⟩)
      (by simpa only [Fin.forall_fin_succ, Matrix.cons_val] using ⟨hA, hB, fun i ↦ Fin.elim0 i⟩)
    exact ⟨C, hC, (eval_boundedInternalSetNativeTermLiftWitness_succ_iff k _).mpr
      ⟨_, hMem 0, boundedInternalSetNativeTermLiftWitness_mono_support k (hSub 0) hPrev,
        boundedInternalSetTermShiftContainerWitness_mono_support (hSub 1) hShift⟩⟩

/-- Exact production of the old fixed pair-equality template. The
literal three-entry map is checked first; accepted target typing then
identifies it with the unchanged carrier-filtered quotation. -/
def boundedInternalSetRelationalPairTestWitness : Semisentence ℒₛₑₜ 7 :=
  membershipBex #6
    ((boundedInternalSetFiniteTermMapWitness 3).subst ![#0, #4, #5, #6, #7] ⋏
      (boundedInternalSetTemplateInstantiationWitness
        (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2)).subst ![#1, #2, #3, #0, #7])

theorem boundedInternalSetRelationalPairTestWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetRelationalPairTestWitness :=
  .bex #6 (.and ((boundedInternalSetFiniteTermMapWitness_membershipBounded 3).subst _)
    ((boundedInternalSetTemplateInstantiationWitness_membershipBounded _).subst _))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetRelationalPairTestWitness_iff (e : Fin 7 → V) :
    V ⊧/e boundedInternalSetRelationalPairTestWitness ↔
      ∃ b ∈ e 6,
        (V ⊧/![b, e 3, e 4, e 5, e 6] (boundedInternalSetFiniteTermMapWitness 3)) ∧
        (V ⊧/![e 0, e 1, e 2, b, e 6]
          (boundedInternalSetTemplateInstantiationWitness
            (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2))) := by
  have hFinite (ρ : Fin 8 → V) :
      V ⊧/ρ ((boundedInternalSetFiniteTermMapWitness 3).subst ![#0, #4, #5, #6, #7]) ↔
        V ⊧/![ρ 0, ρ 4, ρ 5, ρ 6, ρ 7] (boundedInternalSetFiniteTermMapWitness 3) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#0, #4, #5, #6, #7] : Fin 5 → Semiterm ℒₛₑₜ Empty 8) =
        ![ρ 0, ρ 4, ρ 5, ρ 6, ρ 7] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hTemplate (ρ : Fin 8 → V) :
      V ⊧/ρ ((boundedInternalSetTemplateInstantiationWitness
        (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2)).subst ![#1, #2, #3, #0, #7]) ↔
        V ⊧/![ρ 1, ρ 2, ρ 3, ρ 0, ρ 7] (boundedInternalSetTemplateInstantiationWitness
          (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2)) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#1, #2, #3, #0, #7] : Fin 5 → Semiterm ℒₛₑₜ Empty 8) =
        ![ρ 1, ρ 2, ρ 3, ρ 0, ρ 7] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetRelationalPairTestWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, hFinite, hTemplate,
    Semiterm.val_bvar, Matrix.cons_val]

theorem boundedInternalSetRelationalPairTestWitness_sound {y X n z x u C : V}
    (h : V ⊧/![y, X, n, z, x, u, C] boundedInternalSetRelationalPairTestWitness) :
    y = internalSetRelationalPairTest X n z x u := by
  obtain ⟨b, _, hFinite, hTemplate⟩ := (eval_boundedInternalSetRelationalPairTestWitness_iff _).mp h
  have hb := (boundedInternalSetTemplateInstantiationWitness_sound hTemplate).2.2.1
  have hQuote : b = quoteInternalAssignment (internalSetTerms X n) ![z, x, u] := by
    have hEq := boundedInternalSetFiniteTermMapWitness_eq_quoteInternalAssignment_of_mem_function
      (internalSetTerms X n) hb hFinite
    dsimp only [Matrix.cons_val] at hEq
    exact hEq.trans (congrArg (quoteInternalAssignment _) (by funext i; fin_cases i <;> rfl))
  rw [hQuote] at hTemplate
  exact boundedInternalSetTemplateInstantiationWitness_sound_of_quote hTemplate

/-- The intrinsic finite-map checker depends only on its output and
actual entries, not on the unused support coordinate. Abstract
environments prevent inference through a concrete Fin.lastCases graph. -/
theorem boundedInternalSetPairFiniteMap_transfer {r : ℕ} {e f : Fin (r + 2) → V}
    (h0 : e 0 = f 0) (hEntries : ∀ i : Fin r, e i.castSucc.succ = f i.castSucc.succ)
    (h : V ⊧/e (boundedInternalSetFiniteTermMapWitness r)) :
    V ⊧/f (boundedInternalSetFiniteTermMapWitness r) := by
  have hTuple : (fun i : Fin r ↦ e i.castSucc.succ) =
      (fun i : Fin r ↦ f i.castSucc.succ) := funext hEntries
  exact (eval_boundedInternalSetFiniteTermMapWitness_iff f).mpr
    (h0.symm.trans (((eval_boundedInternalSetFiniteTermMapWitness_iff e).mp h).trans
      (congrArg (internalSetFiniteTupleMap (k := r) (V := V)) hTuple)))

theorem boundedInternalSetRelationalPairTestWitness_mono_support {y X n z x u C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, z, x, u, C] boundedInternalSetRelationalPairTestWitness) :
    V ⊧/![y, X, n, z, x, u, D] boundedInternalSetRelationalPairTestWitness := by
  obtain ⟨b, hb, hFinite, hTemplate⟩ :=
    (eval_boundedInternalSetRelationalPairTestWitness_iff ![y, X, n, z, x, u, C]).mp h
  have hFiniteD : V ⊧/![b, z, x, u, D] (boundedInternalSetFiniteTermMapWitness 3) :=
    boundedInternalSetPairFiniteMap_transfer (r := 3)
      (e := ![b, z, x, u, C]) (f := ![b, z, x, u, D]) rfl
      (by intro i; fin_cases i <;> rfl) hFinite
  have hTemplateD := boundedInternalSetTemplateInstantiationWitness_mono_support
    (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2)
    (y := y) (X := X) (n := n) (b := b) (W := C) (D := D) hCD hTemplate
  exact (eval_boundedInternalSetRelationalPairTestWitness_iff ![y, X, n, z, x, u, D]).mpr
    ⟨b, hCD _ hb, hFiniteD, hTemplateD⟩

private theorem pair_names_hf {X : V} (hX : X ∈ cumulativeHierarchy (ω : V)) :
    X ⊆ cumulativeHierarchy (ω : V) :=
  fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx

theorem internalSetRelationalPairTest_mem_cumulativeHierarchy_omega {X n z x u : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hz : IsInternalSetTerm X n z)
    (hx : IsInternalSetTerm X n x) (hu : IsInternalSetTerm X n u) :
    internalSetRelationalPairTest X n z x u ∈ cumulativeHierarchy (ω : V) :=
  (internalSetRelationalPairTest_bounded hz hx
    hu).formula.mem_cumulativeHierarchy_omega_of_free_codes
    (pair_names_hf hX)

theorem internalSetRelationalPairTest_complete {X n z x u : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hz : IsInternalSetTerm X n z)
    (hx : IsInternalSetTerm X n x) (hu : IsInternalSetTerm X n u) :
    internalSetRelationalPairTest X n z x u ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetRelationalPairTest X n z x u, X, n, z, x, u, C]
          boundedInternalSetRelationalPairTestWitness := by
  let tuple : Fin 3 → V := ![z, x, u]
  have hTerms : ∀ i, tuple i ∈ internalSetTerms X n := by
    simp only [tuple, Fin.forall_fin_succ, Matrix.cons_val]
    exact ⟨mem_internalSetTerms.mpr hz, mem_internalSetTerms.mpr hx, mem_internalSetTerms.mpr hu,
      fun i ↦ Fin.elim0 i⟩
  let b := quoteInternalAssignment (internalSetTerms X n) tuple
  have hb := (quoteInternalAssignment_valid tuple hTerms).2
  have hbHF : b ∈ cumulativeHierarchy (ω : V) :=
    quoteInternalAssignment_mem_cumulativeHierarchy_omega_of_entries _ hTerms (by
      simp only [tuple, Fin.forall_fin_succ, Matrix.cons_val]
      exact ⟨hz.mem_cumulativeHierarchy_omega_of_free_codes (pair_names_hf hX),
        hx.mem_cumulativeHierarchy_omega_of_free_codes (pair_names_hf hX),
        hu.mem_cumulativeHierarchy_omega_of_free_codes (pair_names_hf hX), fun i ↦ Fin.elim0 i⟩)
  obtain ⟨A, hA, hFinite⟩ := exists_hf_boundedInternalSetFiniteTermMapWitness_quote _ hTerms
  obtain ⟨B, hB, hTemplate⟩ := exists_hf_boundedInternalSetTemplateInstantiationWitness
    (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2) hX hz.1 hb
  obtain ⟨C, hC, hMem, hSub⟩ := exists_hf_pairEnumerationContainer ![b] ![A, B]
    (by simpa only [Fin.forall_fin_succ, Matrix.cons_val] using ⟨hbHF, fun i ↦ Fin.elim0 i⟩)
    (by simpa only [Fin.forall_fin_succ, Matrix.cons_val] using ⟨hA, hB, fun i ↦ Fin.elim0 i⟩)
  refine ⟨internalSetRelationalPairTest_mem_cumulativeHierarchy_omega hX hz hx hu,
    C, hC, (eval_boundedInternalSetRelationalPairTestWitness_iff _).mpr ⟨b, hMem 0, ?_, ?_⟩⟩
  · exact boundedInternalSetPairFiniteMap_transfer (r := 3)
      (e := internalSetFiniteTermMapEnvironment b tuple A) (f := ![b, z, x, u, C]) rfl
      (by intro i; fin_cases i <;> rfl) hFinite
  · exact boundedInternalSetTemplateInstantiationWitness_mono_support
      (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2) (hSub 1) hTemplate

def boundedInternalSetPairComponentsEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
    (membershipBex #10 (membershipBex #11 (membershipBex #12 (membershipBex #13 (membershipBex
      #14 (membershipBex #15 (membershipBex #16 (membershipBex #17
        ((boundedInternalSetFixedContextGraph 4 #12 #15 ⋏ (boundedNumeralGraph 0 #11 ⋏
          (boundedNumeralGraph 2 #10 ⋏ (boundedTaggedKPairGraph 0 #9 #11 ⋏
            (boundedTaggedKPairGraph 0 #8 #10 ⋏ ((boundedInternalSetNativeTermLiftWitness
              2).subst ![#7, #16, #18] ⋏ ((boundedInternalSetNativeTermLiftWitness 4).subst ![#6,
                #16, #18] ⋏ (boundedInternalSetRelationalPairTestWitness.subst ![#5, #14, #12,
                  #6, #8, #9, #18] ⋏ ((boundedInternalSetPrefixSubstitutionWitness (![2,
                    0] : Fin 2 → Fin 4)).subst ![#4, #14, #15, #17,
                      #18] ⋏ (boundedInternalSetAndGraph #3 #5 #4 ⋏
                        (boundedInternalSetMembershipBexWitness.subst ![#2, #9, #3,
                          #18] ⋏ (boundedInternalSetMembershipBexWitness.subst ![#1, #7, #2,
                            #18] ⋏ (boundedInternalSetMembershipBexWitness.subst ![#0, #9, #1,
                              #18] ⋏ boundedInternalSetMembershipBexWitness.subst ![#13, #16, #0,
                                #18]))))))))))))))))))))))))))

theorem boundedInternalSetPairComponentsEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetPairComponentsEnumerationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12 (.bex #13 (.bex #14
    (.bex #15 (.bex #16 (.bex #17 ((.and (boundedInternalSetFixedContextGraph_membershipBounded _
      _ _) (.and (boundedNumeralGraph_membershipBounded _ _) (.and
        (boundedNumeralGraph_membershipBounded _ _) (.and
          (boundedTaggedKPairGraph_membershipBounded _ _ _) (.and
            (boundedTaggedKPairGraph_membershipBounded _ _ _) (.and
              ((boundedInternalSetNativeTermLiftWitness_membershipBounded 2).subst _) (.and
                ((boundedInternalSetNativeTermLiftWitness_membershipBounded 4).subst _) (.and
                  (boundedInternalSetRelationalPairTestWitness_membershipBounded.subst _) (.and
                    ((boundedInternalSetPrefixSubstitutionWitness_membershipBounded _).subst _)
                      (.and (boundedInternalSetAndGraph_membershipBounded _ _ _) (.and
                        (boundedInternalSetMembershipBexWitness_membershipBounded.subst _) (.and
                          (boundedInternalSetMembershipBexWitness_membershipBounded.subst _)
                            (.and (boundedInternalSetMembershipBexWitness_membershipBounded.subst
                              _) (boundedInternalSetMembershipBexWitness_membershipBounded.subst
                                _)))))))))))))))))))))))))))

def boundedInternalSetPairRowsEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
    ((boundedInsertGraph #4 #7 #7 ⋏ (boundedNumeralGraph 0 #3 ⋏ (boundedTaggedKPairGraph 0 #2 #3
      ⋏ ((boundedInternalSetPrefixSubstitutionWitness (![0, 1] : Fin 2 → Fin 3)).subst ![#1, #6,
        #7, #9, #10] ⋏ (boundedInternalSetPairComponentsEnumerationWitness.subst ![#0, #6, #4,
          #2, #1, #10] ⋏ boundedInternalSetMembershipBexWitness.subst ![#5, #8, #0, #10]))))))))))

theorem boundedInternalSetPairRowsEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetPairRowsEnumerationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 ((.and (boundedInsertGraph_membershipBounded _ _ _)
    (.and (boundedNumeralGraph_membershipBounded _ _) (.and
      (boundedTaggedKPairGraph_membershipBounded _ _ _) (.and
        ((boundedInternalSetPrefixSubstitutionWitness_membershipBounded _).subst _) (.and
          (boundedInternalSetPairComponentsEnumerationWitness_membershipBounded.subst _)
            (boundedInternalSetMembershipBexWitness_membershipBounded.subst _)))))))))))

theorem eval_boundedInternalSetPairComponentsEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetPairComponentsEnumerationWitness ↔
      ∃ N4 ∈ e 5, ∃ i0 ∈ e 5, ∃ i2 ∈ e 5, ∃ z0 ∈ e 5, ∃ z2 ∈ e 5,
        ∃ L2 ∈ e 5, ∃ L4 ∈ e 5, ∃ G ∈ e 5, ∃ R ∈ e 5, ∃ A ∈ e 5,
          ∃ Q3 ∈ e 5, ∃ Q2 ∈ e 5, ∃ Q1 ∈ e 5,
            N4 = internalSetNativeContext 4 (e 2) ∧ i0 = (0 : V) ∧ i2 = (2 : V) ∧
              z0 = internalSetBvar i0 ∧ z2 = internalSetBvar i2 ∧
              (V ⊧/![L2, e 3, e 5] (boundedInternalSetNativeTermLiftWitness 2)) ∧
              (V ⊧/![L4, e 3, e 5] (boundedInternalSetNativeTermLiftWitness 4)) ∧
              (V ⊧/![G, e 1, N4, L4, z2, z0, e 5] boundedInternalSetRelationalPairTestWitness) ∧
              (V ⊧/![R, e 1, e 2, e 4, e 5]
                (boundedInternalSetPrefixSubstitutionWitness (![2, 0] : Fin 2 → Fin 4))) ∧
              A = internalSetAnd G R ∧
              (V ⊧/![Q3, z0, A, e 5] boundedInternalSetMembershipBexWitness) ∧
              (V ⊧/![Q2, L2, Q3, e 5] boundedInternalSetMembershipBexWitness) ∧
              (V ⊧/![Q1, z0, Q2, e 5] boundedInternalSetMembershipBexWitness) ∧
              V ⊧/![e 0, e 3, Q1, e 5] boundedInternalSetMembershipBexWitness := by
  have hL2 (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetNativeTermLiftWitness 2).subst ![#7, #16, #18]) ↔
      V ⊧/![ρ 7, ρ 16, ρ 18] (boundedInternalSetNativeTermLiftWitness 2) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#7, #16, #18] : Fin 3 → Semiterm ℒₛₑₜ Empty 19) = ![ρ 7, ρ 16, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hL4 (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetNativeTermLiftWitness 4).subst ![#6, #16, #18]) ↔
      V ⊧/![ρ 6, ρ 16, ρ 18] (boundedInternalSetNativeTermLiftWitness 4) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#6, #16, #18] : Fin 3 → Semiterm ℒₛₑₜ Empty 19) = ![ρ 6, ρ 16, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hG (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetRelationalPairTestWitness).subst ![#5, #14, #12, #6, #8, #9, #18]) ↔
      V ⊧/![ρ 5, ρ 14, ρ 12, ρ 6, ρ 8, ρ 9,
        ρ 18] (boundedInternalSetRelationalPairTestWitness) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#5, #14, #12, #6, #8, #9, #18] : Fin 7 → Semiterm ℒₛₑₜ Empty 19) =
        ![ρ 5, ρ 14, ρ 12, ρ 6, ρ 8, ρ 9, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hR (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetPrefixSubstitutionWitness (![2, 0] : Fin 2 → Fin 4)).subst ![#4,
        #14, #15, #17, #18]) ↔
      V ⊧/![ρ 4, ρ 14, ρ 15, ρ 17, ρ 18] (boundedInternalSetPrefixSubstitutionWitness (![2,
        0] : Fin 2 → Fin 4)) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#4, #14, #15, #17, #18] : Fin 5 → Semiterm ℒₛₑₜ Empty 19) =
        ![ρ 4, ρ 14, ρ 15, ρ 17, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hQ3 (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetMembershipBexWitness).subst ![#2, #9, #3, #18]) ↔
      V ⊧/![ρ 2, ρ 9, ρ 3, ρ 18] (boundedInternalSetMembershipBexWitness) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#2, #9, #3, #18] : Fin 4 → Semiterm ℒₛₑₜ Empty 19) = ![ρ 2, ρ 9, ρ 3, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hQ2 (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetMembershipBexWitness).subst ![#1, #7, #2, #18]) ↔
      V ⊧/![ρ 1, ρ 7, ρ 2, ρ 18] (boundedInternalSetMembershipBexWitness) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#1, #7, #2, #18] : Fin 4 → Semiterm ℒₛₑₜ Empty 19) = ![ρ 1, ρ 7, ρ 2, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hQ1 (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetMembershipBexWitness).subst ![#0, #9, #1, #18]) ↔
      V ⊧/![ρ 0, ρ 9, ρ 1, ρ 18] (boundedInternalSetMembershipBexWitness) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#0, #9, #1, #18] : Fin 4 → Semiterm ℒₛₑₜ Empty 19) = ![ρ 0, ρ 9, ρ 1, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hY (ρ : Fin 19 → V) :
      V ⊧/ρ ((boundedInternalSetMembershipBexWitness).subst ![#13, #16, #0, #18]) ↔
      V ⊧/![ρ 13, ρ 16, ρ 0, ρ 18] (boundedInternalSetMembershipBexWitness) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#13, #16, #0, #18] : Fin 4 → Semiterm ℒₛₑₜ Empty 19) = ![ρ 13, ρ 16, ρ 0, ρ 18] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetPairComponentsEnumerationWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedInternalSetFixedContextGraph_iff, eval_boundedNumeralGraph_iff,
    eval_boundedTaggedKPairGraph_iff, eval_boundedInternalSetAndGraph_iff,
    hL2, hL4, hG, hR, hQ3, hQ2, hQ1, hY, Semiterm.val_bvar, Matrix.cons_val,
    internalSetBvar, cast_zero_def]
  rfl
theorem eval_boundedInternalSetPairRowsEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetPairRowsEnumerationWitness ↔
      ∃ N1 ∈ e 5, ∃ i0 ∈ e 5, ∃ z0 ∈ e 5, ∃ R ∈ e 5, ∃ Q ∈ e 5,
        N1 = succ (e 2) ∧ i0 = (0 : V) ∧ z0 = internalSetBvar i0 ∧
          (V ⊧/![R, e 1, e 2, e 4, e 5]
            (boundedInternalSetPrefixSubstitutionWitness (![0, 1] : Fin 2 → Fin 3))) ∧
          (V ⊧/![Q, e 1, N1, z0, R, e 5] boundedInternalSetPairComponentsEnumerationWitness) ∧
          V ⊧/![e 0, e 3, Q, e 5] boundedInternalSetMembershipBexWitness := by
  have hR (ρ : Fin 11 → V) :
      V ⊧/ρ ((boundedInternalSetPrefixSubstitutionWitness (![0, 1] : Fin 2 → Fin 3)).subst ![#1,
        #6, #7, #9, #10]) ↔
      V ⊧/![ρ 1, ρ 6, ρ 7, ρ 9, ρ 10] (boundedInternalSetPrefixSubstitutionWitness (![0,
        1] : Fin 2 → Fin 3)) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#1, #6, #7, #9, #10] : Fin 5 → Semiterm ℒₛₑₜ Empty 11) =
        ![ρ 1, ρ 6, ρ 7, ρ 9, ρ 10] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hQ (ρ : Fin 11 → V) :
      V ⊧/ρ ((boundedInternalSetPairComponentsEnumerationWitness).subst ![#0, #6, #4, #2, #1,
        #10]) ↔
      V ⊧/![ρ 0, ρ 6, ρ 4, ρ 2, ρ 1,
        ρ 10] (boundedInternalSetPairComponentsEnumerationWitness) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#0, #6, #4, #2, #1, #10] : Fin 6 → Semiterm ℒₛₑₜ Empty 11) =
        ![ρ 0, ρ 6, ρ 4, ρ 2, ρ 1, ρ 10] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hY (ρ : Fin 11 → V) :
      V ⊧/ρ ((boundedInternalSetMembershipBexWitness).subst ![#5, #8, #0, #10]) ↔
      V ⊧/![ρ 5, ρ 8, ρ 0, ρ 10] (boundedInternalSetMembershipBexWitness) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#5, #8, #0, #10] : Fin 4 → Semiterm ℒₛₑₜ Empty 11) = ![ρ 5, ρ 8, ρ 0, ρ 10] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetPairRowsEnumerationWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedInsertGraph_iff, eval_boundedNumeralGraph_iff, eval_boundedTaggedKPairGraph_iff,
    hR, hQ, hY, Semiterm.val_bvar, Matrix.cons_val, internalSetBvar, cast_zero_def]
  rfl
attribute [local irreducible] boundedInternalSetPairComponentsEnumerationWitness
  boundedInternalSetPairRowsEnumerationWitness
theorem internalSetPairComponentsEnumeration_formula {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    IsInternalSetFormula X n (internalSetPairComponentsEnumeration X n t p) := by
  have hZ (k : ℕ) (i : Fin k) : IsInternalSetTerm X (internalSetNativeContext k n)
      (internalSetBvar ((i.val : ℕ) : V)) :=
    isInternalSetTerm_bvar_iff.mpr ⟨internalSetNativeContext_mem_omega ht.1 k,
      internalSetNativeContext_prefixIndex ht.1 i⟩
  have hz1 : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
    simpa only [internalSetNativeContext, Fin.val_zero, cast_zero_def] using hZ 1 0
  have hz3 : IsInternalSetTerm X (internalSetNativeContext 3 n) (internalSetBvar (0 : V)) := by
    simpa only [Fin.val_zero, cast_zero_def] using hZ 3 0
  have hz4 : IsInternalSetTerm X (internalSetNativeContext 4 n) (internalSetBvar (0 : V)) := by
    simpa only [Fin.val_zero, cast_zero_def] using hZ 4 0
  have hx4 : IsInternalSetTerm X (internalSetNativeContext 4 n) (internalSetBvar (2 : V)) := hZ 4 2
  have hg := (internalSetRelationalPairTest_bounded (ht.nativeLift 4) hx4 hz4).formula
  have hr := internalSetBoundedPrefixSubst_formula (![2, 0] : Fin 2 → Fin 4) ht.1 hp
  have hBody := isInternalSetFormula_and_iff.mpr ⟨hg, hr⟩
  exact internalSetRowMembershipBex_formula ht
    (internalSetRowMembershipBex_formula hz1
      (internalSetRowMembershipBex_formula (ht.nativeLift 2)
        (internalSetRowMembershipBex_formula hz3 hBody)))

theorem internalSetPairRowsEnumeration_formula {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    IsInternalSetFormula X n (internalSetPairRowsEnumeration X n t p) := by
  have hz : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
    simpa only [internalSetNativeContext, cast_zero_def] using
      (isInternalSetTerm_bvar_iff.mpr
        ⟨internalSetNativeContext_mem_omega ht.1 1,
          internalSetNativeContext_prefixIndex ht.1 (0 : Fin 1)⟩ :
        IsInternalSetTerm X (internalSetNativeContext 1 n) (internalSetBvar ((0 : ℕ) : V)))
  have hPrefix := internalSetBoundedPrefixSubst_formula (![0, 1] : Fin 2 → Fin 3) ht.1 hp
  exact internalSetRowMembershipBex_formula ht (internalSetPairComponentsEnumeration_formula hz
    hPrefix)

theorem boundedInternalSetPairComponentsEnumerationWitness_sound {y X n t p C : V}
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalSetPairComponentsEnumerationWitness) :
    y = internalSetPairComponentsEnumeration X n t p := by
  obtain ⟨N4, _hN4, i0, _hi0, i2, _hi2, z0, _hz0, z2, _hz2, L2, _hL2, L4, _hL4, G, _hG, R, _hR,
    A, _hA,
    Q3, _hQ3, Q2, _hQ2, Q1, _hQ1, rfl, rfl, rfl, rfl, rfl, hL2, hL4, hG, hR, rfl, h3, h2, h1, hY⟩ :=
    (eval_boundedInternalSetPairComponentsEnumerationWitness_iff _).mp h
  have heL2 := boundedInternalSetNativeTermLiftWitness_sound 2 hL2
  have heL4 := boundedInternalSetNativeTermLiftWitness_sound 4 hL4
  have heG := boundedInternalSetRelationalPairTestWitness_sound hG
  have heR := (boundedInternalSetPrefixSubstitutionWitness_sound (![2, 0] : Fin 2 → Fin 4) hR).2.2.2
  have he3 := boundedInternalSetMembershipBexWitness_sound h3
  have he2 := boundedInternalSetMembershipBexWitness_sound h2
  have he1 := boundedInternalSetMembershipBexWitness_sound h1
  have heY := boundedInternalSetMembershipBexWitness_sound hY
  rw [heL4] at heG
  rw [heG, heR] at he3
  rw [heL2, he3] at he2
  rw [he2] at he1
  rw [he1] at heY
  exact heY

theorem boundedInternalSetPairRowsEnumerationWitness_sound {y X n t p C : V}
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalSetPairRowsEnumerationWitness) :
    y = internalSetPairRowsEnumeration X n t p := by
  obtain ⟨N1, _hN1, i0, _hi0, z0, _hz0, R, _hR, Q, _hQ, rfl, rfl, rfl, hR, hQ, hY⟩ :=
    (eval_boundedInternalSetPairRowsEnumerationWitness_iff _).mp h
  have heR := (boundedInternalSetPrefixSubstitutionWitness_sound (![0, 1] : Fin 2 → Fin 3) hR).2.2.2
  have heQ := boundedInternalSetPairComponentsEnumerationWitness_sound hQ
  have heY := boundedInternalSetMembershipBexWitness_sound hY
  rw [heR] at heQ
  rw [heQ] at heY
  exact heY

theorem boundedInternalSetPairComponentsEnumerationWitness_mono_support {y X n t p C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalSetPairComponentsEnumerationWitness) :
    V ⊧/![y, X, n, t, p, D] boundedInternalSetPairComponentsEnumerationWitness := by
  obtain ⟨N4, hN4, i0, hi0, i2, hi2, z0, hz0, z2, hz2, L2, hL2, L4, hL4, G, hG, R, hR, A, hA, Q3,
    hQ3, Q2, hQ2, Q1, hQ1,
    hN, hi0Eq, hi2Eq, hz0Eq, hz2Eq, hLift2, hLift4, hTest, hPrefix, hAnd, h3, h2, h1, hY⟩ :=
    (eval_boundedInternalSetPairComponentsEnumerationWitness_iff ![y, X, n, t, p, C]).mp h
  exact (eval_boundedInternalSetPairComponentsEnumerationWitness_iff ![y, X, n, t, p, D]).mpr
    ⟨N4, hCD _ hN4, i0, hCD _ hi0, i2, hCD _ hi2, z0, hCD _ hz0, z2, hCD _ hz2,
      L2, hCD _ hL2, L4, hCD _ hL4, G, hCD _ hG, R, hCD _ hR, A, hCD _ hA,
      Q3, hCD _ hQ3, Q2, hCD _ hQ2, Q1, hCD _ hQ1, hN, hi0Eq, hi2Eq, hz0Eq, hz2Eq,
      boundedInternalSetNativeTermLiftWitness_mono_support 2 (y := L2) (t := t) (C := C) (D :=
        D) hCD hLift2,
      boundedInternalSetNativeTermLiftWitness_mono_support 4 (y := L4) (t := t) (C := C) (D :=
        D) hCD hLift4,
      boundedInternalSetRelationalPairTestWitness_mono_support (y := G) (X := X) (n := N4)
        (z := L4) (x := z2) (u := z0) (C := C) (D := D) hCD hTest,
      boundedInternalSetPrefixSubstitutionWitness_mono_support (![2, 0] : Fin 2 → Fin 4)
        (y := R) (X := X) (n := n) (p := p) (W := C) (D := D) hCD hPrefix, hAnd,
      boundedInternalSetMembershipBexWitness_mono_support (y := Q3) (u := z0)
        (p := A) (C := C) (D := D) hCD h3,
      boundedInternalSetMembershipBexWitness_mono_support (y := Q2) (u := L2)
        (p := Q3) (C := C) (D := D) hCD h2,
      boundedInternalSetMembershipBexWitness_mono_support (y := Q1) (u := z0)
        (p := Q2) (C := C) (D := D) hCD h1,
      boundedInternalSetMembershipBexWitness_mono_support (y := y) (u := t)
        (p := Q1) (C := C) (D := D) hCD hY⟩

theorem boundedInternalSetPairRowsEnumerationWitness_mono_support {y X n t p C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y, X, n, t, p, C] boundedInternalSetPairRowsEnumerationWitness) :
    V ⊧/![y, X, n, t, p, D] boundedInternalSetPairRowsEnumerationWitness := by
  obtain ⟨N1, hN1, i0, hi0, z0, hz0, R, hR, Q, hQ, hN, hiEq, hzEq, hPrefix, hComp, hY⟩ :=
    (eval_boundedInternalSetPairRowsEnumerationWitness_iff ![y, X, n, t, p, C]).mp h
  exact (eval_boundedInternalSetPairRowsEnumerationWitness_iff ![y, X, n, t, p, D]).mpr
    ⟨N1, hCD _ hN1, i0, hCD _ hi0, z0, hCD _ hz0, R, hCD _ hR, Q, hCD _ hQ, hN, hiEq, hzEq,
      boundedInternalSetPrefixSubstitutionWitness_mono_support (![0, 1] : Fin 2 → Fin 3)
        (y := R) (X := X) (n := n) (p := p) (W := C) (D := D) hCD hPrefix,
      boundedInternalSetPairComponentsEnumerationWitness_mono_support (y := Q) (X := X) (n := N1)
        (t := z0) (p := R) (C := C) (D := D) hCD hComp,
      boundedInternalSetMembershipBexWitness_mono_support (y := y) (u := t)
        (p := Q) (C := C) (D := D) hCD hY⟩

theorem internalSetPairComponentsEnumeration_mem_cumulativeHierarchy_omega {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    internalSetPairComponentsEnumeration X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetPairComponentsEnumeration_formula ht hp).mem_cumulativeHierarchy_omega_of_free_codes
    (pair_names_hf hX)

theorem internalSetPairRowsEnumeration_mem_cumulativeHierarchy_omega {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    internalSetPairRowsEnumeration X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetPairRowsEnumeration_formula ht hp).mem_cumulativeHierarchy_omega_of_free_codes
    (pair_names_hf hX)

-- Completeness/existence tail follows below.

theorem internalSetPairComponentsEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    internalSetPairComponentsEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetPairComponentsEnumeration X n t p, X, n, t, p, C]
          boundedInternalSetPairComponentsEnumerationWitness := by
  let N4 := internalSetNativeContext 4 n
  let i0 : V := 0
  let i2 : V := 2
  let z0 := internalSetBvar i0
  let z2 := internalSetBvar i2
  let L2 := internalSetNativeTermLift 2 t
  let L4 := internalSetNativeTermLift 4 t
  let G := internalSetRelationalPairTest X N4 L4 z2 z0
  let R := internalSetBoundedPrefixSubst X n (![2, 0] : Fin 2 → Fin 4) p
  let A := internalSetAnd G R
  let Q3 := internalSetMembershipBex z0 A
  let Q2 := internalSetMembershipBex L2 Q3
  let Q1 := internalSetMembershipBex z0 Q2
  have hN4 := mem_cumulativeHierarchy_omega_of_mem_omega (internalSetNativeContext_mem_omega ht.1 4)
  have hi0 := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) 0)
  have hi2 := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) 2)
  have hz0 := internalSetBvar_mem_cumulativeHierarchy_omega hi0
  have hz2 := internalSetBvar_mem_cumulativeHierarchy_omega hi2
  have htHF := ht.mem_cumulativeHierarchy_omega_of_free_codes (pair_names_hf hX)
  have hL2 := internalSetNativeTermLift_mem_cumulativeHierarchy_omega 2 htHF
  have hL4 := internalSetNativeTermLift_mem_cumulativeHierarchy_omega 4 htHF
  have hTerm0 : IsInternalSetTerm X N4 z0 := isInternalSetTerm_bvar_iff.mpr
    ⟨internalSetNativeContext_mem_omega ht.1 4,
      internalSetNativeContext_prefixIndex ht.1 (0 : Fin 4)⟩
  have hTerm2 : IsInternalSetTerm X N4 z2 := isInternalSetTerm_bvar_iff.mpr
    ⟨internalSetNativeContext_mem_omega ht.1 4,
      internalSetNativeContext_prefixIndex ht.1 (2 : Fin 4)⟩
  obtain ⟨hG, WG, hWG, hAcceptG⟩ :=
    internalSetRelationalPairTest_complete hX (ht.nativeLift 4) hTerm2 hTerm0
  have hR := internalSetBoundedPrefixSubst_mem_cumulativeHierarchy_omega
    (![2, 0] : Fin 2 → Fin 4) hX ht.1 hp
  have hA := internalSetAnd_mem_cumulativeHierarchy_omega hG hR
  have hQ3 := internalSetMembershipBex_mem_cumulativeHierarchy_omega hz0 hA
  have hQ2 := internalSetMembershipBex_mem_cumulativeHierarchy_omega hL2 hQ3
  have hQ1 := internalSetMembershipBex_mem_cumulativeHierarchy_omega hz0 hQ2
  obtain ⟨W2, hW2, hAccept2⟩ := exists_hf_boundedInternalSetNativeTermLiftWitness 2 htHF
  obtain ⟨W4, hW4, hAccept4⟩ := exists_hf_boundedInternalSetNativeTermLiftWitness 4 htHF
  obtain ⟨WR, hWR, hAcceptR⟩ := exists_hf_boundedInternalSetPrefixSubstitutionWitness
    (![2, 0] : Fin 2 → Fin 4) hX ht.1 hp
  obtain ⟨WQ3, hWQ3, hAcceptQ3⟩ := exists_hf_boundedInternalSetMembershipBexWitness hz0 hA
  obtain ⟨WQ2, hWQ2, hAcceptQ2⟩ := exists_hf_boundedInternalSetMembershipBexWitness hL2 hQ3
  obtain ⟨WQ1, hWQ1, hAcceptQ1⟩ := exists_hf_boundedInternalSetMembershipBexWitness hz0 hQ2
  obtain ⟨WY, hWY, hAcceptY⟩ := exists_hf_boundedInternalSetMembershipBexWitness htHF hQ1
  let values : Fin 13 → V := ![N4, i0, i2, z0, z2, L2, L4, G, R, A, Q3, Q2, Q1]
  let supports : Fin 8 → V := ![W2, W4, WG, WR, WQ3, WQ2, WQ1, WY]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hN4, hi0, hi2, hz0, hz2, hL2, hL4, hG, hR, hA, hQ3, hQ2, hQ1, fun i ↦ Fin.elim0 i⟩
  have hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hW2, hW4, hWG, hWR, hWQ3, hWQ2, hWQ1, hWY, fun i ↦ Fin.elim0 i⟩
  obtain ⟨C, hC, hMem, hSub⟩ := exists_hf_pairEnumerationContainer values supports hValues hSupports
  exact ⟨internalSetPairComponentsEnumeration_mem_cumulativeHierarchy_omega hX ht hp,
    C, hC, (eval_boundedInternalSetPairComponentsEnumerationWitness_iff _).mpr
      ⟨N4, hMem 0, i0, hMem 1, i2, hMem 2, z0, hMem 3, z2, hMem 4, L2, hMem 5, L4, hMem 6,
        G, hMem 7, R, hMem 8, A, hMem 9, Q3, hMem 10, Q2, hMem 11, Q1, hMem 12, rfl, rfl, rfl,
          rfl, rfl,
        boundedInternalSetNativeTermLiftWitness_mono_support 2 (hSub 0) hAccept2,
        boundedInternalSetNativeTermLiftWitness_mono_support 4 (hSub 1) hAccept4,
        boundedInternalSetRelationalPairTestWitness_mono_support (hSub 2) hAcceptG,
        boundedInternalSetPrefixSubstitutionWitness_mono_support _ (hSub 3) hAcceptR, rfl,
        boundedInternalSetMembershipBexWitness_mono_support (hSub 4) hAcceptQ3,
        boundedInternalSetMembershipBexWitness_mono_support (hSub 5) hAcceptQ2,
        boundedInternalSetMembershipBexWitness_mono_support (hSub 6) hAcceptQ1,
        boundedInternalSetMembershipBexWitness_mono_support (hSub 7) hAcceptY⟩⟩

theorem internalSetPairRowsEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    internalSetPairRowsEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetPairRowsEnumeration X n t p, X, n, t, p, C]
          boundedInternalSetPairRowsEnumerationWitness := by
  let N1 := succ n
  let i0 : V := 0
  let z0 := internalSetBvar i0
  let R := internalSetBoundedPrefixSubst X n (![0, 1] : Fin 2 → Fin 3) p
  let Q := internalSetPairComponentsEnumeration X N1 z0 R
  have hN1 := mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed ht.1)
  have hi0 := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) 0)
  have hz0 := internalSetBvar_mem_cumulativeHierarchy_omega hi0
  have hTerm : IsInternalSetTerm X N1 z0 := by
    simpa only [N1, z0, i0, internalSetNativeContext, cast_zero_def] using
      (isInternalSetTerm_bvar_iff.mpr
        ⟨internalSetNativeContext_mem_omega ht.1 1,
          internalSetNativeContext_prefixIndex ht.1 (0 : Fin 1)⟩ :
        IsInternalSetTerm X (internalSetNativeContext 1 n) (internalSetBvar ((0 : ℕ) : V)))
  have hRFormula := internalSetBoundedPrefixSubst_formula (![0, 1] : Fin 2 → Fin 3) ht.1 hp
  have hR := internalSetBoundedPrefixSubst_mem_cumulativeHierarchy_omega
    (![0, 1] : Fin 2 → Fin 3) hX ht.1 hp
  obtain ⟨hQ, WC, hWC, hAcceptC⟩ := internalSetPairComponentsEnumeration_complete hX hTerm hRFormula
  obtain ⟨WR, hWR, hAcceptR⟩ := exists_hf_boundedInternalSetPrefixSubstitutionWitness
    (![0, 1] : Fin 2 → Fin 3) hX ht.1 hp
  have htHF := ht.mem_cumulativeHierarchy_omega_of_free_codes (pair_names_hf hX)
  obtain ⟨WY, hWY, hAcceptY⟩ := exists_hf_boundedInternalSetMembershipBexWitness htHF hQ
  let values : Fin 5 → V := ![N1, i0, z0, R, Q]
  let supports : Fin 3 → V := ![WR, WC, WY]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hN1, hi0, hz0, hR, hQ, fun i ↦ Fin.elim0 i⟩
  have hSupports : ∀ i, supports i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hWR, hWC, hWY, fun i ↦ Fin.elim0 i⟩
  obtain ⟨C, hC, hMem, hSub⟩ := exists_hf_pairEnumerationContainer values supports hValues hSupports
  exact ⟨internalSetPairRowsEnumeration_mem_cumulativeHierarchy_omega hX ht hp,
    C, hC, (eval_boundedInternalSetPairRowsEnumerationWitness_iff _).mpr
      ⟨N1, hMem 0, i0, hMem 1, z0, hMem 2, R, hMem 3, Q, hMem 4, rfl, rfl, rfl,
        boundedInternalSetPrefixSubstitutionWitness_mono_support _ (hSub 0) hAcceptR,
        boundedInternalSetPairComponentsEnumerationWitness_mono_support (hSub 1) hAcceptC,
        boundedInternalSetMembershipBexWitness_mono_support (hSub 2) hAcceptY⟩⟩

theorem exists_hf_boundedInternalSetPairComponentsEnumerationWitness {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetPairComponentsEnumeration X n t p, X, n, t, p, C]
        boundedInternalSetPairComponentsEnumerationWitness :=
  (internalSetPairComponentsEnumeration_complete hX ht hp).2

theorem exists_hf_boundedInternalSetPairRowsEnumerationWitness {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetPairRowsEnumeration X n t p, X, n, t, p, C]
        boundedInternalSetPairRowsEnumerationWitness :=
  (internalSetPairRowsEnumeration_complete hX ht hp).2

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetEnumeratorProductionCertificates -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A supplied native term map with native finite arity is HF from
pointwise term-code bounds. No whole term carrier, external enumeration
of the native domain, or family of chosen rank witnesses is needed.
This also handles arity zero without requiring a valid context. -/
theorem internalSetTypedTermMap_mem_cumulativeHierarchy_omega
    {X n k t : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (hk : k ∈ (ω : V)) (ht : t ∈ internalSetTerms X n ^ k) :
    t ∈ cumulativeHierarchy (ω : V) := by
  have hDomain : domain t ∈ cumulativeHierarchy (ω : V) := by
    rw [domain_eq_of_mem_function ht]
    exact mem_cumulativeHierarchy_omega_of_mem_omega hk
  apply (IsFunction.of_mem ht).mem_cumulativeHierarchy_of_finite_domain
    isLimitOrdinal_omega hDomain (isFinite_of_mem_cumulativeHierarchy_omega hDomain)
  intro i hi
  have hik : i ∈ k := by simpa only [domain_eq_of_mem_function ht] using hi
  have hTerm : IsInternalSetTerm X n (t ‘ i) :=
    mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht hik))
  exact hTerm.mem_cumulativeHierarchy_omega_of_free_codes
    (fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx)

/-- A finite syntax-production contract for an explicit element
enumerator. The matrix is data, in the order y, X, n, t, p, C.
Raw soundness and outer-support monotonicity have no typing guard.
Actual HF completeness retains the inherited whole-X HF premise and
full native source grammar; no semantic operation F is part of the data. -/
structure IsInternalSetEnumeratorProduction (k : V)
    (E : V → V → V → V → V) (φ : Semisentence ℒₛₑₜ 6) : Prop where
  bounded : IsMembershipBounded φ
  sound : ∀ {y X n t p C : V}, (V ⊧/![y, X, n, t, p, C] φ) → y = E X n t p
  mono : ∀ {y X n t p C D : V}, C ⊆ D →
    (V ⊧/![y, X, n, t, p, C] φ) → (V ⊧/![y, X, n, t, p, D] φ)
  complete : ∀ {X n t p : V}, X ∈ cumulativeHierarchy (ω : V) →
    t ∈ internalSetTerms X n ^ k → IsInternalSetFormula X (succ n) p →
    E X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![E X n t p, X, n, t, p, C] φ

namespace IsInternalSetEnumeratorProduction
variable {k : V} {E : V → V → V → V → V} {φ : Semisentence ℒₛₑₜ 6}

theorem value_mem (hE : IsInternalSetEnumeratorProduction k E φ)
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p) :
    E X n t p ∈ cumulativeHierarchy (ω : V) :=
  (hE.complete hX ht hp).1

theorem exists_hf (hE : IsInternalSetEnumeratorProduction k E φ)
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![E X n t p, X, n, t, p, C] φ :=
  (hE.complete hX ht hp).2

theorem eq_iff_hf_certificate (hE : IsInternalSetEnumeratorProduction k E φ)
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalSetFormula X (succ n) p)
    (y : V) :
    y = E X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![y, X, n, t, p, C] φ := by
  constructor
  · rintro rfl
    exact hE.exists_hf hX ht hp
  · rintro ⟨C, _hC, h⟩
    exact hE.sound h

end IsInternalSetEnumeratorProduction

theorem internalGodelDoubletonEnumeration_production :
    IsInternalSetEnumeratorProduction (2 : V) internalGodelDoubletonEnumeration
      boundedInternalGodelDoubletonEnumerationWitness := by
  refine ⟨boundedInternalGodelDoubletonEnumerationWitness_membershipBounded,
    fun h ↦ boundedInternalGodelDoubletonEnumerationWitness_sound h,
    fun hCD h ↦ boundedInternalGodelDoubletonEnumerationWitness_mono_support hCD h, ?_⟩
  intro X n t p hX ht hp
  exact ⟨internalGodelDoubletonEnumeration_mem_cumulativeHierarchy_omega hX ht hp,
    exists_hf_boundedInternalGodelDoubletonEnumerationWitness hX ht hp⟩

/-- The shared polarity template gives both clipping instances. -/
theorem internalGodelSubsetEnumeration_production (positive : Bool) :
    IsInternalSetEnumeratorProduction (2 : V) (internalGodelSubsetEnumeration positive)
      (boundedInternalGodelSubsetEnumerationWitness positive) := by
  refine ⟨boundedInternalGodelSubsetEnumerationWitness_membershipBounded positive,
    fun h ↦ boundedInternalGodelSubsetEnumerationWitness_sound positive h,
    fun hCD h ↦ boundedInternalGodelSubsetEnumerationWitness_mono_support positive hCD h, ?_⟩
  intro X n t p hX ht hp
  have htHF := internalSetTypedTermMap_mem_cumulativeHierarchy_omega hX (ofNat_mem_ω 2) ht
  have hpHF := hp.mem_cumulativeHierarchy_omega_of_free_codes
    (fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx)
  exact ⟨internalGodelSubsetEnumeration_mem_cumulativeHierarchy_omega positive htHF hpHF,
    exists_hf_boundedInternalGodelSubsetEnumerationWitness positive htHF hpHF⟩

theorem internalGodelDiffEnumeration_production :
    IsInternalSetEnumeratorProduction (2 : V) internalGodelDiffEnumeration
      (boundedInternalGodelSubsetEnumerationWitness false) :=
  internalGodelSubsetEnumeration_production false

theorem internalGodelInterEnumeration_production :
    IsInternalSetEnumeratorProduction (2 : V) internalGodelInterEnumeration
      (boundedInternalGodelSubsetEnumerationWitness true) :=
  internalGodelSubsetEnumeration_production true

theorem internalGodelSUnionEnumeration_production :
    IsInternalSetEnumeratorProduction (1 : V) internalGodelSUnionEnumeration
      boundedInternalGodelSUnionEnumerationWitness := by
  refine ⟨boundedInternalGodelSUnionEnumerationWitness_membershipBounded,
    fun h ↦ boundedInternalGodelSUnionEnumerationWitness_sound h,
    fun hCD h ↦ boundedInternalGodelSUnionEnumerationWitness_mono_support hCD h, ?_⟩
  intro X n t p hX ht hp
  exact ⟨internalGodelSUnionEnumeration_mem_cumulativeHierarchy_omega hX ht hp,
    exists_hf_boundedInternalGodelSUnionEnumerationWitness hX ht hp⟩

theorem internalGodelDomainEnumeration_production :
    IsInternalSetEnumeratorProduction (1 : V) internalGodelDomainEnumeration
      boundedInternalGodelDomainEnumerationWitness := by
  refine ⟨boundedInternalGodelDomainEnumerationWitness_membershipBounded,
    fun h ↦ boundedInternalGodelDomainEnumerationWitness_sound h,
    fun hCD h ↦ boundedInternalGodelDomainEnumerationWitness_mono_support hCD h, ?_⟩
  intro X n t p hX ht hp
  exact ⟨internalGodelDomainEnumeration_mem_cumulativeHierarchy_omega hX ht hp,
    exists_hf_boundedInternalGodelDomainEnumerationWitness hX ht hp⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHigherRowEnumerationCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Literal syntax production for actual TripleRows. The nine auxiliaries
are the first two successor contexts, zero, Bvar0, prefix-substituted body,
component body, and the three unchanged inner certificate supports.
Arguments are output, free names, native tail, input term, source body, support. -/
def boundedInternalSetTripleRowsEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
    (membershipBex #10 (membershipBex #11 (membershipBex #12 (membershipBex #13
      ((boundedInsertGraph #8 #11 #11 ⋏
      boundedInsertGraph #7 #8 #8 ⋏ boundedNumeralGraph 0 #6 ⋏
      boundedTaggedKPairGraph 0 #5 #6 ⋏
      (boundedInternalSetPrefixSubstitutionWitness (![0, 1, 3] : Fin 3 → Fin 4)).subst
        ![#4, #10, #11, #13, #2] ⋏
      boundedInternalSetPairComponentsEnumerationWitness.subst ![#3, #10, #7, #5, #4, #1] ⋏
      boundedInternalSetPairRowsEnumerationWitness.subst ![#9, #10, #11, #12, #3, #0]))))))))))

theorem boundedInternalSetTripleRowsEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetTripleRowsEnumerationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12 (.bex #13 ((.and
    (boundedInsertGraph_membershipBounded _ _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedNumeralGraph_membershipBounded _ _)
          (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
            (.and ((boundedInternalSetPrefixSubstitutionWitness_membershipBounded _).subst _)
              (.and (boundedInternalSetPairComponentsEnumerationWitness_membershipBounded.subst _)
                (boundedInternalSetPairRowsEnumerationWitness_membershipBounded.subst
                  _))))))))))))))))

/-- Literal production of the actual two input lookups, term shift,
prefix swap and two membership-existential constructors. The original
input map itself is not required to be a member of the outer support. -/
def boundedInternalGodelProductRowsEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
    (membershipBex #10 (membershipBex #11 (membershipBex #12 (membershipBex #13 (membershipBex
      #14 (membershipBex #15 ((boundedNumeralGraph 0 #10 ⋏ boundedNumeralGraph 1 #9 ⋏
      boundedValueGraph #8 #14 #10 ⋏ boundedValueGraph #7 #14 #9 ⋏
      boundedInternalSetTermShiftContainerWitness.subst ![#6, #7, #3] ⋏
      (boundedInternalSetPrefixSubstitutionWitness (![1, 0] : Fin 2 → Fin 2)).subst ![#5, #12,
        #13, #15, #2] ⋏
      boundedInternalSetMembershipBexWitness.subst ![#4, #6, #5, #1] ⋏
      boundedInternalSetMembershipBexWitness.subst ![#11, #8, #4, #0]))))))))))))

theorem boundedInternalGodelProductRowsEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelProductRowsEnumerationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12 (.bex #13 (.bex #14
    (.bex #15 ((.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedValueGraph_membershipBounded _ _ _)
          (.and (boundedValueGraph_membershipBounded _ _ _)
            (.and (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _)
              (.and ((boundedInternalSetPrefixSubstitutionWitness_membershipBounded _).subst _)
                (.and (boundedInternalSetMembershipBexWitness_membershipBounded.subst _)
                  (boundedInternalSetMembershipBexWitness_membershipBounded.subst
                    _)))))))))))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetTripleRowsEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetTripleRowsEnumerationWitness ↔
      ∃ K1 ∈ e 5, ∃ K2 ∈ e 5, ∃ z ∈ e 5, ∃ b ∈ e 5,
        ∃ R ∈ e 5, ∃ Q ∈ e 5, ∃ WP ∈ e 5, ∃ WC ∈ e 5, ∃ WR ∈ e 5,
          K1 = succ (e 2) ∧ K2 = succ K1 ∧ z = (0 : V) ∧ b = internalSetBvar z ∧
            (V ⊧/![R, e 1, e 2, e 4, WP]
              (boundedInternalSetPrefixSubstitutionWitness (![0, 1, 3] : Fin 3 → Fin 4))) ∧
            (V ⊧/![Q, e 1, K2, b, R, WC] boundedInternalSetPairComponentsEnumerationWitness) ∧
            V ⊧/![e 0, e 1, e 2, e 3, Q, WR] boundedInternalSetPairRowsEnumerationWitness := by
  have hPrefix (ρ : Fin 15 → V) :
      V ⊧/ρ ((boundedInternalSetPrefixSubstitutionWitness (![0, 1, 3] : Fin 3 → Fin 4)).subst
        ![#4, #10, #11, #13, #2]) ↔
      V ⊧/![ρ 4, ρ 10, ρ 11, ρ 13, ρ 2]
        (boundedInternalSetPrefixSubstitutionWitness (![0, 1, 3] : Fin 3 → Fin 4)) := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#4, #10, #11, #13, #2] : Fin 5 → Semiterm ℒₛₑₜ Empty 15) =
        ![ρ 4, ρ 10, ρ 11, ρ 13, ρ 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hComp (ρ : Fin 15 → V) :
      V ⊧/ρ (boundedInternalSetPairComponentsEnumerationWitness.subst ![#3, #10, #7, #5, #4, #1]) ↔
      V ⊧/![ρ 3, ρ 10, ρ 7, ρ 5, ρ 4, ρ 1] boundedInternalSetPairComponentsEnumerationWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘ (![#3, #10, #7, #5, #4,
      #1] : Fin 6 → Semiterm ℒₛₑₜ Empty 15) =
        ![ρ 3, ρ 10, ρ 7, ρ 5, ρ 4, ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hRows (ρ : Fin 15 → V) :
      V ⊧/ρ (boundedInternalSetPairRowsEnumerationWitness.subst ![#9, #10, #11, #12, #3, #0]) ↔
      V ⊧/![ρ 9, ρ 10, ρ 11, ρ 12, ρ 3, ρ 0] boundedInternalSetPairRowsEnumerationWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘ (![#9, #10, #11, #12, #3,
      #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 15) =
        ![ρ 9, ρ 10, ρ 11, ρ 12, ρ 3, ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalSetTripleRowsEnumerationWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedInsertGraph_iff, eval_boundedNumeralGraph_iff, eval_boundedTaggedKPairGraph_iff,
    Semiterm.val_bvar, Matrix.cons_val, hPrefix, hComp, hRows, internalSetBvar, cast_zero_def]
  rfl

theorem eval_boundedInternalGodelProductRowsEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelProductRowsEnumerationWitness ↔
      ∃ z ∈ e 5, ∃ o ∈ e 5, ∃ u0 ∈ e 5, ∃ u1 ∈ e 5,
        ∃ v1 ∈ e 5, ∃ R ∈ e 5, ∃ Q ∈ e 5, ∃ WS ∈ e 5,
          ∃ WP ∈ e 5, ∃ WI ∈ e 5, ∃ WO ∈ e 5,
            z = (0 : V) ∧ o = (1 : V) ∧ u0 = (e 3) ‘ z ∧ u1 = (e 3) ‘ o ∧
              (V ⊧/![v1, u1, WS] boundedInternalSetTermShiftContainerWitness) ∧
              (V ⊧/![R, e 1, e 2, e 4, WP]
                (boundedInternalSetPrefixSubstitutionWitness (![1, 0] : Fin 2 → Fin 2))) ∧
              (V ⊧/![Q, v1, R, WI] boundedInternalSetMembershipBexWitness) ∧
              V ⊧/![e 0, u0, Q, WO] boundedInternalSetMembershipBexWitness := by
  have hShift (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetTermShiftContainerWitness.subst ![#6, #7, #3]) ↔
      V ⊧/![ρ 6, ρ 7, ρ 3] boundedInternalSetTermShiftContainerWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘ (![#6, #7, #3] : Fin 3 → Semiterm ℒₛₑₜ Empty 17) =
        ![ρ 6, ρ 7, ρ 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hPrefix (ρ : Fin 17 → V) :
      V ⊧/ρ ((boundedInternalSetPrefixSubstitutionWitness (![1, 0] : Fin 2 → Fin 2)).subst
        ![#5, #12, #13, #15, #2]) ↔
      V ⊧/![ρ 5, ρ 12, ρ 13, ρ 15, ρ 2]
        (boundedInternalSetPrefixSubstitutionWitness (![1, 0] : Fin 2 → Fin 2)) := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘
        (![#5, #12, #13, #15, #2] : Fin 5 → Semiterm ℒₛₑₜ Empty 17) =
        ![ρ 5, ρ 12, ρ 13, ρ 15, ρ 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hInner (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#4, #6, #5, #1]) ↔
      V ⊧/![ρ 4, ρ 6, ρ 5, ρ 1] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘ (![#4, #6, #5, #1] : Fin 4 → Semiterm ℒₛₑₜ Empty 17) =
        ![ρ 4, ρ 6, ρ 5, ρ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  have hOuter (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#11, #8, #4, #0]) ↔
      V ⊧/![ρ 11, ρ 8, ρ 4, ρ 0] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hArgs : Semiterm.val ρ Empty.elim ∘ (![#11, #8, #4, #0] : Fin 4 → Semiterm ℒₛₑₜ Empty 17) =
        ![ρ 11, ρ 8, ρ 4, ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hArgs]
  simp only [boundedInternalGodelProductRowsEnumerationWitness, eval_membershipBex,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedNumeralGraph_iff, eval_boundedValueGraph_iff,
    Semiterm.val_bvar, Matrix.cons_val, hShift, hPrefix, hInner, hOuter, cast_zero_def,
      cast_one_def]

attribute [local irreducible] boundedInternalSetTripleRowsEnumerationWitness
  boundedInternalGodelProductRowsEnumerationWitness


theorem internalSetTripleRowsEnumeration_formula {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 3 n) p) :
    IsInternalSetFormula X n (internalSetTripleRowsEnumeration X n t p) := by
  have hz : IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega ht.1 2,
        internalSetNativeContext_prefixIndex ht.1 (0 : Fin 2)⟩
  exact internalSetPairRowsEnumeration_formula ht (internalSetPairComponentsEnumeration_formula hz
    (internalSetBoundedPrefixSubst_formula (![0, 1, 3] : Fin 3 → Fin 4) ht.1 hp))

theorem internalGodelProductRowsEnumeration_formula {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    IsInternalSetFormula X n (internalGodelProductRowsEnumeration X n t p) := by
  have h0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (2 : V))))
  have h1 : IsInternalSetTerm X n (t ‘ (1 : V)) := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (1 : V) ∈ (2 : V))))
  exact internalSetRowMembershipBex_formula h0 (internalSetRowMembershipBex_formula h1.shift
    (internalSetBoundedPrefixSubst_formula (![1, 0] : Fin 2 → Fin 2) h0.1 hp))

theorem boundedInternalSetTripleRowsEnumerationWitness_sound {y X n t p C : V}
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalSetTripleRowsEnumerationWitness) :
    y = internalSetTripleRowsEnumeration X n t p := by
  obtain ⟨K1, _hK1, K2, _hK2, z, _hz, b, _hb, R, _hR, Q, _hQ, WP, _hWP, WC, _hWC, WR, _hWR,
    rfl, rfl, rfl, rfl, hP, hC, hR⟩ :=
      (eval_boundedInternalSetTripleRowsEnumerationWitness_iff _).mp h
  have heP := (boundedInternalSetPrefixSubstitutionWitness_sound (![0, 1, 3] : Fin 3 →
    Fin 4) hP).2.2.2
  have heC := boundedInternalSetPairComponentsEnumerationWitness_sound hC
  have heR := boundedInternalSetPairRowsEnumerationWitness_sound hR
  rw [heP] at heC
  rw [heC] at heR
  exact heR

theorem boundedInternalGodelProductRowsEnumerationWitness_sound {y X n t p C : V}
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalGodelProductRowsEnumerationWitness) :
    y = internalGodelProductRowsEnumeration X n t p := by
  obtain ⟨z, _hz, o, _ho, u0, _hu0, u1, _hu1, v1, _hv1, R, _hR, Q, _hQ, WS, _hWS, WP, _hWP, WI,
    _hWI, WO, _hWO,
    rfl, rfl, rfl, rfl, hS, hP, hI, hO⟩ :=
      (eval_boundedInternalGodelProductRowsEnumerationWitness_iff _).mp h
  have heS := boundedInternalSetTermShiftContainerWitness_sound hS
  have heP := (boundedInternalSetPrefixSubstitutionWitness_sound (![1, 0] : Fin 2 → Fin 2) hP).2.2.2
  have heI := boundedInternalSetMembershipBexWitness_sound hI
  have heO := boundedInternalSetMembershipBexWitness_sound hO
  rw [heS, heP] at heI
  rw [heI] at heO
  exact heO

theorem boundedInternalSetTripleRowsEnumerationWitness_mono_support {y X n t p C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y, X, n, t, p, C] boundedInternalSetTripleRowsEnumerationWitness) :
    V ⊧/![y, X, n, t, p, D] boundedInternalSetTripleRowsEnumerationWitness := by
  obtain ⟨K1, hK1, K2, hK2, z, hz, b, hb, R, hR, Q, hQ, WP, hWP, WC, hWC, WR, hWR, hRest⟩ :=
    (eval_boundedInternalSetTripleRowsEnumerationWitness_iff ![y, X, n, t, p, C]).mp h
  exact (eval_boundedInternalSetTripleRowsEnumerationWitness_iff ![y, X, n, t, p, D]).mpr
    ⟨K1, hCD _ hK1, K2, hCD _ hK2, z, hCD _ hz, b, hCD _ hb, R, hCD _ hR, Q, hCD _ hQ,
      WP, hCD _ hWP, WC, hCD _ hWC, WR, hCD _ hWR, hRest⟩

theorem boundedInternalGodelProductRowsEnumerationWitness_mono_support {y X n t p C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y, X, n, t, p, C] boundedInternalGodelProductRowsEnumerationWitness) :
    V ⊧/![y, X, n, t, p, D] boundedInternalGodelProductRowsEnumerationWitness := by
  obtain ⟨z, hz, o, ho, u0, hu0, u1, hu1, v1, hv1, R, hR, Q, hQ, WS, hWS, WP, hWP, WI, hWI, WO,
    hWO, hRest⟩ :=
    (eval_boundedInternalGodelProductRowsEnumerationWitness_iff ![y, X, n, t, p, C]).mp h
  exact (eval_boundedInternalGodelProductRowsEnumerationWitness_iff ![y, X, n, t, p, D]).mpr
    ⟨z, hCD _ hz, o, hCD _ ho, u0, hCD _ hu0, u1, hCD _ hu1, v1, hCD _ hv1, R, hCD _ hR, Q,
      hCD _ hQ,
      WS, hCD _ hWS, WP, hCD _ hWP, WI, hCD _ hWI, WO, hCD _ hWO, hRest⟩

private theorem higher_rows_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

theorem internalSetTripleRowsEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 3 n) p) :
    internalSetTripleRowsEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetTripleRowsEnumeration X n t p, X, n, t, p, C]
          boundedInternalSetTripleRowsEnumerationWitness := by
  let K1 := succ n
  let K2 := internalSetNativeContext 2 n
  let z : V := 0
  let b := internalSetBvar z
  let R := internalSetBoundedPrefixSubst X n (![0, 1, 3] : Fin 3 → Fin 4) p
  let Q := internalSetPairComponentsEnumeration X K2 b R
  have hK1 := mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed ht.1)
  have hK2 := mem_cumulativeHierarchy_omega_of_mem_omega (internalSetNativeContext_mem_omega ht.1 2)
  have hz := mem_cumulativeHierarchy_omega_of_mem_omega (zero_mem_ω (V := V))
  have hb := internalSetBvar_mem_cumulativeHierarchy_omega hz
  have hTerm : IsInternalSetTerm X K2 b := isInternalSetTerm_bvar_iff.mpr
    ⟨internalSetNativeContext_mem_omega ht.1 2,
      internalSetNativeContext_prefixIndex ht.1 (0 : Fin 2)⟩
  have hR := internalSetBoundedPrefixSubst_formula (![0, 1, 3] : Fin 3 → Fin 4) ht.1 hp
  have hRHF := internalSetBoundedPrefixSubst_mem_cumulativeHierarchy_omega
    (![0, 1, 3] : Fin 3 → Fin 4) hX ht.1 hp
  obtain ⟨WP, hWP, hAcceptP⟩ := exists_hf_boundedInternalSetPrefixSubstitutionWitness
    (![0, 1, 3] : Fin 3 → Fin 4) hX ht.1 hp
  obtain ⟨hQHF, WC, hWC, hAcceptC⟩ := internalSetPairComponentsEnumeration_complete hX hTerm hR
  have hQ := internalSetPairComponentsEnumeration_formula hTerm hR
  obtain ⟨hyHF, WR, hWR, hAcceptR⟩ := internalSetPairRowsEnumeration_complete hX ht hQ
  let values : Fin 9 → V := ![K1, K2, z, b, R, Q, WP, WC, WR]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hK1, hK2, hz, hb, hRHF, hQHF, hWP, hWC, hWR, fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hMem (i : Fin 9) : values i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨hyHF, C, higher_rows_finite_hf values hValues,
    (eval_boundedInternalSetTripleRowsEnumerationWitness_iff _).mpr
      ⟨K1, hMem 0, K2, hMem 1, z, hMem 2, b, hMem 3, R, hMem 4, Q, hMem 5, WP, hMem 6, WC,
        hMem 7, WR, hMem 8,
        rfl, rfl, rfl, rfl, hAcceptP, hAcceptC, hAcceptR⟩⟩

theorem internalGodelProductRowsEnumeration_complete {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    internalGodelProductRowsEnumeration X n t p ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalGodelProductRowsEnumeration X n t p, X, n, t, p, C]
          boundedInternalGodelProductRowsEnumerationWitness := by
  let u0 := t ‘ (0 : V)
  let u1 := t ‘ (1 : V)
  let v1 := internalSetTermShift u1
  let R := internalSetBoundedPrefixSubst X n (![1, 0] : Fin 2 → Fin 2) p
  let Q := internalSetMembershipBex v1 R
  have h0 : IsInternalSetTerm X n u0 := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (2 : V))))
  have h1 : IsInternalSetTerm X n u1 := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (1 : V) ∈ (2 : V))))
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx
  have hu0 := h0.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hu1 := h1.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hv1 := internalSetTermShift_mem_cumulativeHierarchy_omega hu1
  have hR := internalSetBoundedPrefixSubst_mem_cumulativeHierarchy_omega
    (![1, 0] : Fin 2 → Fin 2) hX h0.1 hp
  have hQ := internalSetMembershipBex_mem_cumulativeHierarchy_omega hv1 hR
  have hy := internalSetMembershipBex_mem_cumulativeHierarchy_omega hu0 hQ
  have hz := mem_cumulativeHierarchy_omega_of_mem_omega (zero_mem_ω (V := V))
  have ho := mem_cumulativeHierarchy_omega_of_mem_omega (one_mem_ω (V := V))
  obtain ⟨WS, hWS, hAcceptS⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness hu1
  obtain ⟨WP, hWP, hAcceptP⟩ := exists_hf_boundedInternalSetPrefixSubstitutionWitness
    (![1, 0] : Fin 2 → Fin 2) hX h0.1 hp
  obtain ⟨WI, hWI, hAcceptI⟩ := exists_hf_boundedInternalSetMembershipBexWitness hv1 hR
  obtain ⟨WO, hWO, hAcceptO⟩ := exists_hf_boundedInternalSetMembershipBexWitness hu0 hQ
  let values : Fin 11 → V := ![0, 1, u0, u1, v1, R, Q, WS, WP, WI, WO]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hz, ho, hu0, hu1, hv1, hR, hQ, hWS, hWP, hWI, hWO, fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hMem (i : Fin 11) : values i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨hy, C, higher_rows_finite_hf values hValues,
    (eval_boundedInternalGodelProductRowsEnumerationWitness_iff _).mpr
      ⟨0, hMem 0, 1, hMem 1, u0, hMem 2, u1, hMem 3, v1, hMem 4, R, hMem 5, Q, hMem 6,
        WS, hMem 7, WP, hMem 8, WI, hMem 9, WO, hMem 10, rfl, rfl, rfl, rfl, hAcceptS, hAcceptP,
          hAcceptI, hAcceptO⟩⟩

theorem exists_hf_boundedInternalSetTripleRowsEnumerationWitness {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 3 n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetTripleRowsEnumeration X n t p, X, n, t, p, C]
        boundedInternalSetTripleRowsEnumerationWitness :=
          (internalSetTripleRowsEnumeration_complete hX ht hp).2

theorem exists_hf_boundedInternalGodelProductRowsEnumerationWitness {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelProductRowsEnumeration X n t p, X, n, t, p, C]
        boundedInternalGodelProductRowsEnumerationWitness :=
          (internalGodelProductRowsEnumeration_complete hX ht hp).2

theorem internalSetTripleRowsEnumeration_eq_iff_hf_bounded_certificate {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (internalSetNativeContext 3 n) p) (y : V) :
    y = internalSetTripleRowsEnumeration X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, t, p, C] boundedInternalSetTripleRowsEnumerationWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetTripleRowsEnumerationWitness hX ht hp
  · rintro ⟨C, _hC, h⟩
    exact boundedInternalSetTripleRowsEnumerationWitness_sound h

theorem internalGodelProductRowsEnumeration_eq_iff_hf_bounded_certificate {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalSetFormula X (internalSetNativeContext 2 n) p) (y : V) :
    y = internalGodelProductRowsEnumeration X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, t, p, C] boundedInternalGodelProductRowsEnumerationWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelProductRowsEnumerationWitness hX ht hp
  · rintro ⟨C, _hC, h⟩
    exact boundedInternalGodelProductRowsEnumerationWitness_sound h

end
end FFL.FirstOrder.SetTheory
