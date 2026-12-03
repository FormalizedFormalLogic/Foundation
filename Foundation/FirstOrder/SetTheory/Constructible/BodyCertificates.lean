module

public import Foundation.FirstOrder.SetTheory.Constructible.BoundedFunctions
public import Foundation.FirstOrder.SetTheory.Constructible.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Constructible.DeterministicEnumeration
public import Foundation.FirstOrder.SetTheory.Constructible.TermCertificates
public import Foundation.FirstOrder.SetTheory.Constructible.TruthVerification
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.BoundedOps
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Mathlib.Tactic.FinCases

/-!
# Bounded Template, Body Instantiation, and Lift Certificates

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetBoundedTemplateCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- A native finite map is checked through its actual range and the
native term predicate, without naming the possibly infinite set of terms.
Arguments b, K, R, X, n. -/
def boundedInternalSetTemplateTermMap : Semisentence ℒₛₑₜ 5 :=
  boundedRangeGraph #2 #0 ⋏
    (boundedFunctionGraph #0 #1 #2 ⋏
      membershipBall #2 (boundedInternalSetTermGraph #4 #5 #0))

theorem boundedInternalSetTemplateTermMap_membershipBounded :
    IsMembershipBounded boundedInternalSetTemplateTermMap :=
  .and (boundedRangeGraph_membershipBounded _ _)
    (.and (boundedFunctionGraph_membershipBounded _ _ _)
      (.ball #2 (boundedInternalSetTermGraph_membershipBounded _ _ _)))

/-- Fixed-template instantiation with a supplied native term map.
Arguments y, X, n, b, W; all seven packing auxiliaries and all eight sparse
substitution auxiliaries are membership-bounded by W. -/
def boundedInternalSetTemplateInstantiationWitness {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (membershipBex #8 (membershipBex #9 (membershipBex #10
      (boundedNaturalGraph #9 ⋏
        (boundedNumeralGraph k #6 ⋏
          (boundedInternalSetTemplateTermMap.subst ![#10, #6, #5, #8, #9] ⋏
            (boundedNumeralGraph 0 #4 ⋏
              (boundedSetCodeExprGraph (setFormulaCodeExpr φ) #3 ⋏
                (boundedKPairGraph #2 #10 #4 ⋏
                  (boundedKPairGraph #1 #9 #2 ⋏
                    (boundedKPairGraph #0 #8 #1 ⋏
                      boundedInternalSetSubstContainerWitness.subst ![#7, #0, #3, #4,
                        #11]))))))))))))))

theorem boundedInternalSetTemplateInstantiationWitness_membershipBounded {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) :
    IsMembershipBounded (boundedInternalSetTemplateInstantiationWitness φ) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10
    (.and (boundedNaturalGraph_membershipBounded _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedInternalSetTemplateTermMap_membershipBounded.subst _)
          (.and (boundedNumeralGraph_membershipBounded _ _)
            (.and (boundedSetCodeExprGraph_membershipBounded _ _)
              (.and (boundedKPairGraph_membershipBounded _ _ _)
                (.and (boundedKPairGraph_membershipBounded _ _ _)
                  (.and (boundedKPairGraph_membershipBounded _ _ _)
                    (boundedInternalSetSubstContainerWitness_membershipBounded.subst
                      _)))))))))))))))

/-- Only the container is existentially supplied. Its checking matrix
is literally bounded, rather than a semantic correctness specification. -/
def internalSetTemplateInstantiationVerifier {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) : Semisentence ℒₛₑₜ 4 :=
  ∃¹ (boundedInternalSetTemplateInstantiationWitness φ).subst ![#1, #2, #3, #4, #0]

theorem internalSetTemplateInstantiationVerifier_sigmaOne {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) :
    IsLevyFormula 𝚺 1 (internalSetTemplateInstantiationVerifier φ) :=
  (IsLevyFormula.of_bounded 𝚷
    ((boundedInternalSetTemplateInstantiationWitness_membershipBounded φ).subst _)).sigma

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] in
private theorem p0_val_terms_cons {ξ : Type*} {n l : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (v : Fin l → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).val e ε) =
      (t.val e ε :> fun i ↦ (v i).val e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] in
private theorem p0_val_terms_nil {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    (fun i : Fin 0 ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).val e ε) = ![] := by
  funext i
  exact Fin.elim0 i

@[simp] theorem eval_boundedInternalSetTemplateTermMap_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetTemplateTermMap ↔
      e 2 = range (e 0) ∧ e 0 ∈ (e 2) ^ (e 1) ∧
        ∀ t ∈ e 2, IsInternalSetTerm (e 3) (e 4) t := by
  simp [boundedInternalSetTemplateTermMap, eval_boundedRangeGraph_iff,
    eval_boundedFunctionGraph_iff, eval_boundedInternalSetTermGraph_iff]

theorem boundedInternalSetTemplateTermMap_sound {b K R X n : V}
    (h : V ⊧/![b, K, R, X, n] boundedInternalSetTemplateTermMap) :
    b ∈ internalSetTerms X n ^ K := by
  obtain ⟨_hR, hb, hTerms⟩ := (eval_boundedInternalSetTemplateTermMap_iff _).mp h
  apply mem_function.intro
  · intro z hz
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hb z hz)
    exact kpair_mem_iff.mpr ⟨hi, mem_internalSetTerms.mpr (hTerms t ht)⟩
  · exact exists_unique_of_mem_function hb

theorem boundedInternalSetTemplateTermMap_complete {b K X n : V}
    (hb : b ∈ internalSetTerms X n ^ K) :
    V ⊧/![b, K, range b, X, n] boundedInternalSetTemplateTermMap := by
  apply (eval_boundedInternalSetTemplateTermMap_iff _).mpr
  refine ⟨rfl, ?_, ?_⟩
  · simpa only [Matrix.cons_val, domain_eq_of_mem_function hb] using
      (IsFunction.of_mem hb).mem_function
  · intro t ht
    exact mem_internalSetTerms.mp (range_subset_of_mem_function hb t ht)

@[simp] theorem eval_boundedInternalSetTemplateInstantiationWitness_iff {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetTemplateInstantiationWitness φ) ↔
      ∃ K ∈ e 4, ∃ R ∈ e 4, ∃ z ∈ e 4, ∃ P ∈ e 4,
        ∃ u ∈ e 4, ∃ v ∈ e 4, ∃ s ∈ e 4,
          e 2 ∈ (ω : V) ∧ K = (k : V) ∧
          (V ⊧/![e 3, K, R, e 1, e 2] boundedInternalSetTemplateTermMap) ∧
          z = ∅ ∧ P = SetSyntaxQuotation.quoteSetSemisentence φ ∧
          u = ⟨e 3, z⟩ₖ ∧ v = ⟨e 2, u⟩ₖ ∧ s = ⟨e 1, v⟩ₖ ∧
          (V ⊧/![e 0, s, P, z, e 4] boundedInternalSetSubstContainerWitness) := by
  have hMap (ρ : Fin 12 → V) :
      V ⊧/ρ (boundedInternalSetTemplateTermMap.subst ![#10, #6, #5, #8, #9]) ↔
        V ⊧/![ρ 10, ρ 6, ρ 5, ρ 8, ρ 9] boundedInternalSetTemplateTermMap := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#10, #6, #5, #8, #9] : Fin 5 → Semiterm ℒₛₑₜ Empty 12) =
      ![ρ 10, ρ 6, ρ 5, ρ 8, ρ 9] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hSubst (ρ : Fin 12 → V) :
      V ⊧/ρ (boundedInternalSetSubstContainerWitness.subst ![#7, #0, #3, #4, #11]) ↔
        V ⊧/![ρ 7, ρ 0, ρ 3, ρ 4, ρ 11] boundedInternalSetSubstContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#7, #0, #3, #4, #11] : Fin 5 → Semiterm ℒₛₑₜ Empty 12) =
      ![ρ 7, ρ 0, ρ 3, ρ 4, ρ 11] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp [-Defined.eval_iff, boundedInternalSetTemplateInstantiationWitness,
    eval_boundedNaturalGraph_iff,
    eval_boundedNumeralGraph_iff, eval_boundedSetCodeExprGraph_iff, value_setFormulaCodeExpr,
    eval_boundedKPairGraph_iff, hMap, hSubst, zero_def,
    -eval_boundedInternalSetTemplateTermMap_iff]


/-- The underlying deterministic syntax construction takes a native term
map, so the target bound context is not restricted to an external arity. -/
noncomputable def internalSetBoundedTemplateInstance {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) (X n b : V) : V :=
  internalSetSubst X n b ∅ (SetSyntaxQuotation.quoteSetSemisentence φ)

theorem internalSetBoundedTemplateInstance_definable {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) :
    ℒₛₑₜ-function₃[V] (internalSetBoundedTemplateInstance φ : V → V → V → V) :=
  Language.DefinableFunction₅.comp (F := internalSetSubst)
    (.projection 0) (.projection 1) (.projection 2)
    (.const (∅ : V)) (.const (SetSyntaxQuotation.quoteSetSemisentence φ))

theorem internalSetBoundedTemplateInstance_bounded {k : ℕ}
    {φ : Semisentence ℒₛₑₜ k} (hφ : IsMembershipBounded φ) {X n b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms X n ^ (k : V)) :
    IsInternalBoundedFormula X n (internalSetBoundedTemplateInstance φ X n b) :=
  (isInternalBoundedFormula_quoteSetSemisentence hφ (∅ : V)).subst hn hb
    (IsInternalAssignment.empty (internalSetTerms X n)).2

/-- Exact agreement with the existing fixed-template instantiation.
No replacement definition or semantic choice is introduced. -/
theorem internalSetBoundedInstantiateFormula_eq_templateInstance {k : ℕ}
    (X n : V) (φ : Semisentence ℒₛₑₜ k) (t : Fin k → V) :
    internalSetBoundedInstantiateFormula X n φ t =
      internalSetBoundedTemplateInstance φ X n
        (quoteInternalAssignment (internalSetTerms X n) t) := rfl

theorem boundedInternalSetTemplateInstantiationWitness_sound {k : ℕ}
    {φ : Semisentence ℒₛₑₜ k} {y X n b W : V}
    (h : V ⊧/![y, X, n, b, W] (boundedInternalSetTemplateInstantiationWitness φ)) :
    X ∈ cumulativeHierarchy (ω : V) ∧ n ∈ (ω : V) ∧
      b ∈ internalSetTerms X n ^ (k : V) ∧
      y = internalSetBoundedTemplateInstance φ X n b := by
  obtain ⟨K, _hK, R, _hR, z, _hz, P, _hP, u, _hu, v, _hv, s, _hs, hn, rfl, hMap, rfl, rfl, rfl,
    rfl, rfl, hSubst⟩ :=
    (eval_boundedInternalSetTemplateInstantiationWitness_iff φ _).mp h
  obtain ⟨a, _ha, A, _hA, B, _hB, U, _hU, c, _hc, D, _hD, E, _hE, g, _hg, hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff _).mp hSubst
  have hResult := boundedInternalSetSubstWitness_sound hBody
  have hSeedHF : (⟨X, ⟨n, ⟨b, (∅ : V)⟩ₖ⟩ₖ⟩ₖ : V) ∈ cumulativeHierarchy (ω : V) := hResult.1
  have hXHF : X ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hSeedHF
  refine ⟨hXHF, hn,
    boundedInternalSetTemplateTermMap_sound hMap, ?_⟩
  simpa only [Matrix.cons_val,
    internalSetBoundedTemplateInstance, internalSetSubst, internalSetSubstAt,
    zero_def] using hResult.2.2.2

private theorem template_map_hf {k : ℕ} {X n b : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hb : b ∈ internalSetTerms X n ^ (k : V)) :
    b ∈ cumulativeHierarchy (ω : V) ∧ range b ∈ cumulativeHierarchy (ω : V) := by
  have hD : domain b ∈ cumulativeHierarchy (ω : V) := by
    rw [domain_eq_of_mem_function hb]
    exact mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω k)
  have hFinite := isFinite_of_mem_cumulativeHierarchy_omega hD
  have hValues (i : V) (hi : i ∈ domain b) : b ‘ i ∈ cumulativeHierarchy (ω : V) := by
    have hiK : i ∈ (k : V) := domain_eq_of_mem_function hb ▸ hi
    have hTerm := range_subset_of_mem_function hb _ (value_mem_range hb hiK)
    exact (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive
      (internalSetTerms X n)
      (internalSetTerms_mem_cumulativeHierarchy_omega hX
        (mem_cumulativeHierarchy_omega_of_mem_omega hn)) _ hTerm
  exact ⟨(IsFunction.of_mem hb).mem_cumulativeHierarchy_of_finite_domain
      isLimitOrdinal_omega hD hFinite hValues,
    (IsFunction.of_mem hb).range_mem_cumulativeHierarchy_of_finite_domain
      isLimitOrdinal_omega hFinite hValues⟩

/-- Actual HF witnesses exist under the explicit HF target-name-set
premise inherited from the existing sparse substitution checker. Mere
pointwise HF membership of the names is not substituted for this premise. -/
theorem exists_hf_boundedInternalSetTemplateInstantiationWitness {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) {X n b : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hb : b ∈ internalSetTerms X n ^ (k : V)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBoundedTemplateInstance φ X n b, X, n, b, W]
        (boundedInternalSetTemplateInstantiationWitness φ) := by
  let K : V := k
  let R := range b
  let z : V := ∅
  let P := SetSyntaxQuotation.quoteSetSemisentence (V := V) φ
  let u : V := ⟨b, z⟩ₖ
  let v : V := ⟨n, u⟩ₖ
  let s : V := ⟨X, v⟩ₖ
  have hK : K ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω k)
  have hR : R ∈ cumulativeHierarchy (ω : V) := (template_map_hf hX hn hb).2
  have hz : z ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hP : P ∈ cumulativeHierarchy (ω : V) := by
    change SetSyntaxQuotation.quoteSetSemisentence φ ∈ cumulativeHierarchy (ω : V)
    rw [← value_setFormulaCodeExpr φ]
    exact (setFormulaCodeExpr φ).value_mem_cumulativeHierarchy_omega
  have hu : u ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy (template_map_hf hX hn hb).1 hz
  have hv : v ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega hn) hu
  have hs : s ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hX hv
  obtain ⟨a, ha, A, hA, B, hB, U, hU, c, hc, D, hD, E, hE, g, hg, hSubst⟩ :=
    exists_hf_boundedInternalSetSubstWitness hs hP zero_mem_ω
  let values : Fin 15 → V := ![K, R, z, P, u, v, s, a, A, B, U, c, D, E, g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hK, hR, hz, hP, hu, hv, hs, ha, hA, hB, hU, hc, hD, hE, hg, fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 15) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  refine ⟨W, hW, (eval_boundedInternalSetTemplateInstantiationWitness_iff φ _).mpr
    ⟨K, hMem 0, R, hMem 1, z, hMem 2, P, hMem 3, u, hMem 4, v, hMem 5, s, hMem 6,
      hn, rfl, boundedInternalSetTemplateTermMap_complete hb, rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
  apply (eval_boundedInternalSetSubstContainerWitness_iff _).mpr
  refine ⟨a, hMem 7, A, hMem 8, B, hMem 9, U, hMem 10, c, hMem 11, D, hMem 12, E, hMem 13, g,
    hMem 14, ?_⟩
  simpa only [Matrix.cons_val,
    internalSetBoundedTemplateInstance, internalSetSubst, internalSetSubstAt,
    s, v, u, z, P, zero_def] using hSubst

@[simp] theorem eval_internalSetTemplateInstantiationVerifier_iff {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) (e : Fin 4 → V) :
    V ⊧/e (internalSetTemplateInstantiationVerifier φ) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ (ω : V) ∧
        e 3 ∈ internalSetTerms (e 1) (e 2) ^ (k : V) ∧
        e 0 = internalSetBoundedTemplateInstance φ (e 1) (e 2) (e 3) := by
  have hShape : V ⊧/e (internalSetTemplateInstantiationVerifier φ) ↔
      ∃ W, V ⊧/![e 0, e 1, e 2, e 3, W] (boundedInternalSetTemplateInstantiationWitness φ) := by
    simp [internalSetTemplateInstantiationVerifier, Semiformula.eval_substs, closedSetTermIndex]
  rw [hShape]
  constructor
  · rintro ⟨W, h⟩
    exact boundedInternalSetTemplateInstantiationWitness_sound h
  · rintro ⟨hX, hn, hb, hy⟩
    obtain ⟨W, _hW, h⟩ := exists_hf_boundedInternalSetTemplateInstantiationWitness φ hX hn hb
    exact ⟨W, hy.symm ▸ h⟩


/-- Shared-container growth preserves the literal checker. This is the
support rule needed when composing finite syntax-production steps. -/
theorem boundedInternalSetTemplateInstantiationWitness_mono_support {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) {y X n b W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y, X, n, b, W] (boundedInternalSetTemplateInstantiationWitness φ)) :
    V ⊧/![y, X, n, b, D] (boundedInternalSetTemplateInstantiationWitness φ) := by
  obtain ⟨K, hK, R, hR, z, hz, P, hP, u, hu, v, hv, s, hs,
      hn, hKEq, hMap, hzEq, hPEq, huEq, hvEq, hsEq, hSubst⟩ :=
    (eval_boundedInternalSetTemplateInstantiationWitness_iff φ _).mp h
  exact (eval_boundedInternalSetTemplateInstantiationWitness_iff φ _).mpr
    ⟨K, hWD _ hK, R, hWD _ hR, z, hWD _ hz, P, hWD _ hP, u, hWD _ hu, v, hWD _ hv, s, hWD _ hs,
      hn, hKEq, hMap, hzEq, hPEq, huEq, hvEq, hsEq,
      boundedInternalSetSubstContainerWitness_mono_support hWD hSubst⟩

/-- Output HF membership is actual native syntax membership, not a
claim that an unbounded graph is locally absolute. -/
theorem internalSetBoundedTemplateInstance_mem_cumulativeHierarchy_omega {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) {X n b : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hb : b ∈ internalSetTerms X n ^ (k : V)) :
    internalSetBoundedTemplateInstance φ X n b ∈ cumulativeHierarchy (ω : V) := by
  apply internalSetSubst_mem_cumulativeHierarchy_omega hX
    (mem_cumulativeHierarchy_omega_of_mem_omega hn) (template_map_hf hX hn hb).1
    isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  rw [← value_setFormulaCodeExpr φ]
  exact (setFormulaCodeExpr φ).value_mem_cumulativeHierarchy_omega

theorem boundedInternalSetTemplateInstantiationWitness_sound_of_quote {k : ℕ}
    {φ : Semisentence ℒₛₑₜ k} {y X n W : V} {t : Fin k → V}
    (h : V ⊧/![y, X, n, quoteInternalAssignment (internalSetTerms X n) t, W]
      (boundedInternalSetTemplateInstantiationWitness φ)) :
    y = internalSetBoundedInstantiateFormula X n φ t := by
  exact (boundedInternalSetTemplateInstantiationWitness_sound h).2.2.2.trans
    (internalSetBoundedInstantiateFormula_eq_templateInstance X n φ t).symm

/-- An accepted production of a fixed bounded predicate has its exact
ambient meaning over any transitive carrier with the original assignment.
The formula code itself need not belong to that carrier. -/
theorem internalSetEval_of_boundedTemplateInstantiationWitness {k : ℕ}
    {φ : Semisentence ℒₛₑₜ k} (hφ : IsMembershipBounded φ)
    {y X n W A ε v : V} {t : Fin k → V}
    (h : V ⊧/![y, X, n, quoteInternalAssignment (internalSetTerms X n) t, W]
      (boundedInternalSetTemplateInstantiationWitness φ))
    (hA : IsTransitive A) (ht : ∀ i, IsInternalSetTerm X n (t i))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v y ↔
      Semiformula.Eval (M := V) (fun i ↦ internalSetTermValue ε v (t i)) Empty.elim φ := by
  rw [boundedInternalSetTemplateInstantiationWitness_sound_of_quote h]
  exact internalSetEval_boundedInstantiateFormula hA hφ ht hε hv

/-- Local upward soundness uses only literal bounded-matrix transfer,
not a Sigma-one absoluteness theorem for an arbitrary structure. -/
theorem evalInSet_internalSetTemplateInstantiationVerifier_sound {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) {M : V} (hM : IsTransitive M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetTemplateInstantiationVerifier φ) →
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ (ω : V) ∧
        e 3 ∈ internalSetTerms (e 1) (e 2) ^ (k : V) ∧
        e 0 = internalSetBoundedTemplateInstance φ (e 1) (e 2) (e 3) := by
  intro h
  simp only [internalSetTemplateInstantiationVerifier, evalInSet_exs_iff] at h
  obtain ⟨W, hW, hBody⟩ := h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hBounded := (boundedInternalSetTemplateInstantiationWitness_membershipBounded φ).subst
    (![#1, #2, #3, #4, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
    (fun i ↦ nomatch i)).mp hBody
  apply (eval_internalSetTemplateInstantiationVerifier_iff φ e).mp
  simp only [internalSetTemplateInstantiationVerifier, Semiformula.eval_ex]
  exact ⟨W, hActual⟩

/-- Actual HF certificate containers give exact local verification in
any transitive carrier containing HF by inclusion. The stronger HF premise
on the whole target name set remains explicit in the right-hand side. -/
theorem evalInSet_internalSetTemplateInstantiationVerifier_of_hf_subset {k : ℕ}
    (φ : Semisentence ℒₛₑₜ k) {M : V} (hM : IsTransitive M)
    (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetTemplateInstantiationVerifier φ) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ (ω : V) ∧
        e 3 ∈ internalSetTerms (e 1) (e 2) ^ (k : V) ∧
        e 0 = internalSetBoundedTemplateInstance φ (e 1) (e 2) (e 3) := by
  constructor
  · exact evalInSet_internalSetTemplateInstantiationVerifier_sound φ hM e he
  · rintro ⟨hX, hn, hb, hy⟩
    obtain ⟨W, hW, hAccept⟩ := exists_hf_boundedInternalSetTemplateInstantiationWitness φ hX hn hb
    have hActual : V ⊧/(W :> e)
        ((boundedInternalSetTemplateInstantiationWitness φ).subst ![#1, #2, #3, #4, #0]) := by
      rw [Semiformula.eval_substs]
      have hEnv : Semiterm.val (W :> e) Empty.elim ∘
          (![#1, #2, #3, #4, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5) =
          ![e 0, e 1, e 2, e 3, W] := by
        funext i
        fin_cases i <;> rfl
      rw [hEnv, hy]
      exact hAccept
    simp only [internalSetTemplateInstantiationVerifier, evalInSet_exs_iff]
    refine ⟨W, hHF _ hW, ?_⟩
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    exact (((boundedInternalSetTemplateInstantiationWitness_membershipBounded φ).subst
      _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
      (fun i ↦ nomatch i)).mpr hActual

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetCarrierTranslationCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- A support-free finite check for the atomic carrier rewrite. Only
syntax is examined; neither satisfaction nor the source structure occurs. -/
def boundedCarrierTranslationAtomOutput (negative : Bool) : Semisentence ℒₛₑₜ 5 :=
  (boundedTaggedKPairGraph 1 #3 #1 ⋏
    (((boundedNumeralGraph 0 #2 ⋏ boundedTaggedKPairGraph 1 #4 #1) ⋏
        boundedInternalSetConstantGraph (if negative then 3 else 2) #0) ⋎
      (∼(boundedNumeralGraph 0 #2 ⋏ boundedTaggedKPairGraph 1 #4 #1) ⋏
        boundedInternalSetConstantGraph (if negative then 2 else 3) #0))) ⋎
  (∼boundedTaggedKPairGraph 1 #3 #1 ⋏
    ((boundedTaggedKPairGraph 1 #4 #1 ⋏
      ((boundedNumeralGraph 1 #2 ⋏ boundedInternalSetConstantGraph (if negative then 3 else 2) #0) ⋎
        (∼boundedNumeralGraph 1 #2 ⋏ boundedInternalSetConstantGraph (if negative then 2 else 3)
          #0))) ⋎
      (∼boundedTaggedKPairGraph 1 #4 #1 ⋏
        boundedInternalSetAtomGraph (if negative then 1 else 0) #0 #2 #3 #4)))

theorem boundedCarrierTranslationAtomOutput_membershipBounded (negative : Bool) :
    IsMembershipBounded (boundedCarrierTranslationAtomOutput negative) :=
  .or (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
    (.or (.and (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedTaggedKPairGraph_membershipBounded _ _ _))
        (boundedInternalSetConstantGraph_membershipBounded _ _))
      (.and (IsMembershipBounded.and (boundedNumeralGraph_membershipBounded _ _)
        (boundedTaggedKPairGraph_membershipBounded _ _ _)).neg
          (boundedInternalSetConstantGraph_membershipBounded _ _))))
    (.and (boundedTaggedKPairGraph_membershipBounded _ _ _).neg
      (.or (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
        (.or (.and (boundedNumeralGraph_membershipBounded _ _)
          (boundedInternalSetConstantGraph_membershipBounded _ _))
          (.and (boundedNumeralGraph_membershipBounded _ _).neg
            (boundedInternalSetConstantGraph_membershipBounded _ _))))
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _).neg
          (boundedInternalSetAtomGraph_membershipBounded _ _ _ _ _))))

/-- Local production arguments are k,C,U,W,H,n,p,q. The parse support
bounds source payloads; the range bounds translated child formulas. -/
def boundedCarrierTranslationAtomicClause (negative : Bool) : Semisentence ℒₛₑₜ 8 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4
    (boundedInternalSetAtomGraph (if negative then 1 else 0) #9 #2 #1 #0 ⋏
      (boundedCarrierTranslationAtomOutput negative).subst ![#10, #3, #2, #1, #0])))

theorem boundedCarrierTranslationAtomicClause_membershipBounded (negative : Bool) :
    IsMembershipBounded (boundedCarrierTranslationAtomicClause negative) :=
  .bex #2 (.bex #3 (.bex #4 (.and (boundedInternalSetAtomGraph_membershipBounded _ _ _ _ _)
    ((boundedCarrierTranslationAtomOutput_membershipBounded negative).subst _))))

def boundedCarrierTranslationBinaryClause (disj : Bool) : Semisentence ℒₛₑₜ 8 :=
  membershipBex #2 (membershipBex #3 (membershipBex #5 (membershipBex #6
    (boundedInternalSetBinaryGraph (if disj then 5 else 4) #10 #3 #2 ⋏
      (boundedNativeAssignmentTruthLookup.subst ![#8, #5, #9, #3, #1] ⋏
        (boundedNativeAssignmentTruthLookup.subst ![#8, #5, #9, #2, #0] ⋏
          boundedInternalSetBinaryGraph (if disj then 5 else 4) #11 #1 #0))))))

theorem boundedCarrierTranslationBinaryClause_membershipBounded (disj : Bool) :
    IsMembershipBounded (boundedCarrierTranslationBinaryClause disj) :=
  .bex #2 (.bex #3 (.bex #5 (.bex #6
    (.and (boundedInternalSetBinaryGraph_membershipBounded _ _ _ _)
      (.and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _)
        (.and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _)
          (boundedInternalSetBinaryGraph_membershipBounded _ _ _ _)))))))

def boundedCarrierTranslationUnaryClause (exs : Bool) : Semisentence ℒₛₑₜ 8 :=
  membershipBex #2 (membershipBex #3 (membershipBex #5
    (boundedTaggedKPairGraph (if exs then 7 else 6) #9 #2 ⋏
      (boundedInsertGraph #1 #8 #8 ⋏
        (boundedNativeAssignmentTruthLookup.subst ![#7, #4, #1, #2, #0] ⋏
          boundedTaggedKPairGraph (if exs then 7 else 6) #10 #0)))))

theorem boundedCarrierTranslationUnaryClause_membershipBounded (exs : Bool) :
    IsMembershipBounded (boundedCarrierTranslationUnaryClause exs) :=
  .bex #2 (.bex #3 (.bex #5
    (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _)
          (boundedTaggedKPairGraph_membershipBounded _ _ _))))))

def boundedCarrierTranslationClause : Semisentence ℒₛₑₜ 8 :=
  boundedCarrierTranslationAtomicClause false ⋎ boundedCarrierTranslationAtomicClause true ⋎
    (boundedInternalSetVerumGraph #6 ⋏ boundedInternalSetVerumGraph #7) ⋎
    (boundedInternalSetFalsumGraph #6 ⋏ boundedInternalSetFalsumGraph #7) ⋎
    boundedCarrierTranslationBinaryClause false ⋎ boundedCarrierTranslationBinaryClause true ⋎
    boundedCarrierTranslationUnaryClause false ⋎ boundedCarrierTranslationUnaryClause true

theorem boundedCarrierTranslationClause_membershipBounded :
    IsMembershipBounded boundedCarrierTranslationClause :=
  .or (boundedCarrierTranslationAtomicClause_membershipBounded false)
    (.or (boundedCarrierTranslationAtomicClause_membershipBounded true)
      (.or (.and (boundedInternalSetVerumGraph_membershipBounded _)
        (boundedInternalSetVerumGraph_membershipBounded _))
        (.or (.and (boundedInternalSetFalsumGraph_membershipBounded _)
          (boundedInternalSetFalsumGraph_membershipBounded _))
          (.or (boundedCarrierTranslationBinaryClause_membershipBounded false)
            (.or (boundedCarrierTranslationBinaryClause_membershipBounded true)
              (.or (boundedCarrierTranslationUnaryClause_membershipBounded false)
                (boundedCarrierTranslationUnaryClause_membershipBounded true)))))))

/-- A literal bounded syntax-production checker. Arguments k,F,C,U,H,W.
The parser and every translated child are checked as actual graph rows. -/
def boundedInternalSetCarrierTranslationCertificate : Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetFormulaCertificate.subst ![#1, #2, #3] ⋏
    (boundedFunctionGraph #4 #2 #5 ⋏
      membershipBall #3 (membershipBall #4 (membershipBall #7
        (boundedNativeAssignmentTruthLookup.subst ![#7, #5, #2, #1, #0] 🡒
          boundedCarrierTranslationClause.subst ![#3, #5, #6, #8, #7, #2, #1, #0]))))

theorem boundedInternalSetCarrierTranslationCertificate_membershipBounded :
    IsMembershipBounded boundedInternalSetCarrierTranslationCertificate := by
  refine .and (boundedInternalSetFormulaCertificate_membershipBounded.subst _) ?_
  refine .and (boundedFunctionGraph_membershipBounded _ _ _) ?_
  exact .ball #3 (.ball #4 (.ball #7
    ((boundedNativeAssignmentTruthLookup_membershipBounded.subst _).imp
      (boundedCarrierTranslationClause_membershipBounded.subst _))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Raw supported production equations. This is a syntactic relation:
it never quantifies over structures, assignments, or truth values. -/
def InternalSetCarrierTranslationClause (k C U W H n p q : V) : Prop :=
  (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U, p = internalSetRel r t u ∧ q = internalCarrierAtom k r t u) ∨
  (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U, p = internalSetNRel r t u ∧ q = internalCarrierNAtom k r t u) ∨
  (p = internalSetVerum ∧ q = internalSetVerum) ∨
  (p = internalSetFalsum ∧ q = internalSetFalsum) ∨
  (∃ a ∈ U, ∃ b ∈ U, ∃ r ∈ W, ∃ s ∈ W, p = internalSetAnd a b ∧
    NativeAssignmentTruthLookup H C n a r ∧ NativeAssignmentTruthLookup H C n b s ∧
      q = internalSetAnd r s) ∨
  (∃ a ∈ U, ∃ b ∈ U, ∃ r ∈ W, ∃ s ∈ W, p = internalSetOr a b ∧
    NativeAssignmentTruthLookup H C n a r ∧ NativeAssignmentTruthLookup H C n b s ∧
      q = internalSetOr r s) ∨
  (∃ a ∈ U, ∃ N ∈ U, ∃ r ∈ W, p = internalSetAll a ∧ N = succ n ∧
    NativeAssignmentTruthLookup H C N a r ∧ q = internalSetAll r) ∨
  (∃ a ∈ U, ∃ N ∈ U, ∃ r ∈ W, p = internalSetExs a ∧ N = succ n ∧
    NativeAssignmentTruthLookup H C N a r ∧ q = internalSetExs r)

def IsInternalSetCarrierTranslationCertificate (k F C U H W : V) : Prop :=
  IsSupportedInternalSetFormulaCertificate F C U ∧ H ∈ W ^ C ∧
    ∀ n ∈ U, ∀ p ∈ U, ∀ q ∈ W, NativeAssignmentTruthLookup H C n p q →
      InternalSetCarrierTranslationClause k C U W H n p q

omit [Nonempty V] in
private theorem p1_val_terms_cons {ξ : Type*} {n l : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (v : Fin l → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).val e ε) =
      (t.val e ε :> fun i ↦ (v i).val e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] in
private theorem p1_val_terms_nil {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    (fun i : Fin 0 ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).val e ε) = ![] := by
  funext i
  exact Fin.elim0 i

@[simp] theorem eval_boundedCarrierTranslationAtomOutput_iff (negative : Bool) (e : Fin 5 → V) :
    V ⊧/e (boundedCarrierTranslationAtomOutput negative) ↔
      e 0 = (if negative then internalCarrierNAtom (e 1) (e 2) (e 3) (e 4)
        else internalCarrierAtom (e 1) (e 2) (e 3) (e 4)) := by
  cases negative <;>
    simp [boundedCarrierTranslationAtomOutput, eval_boundedTaggedKPairGraph_iff,
      eval_boundedNumeralGraph_iff, eval_boundedInternalSetConstantGraph_iff,
      eval_boundedInternalSetAtomGraph_iff]
  all_goals
    simp only [internalSetFvar, internalCarrierAtom, internalCarrierNAtom,
      internalSetVerum, internalSetFalsum, internalSetRel, internalSetNRel]
    by_cases h3 : e 3 = ⟨(1 : V), e 1⟩ₖ <;>
    by_cases h4 : e 4 = ⟨(1 : V), e 1⟩ₖ <;>
    by_cases h20 : e 2 = (0 : V) <;>
    by_cases h21 : e 2 = (1 : V) <;>
    simp_all

@[simp] private theorem eval_atomic (negative : Bool) (e : Fin 8 → V) :
    V ⊧/e (boundedCarrierTranslationAtomicClause negative) ↔
      ∃ r ∈ e 2, ∃ t ∈ e 2, ∃ u ∈ e 2,
        e 6 = (if negative then internalSetNRel r t u else internalSetRel r t u) ∧
        e 7 = (if negative then internalCarrierNAtom (e 0) r t u
          else internalCarrierAtom (e 0) r t u) := by
  cases negative <;>
    simp [boundedCarrierTranslationAtomicClause, eval_boundedInternalSetAtomGraph_iff,
      Semiformula.eval_substs, closedSetTermIndex, internalSetRel, internalSetNRel]

@[simp] private theorem eval_binary (disj : Bool) (e : Fin 8 → V) :
    V ⊧/e (boundedCarrierTranslationBinaryClause disj) ↔
      ∃ a ∈ e 2, ∃ b ∈ e 2, ∃ r ∈ e 3, ∃ s ∈ e 3,
        e 6 = (if disj then internalSetOr a b else internalSetAnd a b) ∧
          NativeAssignmentTruthLookup (e 4) (e 1) (e 5) a r ∧
          NativeAssignmentTruthLookup (e 4) (e 1) (e 5) b s ∧
          e 7 = (if disj then internalSetOr r s else internalSetAnd r s) := by
  cases disj <;>
    simp [boundedCarrierTranslationBinaryClause, eval_boundedInternalSetBinaryGraph_iff,
      Semiformula.eval_substs, closedSetTermIndex, internalSetAnd, internalSetOr]

@[simp] private theorem eval_unary (exs : Bool) (e : Fin 8 → V) :
    V ⊧/e (boundedCarrierTranslationUnaryClause exs) ↔
      ∃ a ∈ e 2, ∃ N ∈ e 2, ∃ r ∈ e 3,
        e 6 = (if exs then internalSetExs a else internalSetAll a) ∧ N = succ (e 5) ∧
          NativeAssignmentTruthLookup (e 4) (e 1) N a r ∧
          e 7 = (if exs then internalSetExs r else internalSetAll r) := by
  cases exs <;>
    simp [boundedCarrierTranslationUnaryClause, eval_boundedTaggedKPairGraph_iff,
      eval_boundedInsertGraph_iff, SetTheory.succ, Semiformula.eval_substs, closedSetTermIndex,
      internalSetAll, internalSetExs]

@[simp] theorem eval_boundedCarrierTranslationClause_iff (e : Fin 8 → V) :
    V ⊧/e boundedCarrierTranslationClause ↔
      InternalSetCarrierTranslationClause (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) := by
  simp [boundedCarrierTranslationClause, InternalSetCarrierTranslationClause,
    eval_boundedInternalSetVerumGraph_iff, eval_boundedInternalSetFalsumGraph_iff]

@[simp] theorem eval_boundedInternalSetCarrierTranslationCertificate_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetCarrierTranslationCertificate ↔
      IsInternalSetCarrierTranslationCertificate (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) := by
  simp [boundedInternalSetCarrierTranslationCertificate, IsInternalSetCarrierTranslationCertificate,
    eval_boundedFunctionGraph_iff, Semiformula.eval_substs, closedSetTermIndex]



/-- Every accepted production row is the actual deterministic translation.
Soundness uses native definable rank induction, not external induction on
the purportedly finite graph. No HF assumption is needed here. -/
theorem IsInternalSetCarrierTranslationCertificate.correct {k F C U H W n p q : V}
    (h : IsInternalSetCarrierTranslationCertificate k F C U H W)
    (hLookup : NativeAssignmentTruthLookup H C n p q) :
    q = internalSetCarrierTranslation k p := by
  have hAll : ∀ p : V, True → ∀ n q,
      NativeAssignmentTruthLookup H C n p q → q = internalSetCarrierTranslation k p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ ∀ n q, NativeAssignmentTruthLookup H C n p q →
        q = internalSetCarrierTranslation k p) (by
          unfold NativeAssignmentTruthLookup
          zdef)
    intro p _ ih n q hRow
    have hBounds := h.1.root_bounds hRow.1
    have hq : q ∈ W := (mem_of_mem_functions h.2.1 hRow.2).2
    have hClause := h.2.2 n hBounds.1 p hBounds.2 q hq hRow
    rcases hClause with hR | hN | hT | hF | hA | hO | hU | hE
    · obtain ⟨r, _hr, t, _ht, u, _hu, rfl, rfl⟩ := hR
      exact (internalSetCarrierTranslation_rel k r t u).symm
    · obtain ⟨r, _hr, t, _ht, u, _hu, rfl, rfl⟩ := hN
      exact (internalSetCarrierTranslation_nrel k r t u).symm
    · obtain ⟨rfl, rfl⟩ := hT
      exact (internalSetCarrierTranslation_verum k).symm
    · obtain ⟨rfl, rfl⟩ := hF
      exact (internalSetCarrierTranslation_falsum k).symm
    · obtain ⟨a, _ha, b, _hb, r, _hr, s, _hs, rfl, ha, hb, rfl⟩ := hA
      rw [ih a trivial (rank_lt_internalSetAnd_left a b) n r ha,
        ih b trivial (rank_lt_internalSetAnd_right a b) n s hb,
        internalSetCarrierTranslation_and]
    · obtain ⟨a, _ha, b, _hb, r, _hr, s, _hs, rfl, ha, hb, rfl⟩ := hO
      rw [ih a trivial (rank_lt_internalSetOr_left a b) n r ha,
        ih b trivial (rank_lt_internalSetOr_right a b) n s hb,
        internalSetCarrierTranslation_or]
    · obtain ⟨a, _ha, N, _hN, r, _hr, rfl, rfl, ha, rfl⟩ := hU
      rw [ih a trivial (rank_lt_internalSetAll a) (succ n) r ha,
        internalSetCarrierTranslation_all]
    · obtain ⟨a, _ha, N, _hN, r, _hr, rfl, rfl, ha, rfl⟩ := hE
      rw [ih a trivial (rank_lt_internalSetExs a) (succ n) r ha,
        internalSetCarrierTranslation_exs]
  exact hAll p trivial n q hLookup

/-- The actual native translation family on supplied context/code keys. -/
noncomputable def internalSetCarrierTranslationFamily (k C : V) : V :=
  classFunctionRestriction (fun z ↦ internalSetCarrierTranslation k (kpair.π₂ z))
    (by zdef) C

@[simp] theorem kpair_mem_internalSetCarrierTranslationFamily_iff {k C z q : V} :
    ⟨z, q⟩ₖ ∈ internalSetCarrierTranslationFamily k C ↔
      z ∈ C ∧ q = internalSetCarrierTranslation k (kpair.π₂ z) :=
  kpair_mem_classFunctionRestriction

theorem internalSetCarrierTranslationFamily_mem_function (k C : V) :
    internalSetCarrierTranslationFamily k C ∈
      range (internalSetCarrierTranslationFamily k C) ^ C := by
  let G : V → V := fun z ↦ internalSetCarrierTranslation k (kpair.π₂ z)
  have hG : ℒₛₑₜ-function₁[V] G := by
    exact Language.DefinableFunction₂.comp (F := internalSetCarrierTranslation)
      (.const k) (by zdef)
  change classFunctionRestriction G hG C ∈ range (classFunctionRestriction G hG C) ^ C
  simpa only [domain_classFunctionRestriction] using
    (classFunctionRestriction.isFunction G hG C).mem_function

/-- Exact production completeness for the actual family. The source
parse certificate supplies all source bounds and all child obligations. -/
theorem internalSetCarrierTranslationFamily_satisfies_certificate {k F C U : V}
    (hParse : IsSupportedInternalSetFormulaCertificate F C U) :
    IsInternalSetCarrierTranslationCertificate k F C U
      (internalSetCarrierTranslationFamily k C)
      (range (internalSetCarrierTranslationFamily k C)) := by
  refine ⟨hParse, internalSetCarrierTranslationFamily_mem_function k C, ?_⟩
  intro n _hn p _hp q _hq hLookup
  have hq := (kpair_mem_internalSetCarrierTranslationFamily_iff.mp hLookup.2).2
  simp only [kpair.π₂_kpair] at hq
  subst q
  obtain ⟨m, _hm, s, _hs, he, hClause⟩ := hParse _ hLookup.1
  obtain ⟨rfl, rfl⟩ := kpair_iff.mp he
  have hChild {j a : V} (ha : (⟨j, a⟩ₖ : V) ∈ C) :
      internalSetCarrierTranslation k a ∈ range (internalSetCarrierTranslationFamily k C) ∧
        NativeAssignmentTruthLookup (internalSetCarrierTranslationFamily k C) C j a
          (internalSetCarrierTranslation k a) := by
    have hRow : (⟨(⟨j, a⟩ₖ : V), internalSetCarrierTranslation k a⟩ₖ : V) ∈
        internalSetCarrierTranslationFamily k C :=
      kpair_mem_internalSetCarrierTranslationFamily_iff.mpr ⟨ha, by simp⟩
    exact ⟨mem_range_of_kpair_mem hRow, ha, hRow⟩
  rcases hClause.2 with hR | hN | hT | hF | hA | hO | hU | hE
  · obtain ⟨r, hr, t, ht, u, hu, _hTwo, _hr, rfl, _ht, _hu⟩ := hR
    exact Or.inl ⟨r, hr, t, ht, u, hu, rfl, internalSetCarrierTranslation_rel k r t u⟩
  · obtain ⟨r, hr, t, ht, u, hu, _hTwo, _hr, rfl, _ht, _hu⟩ := hN
    exact Or.inr (Or.inl ⟨r, hr, t, ht, u, hu, rfl, internalSetCarrierTranslation_nrel k r t u⟩)
  · subst p
    exact Or.inr (Or.inr (Or.inl ⟨rfl, internalSetCarrierTranslation_verum k⟩))
  · subst p
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, internalSetCarrierTranslation_falsum k⟩)))
  · obtain ⟨a, ha, b, hb, rfl, hCa, hCb⟩ := hA
    right; right; right; right; left
    exact ⟨a, ha, b, hb, _, (hChild hCa).1, _, (hChild hCb).1, rfl,
      (hChild hCa).2, (hChild hCb).2, internalSetCarrierTranslation_and k a b⟩
  · obtain ⟨a, ha, b, hb, rfl, hCa, hCb⟩ := hO
    right; right; right; right; right; left
    exact ⟨a, ha, b, hb, _, (hChild hCa).1, _, (hChild hCb).1, rfl,
      (hChild hCa).2, (hChild hCb).2, internalSetCarrierTranslation_or k a b⟩
  · obtain ⟨a, ha, hN, rfl, hCa⟩ := hU
    right; right; right; right; right; right; left
    exact ⟨a, ha, succ n, hN, _, (hChild hCa).1, rfl, rfl, (hChild hCa).2,
      internalSetCarrierTranslation_all k a⟩
  · obtain ⟨a, ha, hN, rfl, hCa⟩ := hE
    right; right; right; right; right; right; right
    exact ⟨a, ha, succ n, hN, _, (hChild hCa).1, rfl, rfl, (hChild hCa).2,
      internalSetCarrierTranslation_exs k a⟩


/-- Native finiteness of the parsed key set gives an actual HF graph.
The distinguished name need not be HF; it is compared, never emitted. -/
theorem internalSetCarrierTranslationFamily_mem_cumulativeHierarchy_omega {k F C U : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : IsSupportedInternalSetFormulaCertificate F C U)
    (hF : F ⊆ cumulativeHierarchy (ω : V)) :
    internalSetCarrierTranslationFamily k C ∈ cumulativeHierarchy (ω : V) := by
  unfold internalSetCarrierTranslationFamily
  apply classFunctionRestriction_mem_cumulativeHierarchy_omega _ _ hC
  intro z hz
  obtain ⟨n, _hn, p, _hp, rfl, _hClause⟩ := hParse z hz
  have hValid := hParse.forget.formula hz
  have hUp : IsInternalSetFormula (insert k F) n p :=
    hValid.mono_free (by intro i hi; exact mem_insert.mpr (.inr hi))
  simpa only [kpair.π₂_kpair] using
    hUp.carrierTranslation_formula.mem_cumulativeHierarchy_omega_of_free_codes hF

theorem internalSetCarrierTranslationFamily_range_mem_cumulativeHierarchy_omega {k F C U : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hParse : IsSupportedInternalSetFormulaCertificate F C U)
    (hF : F ⊆ cumulativeHierarchy (ω : V)) :
    range (internalSetCarrierTranslationFamily k C) ∈ cumulativeHierarchy (ω : V) := by
  unfold internalSetCarrierTranslationFamily
  apply classFunctionRestriction_range_mem_cumulativeHierarchy_omega _ _ hC
  intro z hz
  obtain ⟨n, _hn, p, _hp, rfl, _hClause⟩ := hParse z hz
  have hValid := hParse.forget.formula hz
  have hUp : IsInternalSetFormula (insert k F) n p :=
    hValid.mono_free (by intro i hi; exact mem_insert.mpr (.inr hi))
  simpa only [kpair.π₂_kpair] using
    hUp.carrierTranslation_formula.mem_cumulativeHierarchy_omega_of_free_codes hF

/-- Root arguments q,k,F,n,p,C,U,H,W. All witnesses are syntactic
objects, not structure-dependent values or truth tables. -/
def boundedInternalSetCarrierTranslationRoot : Semisentence ℒₛₑₜ 9 :=
  boundedInternalSetCarrierTranslationCertificate.subst ![#1, #2, #5, #6, #7, #8] ⋏
    boundedNativeAssignmentTruthLookup.subst ![#7, #5, #3, #4, #0]

theorem boundedInternalSetCarrierTranslationRoot_membershipBounded :
    IsMembershipBounded boundedInternalSetCarrierTranslationRoot :=
  .and (boundedInternalSetCarrierTranslationCertificate_membershipBounded.subst _)
    (boundedNativeAssignmentTruthLookup_membershipBounded.subst _)

@[simp] theorem eval_boundedInternalSetCarrierTranslationRoot_iff (e : Fin 9 → V) :
    V ⊧/e boundedInternalSetCarrierTranslationRoot ↔
      IsInternalSetCarrierTranslationCertificate (e 1) (e 2) (e 5) (e 6) (e 7) (e 8) ∧
        NativeAssignmentTruthLookup (e 7) (e 5) (e 3) (e 4) (e 0) := by
  simp [boundedInternalSetCarrierTranslationRoot, Semiformula.eval_substs, closedSetTermIndex]

/-- All four actual compiler witnesses are HF when the source free-name
support is HF. No selection of a family of witnesses or Choice is used. -/
theorem IsInternalSetFormula.exists_hf_carrierTranslationRoot {k F n p : V}
    (hp : IsInternalSetFormula F n p) (hF : F ⊆ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
      ∃ H ∈ cumulativeHierarchy (ω : V), ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetCarrierTranslation k p, k, F, n, p, C, U, H, W]
          boundedInternalSetCarrierTranslationRoot := by
  obtain ⟨C, hC, U, hU, hParsing⟩ := hp.exists_hf_bounded_certificate_of_free_codes hF
  obtain ⟨hParse, hKey⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp hParsing
  refine ⟨C, hC, U, hU, internalSetCarrierTranslationFamily k C,
    internalSetCarrierTranslationFamily_mem_cumulativeHierarchy_omega hC hParse hF,
    range (internalSetCarrierTranslationFamily k C),
    internalSetCarrierTranslationFamily_range_mem_cumulativeHierarchy_omega hC hParse hF, ?_⟩
  apply (eval_boundedInternalSetCarrierTranslationRoot_iff _).mpr
  refine ⟨internalSetCarrierTranslationFamily_satisfies_certificate hParse, hKey, ?_⟩
  exact kpair_mem_internalSetCarrierTranslationFamily_iff.mpr ⟨hKey, by simp⟩

/-- A fixed four-witness compiler formula. Only the leading prefix is
unbounded; the syntax-production checking matrix is membership-bounded. -/
def internalSetCarrierTranslationVerifier : Semisentence ℒₛₑₜ 5 :=
  ∃¹ ∃¹ ∃¹ ∃¹
    boundedInternalSetCarrierTranslationRoot.subst ![#4, #5, #6, #7, #8, #3, #2, #1, #0]

theorem internalSetCarrierTranslationVerifier_sigmaOne :
    IsLevyFormula 𝚺 1 internalSetCarrierTranslationVerifier :=
  (IsLevyFormula.of_bounded 𝚷
    (boundedInternalSetCarrierTranslationRoot_membershipBounded.subst _)).sigma.exs.exs.exs

@[simp] theorem eval_internalSetCarrierTranslationVerifier_iff (e : Fin 5 → V) :
    V ⊧/e internalSetCarrierTranslationVerifier ↔
      IsInternalSetFormula (e 2) (e 3) (e 4) ∧ e 0 = internalSetCarrierTranslation (e 1) (e 4) := by
  have hShape : V ⊧/e internalSetCarrierTranslationVerifier ↔
      ∃ C U H W, IsInternalSetCarrierTranslationCertificate (e 1) (e 2) C U H W ∧
        NativeAssignmentTruthLookup H C (e 3) (e 4) (e 0) := by
    simp [internalSetCarrierTranslationVerifier, Semiformula.eval_ex,
      Semiformula.eval_substs, closedSetTermIndex]
  rw [hShape]
  constructor
  · rintro ⟨C, U, H, W, hCert, hRoot⟩
    exact ⟨hCert.1.forget.formula hRoot.1, hCert.correct hRoot⟩
  · rintro ⟨hp, hq⟩
    obtain ⟨C, U, hParsing⟩ := hp.exists_bounded_certificate
    obtain ⟨hParse, hKey⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp hParsing
    refine ⟨C, U, internalSetCarrierTranslationFamily (e 1) C,
      range (internalSetCarrierTranslationFamily (e 1) C),
      internalSetCarrierTranslationFamily_satisfies_certificate hParse, hKey, ?_⟩
    exact kpair_mem_internalSetCarrierTranslationFamily_iff.mpr
      ⟨hKey, by simp only [kpair.π₂_kpair]; exact hq⟩

/-- Structural local soundness transfers only the literal bounded
matrix. The transitive carrier need not satisfy ZF internally. -/
theorem evalInSet_internalSetCarrierTranslationVerifier_sound {M : V}
    (hM : IsTransitive M) (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalSetCarrierTranslationVerifier →
      IsInternalSetFormula (e 2) (e 3) (e 4) ∧ e 0 = internalSetCarrierTranslation (e 1) (e 4) := by
  intro h
  simp only [internalSetCarrierTranslationVerifier, evalInSet_exs_iff] at h
  obtain ⟨C, hC, U, hU, H, hH, W, hW, hBody⟩ := h
  have hEnv : ∀ i, (W :> H :> U :> C :> e) i ∈ M :=
    Fin.cases hW (Fin.cases hH (Fin.cases hU (Fin.cases hC he)))
  have hBounded := boundedInternalSetCarrierTranslationRoot_membershipBounded.subst
    (![#4, #5, #6, #7, #8, #3, #2, #1, #0] : Fin 9 → Semiterm ℒₛₑₜ Empty 9)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
    (fun i ↦ nomatch i)).mp hBody
  apply (eval_internalSetCarrierTranslationVerifier_iff e).mp
  simp only [internalSetCarrierTranslationVerifier, Semiformula.eval_ex]
  exact ⟨C, U, H, W, hActual⟩

/-- Actual HF witness availability gives exact local compilation in
every transitive carrier containing HF by inclusion. This is stronger
than merely naming a Sigma-one graph and assuming local absoluteness. -/
theorem evalInSet_internalSetCarrierTranslationVerifier_of_hf_subset {M : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M)
    (hF : e 2 ⊆ cumulativeHierarchy (ω : V)) :
    evalInSet M e Empty.elim internalSetCarrierTranslationVerifier ↔
      IsInternalSetFormula (e 2) (e 3) (e 4) ∧ e 0 = internalSetCarrierTranslation (e 1) (e 4) := by
  constructor
  · exact evalInSet_internalSetCarrierTranslationVerifier_sound hM e he
  · rintro ⟨hp, hq⟩
    obtain ⟨C, hC, U, hU, H, hH, W, hW, hAccept⟩ := hp.exists_hf_carrierTranslationRoot (k :=
      e 1) hF
    have hActual : V ⊧/(W :> H :> U :> C :> e)
        (boundedInternalSetCarrierTranslationRoot.subst ![#4, #5, #6, #7, #8, #3, #2, #1, #0]) := by
      rw [Semiformula.eval_substs]
      have hEnv : Semiterm.val (W :> H :> U :> C :> e) Empty.elim ∘
          (![#4, #5, #6, #7, #8, #3, #2, #1, #0] : Fin 9 → Semiterm ℒₛₑₜ Empty 9) =
          ![e 0, e 1, e 2, e 3, e 4, C, U, H, W] := by
        funext i
        fin_cases i <;> rfl
      rw [hEnv, hq]
      exact hAccept
    simp only [internalSetCarrierTranslationVerifier, evalInSet_exs_iff]
    refine ⟨C, hHF _ hC, U, hHF _ hU, H, hHF _ hH, W, hHF _ hW, ?_⟩
    have hEnv : ∀ i, (W :> H :> U :> C :> e) i ∈ M :=
      Fin.cases (hHF _ hW) (Fin.cases (hHF _ hH) (Fin.cases (hHF _ hU)
        (Fin.cases (hHF _ hC) he)))
    exact ((boundedInternalSetCarrierTranslationRoot_membershipBounded.subst _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
      (fun i ↦ nomatch i)).mpr hActual

/-- An accepted syntactic production graph supplies the exact existing
carrier-elimination contract whenever the source formula is bounded. -/
theorem IsInternalSetCarrierTranslationCertificate.eliminates {k F C U H W X n p q : V}
    (h : IsInternalSetCarrierTranslationCertificate k F C U H W)
    (hp : IsInternalBoundedFormula (insert k X) n p)
    (hLookup : NativeAssignmentTruthLookup H C n p q) :
    IsInternalCarrierElimination k X n p q := by
  rw [h.correct hLookup]
  exact hp.carrierTranslation

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBodyInstantiationCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Output,free names,native tail context,substituted term,native body,
common container. All eleven named parsing/map/packing auxiliaries and the
eight sparse-substitution auxiliaries are membership-bounded. -/
def boundedInternalSetBodyInstantiationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
    (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12
      (membershipBex #13 (membershipBex #14 (membershipBex #15
        (boundedNaturalGraph #13 ⋏
          (boundedInternalSetTermGraph #12 #13 #14 ⋏
            (boundedInsertGraph #10 #13 #13 ⋏
              (boundedInternalSetFormulaWitness.subst ![#12, #10, #15, #9, #8] ⋏
                ((boundedInternalSetTaggedIdentityMap 1).subst ![#7, #12, #6] ⋏
                  (boundedInternalSetBodyTermMap.subst ![#5, #13, #14, #10, #4, #3] ⋏
                    (boundedNumeralGraph 0 #3 ⋏
                      (boundedKPairGraph #2 #5 #7 ⋏
                        (boundedKPairGraph #1 #13 #2 ⋏
                          (boundedKPairGraph #0 #12 #1 ⋏
                            boundedInternalSetSubstContainerWitness.subst ![#11, #0, #15, #3,
                              #16]))))))))))))))))))))

theorem boundedInternalSetBodyInstantiationWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetBodyInstantiationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12
    (.bex #13 (.bex #14 (.bex #15
      (.and (boundedNaturalGraph_membershipBounded _)
        (.and (boundedInternalSetTermGraph_membershipBounded _ _ _)
          (.and (boundedInsertGraph_membershipBounded _ _ _)
            (.and (boundedInternalSetFormulaWitness_membershipBounded.subst _)
              (.and ((boundedInternalSetTaggedIdentityMap_membershipBounded 1).subst _)
                (.and (boundedInternalSetBodyTermMap_membershipBounded.subst _)
                  (.and (boundedNumeralGraph_membershipBounded _ _)
                    (.and (boundedKPairGraph_membershipBounded _ _ _)
                      (.and (boundedKPairGraph_membershipBounded _ _ _)
                        (.and (boundedKPairGraph_membershipBounded _ _ _)
                          (boundedInternalSetSubstContainerWitness_membershipBounded.subst
                            _)))))))))))))))))))))

/-- A single actual common container witnesses this native compiler.
Only its leading existential is unrestricted. -/
def internalSetBodyInstantiationVerifier : Semisentence ℒₛₑₜ 5 :=
  ∃¹ boundedInternalSetBodyInstantiationWitness.subst ![#1, #2, #3, #4, #5, #0]

theorem internalSetBodyInstantiationVerifier_sigmaOne :
    IsLevyFormula 𝚺 1 internalSetBodyInstantiationVerifier :=
  (IsLevyFormula.of_bounded 𝚷
    (boundedInternalSetBodyInstantiationWitness_membershipBounded.subst _)).sigma

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedInternalSetBodyInstantiationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetBodyInstantiationWitness ↔
      ∃ N ∈ e 5, ∃ C ∈ e 5, ∃ U ∈ e 5, ∃ f ∈ e 5, ∃ Rf ∈ e 5,
        ∃ b ∈ e 5, ∃ Rb ∈ e 5, ∃ z ∈ e 5,
          ∃ u ∈ e 5, ∃ v ∈ e 5, ∃ s ∈ e 5,
            e 2 ∈ (ω : V) ∧ IsInternalSetTerm (e 1) (e 2) (e 3) ∧ N = succ (e 2) ∧
            (V ⊧/![e 1, N, e 4, C, U] boundedInternalSetFormulaWitness) ∧
            (V ⊧/![f, e 1, Rf] (boundedInternalSetTaggedIdentityMap 1)) ∧
            (V ⊧/![b, e 2, e 3, N, Rb, z] boundedInternalSetBodyTermMap) ∧
            z = ∅ ∧ u = ⟨b, f⟩ₖ ∧ v = ⟨e 2, u⟩ₖ ∧ s = ⟨e 1, v⟩ₖ ∧
            (V ⊧/![e 0, s, e 4, z, e 5] boundedInternalSetSubstContainerWitness) := by
  have hParse (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetFormulaWitness.subst ![#12, #10, #15, #9, #8]) ↔
        V ⊧/![ρ 12, ρ 10, ρ 15, ρ 9, ρ 8] boundedInternalSetFormulaWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#12, #10, #15, #9, #8] : Fin 5 → Semiterm ℒₛₑₜ Empty 17) =
        ![ρ 12, ρ 10, ρ 15, ρ 9, ρ 8] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hFree (ρ : Fin 17 → V) :
      V ⊧/ρ ((boundedInternalSetTaggedIdentityMap 1).subst ![#7, #12, #6]) ↔
        V ⊧/![ρ 7, ρ 12, ρ 6] (boundedInternalSetTaggedIdentityMap 1) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#7, #12, #6] : Fin 3 → Semiterm ℒₛₑₜ Empty 17) = ![ρ 7, ρ 12, ρ 6] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hBound (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetBodyTermMap.subst ![#5, #13, #14, #10, #4, #3]) ↔
        V ⊧/![ρ 5, ρ 13, ρ 14, ρ 10, ρ 4, ρ 3] boundedInternalSetBodyTermMap := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#5, #13, #14, #10, #4, #3] : Fin 6 → Semiterm ℒₛₑₜ Empty 17) =
        ![ρ 5, ρ 13, ρ 14, ρ 10, ρ 4, ρ 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hSubst (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetSubstContainerWitness.subst ![#11, #0, #15, #3, #16]) ↔
        V ⊧/![ρ 11, ρ 0, ρ 15, ρ 3, ρ 16] boundedInternalSetSubstContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#11, #0, #15, #3, #16] : Fin 5 → Semiterm ℒₛₑₜ Empty 17) =
        ![ρ 11, ρ 0, ρ 15, ρ 3, ρ 16] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp [-Defined.eval_iff, boundedInternalSetBodyInstantiationWitness,
    eval_boundedNaturalGraph_iff, eval_boundedInternalSetTermGraph_iff,
    eval_boundedInsertGraph_iff, SetTheory.succ, eval_boundedNumeralGraph_iff,
    eval_boundedKPairGraph_iff, hParse, hFree, hBound, hSubst, zero_def,
    -eval_boundedInternalSetFormulaWitness_iff, -eval_boundedInternalSetTaggedIdentityMap_iff,
    -eval_boundedInternalSetBodyTermMap_iff]


/-- Acceptance computes the unchanged body-substitution operation on
the exact arbitrary native source context and body. -/
theorem boundedInternalSetBodyInstantiationWitness_sound {y X n t p W : V}
    (h : V ⊧/![y, X, n, t, p, W] boundedInternalSetBodyInstantiationWitness) :
    X ∈ cumulativeHierarchy (ω : V) ∧ IsInternalSetTerm X n t ∧
      IsInternalSetFormula X (succ n) p ∧ y = internalSetBoundedInstantiateBody X n t p := by
  obtain ⟨N, _hN, C, _hC, U, _hU, f, _hf, Rf, _hRf, b, _hb, Rb, _hRb, z, _hz,
      u, _hu, v, _hv, s, _hs, _hn, ht, rfl, hParse, hFree, hBound, rfl, rfl, rfl, rfl, hSubst⟩ :=
    (eval_boundedInternalSetBodyInstantiationWitness_iff _).mp h
  have hF : f = internalSetFreeIdentity X := boundedInternalSetFreeIdentityMap_sound hFree
  have hB : b = internalSetTermCons X n n t (internalSetBoundIdentity n) :=
    boundedInternalSetBodyTermMap_sound hBound ht
  obtain ⟨a, _ha, A, _hA, B, _hB, U', _hU', c, _hc, D, _hD, E, _hE, g, _hg, hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff _).mp hSubst
  have hResult := boundedInternalSetSubstWitness_sound hBody
  have hSeedHF : (⟨X, ⟨n, ⟨b, f⟩ₖ⟩ₖ⟩ₖ : V) ∈ cumulativeHierarchy (ω : V) := hResult.1
  have hX : X ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hSeedHF
  refine ⟨hX, ht, boundedInternalSetFormulaWitness_sound hParse, ?_⟩
  simpa only [Matrix.cons_val,
    internalSetBoundedInstantiateBody, internalSetSubst, internalSetSubstAt,
    hF, hB, zero_def] using hResult.2.2.2

/-- Accepted output has the exact native grammar of body substitution. -/
theorem boundedInternalSetBodyInstantiationWitness_output_formula {y X n t p W : V}
    (h : V ⊧/![y, X, n, t, p, W] boundedInternalSetBodyInstantiationWitness) :
    IsInternalSetFormula X n y := by
  obtain ⟨_hX, ht, hp, rfl⟩ := boundedInternalSetBodyInstantiationWitness_sound h
  exact internalSetBoundedInstantiateBody_formula ht hp

theorem boundedInternalSetBodyInstantiationWitness_output_bounded {y X n t p W : V}
    (h : V ⊧/![y, X, n, t, p, W] boundedInternalSetBodyInstantiationWitness)
    (hp : IsInternalBoundedFormula X (succ n) p) : IsInternalBoundedFormula X n y := by
  obtain ⟨_hX, ht, _hp, rfl⟩ := boundedInternalSetBodyInstantiationWitness_sound h
  exact internalSetBoundedInstantiateBody_bounded ht hp

/-- A bounded certificate for arbitrary native body syntax retains its
exact evaluation. The output code need not be in the semantic carrier. -/
theorem internalSetEval_of_bodyInstantiationWitness {y X n t p W A ε v : V}
    (h : V ⊧/![y, X, n, t, p, W] boundedInternalSetBodyInstantiationWitness)
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v y ↔
      InternalSetEval A X ε (assignmentPrepend A n (internalSetTermValue ε v t) v) p := by
  obtain ⟨_hX, ht, hp, rfl⟩ := boundedInternalSetBodyInstantiationWitness_sound h
  exact internalSetEval_boundedInstantiateBody ht hp hε hv


/-- Actual HF certificates for native body instantiation. The source
context may be internally nonstandard. The whole free-name set is HF,
as required by the unchanged sparse-substitution seed. -/
theorem exists_hf_boundedInternalSetBodyInstantiationWitness {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (succ n) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBoundedInstantiateBody X n t p, X, n, t, p, W]
        boundedInternalSetBodyInstantiationWitness := by
  have hn := ht.1
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx
  have hTerm := ht.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hpHF := hp.mem_cumulativeHierarchy_omega_of_free_codes hNames
  obtain ⟨C, hC, U, hU, hParse⟩ := hp.exists_hf_bounded_certificate_of_free_codes hNames
  let N := succ n
  let f := internalSetFreeIdentity X
  let Rf := range f
  let b := internalSetTermCons X n n t (internalSetBoundIdentity n)
  let Rb := range b
  let z : V := ∅
  let u : V := ⟨b, f⟩ₖ
  let v : V := ⟨n, u⟩ₖ
  let s : V := ⟨X, v⟩ₖ
  have hN : N ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hn)
  have hf : f ∈ cumulativeHierarchy (ω : V) :=
    internalSetFreeIdentity_mem_cumulativeHierarchy_omega hX
  have hRf : Rf ∈ cumulativeHierarchy (ω : V) :=
    internalSetFreeIdentity_range_mem_cumulativeHierarchy_omega hX
  have hb : b ∈ cumulativeHierarchy (ω : V) :=
    internalSetBodyTermMap_mem_cumulativeHierarchy_omega hn ht hTerm
  have hRb : Rb ∈ cumulativeHierarchy (ω : V) :=
    internalSetBodyTermMap_range_mem_cumulativeHierarchy_omega hn ht hTerm
  have hz : z ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hu : u ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb hf
  have hv : v ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega hn) hu
  have hs : s ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hX hv
  obtain ⟨a, ha, A, hA, B, hB, U', hU', c, hc, D, hD, E, hE, g, hg, hSubst⟩ :=
    exists_hf_boundedInternalSetSubstWitness hs hpHF zero_mem_ω
  let values : Fin 19 → V := ![N, C, U, f, Rf, b, Rb, z, u, v, s, a, A, B, U', c, D, E, g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hN, hC, hU, hf, hRf, hb, hRb, hz, hu, hv, hs, ha, hA, hB, hU', hc, hD, hE, hg,
      fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 19) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  refine ⟨W, hW, (eval_boundedInternalSetBodyInstantiationWitness_iff _).mpr
    ⟨N, hMem 0, C, hMem 1, U, hMem 2, f, hMem 3, Rf, hMem 4, b, hMem 5, Rb, hMem 6,
      z, hMem 7, u, hMem 8, v, hMem 9, s, hMem 10, hn, ht, rfl, hParse,
      boundedInternalSetFreeIdentityMap_complete X,
      boundedInternalSetBodyTermMap_complete hn ht, rfl, rfl, rfl, rfl, ?_⟩⟩
  apply (eval_boundedInternalSetSubstContainerWitness_iff _).mpr
  refine ⟨a, hMem 11, A, hMem 12, B, hMem 13, U', hMem 14, c, hMem 15, D, hMem 16, E, hMem 17, g,
    hMem 18, ?_⟩
  simpa only [Matrix.cons_val,
    internalSetBoundedInstantiateBody, internalSetSubst, internalSetSubstAt,
    s, v, u, b, f, z, zero_def] using hSubst

@[simp] theorem eval_internalSetBodyInstantiationVerifier_iff (e : Fin 5 → V) :
    V ⊧/e internalSetBodyInstantiationVerifier ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ IsInternalSetTerm (e 1) (e 2) (e 3) ∧
        IsInternalSetFormula (e 1) (succ (e 2)) (e 4) ∧
        e 0 = internalSetBoundedInstantiateBody (e 1) (e 2) (e 3) (e 4) := by
  have hShape : V ⊧/e internalSetBodyInstantiationVerifier ↔
      ∃ W, V ⊧/![e 0, e 1, e 2, e 3, e 4, W] boundedInternalSetBodyInstantiationWitness := by
    simp only [internalSetBodyInstantiationVerifier, Semiformula.eval_ex]
    apply exists_congr
    intro W
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val (W :> e) Empty.elim ∘
        (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6) =
        ![e 0, e 1, e 2, e 3, e 4, W] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  rw [hShape]
  constructor
  · rintro ⟨W, h⟩
    exact boundedInternalSetBodyInstantiationWitness_sound h
  · rintro ⟨hX, ht, hp, hy⟩
    obtain ⟨W, _hW, h⟩ := exists_hf_boundedInternalSetBodyInstantiationWitness hX ht hp
    exact ⟨W, hy.symm ▸ h⟩

/-- Shared-container enlargement preserves all named auxiliaries and
the sparse substitution certificate. -/
theorem boundedInternalSetBodyInstantiationWitness_mono_support {y X n t p W D : V}
    (hWD : W ⊆ D)
    (h : V ⊧/![y, X, n, t, p, W] boundedInternalSetBodyInstantiationWitness) :
    V ⊧/![y, X, n, t, p, D] boundedInternalSetBodyInstantiationWitness := by
  obtain ⟨N, hN, C, hC, U, hU, f, hf, Rf, hRf, b, hb, Rb, hRb, z, hz, u, hu, v, hv, s, hs,
      hn, ht, hNEq, hParse, hFree, hBound, hzEq, huEq, hvEq, hsEq, hSubst⟩ :=
    (eval_boundedInternalSetBodyInstantiationWitness_iff _).mp h
  exact (eval_boundedInternalSetBodyInstantiationWitness_iff _).mpr
    ⟨N, hWD _ hN, C, hWD _ hC, U, hWD _ hU, f, hWD _ hf, Rf, hWD _ hRf, b, hWD _ hb,
      Rb, hWD _ hRb, z, hWD _ hz, u, hWD _ hu, v, hWD _ hv, s, hWD _ hs,
      hn, ht, hNEq, hParse, hFree, hBound, hzEq, huEq, hvEq, hsEq,
      boundedInternalSetSubstContainerWitness_mono_support hWD hSubst⟩

/-- The unchanged native result is actually HF under the explicit
whole-free-name-set premise. -/
theorem internalSetBoundedInstantiateBody_mem_cumulativeHierarchy_omega {X n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (succ n) p) :
    internalSetBoundedInstantiateBody X n t p ∈ cumulativeHierarchy (ω : V) := by
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx
  exact internalSetSubst_mem_cumulativeHierarchy_omega hX
    (mem_cumulativeHierarchy_omega_of_mem_omega ht.1)
    (internalSetBodyTermMap_mem_cumulativeHierarchy_omega ht.1 ht
      (ht.mem_cumulativeHierarchy_omega_of_free_codes hNames))
    (internalSetFreeIdentity_mem_cumulativeHierarchy_omega hX)
    (hp.mem_cumulativeHierarchy_omega_of_free_codes hNames)

/-- Local soundness transfers only the literal bounded matrix out of a
transitive carrier. No local theory or general Sigma-one absoluteness
assumption is used. -/
theorem evalInSet_internalSetBodyInstantiationVerifier_sound {M : V}
    (hM : IsTransitive M) (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalSetBodyInstantiationVerifier →
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ IsInternalSetTerm (e 1) (e 2) (e 3) ∧
        IsInternalSetFormula (e 1) (succ (e 2)) (e 4) ∧
        e 0 = internalSetBoundedInstantiateBody (e 1) (e 2) (e 3) (e 4) := by
  intro h
  simp only [internalSetBodyInstantiationVerifier, evalInSet_exs_iff] at h
  obtain ⟨W, hW, hBody⟩ := h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hBounded := boundedInternalSetBodyInstantiationWitness_membershipBounded.subst
    (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
    (fun i ↦ nomatch i)).mp hBody
  apply (eval_internalSetBodyInstantiationVerifier_iff e).mp
  simp only [internalSetBodyInstantiationVerifier, Semiformula.eval_ex]
  exact ⟨W, hActual⟩

/-- Every actual HF container belongs to any transitive carrier including
HF by inclusion. This gives exact local recognition with the whole HF
free-name-set premise retained on the right. -/
theorem evalInSet_internalSetBodyInstantiationVerifier_of_hf_subset {M : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalSetBodyInstantiationVerifier ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ IsInternalSetTerm (e 1) (e 2) (e 3) ∧
        IsInternalSetFormula (e 1) (succ (e 2)) (e 4) ∧
        e 0 = internalSetBoundedInstantiateBody (e 1) (e 2) (e 3) (e 4) := by
  constructor
  · exact evalInSet_internalSetBodyInstantiationVerifier_sound hM e he
  · rintro ⟨hX, ht, hp, hy⟩
    obtain ⟨W, hW, hAccept⟩ := exists_hf_boundedInternalSetBodyInstantiationWitness hX ht hp
    have hActual : V ⊧/(W :> e)
        (boundedInternalSetBodyInstantiationWitness.subst ![#1, #2, #3, #4, #5, #0]) := by
      rw [Semiformula.eval_substs]
      have hEnv : Semiterm.val (W :> e) Empty.elim ∘
          (![#1, #2, #3, #4, #5, #0] : Fin 6 → Semiterm ℒₛₑₜ Empty 6) =
          ![e 0, e 1, e 2, e 3, e 4, W] := by
        funext i
        fin_cases i <;> rfl
      rw [hEnv, hy]
      exact hAccept
    simp only [internalSetBodyInstantiationVerifier, evalInSet_exs_iff]
    refine ⟨W, hHF _ hW, ?_⟩
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    exact ((boundedInternalSetBodyInstantiationWitness_membershipBounded.subst _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
      (fun i ↦ nomatch i)).mpr hActual

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelBasicEnumerationCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Literal production certificate for the unchanged doubleton enumerator.
Arguments y, X, n, t, p, C. The two numeral indices, actual raw lookup values,
and two actual body instances are bounded by the common container. -/
def boundedInternalGodelDoubletonEnumerationWitness : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7
    (membershipBex #8 (membershipBex #9 (membershipBex #10
      (boundedNumeralGraph 0 #5 ⋏
        (boundedNumeralGraph 1 #4 ⋏
          (boundedValueGraph #3 #9 #5 ⋏
            (boundedValueGraph #2 #9 #4 ⋏
              (boundedInternalSetBodyInstantiationWitness.subst ![#1, #7, #8, #3, #10, #11] ⋏
                (boundedInternalSetBodyInstantiationWitness.subst ![#0, #7, #8, #2, #10, #11] ⋏
                  boundedInternalSetOrGraph #6 #1 #0)))))))))))

theorem boundedInternalGodelDoubletonEnumerationWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelDoubletonEnumerationWitness :=
  .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedValueGraph_membershipBounded _ _ _)
          (.and (boundedValueGraph_membershipBounded _ _ _)
            (.and (boundedInternalSetBodyInstantiationWitness_membershipBounded.subst _)
              (.and (boundedInternalSetBodyInstantiationWitness_membershipBounded.subst _)
                (boundedInternalSetOrGraph_membershipBounded _ _ _))))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedInternalGodelDoubletonEnumerationWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalGodelDoubletonEnumerationWitness ↔
      ∃ i0 ∈ e 5, ∃ i1 ∈ e 5, ∃ a0 ∈ e 5, ∃ a1 ∈ e 5, ∃ q0 ∈ e 5, ∃ q1 ∈ e 5,
        i0 = (0 : V) ∧ i1 = (1 : V) ∧ a0 = (e 3) ‘ i0 ∧ a1 = (e 3) ‘ i1 ∧
        (V ⊧/![q0, e 1, e 2, a0, e 4, e 5] boundedInternalSetBodyInstantiationWitness) ∧
        (V ⊧/![q1, e 1, e 2, a1, e 4, e 5] boundedInternalSetBodyInstantiationWitness) ∧
        e 0 = internalSetOr q0 q1 := by
  have h0 (ρ : Fin 12 → V) :
      V ⊧/ρ (boundedInternalSetBodyInstantiationWitness.subst ![#1, #7, #8, #3, #10, #11]) ↔
        V ⊧/![ρ 1, ρ 7, ρ 8, ρ 3, ρ 10, ρ 11] boundedInternalSetBodyInstantiationWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#1, #7, #8, #3, #10, #11] : Fin 6 → Semiterm ℒₛₑₜ Empty 12) =
        ![ρ 1, ρ 7, ρ 8, ρ 3, ρ 10, ρ 11] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have h1 (ρ : Fin 12 → V) :
      V ⊧/ρ (boundedInternalSetBodyInstantiationWitness.subst ![#0, #7, #8, #2, #10, #11]) ↔
        V ⊧/![ρ 0, ρ 7, ρ 8, ρ 2, ρ 10, ρ 11] boundedInternalSetBodyInstantiationWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#0, #7, #8, #2, #10, #11] : Fin 6 → Semiterm ℒₛₑₜ Empty 12) =
        ![ρ 0, ρ 7, ρ 8, ρ 2, ρ 10, ρ 11] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp [-Defined.eval_iff, boundedInternalGodelDoubletonEnumerationWitness,
    eval_boundedNumeralGraph_iff, eval_boundedValueGraph_iff,
    eval_boundedInternalSetOrGraph_iff, h0, h1,
    -eval_boundedInternalSetBodyInstantiationWitness_iff]

/-- Arbitrary enlargement of the common outer container preserves the
literal constructor and both old body-instantiation certificates. -/
theorem boundedInternalGodelDoubletonEnumerationWitness_mono_support
    {y X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalGodelDoubletonEnumerationWitness) :
    V ⊧/![y, X, n, t, p, D] boundedInternalGodelDoubletonEnumerationWitness := by
  obtain ⟨i0, hi0, i1, hi1, a0, ha0, a1, ha1, q0, hq0, q1, hq1, hz, ho, hv0, hv1, h0, h1, hy⟩ :=
    (eval_boundedInternalGodelDoubletonEnumerationWitness_iff _).mp h
  exact (eval_boundedInternalGodelDoubletonEnumerationWitness_iff _).mpr
    ⟨i0, hCD _ hi0, i1, hCD _ hi1, a0, hCD _ ha0, a1, hCD _ ha1, q0, hCD _ hq0, q1, hCD _ hq1,
      hz, ho, hv0, hv1, boundedInternalSetBodyInstantiationWitness_mono_support hCD h0,
      boundedInternalSetBodyInstantiationWitness_mono_support hCD h1, hy⟩


/-- Acceptance computes the full actual syntax output, without choosing
a semantically equivalent formula or assuming functionhood of raw t. -/
theorem boundedInternalGodelDoubletonEnumerationWitness_sound
    {y X n t p C : V}
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalGodelDoubletonEnumerationWitness) :
    y = internalGodelDoubletonEnumeration X n t p := by
  obtain ⟨i0, _hi0, i1, _hi1, a0, _ha0, a1, _ha1, q0, _hq0, q1, _hq1,
      rfl, rfl, rfl, rfl, h0, h1, hy⟩ :=
    (eval_boundedInternalGodelDoubletonEnumerationWitness_iff _).mp h
  obtain ⟨_hX, _ht0, _hp, hq0⟩ := boundedInternalSetBodyInstantiationWitness_sound h0
  obtain ⟨_hX, _ht1, _hp, hq1⟩ := boundedInternalSetBodyInstantiationWitness_sound h1
  simpa only [Matrix.cons_val, internalGodelDoubletonEnumeration, hq0, hq1] using hy

theorem boundedInternalGodelDoubletonEnumerationWitness_output_bounded
    {y X n t p C : V}
    (h : V ⊧/![y, X, n, t, p, C] boundedInternalGodelDoubletonEnumerationWitness)
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) : IsInternalBoundedFormula X n y := by
  rw [boundedInternalGodelDoubletonEnumerationWitness_sound h]
  exact internalGodelDoubletonEnumeration_bounded ht hp

private theorem doubleton_certificate_map_term {X n t i : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V)) (hi : i ∈ (2 : V)) :
    IsInternalSetTerm X n (t ‘ i) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function ht _ (value_mem_range ht hi))

/-- The actual doubleton syntax is HF for arbitrary native source
formulas, under the whole-name-set premise of body substitution. -/
theorem internalGodelDoubletonEnumeration_mem_cumulativeHierarchy_omega
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    internalGodelDoubletonEnumeration X n t p ∈ cumulativeHierarchy (ω : V) := by
  exact internalSetOr_mem_cumulativeHierarchy_omega
    (internalSetBoundedInstantiateBody_mem_cumulativeHierarchy_omega hX
      (doubleton_certificate_map_term ht (by simp)) hp)
    (internalSetBoundedInstantiateBody_mem_cumulativeHierarchy_omega hX
      (doubleton_certificate_map_term ht (by simp)) hp)

/-- Actual HF common support for both deterministic body instances.
The source formula may have any native depth; boundedness is not needed.
The whole name set must be HF, as in the unchanged substitution checker. -/
theorem exists_hf_boundedInternalGodelDoubletonEnumerationWitness
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelDoubletonEnumeration X n t p, X, n, t, p, C]
        boundedInternalGodelDoubletonEnumerationWitness := by
  let a0 := t ‘ (0 : V)
  let a1 := t ‘ (1 : V)
  let q0 := internalSetBoundedInstantiateBody X n a0 p
  let q1 := internalSetBoundedInstantiateBody X n a1 p
  have ht0 : IsInternalSetTerm X n a0 := doubleton_certificate_map_term ht (by simp)
  have ht1 : IsInternalSetTerm X n a1 := doubleton_certificate_map_term ht (by simp)
  obtain ⟨W0, hW0, h0⟩ := exists_hf_boundedInternalSetBodyInstantiationWitness hX ht0 hp
  obtain ⟨W1, hW1, h1⟩ := exists_hf_boundedInternalSetBodyInstantiationWitness hX ht1 hp
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx
  have ha0 := ht0.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have ha1 := ht1.mem_cumulativeHierarchy_omega_of_free_codes hNames
  have hq0 : q0 ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedInstantiateBody_mem_cumulativeHierarchy_omega hX ht0 hp
  have hq1 : q1 ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedInstantiateBody_mem_cumulativeHierarchy_omega hX ht1 hp
  let values : Fin 6 → V := ![0, 1, a0, a1, q0, q1]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω,
      mem_cumulativeHierarchy_omega_of_mem_omega one_mem_ω, ha0, ha1, hq0, hq1,
      fun i ↦ Fin.elim0 i⟩
  let S := quoteInternalFiniteSet values Finset.univ
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  let C := (W0 ∪ W1) ∪ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hW0 hW1) hS
  have hW0C : W0 ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))
  have hW1C : W1 ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have hMem (i : Fin 6) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  exact ⟨C, hC, (eval_boundedInternalGodelDoubletonEnumerationWitness_iff _).mpr
    ⟨0, hMem 0, 1, hMem 1, a0, hMem 2, a1, hMem 3, q0, hMem 4, q1, hMem 5, rfl, rfl, rfl, rfl,
      boundedInternalSetBodyInstantiationWitness_mono_support hW0C h0,
      boundedInternalSetBodyInstantiationWitness_mono_support hW1C h1, rfl⟩⟩

theorem internalGodelDoubletonEnumeration_eq_iff_hf_bounded_certificate
    {X n t p : V} (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalSetFormula X (succ n) p) (y : V) :
    y = internalGodelDoubletonEnumeration X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, t, p, C] boundedInternalGodelDoubletonEnumerationWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelDoubletonEnumerationWitness hX ht hp
  · rintro ⟨C, _hC, h⟩
    exact boundedInternalGodelDoubletonEnumerationWitness_sound h


/-- One literal production certificate covers the actual clipping
templates for intersection and difference. X and n are unused raw
parameters of those native syntax functions, exactly as in their definitions. -/
def boundedInternalGodelSubsetEnumerationWitness (positive : Bool) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
    (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12
      (boundedNumeralGraph 0 #7 ⋏ boundedNumeralGraph 1 #6 ⋏
        boundedValueGraph #5 #11 #7 ⋏ boundedValueGraph #4 #11 #6 ⋏
        boundedInternalSetTermShiftContainerWitness.subst ![#3, #4, #13] ⋏
        boundedTaggedKPairGraph 0 #2 #7 ⋏
        (if positive then boundedInternalSetRelGraph #1 #6 #2 #3
          else boundedInternalSetNRelGraph #1 #6 #2 #3) ⋏
        boundedInternalSetAndGraph #0 #12 #1 ⋏
        boundedInternalSetMembershipBexWitness.subst ![#8, #5, #0, #13]))))))))

theorem boundedInternalGodelSubsetEnumerationWitness_membershipBounded (positive : Bool) :
    IsMembershipBounded (boundedInternalGodelSubsetEnumerationWitness positive) := by
  unfold boundedInternalGodelSubsetEnumerationWitness
  refine .bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedValueGraph_membershipBounded _ _ _)
          (.and (boundedValueGraph_membershipBounded _ _ _)
            (.and (boundedInternalSetTermShiftContainerWitness_membershipBounded.subst _)
              (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
                (.and ?_ (.and (boundedInternalSetAndGraph_membershipBounded _ _ _)
                  (boundedInternalSetMembershipBexWitness_membershipBounded.subst _))))))))))))))))
  cases positive
  · exact boundedInternalSetNRelGraph_membershipBounded _ _ _ _
  · exact boundedInternalSetRelGraph_membershipBounded _ _ _ _

@[simp] theorem eval_boundedInternalGodelSubsetEnumerationWitness_iff
    (positive : Bool) (e : Fin 6 → V) :
    V ⊧/e (boundedInternalGodelSubsetEnumerationWitness positive) ↔
      ∃ i0 ∈ e 5, ∃ i1 ∈ e 5, ∃ a0 ∈ e 5, ∃ a1 ∈ e 5,
        ∃ v ∈ e 5, ∃ b ∈ e 5, ∃ a ∈ e 5, ∃ c ∈ e 5,
          i0 = (0 : V) ∧ i1 = (1 : V) ∧ a0 = (e 3) ‘ i0 ∧ a1 = (e 3) ‘ i1 ∧
          (V ⊧/![v, a1, e 5] boundedInternalSetTermShiftContainerWitness) ∧
          b = internalSetBvar i0 ∧
          a = (if positive then internalSetRel i1 b v else internalSetNRel i1 b v) ∧
          c = internalSetAnd (e 4) a ∧
          (V ⊧/![e 0, a0, c, e 5] boundedInternalSetMembershipBexWitness) := by
  have hShift (ρ : Fin 14 → V) :
      V ⊧/ρ (boundedInternalSetTermShiftContainerWitness.subst ![#3, #4, #13]) ↔
        V ⊧/![ρ 3, ρ 4, ρ 13] boundedInternalSetTermShiftContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘ (![#3, #4, #13] : Fin 3 → Semiterm ℒₛₑₜ Empty 14) =
        ![ρ 3, ρ 4, ρ 13] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  have hBex (ρ : Fin 14 → V) :
      V ⊧/ρ (boundedInternalSetMembershipBexWitness.subst ![#8, #5, #0, #13]) ↔
        V ⊧/![ρ 8, ρ 5, ρ 0, ρ 13] boundedInternalSetMembershipBexWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘ (![#8, #5, #0, #13] : Fin 4 → Semiterm ℒₛₑₜ Empty 14) =
        ![ρ 8, ρ 5, ρ 0, ρ 13] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  cases positive <;> simp [-Defined.eval_iff, boundedInternalGodelSubsetEnumerationWitness,
    eval_boundedNumeralGraph_iff, eval_boundedValueGraph_iff, eval_boundedTaggedKPairGraph_iff,
    eval_boundedInternalSetRelGraph_iff, eval_boundedInternalSetNRelGraph_iff,
    eval_boundedInternalSetAndGraph_iff, internalSetBvar, hShift, hBex]

theorem boundedInternalGodelSubsetEnumerationWitness_mono_support
    (positive : Bool) {y X n t p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, t, p, C] (boundedInternalGodelSubsetEnumerationWitness positive)) :
    V ⊧/![y, X, n, t, p, D] (boundedInternalGodelSubsetEnumerationWitness positive) := by
  obtain ⟨i0, hi0, i1, hi1, a0, ha0, a1, ha1, v, hv, b, hb, a, ha, c, hc, hz, ho, hv0, hv1, hS,
    hbEq, haEq, hcEq, hB⟩ :=
    (eval_boundedInternalGodelSubsetEnumerationWitness_iff positive _).mp h
  exact (eval_boundedInternalGodelSubsetEnumerationWitness_iff positive _).mpr
    ⟨i0, hCD _ hi0, i1, hCD _ hi1, a0, hCD _ ha0, a1, hCD _ ha1, v, hCD _ hv, b, hCD _ hb,
      a, hCD _ ha, c, hCD _ hc, hz, ho, hv0, hv1,
      boundedInternalSetTermShiftContainerWitness_mono_support hCD hS, hbEq, haEq, hcEq,
      boundedInternalSetMembershipBexWitness_mono_support hCD hB⟩

theorem boundedInternalGodelSubsetEnumerationWitness_sound
    (positive : Bool) {y X n t p C : V}
    (h : V ⊧/![y, X, n, t, p, C] (boundedInternalGodelSubsetEnumerationWitness positive)) :
    y = internalGodelSubsetEnumeration positive X n t p := by
  obtain ⟨i0, _hi0, i1, _hi1, a0, _ha0, a1, _ha1, v, _hv, b, _hb, a, _ha, c, _hc,
      rfl, rfl, rfl, rfl, hS, rfl, rfl, rfl, hB⟩ :=
    (eval_boundedInternalGodelSubsetEnumerationWitness_iff positive _).mp h
  have hv := boundedInternalSetTermShiftContainerWitness_sound hS
  have hy := boundedInternalSetMembershipBexWitness_sound hB
  simpa only [Matrix.cons_val, internalGodelSubsetEnumeration, hv] using hy

theorem boundedInternalGodelSubsetEnumerationWitness_output_bounded
    (positive : Bool) {y X n t p C : V}
    (h : V ⊧/![y, X, n, t, p, C] (boundedInternalGodelSubsetEnumerationWitness positive))
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) : IsInternalBoundedFormula X n y := by
  rw [boundedInternalGodelSubsetEnumerationWitness_sound positive h]
  exact internalGodelSubsetEnumeration_bounded positive ht hp

/-- Clipping is a raw finite syntax constructor. Unlike body
instantiation it needs HF of only the raw term map and body code. -/
theorem internalGodelSubsetEnumeration_mem_cumulativeHierarchy_omega
    (positive : Bool) {X n t p : V} (ht : t ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalGodelSubsetEnumeration positive X n t p ∈ cumulativeHierarchy (ω : V) := by
  apply internalSetMembershipBex_mem_cumulativeHierarchy_omega
    (IsOrdinal.ω.value_mem_cumulativeHierarchy ht (0 : V))
  apply internalSetAnd_mem_cumulativeHierarchy_omega hp
  have h1 : (1 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega one_mem_ω
  have hb : internalSetBvar (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    internalSetBvar_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
  have hv := internalSetTermShift_mem_cumulativeHierarchy_omega
    (IsOrdinal.ω.value_mem_cumulativeHierarchy ht (1 : V))
  cases positive
  · exact internalSetNRel_mem_cumulativeHierarchy_omega h1 hb hv
  · exact internalSetRel_mem_cumulativeHierarchy_omega h1 hb hv

theorem exists_hf_boundedInternalGodelSubsetEnumerationWitness
    (positive : Bool) {X n t p : V} (ht : t ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelSubsetEnumeration positive X n t p, X, n, t, p, C]
        (boundedInternalGodelSubsetEnumerationWitness positive) := by
  let a0 := t ‘ (0 : V)
  let a1 := t ‘ (1 : V)
  let v := internalSetTermShift a1
  let b := internalSetBvar (0 : V)
  let a := if positive then internalSetRel (1 : V) b v else internalSetNRel (1 : V) b v
  let c := internalSetAnd p a
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have h1 : (1 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega one_mem_ω
  have ha0 : a0 ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.value_mem_cumulativeHierarchy ht _
  have ha1 : a1 ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.value_mem_cumulativeHierarchy ht _
  have hv : v ∈ cumulativeHierarchy (ω : V) :=
    internalSetTermShift_mem_cumulativeHierarchy_omega ha1
  have hb : b ∈ cumulativeHierarchy (ω : V) := internalSetBvar_mem_cumulativeHierarchy_omega h0
  have ha : a ∈ cumulativeHierarchy (ω : V) := by
    cases positive
    · exact internalSetNRel_mem_cumulativeHierarchy_omega h1 hb hv
    · exact internalSetRel_mem_cumulativeHierarchy_omega h1 hb hv
  have hc : c ∈ cumulativeHierarchy (ω : V) := internalSetAnd_mem_cumulativeHierarchy_omega hp ha
  obtain ⟨CS, hCS, hShiftCert⟩ := exists_hf_boundedInternalSetTermShiftContainerWitness ha1
  obtain ⟨CB, hCB, hB⟩ := exists_hf_boundedInternalSetMembershipBexWitness ha0 hc
  let values : Fin 8 → V := ![0, 1, a0, a1, v, b, a, c]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨h0, h1, ha0, ha1, hv, hb, ha, hc, fun i ↦ Fin.elim0 i⟩
  let S := quoteInternalFiniteSet values Finset.univ
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  let C := (CS ∪ CB) ∪ S
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCS hCB) hS
  have hCSC : CS ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))
  have hCBC : CB ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have hMem (i : Fin 8) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  exact ⟨C, hC, (eval_boundedInternalGodelSubsetEnumerationWitness_iff positive _).mpr
    ⟨0, hMem 0, 1, hMem 1, a0, hMem 2, a1, hMem 3, v, hMem 4, b, hMem 5, a, hMem 6, c, hMem 7,
      rfl, rfl, rfl, rfl, boundedInternalSetTermShiftContainerWitness_mono_support hCSC hShiftCert,
      rfl, rfl, rfl, boundedInternalSetMembershipBexWitness_mono_support hCBC hB⟩⟩

theorem internalGodelSubsetEnumeration_eq_iff_hf_bounded_certificate
    (positive : Bool) {X n t p : V} (ht : t ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalGodelSubsetEnumeration positive X n t p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, t, p, C] (boundedInternalGodelSubsetEnumerationWitness positive) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelSubsetEnumerationWitness positive ht hp
  · rintro ⟨C, _hC, h⟩
    exact boundedInternalGodelSubsetEnumerationWitness_sound positive h

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetPrefixSubstitutionCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Output,free names,native tail context,source formula,common container.
The fixed external prefix map does not restrict native formula depth or the
native tail. All twelve named auxiliaries and eight sparse-substitution
auxiliaries are bounded by the one supplied container. -/
def boundedInternalSetPrefixSubstitutionWitness {k l : ℕ} (σ : Fin k → Fin l) :
    Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (
  membershipBex #7 (membershipBex #8 (membershipBex #9 (
    membershipBex #10 (membershipBex #11 (membershipBex #12 (
      membershipBex #13 (membershipBex #14 (membershipBex #15 (
          (boundedNaturalGraph #14 ⋏
            ((boundedInternalSetPrefixTermMap σ).subst ![#5, #14, #11, #10, #4] ⋏
              (boundedInternalSetFormulaWitness.subst ![#13, #11, #15, #9, #8] ⋏
                ((boundedInternalSetTaggedIdentityMap 1).subst ![#7, #13, #6] ⋏
                  (boundedNumeralGraph 0 #3 ⋏
                    (boundedKPairGraph #2 #5 #7 ⋏
                      (boundedKPairGraph #1 #10 #2 ⋏
                        (boundedKPairGraph #0 #13 #1 ⋏
                          boundedInternalSetSubstContainerWitness.subst ![#12, #0, #15, #3,
                            #16]))))))))))))))))))))

theorem boundedInternalSetPrefixSubstitutionWitness_membershipBounded {k l : ℕ}
    (σ : Fin k → Fin l) : IsMembershipBounded (boundedInternalSetPrefixSubstitutionWitness σ) :=
  (.bex #4 (.bex #5 (.bex #6
  (.bex #7 (.bex #8 (.bex #9
    (.bex #10 (.bex #11 (.bex #12
      (.bex #13 (.bex #14 (.bex #15
          (.and (boundedNaturalGraph_membershipBounded _)
            (.and ((boundedInternalSetPrefixTermMap_membershipBounded σ).subst _)
              (.and (boundedInternalSetFormulaWitness_membershipBounded.subst _)
                (.and ((boundedInternalSetTaggedIdentityMap_membershipBounded 1).subst _)
                  (.and (boundedNumeralGraph_membershipBounded _ _)
                    (.and (boundedKPairGraph_membershipBounded _ _ _)
                      (.and (boundedKPairGraph_membershipBounded _ _ _)
                        (.and (boundedKPairGraph_membershipBounded _ _ _)
                          (boundedInternalSetSubstContainerWitness_membershipBounded.subst
                            _)))))))))))))))))))))

/-- Only the common-container existential is unrestricted. -/
def internalSetPrefixSubstitutionVerifier {k l : ℕ} (σ : Fin k → Fin l) :
    Semisentence ℒₛₑₜ 4 :=
  ∃¹ (boundedInternalSetPrefixSubstitutionWitness σ).subst ![#1, #2, #3, #4, #0]

theorem internalSetPrefixSubstitutionVerifier_sigmaOne {k l : ℕ} (σ : Fin k → Fin l) :
    IsLevyFormula 𝚺 1 (internalSetPrefixSubstitutionVerifier σ) :=
  (IsLevyFormula.of_bounded 𝚷
    ((boundedInternalSetPrefixSubstitutionWitness_membershipBounded σ).subst _)).sigma

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedInternalSetPrefixSubstitutionWitness_iff {k l : ℕ}
    (σ : Fin k → Fin l) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetPrefixSubstitutionWitness σ) ↔
      ∃ K ∈ e 4, ∃ L ∈ e 4, ∃ C ∈ e 4, ∃ U ∈ e 4, ∃ f ∈ e 4, ∃ Rf ∈ e 4,
        ∃ b ∈ e 4, ∃ Rb ∈ e 4, ∃ z ∈ e 4, ∃ u ∈ e 4, ∃ v ∈ e 4, ∃ s ∈ e 4,
          e 2 ∈ (ω : V) ∧
          (V ⊧/![b, e 2, K, L, Rb] (boundedInternalSetPrefixTermMap σ)) ∧
          (V ⊧/![e 1, K, e 3, C, U] boundedInternalSetFormulaWitness) ∧
          (V ⊧/![f, e 1, Rf] (boundedInternalSetTaggedIdentityMap 1)) ∧
          z = ∅ ∧ u = ⟨b, f⟩ₖ ∧ v = ⟨L, u⟩ₖ ∧ s = ⟨e 1, v⟩ₖ ∧
          (V ⊧/![e 0, s, e 3, z, e 4] boundedInternalSetSubstContainerWitness) := by
  have hMap (ρ : Fin 17 → V) :
      V ⊧/ρ ((boundedInternalSetPrefixTermMap σ).subst ![#5, #14, #11, #10, #4]) ↔
        V ⊧/![ρ 5, ρ 14, ρ 11, ρ 10, ρ 4] (boundedInternalSetPrefixTermMap σ) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#5, #14, #11, #10, #4] : Fin 5 → Semiterm ℒₛₑₜ Empty 17) =
        ![ρ 5, ρ 14, ρ 11, ρ 10, ρ 4] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hParse (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetFormulaWitness.subst ![#13, #11, #15, #9, #8]) ↔
        V ⊧/![ρ 13, ρ 11, ρ 15, ρ 9, ρ 8] boundedInternalSetFormulaWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#13, #11, #15, #9, #8] : Fin 5 → Semiterm ℒₛₑₜ Empty 17) =
        ![ρ 13, ρ 11, ρ 15, ρ 9, ρ 8] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hFree (ρ : Fin 17 → V) :
      V ⊧/ρ ((boundedInternalSetTaggedIdentityMap 1).subst ![#7, #13, #6]) ↔
        V ⊧/![ρ 7, ρ 13, ρ 6] (boundedInternalSetTaggedIdentityMap 1) := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#7, #13, #6] : Fin 3 → Semiterm ℒₛₑₜ Empty 17) = ![ρ 7, ρ 13, ρ 6] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hSubst (ρ : Fin 17 → V) :
      V ⊧/ρ (boundedInternalSetSubstContainerWitness.subst ![#12, #0, #15, #3, #16]) ↔
        V ⊧/![ρ 12, ρ 0, ρ 15, ρ 3, ρ 16] boundedInternalSetSubstContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#12, #0, #15, #3, #16] : Fin 5 → Semiterm ℒₛₑₜ Empty 17) =
        ![ρ 12, ρ 0, ρ 15, ρ 3, ρ 16] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp [-Defined.eval_iff, boundedInternalSetPrefixSubstitutionWitness,
    eval_boundedNaturalGraph_iff, eval_boundedNumeralGraph_iff, eval_boundedKPairGraph_iff,
    hMap, hParse, hFree, hSubst, zero_def, -eval_boundedInternalSetPrefixTermMap_iff,
    -eval_boundedInternalSetFormulaWitness_iff, -eval_boundedInternalSetTaggedIdentityMap_iff]


/-- Prefix reindexing preserves grammar even for unrestricted native
source formulas. Boundedness of a body is a separate property. -/
theorem internalSetBoundedPrefixSubst_formula {k l : ℕ} (σ : Fin k → Fin l)
    {X n p : V} (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula X (internalSetNativeContext k n) p) :
    IsInternalSetFormula X (internalSetNativeContext l n)
      (internalSetBoundedPrefixSubst X n σ p) :=
  hp.subst (internalSetNativeContext_mem_omega hn l)
    (internalSetPrefixTermMap_mem_function σ hn)
    (internalSetFreeIdentity_mem_function (internalSetNativeContext_mem_omega hn l))

/-- The native map and sparse computation determine the unchanged
prefix-substitution operation, not merely semantic agreement on a carrier. -/
theorem boundedInternalSetPrefixSubstitutionWitness_sound {k l : ℕ}
    (σ : Fin k → Fin l) {y X n p W : V}
    (h : V ⊧/![y, X, n, p, W] (boundedInternalSetPrefixSubstitutionWitness σ)) :
    X ∈ cumulativeHierarchy (ω : V) ∧ n ∈ (ω : V) ∧
      IsInternalSetFormula X (internalSetNativeContext k n) p ∧
      y = internalSetBoundedPrefixSubst X n σ p := by
  obtain ⟨K, _hK, L, _hL, C, _hC, U, _hU, f, _hf, Rf, _hRf, b, _hb, Rb, _hRb, z, _hz,
      u, _hu, v, _hv, s, _hs, hn, hMap, hParse, hFree, rfl, rfl, rfl, rfl, hSubst⟩ :=
    (eval_boundedInternalSetPrefixSubstitutionWitness_iff σ _).mp h
  have hMapData := boundedInternalSetPrefixTermMap_sound (X := X) σ hMap
  obtain ⟨_hn, rfl, rfl, hB⟩ := hMapData
  have hF : f = internalSetFreeIdentity X := boundedInternalSetFreeIdentityMap_sound hFree
  obtain ⟨a, _ha, A, _hA, B, _hB, U', _hU', c, _hc, D, _hD, E, _hE, g, _hg, hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff _).mp hSubst
  have hResult := boundedInternalSetSubstWitness_sound hBody
  have hSeedHF :
      (⟨X, ⟨internalSetNativeContext l n, ⟨b, f⟩ₖ⟩ₖ⟩ₖ : V) ∈ cumulativeHierarchy (ω : V) :=
    hResult.1
  have hX : X ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hSeedHF
  refine ⟨hX, hn, boundedInternalSetFormulaWitness_sound hParse, ?_⟩
  simpa only [Matrix.cons_val, internalSetBoundedPrefixSubst, internalSetSubst, internalSetSubstAt,
    hB, hF, internalSetPrefixTermMap, zero_def] using hResult.2.2.2

theorem boundedInternalSetPrefixSubstitutionWitness_output_formula {k l : ℕ}
    (σ : Fin k → Fin l) {y X n p W : V}
    (h : V ⊧/![y, X, n, p, W] (boundedInternalSetPrefixSubstitutionWitness σ)) :
    IsInternalSetFormula X (internalSetNativeContext l n) y := by
  obtain ⟨_hX, hn, hp, rfl⟩ := boundedInternalSetPrefixSubstitutionWitness_sound σ h
  exact internalSetBoundedPrefixSubst_formula σ hn hp

theorem boundedInternalSetPrefixSubstitutionWitness_output_bounded {k l : ℕ}
    (σ : Fin k → Fin l) {y X n p W : V}
    (h : V ⊧/![y, X, n, p, W] (boundedInternalSetPrefixSubstitutionWitness σ))
    (hp : IsInternalBoundedFormula X (internalSetNativeContext k n) p) :
    IsInternalBoundedFormula X (internalSetNativeContext l n) y := by
  obtain ⟨_hX, hn, _hp, rfl⟩ := boundedInternalSetPrefixSubstitutionWitness_sound σ h
  exact internalSetBoundedPrefixSubst_bounded σ hn hp

/-- Exact native evaluation allows every finite reindexing, including
duplication and deletion, over an arbitrary semantic carrier. -/
theorem internalSetEval_of_prefixSubstitutionWitness {k l : ℕ}
    (σ : Fin k → Fin l) {y X n p W A ε v : V}
    (h : V ⊧/![y, X, n, p, W] (boundedInternalSetPrefixSubstitutionWitness σ))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v)
    {w : Fin l → V} (hw : ∀ i, w i ∈ A) :
    InternalSetEval A X ε (internalAssignmentPrefix A n w v) y ↔
      InternalSetEval A X ε (internalAssignmentPrefix A n (fun i ↦ w (σ i)) v) p := by
  obtain ⟨_hX, _hn, hp, rfl⟩ := boundedInternalSetPrefixSubstitutionWitness_sound σ h
  exact internalSetEval_boundedPrefixSubst σ hp hε hv hw


/-- Actual finite certificate containers exist for every native source
formula with a whole HF free-name set. The fixed reindexing can duplicate
or discard prefix variables; it need not be injective or surjective. -/
theorem exists_hf_boundedInternalSetPrefixSubstitutionWitness {k l : ℕ}
    (σ : Fin k → Fin l) {X n p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula X (internalSetNativeContext k n) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBoundedPrefixSubst X n σ p, X, n, p, W]
        (boundedInternalSetPrefixSubstitutionWitness σ) := by
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx
  have hpHF := hp.mem_cumulativeHierarchy_omega_of_free_codes hNames
  obtain ⟨C, hC, U, hU, hParse⟩ := hp.exists_hf_bounded_certificate_of_free_codes hNames
  let K := internalSetNativeContext k n
  let L := internalSetNativeContext l n
  let f := internalSetFreeIdentity X
  let Rf := range f
  let b := internalSetPrefixTermMap X n σ
  let Rb := range b
  let z : V := ∅
  let u : V := ⟨b, f⟩ₖ
  let v : V := ⟨L, u⟩ₖ
  let s : V := ⟨X, v⟩ₖ
  have hK : K ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (internalSetNativeContext_mem_omega hn k)
  have hL : L ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (internalSetNativeContext_mem_omega hn l)
  have hf : f ∈ cumulativeHierarchy (ω : V) :=
    internalSetFreeIdentity_mem_cumulativeHierarchy_omega hX
  have hRf : Rf ∈ cumulativeHierarchy (ω : V) :=
    internalSetFreeIdentity_range_mem_cumulativeHierarchy_omega hX
  have hb : b ∈ cumulativeHierarchy (ω : V) :=
    internalSetPrefixTermMap_mem_cumulativeHierarchy_omega σ hn
  have hRb : Rb ∈ cumulativeHierarchy (ω : V) :=
    internalSetPrefixTermMap_range_mem_cumulativeHierarchy_omega σ hn
  have hz : z ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hu : u ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb hf
  have hv : v ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hL hu
  have hs : s ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hX hv
  obtain ⟨a, ha, A, hA, B, hB, U', hU', c, hc, D, hD, E, hE, g, hg, hSubst⟩ :=
    exists_hf_boundedInternalSetSubstWitness hs hpHF zero_mem_ω
  let values : Fin 20 → V := ![K, L, C, U, f, Rf, b, Rb, z, u, v, s, a, A, B, U', c, D, E, g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hK, hL, hC, hU, hf, hRf, hb, hRb, hz, hu, hv, hs, ha, hA, hB, hU', hc, hD, hE, hg,
      fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 20) : values i ∈ W :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  refine ⟨W, hW, (eval_boundedInternalSetPrefixSubstitutionWitness_iff σ _).mpr
    ⟨K, hMem 0, L, hMem 1, C, hMem 2, U, hMem 3, f, hMem 4, Rf, hMem 5, b, hMem 6, Rb, hMem 7,
      z, hMem 8, u, hMem 9, v, hMem 10, s, hMem 11, hn,
      boundedInternalSetPrefixTermMap_complete σ hn, hParse,
      boundedInternalSetFreeIdentityMap_complete X, rfl, rfl, rfl, rfl, ?_⟩⟩
  apply (eval_boundedInternalSetSubstContainerWitness_iff _).mpr
  refine ⟨a, hMem 12, A, hMem 13, B, hMem 14, U', hMem 15, c, hMem 16, D, hMem 17, E, hMem 18, g,
    hMem 19, ?_⟩
  simpa only [Matrix.cons_val, internalSetBoundedPrefixSubst, internalSetSubst, internalSetSubstAt,
    s, v, u, b, f, L, internalSetPrefixTermMap, z, zero_def] using hSubst

@[simp] theorem eval_internalSetPrefixSubstitutionVerifier_iff {k l : ℕ}
    (σ : Fin k → Fin l) (e : Fin 4 → V) :
    V ⊧/e (internalSetPrefixSubstitutionVerifier σ) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ (ω : V) ∧
        IsInternalSetFormula (e 1) (internalSetNativeContext k (e 2)) (e 3) ∧
        e 0 = internalSetBoundedPrefixSubst (e 1) (e 2) σ (e 3) := by
  have hShape : V ⊧/e (internalSetPrefixSubstitutionVerifier σ) ↔
      ∃ W, V ⊧/![e 0, e 1, e 2, e 3, W] (boundedInternalSetPrefixSubstitutionWitness σ) := by
    simp only [internalSetPrefixSubstitutionVerifier, Semiformula.eval_ex]
    apply exists_congr
    intro W
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val (W :> e) Empty.elim ∘
        (![#1, #2, #3, #4, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5) = ![e 0, e 1, e 2, e 3, W] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  rw [hShape]
  constructor
  · rintro ⟨W, h⟩
    exact boundedInternalSetPrefixSubstitutionWitness_sound σ h
  · rintro ⟨hX, hn, hp, hy⟩
    obtain ⟨W, _hW, h⟩ := exists_hf_boundedInternalSetPrefixSubstitutionWitness σ hX hn hp
    exact ⟨W, hy.symm ▸ h⟩

/-- The entire syntax certificate composes by enlarging its container;
neither map support nor source parsing depends on its precise contents. -/
theorem boundedInternalSetPrefixSubstitutionWitness_mono_support {k l : ℕ}
    (σ : Fin k → Fin l) {y X n p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y, X, n, p, W] (boundedInternalSetPrefixSubstitutionWitness σ)) :
    V ⊧/![y, X, n, p, D] (boundedInternalSetPrefixSubstitutionWitness σ) := by
  obtain ⟨K, hK, L, hL, C, hC, U, hU, f, hf, Rf, hRf, b, hb, Rb, hRb, z, hz, u, hu, v, hv, s, hs,
      hn, hMap, hParse, hFree, hzEq, huEq, hvEq, hsEq, hSubst⟩ :=
    (eval_boundedInternalSetPrefixSubstitutionWitness_iff σ _).mp h
  exact (eval_boundedInternalSetPrefixSubstitutionWitness_iff σ _).mpr
    ⟨K, hWD _ hK, L, hWD _ hL, C, hWD _ hC, U, hWD _ hU, f, hWD _ hf, Rf, hWD _ hRf,
      b, hWD _ hb, Rb, hWD _ hRb, z, hWD _ hz, u, hWD _ hu, v, hWD _ hv, s, hWD _ hs,
      hn, hMap, hParse, hFree, hzEq, huEq, hvEq, hsEq,
      boundedInternalSetSubstContainerWitness_mono_support hWD hSubst⟩

/-- The actual unchanged output has an actual HF code. The whole
free-name-set premise is not replaced by pointwise HF membership. -/
theorem internalSetBoundedPrefixSubst_mem_cumulativeHierarchy_omega {k l : ℕ}
    (σ : Fin k → Fin l) {X n p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula X (internalSetNativeContext k n) p) :
    internalSetBoundedPrefixSubst X n σ p ∈ cumulativeHierarchy (ω : V) := by
  have hNames : X ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx
  exact internalSetSubst_mem_cumulativeHierarchy_omega hX
    (mem_cumulativeHierarchy_omega_of_mem_omega (internalSetNativeContext_mem_omega hn l))
    (internalSetPrefixTermMap_mem_cumulativeHierarchy_omega σ hn)
    (internalSetFreeIdentity_mem_cumulativeHierarchy_omega hX)
    (hp.mem_cumulativeHierarchy_omega_of_free_codes hNames)

/-- Structural local soundness transfers only the literal bounded
matrix out of the transitive carrier; no local ZF or blanket Sigma-one
upward-absoluteness assumption is needed. -/
theorem evalInSet_internalSetPrefixSubstitutionVerifier_sound {k l : ℕ}
    (σ : Fin k → Fin l) {M : V} (hM : IsTransitive M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetPrefixSubstitutionVerifier σ) →
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ (ω : V) ∧
        IsInternalSetFormula (e 1) (internalSetNativeContext k (e 2)) (e 3) ∧
        e 0 = internalSetBoundedPrefixSubst (e 1) (e 2) σ (e 3) := by
  intro h
  simp only [internalSetPrefixSubstitutionVerifier, evalInSet_exs_iff] at h
  obtain ⟨W, hW, hBody⟩ := h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hBounded := (boundedInternalSetPrefixSubstitutionWitness_membershipBounded σ).subst
    (![#1, #2, #3, #4, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5)
  have hActual := (hBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
    (fun i ↦ nomatch i)).mp hBody
  apply (eval_internalSetPrefixSubstitutionVerifier_iff σ e).mp
  simp only [internalSetPrefixSubstitutionVerifier, Semiformula.eval_ex]
  exact ⟨W, hActual⟩

/-- Actual HF certificates give exact local verification in every
transitive carrier containing HF by inclusion, with all named inputs in it.
The external finite reindexing is fixed; the native body remains arbitrary. -/
theorem evalInSet_internalSetPrefixSubstitutionVerifier_of_hf_subset {k l : ℕ}
    (σ : Fin k → Fin l) {M : V} (hM : IsTransitive M)
    (hHF : cumulativeHierarchy (ω : V) ⊆ M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (internalSetPrefixSubstitutionVerifier σ) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ (ω : V) ∧
        IsInternalSetFormula (e 1) (internalSetNativeContext k (e 2)) (e 3) ∧
        e 0 = internalSetBoundedPrefixSubst (e 1) (e 2) σ (e 3) := by
  constructor
  · exact evalInSet_internalSetPrefixSubstitutionVerifier_sound σ hM e he
  · rintro ⟨hX, hn, hp, hy⟩
    obtain ⟨W, hW, hAccept⟩ := exists_hf_boundedInternalSetPrefixSubstitutionWitness σ hX hn hp
    have hActual : V ⊧/(W :> e)
        ((boundedInternalSetPrefixSubstitutionWitness σ).subst ![#1, #2, #3, #4, #0]) := by
      rw [Semiformula.eval_substs]
      have hEnv : Semiterm.val (W :> e) Empty.elim ∘
          (![#1, #2, #3, #4, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5) = ![e 0, e 1, e 2, e 3, W] := by
        funext i
        fin_cases i <;> rfl
      rw [hEnv, hy]
      exact hAccept
    simp only [internalSetPrefixSubstitutionVerifier, evalInSet_exs_iff]
    refine ⟨W, hHF _ hW, ?_⟩
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    exact (((boundedInternalSetPrefixSubstitutionWitness_membershipBounded σ).subst _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
      (fun i ↦ nomatch i)).mpr hActual

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBodyLiftCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- The unchanged body-lift program is the fixed prefix substitution
which keeps the distinguished variable and inserts k variables after it.
Arguments are output, free names, native tail context, source, support. -/
def boundedInternalSetBodyLiftWitness (k : ℕ) : Semisentence ℒₛₑₜ 5 :=
  boundedInternalSetPrefixSubstitutionWitness (fun _ : Fin 1 ↦ (0 : Fin (k+1)))

theorem boundedInternalSetBodyLiftWitness_membershipBounded (k : ℕ) :
    IsMembershipBounded (boundedInternalSetBodyLiftWitness k) :=
  boundedInternalSetPrefixSubstitutionWitness_membershipBounded _

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Enlarging the outer support leaves the actual prefix map, source
parse and sparse substitution witnesses unchanged. -/
theorem boundedInternalSetBodyLiftWitness_mono_support (k : ℕ)
    {y X n p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, X, n, p, C] (boundedInternalSetBodyLiftWitness k)) :
    V ⊧/![y, X, n, p, D] (boundedInternalSetBodyLiftWitness k) :=
  boundedInternalSetPrefixSubstitutionWitness_mono_support _ hCD h


/-- Raw acceptance determines the full unchanged syntax, not only its
evaluation or a trace on a carrier. The inherited whole-name-set HF
condition is a consequence of acceptance, not silently discarded. -/
theorem boundedInternalSetBodyLiftWitness_sound (k : ℕ)
    {y X n p C : V}
    (h : V ⊧/![y, X, n, p, C] (boundedInternalSetBodyLiftWitness k)) :
    X ∈ cumulativeHierarchy (ω : V) ∧ n ∈ (ω : V) ∧
      IsInternalSetFormula X (succ n) p ∧ y = internalSetBoundedBodyLift k X n p := by
  simpa only [internalSetNativeContext, internalSetBoundedBodyLift] using
    boundedInternalSetPrefixSubstitutionWitness_sound
      (fun _ : Fin 1 ↦ (0 : Fin (k+1))) h

theorem boundedInternalSetBodyLiftWitness_output_formula (k : ℕ)
    {y X n p C : V}
    (h : V ⊧/![y, X, n, p, C] (boundedInternalSetBodyLiftWitness k)) :
    IsInternalSetFormula X (succ (internalSetNativeContext k n)) y := by
  simpa only [internalSetNativeContext] using
    boundedInternalSetPrefixSubstitutionWitness_output_formula
      (fun _ : Fin 1 ↦ (0 : Fin (k+1))) h

theorem boundedInternalSetBodyLiftWitness_output_bounded (k : ℕ)
    {y X n p C : V}
    (h : V ⊧/![y, X, n, p, C] (boundedInternalSetBodyLiftWitness k))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X (succ (internalSetNativeContext k n)) y := by
  obtain ⟨_hX, hn, _hp, rfl⟩ := boundedInternalSetBodyLiftWitness_sound k h
  exact internalSetBoundedBodyLift_bounded hn hp k

/-- HF output for arbitrary native source grammar, including unbounded
quantifiers. No external induction over native source depth is used. -/
theorem internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega
    (k : ℕ) {X n p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    internalSetBoundedBodyLift k X n p ∈ cumulativeHierarchy (ω : V) :=
  internalSetBoundedPrefixSubst_mem_cumulativeHierarchy_omega
    (fun _ : Fin 1 ↦ (0 : Fin (k+1))) hX hn hp

theorem exists_hf_boundedInternalSetBodyLiftWitness (k : ℕ)
    {X n p : V} (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBoundedBodyLift k X n p, X, n, p, C]
        (boundedInternalSetBodyLiftWitness k) :=
  exists_hf_boundedInternalSetPrefixSubstitutionWitness
    (fun _ : Fin 1 ↦ (0 : Fin (k+1))) hX hn hp

theorem internalSetBoundedBodyLift_eq_iff_hf_bounded_certificate (k : ℕ)
    {X n p : V} (hX : X ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula X (succ n) p) (y : V) :
    y = internalSetBoundedBodyLift k X n p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, X, n, p, C] (boundedInternalSetBodyLiftWitness k) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetBodyLiftWitness k hX hn hp
  · rintro ⟨C, _hC, h⟩
    exact (boundedInternalSetBodyLiftWitness_sound k h).2.2.2

end
end FFL.FirstOrder.SetTheory
