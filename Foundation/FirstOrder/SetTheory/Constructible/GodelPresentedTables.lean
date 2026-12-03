module

public import Foundation.FirstOrder.SetTheory.Constructible.GodelEquality
public import Foundation.FirstOrder.SetTheory.Constructible.GodelOperations
public import Foundation.FirstOrder.SetTheory.Constructible.GodelPresentation
public import Foundation.FirstOrder.SetTheory.Constructible.GodelWellOrder
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelClosure
public import Foundation.FirstOrder.SetTheory.Constructible.OrderBasics
public import Foundation.FirstOrder.SetTheory.Constructible.WellOrderGCH
public import Mathlib.Tactic.FinCases

/-!
# Gödel-Presented Finite Histories, Tables, and Def Order Transfer

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### GodelPresentedFiniteHistories -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A finite restriction of a definable class function is in any Gödel-closed
carrier containing its indices and values. The values need not be finite. -/
theorem IsClosedUnderGodelOperations.finite_classFunctionRestriction_mem
    {M D : V} (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (G : V → V) (hG : ℒₛₑₜ-function₁[V] G)
    (hFin : IsFinite D) (hD : D ⊆ M) (hV : ∀ j ∈ D, G j ∈ M) :
    classFunctionRestriction G hG D ∈ M := by
  apply hM.finite_subset_mem hEmpty
  · apply IsFunction.finite_of_finite_domain
    simpa only [domain_classFunctionRestriction] using hFin
  · intro row hrow
    obtain ⟨j, hj, rfl⟩ := mem_classFunctionRestriction.mp hrow
    exact hM.kpair (hD j hj) (hV j hj)

/-- Graph of all the original saturated comparison tables from zero through
the native index k, including the endpoint table. -/
noncomputable def godelPresentedFiniteHistory (A R k : V) : V :=
  classFunctionRestriction (godelPresentedRoundTable A R) (by zdef) (succ k)

theorem mem_godelPresentedFiniteHistory_iff {A R k z : V} :
    z ∈ godelPresentedFiniteHistory A R k ↔
      ∃ j ∈ succ k, z = ⟨j, godelPresentedRoundTable A R j⟩ₖ :=
  mem_classFunctionRestriction

@[simp] theorem kpair_mem_godelPresentedFiniteHistory_iff {A R k j T : V} :
    (⟨j, T⟩ₖ : V) ∈ godelPresentedFiniteHistory A R k ↔
      j ∈ succ k ∧ T = godelPresentedRoundTable A R j :=
  kpair_mem_classFunctionRestriction

instance godelPresentedFiniteHistory.definable :
    ℒₛₑₜ-function₃[V] godelPresentedFiniteHistory := by
  have h : ℒₛₑₜ-relation₄[V] (fun F A R k : V ↦
      ∀ row : V, row ∈ F ↔ ∃ j ∈ succ k, row = ⟨j, godelPresentedRoundTable A R j⟩ₖ) := by
    zdef
  apply h.of_iff
  intro e
  simp only [mem_ext_iff, mem_godelPresentedFiniteHistory_iff]
  rfl

instance godelPresentedFiniteHistory.isFunction (A R k : V) :
    IsFunction (godelPresentedFiniteHistory A R k) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem domain_godelPresentedFiniteHistory (A R k : V) :
    domain (godelPresentedFiniteHistory A R k) = succ k :=
  domain_classFunctionRestriction _ _ _

theorem godelPresentedFiniteHistory_value {A R k j : V} (hj : j ∈ succ k) :
    (godelPresentedFiniteHistory A R k) ‘ j = godelPresentedRoundTable A R j :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_godelPresentedFiniteHistory_iff.mpr ⟨hj, rfl⟩)

theorem godelPresentedFiniteHistory_finite (A R : V) {k : V} (hk : k ∈ (ω : V)) :
    IsFinite (godelPresentedFiniteHistory A R k) := by
  apply IsFunction.finite_of_finite_domain
  rw [domain_godelPresentedFiniteHistory]
  exact IsFinite.of_mem_ω (ω_succ_closed hk)

/-- No extraneous entries: a functional certificate with these values on this
domain is the canonical graph itself, not merely an agreeing approximation. -/
theorem godelPresentedFiniteHistory_eq_of_graph {F A R k : V} (hF : IsFunction F)
    (hd : domain F = succ k)
    (hRows : ∀ j ∈ succ k, ∀ T : V, ⟨j, T⟩ₖ ∈ F ↔ T = godelPresentedRoundTable A R j) :
    F = godelPresentedFiniteHistory A R k :=
  classFunctionRestriction_eq_of_graph _ hF hd hRows

theorem godelPresentedFiniteHistory_mem_constructibleHierarchy_limit {A R k δ : V}
    (hδ : IsLimitOrdinal δ) (hk : k ∈ (ω : V))
    (hTables : ∀ j ∈ succ k, godelPresentedRoundTable A R j ∈ constructibleHierarchy δ) :
    godelPresentedFiniteHistory A R k ∈ constructibleHierarchy δ := by
  have hM := constructibleHierarchy_limit_godelClosed hδ
  have hEmpty := mem_constructibleHierarchy_limit_of_hf hδ
    isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  apply hM.finite_classFunctionRestriction_mem hEmpty _ _ (IsFinite.of_mem_ω (ω_succ_closed hk))
    _ hTables
  intro j hj
  exact hM.naturals_subset hEmpty j (IsOrdinal.ω.transitive _ (ω_succ_closed hk) j hj)

/-- Uniform cost, independent of the native finite index, even when the
common stage containing the entries is not itself a limit. -/
theorem godelPresentedFiniteHistory_mem_constructibleHierarchy_advance_three {A R k γ : V}
    (hγ : IsOrdinal γ) (hω : (ω : V) ⊆ constructibleHierarchy γ) (hk : k ∈ (ω : V))
    (hTables : ∀ j ∈ succ k, godelPresentedRoundTable A R j ∈ constructibleHierarchy γ) :
    godelPresentedFiniteHistory A R k ∈ constructibleHierarchy (constructibleStageAdvance γ 3) :=
  classFunctionRestriction_mem_constructibleHierarchy_advance_three _ _ hγ
    (IsFinite.of_mem_ω (ω_succ_closed hk))
    (fun j hj ↦ hω j (IsOrdinal.ω.transitive _ (ω_succ_closed hk) j hj)) hTables

/-- At a limit stage, admitting the actual finite history is equivalent to
admitting all its entries. No bound on the ranks of those entries is needed. -/
theorem godelPresentedFiniteHistory_mem_constructibleHierarchy_limit_iff {A R k δ : V}
    (hδ : IsLimitOrdinal δ) (hk : k ∈ (ω : V)) :
    godelPresentedFiniteHistory A R k ∈ constructibleHierarchy δ ↔
      ∀ j ∈ succ k, godelPresentedRoundTable A R j ∈ constructibleHierarchy δ := by
  refine ⟨?_, godelPresentedFiniteHistory_mem_constructibleHierarchy_limit hδ hk⟩
  intro hF j hj
  have hM := constructibleHierarchy_isTransitive hδ.1
  have hRow := hM.transitive _ hF _ (kpair_mem_godelPresentedFiniteHistory_iff.mpr ⟨hj, rfl⟩)
  exact (kpair_components_mem_of_mem_transitive (U := {x : V | x ∈ constructibleHierarchy δ})
    (fun a ha b hb ↦ hM.transitive a ha b hb) hRow).2

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedLeastComparisonLocal -/

namespace FFL.FirstOrder.SetTheory
section

/-- Four alternative code coordinates followed by k,P,H,E,p,l,a,b,t,T,O,W.
This matrix asks for an earlier code in the same full-output fiber. -/
def godelPresentedEarlierCodeMatrix : Semisentence ℒₛₑₜ 16 :=
  godelPresentedPrimitiveFiberFormula.subst ![#4, #5, #6, #7, #8, #0, #1, #2, #3] ⋏
    godelPresentedPrimitiveLtFormula.subst ![#13, #7, #14, #0, #1, #2, #9, #10, #11]

/-- Slots k,P,H,E,p,l,a,b,t,T,O,W. A code is least exactly when it
belongs to the target fiber and there is no strictly earlier code. -/
def godelPresentedLeastCodeFormula : Semisentence ℒₛₑₜ 12 :=
  godelPresentedPrimitiveFiberFormula.subst ![#0, #1, #2, #3, #4, #5, #6, #7, #8] ⋏
    ∼ boundedWitnessBlock 4 #11 godelPresentedEarlierCodeMatrix

/-- Slots p,q,k,P,H,E,T,O,W. The eight witnesses are two primitive
codes; the original previous-round comparison T is supplied. -/
def godelPresentedNewRoundFormula : Semisentence ℒₛₑₜ 9 :=
  boundedWitnessBlock 8 #8
    (godelPresentedLeastCodeFormula.subst ![#10, #11, #12, #13, #8, #0, #1, #2, #3, #14, #15, #16] ⋏
      (godelPresentedLeastCodeFormula.subst ![#10, #11, #12, #13, #9, #4, #5, #6, #7, #14, #15,
        #16] ⋏
        godelPresentedPrimitiveLtFormula.subst ![#14, #13, #15, #0, #1, #2, #4, #5, #6]))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem evalInSet_presentedSubst_exact {M : V} {n m : ℕ}
    (φ : Semisentence ℒₛₑₜ m) (σ : Fin m → Semiterm ℒₛₑₜ Empty n)
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (u : Fin m → V)
    (hU : ∀ i, (σ i).val e Empty.elim = u i) {Q : Prop}
    (hExact : (∀ i, u i ∈ M) → (evalInSet M u Empty.elim φ ↔ Q)) :
    evalInSet M e Empty.elim (φ.subst σ) ↔ Q := by
  have h := evalInSet_closed_subst M φ σ e he
  rw [funext hU] at h
  exact h.trans (hExact (fun i ↦ hU i ▸ closedSetTerm_mem_of_assignment e he (σ i)))

/-- Least-code verification quantifies over a fixed actual witness
container, not an ordered hull or an entire evaluation history. -/
theorem evalInSet_godelPresentedLeastCodeFormula_iff
    {A M H W k p T : V} (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hH : ∀ n c : V, IsInternalGodelExpression n c → ∀ d : V,
      (⟨d, c⟩ₖ : V) ∈ H ↔ d = internalGodelExpressionDepth c)
    (hP : internalGodelPresentationPool A ⊆ W) (hL : (godelOrderingLabelDomain : V) ⊆ W)
    (c : Fin 4 → V)
    (he : ∀ i, (![k, internalGodelPresentationPool A, H, internalGodelIndependentEqualityQueries A,
      p, c 0, c 1, c 2, c 3, T, godelOrderingLabelOrder, W] : Fin 12 → V) i ∈ M) :
    evalInSet M ![k, internalGodelPresentationPool A, H, internalGodelIndependentEqualityQueries A,
      p, c 0, c 1, c 2, c 3, T, godelOrderingLabelOrder,
        W] Empty.elim godelPresentedLeastCodeFormula ↔
      IsLeastGodelPresentedPrimitiveCode A k T p c := by
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let O : V := godelOrderingLabelOrder
  let e : Fin 12 → V := ![k, P, H, E, p, c 0, c 1, c 2, c 3, T, O, W]
  have hFirst := evalInSet_presentedSubst_exact godelPresentedPrimitiveFiberFormula
    ![#0, #1, #2, #3, #4, #5, #6, #7, #8] e he ![k, P, H, E, p, c 0, c 1, c 2, c 3]
    (by intro i; fin_cases i <;> rfl)
    (fun hs ↦ evalInSet_godelPresentedPrimitiveFiberFormula_iff hM hHF hH c hs)
  have hEarlier (d : Fin 4 → V) (hd : ∀ i, d i ∈ W) :
      evalInSet M (Matrix.appendr d e) Empty.elim godelPresentedEarlierCodeMatrix ↔
        (IsGodelPresentedPrimitiveCode A k d ∧ (⟨d 3, p⟩ₖ : V) ∈ E) ∧
          godelPresentedPrimitiveCodeLt A T d c := by
    let env := Matrix.appendr d e
    have hs : ∀ i, env i ∈ M :=
      appendr_preserves_predicate d e (fun i ↦ hM.transitive W (he 11) _ (hd i)) he
    have hFiber := evalInSet_presentedSubst_exact godelPresentedPrimitiveFiberFormula
      ![#4, #5, #6, #7, #8, #0, #1, #2, #3] env hs ![k, P, H, E, p, d 0, d 1, d 2, d 3]
      (by intro i; fin_cases i <;> rfl)
      (fun ht ↦ evalInSet_godelPresentedPrimitiveFiberFormula_iff hM hHF hH d ht)
    have hLt := evalInSet_presentedSubst_exact godelPresentedPrimitiveLtFormula
      ![#13, #7, #14, #0, #1, #2, #9, #10, #11] env hs ![T, E, O, d 0, d 1, d 2, c 0, c 1, c 2]
      (by intro i; fin_cases i <;> rfl)
      (fun ht ↦ evalInSet_godelPresentedPrimitiveLtFormula_iff hM d c ht)
    change evalInSet M env Empty.elim godelPresentedEarlierCodeMatrix ↔ _
    exact (evalInSet_and_iff _ _ _ _ _).trans (and_congr hFiber hLt)
  have hNo :
      evalInSet M e Empty.elim (∼ boundedWitnessBlock 4 #11 godelPresentedEarlierCodeMatrix) ↔
        ∀ d : Fin 4 → V, IsGodelPresentedPrimitiveCode A k d →
          (⟨d 3, p⟩ₖ : V) ∈ E → ¬ godelPresentedPrimitiveCodeLt A T d c := by
    rw [evalInSet_neg_iff e he,
      evalInSet_boundedWitnessBlock (m := 4) hM #11 godelPresentedEarlierCodeMatrix e he]
    change (¬ ∃ d : Fin 4 → V, (∀ i, d i ∈ W) ∧
      evalInSet M (Matrix.appendr d e) Empty.elim godelPresentedEarlierCodeMatrix) ↔ _
    constructor
    · intro h d hd hf hlt
      have hs := hd.coords_mem_of_cover hP hL
      exact h ⟨d, hs, (hEarlier d hs).mpr ⟨⟨hd, hf⟩, hlt⟩⟩
    · rintro h ⟨d, hs, hφ⟩
      obtain ⟨⟨hd, hf⟩, hlt⟩ := (hEarlier d hs).mp hφ
      exact h d hd hf hlt
  change evalInSet M e Empty.elim godelPresentedLeastCodeFormula ↔ _
  rw [godelPresentedLeastCodeFormula, evalInSet_and_iff, hFirst, hNo,
    IsLeastGodelPresentedPrimitiveCode, IsLeastLiftedFiberCode]
  exact and_assoc

theorem evalInSet_godelPresentedNewRoundFormula_iff
    {A M H W p q k T : V} (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hH : ∀ n c : V, IsInternalGodelExpression n c → ∀ d : V,
      (⟨d, c⟩ₖ : V) ∈ H ↔ d = internalGodelExpressionDepth c)
    (hP : internalGodelPresentationPool A ⊆ W) (hL : (godelOrderingLabelDomain : V) ⊆ W)
    (he : ∀ i, (![p, q, k, internalGodelPresentationPool A, H,
      internalGodelIndependentEqualityQueries A,
      T, godelOrderingLabelOrder, W] : Fin 9 → V) i ∈ M) :
    evalInSet M ![p, q, k, internalGodelPresentationPool A, H,
      internalGodelIndependentEqualityQueries A,
      T, godelOrderingLabelOrder, W] Empty.elim godelPresentedNewRoundFormula ↔
      godelPresentedNewRoundLt A k T p q := by
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let O : V := godelOrderingLabelOrder
  let e : Fin 9 → V := ![p, q, k, P, H, E, T, O, W]
  let ψ : Semisentence ℒₛₑₜ 17 :=
    godelPresentedLeastCodeFormula.subst ![#10, #11, #12, #13, #8, #0, #1, #2, #3, #14, #15, #16] ⋏
      (godelPresentedLeastCodeFormula.subst ![#10, #11, #12, #13, #9, #4, #5, #6, #7, #14, #15,
        #16] ⋏
        godelPresentedPrimitiveLtFormula.subst ![#14, #13, #15, #0, #1, #2, #4, #5, #6])
  have hAt (c d : Fin 4 → V) (hc : ∀ i, c i ∈ W) (hd : ∀ i, d i ∈ W) :
      evalInSet M (Matrix.appendr (Matrix.appendr c d) e) Empty.elim ψ ↔
        IsLeastGodelPresentedPrimitiveCode A k T p c ∧
          IsLeastGodelPresentedPrimitiveCode A k T q d ∧ godelPresentedPrimitiveCodeLt A T c d := by
    let env := Matrix.appendr (Matrix.appendr c d) e
    have hw := appendr_preserves_predicate c d hc hd
    have hs : ∀ i, env i ∈ M := appendr_preserves_predicate _ e
      (fun i ↦ hM.transitive W (he 8) _ (hw i)) he
    have hLeft := evalInSet_presentedSubst_exact godelPresentedLeastCodeFormula
      ![#10, #11, #12, #13, #8, #0, #1, #2, #3, #14, #15, #16] env hs
      ![k, P, H, E, p, c 0, c 1, c 2, c 3, T, O, W] (by intro i; fin_cases i <;> rfl)
      (fun ht ↦ evalInSet_godelPresentedLeastCodeFormula_iff hM hHF hH hP hL c ht)
    have hRight := evalInSet_presentedSubst_exact godelPresentedLeastCodeFormula
      ![#10, #11, #12, #13, #9, #4, #5, #6, #7, #14, #15, #16] env hs
      ![k, P, H, E, q, d 0, d 1, d 2, d 3, T, O, W] (by intro i; fin_cases i <;> rfl)
      (fun ht ↦ evalInSet_godelPresentedLeastCodeFormula_iff hM hHF hH hP hL d ht)
    have hLt := evalInSet_presentedSubst_exact godelPresentedPrimitiveLtFormula
      ![#14, #13, #15, #0, #1, #2, #4, #5, #6] env hs
      ![T, E, O, c 0, c 1, c 2, d 0, d 1, d 2] (by intro i; fin_cases i <;> rfl)
      (fun ht ↦ evalInSet_godelPresentedPrimitiveLtFormula_iff hM c d ht)
    change evalInSet M env Empty.elim ψ ↔ _
    simp only [ψ, evalInSet_and_iff, hLeft, hRight, hLt]
  change evalInSet M e Empty.elim (boundedWitnessBlock 8 #8 ψ) ↔ _
  rw [evalInSet_boundedWitnessBlock (m := 8) hM #8 ψ e he]
  change (∃ w : Fin 8 → V, (∀ i, w i ∈ W) ∧ evalInSet M (Matrix.appendr w e) Empty.elim ψ) ↔
    godelPresentedNewRoundLt A k T p q
  constructor
  · rintro ⟨w, hw, hφ⟩
    let c : Fin 4 → V := ![w 0, w 1, w 2, w 3]
    let d : Fin 4 → V := ![w 4, w 5, w 6, w 7]
    have hc : ∀ i, c i ∈ W := by intro i; fin_cases i <;> apply hw
    have hd : ∀ i, d i ∈ W := by intro i; fin_cases i <;> apply hw
    have hEnv : Matrix.appendr c d = w := by
      funext i
      fin_cases i <;> rfl
    rw [← hEnv] at hφ
    exact ⟨c, d, (hAt c d hc hd).mp hφ⟩
  · rintro ⟨c, d, hc, hd, hlt⟩
    have hCW := hc.1.coords_mem_of_cover hP hL
    have hDW := hd.1.coords_mem_of_cover hP hL
    exact ⟨Matrix.appendr c d, appendr_preserves_predicate c d hCW hDW,
      (hAt c d hCW hDW).mpr ⟨hc, hd, hlt⟩⟩

private theorem presentedLabelDomain_mem_hf :
    (godelOrderingLabelDomain : V) ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
    (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 5))
    (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 2))

private theorem presentedLabelOrder_mem_hf :
    (godelOrderingLabelOrder : V) ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy presentedLabelDomain_mem_hf
      presentedLabelDomain_mem_hf)
    godelOrderingLabelOrder_isWellOrderOn.1.subset_prod

/-- All support sets for one round are available at advance nine.
Only the supplied previous-round comparison T is an extra premise. -/
theorem evalInSet_godelPresentedNewRoundFormula_of_advance_nine_subset
    {α M p q k T : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hk : k ∈ (ω : V)) (hT : T ∈ M)
    (hp : p ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hq : q ∈ internalGodelPresentationPool (constructibleHierarchy α)) :
    evalInSet M
      ![p, q, k, internalGodelPresentationPool (constructibleHierarchy α),
        internalGodelExpressionDepthTable,
          internalGodelIndependentEqualityQueries (constructibleHierarchy α),
        T, godelOrderingLabelOrder, constructibleHierarchy (constructibleStageAdvance α 5)]
      Empty.elim godelPresentedNewRoundFormula ↔
      godelPresentedNewRoundLt (constructibleHierarchy α) k T p q := by
  let A := constructibleHierarchy α
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  have hUp {j : ℕ} (hj : j ≤ 9) :
      constructibleHierarchy (constructibleStageAdvance α j) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hj) hBound
  have hHFA := cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans hHFA (hUp (show 0 ≤ 9 by decide))
  have hPool : internalGodelPresentationPool A ∈ M :=
    hUp (show 6 ≤ 9 by decide) _
      (internalGodelPresentationPool_mem_constructibleHierarchy_advance_six hα hω)
  have hW : W ∈ M := hUp (show 6 ≤ 9 by decide) _
    (constructibleHierarchy_mem_succ (constructibleStageAdvance_isOrdinal hα 5))
  have hDepth : (internalGodelExpressionDepthTable : V) ∈ M :=
    hUp (show 1 ≤ 9 by decide) _
      (internalGodelExpressionDepthTable_mem_constructibleHierarchy_succ hα hω)
  have hE : internalGodelIndependentEqualityQueries A ∈ M :=
    hBound _ (internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_advance_nine hα hω)
  have hLCover : (godelOrderingLabelDomain : V) ⊆ W := by
    intro x hx
    apply constructibleHierarchy_advance_mono hα (show 0 ≤ 5 by decide)
    exact hHFA x ((cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive _
      presentedLabelDomain_mem_hf x hx)
  apply evalInSet_godelPresentedNewRoundFormula_iff hM hHF
    (fun _ _ hc d ↦ internalGodelExpressionDepthTable_code_iff hc d)
    (internalGodelPresentationPool_subset_constructibleHierarchy_advance_five hα hω) hLCover
  intro i
  fin_cases i
  · exact hM.transitive _ hPool _ hp
  · exact hM.transitive _ hPool _ hq
  · exact hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hk)
  · exact hPool
  · exact hDepth
  · exact hE
  · exact hT
  · exact hHF _ presentedLabelOrder_mem_hf
  · exact hW

/-- Local same-depth comparison agrees exactly with the original
hull order when T is an exact comparison of the preceding round.
No set of intervening original hull values is a formula parameter. -/
theorem evalInSet_godelPresentedNewRoundFormula_iff_hullOrder_of_advance_nine_subset
    {α M p q k T R : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hk : k ∈ (ω : V)) (hT : T ∈ M)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hPull : IsGodelRoundOrderPullback (constructibleHierarchy α) k T
      (kpair.π₂ (godelOrderingState R (constructibleHierarchy α ∪ {constructibleHierarchy α}) k)))
    (hp : p ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hq : q ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hx : godelPresentationValue (constructibleHierarchy α) p ∈
      godelOrderingNew (godelClosureStage (constructibleHierarchy α ∪ {constructibleHierarchy α})
        k))
    (hy : godelPresentationValue (constructibleHierarchy α) q ∈
      godelOrderingNew (godelClosureStage (constructibleHierarchy α ∪ {constructibleHierarchy α})
        k)) :
    evalInSet M
      ![p, q, k, internalGodelPresentationPool (constructibleHierarchy α),
        internalGodelExpressionDepthTable,
          internalGodelIndependentEqualityQueries (constructibleHierarchy α),
        T, godelOrderingLabelOrder, constructibleHierarchy (constructibleStageAdvance α 5)]
      Empty.elim godelPresentedNewRoundFormula ↔
      (⟨godelPresentationValue (constructibleHierarchy α) p,
        godelPresentationValue (constructibleHierarchy α) q⟩ₖ : V) ∈
        godelOrderingHullOrder R (constructibleHierarchy α ∪ {constructibleHierarchy α}) :=
  (evalInSet_godelPresentedNewRoundFormula_of_advance_nine_subset hα hω hM hBound hk hT hp hq).trans
    (godelPresentedNewRoundLt_iff_hullOrder hk hR hPull hp hq hx hy)

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedHistoryInduction -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- One-sided successor agreement suffices: the local comparator need only be
correct after its input comparison has been identified as the original one. -/
theorem godelPresentedFiniteHistory_eq_of_recursion {A R k F : V}
    (hk : k ∈ (ω : V)) (hF : IsFunction F) (hd : domain F = succ k)
    (hZero : F ‘ (0 : V) = godelPresentedRoundTable A R 0)
    (hStep : ∀ i ∈ k,
      F ‘ i = godelPresentedRoundTable A R i →
      F ‘ (succ i) = godelPresentedRoundTable A R (succ i)) :
    F = godelPresentedFiniteHistory A R k :=
  classFunctionRestriction_eq_of_finite_recursion (godelPresentedRoundTable A R)
    (by zdef) hk hF hd hZero hStep

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedTableSupport -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Uniform support of all saturated round tables, independent of the round or order.
Only their rows, not the whole tables, are claimed to be in this fixed stage. -/
theorem godelPresentedRoundTable_subset_advance_seven {α : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (R k : V) :
    godelPresentedRoundTable (constructibleHierarchy α) R k ⊆
      constructibleHierarchy (constructibleStageAdvance α 7) := by
  intro z hz
  obtain ⟨p, hp, q, hq, rfl⟩ :=
    mem_prod_iff.mp (godelPresentedRoundTable_subset_pool_product _ R k z hz)
  have hP := internalGodelPresentationPool_subset_constructibleHierarchy_advance_five hα hω
  exact kpair_mem_constructibleHierarchy_advance_two (constructibleStageAdvance_isOrdinal hα 5)
    (hP p hp) (hP q hq)

/-- Parameter order for one native successor check: k, its successor, the pool,
the depth and equality tables, the preceding order, the label order and the witness bound. -/
noncomputable def godelPresentedSuccessorParams (A k T W : V) : Fin 8 → V :=
  ![k, succ k, internalGodelPresentationPool A, internalGodelExpressionDepthTable,
    internalGodelIndependentEqualityQueries A, T, godelOrderingLabelOrder, W]

theorem godelPresentedSuccessorParams_mem {α M k T : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hk : k ∈ (ω : V)) (hT : T ∈ M) :
    ∀ i, godelPresentedSuccessorParams (constructibleHierarchy α) k T
      (constructibleHierarchy (constructibleStageAdvance α 5)) i ∈ M := by
  have hUp {j : ℕ} (hj : j ≤ 9) := subset_trans (constructibleHierarchy_advance_mono hα hj) hBound
  have hHF := subset_trans
    (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
    (hUp (show 0 ≤ 9 by decide))
  have hL : (godelOrderingLabelDomain : V) ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 5))
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 2))
  intro i
  fin_cases i
  · exact hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hk)
  · exact hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hk))
  · exact hUp (show 6 ≤ 9 by decide) _
      (internalGodelPresentationPool_mem_constructibleHierarchy_advance_six hα hω)
  · exact hUp (show 1 ≤ 9 by decide) _
      (internalGodelExpressionDepthTable_mem_constructibleHierarchy_succ hα hω)
  · exact hBound _
      (internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_advance_nine hα hω)
  · exact hT
  · exact hHF _ (isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
      (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy hL hL)
      godelOrderingLabelOrder_isWellOrderOn.1.subset_prod)
  · exact hUp (show 6 ≤ 9 by decide) _
      (constructibleHierarchy_mem_succ (constructibleStageAdvance_isOrdinal hα 5))

/-- To admit an output *inside* a limit rather than one stage beyond it,
combine a fixed lower support stage with the stage of the varying parameter. -/
theorem exists_inner_constructibleStage_above_with_param {δ γ t : V}
    (hδ : IsLimitOrdinal δ) (hγδ : γ ∈ δ) (ht : t ∈ constructibleHierarchy δ) :
    ∃ β ∈ δ, constructibleHierarchy γ ⊆ constructibleHierarchy β ∧ t ∈
      constructibleHierarchy β := by
  obtain ⟨η, hηδ, htη⟩ := (mem_constructibleHierarchy_limit hδ).mp ht
  let := hδ.1.of_mem hηδ
  let := hδ.1.of_mem hγδ
  rcases IsOrdinal.subset_or_supset (α := γ) (β := η) with h | h
  · exact ⟨η, hηδ, constructibleHierarchy_mono inferInstance inferInstance h, htη⟩
  · exact ⟨γ, hγδ, subset_refl _, constructibleHierarchy_mono inferInstance inferInstance h _ htη⟩

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedSeedTableLocal -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The actual saturated seed table belongs to the very next Def stage:
only the seed order itself, not a presentation-wise denotation map or the
pulled-back order, is assumed to belong to the current stage. -/
theorem godelPresentedRoundTable_zero_mem_constructibleHierarchy_succ {α β R : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hR : R ⊆ (constructibleHierarchy α ∪ {constructibleHierarchy α}) ×ˢ
      (constructibleHierarchy α ∪ {constructibleHierarchy α})) (hRMem : R ∈
        constructibleHierarchy β) :
    godelPresentedRoundTable (constructibleHierarchy α) R 0 ∈ constructibleHierarchy (succ β) := by
  let A := constructibleHierarchy α
  let M := constructibleHierarchy β
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let e : Fin 4 → V := ![A, P, E, R]
  have hUp {j : ℕ} (hj : j ≤ 9) :
      constructibleHierarchy (constructibleStageAdvance α j) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hj) hBound
  have hA : A ∈ M := hUp (show 1 ≤ 9 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hP : P ∈ M := hUp (show 6 ≤ 9 by decide) _
    (internalGodelPresentationPool_mem_constructibleHierarchy_advance_six hα hω)
  have hE : E ∈ M :=
    hBound _ (internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_advance_nine hα hω)
  have he : ∀ i, e i ∈ M := by
    intro i
    fin_cases i
    · exact hA
    · exact hP
    · exact hE
    · exact hRMem
  have hM := constructibleHierarchy_isTransitive hβ
  rw [constructibleHierarchy_succ hβ]
  apply mem_definablePowerSet_of_localRelation hM (#1 : Semiterm ℒₛₑₜ Empty 4)
    godelPresentedSeedLtFormula e he (godelPresentedRoundTable_subset_pool_product A R 0)
    (subset_trans (godelPresentedRoundTable_subset_advance_seven hα hω R 0) (hUp (show 7 ≤ 9 by
      decide)))
  intro p hp q hq
  change p ∈ P at hp
  change q ∈ P at hq
  have hpM := hM.transitive _ hP _ hp
  have hqM := hM.transitive _ hP _ hq
  have hEnv : ∀ i, (p :> q :> e) i ∈ M := Fin.cases hpM (Fin.cases hqM he)
  rw [godelPresentedRoundTable_zero]
  exact (evalInSet_godelPresentedSeedLtFormula_iff hM hR hp hq hEnv).trans
    (kpair_mem_godelPresentedOrderTable_iff hp hq).symm

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedSuccessorTableLocal -/

namespace FFL.FirstOrder.SetTheory
section

/-- Slots p,q,k,succ k,P,H,E,T,O,W. Compare all guarded presentations,
including those whose output first appeared before their own syntax depth. -/
def godelPresentedSuccSeenAt (i j : Fin 10) : Semisentence ℒₛₑₜ 10 :=
  godelRoundSeenFormula.subst ![.bvar i, #4, .bvar j, #5, #6]

def godelPresentedSuccessorPairFormula : Semisentence ℒₛₑₜ 10 :=
  boundedPairMemGraph #7 #0 #1 ⋎
    ((godelPresentedSuccSeenAt 0 2 ⋏ (godelPresentedSuccSeenAt 1 3 ⋏ ∼ godelPresentedSuccSeenAt 1
      2)) ⋎
      (godelPresentedSuccSeenAt 0 3 ⋏ ((∼ godelPresentedSuccSeenAt 0 2) ⋏
        (godelPresentedSuccSeenAt 1 3 ⋏ ((∼ godelPresentedSuccSeenAt 1 2) ⋏
          godelPresentedNewRoundFormula.subst ![#0, #1, #2, #4, #5, #6, #7, #8, #9])))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Row recognition needs the preceding table, not the next table, in M.
The preceding table is the saturated relation, not just a relation on shallow syntax. -/
theorem evalInSet_godelPresentedSuccessorPairFormula {α M R k p q : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M) (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hk : k ∈ (ω : V))
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hT : godelPresentedRoundTable (constructibleHierarchy α) R k ∈ M)
    (hp : p ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hq : q ∈ internalGodelPresentationPool (constructibleHierarchy α)) :
    evalInSet M (p :> q :> godelPresentedSuccessorParams (constructibleHierarchy α) k
      (godelPresentedRoundTable (constructibleHierarchy α) R k) (constructibleHierarchy
        (constructibleStageAdvance α 5)))
      Empty.elim godelPresentedSuccessorPairFormula ↔
      ⟨p, q⟩ₖ ∈ godelPresentedRoundTable (constructibleHierarchy α) R (succ k) := by
  let A := constructibleHierarchy α
  let P := internalGodelPresentationPool A
  let H : V := internalGodelExpressionDepthTable
  let E := internalGodelIndependentEqualityQueries A
  let T := godelPresentedRoundTable A R k
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  let params := godelPresentedSuccessorParams A k T W
  let e := p :> q :> params
  have hParams : ∀ i, params i ∈ M := godelPresentedSuccessorParams_mem hα hω hBound hk hT
  have hPool : P ∈ M := hParams 2
  have he : ∀ i, e i ∈ M := Fin.cases (hM.transitive P hPool p hp)
    (Fin.cases (hM.transitive P hPool q hq) hParams)
  have hOld : evalInSet M e Empty.elim (boundedPairMemGraph #7 #0 #1) ↔ (⟨p, q⟩ₖ : V) ∈ T :=
    ((boundedPairMemGraph_membershipBounded (#7 : Semiterm ℒₛₑₜ Empty 10) #0 #1).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)).trans
      (eval_boundedPairMemGraph_iff e Empty.elim _ _ _)
  have hSeen (i j : Fin 10) (hi : e i ∈ P) (hj : e j ∈ (ω : V)) :
      evalInSet M e Empty.elim (godelPresentedSuccSeenAt i j) ↔
        godelPresentationValue A (e i) ∈ godelClosureStage (A ∪ {A}) (e j) := by
    let σ : Fin 5 → Semiterm ℒₛₑₜ Empty 10 := ![.bvar i, #4, .bvar j, #5, #6]
    have h := evalInSet_closed_subst M godelRoundSeenFormula σ e he
    have hEnv : (fun s ↦ (σ s).val e Empty.elim) = ![e i, P, e j, H, E] := by
      funext s; fin_cases s <;> rfl
    rw [hEnv] at h
    have hLocal : ∀ s, (![e i, P, e j, H, E] : Fin 5 → V) s ∈ M := by
      rw [← hEnv]
      exact fun s ↦ closedSetTerm_mem_of_assignment e he (σ s)
    exact h.trans ((evalInSet_godelRoundSeenFormula_iff (A := A) hM
      (fun _ _ hc d ↦ internalGodelExpressionDepthTable_code_iff hc d) hLocal).trans
        (isGodelRoundSeen_iff_value_mem hj hi))
  have hNew : evalInSet M e Empty.elim
      (godelPresentedNewRoundFormula.subst ![#0, #1, #2, #4, #5, #6, #7, #8, #9]) ↔
      godelPresentedNewRoundLt A k T p q := by
    let σ : Fin 9 → Semiterm ℒₛₑₜ Empty 10 := ![#0, #1, #2, #4, #5, #6, #7, #8, #9]
    have h := evalInSet_closed_subst M godelPresentedNewRoundFormula σ e he
    have hEnv : (fun s ↦ (σ s).val e Empty.elim) = ![p, q, k, P, H, E, T,
      godelOrderingLabelOrder, W] := by
      funext s; fin_cases s <;> rfl
    rw [hEnv] at h
    exact h.trans (evalInSet_godelPresentedNewRoundFormula_of_advance_nine_subset hα hω hM hBound
      hk hT hp hq)
  change evalInSet M e Empty.elim godelPresentedSuccessorPairFormula ↔ _
  rw [kpair_mem_godelPresentedRoundTable_succ_iff hk hR hp hq]
  simp only [godelPresentedSuccessorPairFormula, evalInSet_or_iff, evalInSet_and_iff,
    evalInSet_neg_iff e he, hOld, hSeen 0 2 hp hk, hSeen 1 2 hq hk,
    hSeen 0 3 hp (ω_succ_closed hk), hSeen 1 3 hq (ω_succ_closed hk), hNew]
  rfl

/-- Exact admission after a single Def step above any stage containing the
fixed support and the preceding table; no well-ordering of presentations is chosen. -/
theorem godelPresentedRoundTable_succ_mem_constructibleHierarchy_succ {α β R k : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hk : k ∈ (ω : V))
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hT : godelPresentedRoundTable (constructibleHierarchy α) R k ∈ constructibleHierarchy β) :
    godelPresentedRoundTable (constructibleHierarchy α) R (succ k) ∈
      constructibleHierarchy (succ β) := by
  let A := constructibleHierarchy α
  let T := godelPresentedRoundTable A R k
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  rw [constructibleHierarchy_succ hβ]
  apply mem_definablePowerSet_of_localRelation (constructibleHierarchy_isTransitive hβ)
    #2 godelPresentedSuccessorPairFormula (godelPresentedSuccessorParams A k T W)
    (godelPresentedSuccessorParams_mem hα hω hBound hk hT)
    (godelPresentedRoundTable_subset_pool_product A R (succ k))
    (subset_trans (godelPresentedRoundTable_subset_advance_seven hα hω R (succ k))
      (subset_trans (constructibleHierarchy_advance_mono hα (show 7 ≤ 9 by decide)) hBound))
  intro p hp q hq
  exact evalInSet_godelPresentedSuccessorPairFormula hα hω (constructibleHierarchy_isTransitive hβ)
    hBound hk hR hT hp hq

/-- The genuine graph of the successor transition. In particular an arbitrary
proposed next table cannot add non-pair rows or compare unsupported values. -/
def godelPresentedSuccessorTableGraph : Semisentence ℒₛₑₜ 9 :=
  localRelationTableGraph #2 godelPresentedSuccessorPairFormula

theorem evalInSet_godelPresentedSuccessorTableGraph_eq {α M R k D : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M) (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hk : k ∈ (ω : V))
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hT : godelPresentedRoundTable (constructibleHierarchy α) R k ∈ M) (hD : D ∈ M) :
    evalInSet M (D :> godelPresentedSuccessorParams (constructibleHierarchy α) k
      (godelPresentedRoundTable (constructibleHierarchy α) R k) (constructibleHierarchy
        (constructibleStageAdvance α 5)))
      Empty.elim godelPresentedSuccessorTableGraph ↔ D =
        godelPresentedRoundTable (constructibleHierarchy α) R (succ k) := by
  apply evalInSet_localRelationTableGraph_eq hM #2 godelPresentedSuccessorPairFormula _
    (godelPresentedSuccessorParams_mem hα hω hBound hk hT) hD
    (godelPresentedRoundTable_subset_pool_product _ R (succ k))
  intro p hp q hq
  exact evalInSet_godelPresentedSuccessorPairFormula hα hω hM hBound hk hR hT hp hq

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedSeedTableGraph -/

namespace FFL.FirstOrder.SetTheory
section

/-- Slots D,A,P,E,R. The original seed order is a parameter, but the
candidate presentation table D is never used to compare its own inputs. -/
def godelPresentedSeedTableGraph : Semisentence ℒₛₑₜ 5 :=
  localRelationTableGraph (#1 : Semiterm ℒₛₑₜ Empty 4) godelPresentedSeedLtFormula

theorem godelPresentedSeedTableGraph_membershipBounded :
    IsMembershipBounded godelPresentedSeedTableGraph :=
  boundedBinaryRelationGraph_membershipBounded _ _
    (godelPresentedSeedLtFormula_membershipBounded.subst _)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem evalInSet_godelPresentedSeedTableGraph_iff {A M D R : V} (hM : IsTransitive M)
    (hR : R ⊆ (A ∪ ({A} : V)) ×ˢ (A ∪ ({A} : V)))
    (hA : A ∈ M) (hP : internalGodelPresentationPool A ∈ M)
    (hE : internalGodelIndependentEqualityQueries A ∈ M) (hRMem : R ∈ M) (hD : D ∈ M) :
    evalInSet M ![D, A, internalGodelPresentationPool A,
      internalGodelIndependentEqualityQueries A, R]
      Empty.elim godelPresentedSeedTableGraph ↔ D = godelPresentedRoundTable A R 0 := by
  let e : Fin 4 → V := ![A, internalGodelPresentationPool A,
    internalGodelIndependentEqualityQueries A, R]
  have he : ∀ i, e i ∈ M := by
    intro i
    fin_cases i
    · exact hA
    · exact hP
    · exact hE
    · exact hRMem
  apply evalInSet_localRelationTableGraph_eq hM (#1 : Semiterm ℒₛₑₜ Empty 4)
    godelPresentedSeedLtFormula
    e he hD (godelPresentedRoundTable_subset_pool_product A R 0)
  intro p hp q hq
  change p ∈ internalGodelPresentationPool A at hp
  change q ∈ internalGodelPresentationPool A at hq
  have hEnv : ∀ i, (p :> q :> e) i ∈ M := Fin.cases (hM.transitive _ hP _ hp)
    (Fin.cases (hM.transitive _ hP _ hq) he)
  rw [godelPresentedRoundTable_zero]
  exact (evalInSet_godelPresentedSeedLtFormula_iff hM hR hp hq hEnv).trans
    (kpair_mem_godelPresentedOrderTable_iff hp hq).symm

theorem evalInSet_godelPresentedSeedTableGraph_of_advance_nine_subset {α M D R : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hR : R ⊆ (constructibleHierarchy α ∪ {constructibleHierarchy α}) ×ˢ
      (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ M) (hD : D ∈ M) :
    evalInSet M ![D, constructibleHierarchy α,
      internalGodelPresentationPool (constructibleHierarchy α),
        internalGodelIndependentEqualityQueries (constructibleHierarchy α), R]
      Empty.elim godelPresentedSeedTableGraph ↔ D =
        godelPresentedRoundTable (constructibleHierarchy α) R 0 := by
  have hUp {j : ℕ} (hj : j ≤ 9) := subset_trans (constructibleHierarchy_advance_mono hα hj) hBound
  exact evalInSet_godelPresentedSeedTableGraph_iff hM hR
    (hUp (show 1 ≤ 9 by decide) _ (constructibleHierarchy_mem_succ hα))
    (hUp (show 6 ≤ 9 by decide) _
      (internalGodelPresentationPool_mem_constructibleHierarchy_advance_six hα hω))
    (hBound _ (internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_advance_nine hα
      hω))
    hRMem hD

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedUniformTableBound -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- All actual round tables are definable over the *same* carrier, even
for internally finite indices not represented by a Lean natural. The
previous table need not be an element of that carrier. -/
theorem godelPresentedRoundTable_mem_fixed_definablePowerSet {α B R : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hB : IsTransitive B) (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ B)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hZero : godelPresentedRoundTable (constructibleHierarchy α) R 0 ∈ definablePowerSet B) :
    ∀ k ∈ (ω : V), godelPresentedRoundTable (constructibleHierarchy α) R k ∈
      definablePowerSet B := by
  let A := constructibleHierarchy α
  have hRows (k : V) : godelPresentedRoundTable A R k ⊆ B :=
    subset_trans (godelPresentedRoundTable_subset_advance_seven hα hω R k)
      (subset_trans (constructibleHierarchy_advance_mono hα (show 7 ≤ 9 by decide)) hBound)
  apply naturalNumber_induction (P := fun k ↦ godelPresentedRoundTable A R k ∈ definablePowerSet B)
    (by zdef) hZero
  intro k hk ih
  let T := godelPresentedRoundTable A R k
  let M := insert T B
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  have hM : IsTransitive M := hB.insert_of_subset (hRows k)
  have hBM : B ⊆ M := fun _ hx ↦ mem_insert.mpr (Or.inr hx)
  have hSup := subset_trans hBound hBM
  have hT : T ∈ M := mem_insert.mpr (Or.inl rfl)
  apply mem_definablePowerSet_of_mem_adjoined_definableSubset hB ih _ (hRows (succ k))
  apply mem_definablePowerSet_of_localRelation hM (#2 : Semiterm ℒₛₑₜ Empty 8)
    godelPresentedSuccessorPairFormula (godelPresentedSuccessorParams A k T W)
    (godelPresentedSuccessorParams_mem hα hω hSup hk hT)
    (godelPresentedRoundTable_subset_pool_product A R (succ k)) (subset_trans (hRows (succ k)) hBM)
  intro p hp q hq
  exact evalInSet_godelPresentedSuccessorPairFormula hα hω hM hSup hk hR hT hp hq

/-- One successor of a fixed working stage contains every table; there
is no successor-stage cost per round and no table is an input. -/
theorem godelPresentedRoundTable_mem_fixed_constructibleHierarchy_succ {α β R : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ constructibleHierarchy β) :
    ∀ k ∈ (ω : V), godelPresentedRoundTable (constructibleHierarchy α) R k ∈
      constructibleHierarchy (succ β) := by
  have hZero := godelPresentedRoundTable_zero_mem_constructibleHierarchy_succ hα hω hβ hBound
    hR.1.subset_prod hRMem
  rw [constructibleHierarchy_succ hβ] at hZero ⊢
  exact godelPresentedRoundTable_mem_fixed_definablePowerSet hα hω
    (constructibleHierarchy_isTransitive hβ) hBound hR hZero

/-- The finite graph, including its last table, fits four stages above
the seed and fixed support, independently of its native length. -/
theorem godelPresentedFiniteHistory_mem_fixed_advance_four {α β R : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ constructibleHierarchy β) :
    ∀ k ∈ (ω : V), godelPresentedFiniteHistory (constructibleHierarchy α) R k ∈
      constructibleHierarchy (constructibleStageAdvance β 4) := by
  intro k hk
  have hωβ := subset_trans hω (subset_trans
    (constructibleHierarchy_advance_mono hα (show 0 ≤ 9 by decide)) hBound)
  apply godelPresentedFiniteHistory_mem_constructibleHierarchy_advance_three hβ.succ
    (subset_trans hωβ (constructibleHierarchy_subset_succ hβ)) hk
  exact fun j hj ↦
    godelPresentedRoundTable_mem_fixed_constructibleHierarchy_succ hα hω hβ hBound hR hRMem j
    (IsOrdinal.ω.transitive _ (ω_succ_closed hk) j hj)

/-- At a later limit the *same strictly earlier stage* contains all the
native finite histories. Individual membership in the limit stage alone
would not supply this uniform bound. -/
theorem exists_uniform_inner_stage_godelPresentedFiniteHistories {α δ R : V}
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ constructibleHierarchy δ) :
    ∃ γ ∈ δ, ∀ k ∈ (ω : V), godelPresentedFiniteHistory (constructibleHierarchy α) R k ∈
      constructibleHierarchy γ := by
  obtain ⟨β, hβδ, hBound, hRβ⟩ := exists_inner_constructibleStage_above_with_param hδ
    (constructibleStageAdvance_mem_limit hδ hαδ 9) hRMem
  exact ⟨constructibleStageAdvance β 4, constructibleStageAdvance_mem_limit hδ hβδ 4,
    godelPresentedFiniteHistory_mem_fixed_advance_four (hδ.1.of_mem hαδ) hω (hδ.1.of_mem hβδ)
      hBound hR hRβ⟩

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedHistoryCheck -/

namespace FFL.FirstOrder.SetTheory
section

def godelPresentedHistoryInit : Semisentence ℒₛₑₜ 8 :=
  godelPresentedSeedTableGraph.subst ![#0, #1, #2, #3, #4]

def godelPresentedHistoryStep : Semisentence ℒₛₑₜ 11 :=
  godelPresentedSuccessorTableGraph.subst ![#0, #1, #2, #5, #8, #6, #3, #9, #10]

/-- One fixed formula for every native history. Slots F,k,succ(k),U,0,
A, P, E, R, H, O, W. Neither the preceding table nor a denotation function
is an input to this checker. -/
def godelPresentedHistoryCheck : Semisentence ℒₛₑₜ 12 :=
  localFiniteHistoryCheck (n := 7) godelPresentedHistoryInit godelPresentedHistoryStep

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def godelPresentedHistoryParams (A R W : V) : Fin 7 → V :=
  ![A, internalGodelPresentationPool A, internalGodelIndependentEqualityQueries A, R,
    internalGodelExpressionDepthTable, godelOrderingLabelOrder, W]

/-- On *any* candidate graph in a transitive set above the fixed support,
the checker accepts precisely the canonical sequence, with all of its
values in the displayed bound U. No well-ordering of syntax is chosen. -/
theorem evalInSet_godelPresentedHistoryCheck_eq {α M R k F U : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M) (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hk : k ∈ (ω : V))
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ M) (hF : F ∈ M) (hU : U ∈ M) :
    evalInSet M (F :> k :> succ k :> U :> (0 : V) :>
      godelPresentedHistoryParams (constructibleHierarchy α) R
        (constructibleHierarchy (constructibleStageAdvance α 5))) Empty.elim
          godelPresentedHistoryCheck ↔
      F ∈ U ^ succ k ∧ F = godelPresentedFiniteHistory (constructibleHierarchy α) R k := by
  let A := constructibleHierarchy α
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  let G := godelPresentedRoundTable A R
  let e := godelPresentedHistoryParams A R W
  have hArgs := godelPresentedSuccessorParams_mem (T := R) hα hω hBound hk hRMem
  have hA : A ∈ M := hBound _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 9 by decide) _
    (constructibleHierarchy_mem_succ hα))
  have hNat : (ω : V) ⊆ M := subset_trans hω
    (subset_trans (constructibleHierarchy_advance_mono hα (show 0 ≤ 9 by decide)) hBound)
  have he : ∀ j, e j ∈ M := by
    intro j
    fin_cases j
    · exact hA
    · exact hArgs 2
    · exact hArgs 4
    · exact hRMem
    · exact hArgs 3
    · exact hArgs 6
    · exact hArgs 7
  have hG : ℒₛₑₜ-function₁[V] G :=
    Language.DefinableFunction₃.comp (F := godelPresentedRoundTable)
      (.const A) (.const R) (.projection 0)
  apply evalInSet_localFiniteHistoryCheck_eq hM godelPresentedHistoryInit godelPresentedHistoryStep
    e he hk hF (hArgs 0) (hArgs 1) hU (hNat _ zero_mem_ω) G hG
  · intro t ht
    let σ : Fin 5 → Semiterm ℒₛₑₜ Empty 8 := ![#0, #1, #2, #3, #4]
    let w := t :> e
    have hw : ∀ j, w j ∈ M := Fin.cases ht he
    have h := evalInSet_closed_subst M godelPresentedSeedTableGraph σ w hw
    have hEnv : (fun j ↦ (σ j).val w Empty.elim) =
        ![t, A, internalGodelPresentationPool A, internalGodelIndependentEqualityQueries A, R] := by
      funext j; fin_cases j <;> rfl
    rw [hEnv] at h
    exact h.trans (evalInSet_godelPresentedSeedTableGraph_of_advance_nine_subset hα hω hM hBound
      hR.1.subset_prod hRMem ht)
  · intro i hi hT y hy
    have hiω := IsOrdinal.ω.transitive _ hk _ hi
    let σ : Fin 9 → Semiterm ℒₛₑₜ Empty 11 := ![#0, #1, #2, #5, #8, #6, #3, #9, #10]
    let w := y :> i :> succ i :> G i :> e
    have hw : ∀ j, w j ∈ M := Fin.cases hy (Fin.cases (hNat _ hiω)
      (Fin.cases (hNat _ (ω_succ_closed hiω)) (Fin.cases hT he)))
    have h := evalInSet_closed_subst M godelPresentedSuccessorTableGraph σ w hw
    have hEnv : (fun j ↦ (σ j).val w Empty.elim) =
        (y :> godelPresentedSuccessorParams A i (G i) W) := by
      funext j; fin_cases j <;> rfl
    rw [hEnv] at h
    exact h.trans (evalInSet_godelPresentedSuccessorTableGraph_eq hα hω hM hBound hiω hR hT hy)

/-- Every history of a native round is a genuine function into the same
set of allowed tables, independent of the length of the history. -/
theorem godelPresentedFiniteHistory_mem_fixed_table_space {α β R k : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ constructibleHierarchy β) (hk : k ∈ (ω : V)) :
    godelPresentedFiniteHistory (constructibleHierarchy α) R k ∈
      constructibleHierarchy (succ β) ^ succ k := by
  let F := godelPresentedFiniteHistory (constructibleHierarchy α) R k
  have hF : F ∈ range F ^ succ k := by
    simpa only [domain_godelPresentedFiniteHistory] using (godelPresentedFiniteHistory.isFunction
      _ R k).mem_function
  apply mem_function_of_mem_function_of_subset hF
  intro T hT
  obtain ⟨j, hjT⟩ := mem_range_iff.mp hT
  obtain ⟨hj, hEq⟩ := kpair_mem_godelPresentedFiniteHistory_iff.mp hjT
  rw [hEq]
  exact godelPresentedRoundTable_mem_fixed_constructibleHierarchy_succ hα hω hβ hBound hR hRMem j
    (IsOrdinal.ω.transitive _ (ω_succ_closed hk) j hj)

/-- Positive certificate in any transitive carrier containing L_(β+4).
All rounds use the same U=L_(β+1), and no table or history is supplied. -/
theorem godelPresentedHistoryCheck_fixed_advance_four {α β M R k : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ constructibleHierarchy β) (hM : IsTransitive M)
    (hFour : constructibleHierarchy (constructibleStageAdvance β 4) ⊆ M) (hk : k ∈ (ω : V)) :
    evalInSet M (godelPresentedFiniteHistory (constructibleHierarchy α) R k :> k :> succ k :>
      constructibleHierarchy (succ β) :> (0 : V) :> godelPresentedHistoryParams
        (constructibleHierarchy α) R
        (constructibleHierarchy (constructibleStageAdvance α 5))) Empty.elim
          godelPresentedHistoryCheck := by
  have hUp {j : ℕ} (hj : j ≤ 4) := subset_trans (constructibleHierarchy_advance_mono hβ hj) hFour
  have hβM : constructibleHierarchy β ⊆ M := hUp (show 0 ≤ 4 by decide)
  exact (evalInSet_godelPresentedHistoryCheck_eq hα hω hM (subset_trans hBound hβM) hk hR
    (hβM _ hRMem) (hFour _ (godelPresentedFiniteHistory_mem_fixed_advance_four hα hω hβ hBound hR
      hRMem k hk))
    (hUp (show 2 ≤ 4 by decide) _ (constructibleHierarchy_mem_succ hβ.succ))).mpr
      ⟨godelPresentedFiniteHistory_mem_fixed_table_space hα hω hβ hBound hR hRMem hk, rfl⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructiblePresentedDefTransfer -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem exists_godelPresentation_of_mem_definablePowerSet {A x : V}
    (hx : x ∈ definablePowerSet A) :
    ∃ p ∈ internalGodelPresentationPool A, godelPresentationValue A p = x := by
  obtain ⟨n, v, c, hv, hc, rfl⟩ := internallyGodelGenerated_of_mem_definablePowerSet hx
  exact ⟨internalGodelPresentationCode n c v, internalGodelPresentationCode_mem_pool_iff.mpr ⟨hc,
    hv⟩,
    godelPresentationValue_code A n c v⟩

/-- A fixed five successors above the seed order and the support suffice for
the actual Def order, with its original least-code and nesting-depth conventions. -/
theorem godelDefinablePowerSetOrder_mem_of_fixed_comparison {α β Q : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hRβ : godelOrderingSeedOrder Q (constructibleHierarchy α) ∈ constructibleHierarchy β) :
    ∀ (cmp : Semisentence ℒₛₑₜ 11), (∀ p ∈ internalGodelPresentationPool (constructibleHierarchy α),
      ∀ q ∈ internalGodelPresentationPool (constructibleHierarchy α),
      evalInSet (constructibleHierarchy (constructibleStageAdvance β 4)) (p :> q :>
        constructibleHierarchy (succ β) :> (0 : V) :>
        godelPresentedHistoryParams (constructibleHierarchy α) (godelOrderingSeedOrder Q
          (constructibleHierarchy α))
          (constructibleHierarchy (constructibleStageAdvance α 5))) Empty.elim cmp ↔
        (⟨godelPresentationValue (constructibleHierarchy α) p,
          godelPresentationValue (constructibleHierarchy α) q⟩ₖ : V) ∈
          godelOrderingHullOrder (godelOrderingSeedOrder Q (constructibleHierarchy α))
            (constructibleHierarchy α ∪ {constructibleHierarchy α})) →
    godelDefinablePowerSetOrder Q (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance β 5) := by
  intro cmp hCmp
  let A := constructibleHierarchy α
  let D := constructibleHierarchy (succ α)
  let R := godelOrderingSeedOrder Q A
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let H : V := internalGodelExpressionDepthTable
  let O : V := godelOrderingLabelOrder
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  let U := constructibleHierarchy (succ β)
  let S := internalGodelFullOutputSubsetQueries A
  let M := constructibleHierarchy (constructibleStageAdvance β 4)
  let e : Fin 11 → V := ![D, U, 0, A, P, E, R, H, O, W, S]
  have hM : IsTransitive M :=
    constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hβ 4)
  have hβM : constructibleHierarchy β ⊆ M :=
    constructibleHierarchy_advance_mono hβ (show 0 ≤ 4 by decide)
  have h9 := subset_trans hBound hβM
  have hUp {j : ℕ} (hj : j ≤ 9) := subset_trans (constructibleHierarchy_advance_mono hα hj) h9
  have hPars := godelPresentedSuccessorParams_mem hα hω h9 zero_mem_ω (hβM R hRβ)
  have hD : D = definablePowerSet A := constructibleHierarchy_succ hα
  have hDef : transitiveDefinablePowerSet A = D :=
    (transitiveDefinablePowerSet_of_transitive (constructibleHierarchy_isTransitive hα)).trans
      hD.symm
  have he : ∀ i, e i ∈ M := by
    intro i
    fin_cases i
    · exact hUp (show 2 ≤ 9 by decide) _ (constructibleHierarchy_mem_succ hα.succ)
    · exact constructibleHierarchy_advance_mono hβ (show 2 ≤ 4 by decide) _
        (constructibleHierarchy_mem_succ hβ.succ)
    · exact hPars 0
    · exact hUp (show 1 ≤ 9 by decide) _ (constructibleHierarchy_mem_succ hα)
    · exact hPars 2
    · exact hPars 4
    · exact hβM R hRβ
    · exact hPars 3
    · exact hPars 6
    · exact hPars 7
    · exact h9 _
        (internalGodelFullOutputSubsetQueries_mem_constructibleHierarchy_advance_nine hα hω)
  let σ : Fin 6 → Semiterm ℒₛₑₜ Empty 13 := ![#0, #1, #5, #6, #7, #12]
  let τ : Fin 11 → Semiterm ℒₛₑₜ Empty 13 := ![#0, #1, #3, #4, #5, #6, #7, #8, #9, #10, #11]
  change _ ∈ constructibleHierarchy (succ (constructibleStageAdvance β 4))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hβ 4)]
  change godelOrderingHullOrder R (A ∪ {A}) ∩ (transitiveDefinablePowerSet A ×ˢ
    transitiveDefinablePowerSet A) ∈ definablePowerSet M
  rw [hDef]
  apply mem_definablePowerSet_of_presentedRelation hM (#0 : Semiterm ℒₛₑₜ Empty 11) #4
    (godelPresentedSubsetValueFormula.subst σ) (cmp.subst τ) e he (godelPresentationValue A)
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hz
    exact hUp (show 3 ≤ 9 by decide) _ (kpair_mem_constructibleHierarchy_advance_two hα.succ hx hy)
  · intro x hx
    exact exists_godelPresentation_of_mem_definablePowerSet (hD ▸ (show x ∈ D from hx))
  · intro p hp x hx
    let v := p :> x :> e
    have hv : ∀ i, v i ∈ M :=
      Fin.cases (hM.transitive P (he 4) p hp) (Fin.cases (hM.transitive D (he 0) x hx) he)
    have hs := evalInSet_closed_subst M godelPresentedSubsetValueFormula σ v hv
    have hEnv : (fun i ↦ (σ i).val v Empty.elim) = ![p, x, A, P, E, S] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv] at hs
    have hSub := mem_power_iff.mp (definablePowerSet_subset_power A x (hD ▸ (show x ∈ D from hx)))
    have hv' : ∀ i, (![p, x, A, P, E, S] : Fin 6 → V) i ∈ M := by
      rw [← hEnv]
      exact fun i ↦ closedSetTerm_mem_of_assignment v hv (σ i)
    exact hs.trans ((evalInSet_godelPresentedSubsetValueFormula_iff (A := A) hM hp hv').trans
      (and_iff_left hSub))
  · intro p hp q hq
    let v := p :> q :> e
    have hv : ∀ i, v i ∈ M :=
      Fin.cases (hM.transitive P (he 4) p hp) (Fin.cases (hM.transitive P (he 4) q hq) he)
    have hs := evalInSet_closed_subst M cmp τ v hv
    have hEnv : (fun i ↦ (τ i).val v Empty.elim) =
        p :> q :> U :> (0 : V) :> godelPresentedHistoryParams A R W := by
      funext i; fin_cases i <;> rfl
    rw [hEnv] at hs
    exact hs.trans (hCmp p hp q hq)

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedHullLookup -/

namespace FFL.FirstOrder.SetTheory
section

/-- Local comparison of arbitrary guarded presentations in the original
whole hull. Slots p, q, U, 0, A, P, E, R, H, O, W; no previous round, table,
history, or ambient denotation is a parameter. -/
def godelPresentedHullLookupFormula : Semisentence ℒₛₑₜ 11 :=
  localEndpointLookup (n := 7) godelPresentedHistoryCheck

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

-- The proof uses only monotonicity and membership at successor stages;
-- do not unfold the ambient ordinal recursion when comparing stage bounds.
attribute [local irreducible] constructibleHierarchy

private theorem hullLookupAssignmentMem {α β M R p q : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hRMem : R ∈ constructibleHierarchy β) (hM : IsTransitive M)
    (hFour : constructibleHierarchy (constructibleStageAdvance β 4) ⊆ M)
    (hp : p ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hq : q ∈ internalGodelPresentationPool (constructibleHierarchy α)) :
    ∀ i, (p :> q :> constructibleHierarchy (succ β) :> (0 : V) :>
      godelPresentedHistoryParams (constructibleHierarchy α) R
        (constructibleHierarchy (constructibleStageAdvance α 5))) i ∈ M := by
  let A := constructibleHierarchy α
  let U := constructibleHierarchy (succ β)
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  let e := godelPresentedHistoryParams A R W
  have hUp {j : ℕ} (hj : j ≤ 4) := subset_trans (constructibleHierarchy_advance_mono hβ hj) hFour
  have hA9 : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M :=
    fun x hx ↦ hUp (show 0 ≤ 4 by decide) x (hBound x hx)
  have hRM := hUp (show 0 ≤ 4 by decide) _ hRMem
  have hArgs := godelPresentedSuccessorParams_mem (k := (0 : V)) (T := R) hα hω hA9 zero_mem_ω hRM
  have hA : A ∈ M := hA9 _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 9 by decide) _
    (constructibleHierarchy_mem_succ hα))
  have hU : U ∈ M := hUp (show 2 ≤ 4 by decide) _ (constructibleHierarchy_mem_succ hβ.succ)
  have hNat : (ω : V) ⊆ M := fun i hi ↦ hA9 i
    (constructibleHierarchy_advance_mono hα (show 0 ≤ 9 by decide) i (hω i hi))
  have he : ∀ i, e i ∈ M := by
    intro i
    fin_cases i
    · exact hA
    · exact hArgs 2
    · exact hArgs 4
    · exact hRM
    · exact hArgs 3
    · exact hArgs 6
    · exact hArgs 7
  have hAll : ∀ i, (p :> q :> U :> (0 : V) :> e) i ∈ M := Fin.cases (hM.transitive _ (hArgs 2) p hp)
    (Fin.cases (hM.transitive _ (hArgs 2) q hq) (Fin.cases hU (Fin.cases (hNat _ zero_mem_ω) he)))
  exact hAll

private theorem hullLookupSound {α β M R p q k F T : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M) (hSup : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRM : R ∈ M) (hU : constructibleHierarchy (succ β) ∈ M)
    (hp : p ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hq : q ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hk : k ∈ (ω : V)) (hF : F ∈ M) (hRow : (⟨k, T⟩ₖ : V) ∈ F) (hPair : (⟨p, q⟩ₖ : V) ∈ T)
    (hCheck : evalInSet M (F :> k :> succ k :> constructibleHierarchy (succ β) :> (0 : V) :>
      godelPresentedHistoryParams (constructibleHierarchy α) R (constructibleHierarchy
        (constructibleStageAdvance α 5)))
      Empty.elim godelPresentedHistoryCheck) :
    (⟨godelPresentationValue (constructibleHierarchy α) p,
      godelPresentationValue (constructibleHierarchy α) q⟩ₖ : V) ∈
      godelOrderingHullOrder R (constructibleHierarchy α ∪ {constructibleHierarchy α}) := by
  have hFExact := ((evalInSet_godelPresentedHistoryCheck_eq (U :=
    constructibleHierarchy (succ β)) (F := F)
    hα hω hM hSup hk hR hRM hF hU).mp hCheck).2
  rw [hFExact, kpair_mem_godelPresentedFiniteHistory_iff] at hRow
  rw [hRow.2] at hPair
  exact kpair_mem_godelOrderingHullOrder_iff.mpr
    ⟨k, hk, (kpair_mem_godelPresentedRoundTable_iff (R := R) (k := k) hp hq).mp hPair⟩

/-- Four successors above a common working stage suffice to recognize the
original hull order on full outputs of arbitrary guarded presentations.
Only the seed order is supplied; the finite history and endpoint table
are both found by the formula. -/
theorem evalInSet_godelPresentedHullLookupFormula_fixed_advance_four {α β M R p q : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hR : IsWellOrderOn R (constructibleHierarchy α ∪ {constructibleHierarchy α}))
    (hRMem : R ∈ constructibleHierarchy β) (hM : IsTransitive M)
    (hFour : constructibleHierarchy (constructibleStageAdvance β 4) ⊆ M)
    (hp : p ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hq : q ∈ internalGodelPresentationPool (constructibleHierarchy α)) :
    evalInSet M (p :> q :> constructibleHierarchy (succ β) :> (0 : V) :>
      godelPresentedHistoryParams (constructibleHierarchy α) R
        (constructibleHierarchy (constructibleStageAdvance α 5))) Empty.elim
          godelPresentedHullLookupFormula ↔
      (⟨godelPresentationValue (constructibleHierarchy α) p,
        godelPresentationValue (constructibleHierarchy α) q⟩ₖ : V) ∈
        godelOrderingHullOrder R (constructibleHierarchy α ∪ {constructibleHierarchy α}) := by
  let A := constructibleHierarchy α
  let U := constructibleHierarchy (succ β)
  let W := constructibleHierarchy (constructibleStageAdvance α 5)
  let e := godelPresentedHistoryParams A R W
  have hUp {j : ℕ} (hj : j ≤ 4) := subset_trans (constructibleHierarchy_advance_mono hβ hj) hFour
  have hA9 : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M :=
    fun x hx ↦ hUp (show 0 ≤ 4 by decide) x (hBound x hx)
  have hRM := hUp (show 0 ≤ 4 by decide) _ hRMem
  have hU := hUp (show 2 ≤ 4 by decide) _ (constructibleHierarchy_mem_succ hβ.succ)
  have hNat : (ω : V) ⊆ M := fun i hi ↦ hA9 i
    (constructibleHierarchy_advance_mono hα (show 0 ≤ 9 by decide) i (hω i hi))
  have hAll := hullLookupAssignmentMem hα hω hβ hBound hRMem hM hFour hp hq
  refine (evalInSet_localEndpointLookup_iff (n := 7) (M := M) (p := p) (q := q) (U := U) (Z :=
    (0 : V))
    hM hNat godelPresentedHistoryCheck e hAll).trans ?_
  constructor
  · rintro ⟨k, hk, F, hF, T, _hT, hRow, hPair, hCheck⟩
    exact hullLookupSound (β := β) hα hω hM hA9 hR hRM hU hp hq hk hF hRow hPair hCheck
  · intro hHull
    obtain ⟨k, hk, hPair⟩ := kpair_mem_godelOrderingHullOrder_iff.mp hHull
    let F := godelPresentedFiniteHistory A R k
    let T := godelPresentedRoundTable A R k
    have hF : F ∈ M :=
      hFour _ (godelPresentedFiniteHistory_mem_fixed_advance_four hα hω hβ hBound hR hRMem k hk)
    have hT : T ∈ M := hUp (show 1 ≤ 4 by decide) _
      (godelPresentedRoundTable_mem_fixed_constructibleHierarchy_succ hα hω hβ hBound hR hRMem k hk)
    exact ⟨k, hk, F, hF, T, hT, kpair_mem_godelPresentedFiniteHistory_iff.mpr ⟨mem_succ_self k,
      rfl⟩,
      (kpair_mem_godelPresentedRoundTable_iff hp hq).mpr hPair,
      godelPresentedHistoryCheck_fixed_advance_four hα hω hβ hBound hR hRMem hM hFour hk⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructiblePresentedDefOrder -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Uniform admission of the original successor order. β is any working
stage containing the seed order and the fixed support; the +5 cost does
not depend on the native arities, expression depths, or comparison rounds. -/
theorem godelDefinablePowerSetOrder_mem_fixed_advance_five {α β Q : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) (hβ : IsOrdinal β)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ constructibleHierarchy β)
    (hQ : IsWellOrderOn Q (constructibleHierarchy α))
    (hRβ : godelOrderingSeedOrder Q (constructibleHierarchy α) ∈ constructibleHierarchy β) :
    godelDefinablePowerSetOrder Q (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance β 5) := by
  apply godelDefinablePowerSetOrder_mem_of_fixed_comparison hα hω hβ hBound hRβ
    godelPresentedHullLookupFormula
  intro p hp q hq
  exact evalInSet_godelPresentedHullLookupFormula_fixed_advance_four hα hω hβ hBound
    (godelOrderingSeedOrder_isWellOrderOn hQ) hRβ
    (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hβ 4)) (subset_refl
      _) hp hq

end
end FFL.FirstOrder.SetTheory
