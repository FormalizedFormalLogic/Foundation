module

public import Foundation.FirstOrder.SetTheory.Constructible.GodelEquality
public import Foundation.FirstOrder.SetTheory.Constructible.GodelOperations
public import Foundation.FirstOrder.SetTheory.Constructible.GodelWellOrder
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelClosure
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelEval
public import Foundation.FirstOrder.SetTheory.Constructible.LevyCore
public import Foundation.FirstOrder.SetTheory.Constructible.OrderBasics
public import Mathlib.Tactic.FinCases

/-!
# Gödel-Presented Round Values, Membership, and Comparisons

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalGodelPresentationLocal -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A presentation is just an arity, a code, and a parameter graph.
It has the same row encoding as a subset query, but no subset guard. -/
noncomputable abbrev internalGodelPresentationCode (n c v : V) : V :=
  internalGodelSubsetQuery n c v

theorem internalGodelPresentationCode_eq_iff {n c v m d w : V} :
    internalGodelPresentationCode n c v = internalGodelPresentationCode m d w ↔
      n = m ∧ c = d ∧ v = w := by
  simp only [internalGodelPresentationCode, internalGodelSubsetQuery, kpair_iff, and_assoc]

/-- A valid presentation is supported by the seed and five successor
stages, even when its native finite arity is internally nonstandard. -/
theorem internalGodelPresentationCode_mem_constructibleHierarchy_advance_five
    {α n c v : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hc : IsInternalGodelExpression (succ n) c)
    (hv : IsInternalAssignment (constructibleHierarchy α) n v) :
    internalGodelPresentationCode n c v ∈
      constructibleHierarchy (constructibleStageAdvance α 5) := by
  have hKey : (⟨n, c⟩ₖ : V) ∈ constructibleHierarchy α :=
    cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω _
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
        (internalGodelExpression_mem_cumulativeHierarchy_omega hc))
  have hv3 := hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl _)
  exact kpair_mem_constructibleHierarchy_advance_two (constructibleStageAdvance_isOrdinal hα 3)
    (constructibleHierarchy_advance_mono hα (show 0 ≤ 3 by decide) _ hKey) hv3

/-- Literal row and assignment checks with slots N,key,p,A,n,c,v.
Syntax validity uses the independent HF grammar checker. -/
def boundedGodelPresentationGuard : Semisentence ℒₛₑₜ 7 :=
  boundedKPairGraph #2 #1 #6 ⋏
    (boundedKPairGraph #1 #4 #5 ⋏
      (boundedInsertGraph #0 #4 #4 ⋏
        (boundedNaturalGraph #4 ⋏ boundedFunctionGraph #6 #4 #3)))

theorem boundedGodelPresentationGuard_membershipBounded :
    IsMembershipBounded boundedGodelPresentationGuard :=
  .and (boundedKPairGraph_membershipBounded _ _ _)
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedNaturalGraph_membershipBounded _) (boundedFunctionGraph_membershipBounded _
          _ _))))

theorem eval_boundedGodelPresentationGuard_iff (e : Fin 7 → V) :
    V ⊧/e boundedGodelPresentationGuard ↔
      e 2 = ⟨e 1, e 6⟩ₖ ∧ e 1 = ⟨e 4, e 5⟩ₖ ∧ e 0 = succ (e 4) ∧
        IsInternalAssignment (e 3) (e 4) (e 6) := by
  simp only [boundedGodelPresentationGuard, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_boundedKPairGraph_iff, eval_boundedInsertGraph_iff,
    eval_boundedNaturalGraph_iff, eval_boundedFunctionGraph_iff, Semiterm.val_bvar,
    IsInternalAssignment, succ]

/-- The five displayed slots are p,A,n,c,v. A successful check both
decodes the row and certifies it in the original native context. -/
def internalGodelPresentationFormula : Semisentence ℒₛₑₜ 5 :=
  ∃¹ ∃¹ (boundedGodelPresentationGuard ⋏ internalGodelExpressionGrammarFormula.subst ![#0, #5])

theorem internalGodelPresentationFormula_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelPresentationFormula :=
  (((IsLevyFormula.of_bounded 𝚺 boundedGodelPresentationGuard_membershipBounded).of_zero).and
    (internalGodelExpressionGrammarFormula_sigmaOne.rew (Rew.subst ![#0, #5]))).exs.exs

/-- Soundness and completeness refer to the actual row, syntax and
assignments, not merely their traces in M. The resulting expression
output need not exist in M. -/
theorem evalInSet_internalGodelPresentationFormula_of_hf_subset {M p A n c v : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hp : p ∈ M) (hA : A ∈ M) (hn : n ∈ M) (hc : c ∈ M) (hv : v ∈ M) :
    evalInSet M ![p, A, n, c, v] Empty.elim internalGodelPresentationFormula ↔
      p = internalGodelPresentationCode n c v ∧
        IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v := by
  have hAt (t N : V) (ht : t ∈ M) (hN : N ∈ M) :
      evalInSet M (N :> t :> ![p, A, n, c, v]) Empty.elim
        (boundedGodelPresentationGuard ⋏ internalGodelExpressionGrammarFormula.subst ![#0, #5]) ↔
      (p = ⟨t, v⟩ₖ ∧ t = ⟨n, c⟩ₖ ∧ N = succ n ∧ IsInternalAssignment A n v) ∧
        IsInternalGodelExpression N c := by
    let e : Fin 7 → V := N :> t :> ![p, A, n, c, v]
    have he : ∀ i, e i ∈ M := Fin.cases hN (Fin.cases ht (Fin.cases hp (Fin.cases hA
      (Fin.cases hn (Fin.cases hc (Fin.cases hv (fun i ↦ Fin.elim0 i)))))))
    have hMat := (boundedGodelPresentationGuard_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he
      (fun i ↦ nomatch i)).trans (eval_boundedGodelPresentationGuard_iff e)
    let σ : Fin 2 → Semiterm ℒₛₑₜ Empty 7 := ![#0, #5]
    have hEnv : (fun i ↦ (σ i).val e Empty.elim) = ![N, c] := by
      funext i
      fin_cases i <;> rfl
    have hGr := evalInSet_closed_subst M internalGodelExpressionGrammarFormula σ e he
    rw [hEnv] at hGr
    have hExact := evalInSet_internalGodelExpressionGrammarFormula_of_hf_subset hM hHF
      ![N, c] (Fin.cases hN (Fin.cases hc (fun i ↦ Fin.elim0 i)))
    exact (evalInSet_and_iff M e Empty.elim _ _).trans (and_congr hMat (hGr.trans hExact))
  simp only [internalGodelPresentationFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨t, ht, N, hN, h⟩
    obtain ⟨⟨hP, rfl, rfl, hV⟩, hC⟩ := (hAt t N ht hN).mp h
    exact ⟨hP, hC, hV⟩
  · rintro ⟨hP, hC, hV⟩
    have hNHF := mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hV.1)
    have hKey := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega hV.1)
      (internalGodelExpression_mem_cumulativeHierarchy_omega hC)
    exact ⟨⟨n, c⟩ₖ, hHF _ hKey, succ n, hHF _ hNHF,
      (hAt _ _ (hHF _ hKey) (hHF _ hNHF)).mpr ⟨⟨hP, rfl, rfl, hV⟩, hC⟩⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelIndependentEqualityRelation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A typed native presentation of its full ambient output. B need not
be in A or any local checking carrier, and need not be a subset of A. -/
def IsInternalGodelPresentationOf (A p B : V) : Prop :=
  ∃ n c v : V, p = internalGodelPresentationCode n c v ∧
    IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v ∧
      B = internalGodelEval (internalGodelInputAssignment A n v) c

instance IsInternalGodelPresentationOf.definable :
    ℒₛₑₜ-relation₃[V] IsInternalGodelPresentationOf := by
  unfold IsInternalGodelPresentationOf
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  have hCode : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      w 4 = internalGodelPresentationCode (w 2) (w 1) (w 0)) :=
    Language.DefinableRel.comp (P := Eq) (.projection 4)
      (Language.DefinableFunction₃.comp (F := internalGodelSubsetQuery)
        (.projection 2) (.projection 1) (.projection 0))
  have hExpr : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      IsInternalGodelExpression (succ (w 2)) (w 1)) :=
    Language.DefinableRel.comp (P := IsInternalGodelExpression)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 2)) (.projection 1)
  have hAssign : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      IsInternalAssignment (w 3) (w 2) (w 0)) :=
    Language.DefinableRel₃.comp (P := IsInternalAssignment)
      (.projection 3) (.projection 2) (.projection 0)
  have hInput : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 6 → V ↦
      internalGodelInputAssignment (w 3) (w 2) (w 0)) :=
    Language.DefinableFunction₃.comp (F := internalGodelInputAssignment)
      (.projection 3) (.projection 2) (.projection 0)
  have hOutput : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      w 5 = internalGodelEval (internalGodelInputAssignment (w 3) (w 2) (w 0)) (w 1)) :=
    Language.DefinableRel.comp (P := Eq) (.projection 5)
      (Language.DefinableFunction₂.comp (F := internalGodelEval) hInput (.projection 1))
  exact hCode.and (hExpr.and (hAssign.and hOutput))

theorem isInternalGodelPresentationOf_code_iff {A n c v B : V} :
    IsInternalGodelPresentationOf A (internalGodelPresentationCode n c v) B ↔
      IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v ∧
        B = internalGodelEval (internalGodelInputAssignment A n v) c := by
  constructor
  · rintro ⟨m, d, w, hCode, hc, hv, hB⟩
    obtain ⟨rfl, rfl, rfl⟩ := internalGodelPresentationCode_eq_iff.mp hCode
    exact ⟨hc, hv, hB⟩
  · rintro ⟨hc, hv, hB⟩
    exact ⟨n, c, v, rfl, hc, hv, hB⟩

/-- Both presentations have independent native arities and assignments.
The common witness is the actual full output, not its carrier trace. -/
def IsInternalGodelIndependentEqualityQuery (A z : V) : Prop :=
  ∃ p q B : V, z = ⟨p, q⟩ₖ ∧
    IsInternalGodelPresentationOf A p B ∧ IsInternalGodelPresentationOf A q B

instance IsInternalGodelIndependentEqualityQuery.definable :
    ℒₛₑₜ-relation[V] IsInternalGodelIndependentEqualityQuery := by
  unfold IsInternalGodelIndependentEqualityQuery
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  exact (Language.DefinableRel.comp (P := Eq) (.projection 4)
      (Language.DefinableFunction₂.comp (F := kpair) (.projection 2) (.projection 1))).and
    ((Language.DefinableRel₃.comp (P := IsInternalGodelPresentationOf)
      (.projection 3) (.projection 2) (.projection 0)).and
      (Language.DefinableRel₃.comp (P := IsInternalGodelPresentationOf)
        (.projection 3) (.projection 1) (.projection 0)))

/-- Pool of actual valid presentations, bounded by HF keys and native
finite assignments. No output set or evaluation graph is stored in a row. -/
noncomputable def internalGodelPresentationPool (A : V) : V :=
  sep (cumulativeHierarchy (ω : V) ×ˢ internalFiniteAssignments A)
    (fun p ↦ ∃ B, IsInternalGodelPresentationOf A p B)
    (Language.Definable.exs
      (Language.DefinableRel₃.comp (P := IsInternalGodelPresentationOf)
        (.const A) (.projection 1) (.projection 0)))

theorem mem_internalGodelPresentationPool_iff {A p : V} :
    p ∈ internalGodelPresentationPool A ↔ ∃ B, IsInternalGodelPresentationOf A p B := by
  rw [internalGodelPresentationPool, mem_sep_iff]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨B, hB⟩
    refine ⟨?_, B, hB⟩
    obtain ⟨n, c, v, rfl, hc, hv, _hOutput⟩ := hB
    exact mem_prod_iff.mpr ⟨⟨n, c⟩ₖ,
      isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
        (internalGodelExpression_mem_cumulativeHierarchy_omega hc),
      v, hv.mem_internalFiniteAssignments, rfl⟩

instance internalGodelPresentationPool.definable :
    ℒₛₑₜ-function₁[V] internalGodelPresentationPool := by
  let : ℒₛₑₜ-relation[V] (fun a b : V ↦ a ∈ b) := by zdef
  have h : ℒₛₑₜ-relation[V] (fun P A : V ↦
      ∀ p, p ∈ P ↔ ∃ B, IsInternalGodelPresentationOf A p B) := by zdef
  apply h.of_iff
  intro e
  simp only [mem_ext_iff, mem_internalGodelPresentationPool_iff]
  rfl

/-- The ambient whole relation is Separation on the valid presentation
pool product. Local checking and fixed-stage admission are separate. -/
noncomputable def internalGodelIndependentEqualityQueries (A : V) : V :=
  sep (internalGodelPresentationPool A ×ˢ internalGodelPresentationPool A)
    (IsInternalGodelIndependentEqualityQuery A)
    (Language.DefinableRel.comp (P := IsInternalGodelIndependentEqualityQuery)
      (.const A) (.projection 0))

theorem mem_internalGodelIndependentEqualityQueries_iff {A z : V} :
    z ∈ internalGodelIndependentEqualityQueries A ↔
      IsInternalGodelIndependentEqualityQuery A z := by
  rw [internalGodelIndependentEqualityQueries, mem_sep_iff]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨p, q, B, rfl, hp, hq⟩ := h
    exact kpair_mem_iff.mpr ⟨mem_internalGodelPresentationPool_iff.mpr ⟨B, hp⟩,
      mem_internalGodelPresentationPool_iff.mpr ⟨B, hq⟩⟩

instance internalGodelIndependentEqualityQueries.membership_definable :
    ℒₛₑₜ-relation[V] (fun z A : V ↦ z ∈ internalGodelIndependentEqualityQueries A) := by
  have h := Language.DefinableRel.comp (L := ℒₛₑₜ) (P :=
    IsInternalGodelIndependentEqualityQuery (V := V))
    (.projection (1 : Fin 2)) (.projection 0)
  apply h.of_iff
  intro e
  exact mem_internalGodelIndependentEqualityQueries_iff

instance internalGodelIndependentEqualityQueries.definable :
    ℒₛₑₜ-function₁[V] internalGodelIndependentEqualityQueries := by
  let : ℒₛₑₜ-relation[V] (fun a b : V ↦ a ∈ b) := by zdef
  have h : ℒₛₑₜ-relation[V] (fun Q A : V ↦
      ∀ z, z ∈ Q ↔ IsInternalGodelIndependentEqualityQuery A z) := by zdef
  apply h.of_iff
  intro e
  simp only [mem_ext_iff, mem_internalGodelIndependentEqualityQueries_iff]
  rfl

theorem isInternalGodelIndependentEqualityQuery_code_iff {A n c v m d w : V} :
    IsInternalGodelIndependentEqualityQuery A
      ⟨internalGodelPresentationCode n c v, internalGodelPresentationCode m d w⟩ₖ ↔
      IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v ∧
      IsInternalGodelExpression (succ m) d ∧ IsInternalAssignment A m w ∧
        internalGodelEval (internalGodelInputAssignment A n v) c =
          internalGodelEval (internalGodelInputAssignment A m w) d := by
  constructor
  · rintro ⟨p, q, B, hRow, hp, hq⟩
    obtain ⟨hP, hQ⟩ := kpair_iff.mp hRow
    rw [← hP] at hp
    rw [← hQ] at hq
    obtain ⟨hc, hv, hB⟩ := isInternalGodelPresentationOf_code_iff.mp hp
    obtain ⟨hd, hw, hB'⟩ := isInternalGodelPresentationOf_code_iff.mp hq
    exact ⟨hc, hv, hd, hw, hB.symm.trans hB'⟩
  · rintro ⟨hc, hv, hd, hw, hEq⟩
    exact ⟨internalGodelPresentationCode n c v, internalGodelPresentationCode m d w,
      internalGodelEval (internalGodelInputAssignment A n v) c, rfl,
      ⟨n, c, v, rfl, hc, hv, rfl⟩, ⟨m, d, w, rfl, hd, hw, hEq⟩⟩

theorem internalGodelIndependentEqualityQuery_mem_iff {A n c v m d w : V} :
    (⟨internalGodelPresentationCode n c v, internalGodelPresentationCode m d w⟩ₖ : V) ∈
      internalGodelIndependentEqualityQueries A ↔
      IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v ∧
      IsInternalGodelExpression (succ m) d ∧ IsInternalAssignment A m w ∧
        internalGodelEval (internalGodelInputAssignment A n v) c =
          internalGodelEval (internalGodelInputAssignment A m w) d :=
  mem_internalGodelIndependentEqualityQueries_iff.trans
    isInternalGodelIndependentEqualityQuery_code_iff

theorem internalGodelPresentationPool_subset_constructibleHierarchy_advance_five
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    internalGodelPresentationPool (constructibleHierarchy α) ⊆
      constructibleHierarchy (constructibleStageAdvance α 5) := by
  intro p hp
  obtain ⟨B, n, c, v, rfl, hc, hv, _hB⟩ := mem_internalGodelPresentationPool_iff.mp hp
  exact internalGodelPresentationCode_mem_constructibleHierarchy_advance_five hα hω hc hv

/-- Each actual independent-equality row is supported by seven stages.
This is a row-subset bound, not membership of the whole relation. -/
theorem internalGodelIndependentEqualityQueries_subset_constructibleHierarchy_advance_seven
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    internalGodelIndependentEqualityQueries (constructibleHierarchy α) ⊆
      constructibleHierarchy (constructibleStageAdvance α 7) := by
  intro z hz
  obtain ⟨p, q, B, rfl, hp, hq⟩ := mem_internalGodelIndependentEqualityQueries_iff.mp hz
  have hP : p ∈ constructibleHierarchy (constructibleStageAdvance α 5) :=
    internalGodelPresentationPool_subset_constructibleHierarchy_advance_five hα hω p
      (mem_internalGodelPresentationPool_iff.mpr ⟨B, hp⟩)
  have hQ : q ∈ constructibleHierarchy (constructibleStageAdvance α 5) :=
    internalGodelPresentationPool_subset_constructibleHierarchy_advance_five hα hω q
      (mem_internalGodelPresentationPool_iff.mpr ⟨B, hq⟩)
  simpa only [constructibleStageAdvance] using kpair_mem_constructibleHierarchy_advance_two
    (constructibleStageAdvance_isOrdinal hα 5) hP hQ

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedRoundValues -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Ambient denotation of a raw presentation. This function is used to
state correctness, not as a parameter of the local comparison. -/
noncomputable def godelPresentationValue (A p : V) : V :=
  internalGodelEval
    (internalGodelInputAssignment A (kpair.π₁ (kpair.π₁ p)) (kpair.π₂ p))
    (kpair.π₂ (kpair.π₁ p))

instance godelPresentationValue.definable : ℒₛₑₜ-function₂[V] godelPresentationValue := by
  unfold godelPresentationValue
  zdef

@[simp] theorem godelPresentationValue_code (A n c v : V) :
    godelPresentationValue A (internalGodelPresentationCode n c v) =
      internalGodelEval (internalGodelInputAssignment A n v) c := by
  simp only [godelPresentationValue, internalGodelPresentationCode, internalGodelSubsetQuery,
    kpair.π₁_kpair, kpair.π₂_kpair]

/-- Full output is unique on the guarded native presentation pool. -/
theorem isInternalGodelPresentationOf_iff_value {A p x : V}
    (hp : p ∈ internalGodelPresentationPool A) :
    IsInternalGodelPresentationOf A p x ↔ x = godelPresentationValue A p := by
  obtain ⟨_, n, c, v, rfl, hc, hv, _⟩ := mem_internalGodelPresentationPool_iff.mp hp
  simp only [isInternalGodelPresentationOf_code_iff, godelPresentationValue_code, hc, hv, true_and]

/-- Equality in the collected relation is equality of the full
denotations, not equality of syntax or of traces in the input carrier. -/
theorem kpair_mem_internalGodelIndependentEqualityQueries_iff_value {A p q : V}
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    (⟨p, q⟩ₖ : V) ∈ internalGodelIndependentEqualityQueries A ↔
      godelPresentationValue A p = godelPresentationValue A q := by
  obtain ⟨_, n, c, v, rfl, hc, hv, _⟩ := mem_internalGodelPresentationPool_iff.mp hp
  obtain ⟨_, m, d, w, rfl, hd, hw, _⟩ := mem_internalGodelPresentationPool_iff.mp hq
  simp only [internalGodelIndependentEqualityQuery_mem_iff,
    godelPresentationValue_code, hc, hv, hd, hw, true_and]

/-- Depth is a bound on this actual code, not an existential assertion
that its output has some shallow presentation. -/
def IsGodelRoundPresentation (A k p : V) : Prop :=
  p ∈ internalGodelPresentationPool A ∧
    internalGodelExpressionDepth (kpair.π₂ (kpair.π₁ p)) ⊆ k

instance IsGodelRoundPresentation.definable : ℒₛₑₜ-relation₃[V] IsGodelRoundPresentation := by
  unfold IsGodelRoundPresentation
  zdef

theorem isGodelRoundPresentation_code_iff {A k n c v : V} :
    IsGodelRoundPresentation A k (internalGodelPresentationCode n c v) ↔
      IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v ∧
        internalGodelExpressionDepth c ⊆ k := by
  have hRead : kpair.π₂ (kpair.π₁ (internalGodelPresentationCode n c v)) = c := by
    simp only [internalGodelPresentationCode, internalGodelSubsetQuery, kpair.π₁_kpair,
      kpair.π₂_kpair]
  rw [IsGodelRoundPresentation, mem_internalGodelPresentationPool_iff, hRead]
  constructor
  · rintro ⟨⟨_, hx⟩, hk⟩
    obtain ⟨hc, hv, _⟩ := isInternalGodelPresentationOf_code_iff.mp hx
    exact ⟨hc, hv, hk⟩
  · rintro ⟨hc, hv, hk⟩
    exact ⟨⟨_, isInternalGodelPresentationOf_code_iff.mpr ⟨hc, hv, rfl⟩⟩, hk⟩

theorem IsGodelRoundPresentation.value_mem_closureStage {A k p : V}
    (hp : IsGodelRoundPresentation A k p) (hk : k ∈ (ω : V)) :
    godelPresentationValue A p ∈ godelClosureStage (A ∪ ({A} : V)) k := by
  obtain ⟨_, n, c, v, rfl, _hc, _hv, _⟩ := mem_internalGodelPresentationPool_iff.mp hp.1
  obtain ⟨hc, hv, hDepth⟩ := isGodelRoundPresentation_code_iff.mp hp
  exact (mem_godelClosureStage_iff_internalGodelDepthPresentation hk).mpr
    ⟨n, c, v, hc, hv, hDepth, godelPresentationValue_code A n c v⟩

/-- Every old round value is denoted by an actual typed code of bounded
depth. This supplies representations, not an injection of old values. -/
theorem exists_godelRoundPresentation_iff {A k x : V} (hk : k ∈ (ω : V)) :
    (∃ p, IsGodelRoundPresentation A k p ∧ godelPresentationValue A p = x) ↔
      x ∈ godelClosureStage (A ∪ ({A} : V)) k := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.value_mem_closureStage hk
  · intro hx
    obtain ⟨n, c, v, hc, hv, hDepth, hxEq⟩ :=
      (mem_godelClosureStage_iff_internalGodelDepthPresentation hk).mp hx
    exact ⟨internalGodelPresentationCode n c v,
      isGodelRoundPresentation_code_iff.mpr ⟨hc, hv, hDepth⟩,
      (godelPresentationValue_code A n c v).trans hxEq.symm⟩

/-- The two arguments of any original operation code have bounded-depth
presentations in one shared context. Amalgamation does not move either
full output or increase either presentation's depth. -/
theorem exists_shared_godelRoundPresentations {A k x y : V}
    (hk : k ∈ (ω : V)) (hx : x ∈ godelClosureStage (A ∪ ({A} : V)) k)
    (hy : y ∈ godelClosureStage (A ∪ ({A} : V)) k) :
    ∃ n c d v : V, IsGodelRoundPresentation A k (internalGodelPresentationCode n c v) ∧
      IsGodelRoundPresentation A k (internalGodelPresentationCode n d v) ∧
      godelPresentationValue A (internalGodelPresentationCode n c v) = x ∧
      godelPresentationValue A (internalGodelPresentationCode n d v) = y := by
  obtain ⟨n, c, v, hc, hv, hC, hxEq⟩ :=
    (mem_godelClosureStage_iff_internalGodelDepthPresentation hk).mp hx
  obtain ⟨m, d, w, hd, hw, hD, hyEq⟩ :=
    (mem_godelClosureStage_iff_internalGodelDepthPresentation hk).mp hy
  obtain ⟨j, u, ρ, χ, hu, hρ, hχ, hρEq, hχEq⟩ := hv.amalgamate_godelInputs hw
  refine ⟨j, internalGodelReindex ρ c, internalGodelReindex χ d, u, ?_, ?_, ?_, ?_⟩
  · exact isGodelRoundPresentation_code_iff.mpr
      ⟨hc.reindex (ω_succ_closed hu.1) hρ, hu, by rwa [internalGodelExpressionDepth_reindex hc]⟩
  · exact isGodelRoundPresentation_code_iff.mpr
      ⟨hd.reindex (ω_succ_closed hu.1) hχ, hu, by rwa [internalGodelExpressionDepth_reindex hd]⟩
  · rw [godelPresentationValue_code, hc.eval_reindex (fun i hi ↦ (hρEq i hi).symm), ← hxEq]
  · rw [godelPresentationValue_code, hd.eval_reindex (fun i hi ↦ (hχEq i hi).symm), ← hyEq]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelIndependentEqualityCollection -/

namespace FFL.FirstOrder.SetTheory
section

/-- Row predicate on [z,A]. The two presentations are decoded and
guarded separately before their independently parameterized comparison. -/
def internalGodelIndependentEqualityQueryFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
    (boundedKPairGraph #8 #7 #6 ⋏
      (internalGodelPresentationFormula.subst ![#7, #9, #5, #4, #3] ⋏
        (internalGodelPresentationFormula.subst ![#6, #9, #2, #1, #0] ⋏
          internalGodelIndependentEqualityFormula.subst ![#9, #5, #4, #3, #2, #1, #0])))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Exact local membership for arbitrary rows, including malformed
pairs, invalid native expressions, and wrong assignment graphs. -/
theorem evalInSet_internalGodelIndependentEqualityQueryFormula_of_advance_eight_subset
    {α M z : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hz : z ∈ M) :
    evalInSet M ![z, constructibleHierarchy α] Empty.elim
      internalGodelIndependentEqualityQueryFormula ↔
      z ∈ internalGodelIndependentEqualityQueries (constructibleHierarchy α) := by
  let A := constructibleHierarchy α
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hAM : A ∈ M := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 8 by decide))
  let σL : Fin 5 → Semiterm ℒₛₑₜ Empty 10 := ![#7, #9, #5, #4, #3]
  let σR : Fin 5 → Semiterm ℒₛₑₜ Empty 10 := ![#6, #9, #2, #1, #0]
  let σE : Fin 7 → Semiterm ℒₛₑₜ Empty 10 := ![#9, #5, #4, #3, #2, #1, #0]
  have hAt (p q n c v m d w : V)
      (hp : p ∈ M) (hq : q ∈ M) (hn : n ∈ M) (hc : c ∈ M) (hv : v ∈ M)
      (hm : m ∈ M) (hd : d ∈ M) (hw : w ∈ M) :
      evalInSet M (w :> d :> m :> v :> c :> n :> q :> p :> ![z, A]) Empty.elim
        (boundedKPairGraph #8 #7 #6 ⋏ (internalGodelPresentationFormula.subst σL ⋏
          (internalGodelPresentationFormula.subst σR ⋏
            internalGodelIndependentEqualityFormula.subst σE))) ↔
        z = ⟨p, q⟩ₖ ∧
          (p = internalGodelPresentationCode n c v ∧ IsInternalGodelExpression (succ n) c ∧
            IsInternalAssignment A n v) ∧
          (q = internalGodelPresentationCode m d w ∧ IsInternalGodelExpression (succ m) d ∧
            IsInternalAssignment A m w) ∧
          internalGodelEval (internalGodelInputAssignment A n v) c =
            internalGodelEval (internalGodelInputAssignment A m w) d := by
    let e : Fin 10 → V := w :> d :> m :> v :> c :> n :> q :> p :> ![z, A]
    have he : ∀ i, e i ∈ M := Fin.cases hw (Fin.cases hd (Fin.cases hm (Fin.cases hv
      (Fin.cases hc (Fin.cases hn (Fin.cases hq (Fin.cases hp (Fin.cases hz
        (Fin.cases hAM (fun i ↦ Fin.elim0 i))))))))))
    have hPair : evalInSet M e Empty.elim (boundedKPairGraph #8 #7 #6) ↔ z = ⟨p, q⟩ₖ :=
      ((boundedKPairGraph_membershipBounded (#8 : Semiterm ℒₛₑₜ Empty 10) #7 #6).evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)).trans
        (eval_boundedKPairGraph_iff _ _ _ e Empty.elim)
    have hl : (fun i ↦ (σL i).val e Empty.elim) = ![p, A, n, c, v] := by
      funext i
      fin_cases i <;> rfl
    have hr : (fun i ↦ (σR i).val e Empty.elim) = ![q, A, m, d, w] := by
      funext i
      fin_cases i <;> rfl
    have hqE : (fun i ↦ (σE i).val e Empty.elim) = ![A, n, c, v, m, d, w] := by
      funext i
      fin_cases i <;> rfl
    have hL := evalInSet_closed_subst M internalGodelPresentationFormula σL e he
    have hR := evalInSet_closed_subst M internalGodelPresentationFormula σR e he
    have hE := evalInSet_closed_subst M internalGodelIndependentEqualityFormula σE e he
    rw [hl] at hL
    rw [hr] at hR
    rw [hqE] at hE
    have hLeft := hL.trans (evalInSet_internalGodelPresentationFormula_of_hf_subset hM hHF hp hAM
      hn hc hv)
    have hRight := hR.trans (evalInSet_internalGodelPresentationFormula_of_hf_subset hM hHF hq
      hAM hm hd hw)
    change evalInSet M e Empty.elim _ ↔ _
    rw [evalInSet_and_iff, hPair]
    apply and_congr_right
    intro _
    rw [evalInSet_and_iff, hLeft]
    apply and_congr_right
    rintro ⟨_, hcT, hvT⟩
    rw [evalInSet_and_iff, hRight]
    apply and_congr_right
    rintro ⟨_, hdT, hwT⟩
    exact hE.trans (evalInSet_internalGodelIndependentEqualityFormula_of_advance_eight_subset
      hα hω hM hBound hcT hvT hdT hwT)
  simp only [internalGodelIndependentEqualityQueryFormula, evalInSet_exs_iff]
  rw [mem_internalGodelIndependentEqualityQueries_iff]
  change _ ↔ ∃ p q B : V, z = ⟨p, q⟩ₖ ∧
    IsInternalGodelPresentationOf A p B ∧ IsInternalGodelPresentationOf A q B
  constructor
  · rintro ⟨p, hp, q, hq, n, hn, c, hc, v, hv, m, hm, d, hd, w, hw, h⟩
    obtain ⟨hPair, ⟨hpC, hcT, hvT⟩, ⟨hqC, hdT, hwT⟩, hEq⟩ :=
      (hAt p q n c v m d w hp hq hn hc hv hm hd hw).mp h
    exact ⟨p, q, _, hPair, ⟨n, c, v, hpC, hcT, hvT, rfl⟩, ⟨m, d, w, hqC, hdT, hwT, hEq⟩⟩
  · rintro ⟨p, q, B, hPair, ⟨n, c, v, rfl, hc, hv, hLeft⟩, ⟨m, d, w, rfl, hd, hw, hRight⟩⟩
    have hpM := hUp (show 5 ≤ 8 by decide) _
      (internalGodelPresentationCode_mem_constructibleHierarchy_advance_five hα hω hc hv)
    have hqM := hUp (show 5 ≤ 8 by decide) _
      (internalGodelPresentationCode_mem_constructibleHierarchy_advance_five hα hω hd hw)
    have hnM := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
    have hmM := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hw.1)
    have hcM := hHF _ (internalGodelExpression_mem_cumulativeHierarchy_omega hc)
    have hdM := hHF _ (internalGodelExpression_mem_cumulativeHierarchy_omega hd)
    have hvM := hUp (show 3 ≤ 8 by decide) _ (hv.mem_constructibleHierarchy_advance_three hα hω
      (subset_refl A))
    have hwM := hUp (show 3 ≤ 8 by decide) _ (hw.mem_constructibleHierarchy_advance_three hα hω
      (subset_refl A))
    exact ⟨_, hpM, _, hqM, n, hnM, c, hcM, v, hvM, m, hmM, d, hdM, w, hwM,
      (hAt _ _ n c v m d w hpM hqM hnM hcM hvM hmM hdM hwM).mpr
        ⟨hPair, ⟨rfl, hc, hv⟩, ⟨rfl, hd, hw⟩, hLeft.symm.trans hRight⟩⟩

/-- All independent full-output comparisons form an actual set at
advance nine. Native row encoding uses only advance seven. -/
theorem internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_advance_nine
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    internalGodelIndependentEqualityQueries (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance α 9) := by
  change _ ∈ constructibleHierarchy (succ (constructibleStageAdvance α 8))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hα 8)]
  apply mem_definablePowerSet_of_evalInSet internalGodelIndependentEqualityQueryFormula
    ![constructibleHierarchy α]
  · intro i
    fin_cases i
    exact constructibleHierarchy_advance_mono hα (show 1 ≤ 8 by decide) _
      (constructibleHierarchy_mem_succ hα)
  · exact subset_trans
      (internalGodelIndependentEqualityQueries_subset_constructibleHierarchy_advance_seven hα hω)
      (constructibleHierarchy_advance_mono hα (show 7 ≤ 8 by decide))
  · intro z hz
    exact (evalInSet_internalGodelIndependentEqualityQueryFormula_of_advance_eight_subset hα hω
      (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hα 8))
      (subset_refl _) hz).symm

/-- The local graph of the entire comparison relation has a unique
output once that relation is a member of the ambient carrier. -/
def internalGodelIndependentEqualityQueriesFormula : Semisentence ℒₛₑₜ 2 :=
  localSetCollectionFormula internalGodelIndependentEqualityQueryFormula

theorem existsUnique_evalInSet_internalGodelIndependentEqualityQueriesFormula_of_advance_nine_subset
    {α M : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M) :
    ∃! D : V, D ∈ M ∧ evalInSet M ![D, constructibleHierarchy α] Empty.elim
      internalGodelIndependentEqualityQueriesFormula := by
  have hA := hBound _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 9 by decide) _
    (constructibleHierarchy_mem_succ hα))
  have hD := hBound _
    (internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_advance_nine hα hω)
  have hEight := subset_trans (constructibleHierarchy_advance_mono hα (show 8 ≤ 9 by decide)) hBound
  exact existsUnique_evalInSet_localSetCollectionFormula
    internalGodelIndependentEqualityQueryFormula hM hA hD
    (fun z hz ↦ evalInSet_internalGodelIndependentEqualityQueryFormula_of_advance_eight_subset
      hα hω hM hEight hz)

theorem internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_limit
    {α δ : V} (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) (hωα : (ω : V) ⊆ α) :
    internalGodelIndependentEqualityQueries (constructibleHierarchy α) ∈
      constructibleHierarchy δ := by
  have hα := hδ.1.of_mem hαδ
  exact constructibleHierarchy_subset_of_mem hδ.1 (constructibleStageAdvance_mem_limit hδ hαδ 9) _
    (internalGodelIndependentEqualityQueries_mem_constructibleHierarchy_advance_nine hα
      (subset_trans hωα (ordinal_subset_constructibleHierarchy hα)))

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelPresentationPoolLocal -/

namespace FFL.FirstOrder.SetTheory
section

/-- A member of the presentation pool is decoded and checked in its original
native assignment. The output is neither a parameter nor bounded by the carrier. -/
def internalGodelPresentationPoolMembershipFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ ∃¹ ∃¹ internalGodelPresentationFormula.subst ![#3, #4, #2, #1, #0]

theorem internalGodelPresentationPoolMembershipFormula_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelPresentationPoolMembershipFormula :=
  (internalGodelPresentationFormula_sigmaOne.rew (Rew.subst ![#3, #4, #2, #1, #0])).exs.exs.exs

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem internalGodelPresentationCode_mem_pool_iff {A n c v : V} :
    internalGodelPresentationCode n c v ∈ internalGodelPresentationPool A ↔
      IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v := by
  rw [mem_internalGodelPresentationPool_iff]
  constructor
  · rintro ⟨B, h⟩
    exact ⟨(isInternalGodelPresentationOf_code_iff.mp h).1,
      (isInternalGodelPresentationOf_code_iff.mp h).2.1⟩
  · rintro ⟨hc, hv⟩
    exact ⟨_, isInternalGodelPresentationOf_code_iff.mpr ⟨hc, hv, rfl⟩⟩

private theorem presentation_coordinates_mem {M x y : V} (hM : IsTransitive M)
    (hPair : (⟨x, y⟩ₖ : V) ∈ M) : x ∈ M ∧ y ∈ M := by
  have hDoubleton : doubleton x y ∈ M :=
    hM.transitive _ hPair _ (by simp [SetTheory.kpair, ← pair_eq_doubleton])
  exact ⟨hM.transitive _ hDoubleton _ (by simp), hM.transitive _ hDoubleton _ (by simp)⟩

theorem evalInSet_internalGodelPresentationPoolMembershipFormula_of_hf_subset
    {M p A : V} (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hp : p ∈ M) (hA : A ∈ M) :
    evalInSet M ![p, A] Empty.elim internalGodelPresentationPoolMembershipFormula ↔
      p ∈ internalGodelPresentationPool A := by
  have hAt (n c v : V) (hn : n ∈ M) (hc : c ∈ M) (hv : v ∈ M) :
      evalInSet M (v :> c :> n :> ![p, A]) Empty.elim
        (internalGodelPresentationFormula.subst ![#3, #4, #2, #1, #0]) ↔
        p = internalGodelPresentationCode n c v ∧ IsInternalGodelExpression (succ n) c ∧
          IsInternalAssignment A n v := by
    let e : Fin 5 → V := v :> c :> n :> ![p, A]
    let σ : Fin 5 → Semiterm ℒₛₑₜ Empty 5 := ![#3, #4, #2, #1, #0]
    have he : ∀ i, e i ∈ M :=
      Fin.cases hv (Fin.cases hc (Fin.cases hn (Fin.cases hp (Fin.cases hA (fun i ↦ Fin.elim0 i)))))
    have hEnv : (fun i ↦ (σ i).val e Empty.elim) = ![p, A, n, c, v] := by
      funext i
      fin_cases i <;> rfl
    have h := evalInSet_closed_subst M internalGodelPresentationFormula σ e he
    rw [hEnv] at h
    exact h.trans (evalInSet_internalGodelPresentationFormula_of_hf_subset hM hHF hp hA hn hc hv)
  simp only [internalGodelPresentationPoolMembershipFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨n, hn, c, hc, v, hv, h⟩
    obtain ⟨rfl, hcT, hvT⟩ := (hAt n c v hn hc hv).mp h
    exact internalGodelPresentationCode_mem_pool_iff.mpr ⟨hcT, hvT⟩
  · intro h
    obtain ⟨B, n, c, v, hP, hcT, hvT, _⟩ := mem_internalGodelPresentationPool_iff.mp h
    have hn := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hvT.1)
    have hc := hHF _ (internalGodelExpression_mem_cumulativeHierarchy_omega hcT)
    have hpCode : internalGodelPresentationCode n c v ∈ M := hP ▸ hp
    have hv : v ∈ M := (presentation_coordinates_mem hM
      (by simpa only [internalGodelPresentationCode, internalGodelSubsetQuery] using hpCode)).2
    exact ⟨n, hn, c, hc, v, hv, (hAt n c v hn hc hv).mpr ⟨hP, hcT, hvT⟩⟩

/-- The whole pool, not just its individual rows, is a member six stages later. -/
theorem internalGodelPresentationPool_mem_constructibleHierarchy_advance_six
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    internalGodelPresentationPool (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance α 6) := by
  change _ ∈ constructibleHierarchy (succ (constructibleStageAdvance α 5))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hα 5)]
  apply mem_definablePowerSet_of_evalInSet internalGodelPresentationPoolMembershipFormula
    ![constructibleHierarchy α]
  · intro i
    fin_cases i
    exact constructibleHierarchy_advance_mono hα (show 1 ≤ 5 by decide) _
      (constructibleHierarchy_mem_succ hα)
  · exact internalGodelPresentationPool_subset_constructibleHierarchy_advance_five hα hω
  · intro p hp
    exact (evalInSet_internalGodelPresentationPoolMembershipFormula_of_hf_subset
      (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hα 5))
      (subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
        (constructibleHierarchy_advance_mono hα (show 0 ≤ 5 by decide))) hp
      (constructibleHierarchy_advance_mono hα (show 1 ≤ 5 by decide) _
        (constructibleHierarchy_mem_succ hα))).symm

def internalGodelPresentationPoolFormula : Semisentence ℒₛₑₜ 2 :=
  localSetCollectionFormula internalGodelPresentationPoolMembershipFormula

theorem evalInSet_internalGodelPresentationPoolFormula_of_hf_subset
    {M D A : V} (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hD : D ∈ M) (hA : A ∈ M) (hPool : internalGodelPresentationPool A ⊆ M) :
    evalInSet M ![D, A] Empty.elim internalGodelPresentationPoolFormula ↔
      D = internalGodelPresentationPool A :=
  evalInSet_localSetCollectionFormula_eq internalGodelPresentationPoolMembershipFormula hM hD hA
    hPool
    (fun _p hp ↦ evalInSet_internalGodelPresentationPoolMembershipFormula_of_hf_subset hM hHF hp hA)

/-- Equality to the full pool is already exact at+5 when the proposed output is in M.
Existence of that output is a separate+6 assertion. -/
theorem evalInSet_internalGodelPresentationPoolFormula_of_advance_five_subset
    {α M D : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M) (hBound : constructibleHierarchy (constructibleStageAdvance α 5) ⊆ M)
    (hD : D ∈ M) :
    evalInSet M ![D, constructibleHierarchy α] Empty.elim internalGodelPresentationPoolFormula ↔
      D = internalGodelPresentationPool (constructibleHierarchy α) := by
  exact evalInSet_internalGodelPresentationPoolFormula_of_hf_subset hM
    (subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (subset_trans (constructibleHierarchy_advance_mono hα (show 0 ≤ 5 by decide)) hBound)) hD
    (hBound _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 5 by decide) _
      (constructibleHierarchy_mem_succ hα)))
    (subset_trans (internalGodelPresentationPool_subset_constructibleHierarchy_advance_five hα
      hω) hBound)

theorem existsUnique_evalInSet_internalGodelPresentationPoolFormula_of_advance_six_subset
    {α M : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M) (hBound : constructibleHierarchy (constructibleStageAdvance α 6) ⊆ M) :
    ∃! D : V, D ∈ M ∧ evalInSet M ![D, constructibleHierarchy α] Empty.elim
      internalGodelPresentationPoolFormula := by
  have hA := hBound _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 6 by decide) _
    (constructibleHierarchy_mem_succ hα))
  have hPool := hBound _ (internalGodelPresentationPool_mem_constructibleHierarchy_advance_six hα
    hω)
  have hHF := subset_trans
    (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
    (subset_trans (constructibleHierarchy_advance_mono hα (show 0 ≤ 6 by decide)) hBound)
  exact existsUnique_evalInSet_localSetCollectionFormula
    internalGodelPresentationPoolMembershipFormula hM hA hPool
    (fun p hp ↦ evalInSet_internalGodelPresentationPoolMembershipFormula_of_hf_subset hM hHF hp hA)

theorem internalGodelPresentationPool_mem_constructibleHierarchy_limit
    {α δ : V} (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) (hωα : (ω : V) ⊆ α) :
    internalGodelPresentationPool (constructibleHierarchy α) ∈ constructibleHierarchy δ := by
  have hα := hδ.1.of_mem hαδ
  exact constructibleHierarchy_subset_of_mem hδ.1 (constructibleStageAdvance_mem_limit hδ hαδ 6) _
    (internalGodelPresentationPool_mem_constructibleHierarchy_advance_six hα
      (subset_trans hωα (ordinal_subset_constructibleHierarchy hα)))

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedRoundLocal -/

namespace FFL.FirstOrder.SetTheory
section

/-- Slots p,P,k,H. Only actual components of p and its key, and actual
pair rows of H, are quantified. The queried depth is bounded by its row,
not by an unbounded existential or a closure assumption. -/
def godelRoundPresentationFormula : Semisentence ℒₛₑₜ 4 :=
  .rel Language.Set.Rel.mem ![#0, #1] ⋏
    boundedPairComponents #0 (boundedPairComponents #0
      (boundedPairRows #7 (.rel Language.Set.Rel.eq ![#1, #3] ⋏
        membershipBall #0 (.rel Language.Set.Rel.mem ![#0, #9]))))

theorem godelRoundPresentationFormula_membershipBounded :
    IsMembershipBounded godelRoundPresentationFormula :=
  .and (.rel _ _)
    (boundedPairComponents_membershipBounded #0
      (boundedPairComponents_membershipBounded #0
        (boundedPairRows_membershipBounded #7
          (.and (.rel _ _) (.ball #0 (.rel _ _))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem godelRoundPresentationFormula_eval (e : Fin 4 → V) :
    V ⊧/e godelRoundPresentationFormula ↔
      e 0 ∈ e 1 ∧ ∃ n c v : V, e 0 = internalGodelPresentationCode n c v ∧
        ∃ d : V, (⟨d, c⟩ₖ : V) ∈ e 3 ∧ d ⊆ e 2 := by
  have hRaw : V ⊧/e godelRoundPresentationFormula ↔
      e 0 ∈ e 1 ∧ ∃ key v : V, e 0 = ⟨key, v⟩ₖ ∧
        ∃ n c : V, key = ⟨n, c⟩ₖ ∧
          ∃ d b : V, (⟨d, b⟩ₖ : V) ∈ e 3 ∧ b = c ∧ d ⊆ e 2 := by
    simp only [godelRoundPresentationFormula, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq, Semiformula.eval_rel₂,
      eval_boundedPairComponents, eval_boundedPairRows, eval_membershipBall,
      Semiterm.val_bvar, Matrix.cons_val]
    rfl
  rw [hRaw]
  constructor
  · rintro ⟨hp, key, v, hCode, n, c, hKey, d, b, hRow, hBC, hSub⟩
    have hRow' : (⟨d, c⟩ₖ : V) ∈ e 3 := by simpa only [hBC] using hRow
    refine ⟨hp, n, c, v, ?_, d, hRow', hSub⟩
    simpa only [hKey, internalGodelPresentationCode, internalGodelSubsetQuery] using hCode
  · rintro ⟨hp, n, c, v, hCode, d, hRow, hSub⟩
    exact ⟨hp, ⟨n, c⟩ₖ, v, hCode, n, c, rfl, d, c, hRow, rfl, hSub⟩

/-- Exact bounded local test relative to an actual presentation pool and
a supplied depth table. Correctness of H is required only on typed-code
fibers; no functionhood/domain guard for H or HF closure of M is needed.
The depth bound k may be an arbitrary set. -/
theorem evalInSet_godelRoundPresentationFormula_iff {A M : V}
    (hM : IsTransitive M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M)
    (hP : e 1 = internalGodelPresentationPool A)
    (hH : ∀ n c, IsInternalGodelExpression n c → ∀ d,
      (⟨d, c⟩ₖ : V) ∈ e 3 ↔ d = internalGodelExpressionDepth c) :
    evalInSet M e Empty.elim godelRoundPresentationFormula ↔
      IsGodelRoundPresentation A (e 2) (e 0) := by
  rw [godelRoundPresentationFormula_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i),
    godelRoundPresentationFormula_eval, IsGodelRoundPresentation, hP]
  apply and_congr_right
  intro hp
  obtain ⟨B, n, c, v, hCode, hc, _hv, _hB⟩ := mem_internalGodelPresentationPool_iff.mp hp
  have hRead : kpair.π₂ (kpair.π₁ (e 0)) = c := by
    simp only [hCode, internalGodelPresentationCode, internalGodelSubsetQuery,
      kpair.π₁_kpair, kpair.π₂_kpair]
  rw [hRead]
  constructor
  · rintro ⟨m, b, w, hCode', d, hRow, hSub⟩
    obtain ⟨_hNM, hCB, _hVW⟩ := internalGodelPresentationCode_eq_iff.mp (hCode.symm.trans hCode')
    have hRow' : (⟨d, c⟩ₖ : V) ∈ e 3 := by simpa only [← hCB] using hRow
    have hDepth := (hH (succ n) c hc d).mp hRow'
    simpa only [hDepth] using hSub
  · intro hSub
    exact ⟨n, c, v, hCode, internalGodelExpressionDepth c, (hH (succ n) c hc _).mpr rfl, hSub⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelPresentationConstructorLocal -/

namespace FFL.FirstOrder.SetTheory
section

def boundedGodelPrimitiveOperationIndex {ξ : Type*} {j : ℕ} (o : Semiterm ℒₛₑₜ ξ j) :
    Semiformula ℒₛₑₜ ξ j :=
  boundedNumeralGraph 0 o ⋎ (boundedNumeralGraph 1 o ⋎ (boundedNumeralGraph 2 o ⋎
    (boundedNumeralGraph 3 o ⋎ boundedNumeralGraph 4 o)))

theorem boundedGodelPrimitiveOperationIndex_membershipBounded {ξ : Type*} {j : ℕ}
    (o : Semiterm ℒₛₑₜ ξ j) : IsMembershipBounded (boundedGodelPrimitiveOperationIndex o) :=
  .or (boundedNumeralGraph_membershipBounded _ _) (.or (boundedNumeralGraph_membershipBounded _ _)
    (.or (boundedNumeralGraph_membershipBounded _ _) (.or (boundedNumeralGraph_membershipBounded
      _ _)
      (boundedNumeralGraph_membershipBounded _ _))))

def boundedGodelPresentationCodeGraph {ξ : Type*} {j : ℕ}
    (p n c v : Semiterm ℒₛₑₜ ξ j) : Semiformula ℒₛₑₜ ξ j :=
  boundedPairComponents p (boundedKPairGraph #0 (boundedLiftTerm 2 n) (boundedLiftTerm 2 c) ⋏
    .rel Language.Set.Rel.eq ![#1, boundedLiftTerm 2 v])

theorem boundedGodelPresentationCodeGraph_membershipBounded {ξ : Type*} {j : ℕ}
    (p n c v : Semiterm ℒₛₑₜ ξ j) : IsMembershipBounded (boundedGodelPresentationCodeGraph p n c
      v) :=
  boundedPairComponents_membershipBounded _ (.and (boundedKPairGraph_membershipBounded _ _ _)
    (.rel _ _))

def boundedGodelPresentationPrimitiveExpressionGraph {ξ : Type*} {j : ℕ}
    (l z c d : Semiterm ℒₛₑₜ ξ j) : Semiformula ℒₛₑₜ ξ j :=
  boundedPairComponents l (boundedGodelPrimitiveOperationIndex #0 ⋏
    ((boundedNumeralGraph 0 #1 ⋏ boundedGodelNativeBinaryConstructor (boundedLiftTerm 2 z) #0
        (boundedLiftTerm 2 c) (boundedLiftTerm 2 d)) ⋎
      (boundedNumeralGraph 1 #1 ⋏ boundedGodelNativeUnaryConstructor (boundedLiftTerm 2 z) #0
        (boundedLiftTerm 2 c))))

theorem boundedGodelPresentationPrimitiveExpressionGraph_membershipBounded {ξ : Type*} {j : ℕ}
    (l z c d : Semiterm ℒₛₑₜ ξ j) :
    IsMembershipBounded (boundedGodelPresentationPrimitiveExpressionGraph l z c d) :=
  boundedPairComponents_membershipBounded _ (.and
    (boundedGodelPrimitiveOperationIndex_membershipBounded _)
    (.or (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedGodelNativeBinaryConstructor_membershipBounded _ _ _ _))
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (boundedGodelNativeUnaryConstructor_membershipBounded _ _ _))))

/-- Raw same-context constructor check; child grammar is deliberately not folded into it.
Environment e, v, d, c, n, l, p, q, t. -/
def boundedGodelPresentationPrimitiveOperationWitness : Semisentence ℒₛₑₜ 9 :=
  boundedGodelPresentationCodeGraph #6 #4 #3 #1 ⋏
    (boundedGodelPresentationCodeGraph #7 #4 #2 #1 ⋏
      (boundedGodelPresentationCodeGraph #8 #4 #0 #1 ⋏
        boundedGodelPresentationPrimitiveExpressionGraph #5 #0 #3 #2))

theorem boundedGodelPresentationPrimitiveOperationWitness_membershipBounded :
    IsMembershipBounded boundedGodelPresentationPrimitiveOperationWitness :=
  .and (boundedGodelPresentationCodeGraph_membershipBounded _ _ _ _)
    (.and (boundedGodelPresentationCodeGraph_membershipBounded _ _ _ _)
      (.and (boundedGodelPresentationCodeGraph_membershipBounded _ _ _ _)
        (boundedGodelPresentationPrimitiveExpressionGraph_membershipBounded _ _ _ _)))

def godelPresentationPrimitiveOperationFormula : Semisentence ℒₛₑₜ 4 :=
  ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ boundedGodelPresentationPrimitiveOperationWitness

theorem godelPresentationPrimitiveOperationFormula_sigmaOne :
    IsLevyFormula 𝚺 1 godelPresentationPrimitiveOperationFormula :=
  (IsLevyFormula.of_bounded 𝚷
    boundedGodelPresentationPrimitiveOperationWitness_membershipBounded).sigma.exs.exs.exs.exs

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

open Classical in
noncomputable def godelPresentationPrimitiveExpression (l c d : V) : V :=
  if kpair.π₂ l = (0 : V) then internalGodelBinary (kpair.π₁ l) c d
    else internalGodelUnary (kpair.π₁ l) c

instance godelPresentationPrimitiveExpression.definable :
    ℒₛₑₜ-function₃[V] godelPresentationPrimitiveExpression := by
  have h : ℒₛₑₜ-relation₄[V] (fun z l c d : V ↦
      (kpair.π₂ l = (0 : V) ∧ z = internalGodelBinary (kpair.π₁ l) c d) ∨
        (kpair.π₂ l ≠ (0 : V) ∧ z = internalGodelUnary (kpair.π₁ l) c)) := by zdef
  apply h.of_iff
  intro w
  change (w 0 = godelPresentationPrimitiveExpression (w 1) (w 2) (w 3)) ↔ _
  unfold godelPresentationPrimitiveExpression
  split_ifs <;> simp_all

theorem eval_boundedGodelPrimitiveOperationIndex {ξ : Type*} {j : ℕ}
    (o : Semiterm ℒₛₑₜ ξ j) (e : Fin j → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelPrimitiveOperationIndex o) ↔
      o.val e ε ∈ (5 : V) := by
  simp only [boundedGodelPrimitiveOperationIndex, LogicalConnective.HomClass.map_or,
    LogicalConnective.Prop.or_eq, eval_boundedNumeralGraph_iff]
  constructor
  · intro h
    rcases h with h | h | h | h | h
    · rw [h]; exact (mem_natCast_iff_exists_fin 5 _).mpr ⟨(0 : Fin 5), rfl⟩
    · rw [h]; exact (mem_natCast_iff_exists_fin 5 _).mpr ⟨(1 : Fin 5), rfl⟩
    · rw [h]; exact (mem_natCast_iff_exists_fin 5 _).mpr ⟨(2 : Fin 5), rfl⟩
    · rw [h]; exact (mem_natCast_iff_exists_fin 5 _).mpr ⟨(3 : Fin 5), rfl⟩
    · rw [h]; exact (mem_natCast_iff_exists_fin 5 _).mpr ⟨(4 : Fin 5), rfl⟩
  · intro h
    obtain ⟨i, hi⟩ := (mem_natCast_iff_exists_fin 5 _).mp h
    rw [hi]
    fin_cases i <;> simp

theorem eval_boundedGodelPresentationCodeGraph {ξ : Type*} {j : ℕ}
    (p n c v : Semiterm ℒₛₑₜ ξ j) (e : Fin j → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelPresentationCodeGraph p n c v) ↔
      p.val e ε = internalGodelPresentationCode (n.val e ε) (c.val e ε) (v.val e ε) := by
  have hLift (a b : V) (t : Semiterm ℒₛₑₜ ξ j) :
      (boundedLiftTerm 2 t).val (a :> b :> e) ε = t.val e ε :=
    eval_boundedLiftTerm 2 ![a, b] e ε t
  simp only [boundedGodelPresentationCodeGraph, eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, eval_boundedKPairGraph_iff,
    Semiformula.eval_rel₂, Semiterm.val_bvar, Matrix.cons_val, hLift]
  change (∃ a b : V, p.val e ε = ⟨a, b⟩ₖ ∧
    a = ⟨n.val e ε, c.val e ε⟩ₖ ∧ b = v.val e ε) ↔ _
  constructor
  · rintro ⟨a, b, hP, rfl, rfl⟩
    exact hP
  · intro h
    exact ⟨_, _, h, rfl, rfl⟩

theorem eval_boundedGodelPresentationPrimitiveExpressionGraph {ξ : Type*} {j : ℕ}
    (l z c d : Semiterm ℒₛₑₜ ξ j) (e : Fin j → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelPresentationPrimitiveExpressionGraph l z c d) ↔
      l.val e ε ∈ (godelOrderingLabelDomain : V) ∧
        z.val e ε = godelPresentationPrimitiveExpression (l.val e ε) (c.val e ε) (d.val e ε) := by
  have hLift (a b : V) (t : Semiterm ℒₛₑₜ ξ j) :
      (boundedLiftTerm 2 t).val (a :> b :> e) ε = t.val e ε :=
    eval_boundedLiftTerm 2 ![a, b] e ε t
  have hEval : Semiformula.Eval (M := V) e ε
      (boundedGodelPresentationPrimitiveExpressionGraph l z c d) ↔
      ∃ o b : V, l.val e ε = ⟨o, b⟩ₖ ∧ o ∈ (5 : V) ∧
        ((b = (0 : V) ∧ z.val e ε = internalGodelBinary o (c.val e ε) (d.val e ε)) ∨
          (b = (1 : V) ∧ z.val e ε = internalGodelUnary o (c.val e ε))) := by
    simp only [boundedGodelPresentationPrimitiveExpressionGraph, eval_boundedPairComponents,
      LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
      LogicalConnective.HomClass.map_or, LogicalConnective.Prop.or_eq,
        eval_boundedGodelPrimitiveOperationIndex,
      eval_boundedNumeralGraph_iff, eval_boundedGodelNativeBinaryConstructor,
      eval_boundedGodelNativeUnaryConstructor, Semiterm.val_bvar, Matrix.cons_val, hLift,
        cast_zero_def, cast_one_def]
  rw [hEval]
  constructor
  · rintro ⟨o, b, hL, ho, h⟩
    rcases h with ⟨rfl, hZ⟩ | ⟨rfl, hZ⟩
    · refine ⟨mem_prod_iff.mpr ⟨o, ho, 0, ?_, hL⟩, ?_⟩
      · exact (mem_natCast_iff_exists_fin 2 _).mpr ⟨(0 : Fin 2), rfl⟩
      · simpa only [hL, godelPresentationPrimitiveExpression, kpair.π₁_kpair, kpair.π₂_kpair,
          ite_true] using hZ
    · refine ⟨mem_prod_iff.mpr ⟨o, ho, 1, ?_, hL⟩, ?_⟩
      · exact (mem_natCast_iff_exists_fin 2 _).mpr ⟨(1 : Fin 2), rfl⟩
      · simpa only [hL, godelPresentationPrimitiveExpression, kpair.π₁_kpair, kpair.π₂_kpair,
          one_ne_zero, ite_false] using hZ
  · rintro ⟨hL, hZ⟩
    obtain ⟨o, ho, b, hb, hL⟩ := mem_prod_iff.mp hL
    obtain ⟨i, hi⟩ := (mem_natCast_iff_exists_fin 2 _).mp hb
    subst b
    refine ⟨o, _, hL, ho, ?_⟩
    fin_cases i
    · left
      refine ⟨rfl, ?_⟩
      simpa only [hL, godelPresentationPrimitiveExpression, kpair.π₁_kpair, kpair.π₂_kpair,
        cast_zero_def, ite_true] using hZ
    · right
      refine ⟨rfl, ?_⟩
      simpa only [hL, godelPresentationPrimitiveExpression, kpair.π₁_kpair, kpair.π₂_kpair,
        cast_one_def, one_ne_zero, ite_false] using hZ

def IsGodelPresentationPrimitiveOperation (l p q t : V) : Prop :=
  ∃ n c d v : V, p = internalGodelPresentationCode n c v ∧ q = internalGodelPresentationCode n d v ∧
    l ∈ (godelOrderingLabelDomain : V) ∧ t =
      internalGodelPresentationCode n (godelPresentationPrimitiveExpression l c d) v

theorem isGodelPresentationPrimitiveOperation_code_iff {l n c d v t : V} :
    IsGodelPresentationPrimitiveOperation l (internalGodelPresentationCode n c v)
      (internalGodelPresentationCode n d v) t ↔
      l ∈ (godelOrderingLabelDomain : V) ∧ t =
        internalGodelPresentationCode n (godelPresentationPrimitiveExpression l c d) v := by
  constructor
  · rintro ⟨m, a, b, w, hP, hQ, hl, ht⟩
    obtain ⟨rfl, rfl, rfl⟩ := internalGodelPresentationCode_eq_iff.mp hP
    have hd : d = b := (internalGodelPresentationCode_eq_iff.mp hQ).2.1
    exact ⟨hl, hd.symm ▸ ht⟩
  · rintro ⟨hl, ht⟩
    exact ⟨n, c, d, v, rfl, rfl, hl, ht⟩

private theorem primitive_witness_eval (e : Fin 9 → V) :
    V ⊧/e boundedGodelPresentationPrimitiveOperationWitness ↔
      e 6 = internalGodelPresentationCode (e 4) (e 3) (e 1) ∧
        e 7 = internalGodelPresentationCode (e 4) (e 2) (e 1) ∧
        e 8 = internalGodelPresentationCode (e 4) (e 0) (e 1) ∧
        e 5 ∈ (godelOrderingLabelDomain : V) ∧ e 0 =
          godelPresentationPrimitiveExpression (e 5) (e 3) (e 2) := by
  simp only [boundedGodelPresentationPrimitiveOperationWitness, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_boundedGodelPresentationCodeGraph,
    eval_boundedGodelPresentationPrimitiveExpressionGraph, Semiterm.val_bvar]

private theorem primitive_pair_coordinates {M x y : V} (hM : IsTransitive M)
    (hp : (⟨x, y⟩ₖ : V) ∈ M) : x ∈ M ∧ y ∈ M := by
  have hxy : doubleton x y ∈ M := hM.transitive _ hp _ (by simp [SetTheory.kpair,
    ← pair_eq_doubleton])
  exact ⟨hM.transitive _ hxy _ (by simp), hM.transitive _ hxy _ (by simp)⟩

theorem evalInSet_godelPresentationPrimitiveOperationFormula {M l p q t : V}
    (hM : IsTransitive M) (_hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hl : l ∈ M) (hp : p ∈ M) (hq : q ∈ M) (ht : t ∈ M) :
    evalInSet M ![l, p, q, t] Empty.elim godelPresentationPrimitiveOperationFormula ↔
      IsGodelPresentationPrimitiveOperation l p q t := by
  have hAt (n c d v a : V) (hn : n ∈ M) (hc : c ∈ M) (hd : d ∈ M) (hv : v ∈ M) (ha : a ∈ M) :
      evalInSet M (a :> v :> d :> c :> n :> ![l, p, q, t]) Empty.elim
        boundedGodelPresentationPrimitiveOperationWitness ↔
      p = internalGodelPresentationCode n c v ∧ q = internalGodelPresentationCode n d v ∧
        t = internalGodelPresentationCode n a v ∧ l ∈ (godelOrderingLabelDomain : V) ∧
          a = godelPresentationPrimitiveExpression l c d := by
    let e : Fin 9 → V := a :> v :> d :> c :> n :> ![l, p, q, t]
    have he : ∀ i, e i ∈ M := Fin.cases ha (Fin.cases hv (Fin.cases hd (Fin.cases hc
      (Fin.cases hn (Fin.cases hl (Fin.cases hp (Fin.cases hq (Fin.cases ht (fun i ↦
        Fin.elim0 i)))))))))
    exact (boundedGodelPresentationPrimitiveOperationWitness_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦
        nomatch i)).trans (primitive_witness_eval e)
  simp only [godelPresentationPrimitiveOperationFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨n, hn, c, hc, d, hd, v, hv, a, ha, h⟩
    obtain ⟨hP, hQ, hT, hL, rfl⟩ := (hAt n c d v a hn hc hd hv ha).mp h
    exact ⟨n, c, d, v, hP, hQ, hL, hT⟩
  · rintro ⟨n, c, d, v, hP, hQ, hL, hT⟩
    have hP0 : internalGodelPresentationCode n c v ∈ M := hP ▸ hp
    have hQ0 : internalGodelPresentationCode n d v ∈ M := hQ ▸ hq
    have hT0 : internalGodelPresentationCode n (godelPresentationPrimitiveExpression l c d) v ∈
      M := hT ▸ ht
    have hpc : (⟨⟨n, c⟩ₖ, v⟩ₖ : V) ∈ M := by simpa only [internalGodelPresentationCode,
      internalGodelSubsetQuery] using hP0
    have hqc : (⟨⟨n, d⟩ₖ, v⟩ₖ : V) ∈ M := by simpa only [internalGodelPresentationCode,
      internalGodelSubsetQuery] using hQ0
    have htc : (⟨⟨n, godelPresentationPrimitiveExpression l c d⟩ₖ, v⟩ₖ : V) ∈ M := by
      simpa only [internalGodelPresentationCode, internalGodelSubsetQuery] using hT0
    obtain ⟨hNC, hv⟩ := primitive_pair_coordinates hM hpc
    obtain ⟨hn, hc⟩ := primitive_pair_coordinates hM hNC
    have hd := (primitive_pair_coordinates hM (primitive_pair_coordinates hM hqc).1).2
    have ha := (primitive_pair_coordinates hM (primitive_pair_coordinates hM htc).1).2
    exact ⟨n, hn, c, hc, d, hd, v, hv, _, ha, (hAt n c d v _ hn hc hd hv ha).mpr ⟨hP, hQ, hT, hL,
      rfl⟩⟩


theorem eval_godelPresentationPrimitiveExpression (e l c d : V) :
    internalGodelEval e (godelPresentationPrimitiveExpression l c d) =
      godelOrderingLabelValue l (internalGodelEval e c) (internalGodelEval e d) := by
  unfold godelPresentationPrimitiveExpression godelOrderingLabelValue
  split_ifs <;> simp only [internalGodelEval_binary, internalGodelEval_unary]

theorem godelPresentationPrimitiveExpression_isExpression {l N c d : V}
    (hl : l ∈ (godelOrderingLabelDomain : V))
    (hc : IsInternalGodelExpression N c) (hd : IsInternalGodelExpression N d) :
    IsInternalGodelExpression N (godelPresentationPrimitiveExpression l c d) := by
  obtain ⟨o, ho, b, hb, rfl⟩ := mem_prod_iff.mp hl
  obtain ⟨i, hi⟩ := (mem_natCast_iff_exists_fin 2 _).mp hb
  subst b
  fin_cases i
  · simpa only [godelPresentationPrimitiveExpression, kpair.π₁_kpair, kpair.π₂_kpair,
      cast_zero_def, ite_true] using isInternalGodelExpression_binary_iff.mpr ⟨ho, hc, hd⟩
  · simpa only [godelPresentationPrimitiveExpression, kpair.π₁_kpair, kpair.π₂_kpair,
      cast_one_def, one_ne_zero, ite_false] using isInternalGodelExpression_unary_iff.mpr ⟨ho, hc⟩

theorem IsGodelPresentationPrimitiveOperation.output_mem_pool {A l p q t : V}
    (h : IsGodelPresentationPrimitiveOperation l p q t)
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    t ∈ internalGodelPresentationPool A := by
  obtain ⟨n, c, d, v, rfl, rfl, hl, rfl⟩ := h
  obtain ⟨hc, hv⟩ := internalGodelPresentationCode_mem_pool_iff.mp hp
  have hd := (internalGodelPresentationCode_mem_pool_iff.mp hq).1
  exact internalGodelPresentationCode_mem_pool_iff.mpr
    ⟨godelPresentationPrimitiveExpression_isExpression hl hc hd, hv⟩

theorem IsGodelPresentationPrimitiveOperation.output_mem_constructibleHierarchy_advance_five
    {α l p q t : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (h : IsGodelPresentationPrimitiveOperation l p q t)
    (hp : p ∈ internalGodelPresentationPool (constructibleHierarchy α))
    (hq : q ∈ internalGodelPresentationPool (constructibleHierarchy α)) :
    t ∈ constructibleHierarchy (constructibleStageAdvance α 5) :=
  internalGodelPresentationPool_subset_constructibleHierarchy_advance_five hα hω _
    (h.output_mem_pool hp hq)

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedRoundSeen -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A full output has been seen by round k if it has *some* presentation
of depth at most k; the queried presentation itself can be arbitrarily deep. -/
def IsGodelRoundSeen (A k p : V) : Prop :=
  ∃ q, IsGodelRoundPresentation A k q ∧ (⟨q, p⟩ₖ : V) ∈ internalGodelIndependentEqualityQueries A

theorem isGodelRoundSeen_iff_value_mem {A k p : V}
    (hk : k ∈ (ω : V)) (hp : p ∈ internalGodelPresentationPool A) :
    IsGodelRoundSeen A k p ↔ godelPresentationValue A p ∈ godelClosureStage (A ∪ ({A} : V)) k := by
  rw [← exists_godelRoundPresentation_iff hk]
  exact ⟨fun ⟨q, hq, h⟩ ↦ ⟨q, hq,
    (kpair_mem_internalGodelIndependentEqualityQueries_iff_value hq.1 hp).mp h⟩,
    fun ⟨q, hq, h⟩ ↦ ⟨q, hq,
      (kpair_mem_internalGodelIndependentEqualityQueries_iff_value hq.1 hp).mpr h⟩⟩

/-- Recognition of a newly admitted value is independent of the depth of
the particular code presented to the test. -/
theorem isGodelRoundSeen_succ_and_not_iff_value_mem_new {A k p : V}
    (hk : k ∈ (ω : V)) (hp : p ∈ internalGodelPresentationPool A) :
    (IsGodelRoundSeen A (succ k) p ∧ ¬ IsGodelRoundSeen A k p) ↔
      godelPresentationValue A p ∈ godelOrderingNew (godelClosureStage (A ∪ ({A} : V)) k) := by
  rw [isGodelRoundSeen_iff_value_mem (ω_succ_closed hk) hp, isGodelRoundSeen_iff_value_mem hk hp,
    godelOrderingNew_eq_successive_carrier_difference hk, mem_sdiff_iff]

/-- Slots p,P,k,H,E. Search the actual guarded pool for a shallow
representative of the same full output. No denotation or closure-stage
carrier is named by the formula. -/
def godelRoundSeenFormula : Semisentence ℒₛₑₜ 5 :=
  membershipBex #1 (godelRoundPresentationFormula.subst ![#0, #2, #3, #4] ⋏
    boundedPairMemGraph #5 #0 #1)

theorem godelRoundSeenFormula_membershipBounded : IsMembershipBounded godelRoundSeenFormula :=
  .bex _ (.and (godelRoundPresentationFormula_membershipBounded.subst _)
    (boundedPairMemGraph_membershipBounded _ _ _))

theorem evalInSet_godelRoundSeenFormula_iff {A M H k p : V}
    (hM : IsTransitive M)
    (hH : ∀ n c : V, IsInternalGodelExpression n c → ∀ d : V,
      (⟨d, c⟩ₖ : V) ∈ H ↔ d = internalGodelExpressionDepth c)
    (he : ∀ i, (![p, internalGodelPresentationPool A, k, H,
      internalGodelIndependentEqualityQueries A] : Fin 5 → V) i ∈ M) :
    evalInSet M ![p, internalGodelPresentationPool A, k, H,
      internalGodelIndependentEqualityQueries A]
        Empty.elim godelRoundSeenFormula ↔ IsGodelRoundSeen A k p := by
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let e : Fin 5 → V := ![p, P, k, H, E]
  change evalInSet M e Empty.elim (membershipBex #1 _) ↔ _
  rw [evalInSet_membershipBex hM e he]
  change (∃ q ∈ P, evalInSet M (q :> e) Empty.elim _) ↔ _
  have hBody (q : V) (hq : q ∈ P) :
      evalInSet M (q :> e) Empty.elim
        (godelRoundPresentationFormula.subst ![#0, #2, #3, #4] ⋏ boundedPairMemGraph #5 #0 #1) ↔
        IsGodelRoundPresentation A k q ∧ (⟨q, p⟩ₖ : V) ∈ E := by
    have hqM := hM.transitive P (he 1) q hq
    have he' : ∀ i, (q :> e) i ∈ M := Fin.cases hqM he
    let σ : Fin 4 → Semiterm ℒₛₑₜ Empty 6 := ![#0, #2, #3, #4]
    have hSub := evalInSet_closed_subst M godelRoundPresentationFormula σ (q :> e) he'
    have hArgs : (fun i ↦ (σ i).val (q :> e) Empty.elim) = ![q, P, k, H] := by
      funext i; fin_cases i <;> rfl
    rw [hArgs] at hSub
    have hRound : evalInSet M ![q, P, k, H] Empty.elim godelRoundPresentationFormula ↔
        IsGodelRoundPresentation A k q := by
      apply evalInSet_godelRoundPresentationFormula_iff hM _ ?_ rfl hH
      intro i; fin_cases i
      · exact hqM
      · exact he 1
      · exact he 2
      · exact he 3
    have hEq : evalInSet M (q :> e) Empty.elim (boundedPairMemGraph #5 #0 #1) ↔
        (⟨q, p⟩ₖ : V) ∈ E :=
      ((boundedPairMemGraph_membershipBounded (#5 : Semiterm ℒₛₑₜ Empty 6) #0 #1).evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) (q :> e) Empty.elim he' (fun i ↦ nomatch i)).trans
        (eval_boundedPairMemGraph_iff (q :> e) Empty.elim _ _ _)
    rw [evalInSet_and_iff]
    exact and_congr (hSub.trans hRound) hEq
  exact ⟨fun ⟨q, hq, h⟩ ↦ ⟨q, (hBody q hq).mp h⟩,
    fun ⟨q, hq, h⟩ ↦ ⟨q, hq.1, (hBody q hq.1).mpr ⟨hq, h⟩⟩⟩

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedMembership -/

namespace FFL.FirstOrder.SetTheory
section

/-- A binary constructor on presentation rows. The three decompositions
expose the original indices and assignments, so none is postulated in the
ambient carrier. -/
def boundedPresentedBinary (j : Fin 5) : Semisentence ℒₛₑₜ 3 :=
  boundedPairComponents #0 (boundedPairComponents #0 (
    boundedPairComponents #5 (boundedPairComponents #0 (
      boundedPairComponents #10 (boundedPairComponents #0 (
        .rel Language.Set.Rel.eq ![#0, #8] ⋏ .rel Language.Set.Rel.eq ![#4, #8] ⋏
        .rel Language.Set.Rel.eq ![#3, #11] ⋏ .rel Language.Set.Rel.eq ![#7, #11] ⋏
        boundedGodelBinaryConstructor j #1 #9 #5))))))

theorem boundedPresentedBinary_membershipBounded (j : Fin 5) : IsMembershipBounded
  (boundedPresentedBinary j) :=
  boundedPairComponents_membershipBounded _ (boundedPairComponents_membershipBounded _
    (boundedPairComponents_membershipBounded _ (boundedPairComponents_membershipBounded _
      (boundedPairComponents_membershipBounded _ (boundedPairComponents_membershipBounded _
        (.and (.rel _ _) (.and (.rel _ _) (.and (.rel _ _) (.and (.rel _ _)
          (boundedGodelBinaryConstructor_membershipBounded _ _ _ _))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def IsPresentedBinary (j : Fin 5) (p q r : V) : Prop :=
  ∃ n c d v : V, p = internalGodelPresentationCode n c v ∧ q = internalGodelPresentationCode n d v ∧
    r = internalGodelPresentationCode n (internalGodelBinary (j.val : V) c d) v

theorem eval_boundedPresentedBinary (j : Fin 5) (e : Fin 3 → V) :
    V ⊧/e (boundedPresentedBinary j) ↔ IsPresentedBinary j (e 0) (e 1) (e 2) := by
  simp only [boundedPresentedBinary, eval_boundedPairComponents, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, Semiformula.eval_rel₂, Semiterm.val_bvar, Matrix.cons_val,
    eval_boundedGodelBinaryConstructor]
  constructor
  · rintro ⟨uk, uv, hu, un, uc, huk, vk, vv, hv, vn, vc, hvk, rk, rv, hr, rn, rc, hrk, h₁, h₂,
    h₃, h₄, h₅⟩
    change rn = un at h₁
    change vn = un at h₂
    change rv = uv at h₃
    change vv = uv at h₄
    subst rn vn rv vv rc
    rw [huk] at hu
    rw [hvk] at hv
    rw [hrk] at hr
    exact ⟨_, _, _, _, hu, hv, hr⟩
  · rintro ⟨n, c, d, v, hp, hq, hr⟩
    exact ⟨_, _, hp, n, c, rfl, _, _, hq, n, d, rfl, _, _, hr, n, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem IsPresentedBinary.value {j : Fin 5} {A p q r : V}
    (h : IsPresentedBinary j p q r) :
    godelPresentationValue A r = internalGodelBinaryValue (j.val : V)
      (godelPresentationValue A p) (godelPresentationValue A q) := by
  obtain ⟨n, c, d, v, rfl, rfl, rfl⟩ := h
  simp only [godelPresentationValue_code, internalGodelEval_binary]

/-- Source presentations may have entirely different arities and assignments.
Amalgamate their contexts while preserving both full denotations. -/
theorem exists_common_godelPresentations {A p q : V}
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    ∃ n c d v : V, IsInternalAssignment A n v ∧ IsInternalGodelExpression (succ n) c ∧
      IsInternalGodelExpression (succ n) d ∧
      godelPresentationValue A (internalGodelPresentationCode n c v) = godelPresentationValue A p ∧
      godelPresentationValue A (internalGodelPresentationCode n d v) =
        godelPresentationValue A q := by
  obtain ⟨_, n, c, v, rfl, hc, hv, _⟩ := mem_internalGodelPresentationPool_iff.mp hp
  obtain ⟨_, m, d, w, rfl, hd, hw, _⟩ := mem_internalGodelPresentationPool_iff.mp hq
  obtain ⟨j, u, ρ, χ, hu, hρ, hχ, hρEq, hχEq⟩ := hv.amalgamate_godelInputs hw
  refine ⟨j, internalGodelReindex ρ c, internalGodelReindex χ d, u, hu,
    hc.reindex (ω_succ_closed hu.1) hρ, hd.reindex (ω_succ_closed hu.1) hχ, ?_, ?_⟩
  · simp only [godelPresentationValue_code]
    exact hc.eval_reindex (fun i hi ↦ (hρEq i hi).symm)
  · simp only [godelPresentationValue_code]
    exact hd.eval_reindex (fun i hi ↦ (hχEq i hi).symm)

/-- Four witnesses in the pool: representatives u,v in one context, their
singleton of u, and its intersection with v. Slots after the witnesses
are original presentations p, q, the pool P and equality table E. -/
def presentedMembershipBody : Semisentence ℒₛₑₜ 8 :=
  boundedPairMemGraph #7 #0 #4 ⋏ boundedPairMemGraph #7 #1 #5 ⋏
    (boundedPresentedBinary 0).subst ![#0, #0, #2] ⋏
    (boundedPresentedBinary 4).subst ![#2, #1, #3] ⋏ boundedPairMemGraph #7 #3 #2

def godelPresentedMembershipFormula : Semisentence ℒₛₑₜ 4 :=
  boundedWitnessBlock 4 #2 presentedMembershipBody

theorem godelPresentedMembershipFormula_membershipBounded : IsMembershipBounded
  godelPresentedMembershipFormula :=
  boundedWitnessBlock_membershipBounded _ (.and (boundedPairMemGraph_membershipBounded _ _ _)
    (.and (boundedPairMemGraph_membershipBounded _ _ _)
      (.and ((boundedPresentedBinary_membershipBounded 0).subst _)
        (.and ((boundedPresentedBinary_membershipBounded 4).subst _)
          (boundedPairMemGraph_membershipBounded _ _ _)))))

private theorem eval_presentedMembershipBody (e : Fin 8 → V) :
    V ⊧/e presentedMembershipBody ↔
      (⟨e 0, e 4⟩ₖ : V) ∈ e 7 ∧ (⟨e 1, e 5⟩ₖ : V) ∈ e 7 ∧
      IsPresentedBinary 0 (e 0) (e 0) (e 2) ∧ IsPresentedBinary 4 (e 2) (e 1) (e 3) ∧
      (⟨e 3, e 2⟩ₖ : V) ∈ e 7 := by
  simp only [presentedMembershipBody, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq,
    eval_boundedPairMemGraph_iff, Semiformula.eval_substs, eval_boundedPresentedBinary,
      Semiterm.val_bvar]
  rfl

theorem eval_godelPresentedMembershipFormula_iff {A p q : V}
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    V ⊧/![p, q, internalGodelPresentationPool A, internalGodelIndependentEqualityQueries A]
      godelPresentedMembershipFormula ↔ godelPresentationValue A p ∈
        godelPresentationValue A q := by
  rw [godelPresentedMembershipFormula, eval_boundedWitnessBlock (m := 4)]
  let e : Fin 4 → V := ![p, q, internalGodelPresentationPool A,
    internalGodelIndependentEqualityQueries A]
  change (∃ w : Fin 4 → V, (∀ i, w i ∈ internalGodelPresentationPool A) ∧
    V ⊧/(Matrix.appendr w e) presentedMembershipBody) ↔ _
  constructor
  · rintro ⟨w, hw, hBody⟩
    obtain ⟨hu, hv, hs, ht, hEq⟩ := (eval_presentedMembershipBody (Matrix.appendr w e)).mp hBody
    have hu' := (kpair_mem_internalGodelIndependentEqualityQueries_iff_value (hw 0) hp).mp hu
    have hv' := (kpair_mem_internalGodelIndependentEqualityQueries_iff_value (hw 1) hq).mp hv
    have hEq' := (kpair_mem_internalGodelIndependentEqualityQueries_iff_value (hw 3) (hw 2)).mp hEq
    have hS : godelPresentationValue A (w 2) =
      doubleton (godelPresentationValue A p) (godelPresentationValue A p) := by
      calc _ = internalGodelBinaryValue (0 : V) (godelPresentationValue A (w 0))
            (godelPresentationValue A (w 0)) := IsPresentedBinary.value hs
           _ = _ := by rw [internalGodelBinaryValue_zero, hu']
    have hT : godelPresentationValue A (w 3) =
      godelPresentationValue A (w 2) ∩ godelPresentationValue A q := by
      calc _ = internalGodelBinaryValue (4 : V) (godelPresentationValue A (w 2))
            (godelPresentationValue A (w 1)) := IsPresentedBinary.value ht
           _ = _ := by rw [internalGodelBinaryValue_four, hv']
    have hmm : godelPresentationValue A p ∈ godelPresentationValue A (w 2) :=
      hS ▸ mem_doubleton_iff.mpr (Or.inl rfl)
    exact (mem_inter_iff.mp (hT ▸ hEq'.symm ▸ hmm)).2
  · intro h
    obtain ⟨n, c, d, v, hv, hc, hd, hC, hD⟩ := exists_common_godelPresentations hp hq
    let row := fun b ↦ internalGodelPresentationCode n b v
    let s := internalGodelBinary (0 : V) c c
    let t := internalGodelBinary (4 : V) s d
    have hPool {b : V} (hb : IsInternalGodelExpression (succ n) b) :
        row b ∈ internalGodelPresentationPool A :=
      mem_internalGodelPresentationPool_iff.mpr ⟨_,
        isInternalGodelPresentationOf_code_iff.mpr ⟨hb, hv, rfl⟩⟩
    have hZero : (0 : V) ∈ (5 : V) := (mem_natCast_iff_exists_fin 5 _).mpr ⟨(0 : Fin 5), rfl⟩
    have hFour : (4 : V) ∈ (5 : V) := (mem_natCast_iff_exists_fin 5 _).mpr ⟨(4 : Fin 5), rfl⟩
    have hs : IsInternalGodelExpression (succ n) s :=
      isInternalGodelExpression_binary_iff.mpr ⟨hZero, hc, hc⟩
    have ht : IsInternalGodelExpression (succ n) t :=
      isInternalGodelExpression_binary_iff.mpr ⟨hFour, hs, hd⟩
    refine ⟨![row c, row d, row s, row t], Fin.cases (hPool hc) (Fin.cases (hPool hd)
      (Fin.cases (hPool hs) (Fin.cases (hPool ht) (fun i ↦ Fin.elim0 i)))),
      (eval_presentedMembershipBody _).mpr ⟨
      (kpair_mem_internalGodelIndependentEqualityQueries_iff_value (hPool hc) hp).mpr hC,
      (kpair_mem_internalGodelIndependentEqualityQueries_iff_value (hPool hd) hq).mpr hD,
      ⟨n, c, c, v, rfl, rfl, rfl⟩, ⟨n, s, d, v, rfl, rfl, rfl⟩,
      (kpair_mem_internalGodelIndependentEqualityQueries_iff_value (hPool ht) (hPool hs)).mpr ?_⟩⟩
    have hS : godelPresentationValue A (row s) =
      doubleton (godelPresentationValue A p) (godelPresentationValue A p) := by
      simp only [row, s, godelPresentationValue_code, internalGodelEval_binary,
        internalGodelBinaryValue_zero]
      rw [← godelPresentationValue_code A n c v, hC]
    have hT : godelPresentationValue A (row t) =
      godelPresentationValue A (row s) ∩ godelPresentationValue A q := by
      simp only [row, t, godelPresentationValue_code, internalGodelEval_binary,
        internalGodelBinaryValue_four]
      rw [← godelPresentationValue_code A n d v, hD]
    rw [hT, hS]
    apply mem_ext
    intro z
    rw [mem_inter_iff, mem_doubleton_iff]
    exact ⟨And.left, fun hz ↦ ⟨hz, (hz.elim id id) ▸ h⟩⟩

/-- This reads the full membership relation in any transitive carrier
which contains the displayed tables; the output sets need not be in it. -/
theorem evalInSet_godelPresentedMembershipFormula_iff {M A p q : V} (hM : IsTransitive M)
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A)
    (he : ∀ i, (![p, q, internalGodelPresentationPool A,
      internalGodelIndependentEqualityQueries A] :
      Fin 4 → V) i ∈ M) :
    evalInSet M ![p, q, internalGodelPresentationPool A, internalGodelIndependentEqualityQueries A]
      Empty.elim godelPresentedMembershipFormula ↔ godelPresentationValue A p ∈
        godelPresentationValue A q :=
  (godelPresentedMembershipFormula_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim he (fun i ↦ nomatch i)).trans
    (eval_godelPresentedMembershipFormula_iff hp hq)

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedRoundComparison -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A proposed primitive code has slots label, first argument
presentation, second argument presentation, and result presentation.
Both arguments are retained even for unary evaluation. -/
def IsGodelPresentedPrimitiveCode (A k : V) (c : Fin 4 → V) : Prop :=
  IsGodelRoundPresentation A k (c 1) ∧ IsGodelRoundPresentation A k (c 2) ∧
    IsGodelPresentationPrimitiveOperation (c 0) (c 1) (c 2) (c 3)

/-- Interpret a presented primitive code as the original
`((label, second argument), first argument)` code. -/
noncomputable def godelPresentedPrimitiveCodeValue (A : V) (c : Fin 4 → V) : V :=
  ⟨⟨c 0, godelPresentationValue A (c 2)⟩ₖ, godelPresentationValue A (c 1)⟩ₖ

/-- The supplied previous-round comparison T compares the actual
denotations of all pairs of presentations of depth at most k. No
comparison among duplicate syntax codes is required. -/
def IsGodelRoundOrderPullback (A k T R : V) : Prop :=
  ∀ p, IsGodelRoundPresentation A k p → ∀ q, IsGodelRoundPresentation A k q →
    ((⟨p, q⟩ₖ : V) ∈ T ↔ (⟨godelPresentationValue A p, godelPresentationValue A q⟩ₖ : V) ∈ R)

/-- Original argument-first comparison on representatives: first
argument, second argument, then operation label. The tie tests use the
whole full-output equality relation, not raw syntax equality. -/
def godelPresentedPrimitiveCodeLt (A T : V) (c d : Fin 4 → V) : Prop :=
  (⟨c 1, d 1⟩ₖ : V) ∈ T ∨
    ((⟨c 1, d 1⟩ₖ : V) ∈ internalGodelIndependentEqualityQueries A ∧
      ((⟨c 2, d 2⟩ₖ : V) ∈ T ∨
        ((⟨c 2, d 2⟩ₖ : V) ∈ internalGodelIndependentEqualityQueries A ∧
          (⟨c 0, d 0⟩ₖ : V) ∈ (godelOrderingLabelOrder : V))))

theorem IsGodelPresentedPrimitiveCode.label_mem {A k : V} {c : Fin 4 → V}
    (hc : IsGodelPresentedPrimitiveCode A k c) : c 0 ∈ (godelOrderingLabelDomain : V) := by
  obtain ⟨_, _, _, _, _, _, hL, _⟩ := hc.2.2
  exact hL

theorem IsGodelPresentedPrimitiveCode.value_mem_codeDomain {A k : V} {c : Fin 4 → V}
    (hk : k ∈ (ω : V)) (hc : IsGodelPresentedPrimitiveCode A k c) :
    godelPresentedPrimitiveCodeValue A c ∈
      godelOrderingCodeDomain (godelClosureStage (A ∪ {A}) k) :=
  godelOrderingCodeDomain_code_iff.mpr
    ⟨hc.label_mem, hc.2.1.value_mem_closureStage hk, hc.1.value_mem_closureStage hk⟩

/-- Every original operation code lifts to a guarded presentation code.
The two arguments are amalgamated into one common parameter graph
without changing their outputs or depth bounds. -/
theorem exists_godelPresentedPrimitiveCode_of_mem_codeDomain {A k z : V}
    (hk : k ∈ (ω : V)) (hz : z ∈ godelOrderingCodeDomain (godelClosureStage (A ∪ {A}) k)) :
    ∃ c : Fin 4 → V, IsGodelPresentedPrimitiveCode A k c ∧
      godelPresentedPrimitiveCodeValue A c = z := by
  obtain ⟨p, hp, x, hx, rfl⟩ := mem_prod_iff.mp hz
  obtain ⟨l, hl, y, hy, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨n, a, b, v, hA, hB, hxEq, hyEq⟩ := exists_shared_godelRoundPresentations hk hx hy
  let c : Fin 4 → V := ![l, internalGodelPresentationCode n a v,
    internalGodelPresentationCode n b v,
    internalGodelPresentationCode n (godelPresentationPrimitiveExpression l a b) v]
  refine ⟨c, ⟨hA, hB, ⟨n, a, b, v, rfl, rfl, hl, rfl⟩⟩, ?_⟩
  change (⟨⟨l, godelPresentationValue A (internalGodelPresentationCode n b v)⟩ₖ,
    godelPresentationValue A (internalGodelPresentationCode n a v)⟩ₖ : V) = ⟨⟨l, y⟩ₖ, x⟩ₖ
  rw [hxEq, hyEq]

/-- Syntax construction gives the full original output, with no
requirement that the result be in the seed or local carrier. -/
theorem IsGodelPresentedPrimitiveCode.result_mem_pool_and_value {A k : V} {c : Fin 4 → V}
    (hc : IsGodelPresentedPrimitiveCode A k c) :
    c 3 ∈ internalGodelPresentationPool A ∧
      godelPresentationValue A (c 3) =
        godelOrderingCodeValue (godelPresentedPrimitiveCodeValue A c) := by
  obtain ⟨n, a, b, v, ha, hb, hl, ht⟩ := hc.2.2
  refine ⟨hc.2.2.output_mem_pool hc.1.1 hc.2.1.1, ?_⟩
  rw [ht, godelPresentationValue_code]
  unfold godelPresentedPrimitiveCodeValue godelOrderingCodeValue
  simp only [kpair.π₁_kpair, kpair.π₂_kpair, ha, hb, godelPresentationValue_code,
    eval_godelPresentationPrimitiveExpression]

theorem isInternalGodelPresentationOf_result_iff_codeEvaluation {A k y : V} {c : Fin 4 → V}
    (hk : k ∈ (ω : V)) (hc : IsGodelPresentedPrimitiveCode A k c) :
    IsInternalGodelPresentationOf A (c 3) y ↔
      (⟨godelPresentedPrimitiveCodeValue A c, y⟩ₖ : V) ∈
        godelOrderingEvaluation (godelClosureStage (A ∪ {A}) k) := by
  obtain ⟨hPool, hValue⟩ := hc.result_mem_pool_and_value
  rw [isInternalGodelPresentationOf_iff_value hPool, hValue, kpair_mem_godelOrderingEvaluation]
  exact ⟨fun h ↦ ⟨hc.value_mem_codeDomain hk, h⟩, And.right⟩

theorem godelPresentedPrimitiveCodeLt_iff_codeOrder {A k T R : V} {c d : Fin 4 → V}
    (hk : k ∈ (ω : V)) (hT : IsGodelRoundOrderPullback A k T R)
    (hc : IsGodelPresentedPrimitiveCode A k c) (hd : IsGodelPresentedPrimitiveCode A k d) :
    godelPresentedPrimitiveCodeLt A T c d ↔
      (⟨godelPresentedPrimitiveCodeValue A c, godelPresentedPrimitiveCodeValue A d⟩ₖ : V) ∈
        godelOrderingCodeOrder R (godelClosureStage (A ∪ {A}) k) := by
  unfold godelPresentedPrimitiveCodeLt godelPresentedPrimitiveCodeValue
  rw [godelOrderingCodeOrder_code_iff hc.label_mem hd.label_mem
    (hc.1.value_mem_closureStage hk) (hd.1.value_mem_closureStage hk)
    (hc.2.1.value_mem_closureStage hk) (hd.2.1.value_mem_closureStage hk)]
  rw [hT _ hc.1 _ hd.1, hT _ hc.2.1 _ hd.2.1,
    kpair_mem_internalGodelIndependentEqualityQueries_iff_value hc.1.1 hd.1.1,
    kpair_mem_internalGodelIndependentEqualityQueries_iff_value hc.2.1.1 hd.2.1.1]

/-- Least among presentations of the target's full output. Using
`not less` is essential: literally different presentations may be
the very same original code. -/
def IsLeastGodelPresentedPrimitiveCode (A k T p : V) (c : Fin 4 → V) : Prop :=
  IsLeastLiftedFiberCode (IsGodelPresentedPrimitiveCode A k)
    (fun u p ↦ (⟨u 3, p⟩ₖ : V) ∈ internalGodelIndependentEqualityQueries A)
    (godelPresentedPrimitiveCodeLt A T) c p

theorem isLeastGodelPresentedPrimitiveCode_iff_lifted {A k T p : V} {c : Fin 4 → V}
    (hp : p ∈ internalGodelPresentationPool A) :
    IsLeastGodelPresentedPrimitiveCode A k T p c ↔
      IsLeastLiftedFiberCode (IsGodelPresentedPrimitiveCode A k)
        (fun u y ↦ IsInternalGodelPresentationOf A (u 3) y)
        (godelPresentedPrimitiveCodeLt A T) c (godelPresentationValue A p) := by
  have hF (u : Fin 4 → V) (hu : IsGodelPresentedPrimitiveCode A k u) :
      (⟨u 3, p⟩ₖ : V) ∈ internalGodelIndependentEqualityQueries A ↔
        IsInternalGodelPresentationOf A (u 3) (godelPresentationValue A p) := by
    have hU := hu.result_mem_pool_and_value.1
    rw [kpair_mem_internalGodelIndependentEqualityQueries_iff_value hU hp,
      isInternalGodelPresentationOf_iff_value hU, eq_comm]
  unfold IsLeastGodelPresentedPrimitiveCode IsLeastLiftedFiberCode
  refine and_congr_right (fun hc ↦ ?_)
  exact and_congr (hF c hc) (forall_congr' (fun u ↦
    imp_congr_right (fun hu ↦ imp_congr (hF u hu) Iff.rfl)))

/-- For a unary least code the projected second argument is the
actual least value of the old round, not a copy of the first argument
or a tie-breaking choice of syntax. -/
theorem IsLeastGodelPresentedPrimitiveCode.unary_second_value_isLeast
    {A k T R p : V} {c : Fin 4 → V}
    (hc : IsLeastGodelPresentedPrimitiveCode A k T p c)
    (hk : k ∈ (ω : V)) (hR : IsWellOrderOn R (godelClosureStage (A ∪ {A}) k))
    (hT : IsGodelRoundOrderPullback A k T R) (hp : p ∈ internalGodelPresentationPool A)
    (hUnary : kpair.π₂ (c 0) ≠ (0 : V)) :
    IsLeastOf R (godelClosureStage (A ∪ {A}) k) (godelPresentationValue A (c 2)) := by
  have hLift := (isLeastGodelPresentedPrimitiveCode_iff_lifted hp).mp hc
  have hCode := ((isLeastLiftedFiberCode_iff
    (IsGodelPresentedPrimitiveCode A k)
    (fun u y ↦ IsInternalGodelPresentationOf A (u 3) y)
    (godelPresentedPrimitiveCodeLt A T) (godelPresentedPrimitiveCodeValue A)
    (godelOrderingCodeOrder_isWellOrderOn hR).1
    (fun _ hu ↦ hu.value_mem_codeDomain hk)
    (fun _ hz ↦ exists_godelPresentedPrimitiveCode_of_mem_codeDomain hk hz)
    (fun _ hu _ ↦ isInternalGodelPresentationOf_result_iff_codeEvaluation hk hu)
    (fun _ hu _ hv ↦ godelPresentedPrimitiveCodeLt_iff_codeOrder hk hT hu hv)
    c (godelPresentationValue A p)).mp hLift).2
  exact hCode.godelOrdering_unary_secondArgument_isLeast hR.1 hUnary

/-- The same-round selector compares least original operation codes
using only their presentations and the previous-round pullback. -/
def godelPresentedNewRoundLt (A k T p q : V) : Prop :=
  ∃ c d : Fin 4 → V, IsLeastGodelPresentedPrimitiveCode A k T p c ∧
    IsLeastGodelPresentedPrimitiveCode A k T q d ∧ godelPresentedPrimitiveCodeLt A T c d

theorem godelPresentedNewRoundLt_iff_orderedImageLt {A k T R p q : V}
    (hk : k ∈ (ω : V)) (hR : IsWellOrderOn R (godelClosureStage (A ∪ {A}) k))
    (hT : IsGodelRoundOrderPullback A k T R)
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    godelPresentedNewRoundLt A k T p q ↔
      orderedImageLt (godelOrderingCodeOrder R (godelClosureStage (A ∪ {A}) k))
        (godelOrderingCodeDomain (godelClosureStage (A ∪ {A}) k))
        (godelOrderingEvaluation (godelClosureStage (A ∪ {A}) k))
        (godelPresentationValue A p) (godelPresentationValue A q) := by
  rw [orderedImageLt_iff_exists_liftedFiberCodes
    (IsGodelPresentedPrimitiveCode A k)
    (fun c y ↦ IsInternalGodelPresentationOf A (c 3) y)
    (godelPresentedPrimitiveCodeLt A T) (godelPresentedPrimitiveCodeValue A)
    (godelOrderingCodeOrder_isWellOrderOn hR).1
    (fun _ hc ↦ hc.value_mem_codeDomain hk)
    (fun _ hz ↦ exists_godelPresentedPrimitiveCode_of_mem_codeDomain hk hz)
    (fun _ hc _ ↦ isInternalGodelPresentationOf_result_iff_codeEvaluation hk hc)
    (fun _ hc _ hd ↦ godelPresentedPrimitiveCodeLt_iff_codeOrder hk hT hc hd)]
  unfold godelPresentedNewRoundLt
  exact exists_congr (fun c ↦ exists_congr (fun d ↦
    and_congr (isLeastGodelPresentedPrimitiveCode_iff_lifted hp)
      (and_congr (isLeastGodelPresentedPrimitiveCode_iff_lifted hq) Iff.rfl)))

/-- On values first admitted together, the presentation comparison is
literally the comparison in the unchanged canonical hull order. The
previous-round order is supplied on presentations, not reconstructed
by this one-round theorem. -/
theorem godelPresentedNewRoundLt_iff_hullOrder {A k T R p q : V}
    (hk : k ∈ (ω : V)) (hR : IsWellOrderOn R (A ∪ {A}))
    (hT : IsGodelRoundOrderPullback A k T (kpair.π₂ (godelOrderingState R (A ∪ {A}) k)))
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A)
    (hx : godelPresentationValue A p ∈ godelOrderingNew (godelClosureStage (A ∪ {A}) k))
    (hy : godelPresentationValue A q ∈ godelOrderingNew (godelClosureStage (A ∪ {A}) k)) :
    godelPresentedNewRoundLt A k T p q ↔
      (⟨godelPresentationValue A p, godelPresentationValue A q⟩ₖ : V) ∈
        godelOrderingHullOrder R (A ∪ {A}) :=
  (godelPresentedNewRoundLt_iff_orderedImageLt hk (godelOrderingState_isWellOrderOn hR hk)
    hT hp hq).trans (kpair_mem_godelOrderingHullOrder_new_round_iff hR hk hx hy).symm

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedSeedLocal -/

namespace FFL.FirstOrder.SetTheory
section

/-- The probe `t` names either the seed carrier (variable zero in arity
zero) or an actual member (variable one in arity one). Slots: t, x, A. -/
def godelSeedVariableProbe : Semisentence ℒₛₑₜ 3 :=
  boundedPairComponents #0 (boundedPairComponents #0
    (boundedGodelVarConstructor #1 #0 ⋏
      ((boundedNumeralGraph 0 #0 ⋏ .rel Language.Set.Rel.eq ![#5, #6]) ⋎
       (boundedNumeralGraph 1 #0 ⋏ boundedPairRows #3
         (boundedNumeralGraph 0 #0 ⋏ .rel Language.Set.Rel.eq ![#1, #7])))))

theorem godelSeedVariableProbe_membershipBounded : IsMembershipBounded godelSeedVariableProbe :=
  boundedPairComponents_membershipBounded _ (boundedPairComponents_membershipBounded _
    (.and (boundedGodelVarConstructor_membershipBounded _ _)
      (.or (.and (boundedNumeralGraph_membershipBounded _ _) (.rel _ _))
        (.and (boundedNumeralGraph_membershipBounded _ _) (boundedPairRows_membershipBounded _
          (.and (boundedNumeralGraph_membershipBounded _ _) (.rel _ _)))))))

/-- Saturate by full-output equality so that arbitrary-depth presentations
of old values receive the same comparison. Slots: p, x, A, P, E. -/
def godelPresentedSeedValueFormula : Semisentence ℒₛₑₜ 5 :=
  membershipBex #3 (boundedPairMemGraph #5 #1 #0 ⋏
    godelSeedVariableProbe.subst ![#0, #2, #3])

theorem godelPresentedSeedValueFormula_membershipBounded :
    IsMembershipBounded godelPresentedSeedValueFormula :=
  .bex _ (.and (boundedPairMemGraph_membershipBounded _ _ _)
    (godelSeedVariableProbe_membershipBounded.subst _))

/-- Pull back an actual seed relation across denotations. Slots p,q,A,P,E,R.
Quantify only over actual rows of the order and the guarded pool. -/
def godelPresentedSeedLtFormula : Semisentence ℒₛₑₜ 6 :=
  boundedPairRows #5 (godelPresentedSeedValueFormula.subst ![#2, #0, #4, #5, #6] ⋏
    godelPresentedSeedValueFormula.subst ![#3, #1, #4, #5, #6])

theorem godelPresentedSeedLtFormula_membershipBounded :
    IsMembershipBounded godelPresentedSeedLtFormula :=
  boundedPairRows_membershipBounded _ (.and
    (godelPresentedSeedValueFormula_membershipBounded.subst _)
    (godelPresentedSeedValueFormula_membershipBounded.subst _))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem eval_godelSeedVariableProbe (e : Fin 3 → V) :
    V ⊧/e godelSeedVariableProbe ↔ ∃ n v : V,
      e 0 = internalGodelPresentationCode n (internalGodelVar n) v ∧
        ((n = 0 ∧ e 1 = e 2) ∨ (n = succ 0 ∧ (⟨0, e 1⟩ₖ : V) ∈ v)) := by
  have hRaw : V ⊧/e godelSeedVariableProbe ↔ ∃ key v : V,
      e 0 = ⟨key, v⟩ₖ ∧ ∃ n c : V, key = ⟨n, c⟩ₖ ∧ c = internalGodelVar n ∧
        ((n = 0 ∧ e 1 = e 2) ∨ (n = succ 0 ∧
          ∃ i y : V, (⟨i, y⟩ₖ : V) ∈ v ∧ i = 0 ∧ y = e 1)) := by
    simp only [godelSeedVariableProbe, eval_boundedPairComponents, eval_boundedPairRows,
      LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
      LogicalConnective.HomClass.map_or, LogicalConnective.Prop.or_eq,
      eval_boundedGodelVarConstructor, eval_boundedNumeralGraph_iff, Semiformula.eval_rel₂,
      Semiterm.val_bvar, Matrix.cons_val]
    rfl
  rw [hRaw]
  constructor
  · rintro ⟨key, v, hKey, n, c, rfl, rfl, h | ⟨hn, _, _, hxy, rfl, rfl⟩⟩
    · exact ⟨n, v, hKey, Or.inl h⟩
    · exact ⟨n, v, hKey, Or.inr ⟨hn, hxy⟩⟩
  · rintro ⟨n, v, hCode, h | ⟨hn, hrow⟩⟩
    · exact ⟨_, v, hCode, n, _, rfl, rfl, Or.inl h⟩
    · exact ⟨_, v, hCode, n, _, rfl, rfl, Or.inr ⟨hn, 0, _, hrow, rfl, rfl⟩⟩

theorem godelSeedVariableProbe_value {p x A : V} (hp : p ∈ internalGodelPresentationPool A)
    (h : V ⊧/![p, x, A] godelSeedVariableProbe) : godelPresentationValue A p = x := by
  obtain ⟨n, v, hCode, hCase⟩ := (eval_godelSeedVariableProbe _).mp h
  change p = internalGodelPresentationCode n (internalGodelVar n) v at hCode
  subst p
  obtain ⟨_, hOf⟩ := mem_internalGodelPresentationPool_iff.mp hp
  have hv := (isInternalGodelPresentationOf_code_iff.mp hOf).2.1
  rw [godelPresentationValue_code, internalGodelEval_var]
  rcases hCase with ⟨rfl, hx⟩ | ⟨rfl, hxy⟩
  · exact (internalGodelInputAssignment_zero hv).trans hx.symm
  · exact (internalGodelInputAssignment_succ hv (mem_succ_self _)).trans (value_eq_of_kpair_mem
    hv.2 hxy)

theorem exists_godelSeedVariableProbe {x A : V} (hx : x ∈ A ∪ ({A} : V)) :
    ∃ p ∈ internalGodelPresentationPool A, V ⊧/![p, x, A] godelSeedVariableProbe := by
  rcases mem_union_iff.mp hx with hx | hx
  · let v := assignmentPrepend A 0 x ∅
    have hv : IsInternalAssignment A (succ 0) v := (IsInternalAssignment.empty A).prepend hx
    let p := internalGodelPresentationCode (succ 0) (internalGodelVar (succ 0)) v
    have hp : p ∈ internalGodelPresentationPool A :=
      mem_internalGodelPresentationPool_iff.mpr ⟨_, isInternalGodelPresentationOf_code_iff.mpr
        ⟨isInternalGodelExpression_var_iff.mpr ⟨ω_succ_closed hv.1, mem_succ_self _⟩, hv, rfl⟩⟩
    obtain ⟨y, hrow, _⟩ := exists_unique_of_mem_function hv.2 0 (mem_succ_self _)
    have hy : y = x := (value_eq_of_kpair_mem hv.2 hrow).symm.trans
      (assignmentPrepend_zero (IsInternalAssignment.empty A) hx)
    exact ⟨p, hp, (eval_godelSeedVariableProbe _).mpr ⟨_, v, rfl, Or.inr ⟨rfl, hy ▸ hrow⟩⟩⟩
  · have hEq : x = A := mem_singleton_iff.mp hx
    subst x
    let p := internalGodelPresentationCode 0 (internalGodelVar 0) (∅ : V)
    have hp : p ∈ internalGodelPresentationPool A :=
      mem_internalGodelPresentationPool_iff.mpr ⟨_, isInternalGodelPresentationOf_code_iff.mpr
        ⟨isInternalGodelExpression_var_iff.mpr ⟨ω_succ_closed zero_mem_ω, mem_succ_self _⟩,
          IsInternalAssignment.empty A, rfl⟩⟩
    exact ⟨p, hp, (eval_godelSeedVariableProbe _).mpr ⟨_, ∅, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_seedSubst {m n : ℕ} (φ : Semisentence ℒₛₑₜ m)
    (σ : Fin m → Semiterm ℒₛₑₜ Empty n) (e : Fin n → V) (u : Fin m → V)
    (h : ∀ i, (σ i).val e Empty.elim = u i) :
    V ⊧/e (φ.subst σ) ↔ V ⊧/u φ := by
  rw [Semiformula.eval_substs, show Semiterm.val e Empty.elim ∘ σ = u from funext h]

private theorem eval_godelPresentedSeedValueFormula (e : Fin 5 → V) :
    V ⊧/e godelPresentedSeedValueFormula ↔
      ∃ t ∈ e 3, (⟨e 0, t⟩ₖ : V) ∈ e 4 ∧ V ⊧/![t, e 1, e 2] godelSeedVariableProbe := by
  rw [godelPresentedSeedValueFormula, eval_membershipBex]
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  rw [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedPairMemGraph_iff]
  apply and_congr_right
  intro _
  exact eval_seedSubst (m := 3) _ _ _ _ (by intro i; fin_cases i <;> rfl)

/-- Full-output equality with a named seed value, independently of the
depth of the given presentation. -/
theorem eval_godelPresentedSeedValueFormula_iff {A p x : V}
    (hp : p ∈ internalGodelPresentationPool A) (hx : x ∈ A ∪ ({A} : V)) :
    V ⊧/![p, x, A, internalGodelPresentationPool A, internalGodelIndependentEqualityQueries A]
        godelPresentedSeedValueFormula ↔ godelPresentationValue A p = x := by
  rw [eval_godelPresentedSeedValueFormula]
  constructor
  · rintro ⟨t, ht, hE, hProbe⟩
    exact ((kpair_mem_internalGodelIndependentEqualityQueries_iff_value hp ht).mp hE).trans
      (godelSeedVariableProbe_value ht hProbe)
  · intro heq
    obtain ⟨t, ht, hProbe⟩ := exists_godelSeedVariableProbe hx
    exact ⟨t, ht, (kpair_mem_internalGodelIndependentEqualityQueries_iff_value hp ht).mpr
      (heq.trans (godelSeedVariableProbe_value ht hProbe).symm), hProbe⟩

/-- Exact pullback of any supported seed relation, including the original
well-order with the carrier appended at its end. No closure of M is required. -/
theorem evalInSet_godelPresentedSeedLtFormula_iff {A M R p q : V} (hM : IsTransitive M)
    (hR : R ⊆ (A ∪ ({A} : V)) ×ˢ (A ∪ ({A} : V)))
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A)
    (he : ∀ i, (![p, q, A, internalGodelPresentationPool A,
      internalGodelIndependentEqualityQueries A, R] :
      Fin 6 → V) i ∈ M) :
    evalInSet M ![p, q, A, internalGodelPresentationPool A,
      internalGodelIndependentEqualityQueries A, R]
        Empty.elim godelPresentedSeedLtFormula ↔ (⟨godelPresentationValue A p,
          godelPresentationValue A q⟩ₖ : V) ∈ R := by
  let e : Fin 6 → V := ![p, q, A, internalGodelPresentationPool A,
    internalGodelIndependentEqualityQueries A, R]
  rw [godelPresentedSeedLtFormula_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)]
  have hRaw : V ⊧/e godelPresentedSeedLtFormula ↔ ∃ x y : V, (⟨x, y⟩ₖ : V) ∈ R ∧
      (V ⊧/![p, x, A, internalGodelPresentationPool A, internalGodelIndependentEqualityQueries A]
        godelPresentedSeedValueFormula) ∧
      V ⊧/![q, y, A, internalGodelPresentationPool A, internalGodelIndependentEqualityQueries A]
        godelPresentedSeedValueFormula := by
    rw [godelPresentedSeedLtFormula, eval_boundedPairRows]
    apply exists_congr
    intro x
    apply exists_congr
    intro y
    apply and_congr_right
    intro _
    rw [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq]
    apply and_congr
    · exact eval_seedSubst (m := 5) _ _ _ _ (by intro i; fin_cases i <;> rfl)
    · exact eval_seedSubst (m := 5) _ _ _ _ (by intro i; fin_cases i <;> rfl)
  rw [hRaw]
  constructor
  · rintro ⟨x, y, hxy, hpx, hqy⟩
    obtain ⟨hx, hy⟩ := kpair_mem_iff.mp (hR _ hxy)
    rwa [(eval_godelPresentedSeedValueFormula_iff hp hx).mp hpx,
      (eval_godelPresentedSeedValueFormula_iff hq hy).mp hqy]
  · intro hxy
    obtain ⟨hx, hy⟩ := kpair_mem_iff.mp (hR _ hxy)
    exact ⟨_, _, hxy, (eval_godelPresentedSeedValueFormula_iff hp hx).mpr rfl,
      (eval_godelPresentedSeedValueFormula_iff hq hy).mpr rfl⟩

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedPrimitiveCodeLocal -/

namespace FFL.FirstOrder.SetTheory
section

/-- Slots k,P,H,E,p,l,a,b,t; certify a primitive result in the
full-output fiber of the target p. Depth tests use only H. -/
def godelPresentedPrimitiveFiberFormula : Semisentence ℒₛₑₜ 9 :=
  godelRoundPresentationFormula.subst ![#6, #1, #0, #2] ⋏
    (godelRoundPresentationFormula.subst ![#7, #1, #0, #2] ⋏
      (godelPresentationPrimitiveOperationFormula.subst ![#5, #6, #7, #8] ⋏
        boundedPairMemGraph #3 #8 #4))

/-- Slots T,E,O,l,a,b,l',a',b'. This is a bounded comparison of
the two real argument values and the original operation labels. -/
def godelPresentedPrimitiveLtFormula : Semisentence ℒₛₑₜ 9 :=
  boundedPairMemGraph #0 #4 #7 ⋎
    (boundedPairMemGraph #1 #4 #7 ⋏
      (boundedPairMemGraph #0 #5 #8 ⋎
        (boundedPairMemGraph #1 #5 #8 ⋏ boundedPairMemGraph #2 #3 #6)))

theorem godelPresentedPrimitiveLtFormula_membershipBounded :
    IsMembershipBounded godelPresentedPrimitiveLtFormula :=
  .or (boundedPairMemGraph_membershipBounded _ _ _)
    (.and (boundedPairMemGraph_membershipBounded _ _ _)
      (.or (boundedPairMemGraph_membershipBounded _ _ _)
        (.and (boundedPairMemGraph_membershipBounded _ _ _)
          (boundedPairMemGraph_membershipBounded _ _ _))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem evalInSet_localSubst_to {M : V} {n m : ℕ}
    (φ : Semisentence ℒₛₑₜ m) (σ : Fin m → Semiterm ℒₛₑₜ Empty n)
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (u : Fin m → V)
    (hU : ∀ i, (σ i).val e Empty.elim = u i) :
    evalInSet M e Empty.elim (φ.subst σ) ↔ evalInSet M u Empty.elim φ := by
  have h := evalInSet_closed_subst M φ σ e he
  rw [funext hU] at h
  exact h

theorem evalInSet_godelPresentedPrimitiveLtFormula_iff
    {A M T : V} (hM : IsTransitive M) (c d : Fin 4 → V)
    (he : ∀ i, (![T, internalGodelIndependentEqualityQueries A, godelOrderingLabelOrder,
        c 0, c 1, c 2, d 0, d 1, d 2] : Fin 9 → V) i ∈ M) :
    evalInSet M ![T, internalGodelIndependentEqualityQueries A, godelOrderingLabelOrder,
        c 0, c 1, c 2, d 0, d 1, d 2] Empty.elim godelPresentedPrimitiveLtFormula ↔
      godelPresentedPrimitiveCodeLt A T c d := by
  rw [godelPresentedPrimitiveLtFormula_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim he (fun i ↦ nomatch i)]
  simp only [godelPresentedPrimitiveLtFormula, godelPresentedPrimitiveCodeLt,
    LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.or_eq, LogicalConnective.Prop.and_eq,
    eval_boundedPairMemGraph_iff, Semiterm.val_bvar]
  rfl

/-- Literal semantics of the primitive fiber test, including the
original common-context constructors and both bounded-depth arguments. -/
theorem evalInSet_godelPresentedPrimitiveFiberFormula_iff
    {A M H k p : V} (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (hH : ∀ n c : V, IsInternalGodelExpression n c → ∀ d : V,
      (⟨d, c⟩ₖ : V) ∈ H ↔ d = internalGodelExpressionDepth c)
    (c : Fin 4 → V)
    (he : ∀ i, (![k, internalGodelPresentationPool A, H, internalGodelIndependentEqualityQueries A,
      p, c 0, c 1, c 2, c 3] : Fin 9 → V) i ∈ M) :
    evalInSet M ![k, internalGodelPresentationPool A, H, internalGodelIndependentEqualityQueries A,
      p, c 0, c 1, c 2, c 3] Empty.elim godelPresentedPrimitiveFiberFormula ↔
      IsGodelPresentedPrimitiveCode A k c ∧
        (⟨c 3, p⟩ₖ : V) ∈ internalGodelIndependentEqualityQueries A := by
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let e : Fin 9 → V := ![k, P, H, E, p, c 0, c 1, c 2, c 3]
  have hl := evalInSet_localSubst_to godelRoundPresentationFormula ![#6, #1, #0, #2] e he
    ![c 1, P, k, H] (by intro i; fin_cases i <;> rfl)
  have hr := evalInSet_localSubst_to godelRoundPresentationFormula ![#7, #1, #0, #2] e he
    ![c 2, P, k, H] (by intro i; fin_cases i <;> rfl)
  have hOp := evalInSet_localSubst_to godelPresentationPrimitiveOperationFormula ![#5, #6, #7,
    #8] e he
    ![c 0, c 1, c 2, c 3] (by intro i; fin_cases i <;> rfl)
  have hLeft : evalInSet M ![c 1, P, k, H] Empty.elim godelRoundPresentationFormula ↔
      IsGodelRoundPresentation A k (c 1) := by
    apply evalInSet_godelRoundPresentationFormula_iff hM _ ?_ rfl hH
    intro i
    fin_cases i
    · exact he 6
    · exact he 1
    · exact he 0
    · exact he 2
  have hRight : evalInSet M ![c 2, P, k, H] Empty.elim godelRoundPresentationFormula ↔
      IsGodelRoundPresentation A k (c 2) := by
    apply evalInSet_godelRoundPresentationFormula_iff hM _ ?_ rfl hH
    intro i
    fin_cases i
    · exact he 7
    · exact he 1
    · exact he 0
    · exact he 2
  have hOperation : evalInSet M ![c 0, c 1, c 2,
    c 3] Empty.elim godelPresentationPrimitiveOperationFormula ↔
      IsGodelPresentationPrimitiveOperation (c 0) (c 1) (c 2) (c 3) := by
    exact evalInSet_godelPresentationPrimitiveOperationFormula hM hHF
      (he 5) (he 6) (he 7) (he 8)
  have hEq : evalInSet M e Empty.elim (boundedPairMemGraph #3 #8 #4) ↔
      (⟨c 3, p⟩ₖ : V) ∈ E :=
    ((boundedPairMemGraph_membershipBounded (#3 : Semiterm ℒₛₑₜ Empty 9) #8 #4).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)).trans
      (eval_boundedPairMemGraph_iff e Empty.elim _ _ _)
  change evalInSet M e Empty.elim godelPresentedPrimitiveFiberFormula ↔ _
  rw [godelPresentedPrimitiveFiberFormula]
  simp only [evalInSet_and_iff, hl, hr, hOp, hLeft, hRight, hOperation, hEq,
    IsGodelPresentedPrimitiveCode]
  exact ⟨fun ⟨hA, hB, hC, hD⟩ ↦ ⟨⟨hA, hB, hC⟩, hD⟩,
    fun ⟨⟨hA, hB, hC⟩, hD⟩ ↦ ⟨hA, hB, hC, hD⟩⟩

/-- Every valid primitive-code candidate is in any one support set
covering the presentation pool and the finite label domain. This is
used for bounded search over competing codes, with no output values. -/
theorem IsGodelPresentedPrimitiveCode.coords_mem_of_cover {A k W : V} {c : Fin 4 → V}
    (hc : IsGodelPresentedPrimitiveCode A k c)
    (hP : internalGodelPresentationPool A ⊆ W) (hL : (godelOrderingLabelDomain : V) ⊆ W) :
    ∀ i, c i ∈ W := by
  intro i
  fin_cases i
  · exact hL _ hc.label_mem
  · exact hP _ hc.1.1
  · exact hP _ hc.2.1.1
  · exact hP _ hc.result_mem_pool_and_value.1

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedRoundTables -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Pull a relation on outputs back to *every* pair of guarded presentations,
including deep presentations of already admitted values. -/
noncomputable def godelPresentedOrderTable (A U : V) : V :=
  sep (internalGodelPresentationPool A ×ˢ internalGodelPresentationPool A)
    (fun z ↦ (⟨godelPresentationValue A (kpair.π₁ z),
      godelPresentationValue A (kpair.π₂ z)⟩ₖ : V) ∈ U) (by zdef)

theorem mem_godelPresentedOrderTable_iff {A U z : V} :
    z ∈ godelPresentedOrderTable A U ↔
      z ∈ internalGodelPresentationPool A ×ˢ internalGodelPresentationPool A ∧
      (⟨godelPresentationValue A (kpair.π₁ z), godelPresentationValue A (kpair.π₂ z)⟩ₖ : V) ∈ U :=
  mem_sep_iff

instance godelPresentedOrderTable.definable :
    ℒₛₑₜ-function₂[V] godelPresentedOrderTable := by
  have h : ℒₛₑₜ-relation₃[V] (fun T A U : V ↦ ∀ z, z ∈ T ↔
      z ∈ internalGodelPresentationPool A ×ˢ internalGodelPresentationPool A ∧
      (⟨godelPresentationValue A (kpair.π₁ z), godelPresentationValue A (kpair.π₂ z)⟩ₖ : V) ∈
        U) := by
    zdef
  apply h.of_iff
  intro e
  simp only [mem_ext_iff, mem_godelPresentedOrderTable_iff]
  rfl

theorem kpair_mem_godelPresentedOrderTable_iff {A U p q : V}
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    (⟨p, q⟩ₖ : V) ∈ godelPresentedOrderTable A U ↔
      (⟨godelPresentationValue A p, godelPresentationValue A q⟩ₖ : V) ∈ U := by
  simp only [mem_godelPresentedOrderTable_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair,
    hp, hq, true_and]

/-- The ambient exact round table. Its inputs are the carrier, an order on the
seed carrier with the carrier adjoined, and the native round index. -/
noncomputable def godelPresentedRoundTable (A R k : V) : V :=
  godelPresentedOrderTable A (kpair.π₂ (godelOrderingState R (A ∪ {A}) k))

instance godelPresentedRoundTable.definable :
    ℒₛₑₜ-function₃[V] godelPresentedRoundTable := by
  unfold godelPresentedRoundTable
  zdef

theorem godelPresentedRoundTable_subset_pool_product (A R k : V) :
    godelPresentedRoundTable A R k ⊆
      internalGodelPresentationPool A ×ˢ internalGodelPresentationPool A :=
  fun _ hz ↦ (mem_godelPresentedOrderTable_iff.mp hz).1

theorem kpair_mem_godelPresentedRoundTable_iff {A R k p q : V}
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    (⟨p, q⟩ₖ : V) ∈ godelPresentedRoundTable A R k ↔
      (⟨godelPresentationValue A p, godelPresentationValue A q⟩ₖ : V) ∈
        kpair.π₂ (godelOrderingState R (A ∪ {A}) k) :=
  kpair_mem_godelPresentedOrderTable_iff hp hq

theorem godelPresentedRoundTable_pullback (A R k : V) :
    IsGodelRoundOrderPullback A k (godelPresentedRoundTable A R k)
      (kpair.π₂ (godelOrderingState R (A ∪ {A}) k)) :=
  fun _ hp _ hq ↦ kpair_mem_godelPresentedRoundTable_iff hp.1 hq.1

@[simp] theorem godelPresentedRoundTable_zero (A R : V) :
    godelPresentedRoundTable A R 0 = godelPresentedOrderTable A R := by
  simp only [godelPresentedRoundTable, godelOrderingState_zero, kpair.π₂_kpair]

/-- Complete recurrence on guarded rows. The old/new tests use membership of
the *value* in the successive carriers, not the depth of its chosen syntax. -/
theorem kpair_mem_godelPresentedRoundTable_succ_iff {A R k p q : V}
    (hk : k ∈ (ω : V)) (hR : IsWellOrderOn R (A ∪ {A}))
    (hp : p ∈ internalGodelPresentationPool A) (hq : q ∈ internalGodelPresentationPool A) :
    (⟨p, q⟩ₖ : V) ∈ godelPresentedRoundTable A R (succ k) ↔
      (⟨p, q⟩ₖ : V) ∈ godelPresentedRoundTable A R k ∨
      (godelPresentationValue A p ∈ godelClosureStage (A ∪ {A}) k ∧
        godelPresentationValue A q ∈ godelClosureStage (A ∪ {A}) (succ k) ∧
        godelPresentationValue A q ∉ godelClosureStage (A ∪ {A}) k) ∨
      (godelPresentationValue A p ∈ godelClosureStage (A ∪ {A}) (succ k) ∧
        godelPresentationValue A p ∉ godelClosureStage (A ∪ {A}) k ∧
        godelPresentationValue A q ∈ godelClosureStage (A ∪ {A}) (succ k) ∧
        godelPresentationValue A q ∉ godelClosureStage (A ∪ {A}) k ∧
        godelPresentedNewRoundLt A k (godelPresentedRoundTable A R k) p q) := by
  classical
  let S := A ∪ ({A} : V)
  let X := godelClosureStage S k
  let Y := godelClosureStage S (succ k)
  let x := godelPresentationValue A p
  let y := godelPresentationValue A q
  let U := kpair.π₂ (godelOrderingState R S k)
  let W := kpair.π₂ (godelOrderingState R S (succ k))
  have he : IsOrderEndExtension U X W Y := godelOrderingState_endExtension_succ hR hk
  have hW : IsWellOrderOn W Y := godelOrderingState_isWellOrderOn hR (ω_succ_closed hk)
  have hNew (z : V) (hz : z ∈ Y) (hn : z ∉ X) : z ∈ godelOrderingNew X := by
    rw [godelOrderingNew_eq_successive_carrier_difference hk]
    exact mem_sdiff_iff.mpr ⟨hz, hn⟩
  have hCompare (hx' : x ∈ Y) (hnx : x ∉ X) (hy' : y ∈ Y) (hny : y ∉ X) :
      godelPresentedNewRoundLt A k (godelPresentedRoundTable A R k) p q ↔
        (⟨x, y⟩ₖ : V) ∈ W :=
    (godelPresentedNewRoundLt_iff_hullOrder hk hR (godelPresentedRoundTable_pullback A R k)
      hp hq (hNew x hx' hnx) (hNew y hy' hny)).trans
      (kpair_mem_godelOrderingHullOrder_iff_of_mem_round hR (ω_succ_closed hk) hx' hy')
  simp only [kpair_mem_godelPresentedRoundTable_iff hp hq]
  change (⟨x, y⟩ₖ : V) ∈ W ↔ (⟨x, y⟩ₖ : V) ∈ U ∨ (x ∈ X ∧ y ∈ Y ∧ y ∉ X) ∨
    (x ∈ Y ∧ x ∉ X ∧ y ∈ Y ∧ y ∉ X ∧
      godelPresentedNewRoundLt A k (godelPresentedRoundTable A R k) p q)
  constructor
  · intro h
    obtain ⟨hx', hy'⟩ := kpair_mem_iff.mp (hW.1.subset_prod _ h)
    by_cases hy : y ∈ X
    · have hx := he.2.2.2 y hy x hx' h
      exact Or.inl ((he.2.2.1 x hx y hy).mp h)
    · by_cases hx : x ∈ X
      · exact Or.inr (Or.inl ⟨hx, hy', hy⟩)
      · exact Or.inr (Or.inr ⟨hx', hx, hy', hy, (hCompare hx' hx hy' hy).mpr h⟩)
  · rintro (h | ⟨hx, hy', hy⟩ | ⟨hx', hx, hy', hy, h⟩)
    · exact he.2.1 _ h
    · exact (kpair_mem_godelOrderingHullOrder_iff_of_mem_round hR (ω_succ_closed hk)
        (he.1 x hx) hy').mp (godelOrderingHullOrder_old_before_new_round hR hk hx (hNew y hy' hy))
    · exact (hCompare hx' hx hy' hy).mp h

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPresentedSubsetValueLocal -/

namespace FFL.FirstOrder.SetTheory
section

/-- Ask about a *named* member of A by probing its full output through
an actual seed presentation. Slots a, p, A, P, E. -/
def godelPresentedNamedMembership : Semisentence ℒₛₑₜ 5 :=
  membershipBex #3 (godelPresentedSeedValueFormula.subst ![#0, #1, #3, #4, #5] ⋏
    godelPresentedMembershipFormula.subst ![#0, #2, #4, #5])

theorem godelPresentedNamedMembership_membershipBounded :
    IsMembershipBounded godelPresentedNamedMembership :=
  .bex _ (.and (godelPresentedSeedValueFormula_membershipBounded.subst _)
    (godelPresentedMembershipFormula_membershipBounded.subst _))

/-- Match an arbitrary presentation to an actual named subset. Slots
p, x, A, P, E, S. The two subset guards are essential: agreement on A alone
could not rule out additional output members outside A. -/
def godelPresentedSubsetValueFormula : Semisentence ℒₛₑₜ 6 :=
  .rel Language.Set.Rel.mem ![#0, #5] ⋏
    (membershipBall #1 (.rel Language.Set.Rel.mem ![#0, #3]) ⋏
      membershipBall #2 (.rel Language.Set.Rel.mem ![#0, #2] 🡘
        godelPresentedNamedMembership.subst ![#0, #1, #3, #4, #5]))

theorem godelPresentedSubsetValueFormula_membershipBounded :
    IsMembershipBounded godelPresentedSubsetValueFormula :=
  .and (.rel _ _) (.and (.ball _ (.rel _ _))
    (.ball _ (.and ((IsMembershipBounded.rel _ _).imp
      (godelPresentedNamedMembership_membershipBounded.subst _))
      ((godelPresentedNamedMembership_membershipBounded.subst _).imp (.rel _ _)))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem godelPresentation_mem_fullOutputSubsetQueries_iff {A p : V}
    (hp : p ∈ internalGodelPresentationPool A) :
    p ∈ internalGodelFullOutputSubsetQueries A ↔ godelPresentationValue A p ⊆ A := by
  obtain ⟨_, n, c, v, rfl, hc, hv, _⟩ := mem_internalGodelPresentationPool_iff.mp hp
  rw [godelPresentationValue_code, internalGodelPresentationCode, internalGodelSubsetQuery_mem_iff]
  simp only [hc, hv, true_and]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_namedSubst {m n : ℕ} (φ : Semisentence ℒₛₑₜ m)
    (σ : Fin m → Semiterm ℒₛₑₜ Empty n) (e : Fin n → V) (u : Fin m → V)
    (h : ∀ i, (σ i).val e Empty.elim = u i) :
    V ⊧/e (φ.subst σ) ↔ V ⊧/u φ := by
  rw [Semiformula.eval_substs, show Semiterm.val e Empty.elim ∘ σ = u from funext h]

theorem eval_godelPresentedNamedMembership_iff {A p a : V}
    (hp : p ∈ internalGodelPresentationPool A) (ha : a ∈ A) :
    V ⊧/![a, p, A, internalGodelPresentationPool A, internalGodelIndependentEqualityQueries A]
      godelPresentedNamedMembership ↔ a ∈ godelPresentationValue A p := by
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let e : Fin 5 → V := ![a, p, A, P, E]
  have hRaw : V ⊧/e godelPresentedNamedMembership ↔
      ∃ q ∈ P, godelPresentationValue A q = a ∧ godelPresentationValue A q ∈
        godelPresentationValue A p := by
    rw [godelPresentedNamedMembership, eval_membershipBex]
    apply exists_congr
    intro q
    apply and_congr_right
    intro hq
    rw [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq]
    apply and_congr
    · exact (eval_namedSubst (m := 5) _ _ _ ![q, a, A, P,
      E] (by intro j; fin_cases j <;> rfl)).trans
        (eval_godelPresentedSeedValueFormula_iff hq (mem_union_iff.mpr (.inl ha)))
    · exact (eval_namedSubst (m := 4) _ _ _ ![q, p, P, E] (by intro j; fin_cases j <;> rfl)).trans
        (eval_godelPresentedMembershipFormula_iff hq hp)
  rw [hRaw]
  constructor
  · rintro ⟨q, _, rfl, h⟩
    exact h
  · intro h
    obtain ⟨q, hq, hProbe⟩ := exists_godelSeedVariableProbe (mem_union_iff.mpr (.inl ha))
    have hVal := godelSeedVariableProbe_value hq hProbe
    exact ⟨q, hq, hVal, hVal ▸ h⟩

theorem evalInSet_godelPresentedSubsetValueFormula_iff {M A p x : V} (hM : IsTransitive M)
    (hp : p ∈ internalGodelPresentationPool A)
    (he : ∀ i, (![p, x, A, internalGodelPresentationPool A,
      internalGodelIndependentEqualityQueries A,
      internalGodelFullOutputSubsetQueries A] : Fin 6 → V) i ∈ M) :
    evalInSet M ![p, x, A, internalGodelPresentationPool A,
      internalGodelIndependentEqualityQueries A,
      internalGodelFullOutputSubsetQueries A] Empty.elim godelPresentedSubsetValueFormula ↔
      godelPresentationValue A p = x ∧ x ⊆ A := by
  let P := internalGodelPresentationPool A
  let E := internalGodelIndependentEqualityQueries A
  let e : Fin 6 → V := ![p, x, A, P, E, internalGodelFullOutputSubsetQueries A]
  rw [godelPresentedSubsetValueFormula_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)]
  have hRaw : V ⊧/e godelPresentedSubsetValueFormula ↔ godelPresentationValue A p ⊆ A ∧
      x ⊆ A ∧ ∀ a ∈ A, a ∈ x ↔ a ∈ godelPresentationValue A p := by
    simp only [godelPresentedSubsetValueFormula, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq,
      Semiformula.eval_rel₂, eval_membershipBall, Semiterm.val_bvar, Matrix.cons_val,
      LogicalConnective.HomClass.map_iff, LogicalConnective.Prop.iff_eq]
    apply and_congr (godelPresentation_mem_fullOutputSubsetQueries_iff hp)
    apply and_congr_right
    intro _
    apply forall_congr'
    intro a
    apply forall_congr'
    intro ha
    apply iff_congr Iff.rfl
    exact (eval_namedSubst (m := 5) _ _ _ ![a, p, A, P, E] (by intro j; fin_cases j <;> rfl)).trans
      (eval_godelPresentedNamedMembership_iff hp ha)
  rw [hRaw]
  constructor
  · rintro ⟨hVal, hx, hEq⟩
    exact ⟨subset_antisymm (fun a ha ↦ (hEq a (hVal a ha)).mpr ha)
      (fun a ha ↦ (hEq a (hx a ha)).mp ha), hx⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨hx, hx, fun _ _ ↦ Iff.rfl⟩

end
end FFL.FirstOrder.SetTheory
