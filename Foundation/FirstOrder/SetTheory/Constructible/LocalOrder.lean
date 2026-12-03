module

public import Foundation.FirstOrder.SetTheory.Constructible.Condensation
public import Foundation.FirstOrder.SetTheory.Constructible.GodelPresentedTables
public import Foundation.FirstOrder.SetTheory.Constructible.GodelWellOrder
public import Foundation.FirstOrder.SetTheory.Constructible.Hierarchy
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelSyntax
public import Foundation.FirstOrder.SetTheory.Constructible.OrderBasics
public import Foundation.FirstOrder.SetTheory.Constructible.WellOrderGCH
public import Foundation.FirstOrder.SetTheory.Regularity.Hierarchy

/-!
# Canonical Constructible Order at Every Limit Stage

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### ConstructibleLocalDefOrder -/

namespace FFL.FirstOrder.SetTheory
section

/-- Named seed order and carrier precede (new order, old order,
new typed Def carrier, old carrier). The output carrier is never an
implicit local-totality assumption. -/
def localConstructibleDefOrderBodyFormula : Semisentence ℒₛₑₜ 6 :=
  boundedInsertGraph #1 #5 #5 ⋏
    (godelOrderingSeedOrderFormula.subst ![#0, #3, #5] ⋏
      (localTotalDefinablePowerSetFormula.subst ![#4, #5] ⋏
        boundedBinaryRelationGraph #2 #4
          (localGodelOrderingHullComparisonFormula.subst ![#0, #1, #2, #3])))

/-- A fixed local graph checker with arguments (T,R,D,A). It names
the actual seed values and compares only pairs of members of D.
No whole ordered hull or ordered transfinite history is a witness. -/
def localConstructibleDefOrderFormula : Semisentence ℒₛₑₜ 4 :=
  ∃¹ (∃¹ localConstructibleDefOrderBodyFormula)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem defOrder_insert_self (A : V) : insert A A = A ∪ {A} := by
  rw [insert_def, union_comm]

private theorem defOrder_pairClauses_iff (T B Q : V) (P : V → V → Prop)
    (hSub : Q ⊆ B ×ˢ B)
    (hPair : ∀ x ∈ B, ∀ y ∈ B, P x y ↔ ⟨x, y⟩ₖ ∈ Q) :
    ((∀ p ∈ T, ∃ x ∈ B, ∃ y ∈ B, p = ⟨x, y⟩ₖ ∧ P x y) ∧
      ∀ x ∈ B, ∀ y ∈ B, P x y → ⟨x, y⟩ₖ ∈ T) ↔ T = Q := by
  constructor
  · rintro ⟨hRows, hTotal⟩
    apply mem_ext
    intro p
    constructor
    · intro hp
      obtain ⟨x, hx, y, hy, rfl, hP⟩ := hRows p hp
      exact (hPair x hx y hy).mp hP
    · intro hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (hSub p hp)
      exact hTotal x hx y hy ((hPair x hx y hy).mpr hp)
  · rintro rfl
    refine ⟨?_, fun x hx y hy hP ↦ (hPair x hx y hy).mp hP⟩
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (hSub p hp)
    exact ⟨x, hx, y, hy, rfl, (hPair x hx y hy).mpr hp⟩

private theorem defOrder_hullClauses_iff (T R D A : V)
    (hD : D = transitiveDefinablePowerSet A) :
    ((∀ p ∈ T, ∃ x ∈ D, ∃ y ∈ D, p = ⟨x, y⟩ₖ ∧
      ⟨x, y⟩ₖ ∈ godelOrderingHullOrder (godelOrderingSeedOrder R A) (A ∪ {A})) ∧
      ∀ x ∈ D, ∀ y ∈ D,
        ⟨x, y⟩ₖ ∈ godelOrderingHullOrder (godelOrderingSeedOrder R A) (A ∪ {A}) →
          ⟨x, y⟩ₖ ∈ T) ↔ T = godelDefinablePowerSetOrder R A := by
  apply defOrder_pairClauses_iff
  · intro p hp
    exact hD.symm ▸ (mem_inter_iff.mp hp).2
  · intro x hx y hy
    change _ ↔ ⟨x, y⟩ₖ ∈ godelOrderingHullOrder (godelOrderingSeedOrder R A) (A ∪ {A}) ∩
      (transitiveDefinablePowerSet A ×ˢ transitiveDefinablePowerSet A)
    rw [mem_inter_iff, kpair_mem_iff]
    exact ⟨fun h ↦ ⟨h, hD ▸ hx, hD ▸ hy⟩, And.left⟩

private theorem defOrder_hullBody (e : Fin 6 → V) (x y : V) :
    Semiformula.Eval (M := V) (x :> y :> e) Empty.elim
      (localGodelOrderingHullComparisonFormula.subst ![#0, #1, #2, #3]) ↔
        ⟨x, y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1) := by
  rw [Semiformula.eval_substs]
  have hEnv : Semiterm.val (x :> y :> e) Empty.elim ∘
      (![#0, #1, #2, #3] : Fin 4 → Semiterm ℒₛₑₜ Empty 8) = ![x, y, e 0, e 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hEnv]
  exact eval_localGodelOrderingHullComparisonFormula _

private theorem defOrder_body_eval (e : Fin 6 → V) :
    V ⊧/e localConstructibleDefOrderBodyFormula ↔
      e 1 = insert (e 5) (e 5) ∧ e 0 = godelOrderingSeedOrder (e 3) (e 5) ∧
        e 4 = transitiveDefinablePowerSet (e 5) ∧
        ((∀ p ∈ e 2, ∃ x ∈ e 4, ∃ y ∈ e 4, p = ⟨x, y⟩ₖ ∧
          ⟨x, y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1)) ∧
          ∀ x ∈ e 4, ∀ y ∈ e 4,
            ⟨x, y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1) → ⟨x, y⟩ₖ ∈ e 2) := by
  have hSeed : V ⊧/e (godelOrderingSeedOrderFormula.subst ![#0, #3, #5]) ↔
      e 0 = godelOrderingSeedOrder (e 3) (e 5) := by
    rw [Semiformula.eval_substs]
    exact eval_godelOrderingSeedOrderFormula _ Empty.elim
  have hDef : V ⊧/e (localTotalDefinablePowerSetFormula.subst ![#4, #5]) ↔
      e 4 = transitiveDefinablePowerSet (e 5) := by
    rw [Semiformula.eval_substs]
    exact eval_localTotalDefinablePowerSetFormula _ Empty.elim
  have hRelation : V ⊧/e (boundedBinaryRelationGraph #2 #4
      (localGodelOrderingHullComparisonFormula.subst ![#0, #1, #2, #3])) ↔
      ((∀ p ∈ e 2, ∃ x ∈ e 4, ∃ y ∈ e 4, p = ⟨x, y⟩ₖ ∧
        ⟨x, y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1)) ∧
        ∀ x ∈ e 4, ∀ y ∈ e 4,
          ⟨x, y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1) → ⟨x, y⟩ₖ ∈ e 2) := by
    rw [eval_boundedBinaryRelationGraph]
    constructor
    · rintro ⟨hRows, hTotal⟩
      refine ⟨?_, fun x hx y hy h ↦ hTotal x hx y hy ((defOrder_hullBody e x y).mpr h)⟩
      intro p hp
      obtain ⟨x, hx, y, hy, hpEq, h⟩ := hRows p hp
      exact ⟨x, hx, y, hy, hpEq, (defOrder_hullBody e x y).mp h⟩
    · rintro ⟨hRows, hTotal⟩
      refine ⟨?_, fun x hx y hy h ↦ hTotal x hx y hy ((defOrder_hullBody e x y).mp h)⟩
      intro p hp
      obtain ⟨x, hx, y, hy, hpEq, h⟩ := hRows p hp
      exact ⟨x, hx, y, hy, hpEq, (defOrder_hullBody e x y).mpr h⟩
  simp only [localConstructibleDefOrderBodyFormula, LogicalConnective.HomClass.map_and,
    eval_boundedInsertGraph_iff, Semiterm.val_bvar, hSeed, hDef, hRelation,
    LogicalConnective.Prop.and_eq]

/-- Ambient exactness is total on the raw old inputs, including
nontransitive carriers through the existing typed Def convention. -/
theorem eval_localConstructibleDefOrderFormula (e : Fin 4 → V) :
    V ⊧/e localConstructibleDefOrderFormula ↔
      e 2 = transitiveDefinablePowerSet (e 3) ∧
        e 0 = godelDefinablePowerSetOrder (e 1) (e 3) := by
  simp only [localConstructibleDefOrderFormula, Semiformula.eval_ex]
  constructor
  · rintro ⟨B, Q, h⟩
    obtain ⟨hB, hQ, hD, hRows⟩ := (defOrder_body_eval (Q :> B :> e)).mp h
    change B = insert (e 3) (e 3) at hB
    change Q = godelOrderingSeedOrder (e 1) (e 3) at hQ
    change e 2 = transitiveDefinablePowerSet (e 3) at hD
    rw [hB, defOrder_insert_self, hQ] at hRows
    exact ⟨hD, (defOrder_hullClauses_iff (e 0) (e 1) (e 2) (e 3) hD).mp hRows⟩
  · rintro ⟨hD, hT⟩
    refine ⟨insert (e 3) (e 3), godelOrderingSeedOrder (e 1) (e 3), ?_⟩
    apply (defOrder_body_eval _).mpr
    refine ⟨rfl, rfl, hD, ?_⟩
    rw [defOrder_insert_self]
    exact (defOrder_hullClauses_iff (e 0) (e 1) (e 2) (e 3) hD).mpr hT

private def defOrderSeedMatrix : Semisentence ℒₛₑₜ 6 :=
  boundedNumeralGraph 0 #2 ⋏
    (boundedSingletonGraph #1 #5 ⋏ boundedOrderedUnionGraph #3 #4 #5 #2 #1 #0)

private theorem defOrderSeedMatrix_bounded : IsMembershipBounded defOrderSeedMatrix :=
  .and (boundedNumeralGraph_membershipBounded _ _)
    (.and (boundedSingletonGraph_membershipBounded _ _)
      (boundedOrderedUnionGraph_membershipBounded _ _ _ _ _ _))

/-- The old fixed seed-order graph is locally exact using only its
three primitive witnesses. No setwise hull or local ZF is needed. -/
theorem evalInSet_godelOrderingSeedOrderFormula_of_closure {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 3 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim godelOrderingSeedOrderFormula ↔
      e 0 = godelOrderingSeedOrder (e 1) (e 2) := by
  have hAbs (a : Fin 6 → V) (ha : ∀ i, a i ∈ M) :
      evalInSet M a Empty.elim defOrderSeedMatrix ↔ V ⊧/a defOrderSeedMatrix :=
    defOrderSeedMatrix_bounded.evalInSet_iff
      (fun A hA b hb ↦ hTrans.transitive A hA b hb) a Empty.elim ha (fun i ↦ nomatch i)
  constructor
  · intro h
    change evalInSet M e Empty.elim (∃¹ (∃¹ (∃¹ defOrderSeedMatrix))) at h
    simp only [evalInSet_exs_iff] at h
    obtain ⟨z, hz, s, hs, B, hB, hAccept⟩ := h
    have ha : ∀ i, (B :> s :> z :> e) i ∈ M :=
      Fin.cases hB (Fin.cases hs (Fin.cases hz he))
    have hGlobal : V ⊧/e godelOrderingSeedOrderFormula := by
      change V ⊧/e (∃¹ (∃¹ (∃¹ defOrderSeedMatrix)))
      simp only [Semiformula.eval_ex]
      exact ⟨z, s, B, (hAbs _ ha).mp hAccept⟩
    exact (eval_godelOrderingSeedOrderFormula e Empty.elim).mp hGlobal
  · intro hEq
    have hz : (0 : V) ∈ M := by simpa only [zero_def] using hEmpty
    have hs := hM.singleton (he 2)
    have hB := hM.binaryUnion (he 2) hs
    change evalInSet M e Empty.elim (∃¹ (∃¹ (∃¹ defOrderSeedMatrix)))
    simp only [evalInSet_exs_iff]
    refine ⟨0, hz, {e 2}, hs, e 2 ∪ {e 2}, hB, ?_⟩
    apply (hAbs _ (Fin.cases hB (Fin.cases hs (Fin.cases hz he)))).mpr
    simp only [defOrderSeedMatrix, LogicalConnective.HomClass.map_and,
      eval_boundedNumeralGraph_iff, eval_boundedSingletonGraph_iff,
      eval_boundedOrderedUnionGraph, Semiterm.val_bvar]
    exact ⟨rfl, rfl, rfl, hEq⟩

private theorem defOrder_body_local {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 6 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleDefOrderBodyFormula ↔
      e 1 = insert (e 5) (e 5) ∧ e 0 = godelOrderingSeedOrder (e 3) (e 5) ∧
        e 4 = transitiveDefinablePowerSet (e 5) ∧
        ((∀ p ∈ e 2, ∃ x ∈ e 4, ∃ y ∈ e 4, p = ⟨x, y⟩ₖ ∧
          ⟨x, y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1)) ∧
          ∀ x ∈ e 4, ∀ y ∈ e 4,
            ⟨x, y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1) → ⟨x, y⟩ₖ ∈ e 2) := by
  have hSeed : evalInSet M e Empty.elim
      (godelOrderingSeedOrderFormula.subst ![#0, #3, #5]) ↔
      e 0 = godelOrderingSeedOrder (e 3) (e 5) := by
    rw [evalInSet_closed_subst M _ _ e he]
    exact evalInSet_godelOrderingSeedOrderFormula_of_closure hTrans hM hEmpty _
      (fun i ↦ closedSetTerm_mem_of_assignment e he
        ((![#0, #3, #5] : Fin 3 → Semiterm ℒₛₑₜ Empty 6) i))
  have hDef : evalInSet M e Empty.elim
      (localTotalDefinablePowerSetFormula.subst ![#4, #5]) ↔
      e 4 = transitiveDefinablePowerSet (e 5) := by
    rw [evalInSet_closed_subst M _ _ e he]
    exact evalInSet_localTotalDefinablePowerSetFormula hTrans hM hEmpty _
      (fun i ↦ closedSetTerm_mem_of_assignment e he
        ((![#4, #5] : Fin 2 → Semiterm ℒₛₑₜ Empty 6) i))
  have hInsert : evalInSet M e Empty.elim (boundedInsertGraph #1 #5 #5) ↔
      e 1 = insert (e 5) (e 5) :=
    ((boundedInsertGraph_membershipBounded _ _ _).evalInSet_iff
      (fun A hA b hb ↦ hTrans.transitive A hA b hb) e Empty.elim he
      (fun i ↦ nomatch i)).trans (eval_boundedInsertGraph_iff _ _ _ e Empty.elim)
  have hRow (x : V) (hx : x ∈ e 4) (y : V) (hy : y ∈ e 4) :
      evalInSet M (x :> y :> e) Empty.elim
        (localGodelOrderingHullComparisonFormula.subst ![#0, #1, #2, #3]) ↔
          ⟨x, y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1) := by
    have hxy : ∀ i, (x :> y :> e) i ∈ M :=
      Fin.cases (hTrans.transitive _ (he 4) x hx)
        (Fin.cases (hTrans.transitive _ (he 4) y hy) he)
    rw [evalInSet_closed_subst M _ _ _ hxy]
    exact evalInSet_localGodelOrderingHullComparisonFormula hTrans hM hEmpty hNext _
      (fun i ↦ closedSetTerm_mem_of_assignment (x :> y :> e) hxy
        ((![#0, #1, #2, #3] : Fin 4 → Semiterm ℒₛₑₜ Empty 8) i))
  have hRelation : evalInSet M e Empty.elim
      (boundedBinaryRelationGraph #2 #4
        (localGodelOrderingHullComparisonFormula.subst ![#0, #1, #2, #3])) ↔
        ((∀ p ∈ e 2, ∃ x ∈ e 4, ∃ y ∈ e 4, p = ⟨x, y⟩ₖ ∧
          ⟨x, y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1)) ∧
          ∀ x ∈ e 4, ∀ y ∈ e 4,
            ⟨x, y⟩ₖ ∈ godelOrderingHullOrder (e 0) (e 1) → ⟨x, y⟩ₖ ∈ e 2) := by
    rw [evalInSet_boundedBinaryRelationGraph hTrans #2 #4 _ e he]
    constructor
    · rintro ⟨hRows, hTotal⟩
      refine ⟨?_, fun x hx y hy h ↦ hTotal x hx y hy ((hRow x hx y hy).mpr h)⟩
      intro p hp
      obtain ⟨x, hx, y, hy, hpEq, h⟩ := hRows p hp
      exact ⟨x, hx, y, hy, hpEq, (hRow x hx y hy).mp h⟩
    · rintro ⟨hRows, hTotal⟩
      refine ⟨?_, fun x hx y hy h ↦ hTotal x hx y hy ((hRow x hx y hy).mp h)⟩
      intro p hp
      obtain ⟨x, hx, y, hy, hpEq, h⟩ := hRows p hp
      exact ⟨x, hx, y, hy, hpEq, (hRow x hx y hy).mpr h⟩
  rw [localConstructibleDefOrderBodyFormula, evalInSet_and_iff, hInsert,
    evalInSet_and_iff, hSeed, evalInSet_and_iff, hDef, hRelation]

/-- Exact local semantics with all four candidates explicitly named.
This is a graph equivalence, not the assertion that every Def carrier
or every ordered hull belongs to M. -/
theorem evalInSet_localConstructibleDefOrderFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleDefOrderFormula ↔
      e 2 = transitiveDefinablePowerSet (e 3) ∧
        e 0 = godelDefinablePowerSetOrder (e 1) (e 3) := by
  simp only [localConstructibleDefOrderFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨B, hBMem, Q, hQMem, h⟩
    have hEnv : ∀ i, (Q :> B :> e) i ∈ M := Fin.cases hQMem (Fin.cases hBMem he)
    obtain ⟨hB, hQ, hD, hRows⟩ :=
      (defOrder_body_local hTrans hM hEmpty hNext (Q :> B :> e) hEnv).mp h
    change B = insert (e 3) (e 3) at hB
    change Q = godelOrderingSeedOrder (e 1) (e 3) at hQ
    change e 2 = transitiveDefinablePowerSet (e 3) at hD
    rw [hB, defOrder_insert_self, hQ] at hRows
    exact ⟨hD, (defOrder_hullClauses_iff (e 0) (e 1) (e 2) (e 3) hD).mp hRows⟩
  · rintro ⟨hD, hT⟩
    have hBMem := hM.insert (he 3) (he 3)
    have hQMem : godelOrderingSeedOrder (e 1) (e 3) ∈ M :=
      hM.localOrderedUnion (he 1) (he 3) hEmpty (hM.singleton (he 3))
    refine ⟨insert (e 3) (e 3), hBMem, godelOrderingSeedOrder (e 1) (e 3), hQMem, ?_⟩
    have hEnv : ∀ i, (godelOrderingSeedOrder (e 1) (e 3) :>
        insert (e 3) (e 3) :> e) i ∈ M := Fin.cases hQMem (Fin.cases hBMem he)
    apply (defOrder_body_local hTrans hM hEmpty hNext _ hEnv).mpr
    refine ⟨rfl, rfl, hD, ?_⟩
    rw [defOrder_insert_self]
    exact (defOrder_hullClauses_iff (e 0) (e 1) (e 2) (e 3) hD).mpr hT

/-- Every limit L stage has the needed actual setwise closure. The
candidate new carrier is still a named member, not a totality premise. -/
theorem evalInSet_localConstructibleDefOrderFormula_constructibleHierarchy_limit {δ : V}
    (hδ : IsLimitOrdinal δ) (e : Fin 4 → V)
    (he : ∀ i, e i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localConstructibleDefOrderFormula ↔
      e 2 = transitiveDefinablePowerSet (e 3) ∧
        e 0 = godelDefinablePowerSetOrder (e 1) (e 3) :=
  evalInSet_localConstructibleDefOrderFormula (constructibleHierarchy_isTransitive hδ.1)
    (constructibleHierarchy_limit_godelClosed hδ)
    (mem_constructibleHierarchy_limit_of_hf hδ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy)
    (fun _ hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) e he

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleDefOrderMembership -/

namespace FFL.FirstOrder.SetTheory
section

/-- Membership in typed Def, checked one generated subset at a time.
The entire Def carrier is not a parameter or a witness. -/
def localTypedDefMemberFormula : Semisentence ℒₛₑₜ 2 :=
  boundedDefCarrier #1 ⋏
    (membershipBall #0 (.rel Language.Set.Rel.mem ![#0, #2]) ⋏
      internalGodelGenerationFormula)

/-- A pair in an ordered Def carrier. Arguments are the row, old carrier,
seed carrier and seed order. Only the two coordinates and individual
native computations are existential witnesses. -/
def localDefOrderMemberFormula : Semisentence ℒₛₑₜ 4 :=
  ∃¹ (∃¹ (boundedKPairGraph #2 #1 #0 ⋏
    (localTypedDefMemberFormula.subst ![#1, #3] ⋏
      (localTypedDefMemberFormula.subst ![#0, #3] ⋏
        localGodelOrderingHullComparisonFormula.subst ![#1, #0, #5, #4]))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem typedDefMember_iff (x A : V) :
    x ∈ transitiveDefinablePowerSet A ↔
      IsTransitive A ∧ x ⊆ A ∧ IsInternalGodelGenerated A x := by
  by_cases hA : IsTransitive A
  · rw [transitiveDefinablePowerSet_of_transitive hA]
    exact (mem_definablePowerSet_iff_internallyGodelGenerated hA).trans
      ⟨fun h ↦ ⟨hA, h⟩, And.right⟩
  · rw [transitiveDefinablePowerSet_of_not_transitive hA]
    simp only [not_mem_empty, false_iff, not_and]
    exact fun h ↦ (hA h).elim

theorem eval_localTypedDefMemberFormula (w : Fin 2 → V) :
    V ⊧/w localTypedDefMemberFormula ↔ w 0 ∈ transitiveDefinablePowerSet (w 1) := by
  rw [typedDefMember_iff]
  simp only [localTypedDefMemberFormula, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_boundedDefCarrier, eval_membershipBall,
    Semiformula.eval_rel₂, Semiterm.val_bvar, eval_internalGodelGenerationFormula]
  rfl

theorem evalInSet_localTypedDefMemberFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (w : Fin 2 → V) (hw : ∀ i, w i ∈ M) :
    evalInSet M w Empty.elim localTypedDefMemberFormula ↔
      w 0 ∈ transitiveDefinablePowerSet (w 1) := by
  have hGuard : evalInSet M w Empty.elim (boundedDefCarrier #1) ↔ IsTransitive (w 1) :=
    ((boundedDefCarrier_membershipBounded _).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) w Empty.elim hw
      (fun i ↦ nomatch i)).trans (eval_boundedDefCarrier #1 w Empty.elim)
  have hSub : evalInSet M w Empty.elim
      (membershipBall #0 (.rel Language.Set.Rel.mem ![#0, #2])) ↔ w 0 ⊆ w 1 :=
    ((IsMembershipBounded.ball #0 (.rel _ _)).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) w Empty.elim hw
      (fun i ↦ nomatch i)).trans (by
        simp only [eval_membershipBall, Semiformula.eval_rel₂, Semiterm.val_bvar]
        rfl)
  rw [localTypedDefMemberFormula, evalInSet_and_iff, hGuard,
    evalInSet_and_iff, hSub, evalInSet_internalGodelGenerationFormula hTrans hM hEmpty w hw,
    typedDefMember_iff]

/-- Every individual typed Def element belongs to a transitive
operation-closed carrier containing A, even if typed Def(A) does not. -/
theorem transitiveDefinablePowerSet_subset_of_godelClosed {M A : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hA : A ∈ M) : transitiveDefinablePowerSet A ⊆ M := by
  intro x hx
  have hGen := ((typedDefMember_iff x A).mp hx).2.2
  exact hGen.mem_of_godelClosed hM hA (fun y hy ↦ hTrans.transitive A hA y hy)

/-- A bound on the actual pair rows, not membership of the entire new
order. Primitive pairing suffices once its coordinates are generated. -/
theorem godelDefinablePowerSetOrder_subset_of_godelClosed {M R A : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hA : A ∈ M) : godelDefinablePowerSetOrder R A ⊆ M := by
  intro p hp
  have hBound := (mem_inter_iff.mp hp).2
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hBound
  exact hM.kpair (transitiveDefinablePowerSet_subset_of_godelClosed hTrans hM hA x hx)
    (transitiveDefinablePowerSet_subset_of_godelClosed hTrans hM hA y hy)

private theorem defOrderMember_body_eval (e : Fin 6 → V) :
    V ⊧/e (boundedKPairGraph #2 #1 #0 ⋏
      (localTypedDefMemberFormula.subst ![#1, #3] ⋏
        (localTypedDefMemberFormula.subst ![#0, #3] ⋏
          localGodelOrderingHullComparisonFormula.subst ![#1, #0, #5, #4]))) ↔
      e 2 = ⟨e 1, e 0⟩ₖ ∧ e 1 ∈ transitiveDefinablePowerSet (e 3) ∧
        e 0 ∈ transitiveDefinablePowerSet (e 3) ∧
          ⟨e 1, e 0⟩ₖ ∈ godelOrderingHullOrder (e 5) (e 4) := by
  have hx : V ⊧/e (localTypedDefMemberFormula.subst ![#1, #3]) ↔
      e 1 ∈ transitiveDefinablePowerSet (e 3) := by
    rw [Semiformula.eval_substs]
    exact eval_localTypedDefMemberFormula _
  have hy : V ⊧/e (localTypedDefMemberFormula.subst ![#0, #3]) ↔
      e 0 ∈ transitiveDefinablePowerSet (e 3) := by
    rw [Semiformula.eval_substs]
    exact eval_localTypedDefMemberFormula _
  have hHull : V ⊧/e
      (localGodelOrderingHullComparisonFormula.subst ![#1, #0, #5, #4]) ↔
      ⟨e 1, e 0⟩ₖ ∈ godelOrderingHullOrder (e 5) (e 4) := by
    rw [Semiformula.eval_substs]
    exact eval_localGodelOrderingHullComparisonFormula _
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedKPairGraph_iff, Semiterm.val_bvar, hx, hy, hHull]

theorem eval_localDefOrderMemberFormula (w : Fin 4 → V) :
    V ⊧/w localDefOrderMemberFormula ↔
      w 0 ∈ godelOrderingHullOrder (w 3) (w 2) ∩
        (transitiveDefinablePowerSet (w 1) ×ˢ transitiveDefinablePowerSet (w 1)) := by
  simp only [localDefOrderMemberFormula, Semiformula.eval_ex]
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨hp, hx, hy, hHull⟩ := (defOrderMember_body_eval (y :> x :> w)).mp h
    change w 0 = ⟨x, y⟩ₖ at hp
    rw [hp]
    exact mem_inter_iff.mpr ⟨hHull, kpair_mem_iff.mpr ⟨hx, hy⟩⟩
  · intro hp
    obtain ⟨hHull, hPair⟩ := mem_inter_iff.mp hp
    obtain ⟨x, hx, y, hy, hpEq⟩ := mem_prod_iff.mp hPair
    refine ⟨x, y, ?_⟩
    exact (defOrderMember_body_eval (y :> x :> w)).mpr ⟨hpEq, hx, hy, hpEq ▸ hHull⟩

private theorem defOrderMember_body_local {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 6 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (boundedKPairGraph #2 #1 #0 ⋏
      (localTypedDefMemberFormula.subst ![#1, #3] ⋏
        (localTypedDefMemberFormula.subst ![#0, #3] ⋏
          localGodelOrderingHullComparisonFormula.subst ![#1, #0, #5, #4]))) ↔
      e 2 = ⟨e 1, e 0⟩ₖ ∧ e 1 ∈ transitiveDefinablePowerSet (e 3) ∧
        e 0 ∈ transitiveDefinablePowerSet (e 3) ∧
          ⟨e 1, e 0⟩ₖ ∈ godelOrderingHullOrder (e 5) (e 4) := by
  have hPair : evalInSet M e Empty.elim (boundedKPairGraph #2 #1 #0) ↔
      e 2 = ⟨e 1, e 0⟩ₖ :=
    ((boundedKPairGraph_membershipBounded _ _ _).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) e Empty.elim he
      (fun i ↦ nomatch i)).trans (eval_boundedKPairGraph_iff _ _ _ e Empty.elim)
  have hx : evalInSet M e Empty.elim (localTypedDefMemberFormula.subst ![#1, #3]) ↔
      e 1 ∈ transitiveDefinablePowerSet (e 3) := by
    rw [evalInSet_closed_subst M _ _ e he]
    exact evalInSet_localTypedDefMemberFormula hTrans hM hEmpty _
      (fun i ↦ closedSetTerm_mem_of_assignment e he
        ((![#1, #3] : Fin 2 → Semiterm ℒₛₑₜ Empty 6) i))
  have hy : evalInSet M e Empty.elim (localTypedDefMemberFormula.subst ![#0, #3]) ↔
      e 0 ∈ transitiveDefinablePowerSet (e 3) := by
    rw [evalInSet_closed_subst M _ _ e he]
    exact evalInSet_localTypedDefMemberFormula hTrans hM hEmpty _
      (fun i ↦ closedSetTerm_mem_of_assignment e he
        ((![#0, #3] : Fin 2 → Semiterm ℒₛₑₜ Empty 6) i))
  have hHull : evalInSet M e Empty.elim
      (localGodelOrderingHullComparisonFormula.subst ![#1, #0, #5, #4]) ↔
      ⟨e 1, e 0⟩ₖ ∈ godelOrderingHullOrder (e 5) (e 4) := by
    rw [evalInSet_closed_subst M _ _ e he]
    exact evalInSet_localGodelOrderingHullComparisonFormula hTrans hM hEmpty hNext _
      (fun i ↦ closedSetTerm_mem_of_assignment e he
        ((![#1, #0, #5, #4] : Fin 4 → Semiterm ℒₛₑₜ Empty 6) i))
  rw [evalInSet_and_iff, hPair, evalInSet_and_iff, hx, evalInSet_and_iff, hy, hHull]

/-- Exact local element recognition, without assuming that the whole
new Def carrier or the whole new order belongs to M. -/
theorem evalInSet_localDefOrderMemberFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (w : Fin 4 → V) (hw : ∀ i, w i ∈ M) :
    evalInSet M w Empty.elim localDefOrderMemberFormula ↔
      w 0 ∈ godelOrderingHullOrder (w 3) (w 2) ∩
        (transitiveDefinablePowerSet (w 1) ×ˢ transitiveDefinablePowerSet (w 1)) := by
  simp only [localDefOrderMemberFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨x, hxM, y, hyM, h⟩
    obtain ⟨hp, hx, hy, hHull⟩ :=
      (defOrderMember_body_local hTrans hM hEmpty hNext _
        (Fin.cases hyM (Fin.cases hxM hw))).mp h
    change w 0 = ⟨x, y⟩ₖ at hp
    rw [hp]
    exact mem_inter_iff.mpr ⟨hHull, kpair_mem_iff.mpr ⟨hx, hy⟩⟩
  · intro hp
    obtain ⟨hHull, hPair⟩ := mem_inter_iff.mp hp
    obtain ⟨x, hx, y, hy, hpEq⟩ := mem_prod_iff.mp hPair
    have hxM := transitiveDefinablePowerSet_subset_of_godelClosed hTrans hM (hw 1) x hx
    have hyM := transitiveDefinablePowerSet_subset_of_godelClosed hTrans hM (hw 1) y hy
    refine ⟨x, hxM, y, hyM, ?_⟩
    exact (defOrderMember_body_local hTrans hM hEmpty hNext _
      (Fin.cases hyM (Fin.cases hxM hw))).mpr ⟨hpEq, hx, hy, hpEq ▸ hHull⟩

/-- Actual new-order membership by Def admission. Neither the whole
typed Def carrier nor the new order is presumed to be a member of M. -/
theorem godelDefinablePowerSetOrder_mem_definablePowerSet_of_closure {M R A : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (hR : R ∈ M) (hA : A ∈ M) :
    godelDefinablePowerSetOrder R A ∈ definablePowerSet M := by
  have hSeedCarrier := hM.binaryUnion hA (hM.singleton hA)
  have hSeedOrder : godelOrderingSeedOrder R A ∈ M :=
    hM.localOrderedUnion hR hA hEmpty (hM.singleton hA)
  apply mem_definablePowerSet_of_evalInSet (A := M)
    (B := godelDefinablePowerSetOrder R A) (n := 3) localDefOrderMemberFormula
    ![A, A ∪ {A}, godelOrderingSeedOrder R A]
    (Fin.cases hA (Fin.cases hSeedCarrier (Fin.cases hSeedOrder (fun i ↦ Fin.elim0 i))))
    (godelDefinablePowerSetOrder_subset_of_godelClosed (R := R) hTrans hM hA)
  intro p hp
  have hEval := evalInSet_localDefOrderMemberFormula hTrans hM hEmpty hNext
    (p :> ![A, A ∪ {A}, godelOrderingSeedOrder R A])
    (Fin.cases hp (Fin.cases hA (Fin.cases hSeedCarrier
      (Fin.cases hSeedOrder (fun i ↦ Fin.elim0 i)))))
  exact hEval.symm

/-- One successor above any limit L stage contains the actual next Def
order on its named old inputs, with no extra new-carrier parameter. -/
theorem godelDefinablePowerSetOrder_mem_constructibleHierarchy_succ_limit {δ R A : V}
    (hδ : IsLimitOrdinal δ) (hR : R ∈ constructibleHierarchy δ)
    (hA : A ∈ constructibleHierarchy δ) :
    godelDefinablePowerSetOrder R A ∈ constructibleHierarchy (succ δ) := by
  rw [constructibleHierarchy_succ hδ.1]
  exact godelDefinablePowerSetOrder_mem_definablePowerSet_of_closure
    (constructibleHierarchy_isTransitive hδ.1) (constructibleHierarchy_limit_godelClosed hδ)
    (mem_constructibleHierarchy_limit_of_hf hδ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy)
    (fun _ hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) hR hA

/-- A successor of the unchanged canonical order is admitted once its
old carrier and actual old order have been obtained in a limit stage. -/
theorem constructibleWellOrder_succ_mem_constructibleHierarchy_succ_limit {α δ : V}
    (hα : IsOrdinal α) (hδ : IsLimitOrdinal δ)
    (hR : constructibleWellOrder α ∈ constructibleHierarchy δ)
    (hA : constructibleHierarchy α ∈ constructibleHierarchy δ) :
    constructibleWellOrder (succ α) ∈ constructibleHierarchy (succ δ) := by
  rw [constructibleWellOrder_succ hα]
  exact godelDefinablePowerSetOrder_mem_constructibleHierarchy_succ_limit hδ hR hA

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleLocalOrder -/

namespace FFL.FirstOrder.SetTheory
section
universe v

/-- Five individually named successor witnesses followed by
(candidate-order, final-carrier, ordinal, carrier-history, stage).
The history contains carriers only, never earlier order relations. -/
def localConstructibleOrderRowBodyFormula : Semisentence ℒₛₑₜ 10 :=
  boundedInsertGraph #4 #9 #9 ⋏
    (boundedValueGraph #3 #8 #9 ⋏
      (((.rel Language.Set.Rel.eq ![#4, #7] ⋏ .rel Language.Set.Rel.eq ![#2, #6]) ⋎
        (.rel Language.Set.Rel.mem ![#4, #7] ⋏ boundedValueGraph #2 #8 #4)) ⋏
        (boundedRelationRestrictionGraph #1 #5 #3 ⋏
          (boundedRelationRestrictionGraph #0 #5 #2 ⋏
            localConstructibleDefOrderFormula.subst ![#0, #1, #2, #3]))))

/-- A sparse successor equation: only the two restrictions of the one
named candidate are supplied as order witnesses. -/
def localConstructibleOrderRowFormula : Semisentence ℒₛₑₜ 5 :=
  ∃¹ (∃¹ (∃¹ (∃¹ (∃¹ localConstructibleOrderRowBodyFormula))))

/-- The supplied carrier-only history is checked by the existing native
recursion checker. The self-restriction equation is exactly support. -/
def localConstructibleOrderBodyFormula : Semisentence ℒₛₑₜ 4 :=
  (levyRecursionHistoryFormula localConstructibleStepFormula).subst ![#0, #3] ⋏
    (boundedRelationRestrictionGraph #1 #1 #2 ⋏
      membershipBall #3 (localConstructibleOrderRowFormula.subst ![#2, #3, #4, #1, #0]))

/-- Named-candidate canonical order recognition, with argument order
(R, A, alpha). Naming A explicitly does not assert that an unnamed stage
carrier or an earlier order-history is locally available. -/
def localConstructibleOrderFormula : Semisentence ℒₛₑₜ 3 :=
  localConstructibleHierarchyFormula.subst ![#1, #2] ⋏
    (∃¹ localConstructibleOrderBodyFormula)

/-- The binary graph merely names the missing stage carrier. Local
completeness consequently requires that carrier to be available. -/
def localConstructibleWellOrderFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ (localConstructibleOrderFormula.subst ![#1, #0, #2])

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem orderSubst_eval {m n : ℕ} (φ : Semisentence ℒₛₑₜ m)
    (σ : Fin m → Semiterm ℒₛₑₜ Empty n) (e : Fin n → V) (v : Fin m → V)
    (hv : ∀ i, (σ i).val e Empty.elim = v i) :
    V ⊧/e (φ.subst σ) ↔ V ⊧/v φ := by
  rw [Semiformula.eval_substs]
  have hEnv : Semiterm.val e Empty.elim ∘ σ = v := funext hv
  rw [hEnv]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem orderSubst_local {M : V} {m n : ℕ} (φ : Semisentence ℒₛₑₜ m)
    (σ : Fin m → Semiterm ℒₛₑₜ Empty n) (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (v : Fin m → V) (hv : ∀ i, (σ i).val e Empty.elim = v i) :
    evalInSet M e Empty.elim (φ.subst σ) ↔ evalInSet M v Empty.elim φ := by
  rw [evalInSet_closed_subst M φ σ e he]
  have hEnv : (fun i ↦ (σ i).val e Empty.elim) = v := funext hv
  rw [hEnv]

private def orderRowCondition (e : Fin 10 → V) : Prop :=
  e 4 = succ (e 9) ∧ e 3 = value (e 8) (e 9) ∧
    ((e 4 = e 7 ∧ e 2 = e 6) ∨ (e 4 ∈ e 7 ∧ e 2 = value (e 8) (e 4))) ∧
      e 1 = e 5 ∩ (e 3 ×ˢ e 3) ∧ e 0 = e 5 ∩ (e 2 ×ˢ e 2) ∧
        e 2 = transitiveDefinablePowerSet (e 3) ∧
          e 0 = godelDefinablePowerSetOrder (e 1) (e 3)

private theorem orderRowBody_eval (e : Fin 10 → V) :
    V ⊧/e localConstructibleOrderRowBodyFormula ↔ orderRowCondition e := by
  have hDef : V ⊧/e (localConstructibleDefOrderFormula.subst ![#0, #1, #2, #3]) ↔
      e 2 = transitiveDefinablePowerSet (e 3) ∧
        e 0 = godelDefinablePowerSetOrder (e 1) (e 3) := by
    rw [orderSubst_eval _ _ e ![e 0, e 1, e 2, e 3] (by intro i; fin_cases i <;> rfl)]
    exact eval_localConstructibleDefOrderFormula ![e 0, e 1, e 2, e 3]
  simp only [localConstructibleOrderRowBodyFormula,
    LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or,
    LogicalConnective.Prop.and_eq, LogicalConnective.Prop.or_eq]
  rw [eval_boundedInsertGraph_iff, eval_boundedValueGraph_iff,
    eval_boundedValueGraph_iff, eval_boundedRelationRestrictionGraph,
    eval_boundedRelationRestrictionGraph, hDef]
  rfl

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem orderLocalBounded {M : V} (hM : IsTransitive M) {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ)
    (e : Fin n → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim φ ↔ V ⊧/e φ :=
  hφ.evalInSet_iff (fun a ha b hb ↦ hM.transitive a ha b hb)
    e Empty.elim he (fun i ↦ nomatch i)

private theorem orderRowBody_local {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 10 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleOrderRowBodyFormula ↔ orderRowCondition e := by
  have hDef : evalInSet M e Empty.elim
      (localConstructibleDefOrderFormula.subst ![#0, #1, #2, #3]) ↔
      e 2 = transitiveDefinablePowerSet (e 3) ∧
        e 0 = godelDefinablePowerSetOrder (e 1) (e 3) := by
    rw [orderSubst_local _ _ e he ![e 0, e 1, e 2, e 3] (by intro i; fin_cases i <;> rfl)]
    exact evalInSet_localConstructibleDefOrderFormula hTrans hM hEmpty hNext
      ![e 0, e 1, e 2, e 3] (by intro i; fin_cases i <;> exact he _)
  simp only [localConstructibleOrderRowBodyFormula, evalInSet_and_iff, evalInSet_or_iff]
  rw [hDef]
  have hIns := (orderLocalBounded hTrans (boundedInsertGraph_membershipBounded #4 #9 #9) e he).trans
    (eval_boundedInsertGraph_iff #4 #9 #9 e Empty.elim)
  have hVal := (orderLocalBounded hTrans (boundedValueGraph_membershipBounded #3 #8 #9) e he).trans
    (eval_boundedValueGraph_iff #3 #8 #9 e Empty.elim)
  have hVal' := (orderLocalBounded hTrans (boundedValueGraph_membershipBounded #2 #8 #4) e he).trans
    (eval_boundedValueGraph_iff #2 #8 #4 e Empty.elim)
  have hRes := (orderLocalBounded hTrans (boundedRelationRestrictionGraph_membershipBounded #1 #5
    #3) e he).trans
    (eval_boundedRelationRestrictionGraph #1 #5 #3 e Empty.elim)
  have hRes' := (orderLocalBounded hTrans (boundedRelationRestrictionGraph_membershipBounded #0
    #5 #2) e he).trans
    (eval_boundedRelationRestrictionGraph #0 #5 #2 e Empty.elim)
  have hEq1 : evalInSet M e Empty.elim (.rel Language.Set.Rel.eq ![#4, #7]) ↔ e 4 = e 7 :=
    orderLocalBounded hTrans (IsMembershipBounded.rel Language.Set.Rel.eq ![#4, #7]) e he
  have hEq2 : evalInSet M e Empty.elim (.rel Language.Set.Rel.eq ![#2, #6]) ↔ e 2 = e 6 :=
    orderLocalBounded hTrans (IsMembershipBounded.rel Language.Set.Rel.eq ![#2, #6]) e he
  have hMem : evalInSet M e Empty.elim (.rel Language.Set.Rel.mem ![#4, #7]) ↔ e 4 ∈ e 7 :=
    orderLocalBounded hTrans (IsMembershipBounded.rel Language.Set.Rel.mem ![#4, #7]) e he
  rw [hIns, hVal, hVal', hRes, hRes', hEq1, hEq2, hMem]
  rfl

private theorem orderRow_local_iff {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleOrderRowFormula ↔
      ∃ γ ∈ M, ∃ B ∈ M, ∃ D ∈ M, ∃ T ∈ M, ∃ Q ∈ M,
        orderRowCondition (Q :> T :> D :> B :> γ :> e) := by
  simp only [localConstructibleOrderRowFormula, evalInSet_exs_iff]
  apply exists_congr; intro γ
  apply and_congr_right; intro hγ
  apply exists_congr; intro B
  apply and_congr_right; intro hB
  apply exists_congr; intro D
  apply and_congr_right; intro hD
  apply exists_congr; intro T
  apply and_congr_right; intro hT
  apply exists_congr; intro Q
  apply and_congr_right; intro hQ
  exact orderRowBody_local hTrans hM hEmpty hNext _
    (Fin.cases hQ (Fin.cases hT (Fin.cases hD (Fin.cases hB (Fin.cases hγ he)))))

private theorem carrierHistory_value {α β : V} (hβ : β ∈ α) :
    value (constructibleHistory α) β = constructibleHierarchy β := by
  exact (IsFunction.value_eq_iff_kpair_mem (by simpa only [domain_constructibleHistory] using
    hβ)).mpr
    (kpair_mem_constructibleHistory.mpr ⟨hβ, rfl⟩)

private theorem orderRow_canonical_iff {R α β : V}
    (hα : IsOrdinal α) (hβ : β ∈ α) :
    (∃ γ B D T Q : V,
      orderRowCondition (Q :> T :> D :> B :> γ :>
        ![R, constructibleHierarchy α, α, constructibleHistory α, β])) ↔
      R ∩ (constructibleHierarchy (succ β) ×ˢ constructibleHierarchy (succ β)) =
        godelDefinablePowerSetOrder
          (R ∩ (constructibleHierarchy β ×ˢ constructibleHierarchy β))
          (constructibleHierarchy β) := by
  have hβOrd := hα.of_mem hβ
  have hD : constructibleHierarchy (succ β) =
      transitiveDefinablePowerSet (constructibleHierarchy β) := by
    rw [transitiveDefinablePowerSet_of_transitive (constructibleHierarchy_isTransitive hβOrd),
      constructibleHierarchy_succ hβOrd]
  have hBranch : (succ β = α ∧ constructibleHierarchy (succ β) = constructibleHierarchy α) ∨
      (succ β ∈ α ∧ constructibleHierarchy (succ β) = value (constructibleHistory α) (succ β)) := by
    rcases (IsOrdinal.subset_iff (α := succ β) (β := α)).mp
        (Ordinal.subset_succ_iff.mpr hβ) with h | h
    · exact Or.inl ⟨h, congrArg constructibleHierarchy h⟩
    · exact Or.inr ⟨h, (carrierHistory_value h).symm⟩
  constructor
  · rintro ⟨γ, B, D, T, Q, hγ, hB, hBranch', hT, hQ, hDef, hOrder⟩
    change γ = succ β at hγ
    change B = value (constructibleHistory α) β at hB
    rw [carrierHistory_value hβ] at hB
    subst γ; subst B
    have hD' : D = constructibleHierarchy (succ β) := by
      change (succ β = α ∧ D = constructibleHierarchy α) ∨
        (succ β ∈ α ∧ D = value (constructibleHistory α) (succ β)) at hBranch'
      rcases hBranch' with ⟨hγ, hD'⟩ | ⟨hγ, hD'⟩
      · exact hD'.trans (congrArg constructibleHierarchy hγ.symm)
      · exact hD'.trans (carrierHistory_value hγ)
    subst D
    exact hQ.symm.trans (hOrder.trans (congrArg
      (fun T ↦ godelDefinablePowerSetOrder T (constructibleHierarchy β)) hT))
  · intro h
    exact ⟨succ β, constructibleHierarchy β, constructibleHierarchy (succ β),
      R ∩ (constructibleHierarchy β ×ˢ constructibleHierarchy β),
      R ∩ (constructibleHierarchy (succ β) ×ˢ constructibleHierarchy (succ β)),
      rfl, (carrierHistory_value hβ).symm, hBranch, rfl, rfl, hD, h⟩

private theorem orderRow_local_canonical_iff {M R α β : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (hα : IsOrdinal α) (hβ : β ∈ α) (hR : R ∈ M)
    (hA : constructibleHierarchy α ∈ M) (hαM : α ∈ M)
    (hf : constructibleHistory α ∈ M) :
    evalInSet M ![R, constructibleHierarchy α, α, constructibleHistory α, β]
      Empty.elim localConstructibleOrderRowFormula ↔
      R ∩ (constructibleHierarchy (succ β) ×ˢ constructibleHierarchy (succ β)) =
        godelDefinablePowerSetOrder
          (R ∩ (constructibleHierarchy β ×ˢ constructibleHierarchy β))
          (constructibleHierarchy β) := by
  have hβM := hTrans.transitive α hαM β hβ
  rw [orderRow_local_iff hTrans hM hEmpty hNext _
    (by intro i; fin_cases i <;> assumption)]
  constructor
  · rintro ⟨γ, _hγ, B, _hB, D, _hD, T, _hT, Q, _hQ, h⟩
    exact (orderRow_canonical_iff hα hβ).mp ⟨γ, B, D, T, Q, h⟩
  · intro h
    obtain ⟨γ, B, D, T, Q, hCond⟩ := (orderRow_canonical_iff hα hβ).mpr h
    have hAccept := hCond
    obtain ⟨hγ, hB, hBranch, hT, hQ, _hDef, _hOrder⟩ := hCond
    change γ = succ β at hγ
    change B = value (constructibleHistory α) β at hB
    have hγM : γ ∈ M := by
      rw [hγ]
      exact hM.insert hβM hβM
    have hBM : B ∈ M := by
      rw [hB]
      exact hM.localValue hTrans hf (by simpa only [domain_constructibleHistory] using hβ)
    have hDM : D ∈ M := by
      rcases hBranch with ⟨_hγ, hD⟩ | ⟨hγ, hD⟩
      · change D = constructibleHierarchy α at hD
        rw [hD]
        exact hA
      · change D = value (constructibleHistory α) γ at hD
        rw [hD]
        exact hM.localValue hTrans hf
          (by simpa only [domain_constructibleHistory, Matrix.cons_val] using hγ)
    have hTM : T ∈ M := by
      change T = R ∩ (B ×ˢ B) at hT
      rw [hT]
      exact hM.inter hR (hM.prod hBM hBM)
    have hQM : Q ∈ M := by
      change Q = R ∩ (D ×ˢ D) at hQ
      rw [hQ]
      exact hM.inter hR (hM.prod hDM hDM)
    exact ⟨γ, hγM, B, hBM, D, hDM, T, hTM, Q, hQM, hAccept⟩

private theorem orderHistory_unique {α f : V} (hα : IsOrdinal α)
    (hf : IsOrdinal.IsRecursionFunctionGraph
      (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) α f) :
    f = constructibleHistory α :=
  IsOrdinal.isRecursionFunctionGraph_unique_on
    (F := IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet)
    (α := ⟨α, hα⟩) hf (constructibleHistory_recursionGraph hα)

private theorem orderBody_eval (e : Fin 4 → V) :
    V ⊧/e localConstructibleOrderBodyFormula ↔
      IsOrdinal.IsRecursionFunctionGraph
        (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 3) (e 0) ∧
      e 1 = e 1 ∩ (e 2 ×ˢ e 2) ∧
        ∀ β ∈ e 3, V ⊧/![e 1, e 2, e 3, e 0, β] localConstructibleOrderRowFormula := by
  have hHistory : V ⊧/e
      ((levyRecursionHistoryFormula localConstructibleStepFormula).subst ![#0, #3]) ↔
      IsOrdinal.IsRecursionFunctionGraph
        (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 3) (e 0) := by
    rw [orderSubst_eval _ _ e ![e 0, e 3] (by intro i; fin_cases i <;> rfl)]
    exact eval_levyRecursionHistoryFormula localConstructibleStepFormula _ Empty.elim
      (fun w ↦ eval_localConstructibleStepFormula w Empty.elim) ![e 0, e 3]
  have hRow (β : V) : V ⊧/(β :> e)
      (localConstructibleOrderRowFormula.subst ![#2, #3, #4, #1, #0]) ↔
      V ⊧/![e 1, e 2, e 3, e 0, β] localConstructibleOrderRowFormula := by
    exact orderSubst_eval _ _ (β :> e) ![e 1, e 2, e 3, e 0, β]
      (by intro i; fin_cases i <;> rfl)
  simp only [localConstructibleOrderBodyFormula, LogicalConnective.HomClass.map_and,
    hHistory, eval_boundedRelationRestrictionGraph, eval_membershipBall, Semiterm.val_bvar, hRow]
  rfl

private theorem orderBody_local {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleOrderBodyFormula ↔
      IsOrdinal.IsRecursionFunctionGraph
        (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 3) (e 0) ∧
      e 1 = e 1 ∩ (e 2 ×ˢ e 2) ∧
        ∀ β ∈ e 3, evalInSet M ![e 1, e 2, e 3, e 0, β]
          Empty.elim localConstructibleOrderRowFormula := by
  have hHistory : evalInSet M e Empty.elim
      ((levyRecursionHistoryFormula localConstructibleStepFormula).subst ![#0, #3]) ↔
      IsOrdinal.IsRecursionFunctionGraph
        (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 3) (e 0) := by
    rw [orderSubst_local _ _ e he ![e 0, e 3] (by intro i; fin_cases i <;> rfl)]
    exact evalInSet_localConstructibleHistoryFormula hTrans hM hEmpty ![e 0, e 3]
      (by intro i; fin_cases i <;> exact he _)
  have hSupport : evalInSet M e Empty.elim (boundedRelationRestrictionGraph #1 #1 #2) ↔
      e 1 = e 1 ∩ (e 2 ×ˢ e 2) := by
    rw [orderLocalBounded hTrans (boundedRelationRestrictionGraph_membershipBounded _ _ _) e he,
      eval_boundedRelationRestrictionGraph]
    rfl
  have hRow (β : V) (hβ : β ∈ e 3) :
      evalInSet M (β :> e) Empty.elim
        (localConstructibleOrderRowFormula.subst ![#2, #3, #4, #1, #0]) ↔
      evalInSet M ![e 1, e 2, e 3, e 0, β] Empty.elim localConstructibleOrderRowFormula := by
    exact orderSubst_local _ _ (β :> e)
      (Fin.cases (hTrans.transitive _ (he 3) β hβ) he)
      ![e 1, e 2, e 3, e 0, β] (by intro i; fin_cases i <;> rfl)
  rw [localConstructibleOrderBodyFormula, evalInSet_and_iff, hHistory,
    evalInSet_and_iff, hSupport, evalInSet_membershipBall hTrans e he]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  exact forall₂_congr hRow

/-- The sparse fixed formula has the same actual ordinal/order graph as
the pre-existing canonical construction. No well-order premise is added. -/
theorem eval_localConstructibleOrderFormula (e : Fin 3 → V) :
    V ⊧/e localConstructibleOrderFormula ↔
      IsOrdinal (e 2) ∧ e 1 = constructibleHierarchy (e 2) ∧
        e 0 = constructibleWellOrder (e 2) := by
  have hHierarchy : V ⊧/e (localConstructibleHierarchyFormula.subst ![#1, #2]) ↔
      IsOrdinal (e 2) ∧ e 1 = constructibleHierarchy (e 2) := by
    rw [orderSubst_eval _ _ e ![e 1, e 2] (by intro i; fin_cases i <;> rfl)]
    exact eval_localConstructibleHierarchyFormula ![e 1, e 2] Empty.elim
  simp only [localConstructibleOrderFormula, LogicalConnective.HomClass.map_and,
    hHierarchy, Semiformula.eval_ex, orderBody_eval]
  constructor
  · rintro ⟨⟨hα, hA⟩, f, hf, hSupport, hRows⟩
    change IsOrdinal.IsRecursionFunctionGraph
      (IsOrdinal.SuccLimitRecursionStep ∅ transitiveDefinablePowerSet) (e 2) f at hf
    change e 0 = e 0 ∩ (e 1 ×ˢ e 1) at hSupport
    have hfEq := orderHistory_unique hα hf
    have hSteps : HasConstructibleOrderSuccessorRestrictions (e 0) (e 2) := by
      intro β hβ
      have h := hRows β hβ
      change V ⊧/![e 0, e 1, e 2, f, β] localConstructibleOrderRowFormula at h
      rw [hA, hfEq, localConstructibleOrderRowFormula] at h
      simp only [Semiformula.eval_ex, orderRowBody_eval] at h
      exact (orderRow_canonical_iff hα hβ).mp h
    refine ⟨hα, hA, (eq_constructibleWellOrder_iff_successorRestrictions hα).mpr ⟨?_, hSteps⟩⟩
    intro p hp
    rw [hA] at hSupport
    exact (mem_inter_iff.mp (hSupport ▸ hp)).2
  · rintro ⟨hα, hA, hR⟩
    refine ⟨⟨hα, hA⟩, constructibleHistory (e 2), constructibleHistory_recursionGraph hα, ?_, ?_⟩
    · change e 0 = e 0 ∩ (e 1 ×ˢ e 1)
      rw [hA, hR, constructibleWellOrder_restriction hα hα (subset_refl _)]
    · intro β hβ
      change V ⊧/![e 0, e 1, e 2, constructibleHistory (e 2), β] localConstructibleOrderRowFormula
      rw [hA, localConstructibleOrderRowFormula]
      simp only [Semiformula.eval_ex, orderRowBody_eval]
      apply (orderRow_canonical_iff hα hβ).mpr
      rw [hR]
      exact constructibleWellOrder_successorRestrictions hα β hβ

/-- Local soundness uses concrete primitive and finite-round closure,
not an assumption that the ambient carrier is a ZF model. -/
theorem evalInSet_localConstructibleOrderFormula_sound {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleOrderFormula →
      IsOrdinal (e 2) ∧ e 1 = constructibleHierarchy (e 2) ∧
        e 0 = constructibleWellOrder (e 2) := by
  intro h
  obtain ⟨hHierarchy, hBody⟩ := (evalInSet_and_iff _ _ _ _ _).mp h
  rw [orderSubst_local _ _ e he ![e 1, e 2] (by intro i; fin_cases i <;> rfl)] at hHierarchy
  obtain ⟨hα, hA⟩ := evalInSet_localConstructibleHierarchyFormula_sound hTrans hM hEmpty
    ![e 1, e 2] (by intro i; fin_cases i <;> exact he _) hHierarchy
  change IsOrdinal (e 2) at hα
  change e 1 = constructibleHierarchy (e 2) at hA
  obtain ⟨f, hfM, hBody⟩ := (evalInSet_exs_iff _ _ _ _).mp hBody
  obtain ⟨hf, hSupport, hRows⟩ := (orderBody_local hTrans hM hEmpty _ (Fin.cases hfM he)).mp hBody
  have hfEq := orderHistory_unique hα hf
  change f = constructibleHistory (e 2) at hfEq
  have hAM : constructibleHierarchy (e 2) ∈ M := hA ▸ he 1
  have hHistory : constructibleHistory (e 2) ∈ M := hfEq ▸ hfM
  have hSteps : HasConstructibleOrderSuccessorRestrictions (e 0) (e 2) := by
    intro β hβ
    have h := hRows β hβ
    change evalInSet M ![e 0, e 1, e 2, f, β] Empty.elim localConstructibleOrderRowFormula at h
    rw [hA, hfEq] at h
    exact (orderRow_local_canonical_iff hTrans hM hEmpty hNext hα hβ
      (he 0) hAM (he 2) hHistory).mp h
  refine ⟨hα, hA, (eq_constructibleWellOrder_iff_successorRestrictions hα).mpr ⟨?_, hSteps⟩⟩
  intro p hp
  change e 0 = e 0 ∩ (e 1 ×ˢ e 1) at hSupport
  rw [hA] at hSupport
  exact (mem_inter_iff.mp (hSupport ▸ hp)).2

/-- Completeness only names the carrier history. In particular it does
not collect any of the earlier canonical order relations. -/
theorem evalInSet_localConstructibleOrderFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M)
    (hHistory : IsOrdinal (e 2) → constructibleHistory (e 2) ∈ M) :
    evalInSet M e Empty.elim localConstructibleOrderFormula ↔
      IsOrdinal (e 2) ∧ e 1 = constructibleHierarchy (e 2) ∧
        e 0 = constructibleWellOrder (e 2) := by
  constructor
  · exact evalInSet_localConstructibleOrderFormula_sound hTrans hM hEmpty hNext e he
  · rintro ⟨hα, hA, hR⟩
    have hf := hHistory hα
    apply (evalInSet_and_iff _ _ _ _ _).mpr
    refine ⟨?_, ?_⟩
    · rw [orderSubst_local _ _ e he ![e 1, e 2] (by intro i; fin_cases i <;> rfl)]
      exact (evalInSet_localConstructibleHierarchyFormula hTrans hM hEmpty
        ![e 1, e 2] (by intro i; fin_cases i <;> exact he _) hf).mpr ⟨hα, hA⟩
    · apply (evalInSet_exs_iff _ _ _ _).mpr
      refine ⟨constructibleHistory (e 2), hf, ?_⟩
      apply (orderBody_local hTrans hM hEmpty _ (Fin.cases hf he)).mpr
      refine ⟨constructibleHistory_recursionGraph hα, ?_, ?_⟩
      · change e 0 = e 0 ∩ (e 1 ×ˢ e 1)
        rw [hA, hR, constructibleWellOrder_restriction hα hα (subset_refl _)]
      · intro β hβ
        change evalInSet M ![e 0, e 1, e 2, constructibleHistory (e 2), β]
          Empty.elim localConstructibleOrderRowFormula
        rw [hA]
        apply (orderRow_local_canonical_iff hTrans hM hEmpty hNext hα hβ
          (he 0) (hA ▸ he 1) (he 2) hf).mpr
        rw [hR]
        exact constructibleWellOrder_successorRestrictions hα β hβ

/-- Every nonzero limit L stage recognizes named candidate orders
correctly, including L_omega. The actual order is not asserted to be a
member before it has been named as an input parameter. -/
theorem evalInSet_localConstructibleOrderFormula_constructibleHierarchy_limit
    {δ : V} (hδ : IsLimitOrdinal δ) (e : Fin 3 → V)
    (he : ∀ i, e i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localConstructibleOrderFormula ↔
      IsOrdinal (e 2) ∧ e 1 = constructibleHierarchy (e 2) ∧
        e 0 = constructibleWellOrder (e 2) := by
  have hClosed := constructibleHierarchy_limit_godelClosed hδ
  have hEmpty : (∅ : V) ∈ constructibleHierarchy δ := by
    simpa only [zero_def] using
      (ordinal_mem_constructibleHierarchy_iff hδ.1 IsOrdinal.zero).mpr
        (hδ.omega_subset 0 zero_mem_ω)
  apply evalInSet_localConstructibleOrderFormula
    (constructibleHierarchy_isTransitive hδ.1) hClosed hEmpty
    (fun X hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) e he
  intro hα
  exact constructibleHistory_mem_constructibleHierarchy_limit hδ
    ((ordinal_mem_constructibleHierarchy_iff hδ.1 hα).mp (he 2))

/-- Ambient projection is the actual original canonical-order graph. -/
theorem eval_localConstructibleWellOrderFormula (e : Fin 2 → V) :
    V ⊧/e localConstructibleWellOrderFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1) := by
  have hAt (A : V) : V ⊧/(A :> e)
      (localConstructibleOrderFormula.subst ![#1, #0, #2]) ↔
      IsOrdinal (e 1) ∧ A = constructibleHierarchy (e 1) ∧
        e 0 = constructibleWellOrder (e 1) := by
    rw [orderSubst_eval _ _ (A :> e) ![e 0, A, e 1] (by intro i; fin_cases i <;> rfl)]
    exact eval_localConstructibleOrderFormula ![e 0, A, e 1]
  simp only [localConstructibleWellOrderFormula, Semiformula.eval_ex, hAt]
  exact ⟨fun ⟨_, hα, _, hR⟩ ↦ ⟨hα, hR⟩,
    fun ⟨hα, hR⟩ ↦ ⟨constructibleHierarchy (e 1), hα, rfl, hR⟩⟩

/-- Soundness does not infer local availability of an unnamed actual
stage carrier or actual canonical relation. -/
theorem evalInSet_localConstructibleWellOrderFormula_sound {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleWellOrderFormula →
      IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1) := by
  intro h
  obtain ⟨A, hA, h⟩ := (evalInSet_exs_iff _ _ _ _).mp h
  rw [orderSubst_local _ _ (A :> e) (Fin.cases hA he)
    ![e 0, A, e 1] (by intro i; fin_cases i <;> rfl)] at h
  obtain ⟨hα, _hA, hR⟩ := evalInSet_localConstructibleOrderFormula_sound
    hTrans hM hEmpty hNext ![e 0, A, e 1]
      (Fin.cases (he 0) (Fin.cases hA (Fin.cases (he 1) (fun i ↦ Fin.elim0 i)))) h
  exact ⟨hα, hR⟩

/-- The two explicit availability premises concern carriers and their
carrier-only histories, not order values. -/
theorem evalInSet_localConstructibleWellOrderFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M)
    (hCarrier : IsOrdinal (e 1) → constructibleHierarchy (e 1) ∈ M)
    (hHistory : IsOrdinal (e 1) → constructibleHistory (e 1) ∈ M) :
    evalInSet M e Empty.elim localConstructibleWellOrderFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1) := by
  constructor
  · exact evalInSet_localConstructibleWellOrderFormula_sound hTrans hM hEmpty hNext e he
  · rintro ⟨hα, hR⟩
    apply (evalInSet_exs_iff _ _ _ _).mpr
    refine ⟨constructibleHierarchy (e 1), hCarrier hα, ?_⟩
    rw [orderSubst_local _ _ (constructibleHierarchy (e 1) :> e)
      (Fin.cases (hCarrier hα) he) ![e 0, constructibleHierarchy (e 1), e 1]
      (by intro i; fin_cases i <;> rfl)]
    exact (evalInSet_localConstructibleOrderFormula hTrans hM hEmpty hNext
      ![e 0, constructibleHierarchy (e 1), e 1]
      (Fin.cases (he 0) (Fin.cases (hCarrier hα) (Fin.cases (he 1) (fun i ↦ Fin.elim0 i))))
      hHistory).mpr ⟨hα, rfl, hR⟩

/-- Actual limit L stages discharge both carrier/history availability
premises; this is still a relation on named inputs, not local totality. -/
theorem evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit
    {δ : V} (hδ : IsLimitOrdinal δ) (e : Fin 2 → V)
    (he : ∀ i, e i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localConstructibleWellOrderFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1) := by
  have hClosed := constructibleHierarchy_limit_godelClosed hδ
  have hEmpty : (∅ : V) ∈ constructibleHierarchy δ := by
    simpa only [zero_def] using
      (ordinal_mem_constructibleHierarchy_iff hδ.1 IsOrdinal.zero).mpr
        (hδ.omega_subset 0 zero_mem_ω)
  apply evalInSet_localConstructibleWellOrderFormula
    (constructibleHierarchy_isTransitive hδ.1) hClosed hEmpty
    (fun X hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) e he
  · intro hα
    exact constructibleHierarchy_mem_of_mem hδ.1
      ((ordinal_mem_constructibleHierarchy_iff hδ.1 hα).mp (he 1))
  · intro hα
    exact constructibleHistory_mem_constructibleHierarchy_limit hδ
      ((ordinal_mem_constructibleHierarchy_iff hδ.1 hα).mp (he 1))

/-- Classification is transferred by uniform global ZF equivalence.
The preceding local correctness proofs are structural and independent
of this classification. -/
theorem localConstructibleOrderFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 localConstructibleOrderFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 localConstructibleOrderFormula := by
  have hEq : ZFFormulaEquivalent.{0, v}
      (constructibleHierarchyFormula.subst ![#1, #2] ⋏
        constructibleWellOrderFormula.subst ![#0, #2]) localConstructibleOrderFormula := by
    intro W _ _ _ e ε
    have hε : ε = Empty.elim := by funext i; exact Empty.elim i
    rw [hε, LogicalConnective.HomClass.map_and]
    rw [orderSubst_eval _ _ e ![e 1, e 2] (by intro i; fin_cases i <;> rfl),
      orderSubst_eval _ _ e ![e 0, e 2] (by intro i; fin_cases i <;> rfl),
      eval_constructibleHierarchyFormula, eval_constructibleWellOrderFormula,
      eval_localConstructibleOrderFormula]
    change ((IsOrdinal (e 2) ∧ e 1 = constructibleHierarchy (e 2)) ∧
      IsOrdinal (e 2) ∧ e 0 = constructibleWellOrder (e 2)) ↔ _
    exact ⟨fun ⟨⟨hα, hA⟩, _hα, hR⟩ ↦ ⟨hα, hA, hR⟩,
      fun ⟨hα, hA, hR⟩ ↦ ⟨⟨hα, hA⟩, hα, hR⟩⟩
  exact ⟨((constructibleHierarchyFormula_deltaOne.1.rew (Rew.subst ![#1, #2])).and
    (constructibleWellOrderFormula_deltaOne.1.rew (Rew.subst ![#0, #2]))).of_equivalent hEq,
    ((constructibleHierarchyFormula_deltaOne.2.rew (Rew.subst ![#1, #2])).and
      (constructibleWellOrderFormula_deltaOne.2.rew (Rew.subst ![#0, #2]))).of_equivalent hEq⟩

/-- The new binary local formula is uniformly equivalent to the earlier
global canonical-order graph, including rejection of nonordinal inputs. -/
theorem localConstructibleWellOrderFormula_zfEquivalent :
    ZFFormulaEquivalent.{0,
      v} constructibleWellOrderFormula localConstructibleWellOrderFormula := by
  intro W _ _ _ e ε
  have hε : ε = Empty.elim := by funext i; exact Empty.elim i
  rw [hε, eval_constructibleWellOrderFormula, eval_localConstructibleWellOrderFormula]

theorem localConstructibleWellOrderFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 localConstructibleWellOrderFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 localConstructibleWellOrderFormula :=
  ⟨constructibleWellOrderFormula_deltaOne.1.of_equivalent
    localConstructibleWellOrderFormula_zfEquivalent,
    constructibleWellOrderFormula_deltaOne.2.of_equivalent
      localConstructibleWellOrderFormula_zfEquivalent⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleClosedCarrierHeight -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The ordinal height of a nonempty transitive operation-closed carrier is
a nonzero limit. No assumption that the carrier consists of constructible
sets is needed: closure under Gödel operations supplies 0 and successor. -/
theorem IsTransitive.ordinalPart_isLimit_of_godelClosed {M : V} (hM : IsTransitive M)
    (hG : IsClosedUnderGodelOperations (fun x ↦ x ∈ M)) (hne : ∃ x : V, x ∈ M) :
    IsLimitOrdinal (ordinalPart M) := by
  have h0 : (0 : V) ∈ ordinalPart M := mem_ordinalPart.mpr ⟨hG.empty_of_nonempty hne,
    IsOrdinal.zero⟩
  refine ⟨hM.ordinalPart_isOrdinal, ?_, ?_⟩
  · intro hz
    rw [hz] at h0
    exact mem_irrefl _ h0
  · intro γ hγθ
    obtain ⟨hγM, hγOrd⟩ := mem_ordinalPart.mp hγθ
    exact mem_ordinalPart.mpr ⟨hG.insert hγM hγM, hγOrd.succ⟩

/-- If actual constructible stages at the internal ordinals belong to M,
all of L up to its height is contained in M. Only an inclusion is proved,
so M may have nonconstructible members. -/
theorem IsTransitive.constructibleHierarchy_ordinalPart_subset {M : V} (hM : IsTransitive M)
    (hLim : IsLimitOrdinal (ordinalPart M))
    (hL : ∀ γ ∈ M, IsOrdinal γ → constructibleHierarchy γ ∈ M) :
    constructibleHierarchy (ordinalPart M) ⊆ M := by
  intro x hx
  obtain ⟨γ, hγθ, hxγ⟩ := (mem_constructibleHierarchy_limit hLim).mp hx
  obtain ⟨hγM, hγ⟩ := mem_ordinalPart.mp hγθ
  exact hM.transitive _ (hL γ hγM hγ) x hxγ

theorem constructibleHistory_mem_of_stageClosed_carrier {M α : V} (hM : IsTransitive M)
    (hG : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hL : ∀ γ ∈ M, IsOrdinal γ → constructibleHierarchy γ ∈ M)
    (hα : IsOrdinal α) (hαM : α ∈ M) : constructibleHistory α ∈ M := by
  have hθ := hM.ordinalPart_isLimit_of_godelClosed hG ⟨α, hαM⟩
  exact hM.constructibleHierarchy_ordinalPart_subset hθ hL _
    (constructibleHistory_mem_constructibleHierarchy_limit hθ (mem_ordinalPart.mpr ⟨hαM, hα⟩))

/-- A named relation is checked correctly with only the general carrier
closure hypotheses; the history of its ordinal is not an input. -/
theorem evalInSet_localConstructibleWellOrderFormula_stageClosed {M : V} (hM : IsTransitive M)
    (hG : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (hL : ∀ γ ∈ M, IsOrdinal γ → constructibleHierarchy γ ∈ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleWellOrderFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1) :=
  evalInSet_localConstructibleWellOrderFormula hM hG (hG.empty_of_nonempty ⟨_, he 1⟩) hNext e he
    (hL _ (he 1)) (fun hα ↦ constructibleHistory_mem_of_stageClosed_carrier hM hG hL hα (he 1))

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleOrderMembership -/

namespace FFL.FirstOrder.SetTheory
section

/-- A pair belongs to one named earlier canonical relation. The arguments
are (earlier relation, earlier ordinal, pair); no final order is named. -/
def localConstructibleOrderUnionBodyFormula : Semisentence ℒₛₑₜ 3 :=
  localConstructibleWellOrderFormula.subst ![#0, #1] ⋏
    .rel Language.Set.Rel.mem ![#2, #0]

/-- A parameter-free union of all locally available canonical orders.
At a limit L stage its ordinal quantifier ranges over exactly that limit. -/
def localConstructibleOrderUnionFormula : Semisentence ℒₛₑₜ 1 :=
  ∃¹ (∃¹ localConstructibleOrderUnionBodyFormula)

/-- Restrict the ordinal witness to a named ordinal. The arguments are
(pair, ordinal); the final canonical relation is not an input parameter. -/
def localBoundedConstructibleOrderUnionFormula : Semisentence ℒₛₑₜ 2 :=
  membershipBex #1 (∃¹ (localConstructibleOrderUnionBodyFormula.subst ![#0, #1, #2]))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem unionBody_local {M : V} (e : Fin 3 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleOrderUnionBodyFormula ↔
      evalInSet M ![e 0, e 1] Empty.elim localConstructibleWellOrderFormula ∧ e 2 ∈ e 0 := by
  have hGraph : evalInSet M e Empty.elim
      (localConstructibleWellOrderFormula.subst ![#0, #1]) ↔
      evalInSet M ![e 0, e 1] Empty.elim localConstructibleWellOrderFormula := by
    rw [evalInSet_closed_subst M _ _ _ he]
    have hEnv : (fun i : Fin 2 ↦
        ((![#0, #1] : Fin 2 → Semiterm ℒₛₑₜ Empty 3) i).val e Empty.elim) =
        ![e 0, e 1] := by funext i; fin_cases i <;> rfl
    rw [hEnv]
  rw [localConstructibleOrderUnionBodyFormula, evalInSet_and_iff, hGraph, evalInSet_rel_iff]
  rfl

/-- Exact local meaning records the actual availability of each earlier
relation. It does not obtain that availability merely from graph recognition. -/
theorem evalInSet_localConstructibleOrderUnionFormula {δ p : V}
    (hδ : IsLimitOrdinal δ) (hp : p ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) ![p] Empty.elim localConstructibleOrderUnionFormula ↔
      ∃ β ∈ δ, constructibleWellOrder β ∈ constructibleHierarchy δ ∧
        p ∈ constructibleWellOrder β := by
  rw [localConstructibleOrderUnionFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨β, hβM, h⟩
    obtain ⟨R, hRM, h⟩ := (evalInSet_exs_iff _ _ _ _).mp h
    obtain ⟨hGraph, hpR⟩ := (unionBody_local (R :> β :> ![p])
      (Fin.cases hRM (Fin.cases hβM (Fin.cases hp (fun i ↦ Fin.elim0 i))))).mp h
    obtain ⟨hβ, hR⟩ :=
      (evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit hδ
        ![R, β] (by intro i; fin_cases i <;> assumption)).mp hGraph
    change IsOrdinal β at hβ
    change R = constructibleWellOrder β at hR
    refine ⟨β, (ordinal_mem_constructibleHierarchy_iff hδ.1 hβ).mp hβM, ?_, ?_⟩
    · exact hR ▸ hRM
    · change p ∈ R at hpR
      exact hR ▸ hpR
  · rintro ⟨β, hβ, hRM, hpR⟩
    have hβM := ordinal_subset_constructibleHierarchy hδ.1 β hβ
    refine ⟨β, hβM, ?_⟩
    apply (evalInSet_exs_iff _ _ _ _).mpr
    refine ⟨constructibleWellOrder β, hRM, ?_⟩
    apply (unionBody_local _
      (Fin.cases hRM (Fin.cases hβM (Fin.cases hp (fun i ↦ Fin.elim0 i))))).mpr
    refine ⟨?_, hpR⟩
    exact (evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit hδ
      ![constructibleWellOrder β, β] (by intro i; fin_cases i <;> assumption)).mpr
      ⟨hδ.1.of_mem hβ, rfl⟩

/-- The bounded union checker has exact meaning on a named ordinal,
without needing the whole collection of earlier order values as a member. -/
theorem evalInSet_localBoundedConstructibleOrderUnionFormula {δ α p : V}
    (hδ : IsLimitOrdinal δ) (hα : IsOrdinal α)
    (hαM : α ∈ constructibleHierarchy δ) (hp : p ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) ![p, α] Empty.elim
      localBoundedConstructibleOrderUnionFormula ↔
      ∃ β ∈ α, constructibleWellOrder β ∈ constructibleHierarchy δ ∧
        p ∈ constructibleWellOrder β := by
  have hTrans := constructibleHierarchy_isTransitive hδ.1
  rw [localBoundedConstructibleOrderUnionFormula,
    evalInSet_membershipBex hTrans ![p, α] (by intro i; fin_cases i <;> assumption)]
  have hBody (β R : V) (hβ : β ∈ α) (hR : R ∈ constructibleHierarchy δ) :
      evalInSet (constructibleHierarchy δ) (R :> β :> ![p, α]) Empty.elim
        (localConstructibleOrderUnionBodyFormula.subst ![#0, #1, #2]) ↔
      evalInSet (constructibleHierarchy δ) ![R, β, p] Empty.elim
        localConstructibleOrderUnionBodyFormula := by
    have hβM := hTrans.transitive α hαM β hβ
    rw [evalInSet_closed_subst _ _ _ _
      (Fin.cases hR (Fin.cases hβM (by intro i; fin_cases i <;> assumption)))]
    have hEnv : (fun i : Fin 3 ↦
        ((![#0, #1, #2] : Fin 3 → Semiterm ℒₛₑₜ Empty 4) i).val (R :> β :> ![p, α]) Empty.elim) =
          ![R, β, p] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv]
  constructor
  · rintro ⟨β, hβ, h⟩
    obtain ⟨R, hRM, h⟩ := (evalInSet_exs_iff _ _ _ _).mp h
    have hβM := hTrans.transitive α hαM β hβ
    obtain ⟨hGraph, hpR⟩ := (unionBody_local ![R, β, p]
      (by intro i; fin_cases i <;> assumption)).mp ((hBody β R hβ hRM).mp h)
    have hR := ((evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit
      hδ ![R, β] (by intro i; fin_cases i <;> assumption)).mp hGraph).2
    change R = constructibleWellOrder β at hR
    exact ⟨β, hβ, hR ▸ hRM, hR ▸ hpR⟩
  · rintro ⟨β, hβ, hRM, hpR⟩
    have hβM := hTrans.transitive α hαM β hβ
    refine ⟨β, hβ, ?_⟩
    apply (evalInSet_exs_iff _ _ _ _).mpr
    refine ⟨constructibleWellOrder β, hRM, ?_⟩
    apply (hBody β _ hβ hRM).mpr
    apply (unionBody_local ![constructibleWellOrder β, β, p]
      (by intro i; fin_cases i <;> assumption)).mpr
    refine ⟨?_, hpR⟩
    exact (evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit hδ
      ![constructibleWellOrder β, β] (by intro i; fin_cases i <;> assumption)).mpr
      ⟨hα.of_mem hβ, rfl⟩

private theorem canonicalOrder_subset_limit {α δ : V}
    (hα : IsOrdinal α) (hδ : IsLimitOrdinal δ) (hαδ : α ⊆ δ) :
    constructibleWellOrder α ⊆ constructibleHierarchy δ := by
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp
    ((constructibleWellOrder_isWellOrderOn hα).1.subset_prod p hp)
  exact (constructibleHierarchy_limit_godelClosed hδ).kpair
    (constructibleHierarchy_mono hα hδ.1 hαδ x hx)
    (constructibleHierarchy_mono hα hδ.1 hαδ y hy)

/-- At a limit index the canonical relation is definable without naming
that index or the final relation. Only individual earlier-order membership
is assumed; no history of those relations is collected. -/
theorem constructibleWellOrder_mem_definablePowerSet_limit {α : V}
    (hα : IsLimitOrdinal α)
    (hEarlier : ∀ β ∈ α, constructibleWellOrder β ∈ constructibleHierarchy α) :
    constructibleWellOrder α ∈ definablePowerSet (constructibleHierarchy α) := by
  apply mem_definablePowerSet_of_evalInSet localConstructibleOrderUnionFormula ![]
    (fun i ↦ Fin.elim0 i) (canonicalOrder_subset_limit hα.1 hα (subset_refl α))
  intro p hp
  rw [evalInSet_localConstructibleOrderUnionFormula hα hp,
    mem_constructibleWellOrder_limit_iff hα]
  exact ⟨fun ⟨β, hβ, hp⟩ ↦ ⟨β, hβ, hEarlier β hβ, hp⟩,
    fun ⟨β, hβ, _hR, hp⟩ ↦ ⟨β, hβ, hp⟩⟩

theorem constructibleWellOrder_mem_constructibleHierarchy_succ_limit {α : V}
    (hα : IsLimitOrdinal α)
    (hEarlier : ∀ β ∈ α, constructibleWellOrder β ∈ constructibleHierarchy α) :
    constructibleWellOrder α ∈ constructibleHierarchy (succ α) := by
  rw [constructibleHierarchy_succ hα.1]
  exact constructibleWellOrder_mem_definablePowerSet_limit hα hEarlier

/-- A named limit index can instead be defined over a later working
limit stage. Earlier orders are only required individually in that stage. -/
theorem constructibleWellOrder_mem_definablePowerSet_working_limit {α δ : V}
    (hα : IsLimitOrdinal α) (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ)
    (hEarlier : ∀ β ∈ α, constructibleWellOrder β ∈ constructibleHierarchy δ) :
    constructibleWellOrder α ∈ definablePowerSet (constructibleHierarchy δ) := by
  have hαM := ordinal_subset_constructibleHierarchy hδ.1 α hαδ
  apply mem_definablePowerSet_of_evalInSet localBoundedConstructibleOrderUnionFormula ![α]
    (by intro i; fin_cases i; exact hαM)
    (canonicalOrder_subset_limit hα.1 hδ (fun x hx ↦ hδ.1.transitive α hαδ x hx))
  intro p hp
  rw [evalInSet_localBoundedConstructibleOrderUnionFormula hδ hα.1 hαM hp,
    mem_constructibleWellOrder_limit_iff hα]
  exact ⟨fun ⟨β, hβ, hp⟩ ↦ ⟨β, hβ, hEarlier β hβ, hp⟩,
    fun ⟨β, hβ, _hR, hp⟩ ↦ ⟨β, hβ, hp⟩⟩

theorem constructibleWellOrder_mem_constructibleHierarchy_succ_working_limit {α δ : V}
    (hα : IsLimitOrdinal α) (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ)
    (hEarlier : ∀ β ∈ α, constructibleWellOrder β ∈ constructibleHierarchy δ) :
    constructibleWellOrder α ∈ constructibleHierarchy (succ δ) := by
  rw [constructibleHierarchy_succ hδ.1]
  exact constructibleWellOrder_mem_definablePowerSet_working_limit hα hδ hαδ hEarlier

/-- A uniform genuine L-stage bound for the original canonical relation:
R_alpha belongs to L_(omega*(alpha+1)+1). The proof is native ordinal
induction and uses Def admission, not a rank-to-constructibility inference. -/
theorem constructibleWellOrder_mem_constructibleHierarchy_boundingStage {α : V}
    (hα : IsOrdinal α) :
    constructibleWellOrder α ∈
      constructibleHierarchy (succ (constructibleOrderBoundingStage α)) := by
  have hAll : ∀ α : Ordinal V, constructibleWellOrder α.val ∈
      constructibleHierarchy (succ (constructibleOrderBoundingStage α.val)) := by
    apply transfinite_induction (P := fun α ↦ constructibleWellOrder α ∈
      constructibleHierarchy (succ (constructibleOrderBoundingStage α))) (by zdef)
    intro α ih
    have hθ := constructibleOrderBoundingStage_isLimit α.ordinal
    have hαθ := ordinal_mem_constructibleOrderBoundingStage α.ordinal
    have hEarlier : ∀ β ∈ α.val,
        constructibleWellOrder β ∈
          constructibleHierarchy (constructibleOrderBoundingStage α.val) := by
      intro β hβ
      have hβOrd := α.ordinal.of_mem hβ
      exact constructibleHierarchy_mono
        (constructibleOrderBoundingStage_isLimit hβOrd).1.succ hθ.1
        (succ_constructibleOrderBoundingStage_subset α.ordinal hβ) _
        (ih ⟨β, hβOrd⟩ (Ordinal.lt_def.mpr hβ))
    by_cases hz : α.val = 0
    · rw [hz, constructibleWellOrder_zero,
        constructibleHierarchy_succ (constructibleOrderBoundingStage_isLimit IsOrdinal.zero).1]
      exact empty_mem_definablePowerSet _
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, hEq⟩ := hs
      have hβ : β ∈ α.val := hEq.symm ▸ mem_succ_self β
      have hβOrd := α.ordinal.of_mem hβ
      have hβθ := hθ.1.transitive α.val hαθ β hβ
      have hStep := constructibleWellOrder_succ_mem_constructibleHierarchy_succ_limit
        hβOrd hθ (hEarlier β hβ) (constructibleHierarchy_mem_of_mem hθ.1 hβθ)
      simpa only [hEq] using hStep
    · have hLim : IsLimitOrdinal α.val := ⟨α.ordinal, hz, fun β hβ ↦ by
        let := α.ordinal
        let := (α.ordinal.of_mem hβ).succ
        rcases IsOrdinal.mem_trichotomy (α := succ β) (β := α.val) with h | h | h
        · exact h
        · exact (hs ⟨β, h.symm⟩).elim
        · rcases mem_succ_iff.mp h with rfl | hlt
          · exact (mem_irrefl _ hβ).elim
          · exact (mem_irrefl _ (α.ordinal.transitive _ hβ _ hlt)).elim⟩
      exact constructibleWellOrder_mem_constructibleHierarchy_succ_working_limit
        hLim hθ hαθ hEarlier
  exact hAll ⟨α, hα⟩

/-- Any actual stage strictly above the supplied bound contains the
canonical order. This is a sufficient bound, not the sharper assertion
that every limit stage above alpha already contains it. -/
theorem constructibleWellOrder_mem_constructibleHierarchy_of_boundingStage_mem {α δ : V}
    (hα : IsOrdinal α) (hδ : IsOrdinal δ)
    (hBound : constructibleOrderBoundingStage α ∈ δ) :
    constructibleWellOrder α ∈ constructibleHierarchy δ :=
  constructibleHierarchy_mono (constructibleOrderBoundingStage_isLimit hα).1.succ hδ
    (by
      let := (constructibleOrderBoundingStage_isLimit hα).1
      let := hδ
      exact Ordinal.subset_succ_iff.mpr hBound) _
    (constructibleWellOrder_mem_constructibleHierarchy_boundingStage hα)

/-- Strict closure under the working bound gives actual availability of
all canonical order values below the limit. Mere subset closure is not
silently substituted for the displayed membership premise. -/
theorem constructibleWellOrder_mem_constructibleHierarchy_of_boundingClosed_limit {δ α : V}
    (hδ : IsLimitOrdinal δ)
    (hClosed : ∀ β ∈ δ, constructibleOrderBoundingStage β ∈ δ) (hαδ : α ∈ δ) :
    constructibleWellOrder α ∈ constructibleHierarchy δ :=
  constructibleWellOrder_mem_constructibleHierarchy_of_boundingStage_mem
    (hδ.1.of_mem hαδ) hδ.1 (hClosed α hαδ)

/-- On a strictly bound-closed limit stage the actual output is present
and the fixed local graph accepts it. This existence is supplied by the
genuine stage bound, not inferred from named-candidate recognition. -/
theorem evalInSet_localConstructibleWellOrderFormula_actualValue_of_boundingClosed_limit
    {δ α : V} (hδ : IsLimitOrdinal δ)
    (hClosed : ∀ β ∈ δ, constructibleOrderBoundingStage β ∈ δ)
    (hα : IsOrdinal α) (hαM : α ∈ constructibleHierarchy δ) :
    constructibleWellOrder α ∈ constructibleHierarchy δ ∧
      evalInSet (constructibleHierarchy δ) ![constructibleWellOrder α, α]
        Empty.elim localConstructibleWellOrderFormula := by
  have hαδ := (ordinal_mem_constructibleHierarchy_iff hδ.1 hα).mp hαM
  have hR := constructibleWellOrder_mem_constructibleHierarchy_of_boundingClosed_limit hδ hClosed
    hαδ
  refine ⟨hR, ?_⟩
  exact (evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit hδ
    ![constructibleWellOrder α, α] (by intro i; fin_cases i <;> assumption)).mpr ⟨hα, rfl⟩

theorem evalInSet_localConstructibleWellOrderFormula_total_of_boundingClosed_limit
    {δ α : V} (hδ : IsLimitOrdinal δ)
    (hClosed : ∀ β ∈ δ, constructibleOrderBoundingStage β ∈ δ)
    (hα : IsOrdinal α) (hαM : α ∈ constructibleHierarchy δ) :
    ∃ R ∈ constructibleHierarchy δ,
      evalInSet (constructibleHierarchy δ) ![R,
        α] Empty.elim localConstructibleWellOrderFormula := by
  obtain ⟨hR, hEval⟩ :=
    evalInSet_localConstructibleWellOrderFormula_actualValue_of_boundingClosed_limit hδ hClosed
      hα hαM
  exact ⟨constructibleWellOrder α, hR, hEval⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleOrderCofinalClosure -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every definable ordinal-valued class function has arbitrarily late
strictly closed nonzero limit ordinals. Native finite assignments reuse
the existing choice-free Collection/Replacement closure construction. -/
theorem exists_ordinal_function_closed_limit (F : V → V)
    (hF : ℒₛₑₜ-function₁[V] F)
    (hOrd : ∀ α : V, IsOrdinal α → IsOrdinal (F α))
    {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ ∀ γ ∈ δ, F γ ∈ δ := by
  let := hF
  let G : V → V → V := fun _ t ↦ F (t ‘ (0 : V))
  have hG : ℒₛₑₜ-function₂[V] G :=
    Language.DefinableFunction₁.comp (F := F)
      (Language.DefinableFunction₂.comp (F := value)
        (Language.DefinableFunction.projection 1) (Language.DefinableFunction.const (0 : V)))
  obtain ⟨δ, hδ, hβδ, _hEmpty, hClosed⟩ :=
    exists_cumulativeHierarchy_family_function_closed_limit G hG ({0} : V) ∅ hβ
  refine ⟨δ, hδ, hβδ, ?_⟩
  intro γ hγ
  let e : Fin 1 → V := ![γ]
  have he : ∀ i, e i ∈ cumulativeHierarchy δ :=
    Fin.cases (ordinal_subset_cumulativeHierarchy hδ.1 γ hγ) (fun i ↦ Fin.elim0 i)
  let t := quoteInternalAssignment (cumulativeHierarchy δ) e
  have ht : t ∈ internalFiniteAssignments (cumulativeHierarchy δ) :=
    (quoteInternalAssignment_valid e he).mem_internalFiniteAssignments
  have hValue : t ‘ (0 : V) = γ := quoteInternalAssignment_value e he (0 : Fin 1)
  have hIn := hClosed (0 : V) (by simp) t ht
  change F (t ‘ (0 : V)) ∈ cumulativeHierarchy δ at hIn
  rw [hValue] at hIn
  have hRank := (mem_cumulativeHierarchy_iff_rank_lt hδ.1).mp hIn
  rwa [rank_ordinal (hOrd γ (hδ.1.of_mem hγ))] at hRank

/-- The sufficient working-bound closure condition is available
arbitrarily high; it is not an extra large-cardinal or choice assumption. -/
theorem exists_constructibleOrderBoundingClosed_limit {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧
      ∀ γ ∈ δ, constructibleOrderBoundingStage γ ∈ δ :=
  exists_ordinal_function_closed_limit constructibleOrderBoundingStage
    constructibleOrderBoundingStage.definable
    (fun _ hα ↦ (constructibleOrderBoundingStage_isLimit hα).1) hβ

/-- A set of constructible parameters can be retained while taking an
arbitrarily late working-bound-closed limit stage. -/
theorem exists_constructibleOrderBoundingClosed_limit_of_subset
    (X : V) (hX : ∀ x ∈ X, IsConstructible x) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ constructibleHierarchy δ ∧
      ∀ γ ∈ δ, constructibleOrderBoundingStage γ ∈ δ := by
  obtain ⟨α, hα, hXα⟩ := exists_constructibleHierarchy_stage_of_subset hX
  have hMax : IsOrdinal (α ∪ β) := by let := hα; let := hβ; exact IsOrdinal.union
  obtain ⟨δ, hδ, hMaxδ, hClosed⟩ :=
    exists_constructibleOrderBoundingClosed_limit hMax
  have hSub : α ∪ β ⊆ δ := hδ.1.transitive _ hMaxδ
  have hβδ : β ∈ δ := by
    let := hβ
    let := hMax
    rcases (IsOrdinal.subset_iff (α := β) (β := α ∪ β)).mp
      (subset_union_right α β) with h | h
    · exact h.symm ▸ hMaxδ
    · exact hδ.1.transitive _ hMaxδ β h
  refine ⟨δ, hδ, hβδ, ?_, hClosed⟩
  exact subset_trans hXα (constructibleHierarchy_mono hα hδ.1
    (subset_trans (subset_union_left α β) hSub))

/-- Actual canonical outputs and their fixed local graph witnesses occur
at arbitrarily late limit stages containing any specified constructible
parameters. Existence is supplied by the genuine ordinal stage bound. -/
theorem exists_constructibleWellOrder_actualValue_limit_of_subset
    (X : V) (hX : ∀ x ∈ X, IsConstructible x) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ constructibleHierarchy δ ∧
      ∀ α : V, IsOrdinal α → α ∈ constructibleHierarchy δ →
        constructibleWellOrder α ∈ constructibleHierarchy δ ∧
          evalInSet (constructibleHierarchy δ) ![constructibleWellOrder α, α]
            Empty.elim localConstructibleWellOrderFormula := by
  obtain ⟨δ, hδ, hβδ, hXδ, hClosed⟩ :=
    exists_constructibleOrderBoundingClosed_limit_of_subset X hX hβ
  exact ⟨δ, hδ, hβδ, hXδ, fun _ hα hαM ↦
    evalInSet_localConstructibleWellOrderFormula_actualValue_of_boundingClosed_limit
      hδ hClosed hα hαM⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleOrderLimitInduction -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- At a native finite stage the canonical relation is hereditarily finite:
its carrier is HF and the relation is a subset of the square of the carrier. -/
theorem constructibleWellOrder_mem_hf_of_mem_omega {a : V} (ha : a ∈ (ω : V)) :
    constructibleWellOrder a ∈ cumulativeHierarchy (ω : V) := by
  have hA : constructibleHierarchy a ∈ cumulativeHierarchy (ω : V) := by
    rw [constructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega ha]
    exact cumulativeHierarchy_mem_of_mem IsOrdinal.ω ha
  exact isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy hA hA)
    (constructibleWellOrder_isWellOrderOn (IsOrdinal.nat ha)).1.subset_prod

/-- The only nonformal step in sharp admission is passing from an infinite
stage to its successor strictly inside the same later limit. At limit indices
one instead works over the index itself, so the next Def stage still fits. -/
theorem constructibleWellOrder_mem_laterLimit_of_succStep
    (hStep : ∀ {a δ : V}, IsOrdinal a → IsLimitOrdinal δ → a ∈ δ →
      (ω : V) ⊆ constructibleHierarchy a → constructibleWellOrder a ∈ constructibleHierarchy δ →
      constructibleWellOrder (succ a) ∈ constructibleHierarchy δ)
    {a δ : V} (hδ : IsLimitOrdinal δ) (haδ : a ∈ δ) :
    constructibleWellOrder a ∈ constructibleHierarchy δ := by
  have hAll : ∀ a : Ordinal V, ∀ δ : V, IsLimitOrdinal δ → a.val ∈ δ →
      constructibleWellOrder a.val ∈ constructibleHierarchy δ := by
    apply transfinite_induction (P := fun a : V ↦ ∀ δ : V, IsLimitOrdinal δ → a ∈ δ →
      constructibleWellOrder a ∈ constructibleHierarchy δ) (by zdef)
    intro a ih θ hθ haθ
    by_cases hFin : a.val ∈ (ω : V)
    · exact mem_constructibleHierarchy_limit_of_hf hθ (constructibleWellOrder_mem_hf_of_mem_omega
      hFin)
    by_cases hSucc : ∃ b, a.val = succ b
    · obtain ⟨b, hb⟩ := hSucc
      have hba : b ∈ a.val := hb.symm ▸ mem_succ_self b
      let : IsOrdinal b := a.ordinal.of_mem hba
      have hbθ := hθ.1.transitive _ haθ _ hba
      have hωb : (ω : V) ⊆ b := by
        rcases IsOrdinal.mem_trichotomy (α := ω) (β := b) with h | h | h
        · exact (a.ordinal.of_mem hba).transitive _ h
        · exact h ▸ subset_refl _
        · exact (hFin (hb.symm ▸ ω_succ_closed h)).elim
      rw [hb]
      exact hStep inferInstance hθ hbθ (subset_trans hωb (ordinal_subset_constructibleHierarchy
        inferInstance))
        (ih ⟨b, inferInstance⟩ (Ordinal.lt_def.mpr hba) θ hθ hbθ)
    · have hLim : IsLimitOrdinal a.val :=
        ⟨a.ordinal, fun h ↦ hFin (h.symm ▸ zero_mem_ω), fun β hβ ↦ by
          let := a.ordinal
          let := (a.ordinal.of_mem hβ).succ
          rcases IsOrdinal.mem_trichotomy (α := succ β) (β := a.val) with h | h | h
          · exact h
          · exact (hSucc ⟨β, h.symm⟩).elim
          · rcases mem_succ_iff.mp h with rfl | hlt
            · exact (mem_irrefl _ hβ).elim
            · exact (mem_irrefl _ (a.ordinal.transitive _ hβ _ hlt)).elim⟩
      have hEarlier : ∀ b ∈ a.val, constructibleWellOrder b ∈ constructibleHierarchy a.val :=
        fun b hb ↦ ih ⟨b, a.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb) a.val hLim hb
      exact constructibleHierarchy_subset_of_mem hθ.1 (hθ.succ_mem haθ) _
        (constructibleWellOrder_mem_constructibleHierarchy_succ_limit hLim hEarlier)
  exact hAll ⟨a, hδ.1.of_mem haδ⟩ δ hδ haδ

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleLocalClassOrder -/

namespace FFL.FirstOrder.SetTheory
section
universe v

/-- A named earlier stage relation and ordinal followed by the two
endpoints. The pair test is the literal bounded relation-membership graph. -/
def localConstructibleLessBodyFormula : Semisentence ℒₛₑₜ 4 :=
  localConstructibleWellOrderFormula.subst ![#0, #1] ⋏ boundedPairMemGraph #0 #2 #3

/-- The unchanged global coherent comparison, recognized through one
actually available earlier canonical relation rather than an order history. -/
def localConstructibleLessFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ (∃¹ localConstructibleLessBodyFormula)

section Semantics
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem localClassOrderBody_eval (e : Fin 4 → V) :
    V ⊧/e localConstructibleLessBodyFormula ↔
      (IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1)) ∧
        ⟨e 2, e 3⟩ₖ ∈ e 0 := by
  have hGraph : V ⊧/e (localConstructibleWellOrderFormula.subst ![#0, #1]) ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1) := by
    rw [Semiformula.eval_substs]
    exact eval_localConstructibleWellOrderFormula _
  simp only [localConstructibleLessBodyFormula, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, hGraph, eval_boundedPairMemGraph_iff, Semiterm.val_bvar]

theorem eval_localConstructibleLessFormula (e : Fin 2 → V) :
    V ⊧/e localConstructibleLessFormula ↔ constructibleLess (e 0) (e 1) := by
  simp only [localConstructibleLessFormula, Semiformula.eval_ex]
  constructor
  · rintro ⟨α, R, h⟩
    obtain ⟨⟨hα, hR⟩, hPair⟩ := (localClassOrderBody_eval (R :> α :> e)).mp h
    change IsOrdinal α at hα
    change R = constructibleWellOrder α at hR
    change ⟨e 0, e 1⟩ₖ ∈ R at hPair
    exact ⟨α, hα, hR ▸ hPair⟩
  · rintro ⟨α, hα, hPair⟩
    refine ⟨α, constructibleWellOrder α, ?_⟩
    exact (localClassOrderBody_eval _).mpr ⟨⟨hα, rfl⟩, hPair⟩

private theorem localClassOrderBody_local {M : V}
    (hTrans : IsTransitive M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleLessBodyFormula ↔
      evalInSet M ![e 0, e 1] Empty.elim localConstructibleWellOrderFormula ∧
        ⟨e 2, e 3⟩ₖ ∈ e 0 := by
  have hGraph : evalInSet M e Empty.elim
      (localConstructibleWellOrderFormula.subst ![#0, #1]) ↔
      evalInSet M ![e 0, e 1] Empty.elim localConstructibleWellOrderFormula := by
    rw [evalInSet_closed_subst M _ _ e he]
    have hEnv : (fun i : Fin 2 ↦
        ((![#0, #1] : Fin 2 → Semiterm ℒₛₑₜ Empty 4) i).val e Empty.elim) =
        ![e 0, e 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  have hPair : evalInSet M e Empty.elim (boundedPairMemGraph #0 #2 #3) ↔
      ⟨e 2, e 3⟩ₖ ∈ e 0 :=
    ((boundedPairMemGraph_membershipBounded _ _ _).evalInSet_iff
      (fun A hA b hb ↦ hTrans.transitive A hA b hb) e Empty.elim he
      (fun i ↦ nomatch i)).trans (eval_boundedPairMemGraph_iff e Empty.elim #0 #2 #3)
  rw [localConstructibleLessBodyFormula, evalInSet_and_iff, hGraph, hPair]

/-- Local acceptance is upward sound using actual finite closure,
without an order-history witness or a local ZF model. -/
theorem evalInSet_localConstructibleLessFormula_sound {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localConstructibleLessFormula →
      constructibleLess (e 0) (e 1) := by
  intro h
  simp only [localConstructibleLessFormula, evalInSet_exs_iff] at h
  obtain ⟨α, hαM, R, hRM, hBody⟩ := h
  obtain ⟨hGraph, hPair⟩ := (localClassOrderBody_local hTrans _
    (Fin.cases hRM (Fin.cases hαM he))).mp hBody
  obtain ⟨hα, hR⟩ := evalInSet_localConstructibleWellOrderFormula_sound hTrans hM hEmpty hNext
    ![R, α] (Fin.cases hRM (Fin.cases hαM (fun i ↦ Fin.elim0 i))) hGraph
  change IsOrdinal α at hα
  change R = constructibleWellOrder α at hR
  change ⟨e 0, e 1⟩ₖ ∈ R at hPair
  exact ⟨α, hα, hR ▸ hPair⟩

/-- Strict closure under the genuine ordinal construction bound supplies
the actual earlier stage relation needed for both directions of comparison.
Named-candidate recognition alone would not supply this witness. -/
theorem evalInSet_localConstructibleLessFormula_boundingClosed_limit {δ : V}
    (hδ : IsLimitOrdinal δ)
    (hClosed : ∀ β ∈ δ, constructibleOrderBoundingStage β ∈ δ)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localConstructibleLessFormula ↔
      constructibleLess (e 0) (e 1) := by
  have hTrans := constructibleHierarchy_isTransitive hδ.1
  have hM := constructibleHierarchy_limit_godelClosed hδ
  have hEmpty : (∅ : V) ∈ constructibleHierarchy δ :=
    mem_constructibleHierarchy_limit_of_hf hδ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  constructor
  · exact evalInSet_localConstructibleLessFormula_sound hTrans hM hEmpty
      (fun _ hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) e he
  · intro hxy
    obtain ⟨β, hβδ, hy⟩ := (mem_constructibleHierarchy_limit hδ).mp (he 1)
    have hβ := hδ.1.of_mem hβδ
    have hPair := ((constructibleLess_predecessor_iff hβ hy).mp hxy).2
    have hβM := ordinal_subset_constructibleHierarchy hδ.1 β hβδ
    have hRM := constructibleWellOrder_mem_constructibleHierarchy_of_boundingClosed_limit
      hδ hClosed hβδ
    have hGraph := (evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit
      hδ ![constructibleWellOrder β, β]
      (Fin.cases hRM (Fin.cases hβM (fun i ↦ Fin.elim0 i)))).mpr ⟨hβ, rfl⟩
    simp only [localConstructibleLessFormula, evalInSet_exs_iff]
    refine ⟨β, hβM, constructibleWellOrder β, hRM, ?_⟩
    exact (localClassOrderBody_local hTrans _
      (Fin.cases hRM (Fin.cases hβM he))).mpr ⟨hGraph, hPair⟩

/-- Two bound-closed limit stages agree on every pair named in both.
This is actual comparison absoluteness and requires no local ZF instances. -/
theorem evalInSet_localConstructibleLessFormula_boundingClosed_limits_iff {δ ε : V}
    (hδ : IsLimitOrdinal δ) (hε : IsLimitOrdinal ε)
    (hδClosed : ∀ β ∈ δ, constructibleOrderBoundingStage β ∈ δ)
    (hεClosed : ∀ β ∈ ε, constructibleOrderBoundingStage β ∈ ε)
    (e : Fin 2 → V) (heδ : ∀ i, e i ∈ constructibleHierarchy δ)
    (heε : ∀ i, e i ∈ constructibleHierarchy ε) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localConstructibleLessFormula ↔
      evalInSet (constructibleHierarchy ε) e Empty.elim localConstructibleLessFormula :=
  (evalInSet_localConstructibleLessFormula_boundingClosed_limit hδ hδClosed e heδ).trans
    (evalInSet_localConstructibleLessFormula_boundingClosed_limit hε hεClosed e heε).symm

/-- Every constructible pair is compared correctly in arbitrarily late
actual limit stages. The working-bound closure and the required earlier
canonical relations are supplied by the cofinal closure construction. -/
theorem exists_limit_localConstructibleLessFormula
    {x y β : V} (hx : IsConstructible x) (hy : IsConstructible y)
    (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧
      (∀ γ ∈ δ, constructibleOrderBoundingStage γ ∈ δ) ∧
      x ∈ constructibleHierarchy δ ∧ y ∈ constructibleHierarchy δ ∧
      (evalInSet (constructibleHierarchy δ) ![x, y] Empty.elim
        localConstructibleLessFormula ↔ constructibleLess x y) := by
  have hPair : ∀ z ∈ ({x, y} : V), IsConstructible z := by
    intro z hz
    rcases (by simpa using hz : z = x ∨ z = y) with rfl | rfl
    · exact hx
    · exact hy
  obtain ⟨δ, hδ, hβδ, hSub, hClosed⟩ :=
    exists_constructibleOrderBoundingClosed_limit_of_subset ({x, y} : V) hPair hβ
  have hxδ := hSub x (by simp)
  have hyδ := hSub y (by simp)
  refine ⟨δ, hδ, hβδ, hClosed, hxδ, hyδ, ?_⟩
  exact evalInSet_localConstructibleLessFormula_boundingClosed_limit hδ hClosed ![x, y]
    (Fin.cases hxδ (Fin.cases hyδ (fun i ↦ Fin.elim0 i)))

end Semantics

theorem localConstructibleLessFormula_zfEquivalent :
    ZFFormulaEquivalent.{0, v} constructibleLessFormula localConstructibleLessFormula := by
  intro V _ _ _ e ε
  have hε : ε = Empty.elim := by funext i; exact Empty.elim i
  rw [hε, eval_constructibleLessFormula, eval_localConstructibleLessFormula]

/-- The unrestricted class comparison remains Sigma-one. No global
Delta-one claim is made for unbounded constructibility or its class order. -/
theorem localConstructibleLessFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 localConstructibleLessFormula :=
  constructibleLessFormula_sigmaOne.of_equivalent localConstructibleLessFormula_zfEquivalent

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleOrderAtEveryLimit -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The actual Def successor is admitted strictly below the working limit.
Only the old order is named: its seed expansion is formed inside that limit. -/
theorem godelDefinablePowerSetOrder_mem_laterLimit {α δ Q : V}
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hQ : IsWellOrderOn Q (constructibleHierarchy α)) (hQδ : Q ∈ constructibleHierarchy δ) :
    godelDefinablePowerSetOrder Q (constructibleHierarchy α) ∈ constructibleHierarchy δ := by
  have hA := constructibleHierarchy_mem_of_mem hδ.1 hαδ
  have hClosed := constructibleHierarchy_limit_godelClosed hδ
  have hSeed : godelOrderingSeedOrder Q (constructibleHierarchy α) ∈ constructibleHierarchy δ :=
    hClosed.localOrderedUnion hQδ hA
      (mem_constructibleHierarchy_limit_of_hf hδ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy)
      (hClosed.singleton hA)
  obtain ⟨β, hβδ, hBound, hRβ⟩ := exists_inner_constructibleStage_above_with_param hδ
    (constructibleStageAdvance_mem_limit hδ hαδ 9) hSeed
  exact constructibleHierarchy_subset_of_mem hδ.1 (constructibleStageAdvance_mem_limit hδ hβδ 5) _
    (godelDefinablePowerSetOrder_mem_fixed_advance_five (hδ.1.of_mem hαδ) hω (hδ.1.of_mem hβδ)
      hBound hQ hRβ)

/-- Sharp admission: every strictly later limit stage already contains the
original canonical order on L_α, without any extra closure condition on δ. -/
theorem constructibleWellOrder_mem_every_laterLimit {α δ : V}
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) :
    constructibleWellOrder α ∈ constructibleHierarchy δ := by
  apply constructibleWellOrder_mem_laterLimit_of_succStep _ hδ hαδ
  intro a θ ha hθ haθ hω hQ
  rw [constructibleWellOrder_succ ha]
  exact godelDefinablePowerSetOrder_mem_laterLimit hθ haθ hω
    (constructibleWellOrder_isWellOrderOn ha) hQ

/-- The local graph accepts the original value, not merely an isomorphic
order or a relation on codes. -/
theorem evalInSet_localConstructibleWellOrderFormula_actualValue_limit {α δ : V}
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) :
    constructibleWellOrder α ∈ constructibleHierarchy δ ∧
      evalInSet (constructibleHierarchy δ) ![constructibleWellOrder α,
        α] Empty.elim localConstructibleWellOrderFormula := by
  have hOrder := constructibleWellOrder_mem_every_laterLimit hδ hαδ
  have hα := ordinal_subset_constructibleHierarchy hδ.1 α hαδ
  exact ⟨hOrder, (evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit hδ _
    (Fin.cases hOrder (Fin.cases hα (fun i ↦ Fin.elim0 i)))).mpr ⟨hδ.1.of_mem hαδ, rfl⟩⟩

/-- Totality and uniqueness for every ordinal of every limit L stage. -/
theorem existsUnique_evalInSet_localConstructibleWellOrderFormula_limit {α δ : V}
    (hδ : IsLimitOrdinal δ) (hα : IsOrdinal α) (hαM : α ∈ constructibleHierarchy δ) :
    ∃! R : V, R ∈ constructibleHierarchy δ ∧
      evalInSet (constructibleHierarchy δ) ![R,
        α] Empty.elim localConstructibleWellOrderFormula := by
  obtain ⟨hR, hAccept⟩ := evalInSet_localConstructibleWellOrderFormula_actualValue_limit hδ
    ((ordinal_mem_constructibleHierarchy_iff hδ.1 hα).mp hαM)
  refine ⟨constructibleWellOrder α, ⟨hR, hAccept⟩, ?_⟩
  rintro R ⟨hRM, h⟩
  exact ((evalInSet_localConstructibleWellOrderFormula_constructibleHierarchy_limit hδ _
    (Fin.cases hRM (Fin.cases hαM (fun i ↦ Fin.elim0 i)))).mp h).2

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleClassOrderAtEveryLimit -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Any actual earlier stage order can witness the class comparison directly.
No assumption about an entire order history, or any ZF axiom in M, is used. -/
private theorem localConstructibleLess_of_stage {M R α : V} (hM : IsTransitive M)
    (hα : α ∈ M) (hR : R ∈ M) (e : Fin 2 → V) (he : ∀ i, e i ∈ M)
    (hGraph : evalInSet M ![R, α] Empty.elim localConstructibleWellOrderFormula)
    (hPair : (⟨e 0, e 1⟩ₖ : V) ∈ R) :
    evalInSet M e Empty.elim localConstructibleLessFormula := by
  simp only [localConstructibleLessFormula, evalInSet_exs_iff]
  refine ⟨α, hα, R, hR, ?_⟩
  let v : Fin 4 → V := R :> α :> e
  have hv : ∀ i, v i ∈ M := Fin.cases hR (Fin.cases hα he)
  rw [localConstructibleLessBodyFormula, evalInSet_and_iff]
  constructor
  · rw [evalInSet_closed_subst M _ _ v hv]
    have hEnv : (fun i : Fin 2 ↦ ((![#0, #1] : Fin 2 → Semiterm ℒₛₑₜ Empty 4) i).val v Empty.elim) =
        ![R, α] := by funext i; fin_cases i <;> rfl
    rwa [hEnv]
  · apply ((boundedPairMemGraph_membershipBounded _ _ _).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) v Empty.elim hv (fun i ↦ nomatch i)).mpr
    exact (eval_boundedPairMemGraph_iff v Empty.elim #0 #2 #3).mpr hPair

/-- Every limit stage compares its own elements by the unchanged coherent
class well-order. There is no additional closure-ordinal or Choice hypothesis. -/
theorem evalInSet_localConstructibleLessFormula_every_limit {δ : V} (hδ : IsLimitOrdinal δ)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localConstructibleLessFormula ↔
      constructibleLess (e 0) (e 1) := by
  have hM := constructibleHierarchy_isTransitive hδ.1
  constructor
  · exact evalInSet_localConstructibleLessFormula_sound hM
      (constructibleHierarchy_limit_godelClosed hδ)
      (mem_constructibleHierarchy_limit_of_hf hδ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy)
      (fun _ hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) e he
  · intro hxy
    obtain ⟨a, ha, hy⟩ := (mem_constructibleHierarchy_limit hδ).mp (he 1)
    obtain ⟨hR, hGraph⟩ := evalInSet_localConstructibleWellOrderFormula_actualValue_limit hδ ha
    exact localConstructibleLess_of_stage hM (ordinal_subset_constructibleHierarchy hδ.1 a ha)
      hR e he hGraph ((constructibleLess_predecessor_iff (hδ.1.of_mem ha) hy).mp hxy).2

/-- The two limit stages need not be adjacent or satisfy any agreement
hypothesis beyond containing the two elements being compared. -/
theorem evalInSet_localConstructibleLessFormula_every_limits_iff {δ ε : V}
    (hδ : IsLimitOrdinal δ) (hε : IsLimitOrdinal ε)
    (e : Fin 2 → V) (heδ : ∀ i, e i ∈ constructibleHierarchy δ)
    (heε : ∀ i, e i ∈ constructibleHierarchy ε) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localConstructibleLessFormula ↔
      evalInSet (constructibleHierarchy ε) e Empty.elim localConstructibleLessFormula :=
  (evalInSet_localConstructibleLessFormula_every_limit hδ e heδ).trans
    (evalInSet_localConstructibleLessFormula_every_limit hε e heε).symm

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleOrderClosedCarrier -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The original stage order, not a copy on syntax, already belongs to
any transitive Gödel-closed carrier containing the successive L stages
at its own ordinals. The ambient carrier need not itself be an L stage. -/
theorem constructibleWellOrder_mem_of_stageClosed_carrier {M α : V} (hM : IsTransitive M)
    (hG : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hL : ∀ γ ∈ M, IsOrdinal γ → constructibleHierarchy γ ∈ M)
    (hα : IsOrdinal α) (hαM : α ∈ M) : constructibleWellOrder α ∈ M := by
  have hθ := hM.ordinalPart_isLimit_of_godelClosed hG ⟨α, hαM⟩
  exact hM.constructibleHierarchy_ordinalPart_subset hθ hL _
    (constructibleWellOrder_mem_every_laterLimit hθ (mem_ordinalPart.mpr ⟨hαM, hα⟩))

/-- Every named ordinal in such a structure has its actual order as a
locally accepted output; no bounding-stage closure or supplied
order history is required. -/
theorem evalInSet_localConstructibleWellOrderFormula_actualValue_of_stageClosed {M α : V}
    (hM : IsTransitive M) (hG : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (hL : ∀ γ ∈ M, IsOrdinal γ → constructibleHierarchy γ ∈ M)
    (hα : IsOrdinal α) (hαM : α ∈ M) :
    constructibleWellOrder α ∈ M ∧
      evalInSet M ![constructibleWellOrder α, α] Empty.elim localConstructibleWellOrderFormula := by
  have hR := constructibleWellOrder_mem_of_stageClosed_carrier hM hG hL hα hαM
  exact ⟨hR, (evalInSet_localConstructibleWellOrderFormula_stageClosed hM hG hNext hL _
    (Fin.cases hR (Fin.cases hαM (fun i ↦ Fin.elim0 i)))).mpr ⟨hα, rfl⟩⟩

/-- The local graph is single-valued and has exactly the ordinals of M
as its domain. Existence is from genuine membership, not named-input
correctness alone. -/
theorem existsUnique_evalInSet_localConstructibleWellOrderFormula_iff_stageClosed {M α : V}
    (hM : IsTransitive M) (hG : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (hL : ∀ γ ∈ M, IsOrdinal γ → constructibleHierarchy γ ∈ M) (hαM : α ∈ M) :
    (∃! R : V, R ∈ M ∧ evalInSet M ![R, α] Empty.elim localConstructibleWellOrderFormula) ↔
      IsOrdinal α := by
  have hNamed (R : V) (hR : R ∈ M) :=
    evalInSet_localConstructibleWellOrderFormula_stageClosed hM hG hNext hL ![R, α]
      (Fin.cases hR (Fin.cases hαM (fun i ↦ Fin.elim0 i)))
  constructor
  · rintro ⟨R, ⟨hR, hCheck⟩, _⟩
    exact ((hNamed R hR).mp hCheck).1
  · intro hα
    exact ⟨constructibleWellOrder α,
      evalInSet_localConstructibleWellOrderFormula_actualValue_of_stageClosed hM hG hNext hL hα hαM,
      fun R h ↦ ((hNamed R h.1).mp h.2).2⟩

end
end FFL.FirstOrder.SetTheory
