module

public import Foundation.FirstOrder.SetTheory.Constructible.BodyCertificates
public import Foundation.FirstOrder.SetTheory.Constructible.DeterministicBodies
public import Foundation.FirstOrder.SetTheory.Constructible.EnumeratorCertificates
public import Foundation.FirstOrder.SetTheory.Constructible.EnumeratorGraphs
public import Foundation.FirstOrder.SetTheory.Constructible.GodelCompilation
public import Foundation.FirstOrder.SetTheory.Constructible.GodelReindexing
public import Foundation.FirstOrder.SetTheory.Constructible.GodelWellOrder
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelClosure
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelEval
public import Foundation.FirstOrder.SetTheory.Constructible.TruthVerification
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Mathlib.Tactic.FinCases

/-!
# Internal Gödel Compilation Equality and Finite Query Graphs

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalGodelExpressionCallHistory -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Flat call records store native expression, query state and actual output.
They are set elements; neither histories nor their rows are Lean functions. -/
noncomputable def internalGodelExpressionCall (c n t p y : V) : V :=
  ⟨c, ⟨internalGodelBodyCompileState n t p, y⟩ₖ⟩ₖ

instance internalGodelExpressionCall.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalGodelExpressionCall (V := V)) := by
  unfold internalGodelExpressionCall
  exact Language.DefinableFunction₂.comp (F := kpair) (.projection 0)
    (Language.DefinableFunction₂.comp (F := kpair)
      (Language.DefinableFunction₃.comp (F := internalGodelBodyCompileState)
        (.projection 1) (.projection 2) (.projection 3)) (.projection 4))

theorem internalGodelExpressionCall_inj {c n t p y c' n' t' p' y' : V} :
    internalGodelExpressionCall c n t p y = internalGodelExpressionCall c' n' t' p' y' ↔
      c = c' ∧ n = n' ∧ t = t' ∧ p = p' ∧ y = y' := by
  simp only [internalGodelExpressionCall, internalGodelBodyCompileState, kpair_iff]
  tauto

theorem internalGodelExpressionCall_mem_cumulativeHierarchy_omega {c n t p y : V}
    (hc : c ∈ cumulativeHierarchy (ω : V)) (hn : n ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V))
    (hy : y ∈ cumulativeHierarchy (ω : V)) :
    internalGodelExpressionCall c n t p y ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hc
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (internalGodelBodyCompileState_mem_cumulativeHierarchy_omega hn ht hp) hy)

/-- The exact primitive continuation passed to the binary right child.
The actual component prefix is [right, left], hence the reversed bound map. -/
noncomputable def internalGodelCallBinaryBody (X o n p : V) : V :=
  internalGodelSuppliedBinaryBody o X (internalSetNativeContext 2 n)
    internalSetBinaryBoundArgumentMap (internalSetBoundedBodyLift 2 X n p)

instance internalGodelCallBinaryBody.definable :
    ℒₛₑₜ-function₄[V] internalGodelCallBinaryBody := by
  let := internalSetNativeContext_function_definable (V := V) 2
  let := internalSetBoundedBodyLift_function_definable (V := V) 2
  unfold internalGodelCallBinaryBody
  exact Language.DefinableFunction₅.comp (F := internalGodelSuppliedBinaryBody)
    (.projection 1) (.projection 0)
    (Language.DefinableFunction₁.comp (F := internalSetNativeContext 2) (.projection 2))
    (.const (internalSetBinaryBoundArgumentMap (V := V)))
    (Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 2)
      (.projection 0) (.projection 2) (.projection 3))

noncomputable def internalGodelCallUnaryBody (X o n p : V) : V :=
  internalGodelSuppliedUnaryBody o X (succ n) (internalSetComponentArgumentMap 1)
    (internalSetBoundedBodyLift 1 X n p)

instance internalGodelCallUnaryBody.definable :
    ℒₛₑₜ-function₄[V] internalGodelCallUnaryBody := by
  let := internalSetBoundedBodyLift_function_definable (V := V) 1
  unfold internalGodelCallUnaryBody
  exact Language.DefinableFunction₅.comp (F := internalGodelSuppliedUnaryBody)
    (.projection 1) (.projection 0)
    (Language.DefinableFunction₁.comp (F := succ) (.projection 2))
    (.const (internalSetComponentArgumentMap (V := V) 1))
    (Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 1)
      (.projection 0) (.projection 2) (.projection 3))

/-- Adaptive call production: the actual right output Q is the left
continuation. This is not a static predecessor relation, and no
functionhood or uniqueness of the supplied history is assumed. -/
def IsInternalGodelExpressionCallRow (X H c n t p y : V) : Prop :=
  internalGodelBodyCompileState n t p ∈ cumulativeHierarchy (ω : V) ∧
    ((∃ i, c = internalGodelVar i ∧ y = internalSetBoundedInstantiateBody X n (t ‘ i) p) ∨
     (∃ o a b Q, o ∈ (5 : V) ∧ c = internalGodelBinary o a b ∧
       internalGodelExpressionCall b (succ n) (internalSetNativeMapLift X n 1 t)
         (internalGodelCallBinaryBody X o n p) Q ∈ H ∧
       internalGodelExpressionCall a n t Q y ∈ H) ∨
     (∃ o a, o ∈ (5 : V) ∧ c = internalGodelUnary o a ∧
       internalGodelExpressionCall a n t (internalGodelCallUnaryBody X o n p) y ∈ H))
theorem IsInternalGodelExpressionCallRow.definable :
    Language.Definable ℒₛₑₜ (fun w : Fin 7 → V ↦
      IsInternalGodelExpressionCallRow (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)) := by
  let : ℒₛₑₜ-relation[V] (fun a b : V ↦ a ∈ b) := by zdef
  let := internalSetBoundedInstantiateBody_function_definable (V := V)
  let := internalSetNativeMapLift_function_definable (V := V) 1
  have hState : Language.Definable ℒₛₑₜ (fun w : Fin 7 → V ↦
      internalGodelBodyCompileState (w 3) (w 4) (w 5) ∈ cumulativeHierarchy (ω : V)) := by
    exact Language.DefinableRel.comp (P := fun a b : V ↦ a ∈ b)
      (Language.DefinableFunction₃.comp (F := internalGodelBodyCompileState)
        (.projection 3) (.projection 4) (.projection 5)) (.const _)
  have hVar : Language.Definable ℒₛₑₜ (fun w : Fin 7 → V ↦
      ∃ i, w 2 = internalGodelVar i ∧
        w 6 = internalSetBoundedInstantiateBody (w 0) (w 3) ((w 4) ‘ i) (w 5)) := by
    apply Language.Definable.exs
    exact (Language.DefinableRel.comp (P := Eq) (.projection 3)
      (Language.DefinableFunction₁.comp (F := internalGodelVar) (.projection 0))).and
      (Language.DefinableRel.comp (P := Eq) (.projection 7)
        (Language.DefinableFunction₄.comp (F := internalSetBoundedInstantiateBody)
          (.projection 1) (.projection 4)
          (Language.DefinableFunction₂.comp (F := value) (.projection 5) (.projection 0))
          (.projection 6)))
  have hBinary : Language.Definable ℒₛₑₜ (fun w : Fin 7 → V ↦
      ∃ o a b Q, o ∈ (5 : V) ∧ w 2 = internalGodelBinary o a b ∧
        internalGodelExpressionCall b (succ (w 3)) (internalSetNativeMapLift (w 0) (w 3) 1 (w 4))
          (internalGodelCallBinaryBody (w 0) o (w 3) (w 5)) Q ∈ w 1 ∧
        internalGodelExpressionCall a (w 3) (w 4) Q (w 6) ∈ w 1) := by
    apply Language.Definable.exs
    apply Language.Definable.exs
    apply Language.Definable.exs
    apply Language.Definable.exs
    have hOp : Language.Definable ℒₛₑₜ (fun w : Fin 11 → V ↦ w 3 ∈ (5 : V)) := by zdef
    have hCode := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := Eq) (.projection (6 : Fin 11))
      (Language.DefinableFunction₃.comp (F := internalGodelBinary (V := V))
        (.projection 3) (.projection 2) (.projection 1))
    have hRight := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := fun a b : V ↦ a ∈ b)
      (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
        (.projection (1 : Fin 11)) (Language.DefinableFunction₁.comp (F := succ) (.projection 7))
        (Language.DefinableFunction₃.comp (F := fun X n t ↦ internalSetNativeMapLift X n 1 t)
          (.projection 4) (.projection 7) (.projection 8))
        (Language.DefinableFunction₄.comp (F := internalGodelCallBinaryBody)
          (.projection 4) (.projection 3) (.projection 7) (.projection 9)) (.projection 0))
      (.projection 5)
    have hLeft := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := fun a b : V ↦ a ∈ b)
      (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
        (.projection (2 : Fin 11)) (.projection 7) (.projection 8) (.projection 0) (.projection 10))
      (.projection 5)
    exact hOp.and (hCode.and (hRight.and hLeft))
  have hUnary : Language.Definable ℒₛₑₜ (fun w : Fin 7 → V ↦
      ∃ o a, o ∈ (5 : V) ∧ w 2 = internalGodelUnary o a ∧
        internalGodelExpressionCall a (w 3) (w 4)
          (internalGodelCallUnaryBody (w 0) o (w 3) (w 5)) (w 6) ∈ w 1) := by
    apply Language.Definable.exs
    apply Language.Definable.exs
    have hOp : Language.Definable ℒₛₑₜ (fun w : Fin 9 → V ↦ w 1 ∈ (5 : V)) := by zdef
    have hCode := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := Eq) (.projection (4 : Fin 9))
      (Language.DefinableFunction₂.comp (F := internalGodelUnary (V :=
        V)) (.projection 1) (.projection 0))
    have hChild := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := fun a b : V ↦ a ∈ b)
      (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
        (.projection (0 : Fin 9)) (.projection 5) (.projection 6)
        (Language.DefinableFunction₄.comp (F := internalGodelCallUnaryBody)
          (.projection 2) (.projection 1) (.projection 5) (.projection 7)) (.projection 8))
      (.projection 3)
    exact hOp.and (hCode.and hChild)
  exact hState.and (hVar.or (hBinary.or hUnary))

theorem internalGodelExpressionCallRow_mono {X H K c n t p y : V}
    (hHK : H ⊆ K) (h : IsInternalGodelExpressionCallRow X H c n t p y) :
    IsInternalGodelExpressionCallRow X K c n t p y := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with h | h | h
  · exact Or.inl h
  · obtain ⟨o, a, b, Q, ho, hc, hR, hL⟩ := h
    exact Or.inr (Or.inl ⟨o, a, b, Q, ho, hc, hHK _ hR, hHK _ hL⟩)
  · obtain ⟨o, a, ho, hc, hA⟩ := h
    exact Or.inr (Or.inr ⟨o, a, ho, hc, hHK _ hA⟩)

def IsInternalGodelExpressionCallHistory (X H : V) : Prop :=
  ∀ r ∈ H, ∃ c n t p y, r = internalGodelExpressionCall c n t p y ∧
    IsInternalGodelExpressionCallRow X H c n t p y

instance IsInternalGodelExpressionCallHistory.definable :
    ℒₛₑₜ-relation[V] IsInternalGodelExpressionCallHistory := by
  unfold IsInternalGodelExpressionCallHistory
  apply Language.Definable.all
  apply Language.Definable.imp
  · zdef
  · have hEq : Language.Definable ℒₛₑₜ (fun w : Fin 8 → V ↦
        w 5 = internalGodelExpressionCall (w 4) (w 3) (w 2) (w 1) (w 0)) :=
      Language.DefinableRel.comp (P := Eq) (.projection 5)
        (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
          (.projection 4) (.projection 3) (.projection 2) (.projection 1) (.projection 0))
    have hRow := Language.Definable.retraction (IsInternalGodelExpressionCallRow.definable (V := V))
      (![6, 7, 4, 3, 2, 1, 0] : Fin 7 → Fin 8)
    exact (hEq.and hRow).exs.exs.exs.exs.exs

theorem internalGodelExpressionCallHistory_row {X H c n t p y : V}
    (hH : IsInternalGodelExpressionCallHistory X H)
    (hCall : internalGodelExpressionCall c n t p y ∈ H) :
    IsInternalGodelExpressionCallRow X H c n t p y := by
  obtain ⟨c', n', t', p', y', he, hRow⟩ := hH _ hCall
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := internalGodelExpressionCall_inj.mp he
  exact hRow

/-- Native rank induction proves every stored output exact, including when
multiple records name the same call. No functionhood assumption is needed. -/
theorem internalGodelExpressionCallHistory_value_eq {X H c n t p y : V}
    (hH : IsInternalGodelExpressionCallHistory X H)
    (hCall : internalGodelExpressionCall c n t p y ∈ H) :
    y = internalGodelBodyCompile X c n t p := by
  let : ℒₛₑₜ-relation[V] (fun a b : V ↦ a ∈ b) := by zdef
  have hMotive : ℒₛₑₜ-predicate[V] (fun c ↦ ∀ n t p y,
      internalGodelExpressionCall c n t p y ∈ H →
        y = internalGodelBodyCompile X c n t p) := by
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    exact (Language.DefinableRel.comp (P := fun a b : V ↦ a ∈ b)
      (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
        (.projection 4) (.projection 3) (.projection 2) (.projection 1) (.projection 0))
      (.const H)).imp
      (Language.DefinableRel.comp (P := Eq) (.projection 0)
        (Language.DefinableFunction₅.comp (F := internalGodelBodyCompile)
          (.const X) (.projection 4) (.projection 3) (.projection 2) (.projection 1)))
  have hAll : ∀ c : V, True → ∀ n t p y,
      internalGodelExpressionCall c n t p y ∈ H → y = internalGodelBodyCompile X c n t p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ ∀ n t p y, internalGodelExpressionCall c n t p y ∈ H →
        y = internalGodelBodyCompile X c n t p) hMotive
    intro c _ ih n t p y hCall
    obtain ⟨hState, hVar | hBinary | hUnary⟩ := internalGodelExpressionCallHistory_row hH hCall
    · obtain ⟨i, rfl, hy⟩ := hVar
      rw [internalGodelBodyCompile_var X i n t p hState]
      exact hy
    · obtain ⟨o, a, b, Q, _ho, rfl, hRight, hLeft⟩ := hBinary
      have hQ := ih b trivial (rank_lt_internalGodelBinary_right o a b) _ _ _ _ hRight
      have hy := ih a trivial (rank_lt_internalGodelBinary_left o a b) _ _ _ _ hLeft
      rw [internalGodelBodyCompile_binary X o a b n t p hState]
      exact hy.trans (congrArg (internalGodelBodyCompile X a n t) hQ)
    · obtain ⟨o, a, _ho, rfl, hChild⟩ := hUnary
      rw [internalGodelBodyCompile_unary X o a n t p hState]
      exact ih a trivial (rank_lt_internalGodelUnary o a) _ _ _ _ hChild
  exact hAll c trivial n t p y hCall

/-- Every row retains the original input arity k, its own lifted native
context, a typed argument map and a bounded continuation. -/
def IsInternalGodelExpressionTypedCallHistory (k X H : V) : Prop :=
  ∀ r ∈ H, ∃ c n t p y, r = internalGodelExpressionCall c n t p y ∧
    IsInternalGodelExpressionCallRow X H c n t p y ∧
    IsInternalGodelExpression k c ∧ t ∈ internalSetTerms X n ^ k ∧
    IsInternalBoundedFormula X (succ n) p

instance IsInternalGodelExpressionTypedCallHistory.definable :
    ℒₛₑₜ-relation₃[V] IsInternalGodelExpressionTypedCallHistory := by
  unfold IsInternalGodelExpressionTypedCallHistory
  apply Language.Definable.all
  apply Language.Definable.imp
  · zdef
  · have hEq : Language.Definable ℒₛₑₜ (fun w : Fin 9 → V ↦
        w 5 = internalGodelExpressionCall (w 4) (w 3) (w 2) (w 1) (w 0)) :=
      Language.DefinableRel.comp (P := Eq) (.projection 5)
        (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
          (.projection 4) (.projection 3) (.projection 2) (.projection 1) (.projection 0))
    have hRow := Language.Definable.retraction (IsInternalGodelExpressionCallRow.definable (V := V))
      (![7, 8, 4, 3, 2, 1, 0] : Fin 7 → Fin 9)
    have hc : Language.Definable ℒₛₑₜ (fun w : Fin 9 → V ↦
        IsInternalGodelExpression (w 6) (w 4)) :=
      Language.DefinableRel.comp (P := IsInternalGodelExpression) (.projection 6) (.projection 4)
    have ht : Language.Definable ℒₛₑₜ (fun w : Fin 9 → V ↦
        w 2 ∈ internalSetTerms (w 7) (w 3) ^ (w 6)) := by zdef
    have hp : Language.Definable ℒₛₑₜ (fun w : Fin 9 → V ↦
        IsInternalBoundedFormula (w 7) (succ (w 3)) (w 1)) :=
      Language.DefinableRel₃.comp (P := IsInternalBoundedFormula) (.projection 7)
        (Language.DefinableFunction₁.comp (F := succ) (.projection 3)) (.projection 1)
    exact (hEq.and (hRow.and (hc.and (ht.and hp)))).exs.exs.exs.exs.exs

theorem internalGodelExpressionTypedCallHistory_history {k X H : V}
    (hH : IsInternalGodelExpressionTypedCallHistory k X H) :
    IsInternalGodelExpressionCallHistory X H := by
  intro r hr
  obtain ⟨c, n, t, p, y, he, hRow, _⟩ := hH r hr
  exact ⟨c, n, t, p, y, he, hRow⟩

theorem internalGodelExpressionTypedCallHistory_row {k X H c n t p y : V}
    (hH : IsInternalGodelExpressionTypedCallHistory k X H)
    (hCall : internalGodelExpressionCall c n t p y ∈ H) :
    IsInternalGodelExpressionCallRow X H c n t p y ∧
      IsInternalGodelExpression k c ∧ t ∈ internalSetTerms X n ^ k ∧
      IsInternalBoundedFormula X (succ n) p := by
  obtain ⟨c', n', t', p', y', he, hRow⟩ := hH _ hCall
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := internalGodelExpressionCall_inj.mp he
  exact hRow

theorem internalGodelExpressionTypedCallHistory_empty (k X : V) :
    IsInternalGodelExpressionTypedCallHistory k X (∅ : V) := by
  intro r hr
  exact (not_mem_empty hr).elim

theorem internalGodelExpressionTypedCallHistory_union {k X H K : V}
    (hH : IsInternalGodelExpressionTypedCallHistory k X H)
    (hK : IsInternalGodelExpressionTypedCallHistory k X K) :
    IsInternalGodelExpressionTypedCallHistory k X (H ∪ K) := by
  intro r hr
  rcases mem_union_iff.mp hr with hr | hr
  · obtain ⟨c, n, t, p, y, he, hRow, hc, ht, hp⟩ := hH _ hr
    exact ⟨c, n, t, p, y, he, internalGodelExpressionCallRow_mono
      (fun x hx ↦ mem_union_iff.mpr (Or.inl hx)) hRow, hc, ht, hp⟩
  · obtain ⟨c, n, t, p, y, he, hRow, hc, ht, hp⟩ := hK _ hr
    exact ⟨c, n, t, p, y, he, internalGodelExpressionCallRow_mono
      (fun x hx ↦ mem_union_iff.mpr (Or.inr hx)) hRow, hc, ht, hp⟩

theorem internalGodelExpressionTypedCallHistory_insert {k X H c n t p y : V}
    (hH : IsInternalGodelExpressionTypedCallHistory k X H)
    (hRow : IsInternalGodelExpressionCallRow X H c n t p y)
    (hc : IsInternalGodelExpression k c) (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalGodelExpressionTypedCallHistory k X
      (insert (internalGodelExpressionCall c n t p y) H) := by
  have hMono : H ⊆ insert (internalGodelExpressionCall c n t p y) H :=
    fun r hr ↦ mem_insert.mpr (Or.inr hr)
  intro r hr
  rcases mem_insert.mp hr with rfl | hr
  · exact ⟨c, n, t, p, y, rfl, internalGodelExpressionCallRow_mono hMono hRow, hc, ht, hp⟩
  · obtain ⟨a, m, u, q, z, he, hA, hc, ht, hp⟩ := hH _ hr
    exact ⟨a, m, u, q, z, he, internalGodelExpressionCallRow_mono hMono hA, hc, ht, hp⟩

theorem internalGodelExpression_mem_cumulativeHierarchy_omega {k c : V}
    (hc : IsInternalGodelExpression k c) : c ∈ cumulativeHierarchy (ω : V) := by
  apply IsInternalGodelExpression.induction (fun _ c ↦ c ∈ cumulativeHierarchy (ω : V))
    (by zdef) ?_ ?_ ?_ hc
  · intro k i hk hi
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0))
      (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive k hk i hi))
  · intro k o a b ho _ha _hb hA hB
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1))
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega
          (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho))
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hA hB))
  · intro k o a ho _ha hA
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 2))
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega
          (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho)) hA)

theorem internalGodelExpressionCall_mem_cumulativeHierarchy_omega_of_typed {k c X n t p : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    internalGodelExpressionCall c n t p (internalGodelBodyCompile X c n t p) ∈
      cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (internalGodelExpression_mem_cumulativeHierarchy_omega hc)
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (internalGodelBodyCompileState_mem_of_typed hc.arity_mem_omega hX ht hp)
      (internalGodelBodyCompile_mem_cumulativeHierarchy_omega hc hX ht hp))

private def callHistoriesExist (k c : V) : Prop :=
  ∀ X n t p : V, X ∈ cumulativeHierarchy (ω : V) →
    t ∈ internalSetTerms X n ^ k → IsInternalBoundedFormula X (succ n) p →
    ∃ H ∈ cumulativeHierarchy (ω : V), IsInternalGodelExpressionTypedCallHistory k X H ∧
      internalGodelExpressionCall c n t p (internalGodelBodyCompile X c n t p) ∈ H

private theorem callHistoriesExist_definable :
    ℒₛₑₜ-relation[V] (callHistoriesExist (V := V)) := by
  let : ℒₛₑₜ-relation[V] (fun a b : V ↦ a ∈ b) := by zdef
  unfold callHistoriesExist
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
      · apply Language.Definable.exs
        have hHF : Language.Definable ℒₛₑₜ (fun w : Fin 7 → V ↦
            w 0 ∈ cumulativeHierarchy (ω : V)) := by zdef
        have hHistory := Language.DefinableRel₃.comp (L := ℒₛₑₜ)
          (P := IsInternalGodelExpressionTypedCallHistory (V := V))
          (.projection (5 : Fin 7)) (.projection 4) (.projection 0)
        have hRecord := Language.DefinableRel.comp (L := ℒₛₑₜ) (P := fun a b : V ↦ a ∈ b)
          (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
            (.projection (6 : Fin 7)) (.projection 3) (.projection 2) (.projection 1)
            (Language.DefinableFunction₅.comp (F := internalGodelBodyCompile)
              (.projection 4) (.projection 6) (.projection 3) (.projection 2) (.projection 1)))
          (.projection 0)
        exact hHF.and (hHistory.and hRecord)

/-- Every typed native call has an HF, adaptively dependency-closed history.
All rows retain the same input arity. Native induction, not external tree
recursion or a chosen semantic syntax witness, builds the union and root. -/
theorem exists_hf_internalGodelExpressionTypedCallHistory {k c X n t p : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ H ∈ cumulativeHierarchy (ω : V), IsInternalGodelExpressionTypedCallHistory k X H ∧
      internalGodelExpressionCall c n t p (internalGodelBodyCompile X c n t p) ∈ H := by
  have hAll : callHistoriesExist k c := by
    apply IsInternalGodelExpression.induction callHistoriesExist callHistoriesExist_definable ?_
      ?_ ?_ hc
    · intro k i hk hi X n t p hX ht hp
      have hC : IsInternalGodelExpression k (internalGodelVar i) :=
        isInternalGodelExpression_var_iff.mpr ⟨hk, hi⟩
      have hState := internalGodelBodyCompileState_mem_of_typed hk hX ht hp
      have hRow : IsInternalGodelExpressionCallRow X ∅ (internalGodelVar i) n t p
          (internalGodelBodyCompile X (internalGodelVar i) n t p) :=
        ⟨hState, Or.inl ⟨i, rfl, internalGodelBodyCompile_var X i n t p hState⟩⟩
      let r := internalGodelExpressionCall (internalGodelVar i) n t p
        (internalGodelBodyCompile X (internalGodelVar i) n t p)
      refine ⟨insert r ∅, isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
        (internalGodelExpressionCall_mem_cumulativeHierarchy_omega_of_typed hC hX ht hp)
        (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)), ?_,
          mem_insert.mpr (Or.inl rfl)⟩
      exact internalGodelExpressionTypedCallHistory_insert
        (internalGodelExpressionTypedCallHistory_empty k X) hRow hC ht hp
    · intro k o a b ho ha hb ihA ihB X n t p hX ht hp
      have hn : n ∈ (ω : V) :=
        IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
      have hC : IsInternalGodelExpression k (internalGodelBinary o a b) :=
        isInternalGodelExpression_binary_iff.mpr ⟨ho, ha, hb⟩
      have hState := internalGodelBodyCompileState_mem_of_typed ha.arity_mem_omega hX ht hp
      have hP : IsInternalBoundedFormula X (succ (succ n)) (internalGodelCallBinaryBody X o n p) :=
        ((internalGodelSuppliedBinaryBody_deterministic ho).eliminates
          (internalSetBinaryBoundArgumentMap_mem_function hn)
          (internalSetBoundedBodyLift_bounded hn hp 2)).1
      have hLift := internalSetNativeMapLift_mem_function ht 1
      let P := internalGodelCallBinaryBody X o n p
      let Q := internalGodelBodyCompile X b (succ n) (internalSetNativeMapLift X n 1 t) P
      obtain ⟨B, hBHF, hB, hRight⟩ :=
        ihB X (succ n) (internalSetNativeMapLift X n 1 t) P hX hLift hP
      have hQ : IsInternalBoundedFormula X (succ n) Q :=
        internalGodelBodyCompile_bounded hb hX hLift hP
      obtain ⟨A, hAHF, hA, hLeft⟩ := ihA X n t Q hX ht hQ
      have hCombined := internalGodelExpressionTypedCallHistory_union hA hB
      have he := internalGodelBodyCompile_binary X o a b n t p hState
      have hRow : IsInternalGodelExpressionCallRow X (A ∪ B) (internalGodelBinary o a b) n t p
          (internalGodelBodyCompile X (internalGodelBinary o a b) n t p) := by
        refine ⟨hState, Or.inr (Or.inl ⟨o, a, b, Q, ho, rfl, ?_, ?_⟩)⟩
        · exact mem_union_iff.mpr (Or.inr hRight)
        · apply mem_union_iff.mpr
          apply Or.inl
          rw [he]
          exact hLeft
      let r := internalGodelExpressionCall (internalGodelBinary o a b) n t p
        (internalGodelBodyCompile X (internalGodelBinary o a b) n t p)
      refine ⟨insert r (A ∪ B), isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
        (internalGodelExpressionCall_mem_cumulativeHierarchy_omega_of_typed hC hX ht hp)
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hAHF hBHF), ?_,
        mem_insert.mpr (Or.inl rfl)⟩
      exact internalGodelExpressionTypedCallHistory_insert hCombined hRow hC ht hp
    · intro k o a ho ha ih X n t p hX ht hp
      have hn : n ∈ (ω : V) :=
        IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
      have hC : IsInternalGodelExpression k (internalGodelUnary o a) :=
        isInternalGodelExpression_unary_iff.mpr ⟨ho, ha⟩
      have hState := internalGodelBodyCompileState_mem_of_typed ha.arity_mem_omega hX ht hp
      have hP : IsInternalBoundedFormula X (succ n) (internalGodelCallUnaryBody X o n p) :=
        internalSetComponentBody_bounded (internalGodelSuppliedUnaryBody_deterministic ho) hn hp
      obtain ⟨A, hAHF, hA, hChild⟩ := ih X n t (internalGodelCallUnaryBody X o n p) hX ht hP
      have he := internalGodelBodyCompile_unary X o a n t p hState
      have hRow : IsInternalGodelExpressionCallRow X A (internalGodelUnary o a) n t p
          (internalGodelBodyCompile X (internalGodelUnary o a) n t p) := by
        refine ⟨hState, Or.inr (Or.inr ⟨o, a, ho, rfl, ?_⟩)⟩
        rw [he]
        exact hChild
      let r := internalGodelExpressionCall (internalGodelUnary o a) n t p
        (internalGodelBodyCompile X (internalGodelUnary o a) n t p)
      refine ⟨insert r A, isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
        (internalGodelExpressionCall_mem_cumulativeHierarchy_omega_of_typed hC hX ht hp) hAHF, ?_,
        mem_insert.mpr (Or.inl rfl)⟩
      exact internalGodelExpressionTypedCallHistory_insert hA hRow hC ht hp
  exact hAll X n t p hX ht hp

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelExpressionRowsBounded -/

namespace FFL.FirstOrder.SetTheory
section

/-- Variable step: an actual native index, the exact map value (even for
a raw map), and an instantiation certificate. X, H, c, n, t, p, y, C. -/
def boundedInternalGodelVariableCallRow : Semisentence ℒₛₑₜ 8 :=
  boundedWitnessBlock 3 #7
    (boundedGodelVarConstructor #5 #0 ⋏
      (boundedValueGraph #1 #7 #0 ⋏
        boundedInternalSetBodyInstantiationWitness.subst ![#9, #3, #6, #1, #8, #2]))

theorem boundedInternalGodelVariableCallRow_membershipBounded :
    IsMembershipBounded boundedInternalGodelVariableCallRow :=
  boundedWitnessBlock_membershipBounded _
    (.and (boundedGodelVarConstructor_membershipBounded _ _)
      (.and (boundedValueGraph_membershipBounded _ _ _)
        (boundedInternalSetBodyInstantiationWitness_membershipBounded.subst _)))

/-- Unary step. Use the identity component map and the one-variable
body lift, with an actual child record for the resulting continuation. -/
def boundedInternalGodelUnaryCallRow : Semisentence ℒₛₑₜ 8 :=
  boundedWitnessBlock 8 #7
    (boundedGodelNativeUnaryConstructor #10 #0 #1 ⋏
      (boundedInsertGraph #2 #11 #11 ⋏
        ((boundedInternalSetComponentArgumentMapWitness 1).subst ![#3, #15] ⋏
          ((boundedInternalSetBodyLiftWitness 1).subst ![#4, #8, #11, #13, #6] ⋏
            (boundedInternalGodelSuppliedUnaryBodyWitness.subst ![#5, #0, #8, #2, #3, #4, #7] ⋏
              boundedInternalGodelCallIn.subst ![#9, #1, #11, #12, #5, #14, #15])))))

theorem boundedInternalGodelUnaryCallRow_membershipBounded :
    IsMembershipBounded boundedInternalGodelUnaryCallRow :=
  boundedWitnessBlock_membershipBounded _
    (.and (boundedGodelNativeUnaryConstructor_membershipBounded _ _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and ((boundedInternalSetComponentArgumentMapWitness_membershipBounded 1).subst _)
          (.and ((boundedInternalSetBodyLiftWitness_membershipBounded 1).subst _)
            (.and (boundedInternalGodelSuppliedUnaryBodyWitness_membershipBounded.subst _)
              (boundedInternalGodelCallIn_membershipBounded.subst _))))))

/-- Binary step. The right record's actual output Q is the continuation
of the left record, not a value read from the reference compiler. -/
def boundedInternalGodelBinaryCallRow : Semisentence ℒₛₑₜ 8 :=
  boundedWitnessBlock 14 #7
    (boundedGodelNativeBinaryConstructor #16 #0 #1 #2 ⋏
      (boundedInsertGraph #3 #17 #17 ⋏ boundedInsertGraph #4 #3 #3 ⋏
        ((boundedInternalSetBodyLiftWitness 2).subst ![#5, #14, #17, #19, #10] ⋏
          (boundedInternalSetBinaryBoundArgumentMapWitness.subst ![#6, #11] ⋏
            (boundedInternalSetShiftMapContainerWitness.subst ![#7, #14, #17, #18, #12] ⋏
              (boundedInternalGodelSuppliedBinaryBodyWitness.subst ![#8, #0, #14, #4, #6, #5, #13] ⋏
                (boundedInternalGodelCallIn.subst ![#15, #2, #3, #7, #8, #9, #21] ⋏
                  boundedInternalGodelCallIn.subst ![#15, #1, #17, #18, #9, #20, #21])))))))

theorem boundedInternalGodelBinaryCallRow_membershipBounded :
    IsMembershipBounded boundedInternalGodelBinaryCallRow :=
  boundedWitnessBlock_membershipBounded _
    (.and (boundedGodelNativeBinaryConstructor_membershipBounded _ _ _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (.and ((boundedInternalSetBodyLiftWitness_membershipBounded 2).subst _)
            (.and (boundedInternalSetBinaryBoundArgumentMapWitness_membershipBounded.subst _)
              (.and (boundedInternalSetShiftMapContainerWitness_membershipBounded.subst _)
                (.and (boundedInternalGodelSuppliedBinaryBodyWitness_membershipBounded.subst _)
                  (.and (boundedInternalGodelCallIn_membershipBounded.subst _)
                    (boundedInternalGodelCallIn_membershipBounded.subst _)))))))))

def boundedInternalGodelCompilationCallRow : Semisentence ℒₛₑₜ 8 :=
  boundedInternalGodelVariableCallRow ⋎
    (boundedInternalGodelBinaryCallRow ⋎ boundedInternalGodelUnaryCallRow)

theorem boundedInternalGodelCompilationCallRow_membershipBounded :
    IsMembershipBounded boundedInternalGodelCompilationCallRow :=
  .or boundedInternalGodelVariableCallRow_membershipBounded
    (.or boundedInternalGodelBinaryCallRow_membershipBounded
      boundedInternalGodelUnaryCallRow_membershipBounded)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] in
private theorem compile_row_val_cons {ξ : Type*} {n j : ℕ} (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin j → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiterm.val e ε ∘ (t :> v) = (t.val e ε :> Semiterm.val e ε ∘ v) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] in
private theorem compile_row_val_empty {ξ : Type*} {n : ℕ} (e : Fin n → V) (ε : ξ → V) :
    Semiterm.val e ε ∘ (![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) = ![] :=
  Subsingleton.elim _ _

theorem eval_boundedInternalGodelVariableCallRow_iff (e : Fin 8 → V) :
    V ⊧/e boundedInternalGodelVariableCallRow ↔
      ∃ w : Fin 3 → V, (∀ i, w i ∈ e 7) ∧ e 2 = internalGodelVar (w 0) ∧
        w 1 = (e 4) ‘ (w 0) ∧
        V ⊧/![e 6, e 0, e 3, w 1, e 5, w 2] boundedInternalSetBodyInstantiationWitness := by
  simp only [boundedInternalGodelVariableCallRow, eval_boundedWitnessBlock,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedGodelVarConstructor, eval_boundedValueGraph_iff,
    Semiformula.eval_substs, compile_row_val_cons, compile_row_val_empty, Semiterm.val_bvar]
  rfl

theorem eval_boundedInternalGodelUnaryCallRow_iff (e : Fin 8 → V) :
    V ⊧/e boundedInternalGodelUnaryCallRow ↔
      ∃ w : Fin 8 → V, (∀ i, w i ∈ e 7) ∧
        e 2 = internalGodelUnary (w 0) (w 1) ∧ w 2 = succ (e 3) ∧
        (V ⊧/![w 3, e 7] (boundedInternalSetComponentArgumentMapWitness 1)) ∧
        (V ⊧/![w 4, e 0, e 3, e 5, w 6] (boundedInternalSetBodyLiftWitness 1)) ∧
        (V ⊧/![w 5, w 0, e 0, w 2, w 3, w 4, w 7] boundedInternalGodelSuppliedUnaryBodyWitness) ∧
        V ⊧/![e 1, w 1, e 3, e 4, w 5, e 6, e 7] boundedInternalGodelCallIn := by
  simp only [boundedInternalGodelUnaryCallRow, eval_boundedWitnessBlock,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedGodelNativeUnaryConstructor, eval_boundedInsertGraph_iff,
    Semiformula.eval_substs, compile_row_val_cons, compile_row_val_empty, Semiterm.val_bvar, succ]
  rfl

theorem eval_boundedInternalGodelBinaryCallRow_iff (e : Fin 8 → V) :
    V ⊧/e boundedInternalGodelBinaryCallRow ↔
      ∃ w : Fin 14 → V, (∀ i, w i ∈ e 7) ∧
        e 2 = internalGodelBinary (w 0) (w 1) (w 2) ∧
        w 3 = succ (e 3) ∧ w 4 = succ (w 3) ∧
        (V ⊧/![w 5, e 0, e 3, e 5, w 10] (boundedInternalSetBodyLiftWitness 2)) ∧
        (V ⊧/![w 6, w 11] boundedInternalSetBinaryBoundArgumentMapWitness) ∧
        (V ⊧/![w 7, e 0, e 3, e 4, w 12] boundedInternalSetShiftMapContainerWitness) ∧
        (V ⊧/![w 8, w 0, e 0, w 4, w 6, w 5, w 13] boundedInternalGodelSuppliedBinaryBodyWitness) ∧
        (V ⊧/![e 1, w 2, w 3, w 7, w 8, w 9, e 7] boundedInternalGodelCallIn) ∧
        V ⊧/![e 1, w 1, e 3, e 4, w 9, e 6, e 7] boundedInternalGodelCallIn := by
  simp only [boundedInternalGodelBinaryCallRow, eval_boundedWitnessBlock,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedGodelNativeBinaryConstructor, eval_boundedInsertGraph_iff,
    Semiformula.eval_substs, compile_row_val_cons, compile_row_val_empty, Semiterm.val_bvar, succ]
  rfl


omit [Nonempty V] in
theorem eval_boundedInternalGodelCompilationCallRow_iff (e : Fin 8 → V) :
    V ⊧/e boundedInternalGodelCompilationCallRow ↔
      (V ⊧/e boundedInternalGodelVariableCallRow) ∨
      (V ⊧/e boundedInternalGodelBinaryCallRow) ∨
      (V ⊧/e boundedInternalGodelUnaryCallRow) := by
  simp only [boundedInternalGodelCompilationCallRow, LogicalConnective.HomClass.map_or,
    LogicalConnective.Prop.or_eq]

/-- A shared support contains a separate support for each row. The
literal row certificate is checked with its own original support. -/
def boundedInternalGodelCompilationCallCertificate : Semisentence ℒₛₑₜ 8 :=
  membershipBex #7 (boundedInternalGodelCompilationCallRow.subst ![#1, #2, #3, #4, #5, #6, #7, #0])

theorem boundedInternalGodelCompilationCallCertificate_membershipBounded :
    IsMembershipBounded boundedInternalGodelCompilationCallCertificate :=
  .bex _ (boundedInternalGodelCompilationCallRow_membershipBounded.subst _)

omit [Nonempty V] in
theorem eval_boundedInternalGodelCompilationCallCertificate_iff (e : Fin 8 → V) :
    V ⊧/e boundedInternalGodelCompilationCallCertificate ↔
      ∃ C ∈ e 7, V ⊧/![e 0, e 1, e 2, e 3, e 4, e 5, e 6, C]
        boundedInternalGodelCompilationCallRow := by
  simp only [boundedInternalGodelCompilationCallCertificate, eval_membershipBex,
    Semiformula.eval_substs, compile_row_val_cons, compile_row_val_empty, Semiterm.val_bvar,
    Matrix.cons_val]


/-- A transitive support containing H contains the intermediate pairs
of every actual call, without any assumption about its local check. -/
theorem eval_boundedInternalGodelCallIn_of_transitive {H c n t p y C : V}
    (hC : IsTransitive C) (hH : H ∈ C)
    (hActual : (⟨c, ⟨internalGodelBodyCompileState n t p, y⟩ₖ⟩ₖ : V) ∈ H) :
    V ⊧/![H, c, n, t, p, y, C] boundedInternalGodelCallIn := by
  have hPair {a b : V} (h : (⟨a, b⟩ₖ : V) ∈ C) : a ∈ C ∧ b ∈ C :=
    kpair_components_mem_of_mem_transitive (U := {x : V | x ∈ C})
      (fun a ha b hb ↦ hC.transitive a ha b hb) h
  have hOuter := (hPair (hC.transitive H hH _ hActual)).2
  have hState := (hPair hOuter).1
  have hTail := (hPair (show (⟨n, ⟨t, p⟩ₖ⟩ₖ : V) ∈ C from hState)).2
  exact (eval_boundedInternalGodelCallIn_iff _).mpr ⟨hTail, hState, hOuter, hActual⟩


theorem exists_hf_expressionCallSupport {j : ℕ} (w : Fin j → V)
    (hw : ∀ i, w i ∈ cumulativeHierarchy (ω : V)) {H : V}
    (hH : H ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), IsTransitive C ∧ H ∈ C ∧ ∀ i, w i ∈ C := by
  let v := H :> w
  let S := quoteInternalFiniteSet v Finset.univ
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite v Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact (Fin.cases hH hw : ∀ i, v i ∈ cumulativeHierarchy (ω : V)) i)
  obtain ⟨C, hC, hTrans, hSC⟩ := exists_hf_transitive_support hS
  have hMem (i : Fin (j + 1)) : v i ∈ C :=
    hTrans.transitive S hSC _ (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  exact ⟨C, hC, hTrans, hMem 0, fun i ↦ hMem i.succ⟩

/-- Every accepted row determines its actual primitive operation and the
actual recursive calls. HF comes from the stored record, not from shared
support or from a claim that a whole reference table is HF. -/
theorem boundedInternalGodelCompilationCallRow_sound {X H c n t p y C : V}
    (hH : H ∈ cumulativeHierarchy (ω : V))
    (hCall : internalGodelExpressionCall c n t p y ∈ H)
    (h : V ⊧/![X, H, c, n, t, p, y, C] boundedInternalGodelCompilationCallRow) :
    IsInternalGodelExpressionCallRow X H c n t p y := by
  have hRec := (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive H hH _ hCall
  have hPair : (⟨c, ⟨internalGodelBodyCompileState n t p, y⟩ₖ⟩ₖ : V) ∈
      cumulativeHierarchy (ω : V) := hRec
  have hState := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy
    (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hPair)
  refine ⟨by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hState, ?_⟩
  rcases (eval_boundedInternalGodelCompilationCallRow_iff _).mp h with h | h | h
  · obtain ⟨w, _hw, hc, hu, hW⟩ := (eval_boundedInternalGodelVariableCallRow_iff _).mp h
    exact .inl ⟨w 0, hc, hu ▸ (boundedInternalSetBodyInstantiationWitness_sound hW).2.2.2⟩
  · obtain ⟨w, _hw, hc, hN, hNN, hL, hU, hS, hR, hB, hA⟩ :=
      (eval_boundedInternalGodelBinaryCallRow_iff _).mp h
    have hL' := (boundedInternalSetBodyLiftWitness_sound 2 hL).2.2.2
    have hU' := boundedInternalSetBinaryBoundArgumentMapWitness_sound hU
    have hS' := boundedInternalSetShiftMapContainerWitness_sound hS
    obtain ⟨ho, hR'⟩ := boundedInternalGodelSuppliedBinaryBodyWitness_sound hR
    have hB' := ((eval_boundedInternalGodelCallIn_iff _).mp hB).2.2.2
    refine .inr (.inl ⟨w 0, w 1, w 2, w 9, ho, hc, ?_,
      ((eval_boundedInternalGodelCallIn_iff _).mp hA).2.2.2⟩)
    simpa only [internalGodelExpressionCall, internalGodelBodyCompileState,
      internalGodelCallBinaryBody, internalSetNativeContext, internalSetNativeMapLift,
      Matrix.cons_val, hN, hNN, hL', hU', hS', hR'] using hB'
  · obtain ⟨w, _hw, hc, hN, hMap, hL, hB, hA⟩ := (eval_boundedInternalGodelUnaryCallRow_iff _).mp h
    have hMap' := boundedInternalSetComponentArgumentMapWitness_sound 1 hMap
    have hL' := (boundedInternalSetBodyLiftWitness_sound 1 hL).2.2.2
    obtain ⟨ho, hB'⟩ := boundedInternalGodelSuppliedUnaryBodyWitness_sound hB
    have hA' := ((eval_boundedInternalGodelCallIn_iff _).mp hA).2.2.2
    refine .inr (.inr ⟨w 0, w 1, ho, hc, ?_⟩)
    simpa only [internalGodelExpressionCall, internalGodelBodyCompileState,
      internalGodelCallUnaryBody, Matrix.cons_val, hN, hMap', hL', hB'] using hA'

theorem exists_hf_boundedInternalGodelVariableCallRow {X H i n t p : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hH : H ∈ cumulativeHierarchy (ω : V))
    (hi : i ∈ cumulativeHierarchy (ω : V)) (ht : IsInternalSetTerm X n (t ‘ i))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X, H, internalGodelVar i, n, t, p, internalSetBoundedInstantiateBody X n (t ‘ i) p, C]
        boundedInternalGodelVariableCallRow := by
  obtain ⟨W, hW, hInst⟩ := exists_hf_boundedInternalSetBodyInstantiationWitness hX ht hp.formula
  have hTerm := ht.mem_cumulativeHierarchy_omega_of_free_codes
    (fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive X hX x hx)
  let w : Fin 3 → V := ![i, t ‘ i, W]
  have hw : ∀ j, w j ∈ cumulativeHierarchy (ω : V) :=
    Fin.cases hi (Fin.cases hTerm (Fin.cases hW (fun j ↦ Fin.elim0 j)))
  obtain ⟨C, hC, _hTrans, _hHC, hMem⟩ := exists_hf_expressionCallSupport w hw hH
  exact ⟨C, hC, (eval_boundedInternalGodelVariableCallRow_iff _).mpr
    ⟨w, hMem, rfl, rfl, hInst⟩⟩


/-- Actual unary-call completeness needs no functionhood of H and no
input-map typing beyond the supplied actual child record. -/
theorem exists_hf_boundedInternalGodelUnaryCallRow
    {X H o a n t p y : V}
    (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (hn : n ∈ (ω : V)) (hp : IsInternalBoundedFormula X (succ n) p)
    (hH : H ∈ cumulativeHierarchy (ω : V))
    (hChild : (⟨a, ⟨internalGodelBodyCompileState n t
      (internalGodelSuppliedUnaryBody o X (succ n) (internalSetComponentArgumentMap 1)
        (internalSetBoundedBodyLift 1 X n p)), y⟩ₖ⟩ₖ : V) ∈ H) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X, H, internalGodelUnary o a, n, t, p, y, C] boundedInternalGodelUnaryCallRow := by
  let L := internalSetBoundedBodyLift 1 X n p
  let U : V := internalSetComponentArgumentMap 1
  let P := internalGodelSuppliedUnaryBody o X (succ n) U L
  have hoHF : o ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega
      (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho)
  have hRecordHF : (⟨a, ⟨internalGodelBodyCompileState n t P, y⟩ₖ⟩ₖ : V) ∈
      cumulativeHierarchy (ω : V) :=
    (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive H hH _ hChild
  have haHF : a ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hRecordHF
  have hNHF := mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hn)
  have hUHF : U ∈ cumulativeHierarchy (ω : V) :=
    internalSetComponentArgumentMap_mem_cumulativeHierarchy_omega 1
  have hLHF : L ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega 1 hX hn hp.formula
  have hUTyped : U ∈ internalSetTerms X (succ n) ^ (1 : V) :=
    internalSetComponentArgumentMap_mem_function 1 hn
  have hLTyped : IsInternalBoundedFormula X (succ (succ n)) L :=
    internalSetBoundedBodyLift_bounded hn hp 1
  obtain ⟨hPHF, WB, hWB, hBody⟩ := internalGodelSuppliedUnaryBody_complete ho hX hUTyped hLTyped
  obtain ⟨WL, hWL, hLift⟩ := exists_hf_boundedInternalSetBodyLiftWitness 1 hX hn hp.formula
  let w : Fin 8 → V := ![o, a, succ n, U, L, P, WL, WB]
  have hw : ∀ i, w i ∈ cumulativeHierarchy (ω : V) := by
    simp only [w, Fin.forall_fin_succ, Matrix.cons_val]
    exact ⟨hoHF, haHF, hNHF, hUHF, hLHF, hPHF, hWL, hWB, fun i ↦ Fin.elim0 i⟩
  obtain ⟨C, hCHF, hC, hHC, hwC⟩ := exists_hf_expressionCallSupport w hw hH
  have hMap : V ⊧/![U, C] (boundedInternalSetComponentArgumentMapWitness 1) :=
    boundedInternalSetComponentArgumentMapWitness_complete 1 C
  have hCall : V ⊧/![H, a, n, t, P, y, C] boundedInternalGodelCallIn :=
    eval_boundedInternalGodelCallIn_of_transitive hC hHC hChild
  refine ⟨C, hCHF, (eval_boundedInternalGodelUnaryCallRow_iff
    ![X, H, internalGodelUnary o a, n, t, p, y, C]).mpr ?_⟩
  exact ⟨w, hwC, rfl, rfl, hMap, hLift, hBody, hCall⟩

/-- Actual binary-call completeness packages the primitive preparation
and both child records. The right record supplies the exact continuation Q
of the left record; no reference compiler value or history functionhood
is substituted for the stored Q. -/
theorem exists_hf_boundedInternalGodelBinaryCallRow
    {X H o a b n t p Q y : V}
    (ho : o ∈ (5 : V)) (hX : X ∈ cumulativeHierarchy (ω : V))
    (hn : n ∈ (ω : V)) (hp : IsInternalBoundedFormula X (succ n) p)
    (hH : H ∈ cumulativeHierarchy (ω : V))
    (hRight : (⟨b, ⟨internalGodelBodyCompileState (succ n) (internalSetShiftMap X n t)
      (internalGodelSuppliedBinaryBody o X (internalSetNativeContext 2 n)
        internalSetBinaryBoundArgumentMap (internalSetBoundedBodyLift 2 X n p)), Q⟩ₖ⟩ₖ : V) ∈ H)
    (hLeft : (⟨a, ⟨internalGodelBodyCompileState n t Q, y⟩ₖ⟩ₖ : V) ∈ H) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X, H, internalGodelBinary o a b, n, t, p, y, C] boundedInternalGodelBinaryCallRow := by
  let L := internalSetBoundedBodyLift 2 X n p
  let U : V := internalSetBinaryBoundArgumentMap
  let S := internalSetShiftMap X n t
  let P := internalGodelSuppliedBinaryBody o X (internalSetNativeContext 2 n) U L
  have hoHF : o ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega
      (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho)
  have hLeftHF : (⟨a, ⟨internalGodelBodyCompileState n t Q, y⟩ₖ⟩ₖ : V) ∈
      cumulativeHierarchy (ω : V) :=
    (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive H hH _ hLeft
  have hRightHF : (⟨b, ⟨internalGodelBodyCompileState (succ n) S P, Q⟩ₖ⟩ₖ : V) ∈
      cumulativeHierarchy (ω : V) :=
    (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive H hH _ hRight
  have haHF : a ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hLeftHF
  have hbHF : b ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hRightHF
  have hLeftTailHF : (⟨internalGodelBodyCompileState n t Q, y⟩ₖ : V) ∈
      cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₂_kpair] using IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hLeftHF
  have hStateHF : internalGodelBodyCompileState n t Q ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hLeftTailHF
  have hStateTailHF : (⟨t, Q⟩ₖ : V) ∈ cumulativeHierarchy (ω : V) := by
    simpa only [internalGodelBodyCompileState, kpair.π₂_kpair] using
      IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hStateHF
  have htHF : t ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hStateTailHF
  have hQHF : Q ∈ cumulativeHierarchy (ω : V) := by
    simpa only [kpair.π₂_kpair] using IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hStateTailHF
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hn
  have hN := ω_succ_closed hn
  have hNN := ω_succ_closed hN
  have hNHF := mem_cumulativeHierarchy_omega_of_mem_omega hN
  have hNNHF := mem_cumulativeHierarchy_omega_of_mem_omega hNN
  have hLHF : L ∈ cumulativeHierarchy (ω : V) :=
    internalSetBoundedBodyLift_mem_cumulativeHierarchy_omega 2 hX hn hp.formula
  have hUHF : U ∈ cumulativeHierarchy (ω : V) :=
    internalSetBinaryBoundArgumentMap_mem_cumulativeHierarchy_omega
  have hSHF : S ∈ cumulativeHierarchy (ω : V) :=
    internalSetShiftMap_mem_cumulativeHierarchy_omega hX hnHF htHF
  have hUTyped : U ∈ internalSetTerms X (internalSetNativeContext 2 n) ^ (2 : V) :=
    internalSetBinaryBoundArgumentMap_mem_function hn
  have hLTyped : IsInternalBoundedFormula X (succ (internalSetNativeContext 2 n)) L :=
    internalSetBoundedBodyLift_bounded hn hp 2
  obtain ⟨hPHF, WB, hWB, hBody⟩ := internalGodelSuppliedBinaryBody_complete ho hX hUTyped hLTyped
  obtain ⟨WL, hWL, hLift⟩ := exists_hf_boundedInternalSetBodyLiftWitness 2 hX hn hp.formula
  obtain ⟨WU, hWU, hBound⟩ := exists_hf_boundedInternalSetBinaryBoundArgumentMapWitness (V := V)
  obtain ⟨WS, hWS, hShift⟩ := exists_hf_boundedInternalSetShiftMapContainerWitness hX hnHF htHF
  let w : Fin 14 → V := ![o, a, b, succ n, succ (succ n), L, U, S, P, Q, WL, WU, WS, WB]
  have hw : ∀ i, w i ∈ cumulativeHierarchy (ω : V) := by
    simp only [w, Fin.forall_fin_succ, Matrix.cons_val]
    exact ⟨hoHF, haHF, hbHF, hNHF, hNNHF, hLHF, hUHF, hSHF, hPHF, hQHF, hWL, hWU, hWS, hWB,
      fun i ↦ Fin.elim0 i⟩
  obtain ⟨C, hCHF, hC, hHC, hwC⟩ := exists_hf_expressionCallSupport w hw hH
  have hCallRight : V ⊧/![H, b, succ n, S, P, Q, C] boundedInternalGodelCallIn :=
    eval_boundedInternalGodelCallIn_of_transitive hC hHC hRight
  have hCallLeft : V ⊧/![H, a, n, t, Q, y, C] boundedInternalGodelCallIn :=
    eval_boundedInternalGodelCallIn_of_transitive hC hHC hLeft
  refine ⟨C, hCHF, (eval_boundedInternalGodelBinaryCallRow_iff
    ![X, H, internalGodelBinary o a b, n, t, p, y, C]).mpr ?_⟩
  exact ⟨w, hwC, rfl, rfl, rfl, hLift, hBound, hShift, hBody, hCallRight, hCallLeft⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelExpressionCompilationCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- The literal bounded matrix with one witness W for the actual request
X, c, n, t, p, y. Each child row and primitive execution is checked. -/
def boundedInternalGodelBodyCompileWitness : Semisentence ℒₛₑₜ 7 :=
  boundedInternalGodelHistoryWitness boundedInternalGodelCompilationCallCertificate

theorem boundedInternalGodelBodyCompileWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelBodyCompileWitness :=
  boundedInternalGodelHistoryWitness_membershipBounded
    boundedInternalGodelCompilationCallCertificate_membershipBounded

def internalGodelBodyCompileVerifier : Semisentence ℒₛₑₜ 6 :=
  internalGodelHistoryVerifier boundedInternalGodelCompilationCallCertificate

theorem internalGodelBodyCompileVerifier_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelBodyCompileVerifier :=
  internalGodelHistoryVerifier_sigmaOne
    boundedInternalGodelCompilationCallCertificate_membershipBounded

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The output is the result of the actual reference compiler, not just
some equivalent formula. No typed-input premise is needed for soundness. -/
theorem boundedInternalGodelBodyCompileWitness_sound {X c n t p y W : V}
    (h : V ⊧/![X, c, n, t, p, y, W] boundedInternalGodelBodyCompileWitness) :
    y = internalGodelBodyCompile X c n t p := by
  obtain ⟨H, hH, C, hRoot, hRows⟩ :=
    boundedInternalGodelHistoryWitness_unpack boundedInternalGodelCompilationCallCertificate h
  have hHist : IsInternalGodelExpressionCallHistory X H := by
    intro r hr
    obtain ⟨a, m, u, q, z, he, hStored⟩ := hRows r hr
    obtain ⟨L, _hL, hLocal⟩ :=
      (eval_boundedInternalGodelCompilationCallCertificate_iff ![X, H, a, m, u, q, z, C]).mp hStored
    have hmem : internalGodelExpressionCall a m u q z ∈ H := by
      rw [show internalGodelExpressionCall a m u q z = r from he.symm]
      exact hr
    exact ⟨a, m, u, q, z, he, boundedInternalGodelCompilationCallRow_sound hH hmem hLocal⟩
  exact internalGodelExpressionCallHistory_value_eq hHist hRoot

private def CompileRowSupport (φ : Semisentence ℒₛₑₜ 8) (X H r C : V) : Prop :=
  ∃ c n t p y, r = internalGodelExpressionCall c n t p y ∧
    V ⊧/![X, H, c, n, t, p, y, C] φ

private theorem compile_row_support_definable (φ : Semisentence ℒₛₑₜ 8) (X H : V) :
    ℒₛₑₜ-relation[V] (CompileRowSupport φ X H) := by
  unfold CompileRowSupport
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.and
  · exact Language.DefinableRel.comp (P := Eq) (.projection 5)
      (Language.DefinableFunction₅.comp (F := internalGodelExpressionCall)
        (.projection 4) (.projection 3) (.projection 2) (.projection 1) (.projection 0))
  · have h : Defined (fun v : Fin 8 → V ↦ V ⊧/v φ) φ := ⟨fun _ ↦ Iff.rfl⟩
    let f : Fin 8 → (Fin 7 → V) → V :=
      ![(fun _ ↦ X), (fun _ ↦ H), (fun v ↦ v 4), (fun v ↦ v 3),
        (fun v ↦ v 2), (fun v ↦ v 1), (fun v ↦ v 0), (fun v ↦ v 6)]
    have hSub := Language.Definable.substitution (f := f)
      h.to_definable (by
        intro i
        exact Fin.cases (.const X) (fun i ↦ Fin.cases (.const H) (fun i ↦
          Fin.cases (.projection 4) (fun i ↦ Fin.cases (.projection 3) (fun i ↦
            Fin.cases (.projection 2) (fun i ↦ Fin.cases (.projection 1) (fun i ↦
              Fin.cases (.projection 0) (fun i ↦ Fin.cases (.projection 6)
                (fun j ↦ Fin.elim0 j) i) i) i) i) i) i) i) i)
    apply hSub.of_iff
    intro v
    change (V ⊧/![X, H, v 4, v 3, v 2, v 1, v 0, v 6] φ) ↔ (V ⊧/(fun i ↦ f i v) φ)
    have hEnv : (fun i ↦ f i v) = ![X, H, v 4, v 3, v 2, v 1, v 0, v 6] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]

private theorem compile_row_support_complete {k X H : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hH : H ∈ cumulativeHierarchy (ω : V))
    (hHist : IsInternalGodelExpressionTypedCallHistory k X H) :
    ∀ r ∈ H, ∃ C ∈ cumulativeHierarchy (ω : V),
      CompileRowSupport boundedInternalGodelCompilationCallRow X H r C := by
  intro r hr
  obtain ⟨c, n, t, p, y, he, ⟨_hState, hCases⟩, hc, ht, hp⟩ := hHist r hr
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  suffices ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X, H, c, n, t, p, y, C] boundedInternalGodelCompilationCallRow by
    obtain ⟨C, hC, hLocal⟩ := this
    exact ⟨C, hC, c, n, t, p, y, he, hLocal⟩
  rcases hCases with ⟨i, rfl, rfl⟩ | ⟨o, a, b, Q, ho, rfl, hB, hA⟩ | ⟨o, a, ho, rfl, hA⟩
  · have hi : i ∈ k := (isInternalGodelExpression_var_iff.mp hc).2
    have hiHF := mem_cumulativeHierarchy_omega_of_mem_omega
      (IsOrdinal.ω.transitive k hc.arity_mem_omega i hi)
    have hTerm : IsInternalSetTerm X n (t ‘ i) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht hi))
    obtain ⟨C, hC, hV⟩ := exists_hf_boundedInternalGodelVariableCallRow hX hH hiHF hTerm hp
    exact ⟨C, hC, (eval_boundedInternalGodelCompilationCallRow_iff _).mpr (.inl hV)⟩
  · obtain ⟨C, hC, hV⟩ := exists_hf_boundedInternalGodelBinaryCallRow ho hX hn hp hH hB hA
    exact ⟨C, hC, (eval_boundedInternalGodelCompilationCallRow_iff _).mpr (.inr (.inl hV))⟩
  · obtain ⟨C, hC, hV⟩ := exists_hf_boundedInternalGodelUnaryCallRow ho hX hn hp hH hA
    exact ⟨C, hC, (eval_boundedInternalGodelCompilationCallRow_iff _).mpr (.inr (.inr hV))⟩

private theorem compile_row_shared_support {k X H : V}
    (hX : X ∈ cumulativeHierarchy (ω : V)) (hH : H ∈ cumulativeHierarchy (ω : V))
    (hHist : IsInternalGodelExpressionTypedCallHistory k X H) :
    ∃ C ∈ cumulativeHierarchy (ω : V), IsTransitive C ∧ H ∈ C ∧
      V ⊧/![X, H, C] (boundedInternalGodelHistoryRows
        boundedInternalGodelCompilationCallCertificate) := by
  obtain ⟨L, hL, hAll⟩ := exists_hf_certificate_bound
    (CompileRowSupport boundedInternalGodelCompilationCallRow X H)
    (compile_row_support_definable boundedInternalGodelCompilationCallRow X H)
    (isFinite_of_mem_cumulativeHierarchy_omega hH)
    (compile_row_support_complete hX hH hHist)
  obtain ⟨C, hC, hTrans, hHC, hLC⟩ := exists_hf_expressionCallSupport ![L]
    (Fin.cases hL (fun i ↦ Fin.elim0 i)) hH
  have hSub : L ⊆ C := hTrans.transitive L (hLC 0)
  refine ⟨C, hC, hTrans, hHC, (eval_boundedInternalGodelHistoryRows_iff _ _).mpr ?_⟩
  intro r hr
  obtain ⟨W, hWL, c, n, t, p, y, rfl, hLocal⟩ := hAll r hr
  have hPair {a b : V} (h : (⟨a, b⟩ₖ : V) ∈ C) : a ∈ C ∧ b ∈ C :=
    kpair_components_mem_of_mem_transitive (U := {x : V | x ∈ C})
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) h
  obtain ⟨hc, hTail⟩ := hPair (hTrans.transitive H hHC _ hr :
    (⟨c, ⟨internalGodelBodyCompileState n t p, y⟩ₖ⟩ₖ : V) ∈ C)
  obtain ⟨hs, hy⟩ := hPair hTail
  obtain ⟨hn, hRest⟩ := hPair (show (⟨n, ⟨t, p⟩ₖ⟩ₖ : V) ∈ C from hs)
  obtain ⟨ht, hp⟩ := hPair hRest
  exact ⟨c, hc, n, hn, t, ht, p, hp, y, hy, (eval_boundedInternalGodelCallGraph_iff _).mpr
    ⟨hRest, hs, hTail, rfl⟩,
    (eval_boundedInternalGodelCompilationCallCertificate_iff ![X, H, c, n, t, p, y, C]).mpr
      ⟨W, hSub W hWL, hLocal⟩⟩

/-- Every typed request has a literal certificate with one HF checking
object. The history stores only actual calls, including dependent binary
continuations, not a table over syntax states. -/
theorem internalGodelBodyCompile_complete {k X c n t p : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X, c, n, t, p, internalGodelBodyCompile X c n t p, W]
        boundedInternalGodelBodyCompileWitness := by
  obtain ⟨H, hH, hHist, hRoot⟩ := exists_hf_internalGodelExpressionTypedCallHistory hc hX ht hp
  obtain ⟨C, hC, hTrans, hHC, hRows⟩ := compile_row_shared_support hX hH hHist
  exact exists_hf_boundedInternalGodelHistoryWitness
    boundedInternalGodelCompilationCallCertificate hH hC
    hRows (eval_boundedInternalGodelCallIn_of_transitive hTrans hHC hRoot)

theorem internalGodelBodyCompile_eq_iff_hf_bounded_certificate {k X c n t p : V}
    (hc : IsInternalGodelExpression k c) (hX : X ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) (y : V) :
    y = internalGodelBodyCompile X c n t p ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X, c, n, t, p, y, W] boundedInternalGodelBodyCompileWitness := by
  constructor
  · rintro rfl
    exact internalGodelBodyCompile_complete hc hX ht hp
  · rintro ⟨W, _hW, h⟩
    exact boundedInternalGodelBodyCompileWitness_sound h

theorem evalInSet_internalGodelBodyCompileVerifier_sound
    {M : V} (hM : IsTransitive M) (e : Fin 6 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelBodyCompileVerifier →
      e 5 = internalGodelBodyCompile (e 0) (e 1) (e 2) (e 3) (e 4) := by
  intro h
  obtain ⟨W, _hW, hAccept⟩ := (evalInSet_internalGodelHistoryVerifier_iff
    boundedInternalGodelCompilationCallCertificate_membershipBounded hM e he).mp h
  exact boundedInternalGodelBodyCompileWitness_sound hAccept

theorem evalInSet_internalGodelBodyCompileVerifier_of_hf_subset {M k : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 6 → V) (he : ∀ i, e i ∈ M)
    (hc : IsInternalGodelExpression k (e 1))
    (hX : e 0 ∈ cumulativeHierarchy (ω : V)) (ht : e 3 ∈ internalSetTerms (e 0) (e 2) ^ k)
    (hp : IsInternalBoundedFormula (e 0) (succ (e 2)) (e 4)) :
    evalInSet M e Empty.elim internalGodelBodyCompileVerifier ↔
      e 5 = internalGodelBodyCompile (e 0) (e 1) (e 2) (e 3) (e 4) := by
  constructor
  · exact evalInSet_internalGodelBodyCompileVerifier_sound hM e he
  · intro h
    obtain ⟨W, hW, hAccept⟩ :=
      (internalGodelBodyCompile_eq_iff_hf_bounded_certificate hc hX ht hp _).mp h
    exact (evalInSet_internalGodelHistoryVerifier_iff
      boundedInternalGodelCompilationCallCertificate_membershipBounded hM e he).mpr
      ⟨W, hHF W hW, hAccept⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelEqualityCompilationCertificates -/

/- Actual finite request histories certify each recursive body call;
no HF bound on the reference compiler's whole syntax-state table is used. -/

@[expose] public section
namespace FFL.FirstOrder.SetTheory
section

/-- Registers z,o,X,N,b0,b1,r,t,s,inner,CT,CS,WD,WC followed by q,n,c,d,W.
Every source-building step is literal. CT/CS/WD/WC are retained inner
witnesses, not enlarged when the outer container W grows. -/
def boundedInternalGodelEqualityCompileCore : Semisentence ℒₛₑₜ 19 :=
  boundedNumeralGraph 0 #0 ⋏ boundedNumeralGraph 1 #1 ⋏
    boundedInsertGraph #2 #0 #0 ⋏ boundedInsertGraph #3 #15 #15 ⋏
    boundedTaggedKPairGraph 0 #4 #0 ⋏ boundedTaggedKPairGraph 0 #5 #1 ⋏
    boundedInternalSetRelGraph #6 #0 #5 #4 ⋏
    boundedInternalGodelParameterInputTermsWitness.subst ![#7, #15, #10] ⋏
    boundedInternalSetShiftMapContainerWitness.subst ![#8, #2, #15, #7, #11] ⋏
    boundedInternalGodelBodyCompileWitness.subst ![#2, #17, #3, #8, #6, #9, #12] ⋏
    boundedInternalGodelBodyCompileWitness.subst ![#2, #16, #15, #7, #9, #14, #13]

theorem boundedInternalGodelEqualityCompileCore_membershipBounded :
    IsMembershipBounded boundedInternalGodelEqualityCompileCore :=
  .and (boundedNumeralGraph_membershipBounded _ _)
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
            (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
              (.and (boundedInternalSetRelGraph_membershipBounded _ _ _ _)
                (.and (boundedInternalGodelParameterInputTermsWitness_membershipBounded.subst _)
                  (.and (boundedInternalSetShiftMapContainerWitness_membershipBounded.subst _)
                    (.and (boundedInternalGodelBodyCompileWitness_membershipBounded.subst _)
                      (boundedInternalGodelBodyCompileWitness_membershipBounded.subst _))))))))))

/-- Named full ambient-output equality syntax production.
Arguments q, n, c, d, W. This is not carrier-relative trace comparison. -/
def boundedInternalGodelEqualityCompileWitness : Semisentence ℒₛₑₜ 5 :=
  boundedWitnessBlock 14 #4 boundedInternalGodelEqualityCompileCore

theorem boundedInternalGodelEqualityCompileWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelEqualityCompileWitness :=
  boundedWitnessBlock_membershipBounded _
    boundedInternalGodelEqualityCompileCore_membershipBounded

variable {V : Type*} [SetStructure V]

private theorem equality_cert_val_cons {ξ : Type*} {m j : ℕ}
    (t : Semiterm ℒₛₑₜ ξ m) (v : Fin j → Semiterm ℒₛₑₜ ξ m)
    (e : Fin m → V) (ε : ξ → V) :
    Semiterm.val e ε ∘ (t :> v) = (t.val e ε :> Semiterm.val e ε ∘ v) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem equality_cert_val_empty {ξ : Type*} {m : ℕ}
    (e : Fin m → V) (ε : ξ → V) :
    Semiterm.val e ε ∘ (![] : Fin 0 → Semiterm ℒₛₑₜ ξ m) = ![] :=
  Subsingleton.elim _ _

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalGodelEqualityCompileWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalGodelEqualityCompileWitness ↔
      ∃ w : Fin 14 → V, (∀ i, w i ∈ e 4) ∧
        w 0 = (0 : V) ∧ w 1 = (1 : V) ∧
        w 2 = insert (w 0) (w 0) ∧ w 3 = succ (e 1) ∧
        w 4 = internalSetBvar (w 0) ∧ w 5 = internalSetBvar (w 1) ∧
        w 6 = internalSetRel (w 0) (w 5) (w 4) ∧
        (V ⊧/![w 7, e 1, w 10] boundedInternalGodelParameterInputTermsWitness) ∧
        (V ⊧/![w 8, w 2, e 1, w 7, w 11] boundedInternalSetShiftMapContainerWitness) ∧
        (V ⊧/![w 2, e 3, w 3, w 8, w 6, w 9, w 12] boundedInternalGodelBodyCompileWitness) ∧
        V ⊧/![w 2, e 2, e 1, w 7, w 9, e 0, w 13] boundedInternalGodelBodyCompileWitness := by
  simp only [boundedInternalGodelEqualityCompileWitness, eval_boundedWitnessBlock,
    boundedInternalGodelEqualityCompileCore, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_boundedNumeralGraph_iff,
    eval_boundedInsertGraph_iff, eval_boundedTaggedKPairGraph_iff,
    eval_boundedInternalSetRelGraph_iff, Semiformula.eval_substs,
    equality_cert_val_cons, equality_cert_val_empty, Semiterm.val_bvar,
    internalSetBvar, succ]
  rfl

theorem boundedInternalGodelEqualityCompileWitness_mono_support {q n c d C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![q, n, c, d, C] boundedInternalGodelEqualityCompileWitness) :
    V ⊧/![q, n, c, d, D] boundedInternalGodelEqualityCompileWitness := by
  obtain ⟨w, hw, hRest⟩ := (eval_boundedInternalGodelEqualityCompileWitness_iff _).mp h
  exact (eval_boundedInternalGodelEqualityCompileWitness_iff _).mpr
    ⟨w, fun i ↦ hCD _ (hw i), hRest⟩


/-- Raw soundness checks every emitted syntax object; it assumes no
expression validity, typing, input HF, or semantic equality premise. -/
theorem boundedInternalGodelEqualityCompileWitness_sound {q n c d W : V}
    (h : V ⊧/![q, n, c, d, W] boundedInternalGodelEqualityCompileWitness) :
    q = internalGodelEqualityCompile n c d := by
  obtain ⟨w, _hw, h0, h1, hX, hN, hb0, hb1, hr, ht, hS, hD, hC⟩ :=
    (eval_boundedInternalGodelEqualityCompileWitness_iff _).mp h
  obtain ⟨_hn, htEq⟩ := boundedInternalGodelParameterInputTermsWitness_sound ht
  have hsEq := boundedInternalSetShiftMapContainerWitness_sound hS
  have hdEq := boundedInternalGodelBodyCompileWitness_sound hD
  have hcEq := boundedInternalGodelBodyCompileWitness_sound hC
  have hXEq : w 2 = ({0} : V) := by rw [hX, h0]; ext x; simp [zero_def]
  simp only [h0, h1] at hb0 hb1 hr
  simp only [hb0, hb1] at hr
  simp only [hXEq, hN, htEq, hsEq, hdEq, hr] at hcEq
  simpa only [internalGodelEqualityCompile, internalSetNativeMapLift,
    internalSetNativeContext, Matrix.cons_val] using hcEq

/-- HF witnesses are obtained for the actual two recursive body calls.
No finite-table or externally standard arity hypothesis occurs. -/
theorem exists_hf_boundedInternalGodelEqualityCompileWitness {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelEqualityCompile n c d, n, c, d, W]
        boundedInternalGodelEqualityCompileWitness := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive _ hc.arity_mem_omega _ (mem_succ_self n)
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hn
  have hN := mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hn)
  have h0 := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) 0)
  have h1 := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) 1)
  have hX : ({0} : V) ∈ cumulativeHierarchy (ω : V) := by
    rw [← one_def]
    exact h1
  let t := internalGodelParameterInputTerms n
  let s := internalSetShiftMap ({0} : V) n t
  let atom := internalSetRel (0 : V) (internalSetBvar (1 : V)) (internalSetBvar (0 : V))
  have ht : t ∈ internalSetTerms ({0} : V) n ^ succ n :=
    internalGodelParameterInputTerms_mem_function hn
  have htHF : t ∈ cumulativeHierarchy (ω : V) :=
    internalGodelParameterInputTerms_mem_cumulativeHierarchy_omega hn
  have hs : s ∈ internalSetTerms ({0} : V) (succ n) ^ succ n :=
    internalSetShiftMap_mem_function ht
  have hsHF : s ∈ cumulativeHierarchy (ω : V) :=
    internalSetShiftMap_mem_cumulativeHierarchy_omega hX hnHF htHF
  have hB0 : IsInternalSetTerm ({0} : V) (internalSetNativeContext 2 n)
      (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2, internalSetNativeContext_prefixIndex hn (0 : Fin 2)⟩
  have hB1 : IsInternalSetTerm ({0} : V) (internalSetNativeContext 2 n)
      (internalSetBvar (1 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn 2, internalSetNativeContext_prefixIndex hn (1 : Fin 2)⟩
  have hAtom : IsInternalBoundedFormula ({0} : V) (succ (succ n)) atom :=
    .rel (by simp) hB1 hB0
  have hNames : ({0} : V) ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (mem_singleton_iff.mp hx).symm ▸ h0
  have hAtomHF : atom ∈ cumulativeHierarchy (ω : V) :=
    hAtom.formula.mem_cumulativeHierarchy_omega_of_free_codes hNames
  let inner := internalGodelBodyCompile ({0} : V) d (succ n) s atom
  have hInner : IsInternalBoundedFormula ({0} : V) (succ n) inner :=
    internalGodelBodyCompile_bounded hd hX hs hAtom
  have hInnerHF : inner ∈ cumulativeHierarchy (ω : V) :=
    internalGodelBodyCompile_mem_cumulativeHierarchy_omega hd hX hs hAtom
  obtain ⟨CT, hCT, hT⟩ := exists_hf_boundedInternalGodelParameterInputTermsWitness hn
  obtain ⟨CS, hCS, hS⟩ := exists_hf_boundedInternalSetShiftMapContainerWitness hX hnHF htHF
  obtain ⟨WD, hWD, hD⟩ := internalGodelBodyCompile_complete hd hX hs hAtom
  obtain ⟨WC, hWC, hC⟩ := internalGodelBodyCompile_complete hc hX ht hInner
  let values : Fin 14 → V :=
    ![0, 1, ({0} : V), succ n, internalSetBvar 0, internalSetBvar 1, atom, t, s, inner, CT, CS,
      WD, WC]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨h0, h1, hX, hN, internalSetBvar_mem_cumulativeHierarchy_omega h0,
      internalSetBvar_mem_cumulativeHierarchy_omega h1, hAtomHF, htHF, hsHF, hInnerHF,
      hCT, hCS, hWD, hWC, fun i ↦ Fin.elim0 i⟩
  obtain ⟨W, hW, hMem, _hSub⟩ := exists_hf_pairEnumerationContainer values
    (![] : Fin 0 → V) hValues (fun i ↦ Fin.elim0 i)
  refine ⟨W, hW, (eval_boundedInternalGodelEqualityCompileWitness_iff _).mpr ?_⟩
  refine ⟨values, hMem, rfl, rfl, ?_, rfl, rfl, rfl, rfl, hT, hS, hD, ?_⟩
  · ext x
    simp [values, zero_def]
  · simpa only [internalGodelEqualityCompile, internalSetNativeMapLift,
      internalSetNativeContext, Matrix.cons_val, values, t, s, atom, inner] using hC

theorem internalGodelEqualityCompile_eq_iff_hf_bounded_certificate {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) (q : V) :
    q = internalGodelEqualityCompile n c d ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![q, n, c, d, W] boundedInternalGodelEqualityCompileWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelEqualityCompileWitness hc hd
  · rintro ⟨W, _hW, h⟩
    exact boundedInternalGodelEqualityCompileWitness_sound h

/-- Registers raw,CE,z,F,C,U,H,T followed by q,n,c,d,W.
The final four objects are the existing carrier-translation certificate,
not a semantic equality test. -/
def boundedInternalGodelSetEqualityCompileCore : Semisentence ℒₛₑₜ 13 :=
  boundedNumeralGraph 0 #2 ⋏ boundedInsertGraph #3 #2 #2 ⋏
    boundedInternalGodelEqualityCompileWitness.subst ![#0, #9, #10, #11, #1] ⋏
    boundedInternalSetCarrierTranslationRoot.subst ![#8, #2, #3, #9, #0, #4, #5, #6, #7]

theorem boundedInternalGodelSetEqualityCompileCore_membershipBounded :
    IsMembershipBounded boundedInternalGodelSetEqualityCompileCore :=
  .and (boundedNumeralGraph_membershipBounded _ _)
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (.and (boundedInternalGodelEqualityCompileWitness_membershipBounded.subst _)
        (boundedInternalSetCarrierTranslationRoot_membershipBounded.subst _)))

/-- Carrier-free named full-output equality production, arguments q,n,c,d,W.
No expression value is required to lie in the eventual semantic carrier. -/
def boundedInternalGodelSetEqualityCompileWitness : Semisentence ℒₛₑₜ 5 :=
  boundedWitnessBlock 8 #4 boundedInternalGodelSetEqualityCompileCore

theorem boundedInternalGodelSetEqualityCompileWitness_membershipBounded :
    IsMembershipBounded boundedInternalGodelSetEqualityCompileWitness :=
  boundedWitnessBlock_membershipBounded _
    boundedInternalGodelSetEqualityCompileCore_membershipBounded

theorem eval_boundedInternalGodelSetEqualityCompileWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalGodelSetEqualityCompileWitness ↔
      ∃ w : Fin 8 → V, (∀ i, w i ∈ e 4) ∧
        w 2 = (0 : V) ∧ w 3 = insert (w 2) (w 2) ∧
        (V ⊧/![w 0, e 1, e 2, e 3, w 1] boundedInternalGodelEqualityCompileWitness) ∧
        V ⊧/![e 0, w 2, w 3, e 1, w 0, w 4, w 5, w 6, w 7]
          boundedInternalSetCarrierTranslationRoot := by
  simp only [boundedInternalGodelSetEqualityCompileWitness, eval_boundedWitnessBlock,
    boundedInternalGodelSetEqualityCompileCore, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_boundedNumeralGraph_iff,
    eval_boundedInsertGraph_iff, Semiformula.eval_substs,
    equality_cert_val_cons, equality_cert_val_empty, Semiterm.val_bvar]
  rfl

theorem boundedInternalGodelSetEqualityCompileWitness_mono_support {q n c d C D : V}
    (hCD : C ⊆ D)
    (h : V ⊧/![q, n, c, d, C] boundedInternalGodelSetEqualityCompileWitness) :
    V ⊧/![q, n, c, d, D] boundedInternalGodelSetEqualityCompileWitness := by
  obtain ⟨w, hw, hRest⟩ := (eval_boundedInternalGodelSetEqualityCompileWitness_iff _).mp h
  exact (eval_boundedInternalGodelSetEqualityCompileWitness_iff _).mpr
    ⟨w, fun i ↦ hCD _ (hw i), hRest⟩

theorem boundedInternalGodelSetEqualityCompileWitness_sound {q n c d W : V}
    (h : V ⊧/![q, n, c, d, W] boundedInternalGodelSetEqualityCompileWitness) :
    q = internalGodelSetEqualityCompile n c d := by
  obtain ⟨w, _hw, h0, _hF, hEq, hCarrier⟩ :=
    (eval_boundedInternalGodelSetEqualityCompileWitness_iff _).mp h
  have hRaw := boundedInternalGodelEqualityCompileWitness_sound hEq
  obtain ⟨hCert, hLookup⟩ :=
    (eval_boundedInternalSetCarrierTranslationRoot_iff _).mp hCarrier
  have hOut := hCert.correct hLookup
  simpa only [h0, hRaw, internalGodelSetEqualityCompile, Matrix.cons_val] using hOut

theorem exists_hf_boundedInternalGodelSetEqualityCompileWitness {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalGodelSetEqualityCompile n c d, n, c, d, W]
        boundedInternalGodelSetEqualityCompileWitness := by
  have h0 := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) 0)
  have hF : ({0} : V) ∈ cumulativeHierarchy (ω : V) := by
    rw [← one_def]
    exact mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1)
  have hNames : ({0} : V) ⊆ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (mem_singleton_iff.mp hx).symm ▸ h0
  let raw := internalGodelEqualityCompile n c d
  have hRawFormula : IsInternalSetFormula ({0} : V) n raw :=
    (internalGodelEqualityCompile_isEqualityFormula hc hd).1.formula
  have hRawHF : raw ∈ cumulativeHierarchy (ω : V) :=
    hRawFormula.mem_cumulativeHierarchy_omega_of_free_codes hNames
  obtain ⟨CE, hCE, hEq⟩ := exists_hf_boundedInternalGodelEqualityCompileWitness hc hd
  obtain ⟨C, hC, U, hU, H, hH, T, hT, hCarrier⟩ :=
    hRawFormula.exists_hf_carrierTranslationRoot (k := (0 : V)) hNames
  let values : Fin 8 → V := ![raw, CE, 0, ({0} : V), C, U, H, T]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hRawHF, hCE, h0, hF, hC, hU, hH, hT, fun i ↦ Fin.elim0 i⟩
  obtain ⟨W, hW, hMem, _hSub⟩ := exists_hf_pairEnumerationContainer values
    (![] : Fin 0 → V) hValues (fun i ↦ Fin.elim0 i)
  refine ⟨W, hW, (eval_boundedInternalGodelSetEqualityCompileWitness_iff _).mpr ?_⟩
  refine ⟨values, hMem, rfl, ?_, hEq, ?_⟩
  · ext x
    simp [values, zero_def]
  · simpa only [internalGodelSetEqualityCompile, Matrix.cons_val, values, raw] using hCarrier

theorem internalGodelSetEqualityCompile_eq_iff_hf_bounded_certificate {n c d : V}
    (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ n) d) (q : V) :
    q = internalGodelSetEqualityCompile n c d ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![q, n, c, d, W] boundedInternalGodelSetEqualityCompileWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalGodelSetEqualityCompileWitness hc hd
  · rintro ⟨W, _hW, h⟩
    exact boundedInternalGodelSetEqualityCompileWitness_sound h

/-- The one unbounded existential supplies an actual HF checking object
under typed-expression hypotheses; the entire checking matrix is bounded. -/
def internalGodelSetEqualityCompileVerifier : Semisentence ℒₛₑₜ 4 :=
  ∃¹ boundedInternalGodelSetEqualityCompileWitness.subst ![#1, #2, #3, #4, #0]

theorem internalGodelSetEqualityCompileVerifier_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelSetEqualityCompileVerifier :=
  (IsLevyFormula.of_bounded 𝚷
    (boundedInternalGodelSetEqualityCompileWitness_membershipBounded.subst _)).sigma

theorem evalInSet_internalGodelSetEqualityCompileVerifier_sound
    {M : V} (hM : IsTransitive M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelSetEqualityCompileVerifier →
      e 0 = internalGodelSetEqualityCompile (e 1) (e 2) (e 3) := by
  intro h
  obtain ⟨W, hW, hLocal⟩ :=
    (evalInSet_exs_iff M e Empty.elim
      (boundedInternalGodelSetEqualityCompileWitness.subst ![#1, #2, #3, #4, #0])).mp h
  have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases hW he
  have hActual := ((boundedInternalGodelSetEqualityCompileWitness_membershipBounded.subst
    (![#1, #2, #3, #4, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5)).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
      (fun i ↦ nomatch i)).mp hLocal
  apply boundedInternalGodelSetEqualityCompileWitness_sound (W := W)
  simpa only [Semiformula.eval_substs, equality_cert_val_cons, equality_cert_val_empty,
    Semiterm.val_bvar, Matrix.cons_val] using hActual

theorem evalInSet_internalGodelSetEqualityCompileVerifier_of_hf_subset
    {M : V} (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M)
    (hc : IsInternalGodelExpression (succ (e 1)) (e 2))
    (hd : IsInternalGodelExpression (succ (e 1)) (e 3)) :
    evalInSet M e Empty.elim internalGodelSetEqualityCompileVerifier ↔
      e 0 = internalGodelSetEqualityCompile (e 1) (e 2) (e 3) := by
  constructor
  · exact evalInSet_internalGodelSetEqualityCompileVerifier_sound hM e he
  · intro hq
    obtain ⟨W, hW, hAccept⟩ :=
      (internalGodelSetEqualityCompile_eq_iff_hf_bounded_certificate hc hd (e 0)).mp hq
    have hEnv : ∀ i, (W :> e) i ∈ M := Fin.cases (hHF _ hW) he
    apply (evalInSet_exs_iff M e Empty.elim
      (boundedInternalGodelSetEqualityCompileWitness.subst ![#1, #2, #3, #4, #0])).mpr
    refine ⟨W, hHF _ hW, ?_⟩
    apply ((boundedInternalGodelSetEqualityCompileWitness_membershipBounded.subst
      (![#1, #2, #3, #4, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 5)).evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv
        (fun i ↦ nomatch i)).mpr
    simpa only [Semiformula.eval_substs, equality_cert_val_cons, equality_cert_val_empty,
      Semiterm.val_bvar, Matrix.cons_val] using hAccept

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelFullOutputEqualityLocal -/

namespace FFL.FirstOrder.SetTheory
section

/-- The fixed local query [A,n,c,d,v] computes equality of the full
outputs, by first certifying actual compiled syntax, then checking truth
at the original assignment v in A. -/
def internalGodelFullOutputEqualityFormula : Semisentence ℒₛₑₜ 5 :=
  ∃¹ (internalGodelSetEqualityCompileVerifier.subst ![#0, #2, #3, #4] ⋏
    nativeAssignmentTruthVerificationFormula.subst ![#1, #2, #0, #5])

theorem internalGodelFullOutputEqualityFormula_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelFullOutputEqualityFormula :=
  ((internalGodelSetEqualityCompileVerifier_sigmaOne.rew (Rew.subst ![#0, #2, #3, #4])).and
    (nativeAssignmentTruthVerificationFormula_sigmaOne.rew (Rew.subst ![#1, #2, #0, #5]))).exs

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Eight stages suffice to answer a full equality query. The parameter
assignment graph is already present by stage three, and the compiled
syntax and its finite witness are HF. No primitive closure of M is needed. -/
theorem evalInSet_internalGodelFullOutputEqualityFormula_of_advance_eight_subset
    {α M n c d v : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hc : IsInternalGodelExpression (succ n) c) (hd : IsInternalGodelExpression (succ n) d)
    (hv : IsInternalAssignment (constructibleHierarchy α) n v) :
    evalInSet M ![constructibleHierarchy α, n, c, d,
      v] Empty.elim internalGodelFullOutputEqualityFormula ↔
      internalGodelEval (internalGodelInputAssignment (constructibleHierarchy α) n v) c =
        internalGodelEval (internalGodelInputAssignment (constructibleHierarchy α) n v) d := by
  let A := constructibleHierarchy α
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 8 by decide))
  have hAM : A ∈ M := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hnM : n ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
  have hcM : c ∈ M := hHF _ (internalGodelExpression_mem_cumulativeHierarchy_omega hc)
  have hdM : d ∈ M := hHF _ (internalGodelExpression_mem_cumulativeHierarchy_omega hd)
  have hvM : v ∈ M := hUp (show 3 ≤ 8 by decide) _
    (hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl A))
  let σ : Fin 4 → Semiterm ℒₛₑₜ Empty 6 := ![#0, #2, #3, #4]
  let τ : Fin 4 → Semiterm ℒₛₑₜ Empty 6 := ![#1, #2, #0, #5]
  have hRead (q : V) (hq : q ∈ M) :
      evalInSet M (q :> ![A, n, c, d, v]) Empty.elim
        (internalGodelSetEqualityCompileVerifier.subst σ ⋏
          nativeAssignmentTruthVerificationFormula.subst τ) ↔
      q = internalGodelSetEqualityCompile n c d ∧ IsInternalAssignment A n v ∧
        InternalSetEval A ∅ ∅ v q := by
    let e : Fin 6 → V := q :> ![A, n, c, d, v]
    have he : ∀ i, e i ∈ M :=
      Fin.cases hq (Fin.cases hAM (Fin.cases hnM (Fin.cases hcM
        (Fin.cases hdM (Fin.cases hvM (fun i ↦ Fin.elim0 i))))))
    have hσ : (fun i ↦ (σ i).val e Empty.elim) = ![q, n, c, d] := by
      funext i
      fin_cases i <;> rfl
    have hτ : (fun i ↦ (τ i).val e Empty.elim) = ![A, n, q, v] := by
      funext i
      fin_cases i <;> rfl
    have hC := evalInSet_closed_subst M internalGodelSetEqualityCompileVerifier σ e he
    have hT := evalInSet_closed_subst M nativeAssignmentTruthVerificationFormula τ e he
    rw [hσ] at hC
    rw [hτ] at hT
    have hCE := evalInSet_internalGodelSetEqualityCompileVerifier_of_hf_subset hM hHF
      ![q, n, c, d] (Fin.cases hq (Fin.cases hnM (Fin.cases hcM (Fin.cases hdM
        (fun i ↦ Fin.elim0 i))))) hc hd
    have hTE := evalInSet_nativeAssignmentTruthVerificationFormula_of_advance_eight_subset
      hα hω hM hBound hnM hq hvM
    exact (evalInSet_and_iff M e Empty.elim _ _).trans
      (and_congr (hC.trans hCE) (hT.trans hTE))
  change evalInSet M ![A, n, c, d, v] Empty.elim internalGodelFullOutputEqualityFormula ↔ _
  simp only [internalGodelFullOutputEqualityFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨rfl, _hv, hEval⟩ := (hRead q hq).mp h
    exact (internalGodelSetEqualityCompile_eval hc hd (constructibleHierarchy_isTransitive hα)
      hv).mp hEval
  · intro h
    let q := internalGodelSetEqualityCompile n c d
    have hq : q ∈ M := hHF _ (internalGodelSetEqualityCompile_mem_cumulativeHierarchy_omega hc hd)
    exact ⟨q, hq, (hRead q hq).mpr ⟨rfl, hv,
      (internalGodelSetEqualityCompile_eval hc hd (constructibleHierarchy_isTransitive hα)
        hv).mpr h⟩⟩

/-- As a pointwise subset test, compare c with its intersection with
the distinguished carrier variable. No ambient output is used as an
element parameter of the original carrier. -/
theorem evalInSet_internalGodelFullOutputEqualityFormula_subset_of_advance_eight_subset
    {α M n c v : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hc : IsInternalGodelExpression (succ n) c)
    (hv : IsInternalAssignment (constructibleHierarchy α) n v) :
    evalInSet M ![constructibleHierarchy α, n, c, internalGodelBinary 4 c (internalGodelVar 0), v]
      Empty.elim internalGodelFullOutputEqualityFormula ↔
      internalGodelEval (internalGodelInputAssignment (constructibleHierarchy α) n v) c ⊆
        constructibleHierarchy α := by
  have h0 : (0 : V) ∈ succ n := by
    let := IsOrdinal.nat hv.1
    simpa only [zero_def] using
      (IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩ : (∅ : V) ∈ succ n)
  have hVar := isInternalGodelExpression_var_iff.mpr ⟨hc.arity_mem_omega, h0⟩
  have hTag : (4 : V) ∈ (5 : V) :=
    (mem_natCast_iff_exists_fin 5 _).mpr ⟨(4 : Fin 5), rfl⟩
  have hD := isInternalGodelExpression_binary_iff.mpr ⟨hTag, hc, hVar⟩
  rw [evalInSet_internalGodelFullOutputEqualityFormula_of_advance_eight_subset hα hω hM hBound hc
    hD hv,
    internalGodelEval_binary, internalGodelBinaryValue_four, internalGodelEval_var,
    internalGodelInputAssignment_zero hv]
  constructor
  · intro he x hx
    rw [he] at hx
    exact (mem_inter_iff.mp hx).2
  · intro hSub
    apply mem_ext
    intro x
    exact ⟨fun hx ↦ mem_inter_iff.mpr ⟨hx, hSub x hx⟩, fun hx ↦ (mem_inter_iff.mp hx).1⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelFullOutputEqualityCollection -/

namespace FFL.FirstOrder.SetTheory
section

/-- A literal grammar certificate uses the existing sparse evaluation
checker with a checked empty raw environment. Only actual finite graphs
are needed; no whole syntax checker or local ZF assumption occurs. -/
def internalGodelExpressionGrammarFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
    (boundedNumeralGraph 0 #4 ⋏ boundedInternalGodelEvaluationWitness #3 #4 #5 #6 #2 #1 #0)

theorem internalGodelExpressionGrammarFormula_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelExpressionGrammarFormula :=
  (IsLevyFormula.of_bounded 𝚷
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedInternalGodelEvaluationWitness_membershipBounded _ _ _ _ _ _
        _))).sigma.exs.exs.exs.exs

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem query_empty_value (i : V) : (∅ : V) ‘ i = ∅ := by
  apply subset_antisymm ?_ (empty_subset _)
  intro x hx
  unfold value at hx
  obtain ⟨_, y, _, hy⟩ := mem_sep_iff.mp hx
  exact (not_mem_empty hy).elim

/-- Exact grammar checking in any transitive local carrier containing
HF. Closure is used only in HF to produce actual finite witnesses, not
asserted of the local carrier M. -/
theorem evalInSet_internalGodelExpressionGrammarFormula_of_hf_subset {M : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M)
    (e : Fin 2 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim internalGodelExpressionGrammarFormula ↔
      IsInternalGodelExpression (e 0) (e 1) := by
  let φ : Semisentence ℒₛₑₜ 7 :=
    boundedNumeralGraph 0 #4 ⋏ boundedInternalGodelEvaluationWitness #3 #4 #5 #6 #2 #1 #0
  have hφ : IsMembershipBounded φ :=
    .and (boundedNumeralGraph_membershipBounded _ _)
      (boundedInternalGodelEvaluationWitness_membershipBounded _ _ _ _ _ _ _)
  have hAt (z y D B f : V) (hz : z ∈ M) (hy : y ∈ M)
      (hD : D ∈ M) (hB : B ∈ M) (hf : f ∈ M) :
      evalInSet M (f :> B :> D :> y :> z :> e) Empty.elim φ ↔
        V ⊧/(f :> B :> D :> y :> z :> e) φ :=
    hφ.evalInSet_iff (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim
      (Fin.cases hf (Fin.cases hB (Fin.cases hD (Fin.cases hy (Fin.cases hz he)))))
      (fun i ↦ nomatch i)
  simp only [internalGodelExpressionGrammarFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨z, hz, y, hy, D, hD, B, hB, f, hf, h⟩
    have hActual := (hAt z y D B f hz hy hD hB hf).mp h
    simp only [φ, LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq] at hActual
    exact (boundedInternalGodelEvaluationWitness_sound #3 #4 #5 #6 #2 #1 #0
      (f :> B :> D :> y :> z :> e) Empty.elim hActual.2).1
  · intro hc
    have hClosed : IsClosedUnderGodelOperations
        (fun x : V ↦ x ∈ cumulativeHierarchy (ω : V)) := by
      simpa only [constructibleHierarchy_omega_eq_cumulativeHierarchy] using
        (constructibleHierarchy_limit_godelClosed (V := V) isLimitOrdinal_omega)
    have hEmpty : (∅ : V) ∈ cumulativeHierarchy (ω : V) :=
      isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
    obtain ⟨f, hf, _hFin, hGraph, hPair⟩ :=
      hc.exists_finite_evaluationGraph_mem hClosed hEmpty
        (fun i _hi ↦ query_empty_value i ▸ hEmpty)
    have hD := IsOrdinal.ω.domain_mem_cumulativeHierarchy hf
    have hB := IsOrdinal.ω.range_mem_cumulativeHierarchy hf
    have hy : internalGodelEval (∅ : V) (e 1) ∈ cumulativeHierarchy (ω : V) := by
      have hPairHF := (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive f hf _ hPair
      simpa only [kpair.π₂_kpair] using IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hPairHF
    refine ⟨∅, hHF _ hEmpty, internalGodelEval ∅ (e 1), hHF _ hy,
      domain f, hHF _ hD, range f, hHF _ hB, f, hHF _ hf, ?_⟩
    apply (hAt _ _ _ _ _ (hHF _ hEmpty) (hHF _ hy) (hHF _ hD) (hHF _ hB) (hHF _ hf)).mpr
    simp only [φ, LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
      eval_boundedNumeralGraph_iff, eval_boundedInternalGodelEvaluationWitness, Semiterm.val_bvar,
      Matrix.cons_val]
    exact ⟨rfl, mem_domain_of_kpair_mem hPair, hGraph.2.1.mem_function, hGraph, hPair⟩
/-- Homogeneous query rows use two native pairs. This layout puts every
valid row in seven stages, even when the assignment values are infinite. -/
noncomputable def internalGodelEqualityQuery (n c d v : V) : V := ⟨⟨n, c⟩ₖ, ⟨d, v⟩ₖ⟩ₖ

instance internalGodelEqualityQuery.definable :
    ℒₛₑₜ-function₄[V] internalGodelEqualityQuery := by
  unfold internalGodelEqualityQuery
  exact Language.DefinableFunction₂.comp (F := kpair)
    (Language.DefinableFunction₂.comp (F := kpair) (.projection 0) (.projection 1))
    (Language.DefinableFunction₂.comp (F := kpair) (.projection 2) (.projection 3))

/-- Full ambient output equality, with native code and assignment guards.
This predicate is false on malformed raw rows. -/
def IsInternalGodelFullOutputEqualityQuery (A z : V) : Prop :=
  ∃ n c d v, z = internalGodelEqualityQuery n c d v ∧
    IsInternalGodelExpression (succ n) c ∧ IsInternalGodelExpression (succ n) d ∧
    IsInternalAssignment A n v ∧
      internalGodelEval (internalGodelInputAssignment A n v) c =
        internalGodelEval (internalGodelInputAssignment A n v) d

instance IsInternalGodelFullOutputEqualityQuery.definable :
    ℒₛₑₜ-relation[V] IsInternalGodelFullOutputEqualityQuery := by
  unfold IsInternalGodelFullOutputEqualityQuery
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  have hRow : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      w 5 = internalGodelEqualityQuery (w 3) (w 2) (w 1) (w 0)) :=
    Language.DefinableRel.comp (P := Eq) (.projection 5)
      (Language.DefinableFunction₄.comp (F := internalGodelEqualityQuery)
        (.projection 3) (.projection 2) (.projection 1) (.projection 0))
  have hC : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      IsInternalGodelExpression (succ (w 3)) (w 2)) :=
    Language.DefinableRel.comp (P := IsInternalGodelExpression)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 3)) (.projection 2)
  have hD : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      IsInternalGodelExpression (succ (w 3)) (w 1)) :=
    Language.DefinableRel.comp (P := IsInternalGodelExpression)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 3)) (.projection 1)
  have hv : Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      IsInternalAssignment (w 4) (w 3) (w 0)) := by zdef
  have hInput : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 6 → V ↦
      internalGodelInputAssignment (w 4) (w 3) (w 0)) :=
    Language.DefinableFunction₃.comp (F := internalGodelInputAssignment)
      (.projection 4) (.projection 3) (.projection 0)
  have hEq := Language.DefinableRel.comp (P := Eq)
    (Language.DefinableFunction₂.comp (F := internalGodelEval) hInput (.projection 2))
    (Language.DefinableFunction₂.comp (F := internalGodelEval) hInput (.projection 1))
  exact hRow.and (hC.and (hD.and (hv.and hEq)))

def boundedInternalGodelEqualityQueryGuard : Semisentence ℒₛₑₜ 9 :=
  boundedKPairGraph #7 #1 #0 ⋏
    (boundedKPairGraph #1 #6 #5 ⋏
      (boundedKPairGraph #0 #4 #3 ⋏
        (boundedInsertGraph #2 #6 #6 ⋏
          (boundedNaturalGraph #6 ⋏ boundedFunctionGraph #3 #6 #8))))

theorem boundedInternalGodelEqualityQueryGuard_membershipBounded :
    IsMembershipBounded boundedInternalGodelEqualityQueryGuard :=
  .and (boundedKPairGraph_membershipBounded _ _ _)
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (boundedKPairGraph_membershipBounded _ _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (.and (boundedNaturalGraph_membershipBounded _) (boundedFunctionGraph_membershipBounded
            _ _ _)))))

theorem eval_boundedInternalGodelEqualityQueryGuard_iff (e : Fin 9 → V) :
    V ⊧/e boundedInternalGodelEqualityQueryGuard ↔
      e 7 = ⟨e 1, e 0⟩ₖ ∧ e 1 = ⟨e 6, e 5⟩ₖ ∧ e 0 = ⟨e 4, e 3⟩ₖ ∧
        e 2 = succ (e 6) ∧ e 6 ∈ (ω : V) ∧ e 3 ∈ (e 8) ^ (e 6) := by
  simp only [boundedInternalGodelEqualityQueryGuard, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_boundedKPairGraph_iff, eval_boundedInsertGraph_iff,
    eval_boundedNaturalGraph_iff, eval_boundedFunctionGraph_iff, Semiterm.val_bvar, succ]

/-- Membership formula on arbitrary raw rows. Native expression and
assignment guards precede the pointwise full-output truth query. The
seven witnesses are n, c, d, v, N, u, w, where u, w are the two component pairs. -/
def internalGodelFullOutputEqualityQueryFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
    (boundedInternalGodelEqualityQueryGuard ⋏
      (internalGodelExpressionGrammarFormula.subst ![#2, #5] ⋏
        (internalGodelExpressionGrammarFormula.subst ![#2, #4] ⋏
          internalGodelFullOutputEqualityFormula.subst ![#8, #6, #5, #4, #3])))

theorem internalGodelFullOutputEqualityQueryFormula_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelFullOutputEqualityQueryFormula :=
  (((IsLevyFormula.of_bounded 𝚺
    boundedInternalGodelEqualityQueryGuard_membershipBounded).of_zero).and
    ((internalGodelExpressionGrammarFormula_sigmaOne.rew (Rew.subst ![#2, #5])).and
      ((internalGodelExpressionGrammarFormula_sigmaOne.rew (Rew.subst ![#2, #4])).and
        (internalGodelFullOutputEqualityFormula_sigmaOne.rew (Rew.subst ![#8, #6, #5, #4,
          #3]))))).exs.exs.exs.exs.exs.exs.exs

/-- Full local membership equivalence, including malformed rows. No
external grammar premise is needed: both native code guards are checked
by literal HF computation certificates inside the formula. -/
theorem evalInSet_internalGodelFullOutputEqualityQueryFormula_of_advance_eight_subset
    {α M z : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hz : z ∈ M) :
    evalInSet M ![z, constructibleHierarchy α] Empty.elim
      internalGodelFullOutputEqualityQueryFormula ↔
        IsInternalGodelFullOutputEqualityQuery (constructibleHierarchy α) z := by
  let A := constructibleHierarchy α
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (subset_trans (constructibleHierarchy_advance_mono hα (show 0 ≤ 8 by decide)) hBound)
  have hA : A ∈ M :=
    hBound _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 8 by decide) _
      (constructibleHierarchy_mem_succ hα))
  let σC : Fin 2 → Semiterm ℒₛₑₜ Empty 9 := ![#2, #5]
  let σD : Fin 2 → Semiterm ℒₛₑₜ Empty 9 := ![#2, #4]
  let τ : Fin 5 → Semiterm ℒₛₑₜ Empty 9 := ![#8, #6, #5, #4, #3]
  have hRead (n c d v N u w : V) (hn : n ∈ M) (hc : c ∈ M) (hd : d ∈ M)
      (hv : v ∈ M) (hN : N ∈ M) (hu : u ∈ M) (hw : w ∈ M) :
      evalInSet M (w :> u :> N :> v :> d :> c :> n :> ![z, A]) Empty.elim
        (boundedInternalGodelEqualityQueryGuard ⋏
          (internalGodelExpressionGrammarFormula.subst σC ⋏
            (internalGodelExpressionGrammarFormula.subst σD ⋏
              internalGodelFullOutputEqualityFormula.subst τ))) ↔
      z = ⟨u, w⟩ₖ ∧ u = ⟨n, c⟩ₖ ∧ w = ⟨d, v⟩ₖ ∧ N = succ n ∧
        IsInternalGodelExpression (succ n) c ∧ IsInternalGodelExpression (succ n) d ∧
        IsInternalAssignment A n v ∧
          internalGodelEval (internalGodelInputAssignment A n v) c =
            internalGodelEval (internalGodelInputAssignment A n v) d := by
    let e : Fin 9 → V := w :> u :> N :> v :> d :> c :> n :> ![z, A]
    have he : ∀ i, e i ∈ M :=
      Fin.cases hw (Fin.cases hu (Fin.cases hN (Fin.cases hv (Fin.cases hd
        (Fin.cases hc (Fin.cases hn (Fin.cases hz (Fin.cases hA (fun i ↦ Fin.elim0 i)))))))))
    have hGuard := (boundedInternalGodelEqualityQueryGuard_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)).trans
      (eval_boundedInternalGodelEqualityQueryGuard_iff e)
    have hEnvC : (fun i ↦ (σC i).val e Empty.elim) = ![N, c] := by
      funext i
      fin_cases i <;> rfl
    have hEnvD : (fun i ↦ (σD i).val e Empty.elim) = ![N, d] := by
      funext i
      fin_cases i <;> rfl
    have hEnvT : (fun i ↦ (τ i).val e Empty.elim) = ![A, n, c, d, v] := by
      funext i
      fin_cases i <;> rfl
    have hC := evalInSet_closed_subst M internalGodelExpressionGrammarFormula σC e he
    have hD := evalInSet_closed_subst M internalGodelExpressionGrammarFormula σD e he
    have hT := evalInSet_closed_subst M internalGodelFullOutputEqualityFormula τ e he
    rw [hEnvC] at hC
    rw [hEnvD] at hD
    rw [hEnvT] at hT
    have hCE := hC.trans (evalInSet_internalGodelExpressionGrammarFormula_of_hf_subset hM hHF
      ![N, c] (Fin.cases hN (Fin.cases hc (fun i ↦ Fin.elim0 i))))
    have hDE := hD.trans (evalInSet_internalGodelExpressionGrammarFormula_of_hf_subset hM hHF
      ![N, d] (Fin.cases hN (Fin.cases hd (fun i ↦ Fin.elim0 i))))
    have hPrefix :
        evalInSet M e Empty.elim
          (boundedInternalGodelEqualityQueryGuard ⋏
            (internalGodelExpressionGrammarFormula.subst σC ⋏
              (internalGodelExpressionGrammarFormula.subst σD ⋏
                internalGodelFullOutputEqualityFormula.subst τ))) ↔
        (z = ⟨u, w⟩ₖ ∧ u = ⟨n, c⟩ₖ ∧ w = ⟨d, v⟩ₖ ∧ N = succ n ∧
          n ∈ (ω : V) ∧ v ∈ A ^ n) ∧
          IsInternalGodelExpression N c ∧ IsInternalGodelExpression N d ∧
            evalInSet M ![A, n, c, d, v] Empty.elim internalGodelFullOutputEqualityFormula := by
      simp only [evalInSet_and_iff, hGuard, hCE, hDE, hT]
      rfl
    rw [hPrefix]
    constructor
    · rintro ⟨⟨hZ, hU, hW, hSucc, hnω, hvFn⟩, hC, hD, hTruth⟩
      have hCG : IsInternalGodelExpression (succ n) c := hSucc ▸ hC
      have hDG : IsInternalGodelExpression (succ n) d := hSucc ▸ hD
      have hvG : IsInternalAssignment A n v := ⟨hnω, hvFn⟩
      exact ⟨hZ, hU, hW, hSucc, hCG, hDG, hvG,
        (evalInSet_internalGodelFullOutputEqualityFormula_of_advance_eight_subset
          hα hω hM hBound hCG hDG hvG).mp hTruth⟩
    · rintro ⟨hZ, hU, hW, hSucc, hC, hD, hvG, hEq⟩
      exact ⟨⟨hZ, hU, hW, hSucc, hvG.1, hvG.2⟩, hSucc.symm ▸ hC, hSucc.symm ▸ hD,
        (evalInSet_internalGodelFullOutputEqualityFormula_of_advance_eight_subset
          hα hω hM hBound hC hD hvG).mpr hEq⟩
  simp only [internalGodelFullOutputEqualityQueryFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨n, hn, c, hc, d, hd, v, hv, N, hN, u, hu, w, hw, hCheck⟩
    obtain ⟨hZ, hU, hW, _hSucc, hC, hD, hvG, hEq⟩ :=
      (hRead n c d v N u w hn hc hd hv hN hu hw).mp hCheck
    exact ⟨n, c, d, v, by simpa only [internalGodelEqualityQuery, hU, hW] using hZ, hC, hD, hvG,
      hEq⟩
  · rintro ⟨n, c, d, v, hZ, hC, hD, hvG, hEq⟩
    have hPair {a b : V} (h : (⟨a, b⟩ₖ : V) ∈ M) : a ∈ M ∧ b ∈ M :=
      kpair_components_mem_of_mem_transitive (U := {x : V | x ∈ M})
        (fun a ha b hb ↦ hM.transitive a ha b hb) h
    have hRecord : internalGodelEqualityQuery n c d v ∈ M := hZ ▸ hz
    have hParts := hPair (show (⟨⟨n, c⟩ₖ, ⟨d, v⟩ₖ⟩ₖ : V) ∈ M from hRecord)
    have hNC := hPair hParts.1
    have hDV := hPair hParts.2
    have hN : succ n ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hvG.1))
    exact ⟨n, hNC.1, c, hNC.2, d, hDV.1, v, hDV.2, succ n, hN, ⟨n, c⟩ₖ, hParts.1, ⟨d, v⟩ₖ, hParts.2,
      (hRead n c d v (succ n) ⟨n, c⟩ₖ ⟨d, v⟩ₖ hNC.1 hNC.2 hDV.1 hDV.2 hN hParts.1 hParts.2).mpr
        ⟨hZ, rfl, rfl, rfl, hC, hD, hvG, hEq⟩⟩

/-- The whole relation is separated from a genuine set-sized pool. The
pool is only an ambient construction device, not a local parameter. -/
noncomputable def internalGodelFullOutputEqualityQueries (A : V) : V :=
  sep (((cumulativeHierarchy (ω : V)) ×ˢ (cumulativeHierarchy (ω : V))) ×ˢ
      ((cumulativeHierarchy (ω : V)) ×ˢ internalFiniteAssignments A))
    (IsInternalGodelFullOutputEqualityQuery A)
    (Language.DefinableRel.comp (P := IsInternalGodelFullOutputEqualityQuery)
      (.const A) (.projection 0))

theorem mem_internalGodelFullOutputEqualityQueries_iff {A z : V} :
    z ∈ internalGodelFullOutputEqualityQueries A ↔ IsInternalGodelFullOutputEqualityQuery A z := by
  rw [internalGodelFullOutputEqualityQueries, mem_sep_iff]
  constructor
  · exact And.right
  · intro h
    obtain ⟨n, c, d, v, rfl, hc, hd, hv, hEq⟩ := h
    refine ⟨?_, n, c, d, v, rfl, hc, hd, hv, hEq⟩
    exact kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr
      ⟨mem_cumulativeHierarchy_omega_of_mem_omega hv.1,
        internalGodelExpression_mem_cumulativeHierarchy_omega hc⟩,
      kpair_mem_iff.mpr ⟨internalGodelExpression_mem_cumulativeHierarchy_omega hd,
        hv.mem_internalFiniteAssignments⟩⟩

instance internalGodelFullOutputEqualityQueries.membership_definable :
    ℒₛₑₜ-relation[V] (fun z A : V ↦ z ∈ internalGodelFullOutputEqualityQueries A) := by
  have h := Language.DefinableRel.comp (L := ℒₛₑₜ) (P :=
    IsInternalGodelFullOutputEqualityQuery (V := V))
    (.projection (1 : Fin 2)) (.projection 0)
  apply h.of_iff
  intro e
  exact mem_internalGodelFullOutputEqualityQueries_iff

instance internalGodelFullOutputEqualityQueries.definable :
    ℒₛₑₜ-function₁[V] internalGodelFullOutputEqualityQueries := by
  let : ℒₛₑₜ-relation[V] (fun a b : V ↦ a ∈ b) := by zdef
  have h : ℒₛₑₜ-relation[V] (fun S A : V ↦
      ∀ z, z ∈ S ↔ IsInternalGodelFullOutputEqualityQuery A z) := by zdef
  apply h.of_iff
  intro e
  simp only [mem_ext_iff, mem_internalGodelFullOutputEqualityQueries_iff]
  rfl

theorem internalGodelEqualityQuery_mem_iff {A n c d v : V} :
    internalGodelEqualityQuery n c d v ∈ internalGodelFullOutputEqualityQueries A ↔
      IsInternalGodelExpression (succ n) c ∧ IsInternalGodelExpression (succ n) d ∧
      IsInternalAssignment A n v ∧
        internalGodelEval (internalGodelInputAssignment A n v) c =
          internalGodelEval (internalGodelInputAssignment A n v) d := by
  rw [mem_internalGodelFullOutputEqualityQueries_iff]
  constructor
  · rintro ⟨n', c', d', v', hRow, hc, hd, hv, hEq⟩
    change (⟨⟨n, c⟩ₖ, ⟨d, v⟩ₖ⟩ₖ : V) = ⟨⟨n', c'⟩ₖ, ⟨d', v'⟩ₖ⟩ₖ at hRow
    obtain ⟨hNC, hDV⟩ := kpair_iff.mp hRow
    obtain ⟨rfl, rfl⟩ := kpair_iff.mp hNC
    obtain ⟨rfl, rfl⟩ := kpair_iff.mp hDV
    exact ⟨hc, hd, hv, hEq⟩
  · rintro ⟨hc, hd, hv, hEq⟩
    exact ⟨n, c, d, v, rfl, hc, hd, hv, hEq⟩

/-- The actual row bound is seven successors: the syntax pair is HF,
the assignment is at +3, its pair with d is at +5, and the outer pair
is at +7. No whole assignment universe is needed for this bound. -/
theorem internalGodelEqualityQuery_mem_constructibleHierarchy_advance_seven
    {α n c d v : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hc : IsInternalGodelExpression (succ n) c) (hd : IsInternalGodelExpression (succ n) d)
    (hv : IsInternalAssignment (constructibleHierarchy α) n v) :
    internalGodelEqualityQuery n c d v ∈
      constructibleHierarchy (constructibleStageAdvance α 7) := by
  have hHF := cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω
  have hNC : (⟨n, c⟩ₖ : V) ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
      (internalGodelExpression_mem_cumulativeHierarchy_omega hc)
  have hV := hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl _)
  have hDV : (⟨d, v⟩ₖ : V) ∈ constructibleHierarchy (constructibleStageAdvance α 5) := by
    simpa only [constructibleStageAdvance] using
      kpair_mem_constructibleHierarchy_advance_two (constructibleStageAdvance_isOrdinal hα 3)
        (constructibleHierarchy_advance_mono hα (show 0 ≤ 3 by decide) _
          (hHF _ (internalGodelExpression_mem_cumulativeHierarchy_omega hd))) hV
  simpa only [internalGodelEqualityQuery, constructibleStageAdvance] using
    kpair_mem_constructibleHierarchy_advance_two (constructibleStageAdvance_isOrdinal hα 5)
      (constructibleHierarchy_advance_mono hα (show 0 ≤ 5 by decide) _ (hHF _ hNC)) hDV

/-- Whole equality-query collection is admitted at +9 by one Def step
over +8. The membership formula is exact on every raw row in that stage;
the satisfaction relation is not used as a parameter. -/
theorem internalGodelFullOutputEqualityQueries_mem_constructibleHierarchy_advance_nine
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    internalGodelFullOutputEqualityQueries (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance α 9) := by
  change internalGodelFullOutputEqualityQueries (constructibleHierarchy α) ∈
    constructibleHierarchy (succ (constructibleStageAdvance α 8))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hα 8)]
  apply mem_definablePowerSet_of_evalInSet internalGodelFullOutputEqualityQueryFormula
    ![constructibleHierarchy α]
  · intro i
    fin_cases i
    exact constructibleHierarchy_advance_mono hα (show 1 ≤ 8 by decide) _
      (constructibleHierarchy_mem_succ hα)
  · intro z hz
    obtain ⟨n, c, d, v, rfl, hc, hd, hv, _hEq⟩ :=
      mem_internalGodelFullOutputEqualityQueries_iff.mp hz
    exact constructibleHierarchy_advance_mono hα (show 7 ≤ 8 by decide) _
      (internalGodelEqualityQuery_mem_constructibleHierarchy_advance_seven hα hω hc hd hv)
  · intro z hz
    exact mem_internalGodelFullOutputEqualityQueries_iff.trans
      (evalInSet_internalGodelFullOutputEqualityQueryFormula_of_advance_eight_subset hα hω
        (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hα 8))
        (subset_refl _) hz).symm

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelIndependentEqualityLocal -/

namespace FFL.FirstOrder.SetTheory
section

/-- Independent full-output equality, with slots A,n,c,v,m,d,w.
The witnesses choose a common parameter graph, two index maps, and the
two actual reindexed codes. No output set is passed as a parameter. -/
def internalGodelIndependentEqualityFormula : Semisentence ℒₛₑₜ 7 :=
  ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
    (internalGodelParameterAmalgamationFormula.subst ![#6, #7, #10, #9, #12, #5, #4, #3, #2] ⋏
      (internalGodelReindexVerifier.subst ![#1, #3, #8] ⋏
        (internalGodelReindexVerifier.subst ![#0, #2, #11] ⋏
          internalGodelFullOutputEqualityFormula.subst ![#6, #5, #1, #0, #4])))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every independently parameterized full-output equality query is
decided at advance eight. Soundness does not depend on which common
assignment was supplied; completeness chooses an actual native one.
Neither output is assumed to be an element of the ambient carrier. -/
theorem evalInSet_internalGodelIndependentEqualityFormula_of_advance_eight_subset
    {α M n c v m d w : V} (hα : IsOrdinal α)
    (hω : (ω : V) ⊆ constructibleHierarchy α) (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M)
    (hc : IsInternalGodelExpression (succ n) c)
    (hv : IsInternalAssignment (constructibleHierarchy α) n v)
    (hd : IsInternalGodelExpression (succ m) d)
    (hw : IsInternalAssignment (constructibleHierarchy α) m w) :
    evalInSet M ![constructibleHierarchy α, n, c, v, m, d, w] Empty.elim
      internalGodelIndependentEqualityFormula ↔
      internalGodelEval (internalGodelInputAssignment (constructibleHierarchy α) n v) c =
        internalGodelEval (internalGodelInputAssignment (constructibleHierarchy α) m w) d := by
  let A := constructibleHierarchy α
  let Equal := internalGodelEval (internalGodelInputAssignment A n v) c =
    internalGodelEval (internalGodelInputAssignment A m w) d
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 8 by decide))
  have hAM : A ∈ M := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hNat {k : V} (hk : k ∈ (ω : V)) : k ∈ M :=
    hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hk)
  have hAssign {k u : V} (hu : IsInternalAssignment A k u) : u ∈ M :=
    hUp (show 3 ≤ 8 by decide) _ (hu.mem_constructibleHierarchy_advance_three hα hω (subset_refl A))
  have hCode {k r : V} (hr : IsInternalGodelExpression k r) : r ∈ M :=
    hHF _ (internalGodelExpression_mem_cumulativeHierarchy_omega hr)
  let σA : Fin 9 → Semiterm ℒₛₑₜ Empty 13 := ![#6, #7, #10, #9, #12, #5, #4, #3, #2]
  let σL : Fin 3 → Semiterm ℒₛₑₜ Empty 13 := ![#1, #3, #8]
  let σR : Fin 3 → Semiterm ℒₛₑₜ Empty 13 := ![#0, #2, #11]
  let σE : Fin 5 → Semiterm ℒₛₑₜ Empty 13 := ![#6, #5, #1, #0, #4]
  have hRead (k u ρ χ p q : V)
      (hkM : k ∈ M) (huM : u ∈ M) (hρM : ρ ∈ M) (hχM : χ ∈ M)
      (hpM : p ∈ M) (hqM : q ∈ M) :
      evalInSet M (q :> p :> χ :> ρ :> u :> k :> ![A, n, c, v, m, d, w]) Empty.elim
        (internalGodelParameterAmalgamationFormula.subst σA ⋏
          (internalGodelReindexVerifier.subst σL ⋏
            (internalGodelReindexVerifier.subst σR ⋏
              internalGodelFullOutputEqualityFormula.subst σE))) ↔
        IsInternalGodelParameterAmalgamation A n m v w k u ρ χ ∧
          p = internalGodelReindex ρ c ∧ q = internalGodelReindex χ d ∧ Equal := by
    let e : Fin 13 → V := q :> p :> χ :> ρ :> u :> k :> ![A, n, c, v, m, d, w]
    have he : ∀ i, e i ∈ M :=
      Fin.cases hqM (Fin.cases hpM (Fin.cases hχM (Fin.cases hρM (Fin.cases huM
        (Fin.cases hkM (Fin.cases hAM (Fin.cases (hNat hv.1) (Fin.cases (hCode hc)
          (Fin.cases (hAssign hv) (Fin.cases (hNat hw.1) (Fin.cases (hCode hd)
            (Fin.cases (hAssign hw) (fun i ↦ Fin.elim0 i)))))))))))))
    have ha : (fun i ↦ (σA i).val e Empty.elim) = ![A, n, m, v, w, k, u, ρ, χ] := by
      funext i
      fin_cases i <;> rfl
    have hl : (fun i ↦ (σL i).val e Empty.elim) = ![p, ρ, c] := by
      funext i
      fin_cases i <;> rfl
    have hr : (fun i ↦ (σR i).val e Empty.elim) = ![q, χ, d] := by
      funext i
      fin_cases i <;> rfl
    have hq : (fun i ↦ (σE i).val e Empty.elim) = ![A, k, p, q, u] := by
      funext i
      fin_cases i <;> rfl
    have hAE : ∀ i, (![A, n, m, v, w, k, u, ρ, χ] : Fin 9 → V) i ∈ M :=
      Fin.cases hAM (Fin.cases (hNat hv.1) (Fin.cases (hNat hw.1) (Fin.cases (hAssign hv)
        (Fin.cases (hAssign hw) (Fin.cases hkM (Fin.cases huM (Fin.cases hρM
          (Fin.cases hχM (fun i ↦ Fin.elim0 i)))))))))
    have hA := evalInSet_closed_subst M internalGodelParameterAmalgamationFormula σA e he
    rw [ha] at hA
    have hAmExact :=
      hA.trans (evalInSet_internalGodelParameterAmalgamationFormula_of_advance_four_subset
      hα hω hM (hUp (show 4 ≤ 8 by decide)) hAE)
    have hL := evalInSet_closed_subst M internalGodelReindexVerifier σL e he
    have hR := evalInSet_closed_subst M internalGodelReindexVerifier σR e he
    have hE := evalInSet_closed_subst M internalGodelFullOutputEqualityFormula σE e he
    rw [hl] at hL
    rw [hr] at hR
    rw [hq] at hE
    change evalInSet M e Empty.elim _ ↔ _
    rw [evalInSet_and_iff, hAmExact]
    refine and_congr_right (fun hAm ↦ ?_)
    obtain ⟨_, _, hu, hρ, hχ, hρEq, hχEq⟩ := hAm
    have hρHF := internalGodelReindexMap_mem_cumulativeHierarchy_omega
      (ω_succ_closed hv.1) (ω_succ_closed hu.1) hρ
    have hχHF := internalGodelReindexMap_mem_cumulativeHierarchy_omega
      (ω_succ_closed hw.1) (ω_succ_closed hu.1) hχ
    have hpExact := hL.trans (evalInSet_internalGodelReindexVerifier_of_hf_subset hM hHF
      ![p, ρ, c] (Fin.cases hpM (Fin.cases hρM (Fin.cases (hCode hc) (fun i ↦
        Fin.elim0 i)))) hc hρHF)
    have hqExact := hR.trans (evalInSet_internalGodelReindexVerifier_of_hf_subset hM hHF
      ![q, χ, d] (Fin.cases hqM (Fin.cases hχM (Fin.cases (hCode hd) (fun i ↦
        Fin.elim0 i)))) hd hχHF)
    rw [evalInSet_and_iff, hpExact]
    refine and_congr_right (fun hp ↦ ?_)
    rw [evalInSet_and_iff, hqExact]
    refine and_congr_right (fun hq' ↦ ?_)
    change p = internalGodelReindex ρ c at hp
    change q = internalGodelReindex χ d at hq'
    rw [hE, hp, hq',
      evalInSet_internalGodelFullOutputEqualityFormula_of_advance_eight_subset hα hω hM hBound
        (hc.reindex (ω_succ_closed hu.1) hρ) (hd.reindex (ω_succ_closed hu.1) hχ) hu]
    unfold Equal
    rw [hc.eval_reindex (fun i hi ↦ (hρEq i hi).symm),
      hd.eval_reindex (fun i hi ↦ (hχEq i hi).symm)]
  change evalInSet M ![A, n, c, v, m, d, w] Empty.elim internalGodelIndependentEqualityFormula ↔
    Equal
  simp only [internalGodelIndependentEqualityFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨k, hk, u, hu, ρ, hρ, χ, hχ, p, hp, q, hq, h⟩
    exact ((hRead k u ρ χ p q hk hu hρ hχ hp hq).mp h).2.2.2
  · intro hEqual
    obtain ⟨k, u, ρ, χ, hu, hρ, hχ, hρEq, hχEq⟩ := hv.amalgamate_godelInputs hw
    let p := internalGodelReindex ρ c
    let q := internalGodelReindex χ d
    have hkM := hNat hu.1
    have huM := hAssign hu
    have hρM : ρ ∈ M := hHF _ (internalGodelReindexMap_mem_cumulativeHierarchy_omega
      (ω_succ_closed hv.1) (ω_succ_closed hu.1) hρ)
    have hχM : χ ∈ M := hHF _ (internalGodelReindexMap_mem_cumulativeHierarchy_omega
      (ω_succ_closed hw.1) (ω_succ_closed hu.1) hχ)
    have hpM : p ∈ M := hCode (hc.reindex (ω_succ_closed hu.1) hρ)
    have hqM : q ∈ M := hCode (hd.reindex (ω_succ_closed hu.1) hχ)
    exact ⟨k, hkM, u, huM, ρ, hρM, χ, hχM, p, hpM, q, hqM,
      (hRead k u ρ χ p q hkM huM hρM hχM hpM hqM).mpr
        ⟨⟨hv, hw, hu, hρ, hχ, hρEq, hχEq⟩, rfl, rfl, hEqual⟩⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelExpressionDepthCollection -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A depth-table row is the actual native pair [depth,code], with some
native finite arity certifying the code's grammar. -/
def IsInternalGodelDepthTableRow (z : V) : Prop :=
  ∃ d c n : V, z = ⟨d, c⟩ₖ ∧ IsInternalGodelExpression n c ∧ d = internalGodelExpressionDepth c

instance IsInternalGodelDepthTableRow.definable :
    ℒₛₑₜ-predicate[V] IsInternalGodelDepthTableRow := by
  unfold IsInternalGodelDepthTableRow
  zdef

/-- The whole genuine graph is a subset of HF; arity is not stored in
the row, and neither a global satisfaction set nor an HF universe is a parameter. -/
noncomputable def internalGodelExpressionDepthTable : V :=
  sep (cumulativeHierarchy (ω : V)) IsInternalGodelDepthTableRow
    IsInternalGodelDepthTableRow.definable

theorem internalGodelDepthTableRow_mem_cumulativeHierarchy_omega {z : V}
    (hz : IsInternalGodelDepthTableRow z) : z ∈ cumulativeHierarchy (ω : V) := by
  obtain ⟨d, c, n, rfl, hc, rfl⟩ := hz
  exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (mem_cumulativeHierarchy_omega_of_mem_omega (internalGodelExpressionDepth_mem_omega hc))
    hc.mem_cumulativeHierarchy_omega

theorem mem_internalGodelExpressionDepthTable_iff {z : V} :
    z ∈ (internalGodelExpressionDepthTable : V) ↔ IsInternalGodelDepthTableRow z := by
  unfold internalGodelExpressionDepthTable
  rw [mem_sep_iff]
  exact ⟨And.right, fun h ↦ ⟨internalGodelDepthTableRow_mem_cumulativeHierarchy_omega h, h⟩⟩

theorem internalGodelExpressionDepthTable_row_iff {d c : V} :
    (⟨d, c⟩ₖ : V) ∈ (internalGodelExpressionDepthTable : V) ↔
      (∃ n : V, IsInternalGodelExpression n c) ∧ d = internalGodelExpressionDepth c := by
  rw [mem_internalGodelExpressionDepthTable_iff]
  constructor
  · rintro ⟨d', c', n, hPair, hc, hd⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.mp hPair
    exact ⟨⟨n, hc⟩, hd⟩
  · rintro ⟨⟨n, hc⟩, hd⟩
    exact ⟨d, c, n, rfl, hc, hd⟩

theorem internalGodelExpressionDepthTable_code_iff {n c : V}
    (hc : IsInternalGodelExpression n c) (d : V) :
    (⟨d, c⟩ₖ : V) ∈ (internalGodelExpressionDepthTable : V) ↔ d = internalGodelExpressionDepth c :=
  internalGodelExpressionDepthTable_row_iff.trans
    ⟨And.right, fun h ↦ ⟨⟨n, hc⟩, h⟩⟩

/-- Literal row recognition: first check the native pair, then the
native grammar certificate, and finally the exact native depth certificate. -/
def internalGodelExpressionDepthTableFormula : Semisentence ℒₛₑₜ 1 :=
  ∃¹ ∃¹ ∃¹ (boundedKPairGraph #3 #2 #1 ⋏
    (internalGodelExpressionGrammarFormula.subst ![#0, #1] ⋏
      internalGodelExpressionDepthVerifier.subst ![#2, #1]))

/-- Exact on every raw row in M, including rows with malformed syntax.
Only transitivity and inclusion of HF are required of the local carrier. -/
theorem evalInSet_internalGodelExpressionDepthTableFormula_of_hf_subset {M z : V}
    (hM : IsTransitive M) (hHF : cumulativeHierarchy (ω : V) ⊆ M) (hz : z ∈ M) :
    evalInSet M ![z] Empty.elim internalGodelExpressionDepthTableFormula ↔
      IsInternalGodelDepthTableRow z := by
  let σG : Fin 2 → Semiterm ℒₛₑₜ Empty 4 := ![#0, #1]
  let σD : Fin 2 → Semiterm ℒₛₑₜ Empty 4 := ![#2, #1]
  have hRead (d c n : V) (hd : d ∈ M) (hc : c ∈ M) (hn : n ∈ M) :
      evalInSet M (n :> c :> d :> ![z]) Empty.elim
        (boundedKPairGraph #3 #2 #1 ⋏
          (internalGodelExpressionGrammarFormula.subst σG ⋏
            internalGodelExpressionDepthVerifier.subst σD)) ↔
      z = ⟨d, c⟩ₖ ∧ IsInternalGodelExpression n c ∧ d = internalGodelExpressionDepth c := by
    let e : Fin 4 → V := n :> c :> d :> ![z]
    have he : ∀ i, e i ∈ M :=
      Fin.cases hn (Fin.cases hc (Fin.cases hd (Fin.cases hz (fun i ↦ Fin.elim0 i))))
    have hPair := (boundedKPairGraph_membershipBounded
      (#3 : Semiterm ℒₛₑₜ Empty 4) #2 #1).evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)
    have hPairExact := hPair.trans (eval_boundedKPairGraph_iff #3 #2 #1 e Empty.elim)
    have hEnvG : (fun i ↦ (σG i).val e Empty.elim) = ![n, c] := by
      funext i
      fin_cases i <;> rfl
    have hEnvD : (fun i ↦ (σD i).val e Empty.elim) = ![d, c] := by
      funext i
      fin_cases i <;> rfl
    have hG := evalInSet_closed_subst M internalGodelExpressionGrammarFormula σG e he
    have hD := evalInSet_closed_subst M internalGodelExpressionDepthVerifier σD e he
    rw [hEnvG] at hG
    rw [hEnvD] at hD
    have hGE := hG.trans (evalInSet_internalGodelExpressionGrammarFormula_of_hf_subset hM hHF
      ![n, c] (Fin.cases hn (Fin.cases hc (fun i ↦ Fin.elim0 i))))
    have hPrefix :
        evalInSet M e Empty.elim
          (boundedKPairGraph #3 #2 #1 ⋏
            (internalGodelExpressionGrammarFormula.subst σG ⋏
              internalGodelExpressionDepthVerifier.subst σD)) ↔
        z = ⟨d, c⟩ₖ ∧ IsInternalGodelExpression n c ∧
          evalInSet M ![d, c] Empty.elim internalGodelExpressionDepthVerifier := by
      simp only [evalInSet_and_iff, hPairExact, hGE, hD]
      rfl
    rw [hPrefix]
    exact and_congr_right (fun _hPair ↦ and_congr_right (fun hCode ↦
      evalInSet_internalGodelExpressionDepthVerifier_of_hf_subset hM hHF ![d, c]
        (Fin.cases hd (Fin.cases hc (fun i ↦ Fin.elim0 i))) hCode))
  simp only [internalGodelExpressionDepthTableFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨d, hd, c, hc, n, hn, h⟩
    obtain ⟨hPair, hCode, hDepth⟩ := (hRead d c n hd hc hn).mp h
    exact ⟨d, c, n, hPair, hCode, hDepth⟩
  · rintro ⟨d, c, n, hPair, hCode, hDepth⟩
    have hParts : d ∈ M ∧ c ∈ M :=
      kpair_components_mem_of_mem_transitive (U := {x : V | x ∈ M})
        (fun a ha b hb ↦ hM.transitive a ha b hb) (hPair ▸ hz)
    have hn : n ∈ M := hHF _ (mem_cumulativeHierarchy_omega_of_mem_omega hCode.arity_mem_omega)
    exact ⟨d, hParts.1, c, hParts.2, n, hn,
      (hRead d c n hParts.1 hParts.2 hn).mpr ⟨hPair, hCode, hDepth⟩⟩

/-- One actual Def step collects the whole HF graph over L_alpha.
There are no set parameters, so no successor is spent admitting HF,
a truth graph, or a tuple of codes as a parameter. -/
theorem internalGodelExpressionDepthTable_mem_constructibleHierarchy_succ {α : V}
    (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    (internalGodelExpressionDepthTable : V) ∈ constructibleHierarchy (succ α) := by
  have hHF := cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω
  rw [constructibleHierarchy_succ hα]
  apply mem_definablePowerSet_of_evalInSet internalGodelExpressionDepthTableFormula
    (Fin.elim0 : Fin 0 → V)
  · intro i
    exact Fin.elim0 i
  · intro z hz
    exact hHF _ (internalGodelDepthTableRow_mem_cumulativeHierarchy_omega
      (mem_internalGodelExpressionDepthTable_iff.mp hz))
  · intro z hz
    exact mem_internalGodelExpressionDepthTable_iff.trans
      (evalInSet_internalGodelExpressionDepthTableFormula_of_hf_subset
        (constructibleHierarchy_isTransitive hα) hHF hz).symm

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelFullOutputSubsetCollection -/

namespace FFL.FirstOrder.SetTheory
section

/-- Literal pullback construction. Environment is
r, dv, d, var0, v, c, n, nc, z, A. No semantic predicate occurs in this graph. -/
def boundedInternalGodelSubsetQueryReduction : Semisentence ℒₛₑₜ 10 :=
  boundedKPairGraph #7 #6 #5 ⋏ boundedKPairGraph #8 #7 #4 ⋏
    boundedSetCodeExprGraph (.pair .empty .empty) #3 ⋏
    boundedGodelBinaryConstructor (4 : Fin 5) #2 #5 #3 ⋏
    boundedKPairGraph #1 #2 #4 ⋏ boundedKPairGraph #0 #7 #1

theorem boundedInternalGodelSubsetQueryReduction_membershipBounded :
    IsMembershipBounded boundedInternalGodelSubsetQueryReduction :=
  .and (boundedKPairGraph_membershipBounded _ _ _)
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (boundedSetCodeExprGraph_membershipBounded _ _)
        (.and (boundedGodelBinaryConstructor_membershipBounded _ _ _ _)
          (.and (boundedKPairGraph_membershipBounded _ _ _)
            (boundedKPairGraph_membershipBounded _ _ _)))))

/-- z,A: construct the comparison c = c intersection Var0 and invoke
the guarded local equality-query checker. It does not use the collected
equality relation as a parameter of a later stage. -/
def internalGodelFullOutputSubsetQueryFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
    (boundedInternalGodelSubsetQueryReduction ⋏
      internalGodelFullOutputEqualityQueryFormula.subst ![#0, #9])

theorem internalGodelFullOutputSubsetQueryFormula_sigmaOne :
    IsLevyFormula 𝚺 1 internalGodelFullOutputSubsetQueryFormula :=
  (((IsLevyFormula.of_bounded 𝚺
    boundedInternalGodelSubsetQueryReduction_membershipBounded).of_zero).and
    (internalGodelFullOutputEqualityQueryFormula_sigmaOne.rew (Rew.subst ![#0,
      #9]))).exs.exs.exs.exs.exs.exs.exs.exs

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def internalGodelSubsetQuery (n c v : V) : V := ⟨⟨n, c⟩ₖ, v⟩ₖ

instance internalGodelSubsetQuery.definable : ℒₛₑₜ-function₃[V] internalGodelSubsetQuery := by
  unfold internalGodelSubsetQuery
  exact Language.DefinableFunction₂.comp (F := kpair)
    (Language.DefinableFunction₂.comp (F := kpair) (.projection 0) (.projection 1)) (.projection 2)

/-- Grammar and the actual original assignment are part of the query,
not inferred from truth or from an arbitrary row code. -/
def IsInternalGodelFullOutputSubsetQuery (A z : V) : Prop :=
  ∃ n c v : V, z = internalGodelSubsetQuery n c v ∧
    IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v ∧
      internalGodelEval (internalGodelInputAssignment A n v) c ⊆ A

instance IsInternalGodelFullOutputSubsetQuery.definable :
    ℒₛₑₜ-relation[V] (IsInternalGodelFullOutputSubsetQuery (V := V)) := by
  unfold IsInternalGodelFullOutputSubsetQuery
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  have hRow : Language.Definable ℒₛₑₜ (fun w : Fin 5 → V ↦
      w 4 = internalGodelSubsetQuery (w 2) (w 1) (w 0)) :=
    Language.DefinableRel.comp (P := Eq) (.projection 4)
      (Language.DefinableFunction₃.comp (F := internalGodelSubsetQuery)
        (.projection 2) (.projection 1) (.projection 0))
  have hC : Language.Definable ℒₛₑₜ (fun w : Fin 5 → V ↦
      IsInternalGodelExpression (succ (w 2)) (w 1)) :=
    Language.DefinableRel.comp (P := IsInternalGodelExpression)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 2)) (.projection 1)
  have hv : Language.Definable ℒₛₑₜ (fun w : Fin 5 → V ↦
      IsInternalAssignment (w 3) (w 2) (w 0)) := by zdef
  have hInput : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 5 → V ↦
      internalGodelInputAssignment (w 3) (w 2) (w 0)) :=
    Language.DefinableFunction₃.comp (F := internalGodelInputAssignment)
      (.projection 3) (.projection 2) (.projection 0)
  have hSub := Language.DefinableRel.comp (P := fun a b : V ↦ a ⊆ b)
    (Language.DefinableFunction₂.comp (F := internalGodelEval) hInput (.projection 1))
    (.projection 3)
  exact hRow.and (hC.and (hv.and hSub))

/-- The whole relation is bounded by HF syntax paired with actual
native finite assignments. The predicate is an ambient definable set
predicate; its local interpretation is proved by the literal checker. -/
noncomputable def internalGodelFullOutputSubsetQueries (A : V) : V :=
  sep (cumulativeHierarchy (ω : V) ×ˢ internalFiniteAssignments A)
    (IsInternalGodelFullOutputSubsetQuery A) (by zdef)

theorem mem_internalGodelFullOutputSubsetQueries_iff {A z : V} :
    z ∈ internalGodelFullOutputSubsetQueries A ↔ IsInternalGodelFullOutputSubsetQuery A z := by
  rw [internalGodelFullOutputSubsetQueries, mem_sep_iff]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨n, c, v, rfl, hc, hv, _hSub⟩ := h
    exact mem_prod_iff.mpr ⟨⟨n, c⟩ₖ,
      isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
        (internalGodelExpression_mem_cumulativeHierarchy_omega hc),
      v, hv.mem_internalFiniteAssignments, rfl⟩

instance internalGodelFullOutputSubsetQueries.membership_definable :
    ℒₛₑₜ-relation[V] (fun z A : V ↦ z ∈ internalGodelFullOutputSubsetQueries A) := by
  have h := Language.DefinableRel.comp (L := ℒₛₑₜ) (P :=
    IsInternalGodelFullOutputSubsetQuery (V := V))
    (.projection (1 : Fin 2)) (.projection 0)
  apply h.of_iff
  intro e
  exact mem_internalGodelFullOutputSubsetQueries_iff

instance internalGodelFullOutputSubsetQueries.definable :
    ℒₛₑₜ-function₁[V] internalGodelFullOutputSubsetQueries := by
  let : ℒₛₑₜ-relation[V] (fun a b : V ↦ a ∈ b) := by zdef
  have h : ℒₛₑₜ-relation[V] (fun S A : V ↦
      ∀ z, z ∈ S ↔ IsInternalGodelFullOutputSubsetQuery A z) := by zdef
  apply h.of_iff
  intro e
  simp only [mem_ext_iff, mem_internalGodelFullOutputSubsetQueries_iff]
  rfl

theorem internalGodelSubsetQuery_mem_iff {A n c v : V} :
    internalGodelSubsetQuery n c v ∈ internalGodelFullOutputSubsetQueries A ↔
      IsInternalGodelExpression (succ n) c ∧ IsInternalAssignment A n v ∧
        internalGodelEval (internalGodelInputAssignment A n v) c ⊆ A := by
  rw [mem_internalGodelFullOutputSubsetQueries_iff]
  constructor
  · rintro ⟨n', c', v', he, hc, hv, hSub⟩
    have hCodes : n = n' ∧ c = c' ∧ v = v' := by
      simpa only [internalGodelSubsetQuery, kpair_iff, and_assoc] using he
    obtain ⟨hn, hc', hv'⟩ := hCodes
    subst n'
    subst c'
    subst v'
    exact ⟨hc, hv, hSub⟩
  · rintro ⟨hc, hv, hSub⟩
    exact ⟨n, c, v, rfl, hc, hv, hSub⟩

private theorem subsetQuery_compare_iff {A n c v : V} (hv : IsInternalAssignment A n v) :
    internalGodelEval (internalGodelInputAssignment A n v) c =
      internalGodelEval (internalGodelInputAssignment A n v) (internalGodelBinary 4 c
        (internalGodelVar 0)) ↔
        internalGodelEval (internalGodelInputAssignment A n v) c ⊆ A := by
  rw [internalGodelEval_binary, internalGodelBinaryValue_four, internalGodelEval_var,
    internalGodelInputAssignment_zero hv]
  constructor
  · intro he x hx
    rw [he] at hx
    exact (mem_inter_iff.mp hx).2
  · intro hSub
    apply mem_ext
    intro x
    exact ⟨fun hx ↦ mem_inter_iff.mpr ⟨hx, hSub x hx⟩, fun hx ↦ (mem_inter_iff.mp hx).1⟩

theorem eval_boundedInternalGodelSubsetQueryReduction_iff (e : Fin 10 → V) :
    V ⊧/e boundedInternalGodelSubsetQueryReduction ↔
      e 7 = ⟨e 6, e 5⟩ₖ ∧ e 8 = ⟨e 7, e 4⟩ₖ ∧ e 3 = internalGodelVar 0 ∧
        e 2 = internalGodelBinary 4 (e 5) (e 3) ∧
          e 1 = ⟨e 2, e 4⟩ₖ ∧ e 0 = ⟨e 7, e 1⟩ₖ := by
  have hVar : (SetCodeExpr.pair .empty .empty).value (V := V) = internalGodelVar 0 := by
    simp only [SetCodeExpr.value, internalGodelVar, zero_def]
  simp only [boundedInternalGodelSubsetQueryReduction, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_boundedKPairGraph_iff, eval_boundedSetCodeExprGraph_iff,
    eval_boundedGodelBinaryConstructor, Semiterm.val_bvar, hVar]
  rfl

/-- The full guarded subset relation is locally exact at the same
eight-stage bound as full equality. M is only transitive, not a model of
ZF and not assumed closed under the primitive operations. -/
theorem evalInSet_internalGodelFullOutputSubsetQueryFormula_of_advance_eight_subset
    {α M z : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M) (hz : z ∈ M) :
    evalInSet M ![z,
      constructibleHierarchy α] Empty.elim internalGodelFullOutputSubsetQueryFormula ↔
      IsInternalGodelFullOutputSubsetQuery (constructibleHierarchy α) z := by
  let A := constructibleHierarchy α
  have hUp {k : ℕ} (hk : k ≤ 8) :
      constructibleHierarchy (constructibleStageAdvance α k) ⊆ M :=
    subset_trans (constructibleHierarchy_advance_mono hα hk) hBound
  have hHF : cumulativeHierarchy (ω : V) ⊆ M :=
    subset_trans (cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω)
      (hUp (show 0 ≤ 8 by decide))
  have hAM : A ∈ M := hUp (show 1 ≤ 8 by decide) _ (constructibleHierarchy_mem_succ hα)
  have hLeaf (nc n c v a d dv r : V)
      (hnc : nc ∈ M) (hn : n ∈ M) (hc : c ∈ M) (hv : v ∈ M)
      (ha : a ∈ M) (hd : d ∈ M) (hdv : dv ∈ M) (hr : r ∈ M) :
      evalInSet M (r :> dv :> d :> a :> v :> c :> n :> nc :> ![z, A]) Empty.elim
        (boundedInternalGodelSubsetQueryReduction ⋏
          internalGodelFullOutputEqualityQueryFormula.subst ![#0, #9]) ↔
        (nc = ⟨n, c⟩ₖ ∧ z = ⟨nc, v⟩ₖ ∧ a = internalGodelVar 0 ∧
          d = internalGodelBinary 4 c a ∧ dv = ⟨d, v⟩ₖ ∧ r = ⟨nc, dv⟩ₖ) ∧
            IsInternalGodelFullOutputEqualityQuery A r := by
    let e : Fin 10 → V := r :> dv :> d :> a :> v :> c :> n :> nc :> ![z, A]
    have he : ∀ i, e i ∈ M := Fin.cases hr (Fin.cases hdv (Fin.cases hd (Fin.cases ha
      (Fin.cases hv (Fin.cases hc (Fin.cases hn (Fin.cases hnc
        (Fin.cases hz (Fin.cases hAM (fun i ↦ Fin.elim0 i))))))))))
    have hGraph := boundedInternalGodelSubsetQueryReduction_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) e Empty.elim he (fun i ↦ nomatch i)
    have hGraph' := hGraph.trans (eval_boundedInternalGodelSubsetQueryReduction_iff e)
    let σ : Fin 2 → Semiterm ℒₛₑₜ Empty 10 := ![#0, #9]
    have hArgs : (fun i ↦ (σ i).val e Empty.elim) = ![r, A] := by
      funext i
      fin_cases i <;> rfl
    have hSub := evalInSet_closed_subst M internalGodelFullOutputEqualityQueryFormula σ e he
    rw [hArgs] at hSub
    have hQuery := hSub.trans
      (evalInSet_internalGodelFullOutputEqualityQueryFormula_of_advance_eight_subset
        hα hω hM hBound hr)
    exact (evalInSet_and_iff M e Empty.elim _ _).trans (and_congr hGraph' hQuery)
  simp only [internalGodelFullOutputSubsetQueryFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨nc, hnc, n, hn, c, hc, v, hv, a, ha, d, hd, dv, hdv, r, hr, h⟩
    obtain ⟨⟨rfl, hz', rfl, rfl, rfl, rfl⟩, hQuery⟩ :=
      (hLeaf nc n c v a d dv r hnc hn hc hv ha hd hdv hr).mp h
    obtain ⟨n', c', d', v', he, hc', _hd', hv', hEq⟩ := hQuery
    have hCodes : n = n' ∧ c = c' ∧
        internalGodelBinary 4 c (internalGodelVar 0) = d' ∧ v = v' := by
      simpa only [internalGodelEqualityQuery, kpair_iff, and_assoc] using he
    obtain ⟨hn', hc'', hd'', hv''⟩ := hCodes
    subst n'
    subst c'
    subst d'
    subst v'
    exact ⟨n, c, v, hz', hc', hv', (subsetQuery_compare_iff hv').mp hEq⟩
  · rintro ⟨n, c, v, rfl, hc, hv, hSub⟩
    have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hv.1
    have hcHF := internalGodelExpression_mem_cumulativeHierarchy_omega hc
    have hncHF := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hnHF hcHF
    have h0 : (0 : V) ∈ succ n := by
      let := IsOrdinal.nat hv.1
      simpa only [zero_def] using
        (IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩ : (∅ : V) ∈ succ n)
    have hVar := isInternalGodelExpression_var_iff.mpr ⟨hc.arity_mem_omega, h0⟩
    have hTag : (4 : V) ∈ (5 : V) :=
      (mem_natCast_iff_exists_fin 5 _).mpr ⟨(4 : Fin 5), rfl⟩
    have hD := isInternalGodelExpression_binary_iff.mpr ⟨hTag, hc, hVar⟩
    let a : V := internalGodelVar 0
    let d := internalGodelBinary 4 c a
    let nc := ⟨n, c⟩ₖ
    let dv := ⟨d, v⟩ₖ
    let r := internalGodelEqualityQuery n c d v
    have haHF : a ∈ cumulativeHierarchy (ω : V) :=
      internalGodelExpression_mem_cumulativeHierarchy_omega hVar
    have hdHF : d ∈ cumulativeHierarchy (ω : V) :=
      internalGodelExpression_mem_cumulativeHierarchy_omega hD
    have hA_HF := cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω
    have hv3 := hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl A)
    have hdv5 : dv ∈ constructibleHierarchy (constructibleStageAdvance α 5) := by
      simpa only [constructibleStageAdvance] using
        kpair_mem_constructibleHierarchy_advance_two (constructibleStageAdvance_isOrdinal hα 3)
          (constructibleHierarchy_advance_mono hα (show 0 ≤ 3 by decide) _ (hA_HF d hdHF)) hv3
    have hr7 : r ∈ constructibleHierarchy (constructibleStageAdvance α 7) := by
      simpa only [r, internalGodelEqualityQuery, dv, nc, constructibleStageAdvance] using
        kpair_mem_constructibleHierarchy_advance_two (constructibleStageAdvance_isOrdinal hα 5)
          (constructibleHierarchy_advance_mono hα (show 0 ≤ 5 by decide) _ (hA_HF nc hncHF)) hdv5
    have hQuery : IsInternalGodelFullOutputEqualityQuery A r :=
      ⟨n, c, d, v, rfl, hc, hD, hv, (subsetQuery_compare_iff hv).mpr hSub⟩
    refine ⟨nc, hHF _ hncHF, n, hHF _ hnHF, c, hHF _ hcHF, v, hUp (show 3 ≤ 8 by decide) _ hv3,
      a, hHF _ haHF, d, hHF _ hdHF, dv, hUp (show 5 ≤ 8 by decide) _ hdv5,
      r, hUp (show 7 ≤ 8 by decide) _ hr7, ?_⟩
    exact (hLeaf nc n c v a d dv r (hHF _ hncHF) (hHF _ hnHF) (hHF _ hcHF)
      (hUp (show 3 ≤ 8 by decide) _ hv3) (hHF _ haHF) (hHF _ hdHF)
      (hUp (show 5 ≤ 8 by decide) _ hdv5) (hUp (show 7 ≤ 8 by decide) _ hr7)).mpr
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hQuery⟩

/-- The whole guarded subset-query relation is actually present at
advance nine. Rows have an explicit advance-five support bound; the
local equality pullback uses advance eight, with no collected equality
relation parameter and no extra successor-stage cost. -/
theorem internalGodelFullOutputSubsetQueries_mem_constructibleHierarchy_advance_nine
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α) :
    internalGodelFullOutputSubsetQueries (constructibleHierarchy α) ∈
      constructibleHierarchy (constructibleStageAdvance α 9) := by
  change internalGodelFullOutputSubsetQueries (constructibleHierarchy α) ∈
    constructibleHierarchy (succ (constructibleStageAdvance α 8))
  rw [constructibleHierarchy_succ (constructibleStageAdvance_isOrdinal hα 8)]
  apply mem_definablePowerSet_of_evalInSet internalGodelFullOutputSubsetQueryFormula
    ![constructibleHierarchy α]
  · intro i
    fin_cases i
    exact constructibleHierarchy_advance_mono hα (show 1 ≤ 8 by decide) _
      (constructibleHierarchy_mem_succ hα)
  · intro z hz
    obtain ⟨n, c, v, rfl, hc, hv, _hSub⟩ := mem_internalGodelFullOutputSubsetQueries_iff.mp hz
    have hnc : (⟨n, c⟩ₖ : V) ∈ constructibleHierarchy α :=
      cumulativeHierarchy_omega_subset_constructibleHierarchy_of_omega_subset hα hω _
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega hv.1)
          (internalGodelExpression_mem_cumulativeHierarchy_omega hc))
    have hv3 := hv.mem_constructibleHierarchy_advance_three hα hω (subset_refl _)
    have hz5 : internalGodelSubsetQuery n c v ∈
        constructibleHierarchy (constructibleStageAdvance α 5) := by
      simpa only [internalGodelSubsetQuery, constructibleStageAdvance] using
        kpair_mem_constructibleHierarchy_advance_two (constructibleStageAdvance_isOrdinal hα 3)
          (constructibleHierarchy_advance_mono hα (show 0 ≤ 3 by decide) _ hnc) hv3
    exact constructibleHierarchy_advance_mono hα (show 5 ≤ 8 by decide) _ hz5
  · intro z hz
    exact mem_internalGodelFullOutputSubsetQueries_iff.trans
      (evalInSet_internalGodelFullOutputSubsetQueryFormula_of_advance_eight_subset hα hω
        (constructibleHierarchy_isTransitive (constructibleStageAdvance_isOrdinal hα 8))
        (subset_refl _) hz).symm

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelFiniteQueryGraphs -/

namespace FFL.FirstOrder.SetTheory
section

/-- The entire full-output equality relation, checked via its local membership formula. -/
def internalGodelFullOutputEqualityQueriesFormula : Semisentence ℒₛₑₜ 2 :=
  localSetCollectionFormula internalGodelFullOutputEqualityQueryFormula

/-- The entire full-output subset relation, checked via its local membership formula. -/
def internalGodelFullOutputSubsetQueriesFormula : Semisentence ℒₛₑₜ 2 :=
  localSetCollectionFormula internalGodelFullOutputSubsetQueryFormula

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem queryGraph_carrier_and_eight_subset {α M : V}
    (hα : IsOrdinal α)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M) :
    constructibleHierarchy α ∈ M ∧
      constructibleHierarchy (constructibleStageAdvance α 8) ⊆ M := by
  exact ⟨hBound _ (constructibleHierarchy_advance_mono hα (show 1 ≤ 9 by decide) _
    (constructibleHierarchy_mem_succ hα)),
    subset_trans (constructibleHierarchy_advance_mono hα (show 8 ≤ 9 by decide)) hBound⟩

theorem evalInSet_internalGodelFullOutputEqualityQueriesFormula_of_advance_nine_subset
    {α M D : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hD : D ∈ M) :
    evalInSet M ![D, constructibleHierarchy α] Empty.elim
      internalGodelFullOutputEqualityQueriesFormula ↔
      D = internalGodelFullOutputEqualityQueries (constructibleHierarchy α) := by
  obtain ⟨hA, hEight⟩ := queryGraph_carrier_and_eight_subset hα hBound
  have hQuery := hBound _
    (internalGodelFullOutputEqualityQueries_mem_constructibleHierarchy_advance_nine hα hω)
  apply evalInSet_localSetCollectionFormula_eq _ hM hD hA (hM.transitive _ hQuery)
  intro x hx
  exact (evalInSet_internalGodelFullOutputEqualityQueryFormula_of_advance_eight_subset
    hα hω hM hEight hx).trans mem_internalGodelFullOutputEqualityQueries_iff.symm

theorem existsUnique_evalInSet_internalGodelFullOutputEqualityQueriesFormula_of_advance_nine_subset
    {α M : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M) :
    ∃! D : V, D ∈ M ∧ evalInSet M ![D, constructibleHierarchy α] Empty.elim
      internalGodelFullOutputEqualityQueriesFormula := by
  let E := internalGodelFullOutputEqualityQueries (constructibleHierarchy α)
  have hE : E ∈ M := hBound _
    (internalGodelFullOutputEqualityQueries_mem_constructibleHierarchy_advance_nine hα hω)
  have hExact := fun {D : V} (hD : D ∈ M) ↦
    evalInSet_internalGodelFullOutputEqualityQueriesFormula_of_advance_nine_subset
      hα hω hM hBound hD
  refine ⟨E, ⟨hE, (hExact hE).mpr rfl⟩, ?_⟩
  rintro D ⟨hD, hCheck⟩
  exact (hExact hD).mp hCheck

theorem evalInSet_internalGodelFullOutputSubsetQueriesFormula_of_advance_nine_subset
    {α M D : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M)
    (hD : D ∈ M) :
    evalInSet M ![D, constructibleHierarchy α] Empty.elim
      internalGodelFullOutputSubsetQueriesFormula ↔
      D = internalGodelFullOutputSubsetQueries (constructibleHierarchy α) := by
  obtain ⟨hA, hEight⟩ := queryGraph_carrier_and_eight_subset hα hBound
  have hQuery := hBound _
    (internalGodelFullOutputSubsetQueries_mem_constructibleHierarchy_advance_nine hα hω)
  apply evalInSet_localSetCollectionFormula_eq _ hM hD hA (hM.transitive _ hQuery)
  intro x hx
  exact (evalInSet_internalGodelFullOutputSubsetQueryFormula_of_advance_eight_subset
    hα hω hM hEight hx).trans mem_internalGodelFullOutputSubsetQueries_iff.symm

theorem existsUnique_evalInSet_internalGodelFullOutputSubsetQueriesFormula_of_advance_nine_subset
    {α M : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ constructibleHierarchy α)
    (hM : IsTransitive M)
    (hBound : constructibleHierarchy (constructibleStageAdvance α 9) ⊆ M) :
    ∃! D : V, D ∈ M ∧ evalInSet M ![D, constructibleHierarchy α] Empty.elim
      internalGodelFullOutputSubsetQueriesFormula := by
  let E := internalGodelFullOutputSubsetQueries (constructibleHierarchy α)
  have hE : E ∈ M := hBound _
    (internalGodelFullOutputSubsetQueries_mem_constructibleHierarchy_advance_nine hα hω)
  have hExact := fun {D : V} (hD : D ∈ M) ↦
    evalInSet_internalGodelFullOutputSubsetQueriesFormula_of_advance_nine_subset
      hα hω hM hBound hD
  refine ⟨E, ⟨hE, (hExact hE).mpr rfl⟩, ?_⟩
  rintro D ⟨hD, hCheck⟩
  exact (hExact hD).mp hCheck

/-- The collected subset queries present exactly the elements of Def(A)
by their full outputs. The raw output is not required to be an element
of A; only the explicit subset check is used. -/
theorem mem_definablePowerSet_iff_exists_fullOutputSubsetQuery {A B : V}
    (hA : IsTransitive A) :
    B ∈ definablePowerSet A ↔
      ∃ n c v : V,
        internalGodelSubsetQuery n c v ∈ internalGodelFullOutputSubsetQueries A ∧
        B = internalGodelEval (internalGodelInputAssignment A n v) c := by
  rw [mem_definablePowerSet_iff_internallyGodelGenerated hA]
  constructor
  · rintro ⟨hSub, n, v, c, hv, hc, rfl⟩
    exact ⟨n, c, v, internalGodelSubsetQuery_mem_iff.mpr ⟨hc, hv, hSub⟩, rfl⟩
  · rintro ⟨n, c, v, hq, rfl⟩
    obtain ⟨hc, hv, hSub⟩ := internalGodelSubsetQuery_mem_iff.mp hq
    exact ⟨hSub, n, v, c, hv, hc, rfl⟩

/-- Independent native presentations can be transported to one common
parameter assignment. Membership of the resulting row in the collected
relation then tests the original outputs for equality. This is an
ambient transport result, not a local graph for the transport itself. -/
theorem exists_amalgamated_fullOutputEqualityQuery
    {A n m v w c d : V} (hv : IsInternalAssignment A n v)
    (hw : IsInternalAssignment A m w) (hc : IsInternalGodelExpression (succ n) c)
    (hd : IsInternalGodelExpression (succ m) d) :
    ∃ k u c' d' : V, IsInternalAssignment A k u ∧
      IsInternalGodelExpression (succ k) c' ∧ IsInternalGodelExpression (succ k) d' ∧
      internalGodelEval (internalGodelInputAssignment A k u) c' =
        internalGodelEval (internalGodelInputAssignment A n v) c ∧
      internalGodelEval (internalGodelInputAssignment A k u) d' =
        internalGodelEval (internalGodelInputAssignment A m w) d ∧
      (internalGodelEqualityQuery k c' d' u ∈ internalGodelFullOutputEqualityQueries A ↔
        internalGodelEval (internalGodelInputAssignment A n v) c =
          internalGodelEval (internalGodelInputAssignment A m w) d) := by
  obtain ⟨k, u, ρ, χ, hu, hρ, hχ, hρValues, hχValues⟩ := hv.amalgamate_godelInputs hw
  have hc' := hc.reindex (ω_succ_closed hu.1) hρ
  have hd' := hd.reindex (ω_succ_closed hu.1) hχ
  have hcEval := hc.eval_reindex (σ := ρ)
    (e := internalGodelInputAssignment A n v) (f := internalGodelInputAssignment A k u)
    (fun i hi ↦ (hρValues i hi).symm)
  have hdEval := hd.eval_reindex (σ := χ)
    (e := internalGodelInputAssignment A m w) (f := internalGodelInputAssignment A k u)
    (fun i hi ↦ (hχValues i hi).symm)
  refine ⟨k, u, internalGodelReindex ρ c, internalGodelReindex χ d, hu, hc', hd', hcEval, hdEval,
    ?_⟩
  rw [internalGodelEqualityQuery_mem_iff, hcEval, hdEval]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hc', hd', hu, h⟩⟩

/-- Both relations are available as actual set parameters at every
strictly later limit stage. Taking a larger ambient carrier does not
change the underlying full-output queries. -/
theorem internalGodelFullOutputQueries_mem_constructibleHierarchy_limit
    {α δ : V} (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) (hωα : (ω : V) ⊆ α) :
    internalGodelFullOutputEqualityQueries (constructibleHierarchy α) ∈
      constructibleHierarchy δ ∧
    internalGodelFullOutputSubsetQueries (constructibleHierarchy α) ∈
      constructibleHierarchy δ := by
  have hα := hδ.1.of_mem hαδ
  have hω := subset_trans hωα (ordinal_subset_constructibleHierarchy hα)
  have hSub := constructibleHierarchy_subset_of_mem hδ.1
    (constructibleStageAdvance_mem_limit hδ hαδ 9)
  exact ⟨hSub _ (internalGodelFullOutputEqualityQueries_mem_constructibleHierarchy_advance_nine
    hα hω),
    hSub _ (internalGodelFullOutputSubsetQueries_mem_constructibleHierarchy_advance_nine hα hω)⟩

end
end FFL.FirstOrder.SetTheory
