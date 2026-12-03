module

public import Foundation.FirstOrder.SetTheory.Cardinal.Arithmetic
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Model.Reflection
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Foundation.FirstOrder.SetTheory.Provability.Tait

/-!
# Hereditarily Finite Names and Syntax Evaluations

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))


/-! ### InternalSetNameConstructors -/

namespace FFL.FirstOrder.SetTheory
section
/-- Fixed parameter-free graph of the empty-set naming formula's code. -/
def internalSetEmptyName.dfn : Semisentence ℒₛₑₜ 1 :=
  (setFormulaCodeExpr isEmpty).name

/-- These graph formulas describe total native syntax operations, not just
their restrictions to quotations or well-formed formula codes. -/
def internalSetSuccName.dfn : Semisentence ℒₛₑₜ 2 := f“y a.
  !internalSetExs.dfn y
    (!internalSetAnd.dfn
      (!(internalSetClosedGraphCall.dfn (n := 1) (m := 2) ![0]) a)
      (!(internalSetClosedGraphCall.dfn (n := 2) (m := 2) ![1, 0])
        (!((setFormulaCodeExpr isSucc).name))))”

def internalSetPairName.dfn : Semisentence ℒₛₑₜ 3 := f“y a b.
  !internalSetExs.dfn y
    (!internalSetExs.dfn
      (!internalSetAnd.dfn
        (!(internalSetClosedGraphCall.dfn (n := 1) (m := 3) ![1]) a)
        (!internalSetAnd.dfn
          (!(internalSetClosedGraphCall.dfn (n := 1) (m := 3) ![0]) b)
          (!(internalSetClosedGraphCall.dfn (n := 3) (m := 3) ![2, 1, 0])
            (!((setFormulaCodeExpr kpair.dfn).name))))))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def internalSetEmptyName : V :=
  SetSyntaxQuotation.quoteSetSemisentence isEmpty

instance internalSetEmptyName.defined :
    ℒₛₑₜ-function₀[V] (internalSetEmptyName : V) via internalSetEmptyName.dfn :=
  ⟨fun v ↦ by simp [internalSetEmptyName.dfn, internalSetEmptyName]⟩

instance internalSetEmptyName.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetEmptyName : V) :=
  internalSetEmptyName.defined.to_definable

theorem internalSetEmptyName_quote :
    (internalSetEmptyName : V) =
      SetSyntaxQuotation.quoteSetSemisentence SetCodeExpr.empty.name := rfl


/-- Build exactly the host successor-name AST, including the graph-call
wrappers on the child name and on the successor relation. -/
noncomputable def internalSetSuccName (a : V) : V :=
  internalSetExs (internalSetAnd
    (internalSetClosedGraphCall (n := 1) (m := 2) ![0] a)
    (internalSetClosedGraphCall (n := 2) (m := 2) ![1, 0]
      (SetSyntaxQuotation.quoteSetSemisentence isSucc)))

/-- Build exactly the host ordered-pair-name AST, in the context
y, x, z inside its two existential binders. -/
noncomputable def internalSetPairName (a b : V) : V :=
  internalSetExs (internalSetExs (internalSetAnd
    (internalSetClosedGraphCall (n := 1) (m := 3) ![1] a)
    (internalSetAnd
      (internalSetClosedGraphCall (n := 1) (m := 3) ![0] b)
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2, 1, 0]
        (SetSyntaxQuotation.quoteSetSemisentence kpair.dfn)))))

instance internalSetSuccName.defined :
    ℒₛₑₜ-function₁[V] internalSetSuccName via internalSetSuccName.dfn :=
  ⟨fun v ↦ by simp [internalSetSuccName.dfn, internalSetSuccName]⟩

instance internalSetPairName.defined :
    ℒₛₑₜ-function₂[V] internalSetPairName via internalSetPairName.dfn :=
  ⟨fun v ↦ by simp [internalSetPairName.dfn, internalSetPairName]⟩

instance internalSetSuccName.definable : ℒₛₑₜ-function₁[V] internalSetSuccName :=
  internalSetSuccName.defined.to_definable

instance internalSetPairName.definable : ℒₛₑₜ-function₂[V] internalSetPairName :=
  internalSetPairName.defined.to_definable

theorem internalSetEmptyName_formula :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetEmptyName : V) :=
  isInternalSetFormula_quoteSetSemisentence (∅ : V) isEmpty

theorem IsInternalSetFormula.succName {a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a) :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetSuccName a) := by
  apply isInternalSetFormula_exs_iff.mpr
  refine ⟨ofNat_mem_ω 1, ?_⟩
  apply isInternalSetFormula_and_iff.mpr
  exact ⟨ha.closedGraphCall ![0],
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isSucc).closedGraphCall ![1, 0]⟩

theorem IsInternalSetFormula.pairName {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetPairName a b) := by
  apply isInternalSetFormula_exs_iff.mpr
  refine ⟨ofNat_mem_ω 1, ?_⟩
  apply isInternalSetFormula_exs_iff.mpr
  refine ⟨ofNat_mem_ω 2, ?_⟩
  apply isInternalSetFormula_and_iff.mpr
  refine ⟨ha.closedGraphCall ![1], ?_⟩
  apply isInternalSetFormula_and_iff.mpr
  exact ⟨hb.closedGraphCall ![0],
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) kpair.dfn).closedGraphCall ![2, 1, 0]⟩

/-- Literal quotation compatibility, rather than semantic equivalence. -/
theorem internalSetSuccName_quote (a : SetCodeExpr) :
    internalSetSuccName (SetSyntaxQuotation.quoteSetSemisentence (V := V) a.name) =
      SetSyntaxQuotation.quoteSetSemisentence (SetCodeExpr.succ a).name := by
  unfold internalSetSuccName
  rw [internalSetClosedGraphCall_quote, internalSetClosedGraphCall_quote]
  rfl

theorem internalSetPairName_quote (a b : SetCodeExpr) :
    internalSetPairName (SetSyntaxQuotation.quoteSetSemisentence (V := V) a.name)
      (SetSyntaxQuotation.quoteSetSemisentence b.name) =
      SetSyntaxQuotation.quoteSetSemisentence (SetCodeExpr.pair a b).name := by
  unfold internalSetPairName
  rw [internalSetClosedGraphCall_quote, internalSetClosedGraphCall_quote,
    internalSetClosedGraphCall_quote]
  rfl
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetCodeName -/

namespace FFL.FirstOrder.SetTheory
section
/-- The fixed graph of the total code-name compiler step. Only natural
ordinal leaves and Kuratowski pairs are recognized; every other raw input
has an explicit empty-name default. The history is an internal set. -/
def internalSetCodeNameStep.dfn : Semisentence ℒₛₑₜ 3 := f“y p h.
  (!isEmpty p ∧ !internalSetEmptyName.dfn y) ∨
  (¬!isEmpty p ∧ p ∈ !isω ∧
    !internalSetSuccName.dfn y (!value.dfn h (!sUnion.dfn p))) ∨
  (¬!isEmpty p ∧ p ∉ !isω ∧ !IsKPair.dfn p ∧
    !internalSetPairName.dfn y (!value.dfn h (!kpair.π₁.dfn p))
      (!value.dfn h (!kpair.π₂.dfn p))) ∨
  (¬!isEmpty p ∧ p ∉ !isω ∧ ¬!IsKPair.dfn p ∧ !internalSetEmptyName.dfn y)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A rank-recursion step on native sets, not a recursion on external Lean
syntax. Malformed inputs are covered by the same fixed graph. -/
noncomputable def internalSetCodeNameStep (p h : V) : V := by
  classical
  exact if p = ∅ then internalSetEmptyName else
    if p ∈ (ω : V) then internalSetSuccName (h ‘ (⋃ˢ p)) else
    if IsKPair p then internalSetPairName (h ‘ (kpair.π₁ p)) (h ‘ (kpair.π₂ p)) else
    internalSetEmptyName

instance internalSetCodeNameStep.defined :
    ℒₛₑₜ-function₂[V] internalSetCodeNameStep via internalSetCodeNameStep.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  unfold internalSetCodeNameStep
  dsimp only
  split_ifs <;> simp_all [internalSetCodeNameStep.dfn, isEmpty_iff_eq_empty]

instance internalSetCodeNameStep.definable :
    ℒₛₑₜ-function₂[V] internalSetCodeNameStep := internalSetCodeNameStep.defined.to_definable

/-- Uniform compilation of a native finite set-tree to a formula naming
that set. Correctness below is asserted only on canonical code trees;
the operation itself is total on every native set. -/
noncomputable def internalSetCodeName (p : V) : V :=
  rankRecursion internalSetCodeNameStep internalSetCodeNameStep.definable p

def internalSetCodeName.dfn : Semisentence ℒₛₑₜ 2 :=
  rankRecursion.dfn internalSetCodeNameStep.dfn

instance internalSetCodeName.defined :
    ℒₛₑₜ-function₁[V] internalSetCodeName via internalSetCodeName.dfn := by
  unfold internalSetCodeName internalSetCodeName.dfn
  infer_instance

instance internalSetCodeName.definable :
    ℒₛₑₜ-function₁[V] internalSetCodeName := internalSetCodeName.defined.to_definable

@[simp] theorem internalSetCodeName_empty :
    internalSetCodeName (∅ : V) = internalSetEmptyName := by
  rw [internalSetCodeName, rankRecursion_eq]
  simp [internalSetCodeNameStep]

/-- The graph describes the actual total default, not just the behavior
on well-formed syntax quotations. -/
theorem internalSetCodeName_of_invalid {p : V} (h0 : p ≠ ∅) (hn : p ∉ (ω : V))
    (hp : ¬ IsKPair p) : internalSetCodeName p = internalSetEmptyName := by
  rw [internalSetCodeName, rankRecursion_eq]
  simp [internalSetCodeNameStep, h0, hn, hp]

/-- The successor equation is native: its argument need not be an external
standard natural number. -/
theorem internalSetCodeName_succ {n : V} (hn : n ∈ (ω : V)) :
    internalSetCodeName (succ n) = internalSetSuccName (internalSetCodeName n) := by
  rw [internalSetCodeName, rankRecursion_eq]
  have htr : IsTransitive n := (IsOrdinal.nat hn).toIsTransitive
  simp only [internalSetCodeNameStep, succ_ne_empty, ite_false, ω_succ_closed hn, ite_true,
    htr.sUnion_succ]
  rw [rankRecursion_history_value _ _ (rank_lt_of_mem (mem_succ_self n))]
  rfl

@[simp] theorem internalSetCodeName_kpair (x y : V) :
    internalSetCodeName ⟨x, y⟩ₖ =
      internalSetPairName (internalSetCodeName x) (internalSetCodeName y) := by
  rw [internalSetCodeName, rankRecursion_eq]
  have hp : IsKPair (⟨x, y⟩ₖ : V) := isKPair_kpair x y
  have hn : (⟨x, y⟩ₖ : V) ∉ (ω : V) := fun h ↦ hp.not_isOrdinal (IsOrdinal.nat h)
  simp only [internalSetCodeNameStep, hp.ne_empty, ite_false, hn, hp, ite_true,
    kpair.π₁_kpair, kpair.π₂_kpair]
  rw [rankRecursion_history_value _ _ (rank_lt_kpair_left x y),
    rankRecursion_history_value _ _ (rank_lt_kpair_right x y)]
  rfl

/-- Canonical natural-number expressions, rather than arbitrary applications
of successor to nonordinals, are the leaves used in syntax quotation. -/
theorem internalSetCodeName_nat (n : ℕ) :
    internalSetCodeName (n : V) =
      SetSyntaxQuotation.quoteSetSemisentence ((SetCodeExpr.nat n).name) := by
  induction n with
  | zero => simpa only [cast_zero_def, zero_def, SetCodeExpr.nat, SetCodeExpr.name] using
      (internalSetCodeName_empty (V := V)).trans internalSetEmptyName_quote
  | succ n ih =>
    rw [num_succ_def, internalSetCodeName_succ (ofNat_mem_ω n), ih]
    exact internalSetSuccName_quote (SetCodeExpr.nat n)

/-- Exact syntax equality for the canonical finite set constructions used
by quotations. This is not an external decoding claim about native codes. -/
theorem internalSetCodeName_quoteTree {e : SetCodeExpr} (he : e.IsTree) :
    internalSetCodeName (V := V) e.value = SetSyntaxQuotation.quoteSetSemisentence e.name := by
  induction he with
  | nat n => simpa only [SetCodeExpr.value_nat] using internalSetCodeName_nat (V := V) n
  | pair ha hb iha ihb =>
    simp only [SetCodeExpr.value, internalSetCodeName_kpair, iha, ihb]
    exact internalSetPairName_quote _ _

theorem internalSetCodeName_quoteFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    internalSetCodeName (SetSyntaxQuotation.quoteSetSemisentence (V := V) φ) =
      SetSyntaxQuotation.quoteSetSemisentence (setFormulaCodeExpr φ).name := by
  simpa only [value_setFormulaCodeExpr] using
    internalSetCodeName_quoteTree (V := V) (setFormulaCodeExpr_isTree φ)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetInsertName -/

namespace FFL.FirstOrder.SetTheory
section
/-- A direct output-first membership graph for insertion. Its literal
universal quantifier is not asserted to be membership-bounded syntax. -/
def isInsert : Semisentence ℒₛₑₜ 3 :=
  “z x y. ∀ w, w ∈ z ↔ w = x ∨ w ∈ y”

/-- The exact fixed external formula pattern used by the native
constructor below. The calls retain their actual graph-argument wrappers. -/
def setInsertName (a b : Semisentence ℒₛₑₜ 1) : Semisentence ℒₛₑₜ 1 :=
  f“z. ∃ x y, !a x ∧ !b y ∧ !isInsert z x y”

/-- Total fixed graph of the native insertion-name syntax constructor. -/
def internalSetInsertName.dfn : Semisentence ℒₛₑₜ 3 := f“y a b.
  !internalSetExs.dfn y
    (!internalSetExs.dfn
      (!internalSetAnd.dfn
        (!(internalSetClosedGraphCall.dfn (n := 1) (m := 3) ![1]) a)
        (!internalSetAnd.dfn
          (!(internalSetClosedGraphCall.dfn (n := 1) (m := 3) ![0]) b)
          (!(internalSetClosedGraphCall.dfn (n := 3) (m := 3) ![2, 1, 0])
            (!((setFormulaCodeExpr isInsert).name))))))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance isInsert.defined :
    ℒₛₑₜ-function₂[V] insert via isInsert :=
  ⟨fun v ↦ by
    simpa [isInsert] using
      (mem_ext_iff (x := v 0) (y := insert (v 1) (v 2))).symm⟩

/-- The direct insertion graph is absolute on any transitive induced
class. No closure assumptions or axioms on the class are required. -/
theorem eval_isInsert_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 3 → U) :
    U ⊧/e isInsert ↔ (e 0).val = insert (e 1).val (e 2).val := by
  have hEval : U ⊧/e isInsert ↔
      ∀ w : U, w ∈ e 0 ↔ w = e 1 ∨ w ∈ e 2 := by simp [isInsert]
  rw [hEval]
  constructor
  · intro h
    apply transitiveSubtype_val_eq_of_mem_iff hU
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact (e 1).property
      · exact hU _ (e 2).property w hw
    · intro w
      simpa only [mem_insert, Subtype.ext_iff, submodel_mem_iff] using h w
  · intro h w
    change w.val ∈ (e 0).val ↔ _
    rw [h]
    simp only [mem_insert, Subtype.ext_iff, submodel_mem_iff]


/-- Relative evaluation of the fixed direct graph has its actual ambient
meaning, with no internal model or union-closure premise on A. -/
theorem internalSetEval_quote_isInsert {A : V} (hA : IsTransitive A)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteSetSemisentence isInsert) ↔
        e 0 = insert (e 1) (e 2) := by
  rw [internalSetEval_quoteSetSemisentence_iff A isInsert e he,
    evalInSet_closed_subtype_iff A isInsert e he]
  exact eval_isInsert_subtype_iff (U := {x : V | x ∈ A})
    (fun a ha b hb ↦ hA.transitive a ha b hb) _

/-- Build a closed unary name for insertion from two closed unary native
formula codes. This operation is total on arbitrary raw native inputs. -/
noncomputable def internalSetInsertName (a b : V) : V :=
  internalSetExs (internalSetExs (internalSetAnd
    (internalSetClosedGraphCall (n := 1) (m := 3) ![1] a)
    (internalSetAnd
      (internalSetClosedGraphCall (n := 1) (m := 3) ![0] b)
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2, 1, 0]
        (SetSyntaxQuotation.quoteSetSemisentence isInsert)))))

instance internalSetInsertName.defined :
    ℒₛₑₜ-function₂[V] internalSetInsertName via internalSetInsertName.dfn :=
  ⟨fun v ↦ by simp [internalSetInsertName.dfn, internalSetInsertName]⟩

instance internalSetInsertName.definable :
    ℒₛₑₜ-function₂[V] internalSetInsertName :=
  internalSetInsertName.defined.to_definable

theorem IsInternalSetFormula.insertName {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetInsertName a b) := by
  apply isInternalSetFormula_exs_iff.mpr
  refine ⟨ofNat_mem_ω 1, ?_⟩
  apply isInternalSetFormula_exs_iff.mpr
  refine ⟨ofNat_mem_ω 2, ?_⟩
  apply isInternalSetFormula_and_iff.mpr
  refine ⟨ha.closedGraphCall ![1], ?_⟩
  apply isInternalSetFormula_and_iff.mpr
  exact ⟨hb.closedGraphCall ![0],
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isInsert).closedGraphCall ![2, 1, 0]⟩

theorem internalSetInsertName_quote (a b : Semisentence ℒₛₑₜ 1) :
    internalSetInsertName (SetSyntaxQuotation.quoteSetSemisentence (V := V) a)
      (SetSyntaxQuotation.quoteSetSemisentence b) =
      SetSyntaxQuotation.quoteSetSemisentence (setInsertName a b) := by
  unfold internalSetInsertName
  rw [internalSetClosedGraphCall_quote, internalSetClosedGraphCall_quote,
    internalSetClosedGraphCall_quote]
  rfl

/-- Native insertion-name semantics. Child formulas may be internally
nonstandard; transitivity alone suffices for the direct insertion graph. -/
theorem internalSetEval_insertName {A a b z : V} (hA : IsTransitive A)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetInsertName a b) ↔
      ∃ x ∈ A, ∃ y ∈ A,
        InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![x]) a ∧
        InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![y]) b ∧ z = insert x y := by
  have hv := quoteInternalAssignment_valid (A := A) ![z] (by simp [hz])
  have hCallA : IsInternalSetFormula (∅ : V) (3 : V)
      (internalSetClosedGraphCall (m := 3) ![1] a) := ha.closedGraphCall ![1]
  have hCallB : IsInternalSetFormula (∅ : V) (3 : V)
      (internalSetClosedGraphCall (m := 3) ![0] b) := hb.closedGraphCall ![0]
  have hInsert := isInternalSetFormula_quoteSetSemisentence (∅ : V) isInsert
  have hCallI := hInsert.closedGraphCall (m := 3) ![2, 1, 0]
  have hBC := isInternalSetFormula_and_iff.mpr ⟨hCallB, hCallI⟩
  have hBody := isInternalSetFormula_and_iff.mpr ⟨hCallA, hBC⟩
  rw [internalSetInsertName, internalSetEval_exs hv
    (isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 2, hBody⟩)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  have hxz : ∀ i : Fin 2, (![x, z] : Fin 2 → V) i ∈ A := by
    simp [Fin.forall_fin_succ, hx, hz]
  change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![x, z])
    (internalSetExs _) ↔ _
  rw [internalSetEval_exs (quoteInternalAssignment_valid ![x, z] hxz) hBody]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  have he : ∀ i : Fin 3, (![y, x, z] : Fin 3 → V) i ∈ A := by
    simp [Fin.forall_fin_succ, hy, hx, hz]
  change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![y, x, z])
      (internalSetAnd _ (internalSetAnd _ _)) ↔ _
  have hv3 := quoteInternalAssignment_valid ![y, x, z] he
  rw [internalSetEval_and hv3 hCallA hBC, internalSetEval_and hv3 hCallB hCallI,
    internalSetEval_closedGraphCall_quoteAssignment ![1] ha ![y, x, z] he,
    internalSetEval_closedGraphCall_quoteAssignment ![0] hb ![y, x, z] he,
    internalSetEval_closedGraphCall_quoteAssignment ![2, 1, 0] hInsert ![y, x, z] he]
  simp only [Matrix.comp_vecCons', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_eq]
  rw [internalSetEval_quote_isInsert hA ![z, x, y]
    (by simp [Fin.forall_fin_succ, hz, hx, hy])]
  rfl
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFDecode -/

namespace FFL.FirstOrder.SetTheory
section
/-- Fixed graph of one native adjunction-tree decoding step. An actual
Kuratowski pair encodes insertion; every other raw node decodes to empty. -/
def internalSetHFDecodeStep.dfn : Semisentence ℒₛₑₜ 3 := f“y c h.
  (!IsKPair.dfn c ∧ !insert.dfn y (!value.dfn h (!kpair.π₁.dfn c))
    (!value.dfn h (!kpair.π₂.dfn c))) ∨
  (¬!IsKPair.dfn c ∧ !isEmpty y)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def internalSetHFDecodeStep (c h : V) : V := by
  classical
  exact if IsKPair c then insert (h ‘ (kpair.π₁ c)) (h ‘ (kpair.π₂ c)) else ∅

instance internalSetHFDecodeStep.defined :
    ℒₛₑₜ-function₂[V] internalSetHFDecodeStep via internalSetHFDecodeStep.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  unfold internalSetHFDecodeStep
  dsimp only
  split_ifs <;> simp_all [internalSetHFDecodeStep.dfn, isEmpty_iff_eq_empty]

instance internalSetHFDecodeStep.definable : ℒₛₑₜ-function₂[V] internalSetHFDecodeStep :=
  internalSetHFDecodeStep.defined.to_definable

/-- Decode a native insertion tree by internal rank recursion. Inputs are
not required to be externally standard, grammatical, or hereditarily finite.
The encoding is intentionally not injective. -/
noncomputable def internalSetHFDecode (c : V) : V :=
  rankRecursion internalSetHFDecodeStep internalSetHFDecodeStep.definable c

def internalSetHFDecode.dfn : Semisentence ℒₛₑₜ 2 :=
  rankRecursion.dfn internalSetHFDecodeStep.dfn

instance internalSetHFDecode.defined :
    ℒₛₑₜ-function₁[V] internalSetHFDecode via internalSetHFDecode.dfn := by
  unfold internalSetHFDecode internalSetHFDecode.dfn
  infer_instance

instance internalSetHFDecode.definable : ℒₛₑₜ-function₁[V] internalSetHFDecode :=
  internalSetHFDecode.defined.to_definable

theorem internalSetHFDecode_of_not_pair {c : V} (hc : ¬ IsKPair c) :
    internalSetHFDecode c = ∅ := by
  rw [internalSetHFDecode, rankRecursion_eq]
  simp [internalSetHFDecodeStep, hc]

@[simp] theorem internalSetHFDecode_empty : internalSetHFDecode (∅ : V) = ∅ :=
  internalSetHFDecode_of_not_pair (fun h ↦ h.ne_empty rfl)

@[simp] theorem internalSetHFDecode_kpair (x y : V) :
    internalSetHFDecode ⟨x, y⟩ₖ = insert (internalSetHFDecode x) (internalSetHFDecode y) := by
  rw [internalSetHFDecode, rankRecursion_eq]
  simp only [internalSetHFDecodeStep, isKPair_kpair, ite_true, kpair.π₁_kpair, kpair.π₂_kpair]
  rw [rankRecursion_history_value _ _ (rank_lt_kpair_left x y),
    rankRecursion_history_value _ _ (rank_lt_kpair_right x y)]
  rfl

/-- The decoded value lies in any native set containing empty and closed
under insertion. This is native rank induction, not an external tree walk. -/
theorem internalSetHFDecode_mem_closed {A : V} (h0 : (∅ : V) ∈ A)
    (hInsert : ∀ x ∈ A, ∀ s ∈ A, insert x s ∈ A) (c : V) :
    internalSetHFDecode c ∈ A := by
  have hAll : ∀ c : V, True → internalSetHFDecode c ∈ A := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ internalSetHFDecode c ∈ A) (by zdef)
    intro c _ ih
    by_cases hc : IsKPair c
    · obtain ⟨x, y, rfl⟩ := hc
      rw [internalSetHFDecode_kpair]
      exact hInsert _ (ih x trivial (rank_lt_kpair_left x y))
        _ (ih y trivial (rank_lt_kpair_right x y))
    · rw [internalSetHFDecode_of_not_pair hc]
      exact h0
  exact hAll c trivial

/-- Every raw code decodes to an internally hereditarily finite set.
Malformed leaves are explicit empty defaults, not purported names for
their original raw values. -/
theorem internalSetHFDecode_mem_cumulativeHierarchy_omega (c : V) :
    internalSetHFDecode c ∈ cumulativeHierarchy (ω : V) :=
  internalSetHFDecode_mem_closed isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
    (fun _ hx _ hs ↦ isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hx hs) c
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetCodeNameGrammar -/

namespace FFL.FirstOrder.SetTheory
section
/-- A native set of parser nodes certifies that every node is either a
natural-number leaf or a Kuratowski pair whose components are also nodes.
This does not identify arbitrary hereditarily finite sets with code trees. -/
def IsInternalSetCodeTree.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  ∃ H, p ∈ H ∧ ∀ q ∈ H,
    q ∈ !isω ∨ (!IsKPair.dfn q ∧ !kpair.π₁.dfn q ∈ H ∧ !kpair.π₂.dfn q ∈ H)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def IsInternalSetCodeTree (p : V) : Prop :=
  ∃ H : V, p ∈ H ∧ ∀ q ∈ H,
    q ∈ (ω : V) ∨ (IsKPair q ∧ kpair.π₁ q ∈ H ∧ kpair.π₂ q ∈ H)

instance IsInternalSetCodeTree.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetCodeTree via IsInternalSetCodeTree.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetCodeTree.dfn, IsInternalSetCodeTree]⟩

instance IsInternalSetCodeTree.definable :
    ℒₛₑₜ-predicate[V] IsInternalSetCodeTree :=
  IsInternalSetCodeTree.defined.to_definable

theorem IsInternalSetCodeTree.nat {n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetCodeTree n := by
  refine ⟨{n}, by simp, ?_⟩
  intro q hq
  have hqn : q = n := by simpa using hq
  subst q
  exact Or.inl hn

theorem IsInternalSetCodeTree.kpair {x y : V}
    (hx : IsInternalSetCodeTree x) (hy : IsInternalSetCodeTree y) :
    IsInternalSetCodeTree ⟨x, y⟩ₖ := by
  obtain ⟨H, hxH, hH⟩ := hx
  obtain ⟨K, hyK, hK⟩ := hy
  refine ⟨insert ⟨x, y⟩ₖ (H ∪ K), by simp, ?_⟩
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · exact Or.inr ⟨isKPair_kpair x y, by simp [hxH], by simp [hyK]⟩
  · rcases mem_union_iff.mp hq with hq | hq
    · rcases hH q hq with hn | ⟨hp, h₁, h₂⟩
      · exact Or.inl hn
      · exact Or.inr ⟨hp, by simp [h₁], by simp [h₂]⟩
    · rcases hK q hq with hn | ⟨hp, h₁, h₂⟩
      · exact Or.inl hn
      · exact Or.inr ⟨hp, by simp [h₁], by simp [h₂]⟩

/-- Every certified native tree has one of its two genuine parser forms.
The child certificates use the same native node set, not an external tree. -/
theorem IsInternalSetCodeTree.cases {p : V} (hp : IsInternalSetCodeTree p) :
    p ∈ (ω : V) ∨ ∃ x y, p = ⟨x, y⟩ₖ ∧
      IsInternalSetCodeTree x ∧ IsInternalSetCodeTree y := by
  obtain ⟨H, hpH, hH⟩ := hp
  rcases hH p hpH with hn | ⟨hPair, h₁, h₂⟩
  · exact Or.inl hn
  · exact Or.inr ⟨kpair.π₁ p, kpair.π₂ p, hPair.eq_kpair_proj,
      ⟨H, h₁, hH⟩, ⟨H, h₂, hH⟩⟩

/-- Free names need only be native code trees, not necessarily ordinals. -/
theorem IsInternalSetTerm.codeTree_of_free_codes {X n t : V}
    (ht : IsInternalSetTerm X n t) (hX : ∀ x ∈ X, IsInternalSetCodeTree x) :
    IsInternalSetCodeTree t := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 0)).kpair
      (.nat (IsOrdinal.ω.transitive n ht.1 i hi))
  · exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 1)).kpair (hX x hx)

theorem IsInternalSetTerm.codeTree_of_free_subset {X n t : V}
    (ht : IsInternalSetTerm X n t) (hX : X ⊆ (ω : V)) :
    IsInternalSetCodeTree t :=
  ht.codeTree_of_free_codes (fun x hx ↦ .nat (hX x hx))

theorem IsInternalSetTerm.codeTree {n t : V}
    (ht : IsInternalSetTerm (ω : V) n t) : IsInternalSetCodeTree t :=
  ht.codeTree_of_free_subset (subset_refl _)


/-- Internal rank induction for native code trees. Only the induction
property must be definable; native nodes need not be externally standard. -/
theorem IsInternalSetCodeTree.induction (P : V → Prop)
    (hP : ℒₛₑₜ-predicate[V] P)
    (hNat : ∀ n ∈ (ω : V), P n)
    (hPair : ∀ x y, IsInternalSetCodeTree x → IsInternalSetCodeTree y →
      P x → P y → P ⟨x, y⟩ₖ) {p : V} (hp : IsInternalSetCodeTree p) : P p := by
  have := hP
  have hAll : ∀ p : V, True → IsInternalSetCodeTree p → P p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ IsInternalSetCodeTree p → P p) (by zdef)
    intro p _ ih hp
    rcases hp.cases with hn | ⟨x, y, rfl, hx, hy⟩
    · exact hNat p hn
    · exact hPair x y hx hy
        (ih x trivial (rank_lt_kpair_left x y) hx)
        (ih y trivial (rank_lt_kpair_right x y) hy)
  exact hAll p trivial hp

theorem IsInternalSetCodeTree.mem_cumulativeHierarchy_omega {p : V}
    (hp : IsInternalSetCodeTree p) : p ∈ cumulativeHierarchy (ω : V) := by
  exact hp.induction (fun p ↦ p ∈ cumulativeHierarchy (ω : V)) (by zdef)
    (fun _ hn ↦ mem_cumulativeHierarchy_omega_of_mem_omega hn)
    (fun _ _ _ _ hx hy ↦ isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hx hy)

/-- All native formulas with code-tree free names have code-tree values.
The proof is native grammar induction, not external syntax decoding. -/
theorem IsInternalSetFormula.codeTree_of_free_codes {X n p : V}
    (hp : IsInternalSetFormula X n p) (hX : ∀ x ∈ X, IsInternalSetCodeTree x) :
    IsInternalSetCodeTree p := by
  refine IsInternalSetFormula.induction (fun _ p ↦ IsInternalSetCodeTree p)
    (by zdef) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u _hn hr ht hu
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 0)).kpair
      ((IsInternalSetCodeTree.nat (ofNat_mem_ω 2)).kpair
        ((IsInternalSetCodeTree.nat (IsOrdinal.ω.transitive (2 : V) (ofNat_mem_ω 2) r hr)).kpair
          ((ht.codeTree_of_free_codes hX).kpair
            ((hu.codeTree_of_free_codes hX).kpair (.nat empty_mem_ω)))))
  · intro n r t u _hn hr ht hu
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 1)).kpair
      ((IsInternalSetCodeTree.nat (ofNat_mem_ω 2)).kpair
        ((IsInternalSetCodeTree.nat (IsOrdinal.ω.transitive (2 : V) (ofNat_mem_ω 2) r hr)).kpair
          ((ht.codeTree_of_free_codes hX).kpair
            ((hu.codeTree_of_free_codes hX).kpair (.nat empty_mem_ω)))))
  · intro _n _hn
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 2)).kpair (.nat empty_mem_ω)
  · intro _n _hn
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 3)).kpair (.nat empty_mem_ω)
  · intro _n _p _q _hp _hq ihp ihq
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 4)).kpair (ihp.kpair ihq)
  · intro _n _p _q _hp _hq ihp ihq
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 5)).kpair (ihp.kpair ihq)
  · intro _n _p _hn _hp ih
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 6)).kpair ih
  · intro _n _p _hn _hp ih
    exact (IsInternalSetCodeTree.nat (ofNat_mem_ω 7)).kpair ih

theorem IsInternalSetFormula.codeTree_of_free_subset {X n p : V}
    (hp : IsInternalSetFormula X n p) (hX : X ⊆ (ω : V)) :
    IsInternalSetCodeTree p :=
  hp.codeTree_of_free_codes (fun x hx ↦ .nat (hX x hx))

theorem IsInternalSetFormula.codeTree {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) : IsInternalSetCodeTree p :=
  hp.codeTree_of_free_subset (subset_refl _)

theorem IsInternalSetSentence.codeTree {p : V} (hp : IsInternalSetSentence p) :
    IsInternalSetCodeTree p :=
  IsInternalSetFormula.codeTree_of_free_subset hp (empty_subset _)

/-- Native natural-number leaves include internally nonstandard indices. -/
theorem internalSetCodeName_formula_of_nat {n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetCodeName n) := by
  apply naturalNumber_induction
    (P := fun n ↦ IsInternalSetFormula (∅ : V) (1 : V) (internalSetCodeName n))
    (by zdef) ?_ ?_ n hn
  · simpa only [zero_def, internalSetCodeName_empty] using internalSetEmptyName_formula (V := V)
  · intro i hi ih
    rw [internalSetCodeName_succ hi]
    exact ih.succName

/-- The total compiler always returns a closed unary native formula,
including on raw inputs outside the canonical-tree domain. This is only
a grammar theorem, not a naming-correctness claim on malformed inputs. -/
theorem internalSetCodeName_formula (p : V) :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetCodeName p) := by
  have hAll : ∀ p : V, True →
      IsInternalSetFormula (∅ : V) (1 : V) (internalSetCodeName p) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ IsInternalSetFormula (∅ : V) (1 : V) (internalSetCodeName p)) (by zdef)
    intro p _ ih
    by_cases hn : p ∈ (ω : V)
    · exact internalSetCodeName_formula_of_nat hn
    · by_cases hp : IsKPair p
      · obtain ⟨x, y, rfl⟩ := hp
        rw [internalSetCodeName_kpair]
        exact (ih x trivial (rank_lt_kpair_left x y)).pairName
          (ih y trivial (rank_lt_kpair_right x y))
      · have h0 : p ≠ ∅ := fun h ↦ hn (h ▸ empty_mem_ω)
        rw [internalSetCodeName_of_invalid h0 hn hp]
        exact internalSetEmptyName_formula
  exact hAll p trivial
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetDiagonal -/

namespace FFL.FirstOrder.SetTheory
section
/-- A fixed native diagonal operation. The graph-call wrappers are the
literal wrappers inserted by formula notation, not merely semantically
equivalent bound renamings. -/
def internalSetDiagonal.dfn : Semisentence ℒₛₑₜ 2 := f“y p.
  !internalSetExs.dfn y (!internalSetAnd.dfn
    (!(internalSetClosedGraphCall.dfn (n := 1) (m := 1) ![0]) (!internalSetCodeName.dfn p))
    (!(internalSetClosedGraphCall.dfn (n := 1) (m := 1) ![0]) p))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Given a unary formula code p, build the code of that formula applied
to the formula-name of p. This is total even on malformed native inputs. -/
noncomputable def internalSetDiagonal (p : V) : V :=
  internalSetExs (internalSetAnd
    (internalSetClosedGraphCall (n := 1) (m := 1) ![0] (internalSetCodeName p))
    (internalSetClosedGraphCall (n := 1) (m := 1) ![0] p))

instance internalSetDiagonal.defined :
    ℒₛₑₜ-function₁[V] internalSetDiagonal via internalSetDiagonal.dfn :=
  ⟨fun v ↦ by simp [internalSetDiagonal.dfn, internalSetDiagonal]⟩

instance internalSetDiagonal.definable :
    ℒₛₑₜ-function₁[V] internalSetDiagonal := internalSetDiagonal.defined.to_definable

/-- Literal quotation compatibility for each fixed external unary
formula. No decoding of arbitrary native formula codes is assumed. -/
theorem internalSetDiagonal_quoteFormula (φ : Semisentence ℒₛₑₜ 1) :
    internalSetDiagonal (SetSyntaxQuotation.quoteSetSemisentence (V := V) φ) =
      SetSyntaxQuotation.quoteSetSentence ((setFormulaCodeExpr φ).applyTo φ) := by
  unfold internalSetDiagonal
  rw [internalSetCodeName_quoteFormula, internalSetClosedGraphCall_quote,
    internalSetClosedGraphCall_quote]
  rfl
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFName -/

namespace FFL.FirstOrder.SetTheory
section
/-- Compile insertion-tree nodes to native formula names. The decoder and
compiler have the same branches, including the explicit empty default. -/
def internalSetHFNameStep.dfn : Semisentence ℒₛₑₜ 3 := f“y c h.
  (!IsKPair.dfn c ∧ !internalSetInsertName.dfn y
    (!value.dfn h (!kpair.π₁.dfn c)) (!value.dfn h (!kpair.π₂.dfn c))) ∨
  (¬!IsKPair.dfn c ∧ !internalSetEmptyName.dfn y)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def internalSetHFNameStep (c h : V) : V := by
  classical
  exact if IsKPair c then internalSetInsertName (h ‘ (kpair.π₁ c)) (h ‘ (kpair.π₂ c))
    else internalSetEmptyName

instance internalSetHFNameStep.defined :
    ℒₛₑₜ-function₂[V] internalSetHFNameStep via internalSetHFNameStep.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  unfold internalSetHFNameStep
  dsimp only
  split_ifs <;> simp_all [internalSetHFNameStep.dfn]

instance internalSetHFNameStep.definable : ℒₛₑₜ-function₂[V] internalSetHFNameStep :=
  internalSetHFNameStep.defined.to_definable

/-- A native formula naming the value decoded from c, not necessarily c
itself. Its source may be internally nonstandard or malformed; every
nonpair leaf is consistently interpreted as the empty set. -/
noncomputable def internalSetHFName (c : V) : V :=
  rankRecursion internalSetHFNameStep internalSetHFNameStep.definable c

def internalSetHFName.dfn : Semisentence ℒₛₑₜ 2 :=
  rankRecursion.dfn internalSetHFNameStep.dfn

instance internalSetHFName.defined :
    ℒₛₑₜ-function₁[V] internalSetHFName via internalSetHFName.dfn := by
  unfold internalSetHFName internalSetHFName.dfn
  infer_instance

instance internalSetHFName.definable : ℒₛₑₜ-function₁[V] internalSetHFName :=
  internalSetHFName.defined.to_definable

theorem internalSetHFName_of_not_pair {c : V} (hc : ¬ IsKPair c) :
    internalSetHFName c = internalSetEmptyName := by
  rw [internalSetHFName, rankRecursion_eq]
  simp [internalSetHFNameStep, hc]

@[simp] theorem internalSetHFName_empty :
    internalSetHFName (∅ : V) = internalSetEmptyName :=
  internalSetHFName_of_not_pair (fun h ↦ h.ne_empty rfl)

@[simp] theorem internalSetHFName_kpair (x y : V) :
    internalSetHFName ⟨x, y⟩ₖ =
      internalSetInsertName (internalSetHFName x) (internalSetHFName y) := by
  rw [internalSetHFName, rankRecursion_eq]
  simp only [internalSetHFNameStep, isKPair_kpair, ite_true, kpair.π₁_kpair, kpair.π₂_kpair]
  rw [rankRecursion_history_value _ _ (rank_lt_kpair_left x y),
    rankRecursion_history_value _ _ (rank_lt_kpair_right x y)]
  rfl

/-- Every output is a genuine closed unary native formula, not just the
outputs from externally quoted finite codes. -/
theorem internalSetHFName_formula (c : V) :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetHFName c) := by
  have hAll : ∀ c : V, True →
      IsInternalSetFormula (∅ : V) (1 : V) (internalSetHFName c) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ IsInternalSetFormula (∅ : V) (1 : V) (internalSetHFName c)) (by zdef)
    intro c _ ih
    by_cases hc : IsKPair c
    · obtain ⟨x, y, rfl⟩ := hc
      rw [internalSetHFName_kpair]
      exact (ih x trivial (rank_lt_kpair_left x y)).insertName
        (ih y trivial (rank_lt_kpair_right x y))
    · rw [internalSetHFName_of_not_pair hc]
      exact internalSetEmptyName_formula
  exact hAll c trivial
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetCodeNameSemantics -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Natural leaves and doubleton closure place every native code-tree
value in A. No external decoding or finiteness assumption is used. -/
theorem IsInternalSetCodeTree.mem_of_omega_subset_doubleton_closed {A p : V}
    (hp : IsInternalSetCodeTree p) (hOmega : (ω : V) ⊆ A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A) : p ∈ A := by
  refine hp.induction (fun p ↦ p ∈ A) (by zdef)
    (fun n hn ↦ hOmega n hn) ?_
  intro x y _hx _hy hx hy
  have hEq : (⟨x, y⟩ₖ : V) = doubleton (doubleton x x) (doubleton x y) := by
    change ({{x}, {x, y}} : V) = _
    simp [← pair_eq_doubleton]
  rw [hEq]
  exact hPair (doubleton x x) (hPair x hx x hx) (doubleton x y) (hPair x hx y hy)


private theorem codeName_correct_predicate_definable (A : V) :
    ℒₛₑₜ-predicate[V] (fun p ↦ ∀ z ∈ A,
      InternalSetUnaryTruth A ∅ ∅ (internalSetCodeName p) z ↔ z = p) := by
  apply Language.Definable.all
  apply Language.Definable.imp
  · zdef
  · apply Language.Definable.biconditional
    · exact Language.DefinableRel₅.comp (P := InternalSetUnaryTruth)
        (Language.DefinableFunction.const A)
        (Language.DefinableFunction.const (∅ : V))
        (Language.DefinableFunction.const (∅ : V))
        (Language.DefinableFunction₁.comp (F := internalSetCodeName)
          (Language.DefinableFunction.projection 1))
        (Language.DefinableFunction.projection 0)
    · zdef

/-- A native successor-name has the intended one-witness semantics.
The child code may be any valid closed unary native formula. -/
theorem internalSetEval_succName {A a z : V} (hA : IsTransitive A)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetSuccName a) ↔
      ∃ x ∈ A, InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![x]) a ∧ z = succ x := by
  have hv := quoteInternalAssignment_valid (A := A) ![z] (by simp [hz])
  have hCallA : IsInternalSetFormula (∅ : V) (2 : V)
      (internalSetClosedGraphCall (m := 2) ![0] a) := ha.closedGraphCall ![0]
  have hSucc := isInternalSetFormula_quoteSetSemisentence (∅ : V) isSucc
  have hCallS := hSucc.closedGraphCall (m := 2) ![1, 0]
  rw [internalSetSuccName, internalSetEval_exs hv
    (isInternalSetFormula_and_iff.mpr ⟨hCallA, hCallS⟩)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  have he : ∀ i : Fin 2, (![x, z] : Fin 2 → V) i ∈ A := by
    simp [Fin.forall_fin_succ, hx, hz]
  change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![x, z])
      (internalSetAnd _ _) ↔ _
  rw [internalSetEval_and (quoteInternalAssignment_valid ![x, z] he) hCallA hCallS,
    internalSetEval_closedGraphCall_quoteAssignment ![0] ha ![x, z] he,
    internalSetEval_closedGraphCall_quoteAssignment ![1, 0] hSucc ![x, z] he]
  simp only [Matrix.comp_vecCons', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_eq]
  rw [internalSetEval_quote_isSucc hA ![z, x] (by simp [Fin.forall_fin_succ, hx, hz])]
  rfl

/-- Doubleton closure supplies the actual intermediate witnesses in the
literal pair graph. No set-theory axioms are required inside A. -/
theorem internalSetEval_pairName {A a b z : V} (hA : IsTransitive A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetPairName a b) ↔
      ∃ x ∈ A, ∃ y ∈ A,
        InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![x]) a ∧
        InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![y]) b ∧ z = ⟨x, y⟩ₖ := by
  have hv := quoteInternalAssignment_valid (A := A) ![z] (by simp [hz])
  have hCallA : IsInternalSetFormula (∅ : V) (3 : V)
      (internalSetClosedGraphCall (m := 3) ![1] a) := ha.closedGraphCall ![1]
  have hCallB : IsInternalSetFormula (∅ : V) (3 : V)
      (internalSetClosedGraphCall (m := 3) ![0] b) := hb.closedGraphCall ![0]
  have hKPair := isInternalSetFormula_quoteSetSemisentence (∅ : V) kpair.dfn
  have hCallK := hKPair.closedGraphCall (m := 3) ![2, 1, 0]
  have hBC := isInternalSetFormula_and_iff.mpr ⟨hCallB, hCallK⟩
  have hBody := isInternalSetFormula_and_iff.mpr ⟨hCallA, hBC⟩
  rw [internalSetPairName, internalSetEval_exs hv
    (isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 2, hBody⟩)]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  have hxz : ∀ i : Fin 2, (![x, z] : Fin 2 → V) i ∈ A := by
    simp [Fin.forall_fin_succ, hx, hz]
  change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![x, z])
    (internalSetExs _) ↔ _
  rw [internalSetEval_exs (quoteInternalAssignment_valid ![x, z] hxz) hBody]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  have he : ∀ i : Fin 3, (![y, x, z] : Fin 3 → V) i ∈ A := by
    simp [Fin.forall_fin_succ, hy, hx, hz]
  change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![y, x, z])
      (internalSetAnd _ (internalSetAnd _ _)) ↔ _
  have hv3 := quoteInternalAssignment_valid ![y, x, z] he
  rw [internalSetEval_and hv3 hCallA hBC, internalSetEval_and hv3 hCallB hCallK,
    internalSetEval_closedGraphCall_quoteAssignment ![1] ha ![y, x, z] he,
    internalSetEval_closedGraphCall_quoteAssignment ![0] hb ![y, x, z] he,
    internalSetEval_closedGraphCall_quoteAssignment ![2, 1, 0] hKPair ![y, x, z] he]
  simp only [Matrix.comp_vecCons', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_eq]
  rw [internalSetEval_quote_kpair hA hPair ![z, x, y]
    (by simp [Fin.forall_fin_succ, hz, hx, hy])]
  rfl

/-- Correct naming of every native natural, including internally
nonstandard naturals. The induction property is first-order definable. -/
theorem internalSetEval_codeName_of_nat {A n z : V} (hA : IsTransitive A)
    (hOmega : (ω : V) ⊆ A) (hn : n ∈ (ω : V)) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetCodeName n) ↔ z = n := by
  have hAll : ∀ n ∈ (ω : V), ∀ z ∈ A,
      InternalSetUnaryTruth A ∅ ∅ (internalSetCodeName n) z ↔ z = n := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ z ∈ A, InternalSetUnaryTruth A ∅ ∅ (internalSetCodeName n) z ↔ z = n)
      (codeName_correct_predicate_definable A)
    · intro z hz
      change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z])
        (internalSetCodeName (0 : V)) ↔ z = (0 : V)
      rw [show (0 : V) = ∅ from rfl, internalSetCodeName_empty]
      exact internalSetEval_quote_isEmpty hA ![z] (by simp [hz])
    · intro i hi ih z hz
      change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z])
        (internalSetCodeName (succ i)) ↔ z = succ i
      rw [internalSetCodeName_succ hi,
        internalSetEval_succName hA (internalSetCodeName_formula i) hz]
      constructor
      · rintro ⟨x, hx, hEval, hEq⟩
        have hxi : x = i := (ih x hx).mp hEval
        exact hxi ▸ hEq
      · intro hEq
        exact ⟨i, hOmega i hi, (ih i (hOmega i hi)).mpr rfl, hEq⟩
  exact hAll n hn z hz

/-- Actual native naming correctness on certified code trees. The carrier
need only be transitive, contain omega pointwise, and be doubleton-closed;
it is not assumed to be a model of ZF. Arbitrary HF graphs are not covered. -/
theorem internalSetEval_codeName {A p z : V} (hp : IsInternalSetCodeTree p)
    (hA : IsTransitive A) (hOmega : (ω : V) ⊆ A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetCodeName p) ↔ z = p := by
  have hAll : ∀ z ∈ A, InternalSetUnaryTruth A ∅ ∅ (internalSetCodeName p) z ↔ z = p := by
    refine hp.induction
      (fun p ↦ ∀ z ∈ A, InternalSetUnaryTruth A ∅ ∅ (internalSetCodeName p) z ↔ z = p)
      (codeName_correct_predicate_definable A) ?_ ?_
    · intro n hn z hz
      exact internalSetEval_codeName_of_nat hA hOmega hn hz
    · intro x y hx hy ihx ihy z hz
      change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z])
        (internalSetCodeName ⟨x, y⟩ₖ) ↔ z = ⟨x, y⟩ₖ
      rw [internalSetCodeName_kpair,
        internalSetEval_pairName hA hPair (internalSetCodeName_formula x)
          (internalSetCodeName_formula y) hz]
      constructor
      · rintro ⟨u, hu, v, hv, hEu, hEv, hEq⟩
        have hux : u = x := (ihx u hu).mp hEu
        have hvy : v = y := (ihy v hv).mp hEv
        exact hvy ▸ hux ▸ hEq
      · intro hEq
        have hxA := hx.mem_of_omega_subset_doubleton_closed hOmega hPair
        have hyA := hy.mem_of_omega_subset_doubleton_closed hOmega hPair
        exact ⟨x, hxA, y, hyA, (ihx x hxA).mpr rfl, (ihy y hyA).mpr rfl, hEq⟩
  exact hAll z hz

/-- Formula-code specialization still permits arbitrary native syntax. -/
theorem IsInternalSetFormula.eval_codeName {A n p z : V}
    (hp : IsInternalSetFormula (ω : V) n p) (hA : IsTransitive A)
    (hOmega : (ω : V) ⊆ A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetCodeName p) ↔ z = p :=
  internalSetEval_codeName hp.codeTree hA hOmega hPair hz
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFEncoding -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every native finite hierarchy stage is internally finite. The stage
index need not be an externally standard natural number. -/
theorem isFinite_cumulativeHierarchy_of_mem_omega {n : V} (hn : n ∈ (ω : V)) :
    IsFinite (cumulativeHierarchy n) := by
  apply naturalNumber_induction (P := fun n ↦ IsFinite (cumulativeHierarchy n))
    (by zdef) ?_ ?_ n hn
  · rw [cumulativeHierarchy_zero]
    exact IsFinite.of_mem_ω empty_mem_ω
  · intro i hi ih
    rw [cumulativeHierarchy_succ (IsOrdinal.nat hi)]
    exact ih.power

/-- Hereditarily finite native sets are finite without decoding their
rank or cardinality as external natural numbers. -/
theorem isFinite_of_mem_cumulativeHierarchy_omega {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) : IsFinite p := by
  obtain ⟨n, hn, hSub⟩ := exists_subset_stage_of_mem_cumulativeHierarchy IsOrdinal.ω hp
  exact IsFinite.of_subset (isFinite_cumulativeHierarchy_of_mem_omega hn) hSub

/-- Finite insertion is represented by a pair node for any definable
adjunction decoder. Only the two witnesses at the current induction step
are used; no function choosing codes for a family is constructed. -/
theorem exists_codeTree_preimage_of_finite (D : V → V)
    (hD : ℒₛₑₜ-function₁[V] D) (hEmpty : D ∅ = ∅)
    (hPair : ∀ x y, D ⟨x, y⟩ₖ = insert (D x) (D y))
    {F : V} (hF : IsFinite F)
    (hEach : ∀ x ∈ F, ∃ c, IsInternalSetCodeTree c ∧ D c = x) :
    ∃ c, IsInternalSetCodeTree c ∧ D c = F := by
  have := hD
  have hAll := finiteSet_induction
    (P := fun F : V ↦ (∀ x ∈ F, ∃ c, IsInternalSetCodeTree c ∧ D c = x) →
      ∃ c, IsInternalSetCodeTree c ∧ D c = F) (by zdef) ?_ ?_ hF
  · exact hAll hEach
  · intro _hEach
    exact ⟨∅, .nat empty_mem_ω, hEmpty⟩
  · intro x S ih hEach
    obtain ⟨cx, hcx, hx⟩ := hEach x (mem_insert.mpr (Or.inl rfl))
    obtain ⟨cS, hcS, hS⟩ := ih (fun y hy ↦ hEach y (mem_insert.mpr (Or.inr hy)))
    refine ⟨⟨cx, cS⟩ₖ, hcx.kpair hcS, ?_⟩
    rw [hPair, hx, hS]

/-- Native membership induction and finite insertion suffice to encode
every member of Vω. No well-ordering, canonical enumeration or family
choice of representations is required. -/
theorem exists_codeTree_preimage_of_mem_cumulativeHierarchy_omega (D : V → V)
    (hD : ℒₛₑₜ-function₁[V] D) (hEmpty : D ∅ = ∅)
    (hPair : ∀ x y, D ⟨x, y⟩ₖ = insert (D x) (D y))
    {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ c, IsInternalSetCodeTree c ∧ D c = p := by
  have := hD
  have hAll : ∀ p : V, p ∈ cumulativeHierarchy (ω : V) →
      ∃ c, IsInternalSetCodeTree c ∧ D c = p := by
    apply membership_induction_on_class
      (fun p ↦ p ∈ cumulativeHierarchy (ω : V))
      (fun p ↦ ∃ c, IsInternalSetCodeTree c ∧ D c = p)
      (by zdef) (by zdef)
      (fun p hp q hq ↦ isLimitOrdinal_omega.transitive_cumulativeHierarchy.transitive p hp q hq)
    intro p hp ih
    exact exists_codeTree_preimage_of_finite D hD hEmpty hPair
      (isFinite_of_mem_cumulativeHierarchy_omega hp) ih
  exact hAll p hp

theorem exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = p :=
  exists_codeTree_preimage_of_mem_cumulativeHierarchy_omega internalSetHFDecode
    internalSetHFDecode.definable internalSetHFDecode_empty internalSetHFDecode_kpair hp

/-- The image of the certified coding domain is exactly Vω; codes and
decoded objects are deliberately not identified with one another. -/
theorem exists_internalSetHFDecode_code_iff (p : V) :
    (∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = p) ↔
      p ∈ cumulativeHierarchy (ω : V) := by
  constructor
  · rintro ⟨c, _hc, rfl⟩
    exact internalSetHFDecode_mem_cumulativeHierarchy_omega c
  · exact exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega

theorem IsInternalSetSequent.exists_hfDecode_code {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = Γ :=
  exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hΓ.mem_cumulativeHierarchy_omega

/-- This encodes an actual native proof graph, including internally
nonstandard finite proofs, rather than only quotations of external lists. -/
theorem IsInternalSetTaitDerivation.exists_hfDecode_code {T d : V}
    (hd : IsInternalSetTaitDerivation T d) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = d :=
  exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hd.mem_cumulativeHierarchy_omega
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNamedApplication -/

namespace FFL.FirstOrder.SetTheory
section
/-- Apply two closed unary native codes using exactly the graph-call
wrappers of the existing named-application notation. -/
def internalSetApply.dfn : Semisentence ℒₛₑₜ 3 := f“y a p.
  !internalSetExs.dfn y (!internalSetAnd.dfn
    (!(internalSetClosedGraphCall.dfn (n := 1) (m := 1) ![0]) a)
    (!(internalSetClosedGraphCall.dfn (n := 1) (m := 1) ![0]) p))”

/-- A fixed unary predicate applied to the native formula-name of its
input. The input need not be an external quotation or a standard code. -/
def internalSetNamedApply.dfn (ψ : Semisentence ℒₛₑₜ 1) : Semisentence ℒₛₑₜ 2 := f“y p.
  !internalSetApply.dfn y (!internalSetCodeName.dfn p)
    (!((setFormulaCodeExpr ψ).name))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def internalSetApply (a p : V) : V :=
  internalSetExs (internalSetAnd
    (internalSetClosedGraphCall (n := 1) (m := 1) ![0] a)
    (internalSetClosedGraphCall (n := 1) (m := 1) ![0] p))

instance internalSetApply.defined :
    ℒₛₑₜ-function₂[V] internalSetApply via internalSetApply.dfn :=
  ⟨fun v ↦ by simp [internalSetApply.dfn, internalSetApply]⟩

instance internalSetApply.definable : ℒₛₑₜ-function₂[V] internalSetApply :=
  internalSetApply.defined.to_definable

noncomputable def internalSetNamedApply (ψ : Semisentence ℒₛₑₜ 1) (p : V) : V :=
  internalSetApply (internalSetCodeName p) (SetSyntaxQuotation.quoteSetSemisentence ψ)

instance internalSetNamedApply.defined (ψ : Semisentence ℒₛₑₜ 1) :
    ℒₛₑₜ-function₁[V] (internalSetNamedApply ψ) via internalSetNamedApply.dfn ψ :=
  ⟨fun v ↦ by simp [internalSetNamedApply.dfn, internalSetNamedApply]⟩

instance internalSetNamedApply.definable (ψ : Semisentence ℒₛₑₜ 1) :
    ℒₛₑₜ-function₁[V] (internalSetNamedApply ψ) :=
  (internalSetNamedApply.defined ψ).to_definable

theorem internalSetApply_sentence {a p : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) :
    IsInternalSetSentence (internalSetApply a p) := by
  apply isInternalSetFormula_exs_iff.mpr
  exact ⟨ofNat_mem_ω 0,
    isInternalSetFormula_and_iff.mpr ⟨ha.closedGraphCall ![0], hp.closedGraphCall ![0]⟩⟩

/-- Grammar, unlike denotation, is valid even on malformed raw inputs. -/
theorem internalSetNamedApply_sentence (ψ : Semisentence ℒₛₑₜ 1) (p : V) :
    IsInternalSetSentence (internalSetNamedApply ψ p) :=
  internalSetApply_sentence (internalSetCodeName_formula p)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ)

theorem internalSetApply_quote (a : SetCodeExpr) (φ : Semisentence ℒₛₑₜ 1) :
    internalSetApply (SetSyntaxQuotation.quoteSetSemisentence (V := V) a.name)
      (SetSyntaxQuotation.quoteSetSemisentence φ) =
        SetSyntaxQuotation.quoteSetSentence (a.applyTo φ) := by
  unfold internalSetApply
  rw [internalSetClosedGraphCall_quote, internalSetClosedGraphCall_quote]
  rfl

theorem internalSetNamedApply_quoteSentence (ψ : Semisentence ℒₛₑₜ 1)
    (σ : Sentence ℒₛₑₜ) :
    internalSetNamedApply ψ (SetSyntaxQuotation.quoteSetSentence (V := V) σ) =
      SetSyntaxQuotation.quoteSetSentence (applyToSetSentenceCode ψ σ) := by
  unfold internalSetNamedApply SetSyntaxQuotation.quoteSetSentence
  rw [internalSetCodeName_quoteFormula]
  exact internalSetApply_quote (setFormulaCodeExpr σ) ψ

/-- The previous diagonal operation is this generic application with
its own input as the body. Its existing fixed formula is unchanged. -/
theorem internalSetDiagonal_eq_apply (p : V) :
    internalSetDiagonal p = internalSetApply (internalSetCodeName p) p := rfl

private theorem unary_call {A p z : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z])
      (internalSetClosedGraphCall (n := 1) (m := 1) ![0] p) ↔
        InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) p := by
  have he : ∀ i : Fin 1, (![z] : Fin 1 → V) i ∈ A := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hz
  have hTuple : (fun i : Fin 1 ↦ (![z] : Fin 1 → V) ((![0] : Fin 1 → Fin 1) i)) = ![z] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  simpa only [hTuple] using internalSetEval_closedGraphCall_quoteAssignment ![0] hp ![z] he

/-- Evaluation of native named application, with both unary formula codes
arbitrary. No external syntax induction or standardness is used. -/
theorem internalSetSatisfies_apply {A a p : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) :
    internalSetSatisfies A (internalSetApply a p) ↔
      ∃ z ∈ A, InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) a ∧
        InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) p := by
  unfold internalSetSatisfies internalSetApply
  rw [internalSetEval_exs (IsInternalAssignment.empty A)
    (isInternalSetFormula_and_iff.mpr ⟨ha.closedGraphCall ![0], hp.closedGraphCall ![0]⟩)]
  apply exists_congr
  intro z
  apply and_congr_right
  intro hz
  have he : ∀ i : Fin 1, (![z] : Fin 1 → V) i ∈ A := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hz
  have hPrepend : assignmentPrepend A (0 : V) z (∅ : V) =
      quoteInternalAssignment A ![z] := by
    simp only [quoteInternalAssignment_cons, quoteInternalAssignment_empty, cast_zero_def]
  rw [hPrepend, internalSetEval_and (quoteInternalAssignment_valid ![z] he)
    (ha.closedGraphCall ![0]) (hp.closedGraphCall ![0]), unary_call ha hz, unary_call hp hz]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFMembersName -/

namespace FFL.FirstOrder.SetTheory
section
/-- A fixed graph for compiling the members of an insertion presentation.
The head is named by HFName; only the tail is read recursively. -/
def internalSetHFMembersNameStep.dfn : Semisentence ℒₛₑₜ 3 := f“y c h.
  (!IsKPair.dfn c ∧ !internalSetOr.dfn y
    (!internalSetHFName.dfn (!kpair.π₁.dfn c)) (!value.dfn h (!kpair.π₂.dfn c))) ∨
  (¬!IsKPair.dfn c ∧ !internalSetFalsum.dfn y)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def internalSetHFMembersNameStep (c h : V) : V := by
  classical
  exact if IsKPair c then
    internalSetOr (internalSetHFName (kpair.π₁ c)) (h ‘ (kpair.π₂ c))
  else internalSetFalsum

instance internalSetHFMembersNameStep.defined :
    ℒₛₑₜ-function₂[V] internalSetHFMembersNameStep via internalSetHFMembersNameStep.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  unfold internalSetHFMembersNameStep
  dsimp only
  split_ifs <;> simp_all [internalSetHFMembersNameStep.dfn]

instance internalSetHFMembersNameStep.definable :
    ℒₛₑₜ-function₂[V] internalSetHFMembersNameStep :=
  internalSetHFMembersNameStep.defined.to_definable

/-- A closed unary disjunction of the names of decoded members. The
compiler is total on raw native presentations, including malformed and
internally nonstandard inputs. No external enumeration is constructed. -/
noncomputable def internalSetHFMembersName (c : V) : V :=
  rankRecursion internalSetHFMembersNameStep internalSetHFMembersNameStep.definable c

def internalSetHFMembersName.dfn : Semisentence ℒₛₑₜ 2 :=
  rankRecursion.dfn internalSetHFMembersNameStep.dfn

instance internalSetHFMembersName.defined :
    ℒₛₑₜ-function₁[V] internalSetHFMembersName via internalSetHFMembersName.dfn := by
  unfold internalSetHFMembersName internalSetHFMembersName.dfn
  infer_instance

instance internalSetHFMembersName.definable :
    ℒₛₑₜ-function₁[V] internalSetHFMembersName :=
  internalSetHFMembersName.defined.to_definable

/-- Every nonpair presentation has no decoded members. Its membership
name is literally falsum, rather than the name of the empty set. -/
theorem internalSetHFMembersName_of_not_pair {c : V} (hc : ¬ IsKPair c) :
    internalSetHFMembersName c = internalSetFalsum := by
  rw [internalSetHFMembersName, rankRecursion_eq]
  simp [internalSetHFMembersNameStep, hc]

@[simp] theorem internalSetHFMembersName_empty :
    internalSetHFMembersName (∅ : V) = internalSetFalsum :=
  internalSetHFMembersName_of_not_pair (fun h ↦ h.ne_empty rfl)

/-- Insertion contributes the head name or the recursive tail's
membership name. This is an exact native syntax equation. -/
@[simp] theorem internalSetHFMembersName_kpair (x y : V) :
    internalSetHFMembersName ⟨x, y⟩ₖ =
      internalSetOr (internalSetHFName x) (internalSetHFMembersName y) := by
  rw [internalSetHFMembersName, rankRecursion_eq]
  simp only [internalSetHFMembersNameStep, isKPair_kpair, ite_true, kpair.π₁_kpair, kpair.π₂_kpair]
  rw [rankRecursion_history_value _ _ (rank_lt_kpair_right x y)]
  rfl

/-- Grammar holds for every raw source by definable native rank
induction. Neither source codes nor output formula trees are required
to be externally standard. -/
theorem internalSetHFMembersName_formula (c : V) :
    IsInternalSetFormula (∅ : V) (1 : V) (internalSetHFMembersName c) := by
  have hAll : ∀ c : V, True →
      IsInternalSetFormula (∅ : V) (1 : V) (internalSetHFMembersName c) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ IsInternalSetFormula (∅ : V) (1 : V) (internalSetHFMembersName c)) (by zdef)
    intro c _ ih
    by_cases hc : IsKPair c
    · obtain ⟨x, y, rfl⟩ := hc
      rw [internalSetHFMembersName_kpair]
      exact isInternalSetFormula_or_iff.mpr
        ⟨internalSetHFName_formula x, ih y trivial (rank_lt_kpair_right x y)⟩
    · rw [internalSetHFMembersName_of_not_pair hc]
      exact isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω 1)
  exact hAll c trivial
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFFunctionBounds -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A native finite hierarchy stage is itself hereditarily finite.
Its index need not be an externally standard natural number. -/
theorem cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega {n : V}
    (hn : n ∈ (ω : V)) : cumulativeHierarchy n ∈ cumulativeHierarchy (ω : V) :=
  cumulativeHierarchy_mem_of_mem IsOrdinal.ω hn

/-- Hereditary finiteness gives a native natural rank, not an external
natural-number representation of that rank. -/
theorem rank_mem_omega_of_mem_cumulativeHierarchy_omega {x : V}
    (hx : x ∈ cumulativeHierarchy (ω : V)) : rank x ∈ (ω : V) :=
  rank_mem_of_mem_cumulativeHierarchy IsOrdinal.ω hx

/-- A supplied native function with finite domain has its range inside
any limit stage containing all its values. No ranks or witnesses are
selected for the individual values. -/
theorem IsFunction.range_mem_cumulativeHierarchy_of_finite_domain {κ f : V}
    (hf : IsFunction f) (hκ : IsLimitOrdinal κ) (hFinite : IsFinite (domain f))
    (hValues : ∀ x ∈ domain f, f ‘ x ∈ cumulativeHierarchy κ) :
    range f ∈ cumulativeHierarchy κ := by
  apply hκ.mem_cumulativeHierarchy_of_finite_subset (hf.range_isFinite hFinite)
  intro y hy
  obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
  have hValue : f ‘ x = y := SetTheory.value_eq_of_kpair_mem hf.mem_function hxy
  exact hValue ▸ hValues x (mem_domain_of_kpair_mem hxy)

/-- The corresponding graph bound needs the domain itself in the stage,
in addition to finiteness and pointwise membership of its values. -/
theorem IsFunction.mem_cumulativeHierarchy_of_finite_domain {κ f : V}
    (hf : IsFunction f) (hκ : IsLimitOrdinal κ)
    (hDomain : domain f ∈ cumulativeHierarchy κ) (hFinite : IsFinite (domain f))
    (hValues : ∀ x ∈ domain f, f ‘ x ∈ cumulativeHierarchy κ) :
    f ∈ cumulativeHierarchy κ :=
  hf.mem_cumulativeHierarchy_of_domain_range hκ hDomain
    (hf.range_mem_cumulativeHierarchy_of_finite_domain hκ hFinite hValues)

/-- Restricting a definable class function to an HF domain gives an HF
range whenever all its values there are HF. The graph is already supplied
by native Replacement; this does not choose a family of value witnesses. -/
theorem classFunctionRestriction_range_mem_cumulativeHierarchy_omega
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) {A : V}
    (hA : A ∈ cumulativeHierarchy (ω : V))
    (hValues : ∀ x ∈ A, G x ∈ cumulativeHierarchy (ω : V)) :
    range (classFunctionRestriction G hG A) ∈ cumulativeHierarchy (ω : V) := by
  have hf := classFunctionRestriction.isFunction G hG A
  apply hf.range_mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
  · simpa only [domain_classFunctionRestriction] using isFinite_of_mem_cumulativeHierarchy_omega hA
  · intro x hx
    have hxA : x ∈ A := by simpa only [domain_classFunctionRestriction] using hx
    have hValue : (classFunctionRestriction G hG A) ‘ x = G x :=
      value_eq_of_kpair_mem hf.mem_function (kpair_mem_classFunctionRestriction.mpr ⟨hxA, rfl⟩)
    exact hValue.symm ▸ hValues x hxA

/-- The entire restricted native graph, not only its range, is HF.
Pointwise HF membership suffices; no external enumeration, standardness
or object-level choice assumption is used. -/
theorem classFunctionRestriction_mem_cumulativeHierarchy_omega
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) {A : V}
    (hA : A ∈ cumulativeHierarchy (ω : V))
    (hValues : ∀ x ∈ A, G x ∈ cumulativeHierarchy (ω : V)) :
    classFunctionRestriction G hG A ∈ cumulativeHierarchy (ω : V) := by
  apply (classFunctionRestriction.isFunction G hG A).mem_cumulativeHierarchy_of_domain_range
    isLimitOrdinal_omega
  · simpa only [domain_classFunctionRestriction] using hA
  · exact classFunctionRestriction_range_mem_cumulativeHierarchy_omega G hG hA hValues
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFNameSemantics -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem hfName_correct_predicate_definable (A : V) :
    ℒₛₑₜ-predicate[V] (fun c ↦ ∀ z ∈ A,
      InternalSetUnaryTruth A ∅ ∅ (internalSetHFName c) z ↔ z = internalSetHFDecode c) := by
  apply Language.Definable.all
  apply Language.Definable.imp
  · zdef
  · apply Language.Definable.biconditional
    · exact Language.DefinableRel₅.comp (P := InternalSetUnaryTruth)
        (Language.DefinableFunction.const A)
        (Language.DefinableFunction.const (∅ : V))
        (Language.DefinableFunction.const (∅ : V))
        (Language.DefinableFunction₁.comp (F := internalSetHFName)
          (Language.DefinableFunction.projection 1))
        (Language.DefinableFunction.projection 0)
    · zdef

/-- Every raw adjunction-tree input compiles to a name of its decoded
value. Both functions have the same explicit empty default off pairs.
The induction is native definable rank induction, not external recursion
on a supposedly standard code or a choice of finite presentations. -/
theorem internalSetEval_hfName {A z : V} (hA : IsTransitive A) (h0 : (∅ : V) ∈ A)
    (hInsert : ∀ x ∈ A, ∀ s ∈ A, insert x s ∈ A) (c : V) (hz : z ∈ A) :
    InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetHFName c) ↔
      z = internalSetHFDecode c := by
  have hAll : ∀ c : V, True → ∀ z ∈ A,
      InternalSetUnaryTruth A ∅ ∅ (internalSetHFName c) z ↔ z = internalSetHFDecode c := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ ∀ z ∈ A,
        InternalSetUnaryTruth A ∅ ∅ (internalSetHFName c) z ↔ z = internalSetHFDecode c)
      (hfName_correct_predicate_definable A)
    intro c _ ih z hz
    change InternalSetEval A ∅ ∅ (quoteInternalAssignment A ![z]) (internalSetHFName c) ↔
      z = internalSetHFDecode c
    by_cases hc : IsKPair c
    · obtain ⟨x, y, rfl⟩ := hc
      rw [internalSetHFName_kpair, internalSetHFDecode_kpair,
        internalSetEval_insertName hA
          (internalSetHFName_formula x) (internalSetHFName_formula y) hz]
      have ihx := ih x trivial (rank_lt_kpair_left x y)
      have ihy := ih y trivial (rank_lt_kpair_right x y)
      constructor
      · rintro ⟨u, hu, v, hv, hEu, hEv, hEq⟩
        have hux : u = internalSetHFDecode x := (ihx u hu).mp hEu
        have hvy : v = internalSetHFDecode y := (ihy v hv).mp hEv
        exact hvy ▸ hux ▸ hEq
      · intro hEq
        have hxA := internalSetHFDecode_mem_closed h0 hInsert x
        have hyA := internalSetHFDecode_mem_closed h0 hInsert y
        exact ⟨internalSetHFDecode x, hxA, internalSetHFDecode y, hyA,
          (ihx _ hxA).mpr rfl, (ihy _ hyA).mpr rfl, hEq⟩
    · rw [internalSetHFName_of_not_pair hc, internalSetHFDecode_of_not_pair hc]
      exact internalSetEval_quote_isEmpty hA ![z] (by simp [hz])
  exact hAll c trivial z hz

/-- The hereditary finite carrier is closed under adjunction. It is not
being asserted to be a model of ZF. Raw c need not itself be HF. -/
theorem internalSetEval_hfName_hf {z : V} (c : V)
    (hz : z ∈ cumulativeHierarchy (ω : V)) :
    InternalSetEval (cumulativeHierarchy (ω : V)) ∅ ∅
      (quoteInternalAssignment (cumulativeHierarchy (ω : V)) ![z]) (internalSetHFName c) ↔
      z = internalSetHFDecode c :=
  internalSetEval_hfName (cumulativeHierarchy_isTransitive IsOrdinal.ω)
    isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
    (fun _ hx _ hs ↦ isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hx hs) c hz

/-- Every internally HF set has a certified adjunction-tree code whose
compiled formula names that set, including sets of nonstandard internal
finite size. The witness is existential, not a chosen encoding function. -/
theorem exists_internalSetHFName_code {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = p ∧
      ∀ z ∈ cumulativeHierarchy (ω : V),
        InternalSetEval (cumulativeHierarchy (ω : V)) ∅ ∅
          (quoteInternalAssignment (cumulativeHierarchy (ω : V)) ![z])
          (internalSetHFName c) ↔ z = p := by
  obtain ⟨c, hc, hDecode⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hp
  refine ⟨c, hc, hDecode, ?_⟩
  intro z hz
  simpa only [hDecode] using internalSetEval_hfName_hf c hz

/-- Forgetting the presentation retains an actual closed unary native
formula name. This is evaluation correctness, not proof production. -/
theorem exists_internalSetHFName {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ a, IsInternalSetFormula (∅ : V) (1 : V) a ∧
      ∀ z ∈ cumulativeHierarchy (ω : V),
        InternalSetEval (cumulativeHierarchy (ω : V)) ∅ ∅
          (quoteInternalAssignment (cumulativeHierarchy (ω : V)) ![z]) a ↔ z = p := by
  obtain ⟨c, _hc, _hDecode, hName⟩ := exists_internalSetHFName_code hp
  exact ⟨internalSetHFName c, internalSetHFName_formula c, hName⟩

theorem IsInternalSetSequent.exists_hfName_code {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = Γ ∧
      ∀ z ∈ cumulativeHierarchy (ω : V),
        InternalSetEval (cumulativeHierarchy (ω : V)) ∅ ∅
          (quoteInternalAssignment (cumulativeHierarchy (ω : V)) ![z])
          (internalSetHFName c) ↔ z = Γ :=
  exists_internalSetHFName_code hΓ.mem_cumulativeHierarchy_omega

theorem IsInternalSetSequent.exists_hfName {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ a, IsInternalSetFormula (∅ : V) (1 : V) a ∧
      ∀ z ∈ cumulativeHierarchy (ω : V),
        InternalSetEval (cumulativeHierarchy (ω : V)) ∅ ∅
          (quoteInternalAssignment (cumulativeHierarchy (ω : V)) ![z]) a ↔ z = Γ :=
  exists_internalSetHFName hΓ.mem_cumulativeHierarchy_omega

/-- A name for the actual native proof graph, not merely for a quoted
external trace. No standardness of its internal length is assumed. -/
theorem IsInternalSetTaitDerivation.exists_hfName_code {T d : V}
    (hd : IsInternalSetTaitDerivation T d) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = d ∧
      ∀ z ∈ cumulativeHierarchy (ω : V),
        InternalSetEval (cumulativeHierarchy (ω : V)) ∅ ∅
          (quoteInternalAssignment (cumulativeHierarchy (ω : V)) ![z])
          (internalSetHFName c) ↔ z = d :=
  exists_internalSetHFName_code hd.mem_cumulativeHierarchy_omega

theorem IsInternalSetTaitDerivation.exists_hfName {T d : V}
    (hd : IsInternalSetTaitDerivation T d) :
    ∃ a, IsInternalSetFormula (∅ : V) (1 : V) a ∧
      ∀ z ∈ cumulativeHierarchy (ω : V),
        InternalSetEval (cumulativeHierarchy (ω : V)) ∅ ∅
          (quoteInternalAssignment (cumulativeHierarchy (ω : V)) ![z]) a ↔ z = d :=
  exists_internalSetHFName hd.mem_cumulativeHierarchy_omega
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSmallReflection -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A valid prepend is independent of an enlargement of its carrier.
Both graphs have the same native domain and the same values. -/
theorem assignmentPrepend_eq_of_carrier_subset {H A n v w : V}
    (hHA : H ⊆ A) (hv : IsInternalAssignment H n v) (hw : w ∈ H) :
    assignmentPrepend H n w v = assignmentPrepend A n w v := by
  have hvA : IsInternalAssignment A n v :=
    ⟨hv.1, mem_function_of_mem_function_of_subset hv.2 hHA⟩
  have hLeft := mem_function_of_mem_function_of_subset (hv.prepend hw).2 hHA
  have hRight := (hvA.prepend (hHA w hw)).2
  have hValues (i : V) (hi : i ∈ succ n) :
      (assignmentPrepend H n w v) ‘ i = (assignmentPrepend A n w v) ‘ i := by
    rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j, hj, rfl⟩
    · rw [assignmentPrepend_zero hv hw, assignmentPrepend_zero hvA (hHA w hw)]
    · rw [assignmentPrepend_succ hv hw hj, assignmentPrepend_succ hvA (hHA w hw) hj]
  have := IsFunction.of_mem hRight
  apply function_ext hLeft hRight
  intro i hi y _hy hiy
  apply (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hRight).symm ▸ hi)).mp
  exact (hValues i hi).symm.trans (value_eq_of_kpair_mem hLeft hiy)

/-- Native hereditarily finite sets are countable under explicit AC.
This is a native omega union of internally finite stages, not an
external enumeration of standard finite sets. -/
theorem HasChoice.cumulativeHierarchy_omega_cardLE_omega (hAC : HasChoice V) :
    cumulativeHierarchy (ω : V) ≤# (ω : V) := by
  let f : V := graphOfDefinable (ω : V) (℘ (cumulativeHierarchy (ω : V)))
    cumulativeHierarchy cumulativeHierarchy.definable
  have hMap : ∀ n ∈ (ω : V), cumulativeHierarchy n ∈ ℘ (cumulativeHierarchy (ω : V)) := fun n hn ↦
    mem_power_iff.mpr (cumulativeHierarchy_mono (IsOrdinal.nat hn) IsOrdinal.ω
      (IsOrdinal.ω.transitive n hn))
  have hf : f ∈ (℘ (cumulativeHierarchy (ω : V))) ^ (ω : V) :=
    graphOfDefinable_mem_function cumulativeHierarchy.definable hMap
  have hValue n (hn : n ∈ (ω : V)) : f ‘ n = cumulativeHierarchy n :=
    value_graphOfDefinable cumulativeHierarchy.definable hMap hn
  have hEqual : cumulativeHierarchy (ω : V) = ⋃ˢ range f := by
    apply mem_ext
    intro x
    constructor
    · intro hx
      obtain ⟨n, hn, hxn⟩ := (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mp hx
      exact mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, (hValue n hn).symm ▸ hxn⟩
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
      exact mem_power_iff.mp (range_subset_of_mem_function hf B hB) x hxB
  rw [hEqual]
  apply hAC.sUnion_cardLE_of_bound isCardinal_ω (fun _ hi ↦ hi) (hAC.range_cardLE hf)
  intro B hB
  obtain ⟨n, hnB⟩ := mem_range_iff.mp hB
  have hn := (mem_of_mem_functions hf hnB).1
  have hEq := (value_eq_of_kpair_mem hf hnB).symm.trans (hValue n hn)
  rw [hEq]
  exact (isFinite_cumulativeHierarchy_of_mem_omega hn).cardLE_of_omega_subset (fun _ hi ↦ hi)

private def reflectionBodyEval (A i t w : V) : Prop :=
  InternalSetEval A ∅ ∅ (assignmentPrepend A (domain t) w t) (kpair.π₁ i)

private instance reflectionBodyEval.definable : ℒₛₑₜ-relation₄[V] reflectionBodyEval := by
  unfold reflectionBodyEval
  exact Language.DefinableRel₅.comp (P := InternalSetEval)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction₄.comp (F := assignmentPrepend)
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction₁.comp (F := domain) (Language.DefinableFunction.projection 2))
      (Language.DefinableFunction.projection 3)
      (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 1))

/-- Witnesses and counterexamples for a native body code in a fixed
set carrier. Indices are pairs (body, polarity) and are separate from
the parameter tuple; the hull need not contain its syntax codes. -/
def internalSetReflectionWitness (A i t w : V) : Prop :=
  w ∈ A ∧ ((kpair.π₂ i = (0 : V) ∧
      InternalSetEval A ∅ ∅ (assignmentPrepend A (domain t) w t) (kpair.π₁ i)) ∨
    (kpair.π₂ i = (1 : V) ∧
      ¬ InternalSetEval A ∅ ∅ (assignmentPrepend A (domain t) w t) (kpair.π₁ i)))

instance internalSetReflectionWitness.definable :
    ℒₛₑₜ-relation₄[V] internalSetReflectionWitness := by
  change ℒₛₑₜ-relation₄[V] (fun A i t w ↦
    w ∈ A ∧ ((kpair.π₂ i = (0 : V) ∧ reflectionBodyEval A i t w) ∨
      (kpair.π₂ i = (1 : V) ∧ ¬ reflectionBodyEval A i t w)))
  apply Language.Definable.and
  · zdef
  · apply Language.Definable.or
    · apply Language.Definable.and
      · zdef
      · exact Language.DefinableRel₄.comp (P := reflectionBodyEval)
          (Language.DefinableFunction.projection 0)
          (Language.DefinableFunction.projection 1)
          (Language.DefinableFunction.projection 2)
          (Language.DefinableFunction.projection 3)
    · apply Language.Definable.and
      · zdef
      · apply Language.Definable.not
        exact Language.DefinableRel₄.comp (P := reflectionBodyEval)
          (Language.DefinableFunction.projection 0)
          (Language.DefinableFunction.projection 1)
          (Language.DefinableFunction.projection 2)
          (Language.DefinableFunction.projection 3)

private instance reflectionWitness_fixed_definable (A : V) :
    ℒₛₑₜ-relation₃[V] (internalSetReflectionWitness A) :=
  Language.DefinableRel₄.comp (P := internalSetReflectionWitness)
    (Language.DefinableFunction.const A)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.projection 2)

private instance reflectionEval_fixed_definable (A : V) :
    ℒₛₑₜ-relation[V] (fun v p ↦ InternalSetEval A ∅ ∅ v p) :=
  Language.DefinableRel₅.comp (P := InternalSetEval)
    (Language.DefinableFunction.const A)
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)

/-- Witness and counterexample closure implies reflection of every
native semisentence in a set-sized ambient carrier. Bound contexts and
formula codes may be internally nonstandard. No ambient truth predicate
or external syntax decoding occurs in this native grammar induction. -/
theorem internalSetEval_iff_of_reflectionWitness_closed {H A n p v : V}
    (hHA : H ⊆ A)
    (hClosed : IsFamilyWitnessClosed (internalSetReflectionWitness A)
      (cumulativeHierarchy (ω : V) ×ˢ (2 : V)) H)
    (hp : IsInternalSetFormula (∅ : V) n p) (hv : IsInternalAssignment H n v) :
    InternalSetEval H ∅ ∅ v p ↔ InternalSetEval A ∅ ∅ v p := by
  classical
  have hAll : ∀ v, IsInternalAssignment H n v →
      (InternalSetEval H ∅ ∅ v p ↔ InternalSetEval A ∅ ∅ v p) := by
    refine IsInternalSetFormula.induction
      (fun n p ↦ ∀ v, IsInternalAssignment H n v →
        (InternalSetEval H ∅ ∅ v p ↔ InternalSetEval A ∅ ∅ v p))
      (by zdef) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
    · intro n r t u _hn hr ht hu v hv
      have hvA : IsInternalAssignment A n v :=
        ⟨hv.1, mem_function_of_mem_function_of_subset hv.2 hHA⟩
      rw [internalSetEval_rel hv hr ht hu, internalSetEval_rel hvA hr ht hu]
    · intro n r t u _hn hr ht hu v hv
      have hvA : IsInternalAssignment A n v :=
        ⟨hv.1, mem_function_of_mem_function_of_subset hv.2 hHA⟩
      rw [internalSetEval_nrel hv hr ht hu, internalSetEval_nrel hvA hr ht hu]
    · intro n _hn v hv
      have hvA : IsInternalAssignment A n v :=
        ⟨hv.1, mem_function_of_mem_function_of_subset hv.2 hHA⟩
      exact iff_of_true (internalSetEval_verum hv) (internalSetEval_verum hvA)
    · intro n _hn v _hv
      simp only [internalSetEval_falsum]
    · intro n p q hp hq ihp ihq v hv
      have hvA : IsInternalAssignment A n v :=
        ⟨hv.1, mem_function_of_mem_function_of_subset hv.2 hHA⟩
      rw [internalSetEval_and hv hp hq, internalSetEval_and hvA hp hq, ihp v hv, ihq v hv]
    · intro n p q hp hq ihp ihq v hv
      have hvA : IsInternalAssignment A n v :=
        ⟨hv.1, mem_function_of_mem_function_of_subset hv.2 hHA⟩
      rw [internalSetEval_or hv hp hq, internalSetEval_or hvA hp hq, ihp v hv, ihq v hv]
    · intro n p _hn hp ih v hv
      have hvA : IsInternalAssignment A n v :=
        ⟨hv.1, mem_function_of_mem_function_of_subset hv.2 hHA⟩
      have hIndex : ⟨p, (1 : V)⟩ₖ ∈ cumulativeHierarchy (ω : V) ×ˢ (2 : V) :=
        kpair_mem_iff.mpr ⟨hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _), by simp⟩
      have hI (w : V) (hw : w ∈ H) :
          InternalSetEval H ∅ ∅ (assignmentPrepend H n w v) p ↔
            InternalSetEval A ∅ ∅ (assignmentPrepend A n w v) p := by
        rw [← assignmentPrepend_eq_of_carrier_subset hHA hv hw]
        exact ih _ (hv.prepend hw)
      rw [internalSetEval_all hv hp, internalSetEval_all hvA hp]
      constructor
      · intro hHAll w hw
        by_contra hBad
        have hEx : ∃ z, internalSetReflectionWitness A ⟨p, (1 : V)⟩ₖ v z := by
          refine ⟨w, ?_⟩
          simpa [internalSetReflectionWitness, hv.domain_eq] using And.intro hw hBad
        obtain ⟨z, hz, hzR⟩ := hClosed _ hIndex v hv.mem_internalFiniteAssignments hEx
        have hzBad : ¬ InternalSetEval A ∅ ∅ (assignmentPrepend A n z v) p := by
          have hz' : z ∈ A ∧ ¬ InternalSetEval A ∅ ∅ (assignmentPrepend A n z v) p := by
            simpa [internalSetReflectionWitness, hv.domain_eq] using hzR
          exact hz'.2
        exact hzBad ((hI z hz).mp (hHAll z hz))
      · intro hAAll w hw
        exact (hI w hw).mpr (hAAll w (hHA w hw))
    · intro n p _hn hp ih v hv
      have hvA : IsInternalAssignment A n v :=
        ⟨hv.1, mem_function_of_mem_function_of_subset hv.2 hHA⟩
      have hIndex : ⟨p, (0 : V)⟩ₖ ∈ cumulativeHierarchy (ω : V) ×ˢ (2 : V) :=
        kpair_mem_iff.mpr ⟨hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _), by simp⟩
      have hI (w : V) (hw : w ∈ H) :
          InternalSetEval H ∅ ∅ (assignmentPrepend H n w v) p ↔
            InternalSetEval A ∅ ∅ (assignmentPrepend A n w v) p := by
        rw [← assignmentPrepend_eq_of_carrier_subset hHA hv hw]
        exact ih _ (hv.prepend hw)
      rw [internalSetEval_exs hv hp, internalSetEval_exs hvA hp]
      constructor
      · rintro ⟨w, hw, hP⟩
        exact ⟨w, hHA w hw, (hI w hw).mp hP⟩
      · rintro ⟨w, hw, hP⟩
        have hEx : ∃ z, internalSetReflectionWitness A ⟨p, (0 : V)⟩ₖ v z := by
          refine ⟨w, ?_⟩
          simpa [internalSetReflectionWitness, hv.domain_eq] using And.intro hw hP
        obtain ⟨z, hz, hzR⟩ := hClosed _ hIndex v hv.mem_internalFiniteAssignments hEx
        have hzP : InternalSetEval A ∅ ∅ (assignmentPrepend A n z v) p := by
          have hz' : z ∈ A ∧ InternalSetEval A ∅ ∅ (assignmentPrepend A n z v) p := by
            simpa [internalSetReflectionWitness, hv.domain_eq] using hzR
          exact hz'.2
        exact ⟨z, hz, (hI z hz).mpr hzP⟩
  exact hAll v hv

/-- A small native elementary subset of a fixed set carrier, for all
native closed-free formula codes and all native finite assignments.
Only explicit set choice is used; syntax codes need not lie in the hull. -/
theorem exists_internalSet_small_reflecting_subset (hAC : HasChoice V) {A X : V}
    (hXA : X ⊆ A) :
    ∃ H, X ⊆ H ∧ H ⊆ A ∧ H ≤# (X ∪ (ω : V)) ∧
      ∀ n p, IsInternalSetFormula (∅ : V) n p →
        ∀ v, IsInternalAssignment H n v →
          (InternalSetEval H ∅ ∅ v p ↔ InternalSetEval A ∅ ∅ v p) := by
  let I := cumulativeHierarchy (ω : V) ×ˢ (2 : V)
  have hI : I ≤# (ω : V) :=
    ((hAC.cumulativeHierarchy_omega_cardLE_omega).prod
      ((IsFinite.of_mem_ω two_mem_ω).cardLE_of_omega_subset (fun _ hi ↦ hi))).trans
        (prod_cardEQ_self_of_isCardinal_of_ω_subset isCardinal_ω (fun _ hi ↦ hi)).le
  have hA : IsFamilyWitnessClosed (internalSetReflectionWitness A) I A := by
    intro i _hi t _ht hEx
    obtain ⟨w, hw⟩ := hEx
    exact ⟨w, hw.1, hw⟩
  have hCard := hAC.card_spec (X ∪ (ω : V))
  have hων : (ω : V) ⊆ card (X ∪ (ω : V)) :=
    (cardLE_iff_subset_of_isCardinal isCardinal_ω hCard.1).mp
      ((cardLE_of_subset (subset_union_right _ _)).trans hCard.2.ge)
  obtain ⟨H, hXH, hHA, hSize, hClosed⟩ := exists_small_family_witness_closed_subhull hAC
    (internalSetReflectionWitness A) (reflectionWitness_fixed_definable A) hA hXA hCard.1 hων
    (hI.trans (cardLE_of_subset hων))
    ((cardLE_of_subset (subset_union_left _ _)).trans hCard.2.ge)
  exact ⟨H, hXH, hHA, hSize.trans hCard.2.le, fun _ _ hp _ hv ↦
    internalSetEval_iff_of_reflectionWitness_closed hHA hClosed hp hv⟩

/-- Uniform native elementarity for two set-sized membership structures.
This is one definable relation on internal sets, including native codes
and assignments of internally nonstandard finite arities. -/
def IsInternalSetElementarySubset (H A : V) : Prop :=
  H ⊆ A ∧ ∀ n p, IsInternalSetFormula (∅ : V) n p →
    ∀ v, IsInternalAssignment H n v →
      (InternalSetEval H ∅ ∅ v p ↔ InternalSetEval A ∅ ∅ v p)

instance IsInternalSetElementarySubset.definable :
    ℒₛₑₜ-relation[V] IsInternalSetElementarySubset := by
  unfold IsInternalSetElementarySubset
  apply Language.Definable.and
  · zdef
  · apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · exact Language.DefinableRel₃.comp (P := IsInternalSetFormula)
        (Language.DefinableFunction.const (∅ : V))
        (Language.DefinableFunction.projection 1)
        (Language.DefinableFunction.projection 0)
    · apply Language.Definable.all
      apply Language.Definable.imp
      · exact Language.DefinableRel₃.comp (P := IsInternalAssignment)
          (Language.DefinableFunction.projection 3)
          (Language.DefinableFunction.projection 2)
          (Language.DefinableFunction.projection 0)
      · apply Language.Definable.biconditional
        · exact Language.DefinableRel₅.comp (P := InternalSetEval)
            (Language.DefinableFunction.projection 3)
            (Language.DefinableFunction.const (∅ : V))
            (Language.DefinableFunction.const (∅ : V))
            (Language.DefinableFunction.projection 0)
            (Language.DefinableFunction.projection 1)
        · exact Language.DefinableRel₅.comp (P := InternalSetEval)
            (Language.DefinableFunction.projection 4)
            (Language.DefinableFunction.const (∅ : V))
            (Language.DefinableFunction.const (∅ : V))
            (Language.DefinableFunction.projection 0)
            (Language.DefinableFunction.projection 1)

/-- The small set-relative reflection theorem in its uniform definable
predicate form, ready for ambient Separation and Replacement. -/
theorem exists_internalSet_small_elementary_subset (hAC : HasChoice V) {A X : V}
    (hXA : X ⊆ A) :
    ∃ H, X ⊆ H ∧ H ≤# (X ∪ (ω : V)) ∧ IsInternalSetElementarySubset H A := by
  obtain ⟨H, hXH, hHA, hSize, hReflect⟩ := exists_internalSet_small_reflecting_subset hAC hXA
  exact ⟨H, hXH, hSize, ⟨hHA, hReflect⟩⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNamedApplicationSemantics -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native application really substitutes the given code-tree value into
the fixed predicate. The carrier need not satisfy ZF, and p need not be an
external quotation. This is an evaluation theorem, not proof production. -/
theorem internalSetSatisfies_namedApply {A p : V} (hp : IsInternalSetCodeTree p)
    (hA : IsTransitive A) (hOmega : (ω : V) ⊆ A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A)
    (ψ : Semisentence ℒₛₑₜ 1) :
    internalSetSatisfies A (internalSetNamedApply ψ p) ↔ evalInSet A ![p] Empty.elim ψ := by
  have hpA := hp.mem_of_omega_subset_doubleton_closed hOmega hPair
  have he : ∀ i : Fin 1, (![p] : Fin 1 → V) i ∈ A := by
    simp [hpA]
  rw [internalSetNamedApply, internalSetSatisfies_apply (internalSetCodeName_formula p)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ)]
  constructor
  · rintro ⟨z, hz, hName, hEval⟩
    have hzp : z = p := (internalSetEval_codeName hp hA hOmega hPair hz).mp hName
    subst z
    exact (internalSetEval_quoteSetSemisentence_iff A ψ ![p] he).mp hEval
  · intro hEval
    exact ⟨p, hpA, (internalSetEval_codeName hp hA hOmega hPair hpA).mpr rfl,
      (internalSetEval_quoteSetSemisentence_iff A ψ ![p] he).mpr hEval⟩

/-- On membership-bounded fixed predicates, transitivity upgrades the
previous evaluation identity to actual ambient truth. No unrestricted
set-theoretic Σ₁-completeness assertion is made. -/
theorem internalSetSatisfies_namedApply_iff_of_membershipBounded {A p : V}
    (hp : IsInternalSetCodeTree p) (hA : IsTransitive A) (hOmega : (ω : V) ⊆ A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A)
    {ψ : Semisentence ℒₛₑₜ 1} (hψ : IsMembershipBounded ψ) :
    internalSetSatisfies A (internalSetNamedApply ψ p) ↔ V ⊧/![p] ψ := by
  rw [internalSetSatisfies_namedApply hp hA hOmega hPair ψ]
  exact hψ.evalInSet_iff (fun a ha b hb ↦ hA.transitive a ha b hb) ![p] Empty.elim
    (by simp [hp.mem_of_omega_subset_doubleton_closed hOmega hPair])
    (fun x ↦ Empty.elim x)

/-- The hereditarily finite carrier suffices for native code-tree names;
it is not being treated as a model of ZF. -/
theorem internalSetSatisfies_namedApply_hf {p : V} (hp : IsInternalSetCodeTree p)
    (ψ : Semisentence ℒₛₑₜ 1) :
    internalSetSatisfies (cumulativeHierarchy (ω : V)) (internalSetNamedApply ψ p) ↔
      evalInSet (cumulativeHierarchy (ω : V)) ![p] Empty.elim ψ :=
  internalSetSatisfies_namedApply hp (cumulativeHierarchy_isTransitive IsOrdinal.ω)
    omega_subset_cumulativeHierarchy_omega
    (fun _ hx _ hy ↦ isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hx hy) ψ

theorem internalSetSatisfies_namedApply_hf_iff_of_membershipBounded {p : V}
    (hp : IsInternalSetCodeTree p) {ψ : Semisentence ℒₛₑₜ 1}
    (hψ : IsMembershipBounded ψ) :
    internalSetSatisfies (cumulativeHierarchy (ω : V)) (internalSetNamedApply ψ p) ↔
      V ⊧/![p] ψ :=
  internalSetSatisfies_namedApply_iff_of_membershipBounded hp
    (cumulativeHierarchy_isTransitive IsOrdinal.ω) omega_subset_cumulativeHierarchy_omega
    (fun _ hx _ hy ↦ isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hx hy) hψ
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFNamedApplication -/

namespace FFL.FirstOrder.SetTheory
section
/-- Fixed graph for applying a closed predicate to the value represented
by an adjunction-tree code. The raw code itself need not be well formed. -/
def internalSetHFNamedApply.dfn (ψ : Semisentence ℒₛₑₜ 1) :
    Semisentence ℒₛₑₜ 2 := f“y c.
  !internalSetApply.dfn y (!internalSetHFName.dfn c)
    (!((setFormulaCodeExpr ψ).name))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- This is syntax construction on the presentation c, not an external
choice of a presentation for every HF value. -/
noncomputable def internalSetHFNamedApply (ψ : Semisentence ℒₛₑₜ 1) (c : V) : V :=
  internalSetApply (internalSetHFName c) (SetSyntaxQuotation.quoteSetSemisentence ψ)

instance internalSetHFNamedApply.defined (ψ : Semisentence ℒₛₑₜ 1) :
    ℒₛₑₜ-function₁[V] (internalSetHFNamedApply ψ) via internalSetHFNamedApply.dfn ψ :=
  ⟨fun v ↦ by simp [internalSetHFNamedApply.dfn, internalSetHFNamedApply]⟩

instance internalSetHFNamedApply.definable (ψ : Semisentence ℒₛₑₜ 1) :
    ℒₛₑₜ-function₁[V] (internalSetHFNamedApply ψ) :=
  (internalSetHFNamedApply.defined ψ).to_definable

/-- Even a malformed raw presentation produces an actual native sentence. -/
theorem internalSetHFNamedApply_sentence (ψ : Semisentence ℒₛₑₜ 1) (c : V) :
    IsInternalSetSentence (internalSetHFNamedApply ψ c) :=
  internalSetApply_sentence (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ)

/-- Every raw presentation applies the predicate to its decoded value,
not to the presentation itself. The carrier need not be a model of ZF.
This theorem produces evaluation equivalence, not a native derivation. -/
theorem internalSetSatisfies_hfNamedApply {A : V} (hA : IsTransitive A)
    (h0 : (∅ : V) ∈ A) (hInsert : ∀ x ∈ A, ∀ s ∈ A, insert x s ∈ A)
    (ψ : Semisentence ℒₛₑₜ 1) (c : V) :
    internalSetSatisfies A (internalSetHFNamedApply ψ c) ↔
      evalInSet A ![internalSetHFDecode c] Empty.elim ψ := by
  have hDecA := internalSetHFDecode_mem_closed h0 hInsert c
  have he : ∀ i : Fin 1, (![internalSetHFDecode c] : Fin 1 → V) i ∈ A := by
    simp [hDecA]
  rw [internalSetHFNamedApply, internalSetSatisfies_apply (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ)]
  constructor
  · rintro ⟨z, hz, hName, hEval⟩
    have hzDec : z = internalSetHFDecode c :=
      (internalSetEval_hfName hA h0 hInsert c hz).mp hName
    subst z
    exact (internalSetEval_quoteSetSemisentence_iff A ψ ![internalSetHFDecode c] he).mp hEval
  · intro hEval
    exact ⟨internalSetHFDecode c, hDecA,
      (internalSetEval_hfName hA h0 hInsert c hDecA).mpr rfl,
      (internalSetEval_quoteSetSemisentence_iff A ψ ![internalSetHFDecode c] he).mpr hEval⟩

/-- Ambient truth follows only under the explicit syntactic boundedness
hypothesis on the fixed predicate. No unrestricted truth reflection or
proof-producing completeness principle is asserted. -/
theorem internalSetSatisfies_hfNamedApply_iff_of_membershipBounded {A : V}
    (hA : IsTransitive A) (h0 : (∅ : V) ∈ A)
    (hInsert : ∀ x ∈ A, ∀ s ∈ A, insert x s ∈ A)
    {ψ : Semisentence ℒₛₑₜ 1} (hψ : IsMembershipBounded ψ) (c : V) :
    internalSetSatisfies A (internalSetHFNamedApply ψ c) ↔
      V ⊧/![internalSetHFDecode c] ψ := by
  rw [internalSetSatisfies_hfNamedApply hA h0 hInsert ψ c]
  exact hψ.evalInSet_iff (fun a ha b hb ↦ hA.transitive a ha b hb)
    ![internalSetHFDecode c] Empty.elim
    (by simp [internalSetHFDecode_mem_closed h0 hInsert c])
    (fun x ↦ Empty.elim x)

/-- The HF carrier suffices and is not treated as a model of ZF. -/
theorem internalSetSatisfies_hfNamedApply_hf (ψ : Semisentence ℒₛₑₜ 1) (c : V) :
    internalSetSatisfies (cumulativeHierarchy (ω : V)) (internalSetHFNamedApply ψ c) ↔
      evalInSet (cumulativeHierarchy (ω : V)) ![internalSetHFDecode c] Empty.elim ψ :=
  internalSetSatisfies_hfNamedApply (cumulativeHierarchy_isTransitive IsOrdinal.ω)
    isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
    (fun _ hx _ hs ↦ isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hx hs) ψ c

theorem internalSetSatisfies_hfNamedApply_hf_iff_of_membershipBounded
    {ψ : Semisentence ℒₛₑₜ 1} (hψ : IsMembershipBounded ψ) (c : V) :
    internalSetSatisfies (cumulativeHierarchy (ω : V)) (internalSetHFNamedApply ψ c) ↔
      V ⊧/![internalSetHFDecode c] ψ :=
  internalSetSatisfies_hfNamedApply_iff_of_membershipBounded
    (cumulativeHierarchy_isTransitive IsOrdinal.ω)
    isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
    (fun _ hx _ hs ↦ isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hx hs) hψ c

/-- Every internally HF value has a certified presentation whose sentence
applies the given predicate to that actual value. Codes are chosen only
existentially at this one value, not as a family or canonical enumeration. -/
theorem exists_internalSetHFNamedApply_code {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (ψ : Semisentence ℒₛₑₜ 1) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = p ∧
      (internalSetSatisfies (cumulativeHierarchy (ω : V)) (internalSetHFNamedApply ψ c) ↔
        evalInSet (cumulativeHierarchy (ω : V)) ![p] Empty.elim ψ) := by
  obtain ⟨c, hc, hDecode⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hp
  refine ⟨c, hc, hDecode, ?_⟩
  simpa only [hDecode] using internalSetSatisfies_hfNamedApply_hf (V := V) ψ c

theorem exists_internalSetHFNamedApply_code_iff_of_membershipBounded {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    {ψ : Semisentence ℒₛₑₜ 1} (hψ : IsMembershipBounded ψ) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = p ∧
      (internalSetSatisfies (cumulativeHierarchy (ω : V)) (internalSetHFNamedApply ψ c) ↔
        V ⊧/![p] ψ) := by
  obtain ⟨c, hc, hDecode⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hp
  refine ⟨c, hc, hDecode, ?_⟩
  simpa only [hDecode] using
    internalSetSatisfies_hfNamedApply_hf_iff_of_membershipBounded (V := V) hψ c

/-- Actual native proof graphs are legitimate HF predicate arguments,
even if their internally finite domains are nonstandard. -/
theorem IsInternalSetTaitDerivation.exists_hfNamedApply_code {T d : V}
    (hd : IsInternalSetTaitDerivation T d) (ψ : Semisentence ℒₛₑₜ 1) :
    ∃ c, IsInternalSetCodeTree c ∧ internalSetHFDecode c = d ∧
      (internalSetSatisfies (cumulativeHierarchy (ω : V)) (internalSetHFNamedApply ψ c) ↔
        evalInSet (cumulativeHierarchy (ω : V)) ![d] Empty.elim ψ) :=
  exists_internalSetHFNamedApply_code hd.mem_cumulativeHierarchy_omega ψ
end
end FFL.FirstOrder.SetTheory
