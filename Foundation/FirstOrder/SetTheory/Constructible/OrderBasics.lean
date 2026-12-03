module

public import Foundation.FirstOrder.SetTheory.Choice.Basic
public import Foundation.FirstOrder.SetTheory.Club.Normal
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Ordinal.Arithmetic
public import Foundation.FirstOrder.SetTheory.Recursion
public import Foundation.FirstOrder.SetTheory.Regularity.Recursion
public import Foundation.FirstOrder.SetTheory.Tree.Basic
public import Foundation.FirstOrder.Tarski.Basic

/-!
# Well-Order Operations and Ordered Images

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### ConstructibleOrderBoundingStages -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A uniform working limit for constructing the canonical order at alpha.
It is an actual ordinal-arithmetic bound, not a bound inferred from rank. -/
noncomputable def constructibleOrderBoundingStage (α : V) : V :=
  ordMul (ω : V) (succ α)

instance constructibleOrderBoundingStage.definable :
    ℒₛₑₜ-function₁[V] (constructibleOrderBoundingStage (V := V)) := by
  unfold constructibleOrderBoundingStage
  zdef

private theorem boundingMul_strict {β γ : V} (hβ : IsOrdinal β) (hγ : IsOrdinal γ) (hβγ : β ∈ γ) :
    ordMul (ω : V) β ∈ ordMul (ω : V) γ :=
  ordMul_strictMono_right (α := (ω : V)) (β := β) (γ := γ) zero_mem_ω hβγ

private theorem boundingMul_dominates {α : V} (hα : IsOrdinal α) :
    α ⊆ ordMul (ω : V) α :=
  subset_ordMul_right (α := (ω : V)) (β := α) zero_mem_ω

/-- The working bound is always a nonzero limit ordinal. -/
theorem constructibleOrderBoundingStage_isLimit {α : V} (hα : IsOrdinal α) :
    IsLimitOrdinal (constructibleOrderBoundingStage α) := by
  rw [constructibleOrderBoundingStage, ordMul_succ]
  exact ordAdd_isLimitOrdinal (ordMul (ω : V) α) IsLimitOrdinal.omega

/-- The ordinal being constructed is strictly below its working limit. -/
theorem ordinal_mem_constructibleOrderBoundingStage {α : V} (hα : IsOrdinal α) :
    α ∈ constructibleOrderBoundingStage α :=
  boundingMul_dominates hα.succ α (mem_succ_self α)

/-- Even the next carrier index is available inside the working limit. -/
theorem succ_mem_constructibleOrderBoundingStage {α : V} (hα : IsOrdinal α) :
    succ α ∈ constructibleOrderBoundingStage α :=
  (constructibleOrderBoundingStage_isLimit hα).succ_mem
    (ordinal_mem_constructibleOrderBoundingStage hα)

theorem constructibleOrderBoundingStage_strict {α β : V}
    (hα : IsOrdinal α) (hβα : β ∈ α) :
    constructibleOrderBoundingStage β ∈ constructibleOrderBoundingStage α := by
  have hβ := hα.of_mem hβα
  let := hα
  let := hβ
  have hSucc : succ β ∈ succ α :=
    mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hβα))
  exact boundingMul_strict hβ.succ hα.succ hSucc

/-- Earlier admitted order values remain inside the next working limit:
the extra Def successor on an earlier bound is still strictly below it. -/
theorem succ_constructibleOrderBoundingStage_mem {α β : V}
    (hα : IsOrdinal α) (hβα : β ∈ α) :
    succ (constructibleOrderBoundingStage β) ∈ constructibleOrderBoundingStage α :=
  (constructibleOrderBoundingStage_isLimit hα).succ_mem
    (constructibleOrderBoundingStage_strict hα hβα)

theorem succ_constructibleOrderBoundingStage_subset {α β : V}
    (hα : IsOrdinal α) (hβα : β ∈ α) :
    succ (constructibleOrderBoundingStage β) ⊆ constructibleOrderBoundingStage α :=
  (constructibleOrderBoundingStage_isLimit hα).1.transitive
    _ (succ_constructibleOrderBoundingStage_mem hα hβα)

theorem constructibleOrderBoundingStage_mono {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    constructibleOrderBoundingStage α ⊆ constructibleOrderBoundingStage β := by
  let := hα
  let := hβ
  rcases IsOrdinal.subset_iff.mp hαβ with rfl | hαβ
  · exact subset_refl _
  · exact (constructibleOrderBoundingStage_isLimit hβ).1.transitive
      _ (constructibleOrderBoundingStage_strict hβ hαβ)

end
end FFL.FirstOrder.SetTheory

/-! ### FiniteHistoryInduction -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native induction on the interval from zero through k. The step is
only required below k; hence there is no hypothesis on a missing next
entry of a finite graph. -/
theorem naturalNumber_induction_through {k : V} (hk : k ∈ (ω : V))
    (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) (hZero : P 0)
    (hStep : ∀ i ∈ k, P i → P (succ i)) : ∀ i ∈ succ k, P i := by
  let := hP
  have hAll : ∀ i ∈ (ω : V), i ∈ succ k → P i := by
    apply naturalNumber_induction (P := fun i ↦ i ∈ succ k → P i) (by zdef)
    · exact fun _ ↦ hZero
    · intro i _hi ih hs
      have hik : i ∈ k := by
        rcases mem_succ_iff.mp hs with he | hs'
        · exact he ▸ mem_succ_self i
        · exact (IsOrdinal.nat hk).transitive _ hs' i (mem_succ_self i)
      exact hStep i hik (ih (mem_succ_iff.mpr (Or.inr hik)))
  intro i hi
  exact hAll i (IsOrdinal.ω.transitive _ (ω_succ_closed hk) i hi) hi


/-- A functional candidate is exactly the finite restriction of G when
its first entry agrees, and on each adjacent pair agreement propagates.
The candidate is a set in the model, not an external list. -/
theorem classFunctionRestriction_eq_of_finite_recursion
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) {k F : V} (hk : k ∈ (ω : V))
    (hF : IsFunction F) (hd : domain F = succ k)
    (hZero : F ‘ (0 : V) = G 0)
    (hStep : ∀ i ∈ k, F ‘ i = G i → F ‘ (succ i) = G (succ i)) :
    F = classFunctionRestriction G hG (succ k) := by
  let := hG
  have hVal := naturalNumber_induction_through hk (fun i ↦ F ‘ i = G i)
    (by zdef) hZero hStep
  apply classFunctionRestriction_eq_of_graph hG hF hd
  intro j hj T
  rw [← IsFunction.value_eq_iff_kpair_mem (hd ▸ hj), hVal j hj]
  exact eq_comm

end
end FFL.FirstOrder.SetTheory

/-! ### FormulaParameterCapture -/

namespace FFL.FirstOrder.Semiformula
section

theorem captureParameters_no_free {L : Language} {n : ℕ}
    (φ : Semiproposition L n) :
    (Rew.fixitr n φ.fvSup ▹ φ).freeVariables = ∅ := by
  ext x
  suffices ¬(Rew.fixitr n φ.fvSup ▹ φ).FVar? x by simpa using this
  rw [Rew.eq_bind (Rew.fixitr n φ.fvSup)]
  intro h
  rcases fvar?_rew h with (⟨i, hi⟩ | ⟨i, hi, hx⟩)
  · simp at hi
  · have hlt := lt_fvSup_of_fvar? hi
    simp [Rew.fixitr_fvar, hlt] at hx

/-- Replace the finitely many free names of a fixed formula by additional
bound parameters. Existing bound variables remain first in the tuple.
This is external syntax manipulation, not a truth predicate. -/
def captureParameters {L : Language} {n : ℕ} (φ : Semiproposition L n) :
    Semisentence L (φ.fvSup + n) :=
  Rew.map (Fin.cast (Nat.add_comm n φ.fvSup)) Empty.elim ▹
    (Rew.fixitr n φ.fvSup ▹ φ).toEmpty (captureParameters_no_free φ)

/-- Capturing parameters preserves evaluation in every structure. -/
theorem eval_captureParameters {L : Language} {M : Type*} [s : Tarski.Structure L M]
    {n : ℕ} (φ : Semiproposition L n) (e : Fin n → M) (ε : ℕ → M) :
    Evalb (L := L) (M := M) (Matrix.appendr e (fun i : Fin φ.fvSup ↦ ε i.val))
      (captureParameters φ) ↔ Eval (L := L) (M := M) e ε φ := by
  unfold captureParameters
  rw [eval_map]
  simp only [Empty.eq_elim]
  change Evalb (L := L) (M := M) _ _ ↔ _
  rw [← eval_toEmpty (f := ε), eval_rew]
  have hb : (Semiterm.val (L := L) (M := M)
      (Matrix.appendr e (fun i : Fin φ.fvSup ↦ ε i.val) ∘
        Fin.cast (Nat.add_comm n φ.fvSup)) ε ∘
      Rew.fixitr n φ.fvSup ∘ Semiterm.bvar) = e := by
    funext i
    simp [Function.comp_def, Matrix.appendr, Matrix.vecAppend_eq_ite]
  rw [hb]
  apply eval_iff_of_funEqOn φ
  intro i hi
  have hlt := lt_fvSup_of_fvar? hi
  simp [Function.comp_def, Rew.fixitr_fvar, hlt, Matrix.appendr, Matrix.vecAppend_eq_ite]

end
end FFL.FirstOrder.Semiformula

/-! ### TransfiniteRecursionBridge -/

namespace FFL.FirstOrder.SetTheory
namespace IsOrdinal
section

/-- Formula for a transfinite recursion graph `f` of length `β` with step `step`. -/
def IsRecursionFunctionGraph.dfn (step : Semisentence ℒₛₑₜ 2) : Semisentence ℒₛₑₜ 2 :=
  f“β f. !IsFunction.dfn f ∧ !domain.dfn f = β ∧
    ∀ γ ∈ β, ∃ z, !kpair.dfn γ z ∈ f ∧ !step z (!restrict.dfn f γ)”

/-- Formula for the value of transfinite recursion at `α` via a recursion graph. -/
def IsTransfiniteRecursionValueOfFunction.dfn (step : Semisentence ℒₛₑₜ 2) :
    Semisentence ℒₛₑₜ 2 :=
  f“α y. ∃ f, !(IsRecursionFunctionGraph.dfn step) α f ∧ !step y f”

/-- Formula for the successor/limit recursion step with initial value `initial` and step `step`. -/
def SuccLimitRecursionStep.dfn (initial : Semisentence ℒₛₑₜ 1)
    (step : Semisentence ℒₛₑₜ 2) : Semisentence ℒₛₑₜ 2 :=
  f“y r. ((!isEmpty (!domain.dfn r)) ∧ !initial y) ∨
    (∃ β, !domain.dfn r = !succ.dfn β ∧ !step y (!value.dfn r β)) ∨
    ((¬ !isEmpty (!domain.dfn r)) ∧
      (∀ β, !domain.dfn r ≠ !succ.dfn β) ∧ y = !sUnion.dfn (!range.dfn r))”

/-- Formula for the ordinal-guarded transfinite recursion value. -/
def IsTransfiniteRecursionValue.dfn (step : Semisentence ℒₛₑₜ 2) : Semisentence ℒₛₑₜ 2 :=
  f“y α. !IsOrdinal.dfn α ∧ !(IsTransfiniteRecursionValueOfFunction.dfn step) α y”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `f` is the recursion graph of `F` on `β`. -/
def IsRecursionFunctionGraph (F : V → V) (β f : V) : Prop :=
  IsFunction f ∧ domain f = β ∧ ∀ γ ∈ β, ∃ z, ⟨γ, z⟩ₖ ∈ f ∧ z = F (f ↾ γ)

/-- `y` is the transfinite recursion value of `F` at `α` witnessed by a recursion graph. -/
def IsTransfiniteRecursionValueOfFunction (F : V → V) (α y : V) : Prop :=
  ∃ f, IsRecursionFunctionGraph F α f ∧ y = F f

theorem isRecursionFunctionGraph_iff_isAttempt {F : V → V} {α f : V} (hα : IsOrdinal α) :
    IsRecursionFunctionGraph F α f ↔ IsAttempt F f ∧ lh f = α := by
  constructor
  · rintro ⟨hf, hdom, hrec⟩
    have hSeq : Seq f := Seq.seq_iff.mpr ⟨hf, hdom ▸ hα⟩
    have hlh : lh f = α := by rw [← hSeq.domain_eq, hdom]
    refine ⟨⟨hSeq, fun β hβ y ↦ ?_⟩, hlh⟩
    rw [hlh] at hβ
    obtain ⟨z, hβz, rfl⟩ := hrec β hβ
    constructor
    · intro hβy
      exact hf.unique hβy hβz
    · rintro rfl
      exact hβz
  · rintro ⟨⟨hSeq, hAtt⟩, hlh⟩
    have hdom : domain f = α := by rw [hSeq.domain_eq, hlh]
    refine ⟨hSeq.IsFunction, hdom, fun γ hγ ↦ ?_⟩
    exact ⟨F (f ↾ γ), (hAtt γ (hlh.symm ▸ hγ) (F (f ↾ γ))).mpr rfl, rfl⟩

theorem isRecursionFunctionGraph_unique_on {F : V → V} {α : Ordinal V} {f g : V}
    (hf : IsRecursionFunctionGraph F α.val f) (hg : IsRecursionFunctionGraph F α.val g) :
    f = g := by
  obtain ⟨hfA, hfL⟩ := (isRecursionFunctionGraph_iff_isAttempt α.ordinal).mp hf
  obtain ⟨hgA, hgL⟩ := (isRecursionFunctionGraph_iff_isAttempt α.ordinal).mp hg
  exact IsAttempt.isAttempt_unique hfA hgA hfL hgL

/-- Unique recursion graph on `α`, or `∅` when none exists. -/
noncomputable def recursionFunctionOrDefault (F : V → V) (α : V) : V :=
  attemptOrEmpty F α

theorem recursionFunctionOrDefault_notDefaultBranch_on (F : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (α : Ordinal V) :
    IsRecursionFunctionGraph F α.val (recursionFunctionOrDefault F α.val) :=
  (isRecursionFunctionGraph_iff_isAttempt α.ordinal).mpr
    ⟨FFL.FirstOrder.SetTheory.Replacement.isAttempt_attemptOrEmpty F hF α,
      FFL.FirstOrder.SetTheory.Replacement.lh_attemptOrEmpty_eq F hF α⟩

theorem recursionFunctionOrDefault_definable (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-function₁[V] (recursionFunctionOrDefault F) := by
  have : ℒₛₑₜ-predicate[V] (IsAttempt F) := IsAttempt.definable hF
  suffices ℒₛₑₜ-relation[V] (· = attemptOrEmpty F ·) by exact this
  simp only [attemptOrEmpty, Classical.choose!_eq_iff_right]
  unfold IsAttempt.Exists
  zdef

/-- Function-form transfinite recursion value at `α`. -/
noncomputable def transfiniteRecursionValueFn (F : V → V) (α : V) : V :=
  F (recursionFunctionOrDefault F α)

/-- Parameterized transfinite recursion value. -/
noncomputable def transfiniteRecursionValueFnVar (Φ : V → V → V) (a α : V) : V :=
  transfiniteRecursionValueFn (Φ a) α

theorem transfiniteRecursionValueFn_definable (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-function₁[V] (transfiniteRecursionValueFn F) := by
  have : ℒₛₑₜ-function₁[V] F := hF
  have : ℒₛₑₜ-function₁[V] (recursionFunctionOrDefault F) :=
    recursionFunctionOrDefault_definable F hF
  unfold transfiniteRecursionValueFn
  zdef

theorem transfiniteRecursionValueFnVar_definable (Φ : V → V → V) (hΦ : ℒₛₑₜ-function₂[V] Φ) :
    ℒₛₑₜ-function₂[V] (transfiniteRecursionValueFnVar Φ) := by
  have : ℒₛₑₜ-function₂[V] Φ := hΦ
  have hAttempt : ℒₛₑₜ-relation₃[V] (fun f a α ↦ IsAttempt (Φ a) f ∧ lh f = α) := by
    unfold IsAttempt
    zdef
  have hRec : ℒₛₑₜ-function₂[V] (fun a α ↦ recursionFunctionOrDefault (Φ a) α) := by
    suffices ℒₛₑₜ-relation₃[V] (fun r a α ↦ r = attemptOrEmpty (Φ a) α) by exact this
    have hR : ℒₛₑₜ-relation₃[V] (fun r a α ↦
        ((∃ f, IsAttempt (Φ a) f ∧ lh f = α) → IsAttempt (Φ a) r ∧ lh r = α) ∧
        (¬(∃ f, IsAttempt (Φ a) f ∧ lh f = α) → r = ∅)) := by
      zdef
    apply hR.of_iff
    intro v
    simp only [attemptOrEmpty, Classical.choose!_eq_iff_right, IsAttempt.Exists]
  unfold transfiniteRecursionValueFnVar transfiniteRecursionValueFn
  zdef

theorem kpair_mem_recursionFunctionOrDefault_iff_eq_transfiniteRecursionValueFn_of_mem
    (F : V → V) (hF : ℒₛₑₜ-function₁[V] F)
    {α β y : V} (hα : IsOrdinal α) (hβα : β ∈ α) :
    ⟨β, y⟩ₖ ∈ recursionFunctionOrDefault F α ↔ y = transfiniteRecursionValueFn F β := by
  let αo : Ordinal V := ⟨α, hα⟩
  have hEq : recursionFunctionOrDefault F α =
      FFL.FirstOrder.SetTheory.Replacement.replAttemptOrEmpty F hF α :=
    FFL.FirstOrder.SetTheory.Replacement.attemptOrEmpty_eq_replAttemptOrEmpty F hF αo
  rw [hEq, FFL.FirstOrder.SetTheory.Replacement.mem_replAttemptOrEmpty_iff]
  constructor
  · rintro ⟨γ, _hγα, hpair⟩
    obtain ⟨rfl, rfl⟩ := kpair_eq_pairValueAttempt_iff.mp hpair
    rfl
  · rintro rfl
    exact ⟨β, hβα, kpair_eq_pairValueAttempt_iff.mpr ⟨rfl, rfl⟩⟩

theorem isTransfiniteRecursionValueOfFunction_iff_eq_transfiniteRecursionValueFn
    (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) {α y : V} (hα : IsOrdinal α) :
    IsTransfiniteRecursionValueOfFunction F α y ↔ y = transfiniteRecursionValueFn F α := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hEq := isRecursionFunctionGraph_unique_on (α := ⟨α, hα⟩) hf
      (recursionFunctionOrDefault_notDefaultBranch_on F hF ⟨α, hα⟩)
    rw [hEq]
    rfl
  · rintro rfl
    exact ⟨recursionFunctionOrDefault F α,
      recursionFunctionOrDefault_notDefaultBranch_on F hF ⟨α, hα⟩, rfl⟩

/-- Replacement graph of `β ↦ transfiniteRecursionValueFn F β` on domain `α`. -/
noncomputable def transfiniteRecursionValueFnReplacementGraph
    (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (α : V) : V :=
  classFunctionRestriction (transfiniteRecursionValueFn F)
    (transfiniteRecursionValueFn_definable F hF) α

theorem transfiniteRecursionValueFnReplacementGraph_spec
    (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (α : V) :
    IsFunction (transfiniteRecursionValueFnReplacementGraph F hF α) ∧
    domain (transfiniteRecursionValueFnReplacementGraph F hF α) = α ∧
    ∀ β ∈ α, ∀ y,
      ⟨β, y⟩ₖ ∈ transfiniteRecursionValueFnReplacementGraph F hF α ↔
        y = transfiniteRecursionValueFn F β := by
  refine ⟨(inferInstance : IsFunction (classFunctionRestriction (transfiniteRecursionValueFn F)
      (transfiniteRecursionValueFn_definable F hF) α)),
    domain_classFunctionRestriction (transfiniteRecursionValueFn F)
      (transfiniteRecursionValueFn_definable F hF) α, ?_⟩
  intro β hβα y
  unfold transfiniteRecursionValueFnReplacementGraph
  rw [kpair_mem_classFunctionRestriction]
  exact ⟨And.right, fun h ↦ ⟨hβα, h⟩⟩

theorem transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal
    (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) {α : V} (hα : IsOrdinal α) :
    F (transfiniteRecursionValueFnReplacementGraph F hF α) =
      transfiniteRecursionValueFn F α := by
  have hEq : transfiniteRecursionValueFnReplacementGraph F hF α =
      recursionFunctionOrDefault F α := by
    let αo : Ordinal V := ⟨α, hα⟩
    have hRepl : recursionFunctionOrDefault F α =
        FFL.FirstOrder.SetTheory.Replacement.replAttemptOrEmpty F hF α :=
      FFL.FirstOrder.SetTheory.Replacement.attemptOrEmpty_eq_replAttemptOrEmpty F hF αo
    rw [hRepl]
    ext p
    rw [FFL.FirstOrder.SetTheory.Replacement.mem_replAttemptOrEmpty_iff]
    unfold transfiniteRecursionValueFnReplacementGraph
    have hFn : IsFunction (classFunctionRestriction (transfiniteRecursionValueFn F)
        (transfiniteRecursionValueFn_definable F hF) α) := inferInstance
    constructor
    · intro hp
      obtain ⟨X, Y, hXY⟩ := hFn.1
      obtain ⟨β, _, y, _, rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp hXY).1 p hp)
      obtain ⟨hβα, rfl⟩ := kpair_mem_classFunctionRestriction.mp hp
      exact ⟨β, hβα, kpair_eq_pairValueAttempt_iff.mpr ⟨rfl, rfl⟩⟩
    · rintro ⟨β, hβα, rfl⟩
      exact kpair_mem_classFunctionRestriction.mpr ⟨hβα, rfl⟩
  rw [hEq]
  rfl

/-- Successor/limit recursion step taking unions at limits. -/
noncomputable def SuccLimitRecursionStep (a₀ : V) (F : V → V) (r : V) : V := by
  classical
  by_cases h0 : domain r = ∅
  · exact a₀
  · by_cases hs : ∃ β : V, domain r = succ β
    · exact F (value r (Classical.choose hs))
    · exact ⋃ˢ range r

theorem succLimitRecursionStep_eq_iff (a₀ : V) (F : V → V) (r y : V) :
    y = SuccLimitRecursionStep a₀ F r ↔
      (domain r = ∅ ∧ y = a₀) ∨
      (∃ β, domain r = succ β ∧ y = F (value r β)) ∨
      (domain r ≠ ∅ ∧ (∀ β, domain r ≠ succ β) ∧ y = ⋃ˢ range r) := by
  classical
  constructor
  · intro hy
    by_cases h0 : domain r = ∅
    · exact Or.inl ⟨h0, by simpa [SuccLimitRecursionStep, h0] using hy⟩
    · right
      by_cases hs : ∃ β : V, domain r = succ β
      · exact Or.inl ⟨Classical.choose hs, Classical.choose_spec hs,
          by simpa [SuccLimitRecursionStep, h0, hs] using hy⟩
      · exact Or.inr ⟨h0, fun β hβ ↦ hs ⟨β, hβ⟩,
          by simpa [SuccLimitRecursionStep, h0, hs] using hy⟩
  · rintro (⟨h0, hy⟩ | ⟨β, hβ, hy⟩ | ⟨h0, hs, hy⟩)
    · simpa [SuccLimitRecursionStep, h0] using hy
    · have hs : ∃ γ : V, domain r = succ γ := ⟨β, hβ⟩
      have hChoose : Classical.choose hs = β :=
        succ_inj.mp ((Classical.choose_spec hs).symm.trans hβ)
      have h0 : domain r ≠ (∅ : V) := fun h ↦
        not_mem_empty (h ▸ hβ.symm ▸ mem_succ_self β)
      simpa [SuccLimitRecursionStep, h0, hs, hChoose] using hy
    · have hs' : ¬∃ β : V, domain r = succ β := fun ⟨β, hβ⟩ ↦ hs β hβ
      simpa [SuccLimitRecursionStep, h0, hs'] using hy

theorem succLimitRecursionStep_definable (a₀ : V) (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-function₁[V] (SuccLimitRecursionStep a₀ F) := by
  have : ℒₛₑₜ-function₁[V] F := hF
  have hGraph : ℒₛₑₜ-relation[V] (fun y r : V ↦
      (domain r = ∅ ∧ y = a₀) ∨
      (∃ β, domain r = succ β ∧ y = F (value r β)) ∨
      (domain r ≠ ∅ ∧ (∀ β, domain r ≠ succ β) ∧ y = ⋃ˢ range r)) := by
    zdef
  apply hGraph.of_iff
  intro e
  exact succLimitRecursionStep_eq_iff a₀ F (e 1) (e 0)

theorem succLimitRecursionStep_definable_varInit (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-function₂[V] (fun a₀ r ↦ SuccLimitRecursionStep a₀ F r) := by
  have : ℒₛₑₜ-function₁[V] F := hF
  have hGraph : ℒₛₑₜ-relation₃[V] (fun y a₀ r ↦
      (domain r = ∅ ∧ y = a₀) ∨
      (∃ β, domain r = succ β ∧ y = F (value r β)) ∨
      (domain r ≠ ∅ ∧ (∀ β, domain r ≠ succ β) ∧ y = ⋃ˢ range r)) := by
    zdef
  apply hGraph.of_iff
  intro e
  exact succLimitRecursionStep_eq_iff (e 1) F (e 2) (e 0)

theorem succLimitRecursionStep_zero_transfiniteRecursionValueFn
    (a₀ : V) (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    transfiniteRecursionValueFn (SuccLimitRecursionStep a₀ F) 0 = a₀ := by
  let G := SuccLimitRecursionStep a₀ F
  have hG := succLimitRecursionStep_definable a₀ F hF
  have hr := transfiniteRecursionValueFnReplacementGraph_spec G hG (0 : V)
  rw [← transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal G hG IsOrdinal.zero]
  exact ((succLimitRecursionStep_eq_iff a₀ F _ a₀).mpr
    (Or.inl ⟨by simpa only [zero_def] using hr.2.1, rfl⟩)).symm

theorem succLimitRecursionStep_successor_transfiniteRecursionValueFn
    (a₀ : V) (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) {α : V} (hα : IsOrdinal α) :
    transfiniteRecursionValueFn (SuccLimitRecursionStep a₀ F) (succ α) =
      F (transfiniteRecursionValueFn (SuccLimitRecursionStep a₀ F) α) := by
  let G := SuccLimitRecursionStep a₀ F
  have hG := succLimitRecursionStep_definable a₀ F hF
  let r := transfiniteRecursionValueFnReplacementGraph G hG (succ α)
  have hr := transfiniteRecursionValueFnReplacementGraph_spec G hG (succ α)
  have hPair : ⟨α, transfiniteRecursionValueFn G α⟩ₖ ∈ r :=
    (hr.2.2 α (mem_succ_self α) _).mpr rfl
  have hVal : value r α = transfiniteRecursionValueFn G α :=
    value_eq_of_kpair_mem (hr.1.mem_function) hPair
  rw [← transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal G hG hα.succ]
  exact ((succLimitRecursionStep_eq_iff a₀ F r _).mpr
    (Or.inr (Or.inl ⟨α, hr.2.1, congrArg F hVal.symm⟩))).symm

theorem mem_succLimitRecursionValue_limit
    (a : V) (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ transfiniteRecursionValueFn (SuccLimitRecursionStep a F) α ↔
      ∃ β ∈ α, x ∈ transfiniteRecursionValueFn (SuccLimitRecursionStep a F) β := by
  let G := SuccLimitRecursionStep a F
  have hG := succLimitRecursionStep_definable a F hF
  let r := transfiniteRecursionValueFnReplacementGraph G hG α
  have hr := transfiniteRecursionValueFnReplacementGraph_spec G hG α
  have hn : domain r ≠ ∅ := by
    rw [hr.2.1]
    exact hα.ne_empty
  have hs : ∀ β, domain r ≠ succ β := by
    intro β hβ
    rw [hr.2.1] at hβ
    exact (mem_irrefl α (hβ ▸ hα.succ_mem (hβ.symm ▸ mem_succ_self β))).elim
  have hv : transfiniteRecursionValueFn G α = ⋃ˢ range r := by
    rw [← transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal G hG hα.isOrdinal]
    exact ((succLimitRecursionStep_eq_iff a F r (⋃ˢ range r)).mpr
      (Or.inr (Or.inr ⟨hn, hs, rfl⟩))).symm
  change x ∈ transfiniteRecursionValueFn G α ↔ _
  rw [hv]
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨β, hb⟩ := mem_range_iff.mp hy
    have hβα : β ∈ α := by simpa [r, hr.2.1] using mem_domain_of_kpair_mem hb
    exact ⟨β, hβα, (hr.2.2 β hβα y).mp hb ▸ hxy⟩
  · rintro ⟨β, hβα, hx⟩
    exact mem_sUnion_iff.mpr ⟨_, mem_range_iff.mpr ⟨β, (hr.2.2 β hβα _).mpr rfl⟩, hx⟩

instance IsRecursionFunctionGraph.defined (F : V → V) (step : Semisentence ℒₛₑₜ 2)
    [hF : ℒₛₑₜ-function₁[V] F via step] :
    ℒₛₑₜ-relation[V] (IsRecursionFunctionGraph F) via IsRecursionFunctionGraph.dfn step :=
  ⟨fun v ↦ by simp [IsRecursionFunctionGraph.dfn, IsRecursionFunctionGraph]⟩

instance IsTransfiniteRecursionValueOfFunction.defined (F : V → V) (step : Semisentence ℒₛₑₜ 2)
    [hF : ℒₛₑₜ-function₁[V] F via step] :
    ℒₛₑₜ-relation[V] (IsTransfiniteRecursionValueOfFunction F)
      via IsTransfiniteRecursionValueOfFunction.dfn step :=
  ⟨fun v ↦ by
    simp [IsTransfiniteRecursionValueOfFunction.dfn,
      IsTransfiniteRecursionValueOfFunction]⟩

instance SuccLimitRecursionStep.defined (a₀ : V) (F : V → V)
    (initial : Semisentence ℒₛₑₜ 1) (step : Semisentence ℒₛₑₜ 2)
    [hInitial : ℒₛₑₜ-function₀[V] a₀ via initial]
    [hF : ℒₛₑₜ-function₁[V] F via step] :
    ℒₛₑₜ-function₁[V] (SuccLimitRecursionStep a₀ F)
      via SuccLimitRecursionStep.dfn initial step :=
  ⟨fun v ↦ by
    simpa [SuccLimitRecursionStep.dfn, isEmpty_iff_eq_empty] using
      (succLimitRecursionStep_eq_iff a₀ F (v 1) (v 0)).symm⟩

/-- Ordinal-guarded transfinite recursion value relation. -/
def IsTransfiniteRecursionValue (F : V → V) (y α : V) : Prop :=
  IsOrdinal α ∧ y = transfiniteRecursionValueFn F α

instance IsTransfiniteRecursionValue.defined (F : V → V) (step : Semisentence ℒₛₑₜ 2)
    [hF : ℒₛₑₜ-function₁[V] F via step] :
    ℒₛₑₜ-relation[V] (IsTransfiniteRecursionValue F) via IsTransfiniteRecursionValue.dfn step := by
  have hFdef : ℒₛₑₜ-function₁[V] F := DefinedFunction.to_definable hF
  refine ⟨fun v ↦ ?_⟩
  have hFormula : (V ⊧/v (IsTransfiniteRecursionValue.dfn step)) ↔
      IsOrdinal (v 1) ∧ IsTransfiniteRecursionValueOfFunction F (v 1) (v 0) := by
    simp [IsTransfiniteRecursionValue.dfn]
  rw [hFormula]
  exact and_congr_right fun hα ↦
    isTransfiniteRecursionValueOfFunction_iff_eq_transfiniteRecursionValueFn F hFdef hα

end
end IsOrdinal
end FFL.FirstOrder.SetTheory

/-! ### GeneralSuccLimitRecursion -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Successor/limit recursion with an arbitrary operation on the set of
earlier values at a limit. The raw step has no ordinal-validity guard. -/
noncomputable def generalSuccLimitStep (a : V) (F H : V → V) (r : V) : V := by
  classical
  by_cases h0 : domain r = ∅
  · exact a
  · by_cases hs : ∃ β : V, domain r = succ β
    · exact F (value r (Classical.choose hs))
    · exact H (range r)

/-- The selected successor is unique by injectivity of ordinal successor,
so the graph has a choice-free three-branch characterization. -/
theorem generalSuccLimitStep_eq_iff (a : V) (F H : V → V) (r y : V) :
    y = generalSuccLimitStep a F H r ↔
      (domain r = ∅ ∧ y = a) ∨
      (∃ β, domain r = succ β ∧ y = F (value r β)) ∨
      (domain r ≠ ∅ ∧ (∀ β, domain r ≠ succ β) ∧ y = H (range r)) := by
  classical
  constructor
  · intro hy
    by_cases h0 : domain r = ∅
    · exact Or.inl ⟨h0, by simpa [generalSuccLimitStep, h0] using hy⟩
    · right
      by_cases hs : ∃ β : V, domain r = succ β
      · exact Or.inl ⟨Classical.choose hs, Classical.choose_spec hs,
          by simpa [generalSuccLimitStep, h0, hs] using hy⟩
      · exact Or.inr ⟨h0, fun β hβ ↦ hs ⟨β, hβ⟩,
          by simpa [generalSuccLimitStep, h0, hs] using hy⟩
  · rintro (⟨h0, hy⟩ | ⟨β, hβ, hy⟩ | ⟨h0, hs, hy⟩)
    · simpa [generalSuccLimitStep, h0] using hy
    · have hs : ∃ γ : V, domain r = succ γ := ⟨β, hβ⟩
      have hChoose : Classical.choose hs = β :=
        succ_inj.mp ((Classical.choose_spec hs).symm.trans hβ)
      have h0 : domain r ≠ (∅ : V) := by
        intro h
        exact not_mem_empty (h ▸ hβ.symm ▸ mem_succ_self β)
      simpa [generalSuccLimitStep, h0, hs, hChoose] using hy
    · have hs' : ¬∃ β : V, domain r = succ β := by
        rintro ⟨β, hβ⟩
        exact hs β hβ
      simpa [generalSuccLimitStep, h0, hs'] using hy

theorem generalSuccLimitStep.definable (a : V) (F H : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (hH : ℒₛₑₜ-function₁[V] H) :
    ℒₛₑₜ-function₁[V] (generalSuccLimitStep a F H) := by
  let := hF
  let := hH
  have hGraph : ℒₛₑₜ-relation[V] (fun y r : V ↦
      (domain r = ∅ ∧ y = a) ∨
      (∃ β, domain r = succ β ∧ y = F (value r β)) ∨
      (domain r ≠ ∅ ∧ (∀ β, domain r ≠ succ β) ∧ y = H (range r))) := by
    zdef
  apply hGraph.of_iff
  intro e
  exact generalSuccLimitStep_eq_iff a F H (e 1) (e 0)


/-- Native replacement histories are the restriction of the actual
recursive-value class function, on arbitrary set inputs. -/
theorem IsOrdinal.transfiniteRecursionValueFnReplacementGraph_eq_classFunctionRestriction
    (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (α : V) :
    IsOrdinal.transfiniteRecursionValueFnReplacementGraph F hF α =
      classFunctionRestriction (IsOrdinal.transfiniteRecursionValueFn F)
        (IsOrdinal.transfiniteRecursionValueFn_definable F hF) α := by
  have h := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec F hF α
  exact classFunctionRestriction_eq_of_graph
    (IsOrdinal.transfiniteRecursionValueFn_definable F hF) h.1 h.2.1 h.2.2

instance IsOrdinal.transfiniteRecursionValueFnReplacementGraph_definable
    (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-function₁[V] (IsOrdinal.transfiniteRecursionValueFnReplacementGraph F hF) := by
  have hEq : IsOrdinal.transfiniteRecursionValueFnReplacementGraph F hF =
      classFunctionRestriction (IsOrdinal.transfiniteRecursionValueFn F)
        (IsOrdinal.transfiniteRecursionValueFn_definable F hF) := by
    funext α
    exact IsOrdinal.transfiniteRecursionValueFnReplacementGraph_eq_classFunctionRestriction F hF α
  rw [hEq]
  exact classFunctionRestriction.definable _ _

/-- Range membership is exact on every set domain, not only on ordinals. -/
theorem mem_range_transfiniteRecursionValueFnReplacementGraph
    (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (α y : V) :
    y ∈ range (IsOrdinal.transfiniteRecursionValueFnReplacementGraph F hF α) ↔
      ∃ β ∈ α, y = IsOrdinal.transfiniteRecursionValueFn F β := by
  have h := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec F hF α
  constructor
  · intro hy
    obtain ⟨β, hβy⟩ := mem_range_iff.mp hy
    have hβα : β ∈ α := h.2.1 ▸ mem_domain_of_kpair_mem hβy
    exact ⟨β, hβα, (h.2.2 β hβα y).mp hβy⟩
  · rintro ⟨β, hβ, hy⟩
    exact mem_range_iff.mpr ⟨β, (h.2.2 β hβ y).mpr hy⟩

theorem generalSuccLimitValue_zero (a : V) (F H : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (hH : ℒₛₑₜ-function₁[V] H) :
    IsOrdinal.transfiniteRecursionValueFn (generalSuccLimitStep a F H) 0 = a := by
  let G : V → V := generalSuccLimitStep a F H
  have hG := generalSuccLimitStep.definable a F H hF hH
  have hr := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec G hG (0 : V)
  rw [← IsOrdinal.transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal G hG
    IsOrdinal.zero]
  exact ((generalSuccLimitStep_eq_iff a F H _ a).mpr
    (Or.inl ⟨by simpa only [zero_def] using hr.2.1, rfl⟩)).symm

theorem generalSuccLimitValue_succ (a : V) (F H : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (hH : ℒₛₑₜ-function₁[V] H)
    {α : V} (hα : IsOrdinal α) :
    IsOrdinal.transfiniteRecursionValueFn (generalSuccLimitStep a F H) (succ α) =
      F (IsOrdinal.transfiniteRecursionValueFn (generalSuccLimitStep a F H) α) := by
  let G : V → V := generalSuccLimitStep a F H
  have hG := generalSuccLimitStep.definable a F H hF hH
  let r : V := IsOrdinal.transfiniteRecursionValueFnReplacementGraph G hG (succ α)
  have hr := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec G hG (succ α)
  let : IsFunction r := hr.1
  have hPair : ⟨α, IsOrdinal.transfiniteRecursionValueFn G α⟩ₖ ∈ r :=
    (hr.2.2 α (mem_succ_self α) _).mpr rfl
  have hValue : value r α = IsOrdinal.transfiniteRecursionValueFn G α :=
    value_eq_of_kpair_mem (IsFunction.mem_function r) hPair
  rw [← IsOrdinal.transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal
    G hG (IsOrdinal.succ (α := α))]
  exact ((generalSuccLimitStep_eq_iff a F H r _).mpr
    (Or.inr (Or.inl ⟨α, hr.2.1, congrArg F hValue.symm⟩))).symm

/-- At a nonzero limit the chosen limit operation receives exactly the
set of earlier values, with no enumeration or choice of that set. -/
theorem generalSuccLimitValue_limit (a : V) (F H : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (hH : ℒₛₑₜ-function₁[V] H)
    {α : V} (hα : IsLimitOrdinal α) :
    IsOrdinal.transfiniteRecursionValueFn (generalSuccLimitStep a F H) α =
      H (range (IsOrdinal.transfiniteRecursionValueFnReplacementGraph
        (generalSuccLimitStep a F H) (generalSuccLimitStep.definable a F H hF hH) α)) := by
  let G : V → V := generalSuccLimitStep a F H
  have hG := generalSuccLimitStep.definable a F H hF hH
  have hr := IsOrdinal.transfiniteRecursionValueFnReplacementGraph_spec G hG α
  rw [← IsOrdinal.transfiniteRecursionValueFn_eq_apply_replacementGraph_of_ordinal G hG hα.1]
  apply ((generalSuccLimitStep_eq_iff a F H _ _).mpr ?_).symm
  exact Or.inr (Or.inr ⟨by simpa only [hr.2.1] using hα.ne_empty,
    fun β hβ ↦ mem_irrefl α
      ((hr.2.1.symm.trans hβ) ▸ hα.succ_mem ((hr.2.1.symm.trans hβ).symm ▸ mem_succ_self β)),
    rfl⟩)

end
end FFL.FirstOrder.SetTheory

/-! ### OmegaClassIterationParameters -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native omega iteration is definable simultaneously in a parameter
of the step and in the initial value. This is not a choice of unrelated
iteration graphs: the unique graph certificate determines the result. -/
theorem omegaClassIteration_parameter_definable (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F) :
    ℒₛₑₜ-function₂[V] (fun p x ↦
      omegaClassIteration (F p) (by let := hF; zdef) x) := by
  have hR : ℒₛₑₜ-relation₃[V] (fun f p x ↦ IsOmegaClassIteration (F p) x f) := by
    let := hF
    unfold IsOmegaClassIteration
    zdef
  apply hR.of_iff
  intro v
  change v 0 = omegaClassIteration (F (v 1)) _ (v 2) ↔
    IsOmegaClassIteration (F (v 1)) (v 2) (v 0)
  constructor
  · intro h
    rw [h]
    exact omegaClassIteration_spec _ _ _
  · intro h
    exact h.unique (omegaClassIteration_spec _ _ _)

end
end FFL.FirstOrder.SetTheory

/-! ### OrderedImageWellOrder -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A least code in one fiber, expressed using only bounds supplied by
the code domain. This predicate is meaningful even on malformed raw data. -/
def IsLeastFiberCode (R D f c y : V) : Prop :=
  c ∈ D ∧ ⟨c, y⟩ₖ ∈ f ∧
    ∀ z ∈ D, ⟨z, y⟩ₖ ∈ f → z = c ∨ ⟨c, z⟩ₖ ∈ R

instance IsLeastFiberCode.definable : ℒₛₑₜ-relation₅[V] (IsLeastFiberCode : V → V → V → V → V →
  Prop) := by
  unfold IsLeastFiberCode
  zdef

/-- Compare distinct outputs by their least codes. No validity guard is
part of the definition: well-order assumptions enter only its theorems. -/
def orderedImageLt (R D f x y : V) : Prop :=
  ∃ c ∈ D, ∃ d ∈ D, IsLeastFiberCode R D f c x ∧
    IsLeastFiberCode R D f d y ∧ ⟨c, d⟩ₖ ∈ R

instance orderedImageLt.definable : ℒₛₑₜ-relation₅[V] (orderedImageLt : V → V → V → V → V →
  Prop) := by
  unfold orderedImageLt
  zdef

/-- A native graph selecting the least point of every nonempty fiber.
Separation constructs the whole graph without any choice axiom. -/
noncomputable def leastFiberCodeGraph (R D f : V) : V :=
  {p ∈ range f ×ˢ D ; IsLeastFiberCode R D f (kpair.π₂ p) (kpair.π₁ p)}

@[simp] theorem kpair_mem_leastFiberCodeGraph {R D f y c : V} :
    ⟨y, c⟩ₖ ∈ leastFiberCodeGraph R D f ↔
      y ∈ range f ∧ IsLeastFiberCode R D f c y := by
  simp only [leastFiberCodeGraph, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2⟩⟩

instance leastFiberCodeGraph.definable : ℒₛₑₜ-function₃[V] (leastFiberCodeGraph : V → V → V →
  V) := by
  have h : ℒₛₑₜ-relation₄[V] (fun S R D f : V ↦ ∀ p, p ∈ S ↔
    p ∈ range f ×ˢ D ∧ IsLeastFiberCode R D f (kpair.π₂ p) (kpair.π₁ p)) := by zdef
  apply h.of_iff
  intro e
  change e 0 = leastFiberCodeGraph (e 1) (e 2) (e 3) ↔ _
  simp only [mem_ext_iff, leastFiberCodeGraph, mem_sep_iff]

/-- Push a raw code order to the outputs, keeping exactly one least code
per output when the code relation is a well-order. -/
noncomputable def orderedImageOrder (R D f : V) : V :=
  {p ∈ range f ×ˢ range f ; orderedImageLt R D f (kpair.π₁ p) (kpair.π₂ p)}

@[simp] theorem kpair_mem_orderedImageOrder {R D f x y : V} :
    ⟨x, y⟩ₖ ∈ orderedImageOrder R D f ↔
      x ∈ range f ∧ y ∈ range f ∧ orderedImageLt R D f x y := by
  simp only [orderedImageOrder, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair,
    and_assoc]

theorem orderedImageOrder_subset_prod (R D f : V) :
    orderedImageOrder R D f ⊆ range f ×ˢ range f := sep_subset

instance orderedImageOrder.definable : ℒₛₑₜ-function₃[V] (orderedImageOrder : V → V → V → V) := by
  have h : ℒₛₑₜ-relation₄[V] (fun S R D f : V ↦ ∀ p, p ∈ S ↔
    p ∈ range f ×ˢ range f ∧ orderedImageLt R D f (kpair.π₁ p) (kpair.π₂ p)) := by zdef
  apply h.of_iff
  intro e
  change e 0 = orderedImageOrder (e 1) (e 2) (e 3) ↔ _
  simp only [mem_ext_iff, orderedImageOrder, mem_sep_iff]

theorem IsLeastFiberCode.unique {R D f c d y : V} (hR : IsStrictLinearOrderOn R D)
    (hc : IsLeastFiberCode R D f c y) (hd : IsLeastFiberCode R D f d y) : c = d := by
  rcases hc.2.2 d hd.1 hd.2.1 with he | hcd
  · exact he.symm
  rcases hd.2.2 c hc.1 hc.2.1 with he | hdc
  · exact he
  · exact (hR.asymm hc.1 hd.1 hcd hdc).elim

theorem IsWellOrderOn.existsUnique_leastFiberCode {R D f Y y : V}
    (hR : IsWellOrderOn R D) (hf : f ∈ Y ^ D) (hy : y ∈ range f) :
    ∃! c : V, IsLeastFiberCode R D f c y := by
  let A : V := {c ∈ D ; ⟨c, y⟩ₖ ∈ f}
  have hA : IsNonempty A := by
    obtain ⟨c, hc⟩ := mem_range_iff.mp hy
    exact ⟨c, mem_sep_iff.mpr ⟨(mem_of_mem_functions hf hc).1, hc⟩⟩
  obtain ⟨c, hc⟩ := hR.2 A sep_subset hA
  have hCode : IsLeastFiberCode R D f c y :=
    ⟨(mem_sep_iff.mp hc.1).1, (mem_sep_iff.mp hc.1).2,
      fun z hz hzy ↦ hc.2 z (mem_sep_iff.mpr ⟨hz, hzy⟩)⟩
  exact ⟨c, hCode, fun d hd ↦ hd.unique hR.1 hCode⟩

/-- The selector graph is an actual native function on the entire range. -/
theorem IsWellOrderOn.leastFiberCodeGraph_mem_function {R D f Y : V}
    (hR : IsWellOrderOn R D) (hf : f ∈ Y ^ D) :
    leastFiberCodeGraph R D f ∈ D ^ range f := by
  apply mem_function.intro sep_subset
  intro y hy
  obtain ⟨c, hc, hu⟩ := hR.existsUnique_leastFiberCode hf hy
  refine ⟨c, kpair_mem_leastFiberCodeGraph.mpr ⟨hy, hc⟩, ?_⟩
  intro d hd
  exact hu d (kpair_mem_leastFiberCodeGraph.mp hd).2

/-- Different outputs have different selected codes because f is functional. -/
theorem leastFiberCodeGraph_injective {R D f Y : V} (hf : f ∈ Y ^ D) :
    Injective (leastFiberCodeGraph R D f) := by
  let := IsFunction.of_mem hf
  intro x y c hxc hyc
  exact IsFunction.unique (kpair_mem_leastFiberCodeGraph.mp hxc).2.2.1
    (kpair_mem_leastFiberCodeGraph.mp hyc).2.2.1

theorem IsWellOrderOn.leastFiberCodeGraph_value {R D f Y y : V}
    (hR : IsWellOrderOn R D) (hf : f ∈ Y ^ D) (hy : y ∈ range f) :
    IsLeastFiberCode R D f ((leastFiberCodeGraph R D f) ‘ y) y := by
  have hs := hR.leastFiberCodeGraph_mem_function hf
  obtain ⟨c, _hc, hc⟩ := exists_of_mem_function hs y hy
  rw [value_eq_of_kpair_mem hs hc]
  exact (kpair_mem_leastFiberCodeGraph.mp hc).2

theorem IsWellOrderOn.leastFiberCodeGraph_rightInverse {R D f Y y : V}
    (hR : IsWellOrderOn R D) (hf : f ∈ Y ^ D) (hy : y ∈ range f) :
    f ‘ ((leastFiberCodeGraph R D f) ‘ y) = y :=
  value_eq_of_kpair_mem hf (hR.leastFiberCodeGraph_value hf hy).2.1

/-- Explicit least-code comparison can equivalently use the values of
the native selector graph; neither formulation uses external choices. -/
theorem IsWellOrderOn.orderedImageLt_iff_values {R D f Y x y : V}
    (hR : IsWellOrderOn R D) (hf : f ∈ Y ^ D)
    (hx : x ∈ range f) (hy : y ∈ range f) :
    orderedImageLt R D f x y ↔
      ⟨(leastFiberCodeGraph R D f) ‘ x, (leastFiberCodeGraph R D f) ‘ y⟩ₖ ∈ R := by
  have hcx := hR.leastFiberCodeGraph_value hf hx
  have hcy := hR.leastFiberCodeGraph_value hf hy
  constructor
  · rintro ⟨c, _hc, d, _hd, hc, hd, hcd⟩
    have hec := hc.unique hR.1 hcx
    have hed := hd.unique hR.1 hcy
    exact hec ▸ hed ▸ hcd
  · intro h
    exact ⟨_, hcx.1, _, hcy.1, hcx, hcy, h⟩

/-- A well-ordered code domain induces a well-order of its image, even
when many codes have the same output. This requires no choice axiom. -/
theorem IsWellOrderOn.orderedImageOrder {R D f Y : V}
    (hR : IsWellOrderOn R D) (hf : f ∈ Y ^ D) :
    IsWellOrderOn (SetTheory.orderedImageOrder R D f) (range f) := by
  let s : V := leastFiberCodeGraph R D f
  have hs : s ∈ D ^ range f := hR.leastFiberCodeGraph_mem_function hf
  have hCode (x : V) (hx : x ∈ range f) : IsLeastFiberCode R D f (s ‘ x) x :=
    hR.leastFiberCodeGraph_value hf hx
  have hInj (x y : V) (hx : x ∈ range f) (hy : y ∈ range f)
      (he : s ‘ x = s ‘ y) : x = y := by
    let := IsFunction.of_mem hf
    exact IsFunction.unique (hCode x hx).2.1 (he.symm ▸ (hCode y hy).2.1)
  have hPair (x y : V) (hx : x ∈ range f) (hy : y ∈ range f) :
      ⟨x, y⟩ₖ ∈ SetTheory.orderedImageOrder R D f ↔ ⟨s ‘ x, s ‘ y⟩ₖ ∈ R := by
    rw [kpair_mem_orderedImageOrder]
    exact ⟨fun h ↦ (hR.orderedImageLt_iff_values hf hx hy).mp h.2.2,
      fun h ↦ ⟨hx, hy, (hR.orderedImageLt_iff_values hf hx hy).mpr h⟩⟩
  refine ⟨⟨orderedImageOrder_subset_prod _ _ _, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx hxx
    exact hR.1.irrefl (hCode x hx).1 ((hPair x x hx hx).mp hxx)
  · intro x hx y hy z hz hxy hyz
    exact (hPair x z hx hz).mpr
      (hR.1.trans (hCode x hx).1 (hCode y hy).1 (hCode z hz).1
        ((hPair x y hx hy).mp hxy) ((hPair y z hy hz).mp hyz))
  · intro x hx y hy
    rcases hR.1.trichotomy (hCode x hx).1 (hCode y hy).1 with hxy | he | hyx
    · exact Or.inl ((hPair x y hx hy).mpr hxy)
    · exact Or.inr (Or.inl (hInj x y hx hy he))
    · exact Or.inr (Or.inr ((hPair y x hy hx).mpr hyx))
  · intro A hA hn
    have hB : (s “ A) ⊆ D := image_subset_of_mem_function hs
    have hBn : IsNonempty (s “ A) := by
      obtain ⟨a, ha⟩ := hn
      obtain ⟨c, _hc, hac⟩ := exists_of_mem_function hs a (hA a ha)
      exact ⟨c, mem_image_iff.mpr ⟨a, ha, hac⟩⟩
    obtain ⟨c, hc, hLeast⟩ := hR.2 _ hB hBn
    obtain ⟨a, ha, hac⟩ := mem_image_iff.mp hc
    have hsc : s ‘ a = c := value_eq_of_kpair_mem hs hac
    refine ⟨a, ha, ?_⟩
    intro b hb
    obtain ⟨d, _hd, hbd⟩ := exists_of_mem_function hs b (hA b hb)
    have hsd : s ‘ b = d := value_eq_of_kpair_mem hs hbd
    rcases hLeast d (mem_image_iff.mpr ⟨b, hb, hbd⟩) with he | hcd
    · exact Or.inl (hInj b a (hA b hb) (hA a ha) (hsd.trans (he.trans hsc.symm)))
    · exact Or.inr ((hPair a b (hA a ha) (hA b hb)).mpr (by
        rw [hsc, hsd]
        exact hcd))

end
end FFL.FirstOrder.SetTheory

/-! ### WellOrderDisjointSum -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem empty_isWellOrderOn : IsWellOrderOn (∅ : V) ∅ := by
  refine ⟨⟨empty_subset _, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact (not_mem_empty hx).elim
  · intro x hx
    exact (not_mem_empty hx).elim
  · intro x hx
    exact (not_mem_empty hx).elim
  · intro A hA hn
    obtain ⟨x, hx⟩ := hn
    exact (not_mem_empty (hA x hx)).elim

theorem singleton_isWellOrderOn (a : V) : IsWellOrderOn (∅ : V) {a} := by
  refine ⟨⟨empty_subset _, ?_, ?_, ?_⟩, ?_⟩
  · intro x _hx
    exact not_mem_empty
  · intro x _hx y _hy z _hz hxy
    exact (not_mem_empty hxy).elim
  · intro x hx y hy
    exact Or.inr (Or.inl ((mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm))
  · intro A hA hn
    obtain ⟨x, hx⟩ := hn
    refine ⟨x, hx, ?_⟩
    intro y hy
    exact Or.inl ((mem_singleton_iff.mp (hA y hy)).trans (mem_singleton_iff.mp (hA x hx)).symm)

private theorem disjointSum_not_both {X Y x : V} (hDisj : X ∩ Y = ∅)
    (hx : x ∈ X) (hy : x ∈ Y) : False :=
  not_mem_empty (hDisj ▸ mem_inter_iff.mpr ⟨hx, hy⟩)

/-- Comparisons inside the old carrier are unchanged. The new component
relation may be arbitrary; only disjointness is relevant to this identity. -/
theorem orderedUnionRel_left_iff {R X S Y x y : V} (hDisj : X ∩ Y = ∅)
    (hx : x ∈ X) (hy : y ∈ X) :
    ⟨x, y⟩ₖ ∈ orderedUnionRel R X S Y ↔ ⟨x, y⟩ₖ ∈ R := by
  constructor
  · intro h
    rcases kpair_mem_orderedUnionRel_iff.mp h with h | h | h
    · exact h.2.2
    · exact (disjointSum_not_both hDisj hy h.2).elim
    · exact (disjointSum_not_both hDisj hx h.1).elim
  · intro h
    exact kpair_mem_orderedUnionRel_iff.mpr (Or.inl ⟨hx, hy, h⟩)

theorem orderedUnionRel_right_iff {R X S Y x y : V} (hDisj : X ∩ Y = ∅)
    (hx : x ∈ Y) (hy : y ∈ Y) :
    ⟨x, y⟩ₖ ∈ orderedUnionRel R X S Y ↔ ⟨x, y⟩ₖ ∈ S := by
  constructor
  · intro h
    rcases kpair_mem_orderedUnionRel_iff.mp h with h | h | h
    · exact (disjointSum_not_both hDisj h.1 hx).elim
    · exact (disjointSum_not_both hDisj h.1 hx).elim
    · exact h.2.2
  · intro h
    exact kpair_mem_orderedUnionRel_iff.mpr (Or.inr (Or.inr ⟨hx, hy, h⟩))

/-- Every old point precedes every newly appended point. -/
theorem orderedUnionRel_left_before_right {R X S Y x y : V}
    (hx : x ∈ X) (hy : y ∈ Y) : ⟨x, y⟩ₖ ∈ orderedUnionRel R X S Y :=
  kpair_mem_orderedUnionRel_iff.mpr (Or.inr (Or.inl ⟨hx, hy⟩))

theorem orderedUnionRel_not_right_before_left {R X S Y x y : V}
    (hDisj : X ∩ Y = ∅) (hx : x ∈ X) (hy : y ∈ Y) :
    ⟨y, x⟩ₖ ∉ orderedUnionRel R X S Y := by
  intro h
  rcases kpair_mem_orderedUnionRel_iff.mp h with h | h | h
  · exact disjointSum_not_both hDisj h.1 hy
  · exact disjointSum_not_both hDisj h.1 hy
  · exact disjointSum_not_both hDisj hx h.2.1

/-- No new point appears below an old point. This is the explicit
initial-segment property needed by coherent stage constructions. -/
theorem orderedUnionRel_left_predecessor_iff {R X S Y z x : V}
    (hDisj : X ∩ Y = ∅) (hx : x ∈ X) :
    ⟨z, x⟩ₖ ∈ orderedUnionRel R X S Y ↔ z ∈ X ∧ ⟨z, x⟩ₖ ∈ R := by
  constructor
  · intro h
    rcases kpair_mem_orderedUnionRel_iff.mp h with h | h | h
    · exact ⟨h.1, h.2.2⟩
    · exact (disjointSum_not_both hDisj hx h.2).elim
    · exact (disjointSum_not_both hDisj hx h.2.1).elim
  · rintro ⟨hz, h⟩
    exact (orderedUnionRel_left_iff hDisj hz hx).mpr h

/-- With its natural support bound, the old relation has exactly its
original predecessors even when the candidate predecessor is unrestricted. -/
theorem orderedUnionRel_left_predecessors {R X S Y z x : V}
    (hR : R ⊆ X ×ˢ X) (hDisj : X ∩ Y = ∅) (hx : x ∈ X) :
    ⟨z, x⟩ₖ ∈ orderedUnionRel R X S Y ↔ ⟨z, x⟩ₖ ∈ R := by
  rw [orderedUnionRel_left_predecessor_iff hDisj hx]
  exact ⟨And.right, fun h ↦ ⟨(kpair_mem_iff.mp (hR _ h)).1, h⟩⟩

theorem orderedUnionRel_left_subset {R X S Y : V} (hR : R ⊆ X ×ˢ X) :
    R ⊆ orderedUnionRel R X S Y := by
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (hR p hp)
  exact kpair_mem_orderedUnionRel_iff.mpr (Or.inl ⟨hx, hy, hp⟩)

/-- The relation on the old carrier is literally its old relation. -/
theorem orderedUnionRel_restrict_left {R X S Y : V}
    (hR : R ⊆ X ×ˢ X) (hDisj : X ∩ Y = ∅) :
    orderedUnionRel R X S Y ∩ (X ×ˢ X) = R := by
  apply subset_antisymm
  · intro p hp
    obtain ⟨hOrder, hProd⟩ := mem_inter_iff.mp hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hProd
    exact (orderedUnionRel_left_iff hDisj hx hy).mp hOrder
  · intro p hp
    exact mem_inter_iff.mpr ⟨orderedUnionRel_left_subset hR p hp, hR p hp⟩

theorem orderedUnionRel_restrict_right {R X S Y : V}
    (hS : S ⊆ Y ×ˢ Y) (hDisj : X ∩ Y = ∅) :
    orderedUnionRel R X S Y ∩ (Y ×ˢ Y) = S := by
  apply subset_antisymm
  · intro p hp
    obtain ⟨hOrder, hProd⟩ := mem_inter_iff.mp hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hProd
    exact (orderedUnionRel_right_iff hDisj hx hy).mp hOrder
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (hS p hp)
    exact mem_inter_iff.mpr ⟨(orderedUnionRel_right_iff hDisj hx hy).mpr hp,
      kpair_mem_iff.mpr ⟨hx, hy⟩⟩

end
end FFL.FirstOrder.SetTheory

/-! ### WellOrderEndExtension -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- End extension, including exact agreement on the old carrier. All
clauses are set-bounded; no well-foundedness guard enters this predicate. -/
def IsOrderEndExtension (R X S Y : V) : Prop :=
  X ⊆ Y ∧ R ⊆ S ∧
    (∀ x ∈ X, ∀ y ∈ X, ⟨x, y⟩ₖ ∈ S ↔ ⟨x, y⟩ₖ ∈ R) ∧
    ∀ x ∈ X, ∀ y ∈ Y, ⟨y, x⟩ₖ ∈ S → y ∈ X

instance IsOrderEndExtension.definable :
    ℒₛₑₜ-relation₄[V] IsOrderEndExtension := by
  unfold IsOrderEndExtension
  zdef

theorem IsOrderEndExtension.refl (R X : V) : IsOrderEndExtension R X R X :=
  ⟨subset_refl X, subset_refl R, fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ hy _ ↦ hy⟩

theorem IsOrderEndExtension.trans {R X S Y T Z : V}
    (h : IsOrderEndExtension R X S Y) (k : IsOrderEndExtension S Y T Z) :
    IsOrderEndExtension R X T Z := by
  refine ⟨subset_trans h.1 k.1, subset_trans h.2.1 k.2.1, ?_, ?_⟩
  · intro x hx y hy
    exact (k.2.2.1 x (h.1 x hx) y (h.1 y hy)).trans (h.2.2.1 x hx y hy)
  · intro x hx y hy hyx
    have hyY := k.2.2.2 x (h.1 x hx) y hy hyx
    exact h.2.2.2 x hx y hyY ((k.2.2.1 y hyY x (h.1 x hx)).mp hyx)

/-- Restricting the larger order to an intermediate carrier preserves
the old initial segment. Relation support is explicit, not a validity guard. -/
theorem IsOrderEndExtension.restrict_target {R X S Y Z : V}
    (h : IsOrderEndExtension R X S Y) (hR : R ⊆ X ×ˢ X)
    (hXZ : X ⊆ Z) (hZY : Z ⊆ Y) :
    IsOrderEndExtension R X (S ∩ (Z ×ˢ Z)) Z := by
  refine ⟨hXZ, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (hR p hp)
    exact mem_inter_iff.mpr ⟨h.2.1 _ hp, kpair_mem_iff.mpr ⟨hXZ _ hx, hXZ _ hy⟩⟩
  · intro x hx y hy
    constructor
    · intro hxy
      exact (h.2.2.1 x hx y hy).mp (mem_inter_iff.mp hxy).1
    · intro hxy
      exact mem_inter_iff.mpr ⟨(h.2.2.1 x hx y hy).mpr hxy,
        kpair_mem_iff.mpr ⟨hXZ _ hx, hXZ _ hy⟩⟩
  · intro x hx y hy hyx
    exact h.2.2.2 x hx y (hZY _ hy) (mem_inter_iff.mp hyx).1

/-- A family is represented by pairs (carrier, strict relation). -/
noncomputable def wellOrderFamilyCarrier (F : V) : V := ⋃ˢ domain F

noncomputable def wellOrderFamilyRelation (F : V) : V := ⋃ˢ range F

instance wellOrderFamilyCarrier.definable : ℒₛₑₜ-function₁[V] wellOrderFamilyCarrier := by
  unfold wellOrderFamilyCarrier
  zdef

instance wellOrderFamilyRelation.definable : ℒₛₑₜ-function₁[V] wellOrderFamilyRelation := by
  unfold wellOrderFamilyRelation
  zdef

theorem mem_wellOrderFamilyCarrier {F x : V} :
    x ∈ wellOrderFamilyCarrier F ↔ ∃ X R, ⟨X, R⟩ₖ ∈ F ∧ x ∈ X := by
  rw [wellOrderFamilyCarrier, mem_sUnion_iff]
  constructor
  · rintro ⟨X, hX, hx⟩
    obtain ⟨R, hR⟩ := mem_domain_iff.mp hX
    exact ⟨X, R, hR, hx⟩
  · rintro ⟨X, R, hR, hx⟩
    exact ⟨X, mem_domain_iff.mpr ⟨R, hR⟩, hx⟩

theorem mem_wellOrderFamilyRelation {F p : V} :
    p ∈ wellOrderFamilyRelation F ↔ ∃ X R, ⟨X, R⟩ₖ ∈ F ∧ p ∈ R := by
  rw [wellOrderFamilyRelation, mem_sUnion_iff]
  constructor
  · rintro ⟨R, hR, hp⟩
    obtain ⟨X, hX⟩ := mem_range_iff.mp hR
    exact ⟨X, R, hX, hp⟩
  · rintro ⟨X, R, hR, hp⟩
    exact ⟨R, mem_range_iff.mpr ⟨X, hR⟩, hp⟩

/-- A directed union of end-extending native wellorders is a wellorder.
Only finite witness selections from the directedness assertion are used. -/
theorem wellOrderFamily_isWellOrderOn {F : V}
    (hWO : ∀ X R : V, ⟨X, R⟩ₖ ∈ F → IsWellOrderOn R X)
    (hDir : ∀ X R : V, ⟨X, R⟩ₖ ∈ F →
      ∀ Y S : V, ⟨Y, S⟩ₖ ∈ F →
        ∃ Z T : V, ⟨Z, T⟩ₖ ∈ F ∧
          IsOrderEndExtension R X T Z ∧ IsOrderEndExtension S Y T Z) :
    IsWellOrderOn (wellOrderFamilyRelation F) (wellOrderFamilyCarrier F) := by
  have hCarrier {X R x : V} (hXR : ⟨X, R⟩ₖ ∈ F) (hx : x ∈ X) :
      x ∈ wellOrderFamilyCarrier F := mem_wellOrderFamilyCarrier.mpr ⟨X, R, hXR, hx⟩
  have hRel {X R p : V} (hXR : ⟨X, R⟩ₖ ∈ F) (hp : p ∈ R) :
      p ∈ wellOrderFamilyRelation F := mem_wellOrderFamilyRelation.mpr ⟨X, R, hXR, hp⟩
  have hLin : IsStrictLinearOrderOn (wellOrderFamilyRelation F) (wellOrderFamilyCarrier F) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨X, R, hXR, hpR⟩ := mem_wellOrderFamilyRelation.mp hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp ((hWO X R hXR).1.1 p hpR)
      exact kpair_mem_iff.mpr ⟨hCarrier hXR hx, hCarrier hXR hy⟩
    · intro x _hx hxx
      obtain ⟨X, R, hXR, hxxR⟩ := mem_wellOrderFamilyRelation.mp hxx
      have hxX := (kpair_mem_iff.mp ((hWO X R hXR).1.1 _ hxxR)).1
      exact (hWO X R hXR).1.irrefl hxX hxxR
    · intro x _hx y _hy z _hz hxy hyz
      obtain ⟨X, R, hXR, hxyR⟩ := mem_wellOrderFamilyRelation.mp hxy
      obtain ⟨Y, S, hYS, hyzS⟩ := mem_wellOrderFamilyRelation.mp hyz
      obtain ⟨Z, T, hZT, hRT, hST⟩ := hDir X R hXR Y S hYS
      have hxyT := hRT.2.1 _ hxyR
      have hyzT := hST.2.1 _ hyzS
      have hxyZ := kpair_mem_iff.mp ((hWO Z T hZT).1.1 _ hxyT)
      have hyzZ := kpair_mem_iff.mp ((hWO Z T hZT).1.1 _ hyzT)
      exact hRel hZT ((hWO Z T hZT).1.trans hxyZ.1 hxyZ.2 hyzZ.2 hxyT hyzT)
    · intro x hx y hy
      obtain ⟨X, R, hXR, hxX⟩ := mem_wellOrderFamilyCarrier.mp hx
      obtain ⟨Y, S, hYS, hyY⟩ := mem_wellOrderFamilyCarrier.mp hy
      obtain ⟨Z, T, hZT, hRT, hST⟩ := hDir X R hXR Y S hYS
      rcases (hWO Z T hZT).1.trichotomy (hRT.1 _ hxX) (hST.1 _ hyY) with h | h | h
      · exact Or.inl (hRel hZT h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (hRel hZT h))
  refine ⟨hLin, ?_⟩
  intro A hA hAne
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨X, R, hXR, haX⟩ := mem_wellOrderFamilyCarrier.mp (hA a ha)
  have hInter : IsNonempty (A ∩ X) := ⟨a, mem_inter_iff.mpr ⟨ha, haX⟩⟩
  obtain ⟨m, hm, hmLeast⟩ := (hWO X R hXR).2 (A ∩ X)
    (fun _ h ↦ (mem_inter_iff.mp h).2) hInter
  have hmA := (mem_inter_iff.mp hm).1
  have hmX := (mem_inter_iff.mp hm).2
  refine ⟨m, hmA, ?_⟩
  intro y hyA
  by_cases hyX : y ∈ X
  · rcases hmLeast y (mem_inter_iff.mpr ⟨hyA, hyX⟩) with h | h
    · exact Or.inl h
    · exact Or.inr (hRel hXR h)
  · obtain ⟨Y, S, hYS, hyY⟩ := mem_wellOrderFamilyCarrier.mp (hA y hyA)
    obtain ⟨Z, T, hZT, hRT, hST⟩ := hDir X R hXR Y S hYS
    have hmZ := hRT.1 _ hmX
    have hyZ := hST.1 _ hyY
    rcases (hWO Z T hZT).1.trichotomy hmZ hyZ with h | h | h
    · exact Or.inr (hRel hZT h)
    · exact False.elim (hyX (h ▸ hmX))
    · exact False.elim (hyX (hRT.2.2.2 m hmX y hyZ h))

/-- Every member remains an initial segment of the directed union. -/
theorem wellOrderFamily_endExtension {F X R : V}
    (hWO : ∀ X R : V, ⟨X, R⟩ₖ ∈ F → IsWellOrderOn R X)
    (hDir : ∀ X R : V, ⟨X, R⟩ₖ ∈ F →
      ∀ Y S : V, ⟨Y, S⟩ₖ ∈ F →
        ∃ Z T : V, ⟨Z, T⟩ₖ ∈ F ∧
          IsOrderEndExtension R X T Z ∧ IsOrderEndExtension S Y T Z)
    (hXR : ⟨X, R⟩ₖ ∈ F) :
    IsOrderEndExtension R X (wellOrderFamilyRelation F) (wellOrderFamilyCarrier F) := by
  refine ⟨fun x hx ↦ mem_wellOrderFamilyCarrier.mpr ⟨X, R, hXR, hx⟩,
    fun p hp ↦ mem_wellOrderFamilyRelation.mpr ⟨X, R, hXR, hp⟩, ?_, ?_⟩
  · intro x hx y hy
    constructor
    · intro h
      obtain ⟨Y, S, hYS, hS⟩ := mem_wellOrderFamilyRelation.mp h
      obtain ⟨Z, T, _hZT, hRT, hST⟩ := hDir X R hXR Y S hYS
      exact (hRT.2.2.1 x hx y hy).mp (hST.2.1 _ hS)
    · intro h
      exact mem_wellOrderFamilyRelation.mpr ⟨X, R, hXR, h⟩
  · intro x hx y _hy h
    obtain ⟨Y, S, hYS, hS⟩ := mem_wellOrderFamilyRelation.mp h
    have hyY := (kpair_mem_iff.mp ((hWO Y S hYS).1.1 _ hS)).1
    obtain ⟨Z, T, _hZT, hRT, hST⟩ := hDir X R hXR Y S hYS
    exact hRT.2.2.2 x hx y (hST.1 _ hyY) (hST.2.1 _ hS)

end
end FFL.FirstOrder.SetTheory

/-! ### WellOrderRestriction -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Restriction of an ambient well-order to any subset of its carrier.
No choice or replacement is needed. -/
theorem IsWellOrderOn.restrictTo {R X H : V} (hR : IsWellOrderOn R X)
    (hH : H ⊆ X) : IsWellOrderOn (R ∩ (H ×ˢ H)) H := by
  have hp (x y : V) : ⟨x, y⟩ₖ ∈ R ∩ (H ×ˢ H) ↔
      ⟨x, y⟩ₖ ∈ R ∧ x ∈ H ∧ y ∈ H := by simp
  refine ⟨⟨fun _ h ↦ (mem_inter_iff.mp h).2, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx hh
    exact hR.1.irrefl (hH _ hx) ((hp x x).mp hh).1
  · intro x hx y hy z hz hxy hyz
    exact (hp x z).mpr ⟨hR.1.trans (hH _ hx) (hH _ hy) (hH _ hz)
      ((hp x y).mp hxy).1 ((hp y z).mp hyz).1, hx, hz⟩
  · intro x hx y hy
    rcases hR.1.trichotomy (hH _ hx) (hH _ hy) with h | h | h
    · exact Or.inl ((hp x y).mpr ⟨h, hx, hy⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((hp y x).mpr ⟨h, hy, hx⟩))
  · intro A hA hn
    obtain ⟨m, hm⟩ := hR.2 A (subset_trans hA hH) hn
    refine ⟨m, hm.1, fun a ha ↦ ?_⟩
    rcases hm.2 a ha with he | hr
    · exact Or.inl he
    · exact Or.inr ((hp m a).mpr ⟨hr, hA _ hm.1, hA _ ha⟩)

theorem IsWellOrderable.of_subset {X Y : V} (hY : IsWellOrderable Y)
    (hXY : X ⊆ Y) : IsWellOrderable X := by
  obtain ⟨R, hR⟩ := hY
  exact ⟨R ∩ (X ×ˢ X), hR.restrictTo hXY⟩

end
end FFL.FirstOrder.SetTheory

/-! ### OrderedImagePresentationLift -/

namespace FFL.FirstOrder.SetTheory
section

/-- Least valid lifted presentation of one output, with respect to the
original quotient comparison. Distinct presentations may have equal images. -/
def IsLeastLiftedFiberCode {C V : Type*} (P : C → Prop) (F : C → V → Prop)
    (lt : C → C → Prop) (c : C) (y : V) : Prop :=
  P c ∧ F c y ∧ ∀ e, P e → F e y → ¬ lt e c

section
variable {C V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Pullback of the ORIGINAL least-output-fiber condition. No injectivity,
functionhood of f, well-foundedness, or choice principle is assumed. -/
theorem isLeastLiftedFiberCode_iff {R D f : V}
    (P : C → Prop) (F : C → V → Prop) (lt : C → C → Prop) (π : C → V)
    (hR : IsStrictLinearOrderOn R D)
    (hπ : ∀ c, P c → π c ∈ D)
    (hOnto : ∀ d ∈ D, ∃ c, P c ∧ π c = d)
    (hF : ∀ c, P c → ∀ y, F c y ↔ (⟨π c, y⟩ₖ : V) ∈ f)
    (hLt : ∀ c, P c → ∀ d, P d → (lt c d ↔ (⟨π c, π d⟩ₖ : V) ∈ R))
    (c : C) (y : V) :
    IsLeastLiftedFiberCode P F lt c y ↔ P c ∧ IsLeastFiberCode R D f (π c) y := by
  constructor
  · intro h
    refine ⟨h.1, hπ c h.1, (hF c h.1 y).mp h.2.1, ?_⟩
    intro z hz hzy
    obtain ⟨e, he, hπe⟩ := hOnto z hz
    have hFe : F e y := (hF e he y).mpr (by simpa only [hπe] using hzy)
    rcases hR.trichotomy (hπ c h.1) hz with hcz | hEq | hzc
    · exact Or.inr hcz
    · exact Or.inl hEq.symm
    · have hEc : lt e c := (hLt e he c h.1).mpr (by simpa only [hπe] using hzc)
      exact (h.2.2 e he hFe hEc).elim
  · rintro ⟨hc, hLeast⟩
    refine ⟨hc, (hF c hc y).mpr hLeast.2.1, ?_⟩
    intro e he hFe hEc
    have hRow := (hF e he y).mp hFe
    have hEcR := (hLt e he c hc).mp hEc
    rcases hLeast.2.2 (π e) (hπ e he) hRow with hEq | hCE
    · rw [hEq] at hEcR
      exact hR.irrefl (hπ c hc) hEcR
    · exact hR.asymm (hπ e he) (hπ c hc) hEcR hCE

/-- Output comparisons can be witnessed by lifted least codes even when
many presentations denote the same original code. No syntactic tie-break
may be inserted before this original quotient comparison. -/
theorem orderedImageLt_iff_exists_liftedFiberCodes {R D f x y : V}
    (P : C → Prop) (F : C → V → Prop) (lt : C → C → Prop) (π : C → V)
    (hR : IsStrictLinearOrderOn R D)
    (hπ : ∀ c, P c → π c ∈ D)
    (hOnto : ∀ d ∈ D, ∃ c, P c ∧ π c = d)
    (hF : ∀ c, P c → ∀ y, F c y ↔ (⟨π c, y⟩ₖ : V) ∈ f)
    (hLt : ∀ c, P c → ∀ d, P d → (lt c d ↔ (⟨π c, π d⟩ₖ : V) ∈ R)) :
    orderedImageLt R D f x y ↔
      ∃ c d : C, IsLeastLiftedFiberCode P F lt c x ∧
        IsLeastLiftedFiberCode P F lt d y ∧ lt c d := by
  constructor
  · rintro ⟨a, ha, b, hb, hAx, hBy, hAB⟩
    obtain ⟨c, hc, hπc⟩ := hOnto a ha
    obtain ⟨d, hd, hπd⟩ := hOnto b hb
    have hC : IsLeastFiberCode R D f (π c) x := by
      rw [hπc]
      exact hAx
    have hD : IsLeastFiberCode R D f (π d) y := by
      rw [hπd]
      exact hBy
    refine ⟨c, d,
      (isLeastLiftedFiberCode_iff P F lt π hR hπ hOnto hF hLt c x).mpr ⟨hc, hC⟩,
      (isLeastLiftedFiberCode_iff P F lt π hR hπ hOnto hF hLt d y).mpr ⟨hd, hD⟩, ?_⟩
    exact (hLt c hc d hd).mpr (by simpa only [hπc, hπd] using hAB)
  · rintro ⟨c, d, hC, hD, hCD⟩
    obtain ⟨hc, hcLeast⟩ :=
      (isLeastLiftedFiberCode_iff P F lt π hR hπ hOnto hF hLt c x).mp hC
    obtain ⟨hd, hdLeast⟩ :=
      (isLeastLiftedFiberCode_iff P F lt π hR hπ hOnto hF hLt d y).mp hD
    exact ⟨π c, hπ c hc, π d, hπ d hd, hcLeast, hdLeast, (hLt c hc d hd).mp hCD⟩

end
end
end FFL.FirstOrder.SetTheory

/-! ### OrderedImageRestriction -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every original code has a no-later representative in the retained
subset with exactly the same output. This is a fiberwise condition,
not merely equality of the two ranges. -/
def IsFiberDominatingSubset (R D f E : V) : Prop :=
  E ⊆ D ∧ ∀ c ∈ D, ∀ y, ⟨c, y⟩ₖ ∈ f →
    ∃ u ∈ E, ⟨u, y⟩ₖ ∈ f ∧ (u = c ∨ ⟨u, c⟩ₖ ∈ R)

instance IsFiberDominatingSubset.definable :
    ℒₛₑₜ-relation₄[V] (IsFiberDominatingSubset : V → V → V → V → Prop) := by
  unfold IsFiberDominatingSubset
  zdef

/-- Retaining every least representative is forced by the no-later
replacement condition; no well-foundedness or functional graph is needed. -/
theorem IsLeastFiberCode.mem_of_fiberDominatingSubset {R D f E c y : V}
    (hc : IsLeastFiberCode R D f c y) (hR : IsStrictLinearOrderOn R D)
    (hE : IsFiberDominatingSubset R D f E) : c ∈ E := by
  obtain ⟨u, hu, huy, he | huc⟩ := hE.2 c hc.1 y hc.2.1
  · exact he ▸ hu
  · rcases hc.2.2 u (hE.1 u hu) huy with he | hcu
    · exact he ▸ hu
    · exact (hR.asymm hc.1 (hE.1 u hu) hcu huc).elim

/-- Restrict both the code order and the evaluation graph. Exact least
codes are preserved, not just an isomorphic order on the output range. -/
theorem isLeastFiberCode_restrict_iff_of_fiberDominatingSubset {R D f E c y : V}
    (hR : IsStrictLinearOrderOn R D) (hE : IsFiberDominatingSubset R D f E) :
    IsLeastFiberCode (R ∩ (E ×ˢ E)) E (f ↾ E) c y ↔
      IsLeastFiberCode R D f c y := by
  constructor
  · intro hc
    refine ⟨hE.1 c hc.1, (kpair_mem_restrict_iff.mp hc.2.1).1, ?_⟩
    intro z hz hzy
    obtain ⟨u, hu, huy, huz⟩ := hE.2 z hz y hzy
    rcases hc.2.2 u hu (kpair_mem_restrict_iff.mpr ⟨huy, hu⟩) with he | hcu
    · rcases huz with huz | huz
      · exact Or.inl (huz.symm.trans he)
      · exact Or.inr (he ▸ huz)
    · have hcu' := (mem_inter_iff.mp hcu).1
      rcases huz with rfl | huz
      · exact Or.inr hcu'
      · exact Or.inr (hR.trans (hE.1 c hc.1) (hE.1 u hu) hz hcu' huz)
  · intro hc
    have hcE := hc.mem_of_fiberDominatingSubset hR hE
    refine ⟨hcE, kpair_mem_restrict_iff.mpr ⟨hc.2.1, hcE⟩, ?_⟩
    intro z hz hzy
    rcases hc.2.2 z (hE.1 z hz) (kpair_mem_restrict_iff.mp hzy).1 with he | hcz
    · exact Or.inl he
    · exact Or.inr (mem_inter_iff.mpr ⟨hcz, kpair_mem_iff.mpr ⟨hcE, hz⟩⟩)

/-- Fiberwise replacement also preserves every comparison of outputs. -/
theorem orderedImageLt_restrict_iff_of_fiberDominatingSubset {R D f E x y : V}
    (hR : IsStrictLinearOrderOn R D) (hE : IsFiberDominatingSubset R D f E) :
    orderedImageLt (R ∩ (E ×ˢ E)) E (f ↾ E) x y ↔ orderedImageLt R D f x y := by
  constructor
  · rintro ⟨c, hc, d, hd, hcx, hdy, hcd⟩
    exact ⟨c, hE.1 c hc, d, hE.1 d hd,
      (isLeastFiberCode_restrict_iff_of_fiberDominatingSubset hR hE).mp hcx,
      (isLeastFiberCode_restrict_iff_of_fiberDominatingSubset hR hE).mp hdy,
      (mem_inter_iff.mp hcd).1⟩
  · rintro ⟨c, _hc, d, _hd, hcx, hdy, hcd⟩
    have hc := hcx.mem_of_fiberDominatingSubset hR hE
    have hd := hdy.mem_of_fiberDominatingSubset hR hE
    exact ⟨c, hc, d, hd,
      (isLeastFiberCode_restrict_iff_of_fiberDominatingSubset hR hE).mpr hcx,
      (isLeastFiberCode_restrict_iff_of_fiberDominatingSubset hR hE).mpr hdy,
      mem_inter_iff.mpr ⟨hcd, kpair_mem_iff.mpr ⟨hc, hd⟩⟩⟩

/-- Only the domain support of the raw graph is needed for range equality.
The graph need not be a function. -/
theorem IsFiberDominatingSubset.range_restrict {R D f E : V}
    (hE : IsFiberDominatingSubset R D f E) (hf : domain f ⊆ D) :
    range (f ↾ E) = range f := by
  ext y
  constructor
  · intro hy
    obtain ⟨c, hcy⟩ := mem_range_iff.mp hy
    exact mem_range_of_kpair_mem (kpair_mem_restrict_iff.mp hcy).1
  · intro hy
    obtain ⟨c, hcy⟩ := mem_range_iff.mp hy
    obtain ⟨u, hu, huy, _⟩ := hE.2 c (hf c (mem_domain_of_kpair_mem hcy)) y hcy
    exact mem_range_of_kpair_mem (kpair_mem_restrict_iff.mpr ⟨huy, hu⟩)

/-- The entire native least-code selector is literally unchanged. -/
theorem leastFiberCodeGraph_restrict_of_fiberDominatingSubset {R D f E : V}
    (hR : IsStrictLinearOrderOn R D) (hE : IsFiberDominatingSubset R D f E)
    (hf : domain f ⊆ D) :
    leastFiberCodeGraph (R ∩ (E ×ˢ E)) E (f ↾ E) = leastFiberCodeGraph R D f := by
  ext p
  constructor
  · intro hp
    have hp' := (mem_sep_iff.mp hp).1
    obtain ⟨y, hy, c, hc, rfl⟩ := mem_prod_iff.mp hp'
    apply kpair_mem_leastFiberCodeGraph.mpr
    have h := kpair_mem_leastFiberCodeGraph.mp hp
    exact ⟨hE.range_restrict hf ▸ h.1,
      (isLeastFiberCode_restrict_iff_of_fiberDominatingSubset hR hE).mp h.2⟩
  · intro hp
    have hp' := (mem_sep_iff.mp hp).1
    obtain ⟨y, hy, c, hc, rfl⟩ := mem_prod_iff.mp hp'
    apply kpair_mem_leastFiberCodeGraph.mpr
    have h := kpair_mem_leastFiberCodeGraph.mp hp
    exact ⟨(hE.range_restrict hf).symm ▸ h.1,
      (isLeastFiberCode_restrict_iff_of_fiberDominatingSubset hR hE).mpr h.2⟩

/-- The ordered image is literally equal after fiberwise no-later
restriction, including when different retained codes have equal outputs. -/
theorem orderedImageOrder_restrict_of_fiberDominatingSubset {R D f E : V}
    (hR : IsStrictLinearOrderOn R D) (hE : IsFiberDominatingSubset R D f E)
    (hf : domain f ⊆ D) :
    orderedImageOrder (R ∩ (E ×ˢ E)) E (f ↾ E) = orderedImageOrder R D f := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (orderedImageOrder_subset_prod _ _ _ p hp)
    rw [kpair_mem_orderedImageOrder] at hp ⊢
    exact ⟨hE.range_restrict hf ▸ hp.1, hE.range_restrict hf ▸ hp.2.1,
      (orderedImageLt_restrict_iff_of_fiberDominatingSubset hR hE).mp hp.2.2⟩
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (orderedImageOrder_subset_prod _ _ _ p hp)
    rw [kpair_mem_orderedImageOrder] at hp ⊢
    exact ⟨(hE.range_restrict hf).symm ▸ hp.1, (hE.range_restrict hf).symm ▸ hp.2.1,
      (orderedImageLt_restrict_iff_of_fiberDominatingSubset hR hE).mpr hp.2.2⟩

end
end FFL.FirstOrder.SetTheory
