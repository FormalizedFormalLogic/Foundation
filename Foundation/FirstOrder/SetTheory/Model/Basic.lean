module

public import Foundation.FirstOrder.SetTheory.Basic
public import Foundation.FirstOrder.SetTheory.Cardinal.Arithmetic
public import Foundation.FirstOrder.SetTheory.Cardinal.Choice
public import Foundation.FirstOrder.SetTheory.Cardinal.Hypotheses
public import Foundation.FirstOrder.SetTheory.Club.Basic
public import Foundation.FirstOrder.SetTheory.Filter.Basic
public import Foundation.FirstOrder.SetTheory.Ordinal.Arithmetic
public import Foundation.FirstOrder.SetTheory.Recursion
public import Foundation.FirstOrder.SetTheory.Regularity.Hierarchy
public import Foundation.FirstOrder.SetTheory.Regularity.Mostowski
public import Foundation.FirstOrder.SetTheory.Regularity.Recursion
public import Foundation.FirstOrder.SetTheory.ZF.ZF

/-!
# Set Models, Bounded Absoluteness, and Rank Recursion Foundations

Core infrastructure for internal set models of set theory inside `ZF`:
- Relativized evaluation in internal sets (`Semiformula.relativizeToSet`, `evalInSet`,
  `setModelsSentence`, `setModelsTheory`),
- Membership-bounded (`Δ₀`) formulas, term rewriting, and transitive-class absoluteness
  (`IsMembershipBounded`),
- Finite external set quotation (`quoteInternalFiniteSet`), `IsFinite.dfn`, and the parameter-free
  sentence asserting no strongly inaccessible cardinals (`Axiom.noInaccessible`),
- Small-set closure under inaccessible cardinals, regular cardinal bounding, Scott's pointed
  transitive codes (`pointedTransitiveCodeSet`),
- Native `ω`-iteration (`omegaClassIteration`), cumulative-hierarchy stage closure, and internal
  rank recursion (`rankRecursion`, `IsRankRecursionGraph`) with uniform defining formulas.

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

namespace FFL.FirstOrder

/-! ### Relativized evaluation in internal sets -/

namespace Semiformula

/-- Relativize quantifiers to one extra free variable `none`, renaming original free variables
via `some`. -/
def relativizeToSet {ξ : Type*} : {n : ℕ} →
    Semiformula ℒₛₑₜ ξ n → Semiformula ℒₛₑₜ (Option ξ) n
  | _, ⊤ => ⊤
  | _, ⊥ => ⊥
  | _, .rel r v => .rel r (fun i ↦ Rew.rewriteMap some (v i))
  | _, .nrel r v => .nrel r (fun i ↦ Rew.rewriteMap some (v i))
  | _, φ ⋏ ψ => φ.relativizeToSet ⋏ ψ.relativizeToSet
  | _, φ ⋎ ψ => φ.relativizeToSet ⋎ ψ.relativizeToSet
  | _, ∀¹ φ => ∀¹[.rel Language.Mem.mem ![#0, &none]] φ.relativizeToSet
  | _, ∃¹ φ => ∃¹[.rel Language.Mem.mem ![#0, &none]] φ.relativizeToSet

end Semiformula

namespace SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

section SetModelSemantics

variable {V : Type*} [SetStructure V]

local instance setElementStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  ⟨fun y x ↦ x.val ∈ y.val⟩

/-- The distinguished extra free variable `none` names the carrier set `A`. -/
def setRelativizedAssignment {ξ : Type*} (A : V) (ε : ξ → V) : Option ξ → V
  | none => A
  | some x => ε x

/-- Evaluation of `φ` with all quantifiers restricted to the internal set `A`. -/
def evalInSet {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ n) : Prop :=
  Semiformula.Eval e (setRelativizedAssignment A ε) φ.relativizeToSet

private theorem eval_setCarrierGuard {ξ : Type*} {n : ℕ}
    (A x : V) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (x :> e) (setRelativizedAssignment A ε)
      (.rel (Language.Mem.mem : (ℒₛₑₜ).Rel 2) ![#0, &none]) ↔ x ∈ A := Iff.rfl

private theorem setTerm_val_renamed {ξ : Type*} {n : ℕ} {A : V}
    (t : Semiterm ℒₛₑₜ ξ n) (e : Fin n → {x : V // x ∈ A})
    (ε : ξ → {x : V // x ∈ A}) :
    Semiterm.val (Subtype.val ∘ e) (setRelativizedAssignment A (Subtype.val ∘ ε))
      (Rew.rewriteMap some t) = (Semiterm.val e ε t).val := by
  cases t with
  | bvar i => rfl
  | fvar i => rfl
  | func f _ => exact Empty.elim f

private theorem setRel_val_subtype {ξ : Type*} {n k : ℕ} {A : V}
    (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → {x : V // x ∈ A}) (ε : ξ → {x : V // x ∈ A}) :
    (standardStructure {x : V // x ∈ A}).rel r (fun i ↦ Semiterm.val e ε (v i)) ↔
      (standardStructure V).rel r (fun i ↦ Semiterm.val (Subtype.val ∘ e)
        (setRelativizedAssignment A (Subtype.val ∘ ε)) (Rew.rewriteMap some (v i))) := by
  cases r with
  | eq =>
    change Semiterm.val e ε (v 0) = Semiterm.val e ε (v 1) ↔
      Semiterm.val (Subtype.val ∘ e) (setRelativizedAssignment A (Subtype.val ∘ ε))
        (Rew.rewriteMap some (v 0)) =
      Semiterm.val (Subtype.val ∘ e) (setRelativizedAssignment A (Subtype.val ∘ ε))
        (Rew.rewriteMap some (v 1))
    rw [setTerm_val_renamed (v 0) e ε, setTerm_val_renamed (v 1) e ε]
    exact Subtype.val_injective.eq_iff.symm
  | mem =>
    change (Semiterm.val e ε (v 0)).val ∈ (Semiterm.val e ε (v 1)).val ↔
      Semiterm.val (Subtype.val ∘ e) (setRelativizedAssignment A (Subtype.val ∘ ε))
        (Rew.rewriteMap some (v 0)) ∈
      Semiterm.val (Subtype.val ∘ e) (setRelativizedAssignment A (Subtype.val ∘ ε))
        (Rew.rewriteMap some (v 1))
    rw [setTerm_val_renamed (v 0) e ε, setTerm_val_renamed (v 1) e ε]

/-- Relativized ambient evaluation agrees with evaluation in the induced-membership subtype. -/
theorem evalInSet_iff_subtype {ξ : Type*} {n : ℕ} (A : V)
    (φ : Semiformula ℒₛₑₜ ξ n) (e : Fin n → {x : V // x ∈ A})
    (ε : ξ → {x : V // x ∈ A}) :
    Semiformula.Eval e ε φ ↔
      evalInSet A (Subtype.val ∘ e) (Subtype.val ∘ ε) φ := by
  unfold evalInSet
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v => exact setRel_val_subtype r v e ε
  | nrel r v => exact not_congr (setRel_val_subtype r v e ε)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ e) (ihψ e)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ e) (ihψ e)
  | all φ ih =>
    simp only [Semiformula.relativizeToSet, Semiformula.eval_ball, eval_setCarrierGuard]
    constructor
    · intro h x hx
      have hh := (ih (⟨x, hx⟩ :> e)).mp (h ⟨x, hx⟩)
      simpa only [Matrix.comp_vecCons''] using hh
    · intro h x
      apply (ih (x :> e)).mpr
      simpa only [Matrix.comp_vecCons''] using h x.val x.property
  | exs φ ih =>
    simp only [Semiformula.relativizeToSet, Semiformula.eval_bexs, eval_setCarrierGuard]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.val, x.property,
        by simpa only [Matrix.comp_vecCons''] using (ih (x :> e)).mp hx⟩
    · rintro ⟨x, hx, hφ⟩
      exact ⟨⟨x, hx⟩,
        (ih (⟨x, hx⟩ :> e)).mpr (by simpa only [Matrix.comp_vecCons''] using hφ)⟩

/-- For each fixed external formula and parameter assignment, relativized evaluation is
definable in `V`. -/
theorem evalInSet_definable {ξ : Type*} {n : ℕ} (A : V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    Language.Definable ℒₛₑₜ (fun e : Fin n → V ↦ evalInSet A e ε φ) := by
  refine ⟨Rew.rewriteMap (setRelativizedAssignment A ε) ▹ φ.relativizeToSet, ?_⟩
  intro e
  simpa only [evalInSet, Function.id_def] using
    Semiformula.eval_rewriteMap (s := standardStructure V)
      (f₂ := id) (b := e) (setRelativizedAssignment A ε) φ.relativizeToSet

theorem evalInSet_predicate_definable {ξ : Type*} (A : V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ 1) :
    ℒₛₑₜ-predicate[V] (fun z ↦ evalInSet A ![z] ε φ) := by
  apply (evalInSet_definable A ε φ).of_iff
  intro e
  have he : ![e 0] = e := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  change evalInSet A ![e 0] ε φ ↔ evalInSet A e ε φ
  rw [he]

/-- Sentence satisfaction in the set `A`, expressed by relativized evaluation. -/
def setModelsSentence (A : V) (σ : Sentence ℒₛₑₜ) : Prop :=
  evalInSet A ![] Empty.elim σ

/-- External theory satisfaction in the internal set `A`. -/
def setModelsTheory (A : V) (T : Theory ℒₛₑₜ) : Prop :=
  ∀ σ ∈ T, setModelsSentence A σ

theorem setModelsSentence_iff_subtype (A : V) [Nonempty {x : V // x ∈ A}]
    (σ : Sentence ℒₛₑₜ) :
    setModelsSentence A σ ↔ {x : V // x ∈ A}↓[ℒₛₑₜ] ⊧ σ := by
  simpa only [setModelsSentence, models_iff, Semiformula.Realize,
    Matrix.empty_eq, Empty.eq_elim] using
    (evalInSet_iff_subtype A σ ![] Empty.elim).symm

theorem setModelsTheory_iff_subtype (A : V) [Nonempty {x : V // x ∈ A}]
    (T : Theory ℒₛₑₜ) :
    setModelsTheory A T ↔ {x : V // x ∈ A}↓[ℒₛₑₜ] ⊧* T := by
  rw [models_theory_iff]
  exact ⟨fun h _ hσ ↦ (setModelsSentence_iff_subtype A _).mp (h _ hσ),
    fun h σ hσ ↦ (setModelsSentence_iff_subtype A _).mpr (h σ hσ)⟩

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Separation supplies the truth-defined subset of an internal set for a fixed formula. -/
theorem exists_setFormulaTruthSet {ξ : Type*} (A X : V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ 1) :
    ∃ Y : V, ∀ z : V, z ∈ Y ↔ z ∈ X ∧ evalInSet A ![z] ε φ :=
  separation_exists X (fun z ↦ evalInSet A ![z] ε φ) (evalInSet_predicate_definable A ε φ)

/-- The truth-defined internal subset of `X` for a fixed formula and assignment over `A`. -/
noncomputable def setFormulaTruthSet {ξ : Type*} (A X : V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ 1) : V :=
  sep X (fun z ↦ evalInSet A ![z] ε φ) (evalInSet_predicate_definable A ε φ)

@[simp] theorem mem_setFormulaTruthSet {ξ : Type*} {A X z : V} {ε : ξ → V}
    {φ : Semiformula ℒₛₑₜ ξ 1} :
    z ∈ setFormulaTruthSet A X ε φ ↔ z ∈ X ∧ evalInSet A ![z] ε φ := mem_sep_iff

end SetModelSemantics

/-! ### Membership-bounded (`Δ₀`) formulas and absoluteness -/

section MembershipBounded

/-- Universal membership-bounded quantification. -/
def membershipBall {ξ : Type*} {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) : Semiformula ℒₛₑₜ ξ n :=
  ∀¹ (Semiformula.nrel Language.Set.Rel.mem ![#0, Rew.bShift t] ⋎ φ)

/-- Existential membership-bounded quantification. -/
def membershipBex {ξ : Type*} {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) : Semiformula ℒₛₑₜ ξ n :=
  ∃¹ (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift t] ⋏ φ)

/-- The membership-bounded (`Δ₀`) syntactic fragment of `ℒₛₑₜ`. -/
inductive IsMembershipBounded {ξ : Type*} : {n : ℕ} → Semiformula ℒₛₑₜ ξ n → Prop
  | verum {n : ℕ} : IsMembershipBounded (⊤ : Semiformula ℒₛₑₜ ξ n)
  | falsum {n : ℕ} : IsMembershipBounded (⊥ : Semiformula ℒₛₑₜ ξ n)
  | rel {n k : ℕ} (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n) :
      IsMembershipBounded (.rel r v)
  | nrel {n k : ℕ} (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n) :
      IsMembershipBounded (.nrel r v)
  | and {n : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ n} :
      IsMembershipBounded φ → IsMembershipBounded ψ → IsMembershipBounded (φ ⋏ ψ)
  | or {n : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ n} :
      IsMembershipBounded φ → IsMembershipBounded ψ → IsMembershipBounded (φ ⋎ ψ)
  | ball {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)} :
      IsMembershipBounded φ → IsMembershipBounded (membershipBall t φ)
  | bex {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)} :
      IsMembershipBounded φ → IsMembershipBounded (membershipBex t φ)

variable {ξ ζ : Type*} {n m k : ℕ}

namespace IsMembershipBounded

theorem neg {φ : Semiformula ℒₛₑₜ ξ n} (h : IsMembershipBounded φ) :
    IsMembershipBounded (∼ φ) := by
  induction h with
  | verum => exact .falsum
  | falsum => exact .verum
  | rel r v => exact .nrel r v
  | nrel r v => exact .rel r v
  | and _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | ball t _ ih => exact .bex t ih
  | bex t _ ih => exact .ball t ih

theorem imp {φ ψ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsMembershipBounded φ) (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (φ 🡒 ψ) := .or hφ.neg hψ

theorem iff {φ ψ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsMembershipBounded φ) (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (φ 🡘 ψ) := .and (hφ.imp hψ) (hψ.imp hφ)

end IsMembershipBounded

@[simp] theorem rew_membershipBall
    (σ : Rew ℒₛₑₜ ξ n ζ m) (t : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    σ ▹ membershipBall t φ = membershipBall (σ t) (σ.q ▹ φ) := by
  simp [membershipBall]

@[simp] theorem rew_membershipBex
    (σ : Rew ℒₛₑₜ ξ n ζ m) (t : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    σ ▹ membershipBex t φ = membershipBex (σ t) (σ.q ▹ φ) := by
  simp [membershipBex]

/-- The membership-bounded fragment is closed under arbitrary term rewritings. -/
theorem IsMembershipBounded.rew {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsMembershipBounded φ) (σ : Rew ℒₛₑₜ ξ n ζ m) :
    IsMembershipBounded (σ ▹ φ) := by
  induction hφ generalizing m with
  | verum => exact .verum
  | falsum => exact .falsum
  | rel r v => exact .rel r (σ ∘ v)
  | nrel r v => exact .nrel r (σ ∘ v)
  | and _ _ ihφ ihψ => exact .and (ihφ σ) (ihψ σ)
  | or _ _ ihφ ihψ => exact .or (ihφ σ) (ihψ σ)
  | ball t _ ih =>
    rw [rew_membershipBall]
    exact .ball (σ t) (ih σ.q)
  | bex t _ ih =>
    rw [rew_membershipBex]
    exact .bex (σ t) (ih σ.q)

theorem IsMembershipBounded.subst {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsMembershipBounded φ) (v : Fin n → Semiterm ℒₛₑₜ ξ m) :
    IsMembershipBounded (φ.subst v) :=
  hφ.rew (Rew.subst v)

theorem IsMembershipBounded.bShift {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (Rew.bShift ▹ φ) :=
  hφ.rew Rew.bShift

/-- Closed bounded templates can be applied to arbitrary set-language terms. -/
theorem IsMembershipBounded.apply {φ : Semisentence ℒₛₑₜ k}
    (hφ : IsMembershipBounded φ) (v : Fin k → Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded ((Rew.bind v Empty.elim) ▹ φ) :=
  hφ.rew (Rew.bind v Empty.elim)

variable {V : Type*} [SetStructure V]

@[simp] theorem eval_membershipBall (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    Semiformula.Eval e ε (membershipBall t φ) ↔
      ∀ x ∈ t.val e ε, Semiformula.Eval (x :> e) ε φ := by
  simp only [membershipBall, Semiformula.eval_all, LogicalConnective.HomClass.map_or,
    Semiformula.eval_nrel, LogicalConnective.Prop.or_eq, ← imp_iff_not_or]
  change (∀ x : V, x ∈ (Rew.bShift t).val (x :> e) ε → Semiformula.Eval (x :> e) ε φ) ↔ _
  simp only [Semiterm.val_bShift]

@[simp] theorem eval_membershipBex (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    Semiformula.Eval e ε (membershipBex t φ) ↔
      ∃ x ∈ t.val e ε, Semiformula.Eval (x :> e) ε φ := by
  simp only [membershipBex, Semiformula.eval_ex, LogicalConnective.HomClass.map_and,
    Semiformula.eval_rel, LogicalConnective.Prop.and_eq]
  change (∃ x : V, x ∈ (Rew.bShift t).val (x :> e) ε ∧ Semiformula.Eval (x :> e) ε φ) ↔ _
  simp only [Semiterm.val_bShift]

/-- Terms of `ℒₛₑₜ` commute with inclusion of every induced membership substructure. -/
theorem setTerm_val_subtype {U : Set V} (e : Fin n → U) (ε : ξ → U)
    (t : Semiterm ℒₛₑₜ ξ n) :
    (t.val e ε).val = t.val (fun i ↦ (e i).val) (fun i ↦ (ε i).val) := by
  cases t with
  | bvar i => rfl
  | fvar i => rfl
  | func f _ => exact Empty.elim f

omit [SetStructure V] in
private theorem subtype_cons_values {U : Set V} (e : Fin n → U) (x : U) :
    (fun i ↦ ((x :> e) i).val) = (x.val :> fun i ↦ (e i).val) := by
  funext i
  cases i using Fin.cases <;> rfl

/-- Membership-bounded formulas are absolute for every transitive subclass with inherited
membership. -/
theorem IsMembershipBounded.eval_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsMembershipBounded φ)
    (e : Fin n → U) (ε : ξ → U) :
    Semiformula.Eval e ε φ ↔
      Semiformula.Eval (fun i ↦ (e i).val) (fun i ↦ (ε i).val) φ := by
  induction hφ with
  | verum => simp
  | falsum => simp
  | rel r v =>
    cases r with
    | eq =>
      change (v 0).val e ε = (v 1).val e ε ↔ _
      rw [Subtype.ext_iff, setTerm_val_subtype, setTerm_val_subtype]
      rfl
    | mem =>
      change ((v 0).val e ε).val ∈ ((v 1).val e ε).val ↔ _
      rw [setTerm_val_subtype, setTerm_val_subtype]
      rfl
  | nrel r v =>
    cases r with
    | eq =>
      change ¬ (v 0).val e ε = (v 1).val e ε ↔ _
      rw [Subtype.ext_iff, setTerm_val_subtype, setTerm_val_subtype]
      rfl
    | mem =>
      change ((v 0).val e ε).val ∉ ((v 1).val e ε).val ↔ _
      rw [setTerm_val_subtype, setTerm_val_subtype]
      rfl
  | and _ _ ihφ ihψ => exact and_congr (ihφ e) (ihψ e)
  | or _ _ ihφ ihψ => exact or_congr (ihφ e) (ihψ e)
  | @ball n t φ _ ih =>
    rw [eval_membershipBall, eval_membershipBall]
    constructor
    · intro h x hx
      have hxMem : x ∈ (t.val e ε).val := (setTerm_val_subtype e ε t).symm ▸ hx
      have hxU := hU _ (t.val e ε).property x hxMem
      have hh := (ih ((⟨x, hxU⟩ : U) :> e)).mp (h ⟨x, hxU⟩ hxMem)
      simpa only [subtype_cons_values] using hh
    · intro h x hx
      apply (ih (x :> e)).mpr
      have hxMem : x.val ∈ t.val (fun i ↦ (e i).val) (fun i ↦ (ε i).val) :=
        (setTerm_val_subtype e ε t) ▸ hx
      simpa only [subtype_cons_values] using h x.val hxMem
  | @bex n t φ _ ih =>
    rw [eval_membershipBex, eval_membershipBex]
    constructor
    · rintro ⟨x, hx, hBody⟩
      refine ⟨x.val, (setTerm_val_subtype e ε t) ▸ hx, ?_⟩
      simpa only [subtype_cons_values] using (ih (x :> e)).mp hBody
    · rintro ⟨x, hx, hBody⟩
      have hxMem : x ∈ (t.val e ε).val := (setTerm_val_subtype e ε t).symm ▸ hx
      have hxU := hU _ (t.val e ε).property x hxMem
      refine ⟨⟨x, hxU⟩, hxMem, (ih ((⟨x, hxU⟩ : U) :> e)).mpr ?_⟩
      simpa only [subtype_cons_values] using hBody

section InternalSet

local instance (A : V) : SetStructure {x : V // x ∈ A} := ⟨fun y x ↦ x.val ∈ y.val⟩

/-- Bounded absoluteness for an internal transitive set `A`. -/
theorem IsMembershipBounded.eval_transitive_set_iff (A : V)
    (hA : IsTransitive A) {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsMembershipBounded φ)
    (e : Fin n → {x : V // x ∈ A}) (ε : ξ → {x : V // x ∈ A}) :
    Semiformula.Eval e ε φ ↔
      Semiformula.Eval (fun i ↦ (e i).val) (fun i ↦ (ε i).val) φ :=
  hφ.eval_subtype_iff (U := {x : V | x ∈ A}) (fun a ha b hb ↦ hA.transitive a ha b hb) e ε

end InternalSet

end MembershipBounded

/-! ### Finite set quotation and `IsFinite.dfn` -/

section FiniteSetQuotation

/-- Parameter-free defining formula for internal finiteness (`∃ n ∈ ω, X ≋ n`). -/
def IsFinite.dfn : Semisentence ℒₛₑₜ 1 := f“X.
  ∃ n ∈ !isω, !CardEQ.dfn X n”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance IsFinite.defined : ℒₛₑₜ-predicate[V] IsFinite via IsFinite.dfn :=
  ⟨fun v ↦ by simp [IsFinite.dfn, IsFinite]⟩

private noncomputable def quoteListAsSet {α : Type*} (q : α → V) (s : List α) : V :=
  s.foldr (fun a S ↦ insert (q a) S) ∅

private theorem mem_quoteListAsSet {α : Type*} (q : α → V) (s : List α) (x : V) :
    x ∈ quoteListAsSet q s ↔ ∃ a ∈ s, x = q a := by
  induction s with
  | nil => simp [quoteListAsSet]
  | cons a s ih =>
    change x ∈ insert (q a) (quoteListAsSet q s) ↔ ∃ b ∈ a :: s, x = q b
    simp [ih]

/-- The image of a finite external set as a native finite set. -/
noncomputable def quoteInternalFiniteSet {α : Type*} (q : α → V) (s : Finset α) : V :=
  s.toList.foldr (fun a S ↦ insert (q a) S) ∅

@[simp] theorem mem_quoteInternalFiniteSet {α : Type*} {q : α → V} {s : Finset α} {x : V} :
    x ∈ quoteInternalFiniteSet q s ↔ ∃ a ∈ s, x = q a := by
  classical
  change x ∈ quoteListAsSet q s.toList ↔ _
  simp only [mem_quoteListAsSet, Finset.mem_toList]

@[simp] theorem quoteInternalFiniteSet_empty {α : Type*} (q : α → V) :
    quoteInternalFiniteSet q (∅ : Finset α) = (∅ : V) := by
  ext x
  simp

@[simp] theorem quoteInternalFiniteSet_insert {α : Type*} [DecidableEq α]
    (q : α → V) (a : α) (s : Finset α) :
    quoteInternalFiniteSet q (insert a s) = insert (q a) (quoteInternalFiniteSet q s) := by
  ext x
  simp

theorem quoteInternalFiniteSet_union {α : Type*} [DecidableEq α]
    (q : α → V) (s t : Finset α) :
    quoteInternalFiniteSet q (s ∪ t) = quoteInternalFiniteSet q s ∪ quoteInternalFiniteSet q t := by
  ext x
  simp only [mem_quoteInternalFiniteSet, Finset.mem_union, mem_union_iff,
    or_and_right, exists_or]

private theorem quoteListAsSet_isFinite {α : Type*} (q : α → V) (s : List α) :
    IsFinite (quoteListAsSet q s) := by
  induction s with
  | nil =>
    simpa only [quoteListAsSet, List.foldr_nil, ← zero_def] using IsFinite.of_mem_ω zero_mem_ω
  | cons a s ih =>
    simpa only [quoteListAsSet, List.foldr_cons, insert_def] using
      (IsFinite.singleton (q a)).union ih

theorem quoteInternalFiniteSet_isFinite {α : Type*} (q : α → V) (s : Finset α) :
    IsFinite (quoteInternalFiniteSet q s) :=
  quoteListAsSet_isFinite q s.toList

end FiniteSetQuotation

/-! ### Inaccessible sentence, small-set closure, and regular cardinal bounding -/

section InaccessibleAndRegular

/-- Parameter-free defining formula for strong limit cardinals using power sets. -/
def IsStrongLimitCardinal.dfn : Semisentence ℒₛₑₜ 1 := f“κ.
  !IsCardinal.dfn κ ∧ !isω ⊆ κ ∧
    ∀ μ ∈ κ, !IsCardinal.dfn μ → !CardLT.dfn (!power.dfn μ) κ”

/-- Parameter-free defining formula for strongly inaccessible cardinals. -/
def IsInaccessible.dfn : Semisentence ℒₛₑₜ 1 := f“κ.
  !IsStrongLimitCardinal.dfn κ ∧ !cofinality.dfn κ = κ ∧ κ ≠ !isω”

namespace Axiom

/-- Sentence asserting that no strongly inaccessible cardinal exists. -/
def noInaccessible : Sentence ℒₛₑₜ := “∀ κ, ¬ !IsInaccessible.dfn κ”

end Axiom

def NoInaccessibleCardinals : Theory ℒₛₑₜ := {Axiom.noInaccessible}
abbrev ZermeloFraenkelNoInaccessible : Theory ℒₛₑₜ := 𝗭𝗙 ∪ NoInaccessibleCardinals
abbrev ZermeloFraenkelChoiceNoInaccessible : Theory ℒₛₑₜ := 𝗭𝗙𝗖 ∪ NoInaccessibleCardinals

instance : 𝗭𝗙 ⪯ ZermeloFraenkelNoInaccessible := inferInstance
instance : NoInaccessibleCardinals ⪯ ZermeloFraenkelNoInaccessible := inferInstance
instance : 𝗭𝗙𝗖 ⪯ ZermeloFraenkelChoiceNoInaccessible := inferInstance
instance : NoInaccessibleCardinals ⪯ ZermeloFraenkelChoiceNoInaccessible := inferInstance

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Binary function powers and power sets give the same strong-limit predicate without AC. -/
theorem isStrongLimitCardinal_iff_power {κ : V} :
    IsStrongLimitCardinal κ ↔ IsCardinal κ ∧ (ω : V) ⊆ κ ∧
      ∀ μ ∈ κ, IsCardinal μ → ℘ μ <# κ := by
  simp only [IsStrongLimitCardinal, binary_power_cardLT_iff_power]

instance IsStrongLimitCardinal.defined :
    ℒₛₑₜ-predicate[V] IsStrongLimitCardinal via IsStrongLimitCardinal.dfn :=
  ⟨fun v ↦ by
    simpa [IsStrongLimitCardinal.dfn] using
      (isStrongLimitCardinal_iff_power (κ := v 0)).symm⟩

instance IsInaccessible.defined : ℒₛₑₜ-predicate[V] IsInaccessible via IsInaccessible.dfn :=
  ⟨fun v ↦ by simp [IsInaccessible.dfn, IsInaccessible, IsRegular]⟩

@[simp] theorem models_noInaccessible_iff :
    V↓[ℒₛₑₜ] ⊧ Axiom.noInaccessible ↔ ∀ κ : V, ¬ IsInaccessible κ := by
  simp [models_iff, Axiom.noInaccessible]

@[simp] theorem models_NoInaccessibleCardinals_iff :
    V↓[ℒₛₑₜ] ⊧* NoInaccessibleCardinals ↔ ∀ κ : V, ¬ IsInaccessible κ := by
  simp [NoInaccessibleCardinals]

theorem models_zf_noInaccessible_iff :
    V↓[ℒₛₑₜ] ⊧* ZermeloFraenkelNoInaccessible ↔
      V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 ∧ ∀ κ : V, ¬ IsInaccessible κ := by
  rw [← models_NoInaccessibleCardinals_iff]
  simp only [ZermeloFraenkelNoInaccessible, models_theory_iff, Set.mem_union, or_imp, forall_and]

theorem models_zfc_noInaccessible_iff :
    V↓[ℒₛₑₜ] ⊧* ZermeloFraenkelChoiceNoInaccessible ↔
      V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 ∧ ∀ κ : V, ¬ IsInaccessible κ := by
  rw [← models_NoInaccessibleCardinals_iff]
  simp only [ZermeloFraenkelChoiceNoInaccessible, models_theory_iff, Set.mem_union, or_imp,
    forall_and]

/-- A set injecting strictly below a cardinal has a cardinal representative below it. -/
theorem IsCardinal.card_spec_of_cardLT {κ X : V} (hκ : IsCardinal κ)
    (hX : X <# κ) : IsCardinal (card X) ∧ card X ≋ X ∧ card X ∈ κ := by
  have hs := card_spec (exists_isCardinal_cardEQ_of_cardLE hX.1
    ⟨κ, hκ, CardEQ.refl κ⟩)
  exact ⟨hs.1, hs.2, (cardLT_iff_mem_of_isCardinal hs.1 hκ).mp
    ⟨hs.2.le.trans hX.1, fun h ↦ hX.2 (h.trans hs.2.le)⟩⟩

theorem IsInaccessible.isLimitOrdinal {κ : V} (hκ : IsInaccessible κ) :
    IsLimitOrdinal κ :=
  isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1.1 hκ.1.2.1

theorem IsInaccessible.ordinal_cardLT {κ α : V} (hκ : IsInaccessible κ)
    (hα : α ∈ κ) : α <# κ := by
  have hle := cardLE_of_subset (hκ.1.1.1.transitive _ hα)
  exact ⟨hle, fun h ↦ hκ.1.1.2 α hα ⟨hle, h⟩⟩

theorem IsStrongLimitCardinal.power_cardLT_of_cardLT {κ X : V}
    (hκ : IsStrongLimitCardinal κ) (hX : X <# κ) : ℘ X <# κ := by
  have hs := hκ.1.card_spec_of_cardLT hX
  have hp := hκ.2.2 (card X) hs.2.2 hs.1
  have hi : ℘ X ≤# (2 : V) ^ card X :=
    hs.2.1.ge.power.trans (two_pow_cardEQ_power (card X)).ge
  exact ⟨hi.trans hp.1, fun h ↦ hp.2 (h.trans hi)⟩

theorem IsStrongLimitCardinal.function_cardLT_of_cardLT {κ X Y : V}
    (hκ : IsStrongLimitCardinal κ) (hX : X <# κ) (hY : Y <# κ) : X ^ Y <# κ := by
  have hx := hκ.1.card_spec_of_cardLT hX
  have hy := hκ.1.card_spec_of_cardLT hY
  have hp := hκ.power_cardLT hx.1 hx.2.2 hy.1 hy.2.2
  have hi : X ^ Y ≤# (card X) ^ card Y :=
    (hx.2.1.ge.function_base Y).trans (hy.2.1.symm.function_domain (card X)).le
  exact ⟨hi.trans hp.1, fun h ↦ hp.2 (h.trans hi)⟩

private lemma exists_common_small_cardinal {κ α β : V}
    (hα : IsCardinal α) (hακ : α ∈ κ) (hβ : IsCardinal β) (hβκ : β ∈ κ) :
    ∃ μ ∈ κ, IsCardinal μ ∧ α ⊆ μ ∧ β ⊆ μ := by
  have := hα.1
  have := hβ.1
  rcases IsOrdinal.subset_or_supset α β with hab | hba
  · exact ⟨β, hβκ, hβ, hab, subset_refl _⟩
  · exact ⟨α, hακ, hα, subset_refl _, hba⟩

theorem IsInaccessible.prod_cardLT {κ X Y : V} (hκ : IsInaccessible κ)
    (hX : X <# κ) (hY : Y <# κ) : X ×ˢ Y <# κ := by
  have hx := hκ.1.1.card_spec_of_cardLT hX
  have hy := hκ.1.1.card_spec_of_cardLT hY
  obtain ⟨ν, hνκ, hν, hxν, hyν⟩ :=
    exists_common_small_cardinal hx.1 hx.2.2 hy.1 hy.2.2
  obtain ⟨μ, hμκ, hμ, hνμ, hωμ⟩ :=
    exists_common_small_cardinal hν hνκ isCardinal_ω hκ.omega_mem
  have hi : X ×ˢ Y ≤# μ :=
    ((hx.2.1.ge.trans (cardLE_of_subset (subset_trans hxν hνμ))).prod
      (hy.2.1.ge.trans (cardLE_of_subset (subset_trans hyν hνμ)))).trans
      (prod_cardEQ_self_of_isCardinal_of_ω_subset hμ hωμ).le
  have hs := hκ.ordinal_cardLT hμκ
  exact ⟨hi.trans hs.1, fun h ↦ hs.2 (h.trans hi)⟩

/-- For a limit ordinal, regularity is equivalent to the absence of a short cofinal function. -/
theorem IsLimitOrdinal.isRegular_iff_no_short_cofinalFunction {κ : V}
    (hκ : IsLimitOrdinal κ) :
    IsRegular κ ↔ ∀ β ∈ κ, ∀ f : V, ¬ IsCofinalFunction f β κ := by
  have hHas := hasCofinalFunction_of_isLimitOrdinal hκ
  constructor
  · intro hr β hβ f hf
    have hSub := cofinality_least hHas (hκ.1.of_mem hβ) ⟨f, hf⟩
    rw [hr] at hSub
    exact mem_irrefl β (hSub β hβ)
  · intro hNo
    have := hκ.1
    have := cofinality_isOrdinal hHas
    rcases IsOrdinal.subset_iff.mp (cofinality_subset hκ) with he | hm
    · exact he
    · obtain ⟨f, hf⟩ := cofinality_hasFunction hHas
      exact False.elim (hNo _ hm f hf)

/-- A family indexed by a set smaller than `cf(κ)` has supremum strictly below `κ`. -/
theorem IsLimitOrdinal.sup_range_mem_of_cardLT_cofinality {κ X f : V}
    (hκ : IsLimitOrdinal κ) (hX : X <# cofinality κ) (hf : f ∈ κ ^ X) :
    ⋃ˢ range f ∈ κ := by
  have hHas := hasCofinalFunction_of_isLimitOrdinal hκ
  obtain ⟨β, hβ, e, he⟩ :=
    exists_small_ordinal_enumeration (cofinality_isOrdinal hHas) hX
  have hg : compose e f ∈ κ ^ β := compose_function he.mem_function hf
  have hRange : range (compose e f) = range f := by
    ext y
    simp only [mem_range_iff, kpair_mem_compose_iff]
    constructor
    · rintro ⟨a, x, _, hxy⟩
      exact ⟨x, hxy⟩
    · rintro ⟨x, hxy⟩
      have hxX : x ∈ X := (mem_of_mem_functions hf hxy).1
      obtain ⟨a, hax⟩ := mem_range_iff.mp (he.range_eq.symm ▸ hxX)
      exact ⟨a, x, hax, hxy⟩
  have hNo : ¬ IsCofinal (range (compose e f)) κ := fun hCof ↦ by
    have hβOrd := (cofinality_isOrdinal hHas).of_mem hβ
    have hSub := cofinality_subset_of_mem_function_of_isCofinal hκ hg hCof
    exact mem_irrefl β (hSub β hβ)
  have hSupOrd : IsOrdinal (⋃ˢ range f) :=
    IsOrdinal.sUnion (fun y hy ↦ hκ.1.of_mem (range_subset_of_mem_function hf y hy))
  have hSupSub : ⋃ˢ range f ⊆ κ := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive y (range_subset_of_mem_function hf y hy) x hxy
  have := hκ.1
  have := hSupOrd
  rcases IsOrdinal.subset_iff.mp hSupSub with heq | hmem
  · exact False.elim (hNo ⟨range_subset_of_mem_function hg, by simpa only [hRange] using heq⟩)
  · exact hmem

theorem IsLimitOrdinal.bounded_range_of_cardLT_cofinality {κ X f : V}
    (hκ : IsLimitOrdinal κ) (hX : X <# cofinality κ) (hf : f ∈ κ ^ X) :
    ∃ α ∈ κ, range f ⊆ α := by
  have hSup := hκ.sup_range_mem_of_cardLT_cofinality hX hf
  refine ⟨succ (⋃ˢ range f), hκ.succ_mem hSup, ?_⟩
  intro y hy
  have := hκ.1.of_mem (range_subset_of_mem_function hf y hy)
  have := hκ.1.of_mem hSup
  rcases IsOrdinal.subset_iff.mp (subset_sUnion_of_mem hy) with heq | hmem
  · exact mem_succ_iff.mpr (Or.inl heq)
  · exact mem_succ_iff.mpr (Or.inr hmem)

theorem IsLimitOrdinal.function_mem_smaller_base_of_cardLT_cofinality {κ X f : V}
    (hκ : IsLimitOrdinal κ) (hX : X <# cofinality κ) (hf : f ∈ κ ^ X) :
    ∃ α ∈ κ, f ∈ α ^ X := by
  obtain ⟨α, hα, hBound⟩ := hκ.bounded_range_of_cardLT_cofinality hX hf
  exact ⟨α, hα, mem_function_of_mem_function_of_subset
    (mem_function_range_of_mem_function hf) hBound⟩

theorem IsRegular.sup_range_mem_of_cardLT {κ X f : V}
    (hreg : IsRegular κ) (hκ : IsLimitOrdinal κ)
    (hX : X <# κ) (hf : f ∈ κ ^ X) : ⋃ˢ range f ∈ κ :=
  hκ.sup_range_mem_of_cardLT_cofinality (f := f) (hreg.symm ▸ hX) hf

theorem IsRegular.bounded_range_of_cardLT {κ X f : V}
    (hreg : IsRegular κ) (hκ : IsLimitOrdinal κ)
    (hX : X <# κ) (hf : f ∈ κ ^ X) :
    ∃ α ∈ κ, range f ⊆ α :=
  hκ.bounded_range_of_cardLT_cofinality (f := f) (hreg.symm ▸ hX) hf

theorem IsRegular.function_mem_smaller_base_of_cardLT {κ X f : V}
    (hreg : IsRegular κ) (hκ : IsLimitOrdinal κ)
    (hX : X <# κ) (hf : f ∈ κ ^ X) :
    ∃ α ∈ κ, f ∈ α ^ X :=
  hκ.function_mem_smaller_base_of_cardLT_cofinality (f := f) (hreg.symm ▸ hX) hf

end InaccessibleAndRegular

/-! ### Native `ω`-iteration of a definable class operation -/

section OmegaClassIteration

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private lemma sUnion_succ_of_mem_ω {m : V} (hm : m ∈ (ω : V)) : ⋃ˢ succ m = m := by
  ext x
  simp only [mem_sUnion_iff, mem_succ_iff]
  constructor
  · rintro ⟨y, rfl | hym, hxy⟩
    · exact hxy
    · exact (IsOrdinal.nat hm).transitive y hym x hxy
  · intro hxm
    exact ⟨m, Or.inl rfl, hxm⟩

/-- Native `ω`-iteration of a definable class operation `F` starting at `X`. -/
theorem exists_omega_class_iteration (F : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (X : V) :
    ∃ f : V, IsFunction f ∧ domain f = (ω : V) ∧
      f ‘ (0 : V) = X ∧ ∀ n ∈ (ω : V), f ‘ (succ n) = F (f ‘ n) := by
  classical
  let C : V → Prop := fun n ↦ n ∈ (ω : V)
  have hC : ℒₛₑₜ-predicate[V] C := by unfold C; zdef
  have hWF : IsWellFoundedClassRelation C (fun y x ↦ y ∈ x) :=
    membership_isWellFoundedClassRelation C hC
  let step : V → V → V := fun n h ↦ if n = (0 : V) then X else F (h ‘ (⋃ˢ n))
  have hStep : ℒₛₑₜ-function₂[V] step := by
    let _ : ℒₛₑₜ-function₁[V] F := hF
    have hd : ℒₛₑₜ-relation₃[V] (fun y n h ↦
        (n = (0 : V) ∧ y = X) ∨ (n ≠ (0 : V) ∧ y = F (h ‘ (⋃ˢ n)))) := by zdef
    refine hd.of_iff fun v ↦ ?_
    change v 0 = step (v 1) (v 2) ↔ _
    by_cases h0 : v 1 = (0 : V)
    · simp [step, h0]
    · simp [step, h0]
  let G : V → V := classRecursion C (fun y x ↦ y ∈ x) hC (by zdef) hWF step hStep
  have hG : ℒₛₑₜ-function₁[V] G := classRecursion.definable C _ hC (by zdef) hWF step hStep
  let f : V := classFunctionRestriction G hG (ω : V)
  have hVal : ∀ n ∈ (ω : V), f ‘ n = G n := fun n hn ↦
    value_eq_of_kpair_mem (IsFunction.mem_function f)
      (kpair_mem_classFunctionRestriction.mpr ⟨hn, rfl⟩)
  have hExt : ∀ n ∈ (ω : V),
      relationExtensionSet C (fun y x ↦ y ∈ x) hWF.setLike n = n := by
    intro n hn
    ext y
    simp only [mem_relationExtensionSet, C, hn, true_and]
    exact ⟨fun h ↦ h.2, fun hy ↦ ⟨IsTransitive.ω.transitive n hn y hy, hy⟩⟩
  refine ⟨f, inferInstance, domain_classFunctionRestriction G hG (ω : V), ?_, ?_⟩
  · rw [hVal 0 zero_mem_ω]
    have heq := classRecursion_eq C (fun y x ↦ y ∈ x) hC (by zdef) hWF step hStep
      (x := (0 : V)) zero_mem_ω
    simpa only [G, step, ↓reduceIte] using heq
  · intro n hn
    have hsn : succ n ∈ (ω : V) := ω_succ_closed hn
    rw [hVal (succ n) hsn]
    have heq := classRecursion_eq C (fun y x ↦ y ∈ x) hC (by zdef) hWF step hStep
      (x := succ n) hsn
    have hne : succ n ≠ (0 : V) := by
      rw [zero_def]
      exact IsLimitOrdinal.succ_ne_empty n
    rw [hExt (succ n) hsn] at heq
    have hGeq : G (succ n) = F ((classFunctionRestriction G hG (succ n)) ‘ n) := by
      simpa only [G, step, hne, ↓reduceIte, sUnion_succ_of_mem_ω hn] using heq
    have hLook : (classFunctionRestriction G hG (succ n)) ‘ n = G n :=
      value_eq_of_kpair_mem (IsFunction.mem_function _)
        (kpair_mem_classFunctionRestriction.mpr ⟨mem_succ_self n, rfl⟩)
    rw [hGeq, hLook, hVal n hn]

/-- Graph certificate for native `ω`-iteration of a class operation. -/
def IsOmegaClassIteration (F : V → V) (X f : V) : Prop :=
  IsFunction f ∧ domain f = (ω : V) ∧ f ‘ (0 : V) = X ∧
    ∀ n ∈ (ω : V), f ‘ (succ n) = F (f ‘ n)

theorem IsOmegaClassIteration.unique {F : V → V} {X f g : V}
    (hf : IsOmegaClassIteration F X f) (hg : IsOmegaClassIteration F X g) : f = g := by
  have hValues : ∀ n ∈ (ω : V), f ‘ n = g ‘ n := by
    apply naturalNumber_induction (P := fun n ↦ f ‘ n = g ‘ n) (by zdef)
    · exact hf.2.2.1.trans hg.2.2.1.symm
    · intro n hn ih
      rw [hf.2.2.2 n hn, hg.2.2.2 n hn, ih]
  have := hf.1
  have := hg.1
  have hfRange : f ∈ (range f) ^ (ω : V) := by
    rw [← hf.2.1]
    exact IsFunction.mem_function f
  have hgRange : g ∈ (range g) ^ (ω : V) := by
    rw [← hg.2.1]
    exact IsFunction.mem_function g
  have hfb := mem_function_of_mem_function_of_subset hfRange (subset_union_left (range f) (range g))
  have hgb := mem_function_of_mem_function_of_subset hgRange
    (subset_union_right (range f) (range g))
  apply function_ext hfb hgb
  intro n hn y _hy hny
  apply (IsFunction.value_eq_iff_kpair_mem (hg.2.1.symm ▸ hn)).mp
  exact (hValues n hn).symm.trans (value_eq_of_kpair_mem hfb hny)

theorem existsUnique_omega_class_iteration (F : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (X : V) : ∃! f, IsOmegaClassIteration F X f := by
  obtain ⟨f, hf⟩ := exists_omega_class_iteration F hF X
  exact ⟨f, hf, fun g hg ↦ hg.unique hf⟩

/-- The unique native `ω`-iteration graph of `F` starting from `X`. -/
noncomputable def omegaClassIteration (F : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (X : V) : V :=
  Classical.choose (existsUnique_omega_class_iteration F hF X)

theorem omegaClassIteration_spec (F : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (X : V) :
    IsOmegaClassIteration F X (omegaClassIteration F hF X) :=
  (Classical.choose_spec (existsUnique_omega_class_iteration F hF X)).1

instance omegaClassIteration.definable (F : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) : ℒₛₑₜ-function₁[V] (omegaClassIteration F hF) := by
  have hd : ℒₛₑₜ-relation[V] (fun f X ↦ IsOmegaClassIteration F X f) := by
    let _ := hF
    unfold IsOmegaClassIteration
    zdef
  apply hd.of_iff
  intro v
  change v 0 = omegaClassIteration F hF (v 1) ↔ IsOmegaClassIteration F (v 1) (v 0)
  constructor
  · intro h
    rw [h]
    exact omegaClassIteration_spec F hF (v 1)
  · intro h
    exact h.unique (omegaClassIteration_spec F hF (v 1))

end OmegaClassIteration

/-! ### Scott's pointed transitive codes -/

section PointedTransitiveCodes

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A domain, a binary relation on the ambient bound, and a distinguished point. -/
noncomputable def pointedRelationCodes (lam : V) : V :=
  ℘ lam ×ˢ (℘ (lam ×ˢ lam) ×ˢ lam)

instance pointedRelationCodes.definable : ℒₛₑₜ-function₁[V] pointedRelationCodes := by
  unfold pointedRelationCodes
  zdef

/-- A pointed relation code presents a point of a transitive set. -/
def IsPointedTransitiveCode (c x : V) : Prop :=
  ∃ T f, IsTransitive T ∧
    IsOrderIso (kpair.π₁ (kpair.π₂ c)) (kpair.π₁ c) (memRelOn T) T f ∧
    kpair.π₂ (kpair.π₂ c) ∈ kpair.π₁ c ∧ f ‘ (kpair.π₂ (kpair.π₂ c)) = x

instance IsPointedTransitiveCode.definable : ℒₛₑₜ-relation[V] IsPointedTransitiveCode := by
  unfold IsPointedTransitiveCode
  zdef

/-- The set of all bounded codes of `x`. -/
noncomputable def pointedTransitiveCodeSet (lam x : V) : V :=
  {c ∈ pointedRelationCodes lam ; IsPointedTransitiveCode c x}

instance pointedTransitiveCodeSet.definable : ℒₛₑₜ-function₂[V] pointedTransitiveCodeSet := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Y lam x ↦ ∀ c,
      c ∈ Y ↔ c ∈ pointedRelationCodes lam ∧ IsPointedTransitiveCode c x) := by
    zdef
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, pointedTransitiveCodeSet, mem_sep_iff]
  rfl

@[simp] theorem mem_pointedTransitiveCodeSet {lam x c : V} :
    c ∈ pointedTransitiveCodeSet lam x ↔
      c ∈ pointedRelationCodes lam ∧ IsPointedTransitiveCode c x := mem_sep_iff

theorem pointedTransitiveCodeSet_subset (lam x : V) :
    pointedTransitiveCodeSet lam x ⊆ pointedRelationCodes lam := sep_subset

theorem pointedTransitiveCodeSet_nonempty {lam x T : V}
    (hT : IsTransitive T) (hx : x ∈ T) (hSmall : T ≤# lam) :
    IsNonempty (pointedTransitiveCodeSet lam x) := by
  obtain ⟨e, he, heInj⟩ := hSmall
  let D := range e
  let f := inverse e
  have hD : D ⊆ lam := range_subset_of_mem_function he
  have hf : f ∈ T ^ D := inverse_mem_function he heInj
  have hfInj : Injective f := inverse_injective he
  have hfRange : range f = T := by
    simp only [f, range_inverse, domain_eq_of_mem_function he]
  let R : V := {p ∈ D ×ˢ D ; f ‘ (kpair.π₁ p) ∈ f ‘ (kpair.π₂ p)}
  have hR : R ⊆ lam ×ˢ lam := subset_trans sep_subset
    (prod_subset_prod_of_subset hD hD)
  have hIso : IsOrderIso R D (memRelOn T) T f := by
    refine ⟨hf, hfInj, hfRange, ?_⟩
    intro a ha b hb
    have hfa := range_subset_of_mem_function hf _ (value_mem_range hf ha)
    have hfb := range_subset_of_mem_function hf _ (value_mem_range hf hb)
    simp only [R, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair,
      kpair_mem_memRelOn_iff, ha, hb, hfa, hfb, true_and, and_self]
  have hd : e ‘ x ∈ D := value_mem_range he hx
  have hPoint : f ‘ (e ‘ x) = x := by
    obtain ⟨d, _, hxd⟩ := exists_of_mem_function he x hx
    rw [value_eq_of_kpair_mem he hxd]
    exact value_eq_of_kpair_mem hf (kpair_mem_inverse_iff.mpr hxd)
  let c := ⟨D, ⟨R, e ‘ x⟩ₖ⟩ₖ
  have hc : c ∈ pointedRelationCodes lam :=
    kpair_mem_iff.mpr ⟨mem_power_iff.mpr hD,
      kpair_mem_iff.mpr ⟨mem_power_iff.mpr hR, hD _ hd⟩⟩
  refine ⟨c, mem_pointedTransitiveCodeSet.mpr ⟨hc, ?_⟩⟩
  simp only [IsPointedTransitiveCode, c, kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨T, f, hT, hIso, hd, hPoint⟩

/-- A single pointed code cannot present two different transitive points. -/
theorem IsPointedTransitiveCode.unique {c x y : V}
    (hx : IsPointedTransitiveCode c x) (hy : IsPointedTransitiveCode c y) : x = y := by
  obtain ⟨T, f, hT, hf, hd, hfx⟩ := hx
  obtain ⟨U, g, hU, hg, _, hgy⟩ := hy
  let k := compose (inverse f) g
  have hk : IsOrderIso (memRelOn T) T (memRelOn U) U k :=
    hf.symm.comp hg
  have hMap (z : V) (hz : z ∈ T) : k ‘ z ∈ U :=
    range_subset_of_mem_function hk.mem_function _ (value_mem_range hk.mem_function hz)
  have hOnto : ∀ z : V, z ∈ U → ∃ w : V, w ∈ T ∧ k ‘ w = z := by
    intro z hz
    obtain ⟨w, hwz⟩ := mem_range_iff.mp (hk.range_eq.symm ▸ hz)
    exact ⟨w, (mem_of_mem_functions hk.mem_function hwz).1,
      value_eq_of_kpair_mem hk.mem_function hwz⟩
  have hMem : ∀ a : V, a ∈ T → ∀ b : V, b ∈ T → (a ∈ b ↔ k ‘ a ∈ k ‘ b) := by
    intro a ha b hb
    simpa only [kpair_mem_memRelOn_iff, ha, hb, hMap a ha, hMap b hb,
      true_and] using hk.rel_iff ha hb
  have hId := transitiveClass_map_eq_self
    (fun z : V ↦ z ∈ T) (fun z : V ↦ z ∈ U) (fun z : V ↦ k ‘ z)
    (by zdef) (by zdef)
    (fun a ha b hb ↦ hT.transitive a ha b hb)
    (fun a ha b hb ↦ hU.transitive a ha b hb) hMap hOnto hMem
  obtain ⟨z, hz, hdz⟩ := exists_of_mem_function hf.mem_function _ hd
  have hfVal : f ‘ (kpair.π₂ (kpair.π₂ c)) = z := value_eq_of_kpair_mem hf.mem_function hdz
  have hInv : (inverse f) ‘ z = kpair.π₂ (kpair.π₂ c) :=
    value_eq_of_kpair_mem hf.symm.mem_function (kpair_mem_inverse_iff.mpr hdz)
  have hkVal := hId z hz
  change k ‘ z = z at hkVal
  rw [show k ‘ z = g ‘ ((inverse f) ‘ z) from
    value_compose_eq hf.symm.mem_function hg.mem_function hz, hInv] at hkVal
  exact hfx.symm.trans (hfVal.trans (hkVal.symm.trans hgy))

/-- Scott's all-codes injection: local small transitive presentations inject into a power set. -/
theorem cardLE_power_pointedRelationCodes {X lam : V}
    (hCover : ∀ x ∈ X, ∃ T, IsTransitive T ∧ x ∈ T ∧ T ≤# lam) :
    X ≤# ℘ (pointedRelationCodes lam) := by
  have hF : ℒₛₑₜ-function₁[V] (pointedTransitiveCodeSet lam) := by zdef
  let f := graphOfDefinable X (℘ (pointedRelationCodes lam)) (pointedTransitiveCodeSet lam) hF
  have hf : f ∈ (℘ (pointedRelationCodes lam)) ^ X :=
    graphOfDefinable_mem_function hF
      (fun x _ ↦ mem_power_iff.mpr (pointedTransitiveCodeSet_subset lam x))
  refine ⟨f, hf, ?_⟩
  intro x y S hxS hyS
  obtain ⟨hx, _, hSx⟩ := kpair_mem_graphOfDefinable_iff.mp hxS
  obtain ⟨hy, _, hSy⟩ := kpair_mem_graphOfDefinable_iff.mp hyS
  have hEq : pointedTransitiveCodeSet lam x = pointedTransitiveCodeSet lam y :=
    hSx.symm.trans hSy
  obtain ⟨T, hT, hxT, hSmall⟩ := hCover x hx
  obtain ⟨c, hc⟩ := pointedTransitiveCodeSet_nonempty hT hxT hSmall
  have hc' : c ∈ pointedTransitiveCodeSet lam y := hEq ▸ hc
  exact (mem_pointedTransitiveCodeSet.mp hc).2.unique (mem_pointedTransitiveCodeSet.mp hc').2

end PointedTransitiveCodes

/-! ### Cumulative hierarchy stage closure and function bounds -/

section RankStageClosure

/-- Parameter-free defining formula for ordinal-guarded cumulative hierarchy values. -/
def IsCumulativeHierarchyValue.dfn : Semisentence ℒₛₑₜ 2 := f“y α.
  !IsOrdinal.dfn α ∧ !cumulativeHierarchy.dfn y α”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Ordinal-guarded cumulative hierarchy value relation. -/
def IsCumulativeHierarchyValue (y α : V) : Prop :=
  IsOrdinal α ∧ y = cumulativeHierarchy α

theorem IsCumulativeHierarchyValue.ordinal {y α : V}
    (h : IsCumulativeHierarchyValue y α) : IsOrdinal α := h.1

theorem IsCumulativeHierarchyValue.eq {y α : V}
    (h : IsCumulativeHierarchyValue y α) : y = cumulativeHierarchy α := h.2

instance IsCumulativeHierarchyValue.defined :
    ℒₛₑₜ-relation[V] IsCumulativeHierarchyValue via IsCumulativeHierarchyValue.dfn :=
  ⟨fun v ↦ by simp [IsCumulativeHierarchyValue.dfn, IsCumulativeHierarchyValue]⟩

instance IsCumulativeHierarchyValue.definable :
    ℒₛₑₜ-relation[V] IsCumulativeHierarchyValue :=
  IsCumulativeHierarchyValue.defined.to_definable

theorem existsUnique_isCumulativeHierarchyValue {α : V} (hα : IsOrdinal α) :
    ∃! y, IsCumulativeHierarchyValue y α :=
  ⟨cumulativeHierarchy α, ⟨hα, rfl⟩, fun _ hy ↦ hy.2⟩

theorem IsOrdinal.mem_cumulativeHierarchy_of_subset {κ a b : V}
    (hκ : IsOrdinal κ) (ha : a ∈ cumulativeHierarchy κ) (hba : b ⊆ a) :
    b ∈ cumulativeHierarchy κ := by
  have hRankA := rank_mem_of_mem_cumulativeHierarchy hκ ha
  have hRankBA := rank_mono hba
  apply (mem_cumulativeHierarchy_iff_rank_lt hκ).mpr
  have := rank_isOrdinal b
  have := rank_isOrdinal a
  rcases IsOrdinal.subset_iff.mp hRankBA with he | hlt
  · exact he ▸ hRankA
  · exact hκ.transitive _ hRankA _ hlt

theorem IsOrdinal.sUnion_mem_cumulativeHierarchy {κ a : V}
    (hκ : IsOrdinal κ) (ha : a ∈ cumulativeHierarchy κ) :
    ⋃ˢ a ∈ cumulativeHierarchy κ := by
  have hRankA := rank_mem_of_mem_cumulativeHierarchy hκ ha
  have hStage : cumulativeHierarchy (rank a) ∈ cumulativeHierarchy κ :=
    cumulativeHierarchy_mem_of_mem hκ hRankA
  apply hκ.mem_cumulativeHierarchy_of_subset hStage
  intro z hz
  obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
  exact (cumulativeHierarchy_isTransitive (rank_isOrdinal a)).transitive y
    (subset_cumulativeHierarchy_rank a y hy) z hzy

theorem IsLimitOrdinal.empty_mem_cumulativeHierarchy {κ : V} (hκ : IsLimitOrdinal κ) :
    (∅ : V) ∈ cumulativeHierarchy κ := by
  apply (mem_cumulativeHierarchy_iff_rank_lt hκ.1).mpr
  rw [rank_empty]
  have := hκ.1
  apply IsOrdinal.empty_mem_iff_nonempty.mpr
  apply ne_empty_iff_isNonempty.mp
  simpa only [zero_def] using hκ.2.1

theorem IsLimitOrdinal.nonempty_cumulativeHierarchy {κ : V} (hκ : IsLimitOrdinal κ) :
    IsNonempty (cumulativeHierarchy κ) := ⟨∅, hκ.empty_mem_cumulativeHierarchy⟩

theorem IsLimitOrdinal.transitive_cumulativeHierarchy {κ : V} (hκ : IsLimitOrdinal κ) :
    IsTransitive (cumulativeHierarchy κ) := cumulativeHierarchy_isTransitive hκ.1

theorem IsLimitOrdinal.mem_cumulativeHierarchy_of_subset {κ a b : V}
    (hκ : IsLimitOrdinal κ) (ha : a ∈ cumulativeHierarchy κ) (hba : b ⊆ a) :
    b ∈ cumulativeHierarchy κ := hκ.1.mem_cumulativeHierarchy_of_subset ha hba

theorem IsLimitOrdinal.exists_common_cumulativeHierarchy_stage {κ x y : V}
    (hκ : IsLimitOrdinal κ) (hx : x ∈ cumulativeHierarchy κ) (hy : y ∈ cumulativeHierarchy κ) :
    ∃ α ∈ κ, x ∈ cumulativeHierarchy α ∧ y ∈ cumulativeHierarchy α := by
  obtain ⟨α, hα, hxα⟩ := (mem_cumulativeHierarchy_limit hκ).mp hx
  obtain ⟨β, hβ, hyβ⟩ := (mem_cumulativeHierarchy_limit hκ).mp hy
  rcases hκ.1.trichotomy α hα β hβ with hlt | he | hgt
  · exact ⟨β, hβ, cumulativeHierarchy_subset_of_mem (hκ.1.of_mem hβ) hlt x hxα, hyβ⟩
  · exact ⟨β, hβ, he ▸ hxα, hyβ⟩
  · exact ⟨α, hα, hxα, cumulativeHierarchy_subset_of_mem (hκ.1.of_mem hα) hgt y hyβ⟩

theorem IsLimitOrdinal.doubleton_mem_cumulativeHierarchy {κ x y : V}
    (hκ : IsLimitOrdinal κ) (hx : x ∈ cumulativeHierarchy κ) (hy : y ∈ cumulativeHierarchy κ) :
    doubleton x y ∈ cumulativeHierarchy κ := by
  obtain ⟨α, hα, hxα, hyα⟩ := hκ.exists_common_cumulativeHierarchy_stage hx hy
  apply hκ.mem_cumulativeHierarchy_of_subset (cumulativeHierarchy_mem_of_mem hκ.1 hα)
  intro z hz
  rcases mem_doubleton_iff.mp hz with rfl | rfl
  · exact hxα
  · exact hyα

theorem IsLimitOrdinal.sUnion_mem_cumulativeHierarchy {κ a : V}
    (hκ : IsLimitOrdinal κ) (ha : a ∈ cumulativeHierarchy κ) :
    ⋃ˢ a ∈ cumulativeHierarchy κ := hκ.1.sUnion_mem_cumulativeHierarchy ha

theorem IsLimitOrdinal.power_mem_cumulativeHierarchy {κ a : V}
    (hκ : IsLimitOrdinal κ) (ha : a ∈ cumulativeHierarchy κ) :
    ℘ a ∈ cumulativeHierarchy κ := by
  have hRankA := rank_mem_of_mem_cumulativeHierarchy hκ.1 ha
  have hSuccRank : succ (rank a) ∈ κ := hκ.succ_mem hRankA
  have hStage : cumulativeHierarchy (succ (rank a)) ∈ cumulativeHierarchy κ :=
    cumulativeHierarchy_mem_of_mem hκ.1 hSuccRank
  apply hκ.mem_cumulativeHierarchy_of_subset hStage
  intro b hb
  rw [cumulativeHierarchy_succ (rank_isOrdinal a)]
  exact mem_power_iff.mpr (subset_trans (mem_power_iff.mp hb) (subset_cumulativeHierarchy_rank a))

theorem IsLimitOrdinal.omega_mem_cumulativeHierarchy {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ κ) : (ω : V) ∈ cumulativeHierarchy κ :=
  ordinal_subset_cumulativeHierarchy hκ.1 (ω : V) hω

theorem IsOrdinal.sInter_mem_cumulativeHierarchy {κ a : V}
    (hκ : IsOrdinal κ) (ha : a ∈ cumulativeHierarchy κ) :
    ⋂ˢ a ∈ cumulativeHierarchy κ := by
  unfold sInter
  exact hκ.mem_cumulativeHierarchy_of_subset (hκ.sUnion_mem_cumulativeHierarchy ha) sep_subset

theorem IsOrdinal.domain_mem_cumulativeHierarchy {κ R : V}
    (hκ : IsOrdinal κ) (hR : R ∈ cumulativeHierarchy κ) :
    domain R ∈ cumulativeHierarchy κ := by
  unfold domain
  exact hκ.mem_cumulativeHierarchy_of_subset
    (hκ.sUnion_mem_cumulativeHierarchy (hκ.sUnion_mem_cumulativeHierarchy hR)) sep_subset

theorem IsOrdinal.range_mem_cumulativeHierarchy {κ R : V}
    (hκ : IsOrdinal κ) (hR : R ∈ cumulativeHierarchy κ) :
    range R ∈ cumulativeHierarchy κ := by
  unfold range
  exact hκ.mem_cumulativeHierarchy_of_subset
    (hκ.sUnion_mem_cumulativeHierarchy (hκ.sUnion_mem_cumulativeHierarchy hR)) sep_subset

theorem IsOrdinal.value_mem_cumulativeHierarchy {κ f : V}
    (hκ : IsOrdinal κ) (hf : f ∈ cumulativeHierarchy κ) (x : V) :
    f ‘ x ∈ cumulativeHierarchy κ := by
  unfold value
  exact hκ.mem_cumulativeHierarchy_of_subset
    (hκ.sUnion_mem_cumulativeHierarchy (hκ.range_mem_cumulativeHierarchy hf)) sep_subset

theorem IsOrdinal.kpair_fst_mem_cumulativeHierarchy {κ p : V}
    (hκ : IsOrdinal κ) (hp : p ∈ cumulativeHierarchy κ) :
    kpair.π₁ p ∈ cumulativeHierarchy κ := by
  unfold kpair.π₁
  exact hκ.sUnion_mem_cumulativeHierarchy (hκ.sInter_mem_cumulativeHierarchy hp)

theorem IsOrdinal.kpair_snd_mem_cumulativeHierarchy {κ p : V}
    (hκ : IsOrdinal κ) (hp : p ∈ cumulativeHierarchy κ) :
    kpair.π₂ p ∈ cumulativeHierarchy κ := by
  unfold kpair.π₂
  apply hκ.sUnion_mem_cumulativeHierarchy
  exact hκ.mem_cumulativeHierarchy_of_subset (hκ.sUnion_mem_cumulativeHierarchy hp) sep_subset

end RankStageClosure

/-! ### Internal rank recursion and certificates -/

section RankRecursion

/-- Formula for rank-recursion certificates built from an output-first step formula. -/
def IsRankRecursionGraph.dfn (φ : Semisentence ℒₛₑₜ 3) : Semisentence ℒₛₑₜ 1 := f“f.
  !IsFunction.dfn f ∧
    ∀ x ∈ !domain.dfn f, ∃ A,
      !IsCumulativeHierarchyValue.dfn A (!rank.dfn x) ∧
      A ⊆ !domain.dfn f ∧
      !kpair.dfn x (!φ x (!restrict.dfn f A)) ∈ f”

/-- Uniform formula for the native rank-recursive function. -/
def rankRecursion.dfn (φ : Semisentence ℒₛₑₜ 3) : Semisentence ℒₛₑₜ 2 := f“y x.
  ∃ f, !(IsRankRecursionGraph.dfn φ) f ∧ !kpair.dfn x y ∈ f”

/-- Parameterized formula for rank-recursion certificates. -/
def IsRankRecursionGraph.parameterDfn (φ : Semisentence ℒₛₑₜ 4) :
    Semisentence ℒₛₑₜ 2 := f“q f.
  !IsFunction.dfn f ∧
    ∀ x ∈ !domain.dfn f, ∃ A,
      !IsCumulativeHierarchyValue.dfn A (!rank.dfn x) ∧
      A ⊆ !domain.dfn f ∧
      !kpair.dfn x (!φ q x (!restrict.dfn f A)) ∈ f”

/-- Uniform formula for a parameterized native rank-recursive function. -/
def rankRecursion.parameterDfn (φ : Semisentence ℒₛₑₜ 4) :
    Semisentence ℒₛₑₜ 3 := f“y q x.
  ∃ f, !(IsRankRecursionGraph.parameterDfn φ) q f ∧ !kpair.dfn x y ∈ f”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Internal rank precedence relation `rank x ∈ rank y`. -/
def rankPrecedes (x y : V) : Prop := rank x ∈ rank y

instance rankPrecedes.definable : ℒₛₑₜ-relation[V] rankPrecedes := by
  unfold rankPrecedes
  zdef

theorem rankPrecedes_isWellFoundedClassRelation :
    IsWellFoundedClassRelation (fun _ : V ↦ True) rankPrecedes := by
  constructor
  · intro x _
    refine ⟨cumulativeHierarchy (rank x), ?_⟩
    intro y
    simpa only [relationExtension, true_and, rankPrecedes] using
      mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal x) (X := y)
  · intro A _ hA
    let B := repl rank inferInstance A
    have hB : IsNonempty B := by
      obtain ⟨x, hx⟩ := hA
      exact ⟨rank x, (repl_spec _).mpr ⟨x, hx, rfl⟩⟩
    have := hB
    obtain ⟨r, hr, hMin⟩ := foundation B
    obtain ⟨x, hx, rfl⟩ := (repl_spec _).mp hr
    refine ⟨x, hx, ?_⟩
    intro y hy hlt
    exact hMin (rank y) ((repl_spec _).mpr ⟨y, hy, rfl⟩) hlt

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem rankTrueClass_definable : ℒₛₑₜ-predicate[V] (fun _ : V ↦ True) := by
  zdef

private theorem rankRecursion_predecessors (x : V) :
    relationExtensionSet (fun _ : V ↦ True) rankPrecedes
      rankPrecedes_isWellFoundedClassRelation.setLike x = cumulativeHierarchy (rank x) := by
  ext y
  simp only [mem_relationExtensionSet, true_and, rankPrecedes,
    mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal x)]

/-- A native recursion certificate with a lower-rank-closed domain. -/
def IsRankRecursionGraph (F : V → V → V) (f : V) : Prop :=
  IsFunction f ∧
    (∀ x ∈ domain f, cumulativeHierarchy (rank x) ⊆ domain f) ∧
    ∀ x ∈ domain f, ⟨x, F x (f ↾ (cumulativeHierarchy (rank x)))⟩ₖ ∈ f

private theorem rankRecursionGraph_iff (F : V → V → V) (f : V) :
    IsRankRecursionGraph F f ↔
      IsClassRecursionGraph (fun _ : V ↦ True) rankPrecedes
        rankPrecedes_isWellFoundedClassRelation F f := by
  simp only [IsRankRecursionGraph, IsClassRecursionGraph, rankRecursion_predecessors, true_and]

/-- Canonical internal rank-recursive solution for a definable binary step `F`. -/
noncomputable def rankRecursion (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F) (x : V) : V :=
  classRecursion (fun _ : V ↦ True) rankPrecedes rankTrueClass_definable
    rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation F hF x

instance rankRecursion.definable (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F) :
    ℒₛₑₜ-function₁[V] (rankRecursion F hF) :=
  classRecursion.definable _ _ rankTrueClass_definable rankPrecedes.definable
    rankPrecedes_isWellFoundedClassRelation F hF

theorem rankRecursion_eq_iff (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F) (x y : V) :
    y = rankRecursion F hF x ↔ ∃ f, IsRankRecursionGraph F f ∧ ⟨x, y⟩ₖ ∈ f := by
  constructor
  · rintro rfl
    have hs := classRecursion_spec (fun _ : V ↦ True) rankPrecedes rankTrueClass_definable
      rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation F hF x
    rcases hs with ⟨_, f, hf, hxy⟩ | ⟨hn, _⟩
    · exact ⟨f, (rankRecursionGraph_iff F f).mpr hf, hxy⟩
    · exact (hn trivial).elim
  · rintro ⟨f, hf, hxy⟩
    exact (existsUnique_classRecursionValue (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable
      rankPrecedes_isWellFoundedClassRelation F hF x).unique
      (Or.inl ⟨trivial, f, (rankRecursionGraph_iff F f).mp hf, hxy⟩)
      (classRecursion_spec _ _ rankTrueClass_definable rankPrecedes.definable
        rankPrecedes_isWellFoundedClassRelation F hF x)

theorem rankRecursion_parameter_definable (F : V → V → V → V)
    (hF : ℒₛₑₜ-function₃[V] F) :
    ℒₛₑₜ-function₂[V] (fun p x ↦ rankRecursion (F p) (by let _ := hF; zdef) x) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun y p x ↦ ∃ f, IsRankRecursionGraph (F p) f ∧ ⟨x, y⟩ₖ ∈ f) := by
    let _ := hF
    unfold IsRankRecursionGraph
    zdef
  apply hd.of_iff
  intro v
  exact rankRecursion_eq_iff (F (v 1)) (by let _ := hF; zdef) (v 2) (v 0)

theorem rankRecursion_eq (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F) (x : V) :
    rankRecursion F hF x = F x
      (classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
        (cumulativeHierarchy (rank x))) := by
  unfold rankRecursion
  simpa only [rankRecursion_predecessors] using
    classRecursion_eq (fun _ : V ↦ True) rankPrecedes rankTrueClass_definable
      rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation F hF (x := x) trivial

theorem rankRecursion_history_value (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    {x y : V} (hxy : rank x ∈ rank y) :
    (classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
      (cumulativeHierarchy (rank y))) ‘ x = rankRecursion F hF x :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr
      ⟨(mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal y)).mpr hxy, rfl⟩)

theorem classFunctionRestriction_restrict_of_subset (G : V → V)
    (hG : ℒₛₑₜ-function₁[V] G) {A B : V} (hBA : B ⊆ A) :
    (classFunctionRestriction G hG A) ↾ B = classFunctionRestriction G hG B := by
  apply classFunctionRestriction_eq_of_graph hG
    (IsFunction.restrict (classFunctionRestriction G hG A) B)
  · rw [domain_restrict_eq, domain_classFunctionRestriction]
    exact inter_eq_right_of_subset hBA
  · intro x hx y
    simp only [kpair_mem_restrict_iff, kpair_mem_classFunctionRestriction, hx, and_true]
    exact and_iff_right (hBA x hx)

theorem IsRankRecursionGraph.restrict {F : V → V → V} {f A : V}
    (hf : IsRankRecursionGraph F f)
    (hA : ∀ x ∈ A, cumulativeHierarchy (rank x) ⊆ A) :
    IsRankRecursionGraph F (f ↾ A) := by
  have := hf.1
  refine ⟨IsFunction.restrict f A, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨hxD, hxA⟩ := mem_inter_iff.mp (domain_restrict_eq f A ▸ hx)
    rw [domain_restrict_eq]
    exact mem_inter_iff.mpr ⟨hf.2.1 x hxD y hy, hA x hxA y hy⟩
  · intro x hx
    obtain ⟨hxD, hxA⟩ := mem_inter_iff.mp (domain_restrict_eq f A ▸ hx)
    rw [restrict_restrict_of_subset (hA x hxA)]
    exact kpair_mem_restrict_iff.mpr ⟨hf.2.2 x hxD, hxA⟩

theorem cumulativeHierarchy_rank_closed {α : V} (hα : IsOrdinal α) :
    ∀ x ∈ cumulativeHierarchy α,
      cumulativeHierarchy (rank x) ⊆ cumulativeHierarchy α :=
  fun _x hx ↦ cumulativeHierarchy_subset_of_mem hα
    (rank_mem_of_mem_cumulativeHierarchy hα hx)

theorem rankRecursion_restriction_isRankRecursionGraph (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F) (A : V)
    (hA : ∀ x ∈ A, cumulativeHierarchy (rank x) ⊆ A) :
    IsRankRecursionGraph F
      (classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF) A) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · simpa only [domain_classFunctionRestriction] using hA
  · intro x hx
    have hxA : x ∈ A := by simpa only [domain_classFunctionRestriction] using hx
    rw [classFunctionRestriction_restrict_of_subset _ _ (hA x hxA)]
    apply kpair_mem_classFunctionRestriction.mpr
    exact ⟨hxA, (rankRecursion_eq F hF x).symm⟩

theorem rankRecursion_restriction_pair (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F) {A x : V} (hx : x ∈ A) :
    ⟨x, rankRecursion F hF x⟩ₖ ∈
      classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF) A :=
  kpair_mem_classFunctionRestriction.mpr ⟨hx, rfl⟩

theorem rankRecursion_stage_isRankRecursionGraph (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F) (x : V) :
    IsRankRecursionGraph F
      (classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
        (cumulativeHierarchy (succ (rank x)))) := by
  have := rank_isOrdinal x
  exact rankRecursion_restriction_isRankRecursionGraph F hF _
    (cumulativeHierarchy_rank_closed (IsOrdinal.succ (α := rank x)))

theorem rankRecursion_stage_pair (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F) (x : V) :
    ⟨x, rankRecursion F hF x⟩ₖ ∈
      classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
        (cumulativeHierarchy (succ (rank x))) :=
  rankRecursion_restriction_pair F hF (mem_cumulativeHierarchy_succ_rank x)

instance IsRankRecursionGraph.defined (F : V → V → V) (φ : Semisentence ℒₛₑₜ 3)
    [hF : ℒₛₑₜ-function₂[V] F via φ] :
    ℒₛₑₜ-predicate[V] (IsRankRecursionGraph F) via IsRankRecursionGraph.dfn φ :=
  ⟨fun v ↦ by
    simp [IsRankRecursionGraph.dfn, IsCumulativeHierarchyValue, rank_isOrdinal,
      IsRankRecursionGraph, forall_and]⟩

instance rankRecursion.defined (F : V → V → V) (φ : Semisentence ℒₛₑₜ 3)
    [hF : ℒₛₑₜ-function₂[V] F via φ] :
    ℒₛₑₜ-function₁[V] (rankRecursion F hF.to_definable) via rankRecursion.dfn φ :=
  ⟨fun v ↦ by
    simpa [rankRecursion.dfn] using
      (rankRecursion_eq_iff F hF.to_definable (v 1) (v 0)).symm⟩

instance IsRankRecursionGraph.parameter_defined (F : V → V → V → V)
    (φ : Semisentence ℒₛₑₜ 4) [hF : ℒₛₑₜ-function₃[V] F via φ] :
    ℒₛₑₜ-relation[V] (fun q f ↦ IsRankRecursionGraph (F q) f)
      via IsRankRecursionGraph.parameterDfn φ :=
  ⟨fun v ↦ by
    simp [IsRankRecursionGraph.parameterDfn, IsCumulativeHierarchyValue, rank_isOrdinal,
      IsRankRecursionGraph, forall_and]⟩

instance rankRecursion.parameter_defined (F : V → V → V → V)
    (φ : Semisentence ℒₛₑₜ 4) [hF : ℒₛₑₜ-function₃[V] F via φ] :
    ℒₛₑₜ-function₂[V]
      (fun q x ↦ rankRecursion (F q) (by let _ := hF.to_definable; zdef) x)
      via rankRecursion.parameterDfn φ :=
  ⟨fun v ↦ by
    simpa [rankRecursion.parameterDfn] using
      (rankRecursion_eq_iff (F (v 1)) (by let _ := hF.to_definable; zdef)
        (v 2) (v 0)).symm⟩

end RankRecursion

end SetTheory

end FFL.FirstOrder
