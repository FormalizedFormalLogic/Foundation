module

public import Foundation.FirstOrder.LK.Simplified
public import Foundation.FirstOrder.SetTheory.Filter.Basic
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Substitution
public import Foundation.FirstOrder.SetTheory.Provability.SyntacticOps
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Mathlib.Data.List.TakeDrop

/-!
# Internal Tait Sequent Calculus and Quotation

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))


/-! ### InternalSetTaitRules -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native finite-set sequent rules corresponding to the ten constructors
of external LK2.Derivation. Equality belongs to the explicit theory T.
The old sentence-only modus-ponens calculus is not used here. -/
def IsInternalSetTaitRule (T H Γ : V) : Prop :=
  IsInternalSetSequent Γ ∧ (
    (∃ p ∈ Γ, internalSetNeg p ∈ Γ) ∨
    (∃ p ∈ Γ, p ∈ T) ∨
    (internalSetVerum : V) ∈ Γ ∨
    (∃ p q, internalSetAnd p q ∈ Γ ∧ insert p Γ ∈ H ∧ insert q Γ ∈ H) ∨
    (∃ p q, internalSetOr p q ∈ Γ ∧ insert p (insert q Γ) ∈ H) ∨
    (∃ p, internalSetAll p ∈ Γ ∧
      insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ) ∈ H) ∨
    (∃ p t, internalSetExs p ∈ Γ ∧ IsInternalSetTerm (ω : V) (0 : V) t ∧
      insert (internalSetSyntacticSubst t p) Γ ∈ H) ∨
    (∃ Δ ∈ H, Δ ⊆ Γ) ∨
    (∃ Δ ∈ H, IsInternalSetSequent Δ ∧ Γ = internalSetShiftSequent Δ) ∨
    (∃ p, IsInternalSetOpenFormula p ∧ insert p Γ ∈ H ∧
      insert (internalSetNeg p) Γ ∈ H))

instance IsInternalSetTaitRule.definable :
    ℒₛₑₜ-relation₃[V] IsInternalSetTaitRule := by
  unfold IsInternalSetTaitRule
  apply Language.Definable.and
  · zdef
  · apply Language.Definable.or
    · zdef
    · apply Language.Definable.or
      · zdef
      · apply Language.Definable.or
        · zdef
        · apply Language.Definable.or
          · zdef
          · apply Language.Definable.or
            · zdef
            · apply Language.Definable.or
              · zdef
              · apply Language.Definable.or
                · zdef
                · apply Language.Definable.or
                  · zdef
                  · apply Language.Definable.or
                    · zdef
                    · zdef

theorem IsInternalSetTaitRule.sequent {T H Γ : V}
    (h : IsInternalSetTaitRule T H Γ) : IsInternalSetSequent Γ := h.1

/-- Every rule is sound for all native assignments and codes, including
internally finite nonstandard sequents. -/
theorem IsInternalSetTaitRule.sound {A T H Γ : V}
    (h : IsInternalSetTaitRule T H Γ) (hT : InternalSetOpenModelsTheory A T)
    (hH : ∀ Δ ∈ H, InternalSetSequentValid A Δ) :
    InternalSetSequentValid A Γ := by
  obtain ⟨hΓ, h⟩ := h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · obtain ⟨p, hp, hn⟩ := h
    exact InternalSetSequentValid.closed (hΓ.2 p hp) hp hn
  · obtain ⟨p, hpΓ, hpT⟩ := h
    exact InternalSetSequentValid.axiom hT hpT hpΓ
  · exact InternalSetSequentValid.verum h
  · obtain ⟨p, q, hpq, hpH, hqH⟩ := h
    have hForm := isInternalSetFormula_and_iff.mp (hΓ.2 _ hpq)
    exact InternalSetSequentValid.and_rule hForm.1 hForm.2 hpq (hH _ hpH) (hH _ hqH)
  · obtain ⟨p, q, hpq, hpqH⟩ := h
    have hForm := isInternalSetFormula_or_iff.mp (hΓ.2 _ hpq)
    exact InternalSetSequentValid.or_rule hForm.1 hForm.2 hpq (hH _ hpqH)
  · obtain ⟨p, hpΓ, hpH⟩ := h
    have hForm := (isInternalSetFormula_all_iff.mp (hΓ.2 _ hpΓ)).2
    exact InternalSetSequentValid.all_rule hΓ hForm hpΓ (hH _ hpH)
  · obtain ⟨p, t, hpΓ, ht, hpH⟩ := h
    have hForm := (isInternalSetFormula_exs_iff.mp (hΓ.2 _ hpΓ)).2
    exact InternalSetSequentValid.exs_rule hForm ht hpΓ (hH _ hpH)
  · obtain ⟨Δ, hΔ, hΔΓ⟩ := h
    exact (hH _ hΔ).mono hΔΓ
  · obtain ⟨Δ, hΔH, hΔ, rfl⟩ := h
    exact (hH _ hΔH).shift hΔ
  · obtain ⟨p, hp, hpH, hnH⟩ := h
    exact InternalSetSequentValid.cut hp (hH _ hpH) (hH _ hnH)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundRenaming -/

namespace FFL.FirstOrder.SetTheory
section
/-- Fixed name for the native bound-index map associated to a finite
external renaming template. Only this tuple, not the formula argument,
is constructed by external recursion. -/
def internalSetBoundRenamingMap.dfn {n m : ℕ} (σ : Fin n → Fin m) : Semisentence ℒₛₑₜ 1 :=
  quoteInternalAssignment.dfn
    (f“T. !internalSetTerms.dfn T (!isω) (!((SetCodeExpr.nat m).name))”)
    (fun i ↦ SetCodeExpr.pair (SetCodeExpr.nat 0) (SetCodeExpr.nat (σ i).val))

/-- A fixed output-first formula for applying the bound renaming. The
native input p remains arbitrary, including nonstandard internal codes. -/
def internalSetBoundRename.dfn {n m : ℕ} (σ : Fin n → Fin m) : Semisentence ℒₛₑₜ 2 := f“q p.
  ∃ e, !isEmpty e ∧ !internalSetSubstPackedAt.dfn q
    (!kpair.dfn (!isω) (!kpair.dfn (!((SetCodeExpr.nat m).name))
      (!kpair.dfn (!(internalSetBoundRenamingMap.dfn σ)) (!internalSetFreeIdentityMap.dfn)))) e p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The actual native finite tuple graph, not merely its external code. -/
noncomputable def internalSetBoundRenamingMap {n m : ℕ} (σ : Fin n → Fin m) : V :=
  quoteInternalBoundSubstitution SetSyntaxQuotation.natCode (ω : V)
    (fun i ↦ (.bvar (σ i) : SyntacticSemiterm ℒₛₑₜ m))

instance internalSetBoundRenamingMap.defined {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₀[V] (internalSetBoundRenamingMap σ : V)
      via internalSetBoundRenamingMap.dfn σ := by
  have : ℒₛₑₜ-function₀[V] (internalSetTerms (ω : V) (m : V))
      via (f“T. !internalSetTerms.dfn T (!isω) (!((SetCodeExpr.nat m).name))”) :=
    ⟨fun v ↦ by simp⟩
  have h := quoteInternalAssignment.defined (internalSetTerms (ω : V) (m : V))
    (f“T. !internalSetTerms.dfn T (!isω) (!((SetCodeExpr.nat m).name))”)
    (fun i : Fin n ↦ SetCodeExpr.pair (SetCodeExpr.nat 0) (SetCodeExpr.nat (σ i).val))
  simpa [internalSetBoundRenamingMap.dfn, internalSetBoundRenamingMap,
    quoteInternalBoundSubstitution, SetCodeExpr.value, internalSetBvar] using h

theorem internalSetBoundRenamingMap_mem_function {n m : ℕ} (σ : Fin n → Fin m) :
    (internalSetBoundRenamingMap σ : V) ∈ internalSetTerms (ω : V) (m : V) ^ (n : V) :=
  quoteInternalBoundSubstitution_mem_function SetSyntaxQuotation.natCode ofNat_mem_ω _

theorem internalSetBoundRenamingMap_value {n m : ℕ} (σ : Fin n → Fin m) (i : Fin n) :
    (internalSetBoundRenamingMap σ : V) ‘ ((i : ℕ) : V) = internalSetBvar ((σ i).val : V) :=
  quoteInternalBoundSubstitution_value SetSyntaxQuotation.natCode ofNat_mem_ω
    (fun i ↦ (.bvar (σ i) : SyntacticSemiterm ℒₛₑₜ m)) i

/-- The same free identity graph is typed in every native natural bound
context, not just the zero context used in its original construction. -/
theorem internalSetFreeIdentityMap_mem_function_context {M : V} (hM : M ∈ (ω : V)) :
    (internalSetFreeIdentityMap : V) ∈ internalSetTerms (ω : V) M ^ (ω : V) := by
  apply mem_function_of_mem_function_of_subset internalSetFreeIdentityMap_mem_function
  intro t ht
  rcases (mem_internalSetTerms.mp ht).2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · exact (not_mem_empty (by simpa only [zero_def] using hi)).elim
  · exact mem_internalSetTerms.mpr (isInternalSetTerm_fvar_iff.mpr ⟨hM, hx⟩)

theorem internalSetBoundRenamingMap_certificate {n m : ℕ} (σ : Fin n → Fin m) :
    IsInternalSetRewQuotation (ω : V) (ω : V) (m : V)
      SetSyntaxQuotation.natCode SetSyntaxQuotation.natCode
      (Rew.subst (fun i ↦ (.bvar (σ i) : SyntacticSemiterm ℒₛₑₜ m)))
      (internalSetBoundRenamingMap σ) internalSetFreeIdentityMap := by
  refine ⟨ofNat_mem_ω, internalSetBoundRenamingMap_mem_function σ,
    internalSetFreeIdentityMap_mem_function_context (ofNat_mem_ω m), ?_, ?_⟩
  · intro i
    simpa only [Rew.subst_bvar, quoteSetTerm_bvar] using internalSetBoundRenamingMap_value σ i
  · intro x
    change (internalSetFreeIdentityMap : V) ‘ (x : V) = _
    rw [internalSetFreeIdentityMap_value (ofNat_mem_ω x), Rew.subst_fvar, quoteSetTerm_fvar]
    rfl


/-- Apply a fixed bound-index renaming template to an arbitrary native
formula. Free natural-number names are left unchanged. -/
noncomputable def internalSetBoundRename {n m : ℕ} (σ : Fin n → Fin m) (p : V) : V :=
  internalSetSubst (ω : V) (m : V) (internalSetBoundRenamingMap σ) internalSetFreeIdentityMap p

instance internalSetBoundRename.defined {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₁[V] (internalSetBoundRename σ : V → V) via internalSetBoundRename.dfn σ :=
  ⟨fun v ↦ by
    simp [internalSetBoundRename.dfn, internalSetBoundRename, internalSetSubst,
      internalSetSubstAt, isEmpty_iff_eq_empty, zero_def]⟩

instance internalSetBoundRename.definable {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₁[V] (internalSetBoundRename σ : V → V) :=
  (internalSetBoundRename.defined σ).to_definable

theorem IsInternalSetFormula.boundRename {n m : ℕ} {p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p) (σ : Fin n → Fin m) :
    IsInternalSetFormula (ω : V) (m : V) (internalSetBoundRename σ p) :=
  hp.subst (ofNat_mem_ω m) (internalSetBoundRenamingMap_mem_function σ)
    (internalSetFreeIdentityMap_mem_function_context (ofNat_mem_ω m))

/-- Literal agreement with external bound substitution, preserving all
free names. This quotation bridge does not restrict the native operation
to externally standard formula trees. -/
theorem internalSetBoundRename_quoteFormula {n m : ℕ} (σ : Fin n → Fin m)
    (φ : Semiproposition ℒₛₑₜ n) :
    internalSetBoundRename σ
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (SetSyntaxQuotation.natCode (V := V)) φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode
          (Rew.subst (fun i ↦ (.bvar (σ i) : SyntacticSemiterm ℒₛₑₜ m)) ▹ φ) :=
  internalSetSubst_quoteFormula _ _ _ (ofNat_mem_ω m) (internalSetBoundRenamingMap_certificate σ) φ
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetClosedBoundRenaming -/

namespace FFL.FirstOrder.SetTheory
section
/-- The closed finite bound-index map is formula-named, not added as a constant. -/
def internalSetClosedBoundRenamingMap.dfn {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 1 :=
  quoteInternalAssignment.dfn
    (f“T. ∃ e, !isEmpty e ∧ !internalSetTerms.dfn T e (!((SetCodeExpr.nat m).name))”)
    (fun i ↦ SetCodeExpr.pair (SetCodeExpr.nat 0) (SetCodeExpr.nat (σ i).val))

def internalSetClosedBoundRename.dfn {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 2 := f“q p.
  ∃ e, !isEmpty e ∧ !internalSetSubstPackedAt.dfn q
    (!kpair.dfn e (!kpair.dfn (!((SetCodeExpr.nat m).name))
      (!kpair.dfn (!(internalSetClosedBoundRenamingMap.dfn σ)) e))) e p”

/-- The exact graph-argument guard used by plain-variable formula calls.
It retains the trailing verum in Matrix.conj, even for arity zero. -/
def internalSetClosedGraphGuard {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ (m + n) :=
  Matrix.conj fun i : Fin n ↦
    Rewriting.subst (“#0 = #(σ i).succ” : Semisentence ℒₛₑₜ (m + 1))
      (#(i.addCast m) :> fun j ↦ #(j.addNat n))

/-- Fixed graph for an exact closed formula call, on every native input. -/
def internalSetClosedGraphCall.dfn {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 2 := f“q p.
  !IsInternalSetAllClosure.dfn q
    (!internalSetOr.dfn
      (!internalSetNeg.dfn (!((setFormulaCodeExpr (internalSetClosedGraphGuard σ)).name)))
      (!(internalSetClosedBoundRename.dfn (fun i : Fin n ↦ i.addCast m)) p))
    (!((SetCodeExpr.nat n).name))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def internalSetClosedBoundRenamingMap {n m : ℕ} (σ : Fin n → Fin m) : V :=
  quoteInternalBoundSubstitution (Empty.elim : Empty → V) (∅ : V)
    (fun i ↦ (.bvar (σ i) : Semiterm ℒₛₑₜ Empty m))

instance internalSetClosedBoundRenamingMap.defined {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₀[V] (internalSetClosedBoundRenamingMap σ : V)
      via internalSetClosedBoundRenamingMap.dfn σ := by
  have : ℒₛₑₜ-function₀[V] (internalSetTerms (∅ : V) (m : V))
      via (f“T. ∃ e, !isEmpty e ∧ !internalSetTerms.dfn T e (!((SetCodeExpr.nat m).name))”) :=
    ⟨fun v ↦ by simp [isEmpty_iff_eq_empty]⟩
  have h := quoteInternalAssignment.defined (internalSetTerms (∅ : V) (m : V))
    (f“T. ∃ e, !isEmpty e ∧ !internalSetTerms.dfn T e (!((SetCodeExpr.nat m).name))”)
    (fun i : Fin n ↦ SetCodeExpr.pair (SetCodeExpr.nat 0) (SetCodeExpr.nat (σ i).val))
  simpa [internalSetClosedBoundRenamingMap.dfn, internalSetClosedBoundRenamingMap,
    quoteInternalBoundSubstitution, SetCodeExpr.value, internalSetBvar] using h

theorem internalSetClosedBoundRenamingMap_mem_function {n m : ℕ} (σ : Fin n → Fin m) :
    (internalSetClosedBoundRenamingMap σ : V) ∈ internalSetTerms (∅ : V) (m : V) ^ (n : V) :=
  quoteInternalBoundSubstitution_mem_function Empty.elim (fun x ↦ Empty.elim x) _

theorem internalSetClosedBoundRenamingMap_value {n m : ℕ} (σ : Fin n → Fin m) (i : Fin n) :
    (internalSetClosedBoundRenamingMap σ : V) ‘ ((i : ℕ) : V) = internalSetBvar ((σ i).val : V) :=
  quoteInternalBoundSubstitution_value Empty.elim (fun x ↦ Empty.elim x)
    (fun i ↦ (.bvar (σ i) : Semiterm ℒₛₑₜ Empty m)) i


/-- Closed renaming is a total native substitution, also on malformed p. -/
noncomputable def internalSetClosedBoundRename {n m : ℕ} (σ : Fin n → Fin m) (p : V) : V :=
  internalSetSubst (∅ : V) (m : V) (internalSetClosedBoundRenamingMap σ) (∅ : V) p

instance internalSetClosedBoundRename.defined {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₁[V] (internalSetClosedBoundRename σ : V → V)
      via internalSetClosedBoundRename.dfn σ :=
  ⟨fun v ↦ by
    simp [internalSetClosedBoundRename.dfn, internalSetClosedBoundRename,
      internalSetSubst, internalSetSubstAt, isEmpty_iff_eq_empty, zero_def]⟩

instance internalSetClosedBoundRename.definable {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₁[V] (internalSetClosedBoundRename σ : V → V) :=
  (internalSetClosedBoundRename.defined σ).to_definable

theorem IsInternalSetFormula.closedBoundRename {n m : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (n : V) p) (σ : Fin n → Fin m) :
    IsInternalSetFormula (∅ : V) (m : V) (internalSetClosedBoundRename σ p) :=
  hp.subst (ofNat_mem_ω m) (internalSetClosedBoundRenamingMap_mem_function σ)
    (IsInternalAssignment.empty (internalSetTerms (∅ : V) (m : V))).2

theorem internalSetClosedBoundRename_quote {n m : ℕ} (σ : Fin n → Fin m)
    (φ : Semisentence ℒₛₑₜ n) :
    internalSetClosedBoundRename σ (SetSyntaxQuotation.quoteSetSemisentence (V := V) φ) =
      SetSyntaxQuotation.quoteSetSemisentence
        (Rew.subst (fun i ↦ (.bvar (σ i) : Semiterm ℒₛₑₜ Empty m)) ▹ φ) := by
  apply internalSetSubst_quoteFormula Empty.elim Empty.elim _ (ofNat_mem_ω m)
  refine ⟨(fun x ↦ Empty.elim x), internalSetClosedBoundRenamingMap_mem_function σ,
    (IsInternalAssignment.empty (internalSetTerms (∅ : V) (m : V))).2, ?_, (fun x ↦ Empty.elim x)⟩
  intro i
  simpa only [Rew.subst_bvar, quoteSetTerm_bvar] using
    internalSetClosedBoundRenamingMap_value σ i

private theorem formula_allClosure_partial {X : V} {m n : ℕ} {p : V}
    (hp : IsInternalSetFormula X ((m + n : ℕ) : V) p) :
    IsInternalSetFormula X (m : V) (internalSetAllClosure p (n : V)) := by
  induction n generalizing p with
  | zero =>
    change IsInternalSetFormula X (m : V) (internalSetAllClosure p 0)
    rw [internalSetAllClosure_zero]
    simpa only [Nat.add_zero] using hp
  | succ n ih =>
    rw [num_succ_def, internalSetAllClosure_succ_commute _ (ofNat_mem_ω n)]
    apply ih
    exact isInternalSetFormula_all_iff.mpr
      ⟨ofNat_mem_ω (m + n), by simpa only [Nat.add_succ, num_succ_def] using hp⟩

private theorem allClosure_quote_partial {m n : ℕ} (φ : Semisentence ℒₛₑₜ (m + n)) :
    internalSetAllClosure (SetSyntaxQuotation.quoteSetSemisentence (V := V) φ) (n : V) =
      SetSyntaxQuotation.quoteSetSemisentence (∀¹^[n] φ) := by
  induction n with
  | zero =>
    rw [allItr_zero]
    exact internalSetAllClosure_zero (SetSyntaxQuotation.quoteSetSemisentence (V := V) φ)
  | succ n ih =>
    rw [num_succ_def, internalSetAllClosure_succ_commute _ (ofNat_mem_ω n)]
    exact ih (∀¹ φ)

/-- Exact plain-bound-argument formula application. This is not replaced
by the merely semantically equivalent direct bound substitution. -/
noncomputable def internalSetClosedGraphCall {n m : ℕ} (σ : Fin n → Fin m) (p : V) : V :=
  internalSetAllClosure
    (internalSetImp (SetSyntaxQuotation.quoteSetSemisentence (internalSetClosedGraphGuard σ))
      (internalSetClosedBoundRename (fun i : Fin n ↦ i.addCast m) p)) (n : V)

instance internalSetClosedGraphCall.defined {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₁[V] (internalSetClosedGraphCall σ : V → V)
      via internalSetClosedGraphCall.dfn σ :=
  ⟨fun v ↦ by
    simp [internalSetClosedGraphCall.dfn, IsInternalSetAllClosure,
      internalSetClosedGraphCall, internalSetImp]⟩

instance internalSetClosedGraphCall.definable {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-function₁[V] (internalSetClosedGraphCall σ : V → V) :=
  (internalSetClosedGraphCall.defined σ).to_definable

theorem IsInternalSetFormula.closedGraphCall {n m : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (n : V) p) (σ : Fin n → Fin m) :
    IsInternalSetFormula (∅ : V) (m : V) (internalSetClosedGraphCall σ p) :=
  formula_allClosure_partial
    ((isInternalSetFormula_quoteSetSemisentence (∅ : V) (internalSetClosedGraphGuard σ)).imp
      (hp.closedBoundRename (fun i : Fin n ↦ i.addCast m)))

/-- Literal equality with the existing formula-call AST, at any fixed
external source and target arities, including source arity zero. -/
theorem internalSetClosedGraphCall_quote {n m : ℕ} (σ : Fin n → Fin m)
    (φ : Semisentence ℒₛₑₜ n) :
    internalSetClosedGraphCall σ (SetSyntaxQuotation.quoteSetSemisentence (V := V) φ) =
      SetSyntaxQuotation.quoteSetSemisentence
        (φ.nestFormulae (fun i ↦ (“#0 = #(σ i).succ” : Semisentence ℒₛₑₜ (m + 1)))) := by
  unfold internalSetClosedGraphCall
  rw [internalSetClosedBoundRename_quote]
  simp only [SetSyntaxQuotation.quoteSetSemisentence]
  rw [internalSetImp_quoteFormula]
  exact allClosure_quote_partial _
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFreeClosureMap -/

namespace FFL.FirstOrder.SetTheory
section
/-- A fixed graph description of the finite free-name-to-bound-index map.
The native parameter k remains explicit. -/
def internalSetFreeClosureMap.dfn : Semisentence ℒₛₑₜ 2 := f“F k.
  ∀ p, p ∈ F ↔ ∃ i ∈ k, !kpair.dfn p i (!internalSetBvar.dfn i)”

/-- Fixed output-first graph for the universal-closure body. The existing
packed substitution graph is used solely to keep all native inputs explicit. -/
def internalSetFreeClosureBody.dfn : Semisentence ℒₛₑₜ 3 := f“y p k.
  ∃ e, !isEmpty e ∧ !internalSetSubstPackedAt.dfn y
    (!kpair.dfn e (!kpair.dfn k
      (!kpair.dfn e (!internalSetFreeClosureMap.dfn k)))) e p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The graph i ↦ Bvar i on k, constructed by bounded Separation in Z.
The range bound {0} × k contains every Bvar i with i∈k, even when k is
not an internal natural number. No Replacement or graph choice is used. -/
noncomputable def internalSetFreeClosureMap (k : V) : V :=
  {p ∈ k ×ˢ (({0} : V) ×ˢ k); kpair.π₂ p = internalSetBvar (kpair.π₁ p)}

theorem mem_internalSetFreeClosureMap {k p : V} :
    p ∈ internalSetFreeClosureMap k ↔ ∃ i ∈ k, p = ⟨i, internalSetBvar i⟩ₖ := by
  constructor
  · intro hp
    obtain ⟨hpBound, hpEq⟩ := mem_sep_iff.mp hp
    obtain ⟨i, hi, t, _ht, rfl⟩ := mem_prod_iff.mp hpBound
    have ht : t = internalSetBvar i := by
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hpEq
    exact ⟨i, hi, by rw [ht]⟩
  · rintro ⟨i, hi, rfl⟩
    apply mem_sep_iff.mpr
    refine ⟨kpair_mem_iff.mpr ⟨hi, ?_⟩, ?_⟩
    · change ⟨(0 : V), i⟩ₖ ∈ ({0} : V) ×ˢ k
      exact kpair_mem_iff.mpr ⟨by simp, hi⟩
    · simp

@[simp] theorem kpair_mem_internalSetFreeClosureMap {k i t : V} :
    ⟨i, t⟩ₖ ∈ internalSetFreeClosureMap k ↔ i ∈ k ∧ t = internalSetBvar i := by
  simp [mem_internalSetFreeClosureMap]

instance internalSetFreeClosureMap.defined :
    ℒₛₑₜ-function₁[V] internalSetFreeClosureMap via internalSetFreeClosureMap.dfn :=
  ⟨fun v ↦ by
    simp [internalSetFreeClosureMap.dfn]
    simp only [mem_ext_iff (x := v 0) (y := internalSetFreeClosureMap (v 1)),
      mem_internalSetFreeClosureMap]⟩

instance internalSetFreeClosureMap.definable :
    ℒₛₑₜ-function₁[V] internalSetFreeClosureMap :=
  internalSetFreeClosureMap.defined.to_definable

/-- The bounded graph is a total function on every native set k. -/
theorem internalSetFreeClosureMap_mem_graph_function (k : V) :
    internalSetFreeClosureMap k ∈ (({0} : V) ×ˢ k) ^ k := by
  apply mem_function.intro sep_subset
  intro i hi
  exact ⟨internalSetBvar i, kpair_mem_internalSetFreeClosureMap.mpr ⟨hi, rfl⟩,
    fun t ht ↦ (kpair_mem_internalSetFreeClosureMap.mp ht).2⟩

instance internalSetFreeClosureMap.isFunction (k : V) :
    IsFunction (internalSetFreeClosureMap k) :=
  IsFunction.of_mem (internalSetFreeClosureMap_mem_graph_function k)

@[simp] theorem internalSetFreeClosureMap_domain (k : V) :
    domain (internalSetFreeClosureMap k) = k := by
  ext i
  simp [mem_domain_iff]

theorem internalSetFreeClosureMap_value {k i : V} (hi : i ∈ k) :
    (internalSetFreeClosureMap k) ‘ i = internalSetBvar i :=
  value_eq_of_kpair_mem (internalSetFreeClosureMap_mem_graph_function k)
    (kpair_mem_internalSetFreeClosureMap.mpr ⟨hi, rfl⟩)

@[simp] theorem internalSetFreeClosureMap_empty :
    internalSetFreeClosureMap (∅ : V) = ∅ := by
  ext p
  simp [mem_internalSetFreeClosureMap]

/-- Internal finiteness supplies the exact grammatical codomain needed
by native simultaneous substitution. This includes k=0. -/
theorem internalSetFreeClosureMap_mem_function {k : V} (hk : k ∈ (ω : V)) :
    internalSetFreeClosureMap k ∈ internalSetTerms (∅ : V) k ^ k := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_internalSetFreeClosureMap.mp hp
    exact kpair_mem_iff.mpr ⟨hi,
      mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr ⟨hk, hi⟩)⟩
  · intro i hi
    exact ⟨internalSetBvar i, kpair_mem_internalSetFreeClosureMap.mpr ⟨hi, rfl⟩,
      fun t ht ↦ (kpair_mem_internalSetFreeClosureMap.mp ht).2⟩


/-- The Z graph agrees with the general Replacement-based class-function
restriction whenever that latter construction is available. -/
theorem internalSetFreeClosureMap_eq_classFunctionRestriction (k : V) :
    internalSetFreeClosureMap k =
      classFunctionRestriction internalSetBvar internalSetBvar.definable k := by
  ext p
  simp only [mem_internalSetFreeClosureMap, mem_classFunctionRestriction]

/-- Replace all free names below k by the corresponding bound indices.
This is a total native operation on arbitrary p and k; only the grammar
preservation theorem requires internal finiteness and valid syntax. -/
noncomputable def internalSetFreeClosureBody (p k : V) : V :=
  internalSetSubst ∅ k ∅ (internalSetFreeClosureMap k) p

instance internalSetFreeClosureBody.defined :
    ℒₛₑₜ-function₂[V] internalSetFreeClosureBody via internalSetFreeClosureBody.dfn :=
  ⟨fun v ↦ by
    simp [internalSetFreeClosureBody.dfn, internalSetFreeClosureBody,
      internalSetSubst, internalSetSubstAt, isEmpty_iff_eq_empty, zero_def]⟩

instance internalSetFreeClosureBody.definable :
    ℒₛₑₜ-function₂[V] internalSetFreeClosureBody :=
  internalSetFreeClosureBody.defined.to_definable

/-- Closing the finite free-name context leaves no free names and moves
exactly k indices into the bound context. -/
theorem IsInternalSetFormula.freeClosureBody {p k : V}
    (hp : IsInternalSetFormula k (0 : V) p) (hk : k ∈ (ω : V)) :
    IsInternalSetFormula (∅ : V) k (internalSetFreeClosureBody p k) := by
  exact hp.subst hk (by simpa only [zero_def] using
    (IsInternalAssignment.empty (internalSetTerms (∅ : V) k)).2)
    (internalSetFreeClosureMap_mem_function hk)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSyntacticDefinitions -/

namespace FFL.FirstOrder.SetTheory
section
/-- Fixed graphs for the exact free-name operations of the Tait calculus.
Their substitution maps are explicit native sets, not external parameters. -/
def internalSetSyntacticShift.dfn : Semisentence ℒₛₑₜ 2 := f“y p.
  ∃ z, !isEmpty z ∧ !internalSetSubstPackedAt.dfn y
    (!kpair.dfn (!isω) (!kpair.dfn z (!kpair.dfn z (!internalSetFreeShiftMap.dfn)))) z p”

def internalSetSyntacticFree.dfn : Semisentence ℒₛₑₜ 2 := f“y p.
  ∃ z, !isEmpty z ∧ !internalSetSubstPackedAt.dfn y
    (!kpair.dfn (!isω) (!kpair.dfn z
      (!kpair.dfn (!internalSetBoundSingletonMap.dfn (!internalSetFvar.dfn z))
        (!internalSetFreeShiftMap.dfn)))) z p”

def internalSetSyntacticSubst.dfn : Semisentence ℒₛₑₜ 3 := f“y t p.
  ∃ z, !isEmpty z ∧ !internalSetSubstPackedAt.dfn y
    (!kpair.dfn (!isω) (!kpair.dfn z
      (!kpair.dfn (!internalSetBoundSingletonMap.dfn t) (!internalSetFreeIdentityMap.dfn)))) z p”

/-- Replacement image of a native sequent under the exact syntactic shift. -/
def internalSetShiftSequent.dfn : Semisentence ℒₛₑₜ 2 := f“Δ Γ.
  ∀ q, q ∈ Δ ↔ ∃ p ∈ Γ, !internalSetSyntacticShift.dfn q p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance internalSetSyntacticShift.defined :
    ℒₛₑₜ-function₁[V] internalSetSyntacticShift via internalSetSyntacticShift.dfn :=
  ⟨fun v ↦ by simp [internalSetSyntacticShift.dfn, internalSetSyntacticShift,
    internalSetSubst, internalSetSubstAt, isEmpty_iff_eq_empty, zero_def]⟩

instance internalSetSyntacticFree.defined :
    ℒₛₑₜ-function₁[V] internalSetSyntacticFree via internalSetSyntacticFree.dfn :=
  ⟨fun v ↦ by simp [internalSetSyntacticFree.dfn, internalSetSyntacticFree,
    internalSetSubst, internalSetSubstAt, isEmpty_iff_eq_empty, zero_def]⟩

instance internalSetSyntacticSubst.defined :
    ℒₛₑₜ-function₂[V] internalSetSyntacticSubst via internalSetSyntacticSubst.dfn :=
  ⟨fun v ↦ by simp [internalSetSyntacticSubst.dfn, internalSetSyntacticSubst,
    internalSetSubst, internalSetSubstAt, isEmpty_iff_eq_empty, zero_def]⟩

instance internalSetShiftSequent.defined :
    ℒₛₑₜ-function₁[V] internalSetShiftSequent via internalSetShiftSequent.dfn :=
  ⟨fun v ↦ by
    simp [internalSetShiftSequent.dfn]
    simp [mem_ext_iff, mem_internalSetShiftSequent]⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitProofs -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A native finite sequence of open sequents, checked by the concrete
Tait rules. The proof domain may be any internal natural number. -/
def IsInternalSetTaitDerivation (T d : V) : Prop :=
  IsFunction d ∧ domain d ∈ (ω : V) ∧
    ∀ i ∈ domain d, IsInternalSetTaitRule T (internalSetProofPrefix d i) (d ‘ i)

instance IsInternalSetTaitDerivation.definable :
    ℒₛₑₜ-relation[V] IsInternalSetTaitDerivation := by
  unfold IsInternalSetTaitDerivation
  zdef

def InternalSetTaitProvable (T Γ : V) : Prop :=
  ∃ d, IsInternalSetTaitDerivation T d ∧ Γ ∈ range d

instance InternalSetTaitProvable.definable : ℒₛₑₜ-relation[V] InternalSetTaitProvable := by
  unfold InternalSetTaitProvable
  zdef

/-- Consistency means that the empty sequent has no native finite proof.
No assertion identifying T with all native ZF schema instances is made. -/
def InternalSetTaitConsistent (T : V) : Prop :=
  ¬ InternalSetTaitProvable T (∅ : V)

instance InternalSetTaitConsistent.definable : ℒₛₑₜ-predicate[V] InternalSetTaitConsistent := by
  unfold InternalSetTaitConsistent
  zdef

theorem IsInternalSetTaitDerivation.isFunction {T d : V}
    (hd : IsInternalSetTaitDerivation T d) : IsFunction d := hd.1

theorem IsInternalSetTaitDerivation.domain_mem_omega {T d : V}
    (hd : IsInternalSetTaitDerivation T d) : domain d ∈ (ω : V) := hd.2.1

theorem IsInternalSetTaitDerivation.step {T d i : V}
    (hd : IsInternalSetTaitDerivation T d) (hi : i ∈ domain d) :
    IsInternalSetTaitRule T (internalSetProofPrefix d i) (d ‘ i) := hd.2.2 i hi

theorem IsInternalSetTaitDerivation.sequents {T d Γ : V}
    (hd : IsInternalSetTaitDerivation T d) (hΓ : Γ ∈ range d) :
    IsInternalSetSequent Γ := by
  obtain ⟨i, hiΓ⟩ := mem_range_iff.mp hΓ
  have heq := value_eq_of_kpair_mem hd.1.mem_function hiΓ
  exact heq ▸ (hd.step (mem_domain_of_kpair_mem hiΓ)).sequent

theorem isInternalSetTaitDerivation_empty (T : V) :
    IsInternalSetTaitDerivation T (∅ : V) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · simpa only [domain_empty, zero_def] using (zero_mem_ω (V := V))
  · intro i hi
    exact (not_mem_empty (by simpa only [domain_empty] using hi)).elim

/-- Native omega induction gives soundness at every proof line. This
does not induct externally on an allegedly finite proof certificate. -/
theorem IsInternalSetTaitDerivation.sound_at {A T d : V}
    (hd : IsInternalSetTaitDerivation T d)
    (hT : InternalSetOpenModelsTheory A T) :
    ∀ i ∈ domain d, InternalSetSequentValid A (d ‘ i) := by
  have hAll : ∀ n ∈ (ω : V), ∀ i ∈ domain d, i ∈ n →
      InternalSetSequentValid A (d ‘ i) := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ i ∈ domain d, i ∈ n → InternalSetSequentValid A (d ‘ i))
      (by zdef)
    · intro i _ hi
      exact (not_mem_empty (by simpa only [zero_def] using hi)).elim
    · intro n _hn ih i hi hiSucc
      rcases mem_succ_iff.mp hiSucc with rfl | hiN
      · apply (hd.step hi).sound hT
        intro Γ hΓ
        obtain ⟨j, hjΓ⟩ := mem_range_iff.mp hΓ
        obtain ⟨hjD, hjN⟩ := kpair_mem_restrict_iff.mp hjΓ
        have ht := ih j (mem_domain_of_kpair_mem hjD) hjN
        exact (value_eq_of_kpair_mem hd.1.mem_function hjD) ▸ ht
      · exact ih i hi hiN
  intro i hi
  exact hAll (domain d) hd.domain_mem_omega i hi hi

theorem IsInternalSetTaitDerivation.sound {A T d Γ : V}
    (hd : IsInternalSetTaitDerivation T d)
    (hT : InternalSetOpenModelsTheory A T) (hΓ : Γ ∈ range d) :
    InternalSetSequentValid A Γ := by
  obtain ⟨i, hiΓ⟩ := mem_range_iff.mp hΓ
  exact (value_eq_of_kpair_mem hd.1.mem_function hiΓ) ▸
    hd.sound_at hT i (mem_domain_of_kpair_mem hiΓ)

theorem InternalSetTaitProvable.sequent {T Γ : V}
    (h : InternalSetTaitProvable T Γ) : IsInternalSetSequent Γ := by
  obtain ⟨d, hd, hΓ⟩ := h
  exact hd.sequents hΓ

theorem InternalSetTaitProvable.sound {A T Γ : V}
    (h : InternalSetTaitProvable T Γ) (hT : InternalSetOpenModelsTheory A T) :
    InternalSetSequentValid A Γ := by
  obtain ⟨d, hd, hΓ⟩ := h
  exact hd.sound hT hΓ

/-- A nonempty native model of the supplied open theory rules out every
internally finite Tait proof of the empty sequent. -/
theorem internalSetTaitConsistent_of_model {A T : V}
    (hA : IsNonempty A) (hT : InternalSetOpenModelsTheory A T) :
    InternalSetTaitConsistent T :=
  fun h ↦ not_internalSetSequentValid_empty hA (h.sound hT)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitRuleQuotation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "qf" => SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
  SetSyntaxQuotation.setRelCode (SetSyntaxQuotation.natCode (V := V))
local notation "qt" => SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode
  (SetSyntaxQuotation.natCode (V := V))
local notation "qs" => quoteInternalSetSequent (V := V)

private theorem quoted_member {Γ : Finset (Proposition ℒₛₑₜ)}
    {φ : Proposition ℒₛₑₜ} (hφ : φ ∈ Γ) : qf φ ∈ qs Γ :=
  mem_quoteInternalSetSequent.mpr ⟨φ, hφ, rfl⟩

/-- Native sequent shift agrees exactly with image under external
free-variable shift. No graph for an arbitrary external map is selected. -/
theorem internalSetShiftSequent_quoteInternalSetSequent
    (Γ : Finset (Proposition ℒₛₑₜ)) :
    internalSetShiftSequent (qs Γ) = qs (Γ.image Rewriting.shift) := by
  classical
  ext q
  rw [mem_internalSetShiftSequent, mem_quoteInternalSetSequent]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := mem_quoteInternalSetSequent.mp hp
    exact ⟨Rewriting.shift φ, Finset.mem_image.mpr ⟨φ, hφ, rfl⟩,
      internalSetSyntacticShift_quoteFormula φ⟩
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hψ
    exact ⟨qf φ, quoted_member hφ, (internalSetSyntacticShift_quoteFormula φ).symm⟩

namespace IsInternalSetTaitRule

/-- Local quotation of the external closed-sequent rule. -/
theorem quote_closed {T H : V} {Γ : Finset (Proposition ℒₛₑₜ)}
    {φ : Proposition ℒₛₑₜ} (hφ : φ ∈ Γ) (hNeg : ∼φ ∈ Γ) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, Or.inl ⟨qf φ, quoted_member hφ, ?_⟩⟩
  rw [internalSetNeg_quoteFormula]
  exact quoted_member hNeg

/-- The native axiom membership is explicit. This does not assert a
correspondence between any unspecified external and native theories. -/
theorem quote_axm {T H : V} {Γ : Finset (Proposition ℒₛₑₜ)}
    {φ : Proposition ℒₛₑₜ} (hφ : φ ∈ Γ) (hT : qf φ ∈ T) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; left
  exact ⟨qf φ, quoted_member hφ, hT⟩

theorem quote_verum {T H : V} {Γ : Finset (Proposition ℒₛₑₜ)}
    (hTop : (⊤ : Proposition ℒₛₑₜ) ∈ Γ) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; right; left
  exact quoted_member hTop

theorem quote_and {T H : V} {Γ : Finset (Proposition ℒₛₑₜ)}
    {φ ψ : Proposition ℒₛₑₜ} (hAnd : φ ⋏ ψ ∈ Γ)
    (hφ : qs (insert φ Γ) ∈ H) (hψ : qs (insert ψ Γ) ∈ H) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; right; right; left
  exact ⟨qf φ, qf ψ, quoted_member hAnd,
    by simpa only [quoteInternalSetSequent_insert] using hφ,
    by simpa only [quoteInternalSetSequent_insert] using hψ⟩

theorem quote_or {T H : V} {Γ : Finset (Proposition ℒₛₑₜ)}
    {φ ψ : Proposition ℒₛₑₜ} (hOr : φ ⋎ ψ ∈ Γ)
    (hPrem : qs (insert φ (insert ψ Γ)) ∈ H) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; right; right; right; left
  exact ⟨qf φ, qf ψ, quoted_member hOr,
    by simpa only [quoteInternalSetSequent_insert] using hPrem⟩

/-- The eigenvariable premise shifts the whole context and opens the
bound variable, exactly as external LK2.Derivation.all does. -/
theorem quote_all {T H : V} {Γ : Finset (Proposition ℒₛₑₜ)}
    {φ : Semiproposition ℒₛₑₜ 1} (hAll : ∀¹ φ ∈ Γ)
    (hPrem : qs (insert (Rewriting.free φ) (Γ.image Rewriting.shift)) ∈ H) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; right; right; right; right; left
  refine ⟨qf φ, quoted_member hAll, ?_⟩
  have hFree : internalSetSyntacticFree (qf φ) = qf (Rewriting.free φ) :=
    internalSetSyntacticFree_quoteFormula φ
  rw [hFree, internalSetShiftSequent_quoteInternalSetSequent]
  simpa only [quoteInternalSetSequent_insert] using hPrem

theorem quote_exs {T H : V} {Γ : Finset (Proposition ℒₛₑₜ)}
    {φ : Semiproposition ℒₛₑₜ 1} (t : SyntacticTerm ℒₛₑₜ)
    (hExs : ∃¹ φ ∈ Γ) (hPrem : qs (insert (φ/[t]) Γ) ∈ H) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; right; right; right; right; right; left
  refine ⟨qf φ, qt t, quoted_member hExs,
    IsInternalSetTerm.quoteTerm SetSyntaxQuotation.natCode (fun i ↦ ofNat_mem_ω i) t, ?_⟩
  have hSubst : internalSetSyntacticSubst (qt t) (qf φ) = qf (φ/[t]) :=
    internalSetSyntacticSubst_quoteFormula t φ
  rw [hSubst]
  simpa only [quoteInternalSetSequent_insert] using hPrem

theorem quote_wk {T H : V} {Γ Δ : Finset (Proposition ℒₛₑₜ)}
    (hPrem : qs Δ ∈ H) (hSubset : Δ ⊆ Γ) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; right; right; right; right; right; right; left
  refine ⟨qs Δ, hPrem, ?_⟩
  intro p hp
  obtain ⟨φ, hφ, rfl⟩ := mem_quoteInternalSetSequent.mp hp
  exact quoted_member (hSubset hφ)

theorem quote_shift {T H : V} (Γ : Finset (Proposition ℒₛₑₜ))
    (hPrem : qs Γ ∈ H) :
    IsInternalSetTaitRule T H (qs (Γ.image Rewriting.shift)) := by
  refine ⟨quoteInternalSetSequent_isSequent _, ?_⟩
  right; right; right; right; right; right; right; right; left
  exact ⟨qs Γ, hPrem, quoteInternalSetSequent_isSequent Γ,
    (internalSetShiftSequent_quoteInternalSetSequent Γ).symm⟩

theorem quote_cut {T H : V} {Γ : Finset (Proposition ℒₛₑₜ)}
    (φ : Proposition ℒₛₑₜ)
    (hPos : qs (insert φ Γ) ∈ H) (hNeg : qs (insert (∼φ) Γ) ∈ H) :
    IsInternalSetTaitRule T H (qs Γ) := by
  refine ⟨quoteInternalSetSequent_isSequent Γ, ?_⟩
  right; right; right; right; right; right; right; right; right
  exact ⟨qf φ,
    IsInternalSetFormula.quoteFormula SetSyntaxQuotation.natCode (fun i ↦ ofNat_mem_ω i) φ,
    by simpa only [quoteInternalSetSequent_insert] using hPos,
    by simpa only [quoteInternalSetSequent_insert, internalSetNeg_quoteFormula] using hNeg⟩

end IsInternalSetTaitRule
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFormulaTemplate -/

namespace FFL.FirstOrder.SetTheory
section
/-- A finite formula pattern with a distinguished n-ary formula parameter.
The pattern is external and fixed, but its parameter will be an arbitrary
native formula code. A hole specifies only a finite bound-variable tuple. -/
inductive InternalSetFormulaTemplate (n : ℕ) : ℕ → Type where
  | rel {m} (r : (ℒₛₑₜ).Rel 2) (i j : Fin m) : InternalSetFormulaTemplate n m
  | hole {m} (σ : Fin n → Fin m) : InternalSetFormulaTemplate n m
  | neg {m} : InternalSetFormulaTemplate n m → InternalSetFormulaTemplate n m
  | and {m} : InternalSetFormulaTemplate n m → InternalSetFormulaTemplate n m →
      InternalSetFormulaTemplate n m
  | or {m} : InternalSetFormulaTemplate n m → InternalSetFormulaTemplate n m →
      InternalSetFormulaTemplate n m
  | all {m} : InternalSetFormulaTemplate n (m + 1) → InternalSetFormulaTemplate n m
  | exs {m} : InternalSetFormulaTemplate n (m + 1) → InternalSetFormulaTemplate n m

namespace InternalSetFormulaTemplate

def imp {n m} (a b : InternalSetFormulaTemplate n m) : InternalSetFormulaTemplate n m :=
  .or (.neg a) b

def iff {n m} (a b : InternalSetFormulaTemplate n m) : InternalSetFormulaTemplate n m :=
  .and (imp a b) (imp b a)

/-- Instantiate a pattern in the existing external syntax. -/
def instantiate {n : ℕ} : {m : ℕ} → InternalSetFormulaTemplate n m →
    Semiproposition ℒₛₑₜ n → Semiproposition ℒₛₑₜ m
  | _, .rel r i j, _ => .rel r ![#i, #j]
  | _, .hole σ, φ => Rew.subst (fun i ↦ #(σ i)) ▹ φ
  | _, .neg a, φ => ∼(a.instantiate φ)
  | _, .and a b, φ => a.instantiate φ ⋏ b.instantiate φ
  | _, .or a b, φ => a.instantiate φ ⋎ b.instantiate φ
  | _, .all a, φ => ∀¹ (a.instantiate φ)
  | _, .exs a, φ => ∃¹ (a.instantiate φ)

/-- One fixed output-first graph formula for each finite pattern. -/
def dfn {n : ℕ} : {m : ℕ} → InternalSetFormulaTemplate n m → Semisentence ℒₛₑₜ 2
  | _, .rel r i j => f“y p. !internalSetRel.dfn y
      (!((setRelCodeExpr 2 r).name))
      (!internalSetBvar.dfn (!((SetCodeExpr.nat i.val).name)))
      (!internalSetBvar.dfn (!((SetCodeExpr.nat j.val).name)))”
  | _, .hole σ => internalSetBoundRename.dfn σ
  | _, .neg a => f“y p. !internalSetNeg.dfn y (!(dfn a) p)”
  | _, .and a b => f“y p. !internalSetAnd.dfn y (!(dfn a) p) (!(dfn b) p)”
  | _, .or a b => f“y p. !internalSetOr.dfn y (!(dfn a) p) (!(dfn b) p)”
  | _, .all a => f“y p. !internalSetAll.dfn y (!(dfn a) p)”
  | _, .exs a => f“y p. !internalSetExs.dfn y (!(dfn a) p)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A total native operation on the supplied code, including malformed
inputs. Its uniformity does not depend on quotation of that input. -/
noncomputable def nativeValue {n : ℕ} : {m : ℕ} → InternalSetFormulaTemplate n m → V → V
  | _, .rel r i j, _ => internalSetRel (SetSyntaxQuotation.setRelCode 2 r)
      (internalSetBvar (i.val : V)) (internalSetBvar (j.val : V))
  | _, .hole σ, p => internalSetBoundRename σ p
  | _, .neg a, p => internalSetNeg (a.nativeValue p)
  | _, .and a b, p => internalSetAnd (a.nativeValue p) (b.nativeValue p)
  | _, .or a b, p => internalSetOr (a.nativeValue p) (b.nativeValue p)
  | _, .all a, p => internalSetAll (a.nativeValue p)
  | _, .exs a, p => internalSetExs (a.nativeValue p)

instance defined {n m} (a : InternalSetFormulaTemplate n m) :
    ℒₛₑₜ-function₁[V] a.nativeValue via a.dfn := by
  induction a with
  | rel r i j =>
    exact ⟨fun v ↦ by simp [dfn, nativeValue]⟩
  | hole σ => exact internalSetBoundRename.defined σ
  | neg a ih =>
    have := ih
    exact ⟨fun v ↦ by simp [dfn, nativeValue]⟩
  | and a b iha ihb =>
    have := iha
    have := ihb
    exact ⟨fun v ↦ by simp [dfn, nativeValue]⟩
  | or a b iha ihb =>
    have := iha
    have := ihb
    exact ⟨fun v ↦ by simp [dfn, nativeValue]⟩
  | all a ih =>
    have := ih
    exact ⟨fun v ↦ by simp [dfn, nativeValue]⟩
  | exs a ih =>
    have := ih
    exact ⟨fun v ↦ by simp [dfn, nativeValue]⟩

instance definable {n m} (a : InternalSetFormulaTemplate n m) :
    ℒₛₑₜ-function₁[V] a.nativeValue := (defined a).to_definable

/-- Grammar preservation for an arbitrary native source code. -/
theorem formula {n m} (a : InternalSetFormulaTemplate n m) {p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    IsInternalSetFormula (ω : V) (m : V) (a.nativeValue p) := by
  induction a with
  | @rel m r i j =>
    apply isInternalSetFormula_rel_iff.mpr
    refine ⟨ofNat_mem_ω m, ?_, ?_, ?_⟩
    · cases r <;> simp [SetSyntaxQuotation.setRelCode]
    · exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω m,
        (SetSyntaxQuotation.natCode_mem_iff i.val m).mpr i.isLt⟩
    · exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω m,
        (SetSyntaxQuotation.natCode_mem_iff j.val m).mpr j.isLt⟩
  | hole σ => exact hp.boundRename σ
  | neg a ih => exact ih.neg
  | and a b iha ihb => exact isInternalSetFormula_and_iff.mpr ⟨iha, ihb⟩
  | or a b iha ihb => exact isInternalSetFormula_or_iff.mpr ⟨iha, ihb⟩
  | @all m a ih =>
    exact isInternalSetFormula_all_iff.mpr
      ⟨ofNat_mem_ω m, by simpa only [num_succ_def] using ih⟩
  | @exs m a ih =>
    exact isInternalSetFormula_exs_iff.mpr
      ⟨ofNat_mem_ω m, by simpa only [num_succ_def] using ih⟩

/-- The native operation agrees literally with external instantiation.
External induction is used only for the fixed template, not for p. -/
theorem quoteFormula {n m} (a : InternalSetFormulaTemplate n m)
    (φ : Semiproposition ℒₛₑₜ n) :
    a.nativeValue (V := V) (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode φ) =
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode (a.instantiate φ) := by
  induction a with
  | rel r i j => simp [nativeValue, instantiate, internalSetRel, internalSetBvar]
  | hole σ => exact internalSetBoundRename_quoteFormula σ φ
  | neg a ih =>
    simp only [nativeValue, instantiate, ih, internalSetNeg_quoteFormula]
  | and a b iha ihb => simp only [nativeValue, instantiate, quoteSetFormula_and, iha, ihb]
  | or a b iha ihb => simp only [nativeValue, instantiate, quoteSetFormula_or, iha, ihb]
  | all a ih => simp only [nativeValue, instantiate, quoteSetFormula_all, ih]
  | exs a ih => simp only [nativeValue, instantiate, quoteSetFormula_exs, ih]

end InternalSetFormulaTemplate
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetClosedBoundRenameComposition -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem empty_term_map (X n : V) :
    (∅ : V) ∈ internalSetTerms X n ^ (∅ : V) :=
  (IsInternalAssignment.empty (internalSetTerms X n)).2

/-- Fixed external renaming templates compose literally on arbitrary
native closed formula codes. Only the finite tuple maps are checked at
external indices; the formula itself is handled by native induction. -/
theorem internalSetClosedBoundRename_comp {n m l : ℕ}
    (σ : Fin n → Fin m) (τ : Fin m → Fin l) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (n : V) p) :
    internalSetClosedBoundRename τ (internalSetClosedBoundRename σ p) =
      internalSetClosedBoundRename (τ ∘ σ) p := by
  have hCompose : InternalSetSubstMapsComposeOn
      (∅ : V) (n : V) ∅ (m : V) (internalSetClosedBoundRenamingMap σ) ∅ ∅
      ∅ (l : V) (internalSetClosedBoundRenamingMap τ) ∅ ∅
      (l : V) (internalSetClosedBoundRenamingMap (τ ∘ σ)) ∅ ∅ := by
    refine ⟨ofNat_mem_ω m,ofNat_mem_ω l,ofNat_mem_ω l,
      internalSetClosedBoundRenamingMap_mem_function σ,empty_term_map _ _,
      internalSetClosedBoundRenamingMap_mem_function τ,empty_term_map _ _,
      internalSetClosedBoundRenamingMap_mem_function (τ ∘ σ),empty_term_map _ _,
      empty_subset _,empty_subset _,empty_subset _,?_,?_⟩
    · intro i hi
      obtain ⟨a,rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
      rw [internalSetClosedBoundRenamingMap_value σ a,internalSetTermSubst_bvar,
        internalSetClosedBoundRenamingMap_value τ (σ a),
        internalSetClosedBoundRenamingMap_value (τ ∘ σ) a]
      rfl
    · intro x hx
      exact (not_mem_empty hx).elim
  exact internalSetSubst_comp hp hCompose

/-- Identity of a closed finite renaming is a native syntax identity,
not merely equivalence of evaluations and not a quotation restriction. -/
theorem internalSetClosedBoundRename_id {n : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (n : V) p) :
    internalSetClosedBoundRename (id : Fin n → Fin n) p = p := by
  have hFix : InternalSetSubstMapsFixOn (∅ : V) (n : V) ∅ (n : V)
      (internalSetClosedBoundRenamingMap (id : Fin n → Fin n)) ∅ ∅ := by
    refine ⟨ofNat_mem_ω n,internalSetClosedBoundRenamingMap_mem_function id,
      empty_term_map _ _,empty_subset _,?_,?_⟩
    · intro i hi
      obtain ⟨a,rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
      exact internalSetClosedBoundRenamingMap_value id a
    · intro x hx
      exact (not_mem_empty hx).elim
  exact internalSetSubst_eq_self hp hFix
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetClosedGraphCallSemantics -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native assignments at one fixed external finite arity are determined
by their values at its finite ordinal indices. -/
theorem IsInternalAssignment.ext_fin {A v w : V} {n : ℕ}
    (hv : IsInternalAssignment A (n : V) v) (hw : IsInternalAssignment A (n : V) w)
    (h : ∀ i : Fin n, v ‘ ((i : ℕ) : V) = w ‘ ((i : ℕ) : V)) : v = w := by
  have := hw.isFunction
  apply function_ext hv.2 hw.2
  intro x hx y _hy hxy
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin n x).mp hx
  apply (IsFunction.value_eq_iff_kpair_mem (hw.domain_eq.symm ▸ hx)).mp
  exact (h i).symm.trans (value_eq_of_kpair_mem hv.2 hxy)

theorem IsInternalAssignment.value_mem_fin {A v : V} {n : ℕ}
    (hv : IsInternalAssignment A (n : V) v) (i : Fin n) : v ‘ ((i : ℕ) : V) ∈ A :=
  range_subset_of_mem_function hv.2 _
    (value_mem_range hv.2 ((mem_natCast_iff_exists_fin n _).mpr ⟨i, rfl⟩))

theorem quoteInternalAssignment_value_fin {A : V} {n : ℕ} (e : Fin n → V)
    (he : ∀ i, e i ∈ A) (i : Fin n) :
    (quoteInternalAssignment A e) ‘ ((i : ℕ) : V) = e i :=
  quoteInternalAssignment_value e he i

/-- This eta law names only a finite tuple, never an external infinite map. -/
theorem quoteInternalAssignment_eta {A v : V} {n : ℕ}
    (hv : IsInternalAssignment A (n : V) v) :
    quoteInternalAssignment A (fun i : Fin n ↦ v ‘ ((i : ℕ) : V)) = v := by
  apply (quoteInternalAssignment_valid _ hv.value_mem_fin).ext_fin hv
  intro i
  exact quoteInternalAssignment_value _ hv.value_mem_fin i

/-- Closed fixed-formula quotation, with its native finite assignment
explicit. The carrier may be empty. -/
theorem internalSetEval_quoteSetSemisentence_iff (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (e : Fin n → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A (∅ : V) (∅ : V) (quoteInternalAssignment A e)
      (SetSyntaxQuotation.quoteSetSemisentence φ) ↔ evalInSet A e Empty.elim φ :=
  internalSetEval_quoteFormula_iff Empty.elim (fun x ↦ nomatch x)
    A ∅ Empty.elim (fun x ↦ nomatch x) φ e he

theorem internalSetSubstitutionValues_closedBoundRenamingMap {A v : V} {n m : ℕ}
    (σ : Fin n → Fin m) (hv : IsInternalAssignment A (m : V) v) :
    internalSetSubstitutionValues A (∅ : V) v (internalSetClosedBoundRenamingMap σ) =
      quoteInternalAssignment A (fun i ↦ v ‘ ((σ i).val : V)) := by
  have hs := internalSetClosedBoundRenamingMap_mem_function (V := V) σ
  have he := (IsInternalAssignment.empty A).2
  apply (internalSetSubstitutionValues_assignment (ofNat_mem_ω n) hs he hv).ext_fin
    (quoteInternalAssignment_valid _ (fun i ↦ hv.value_mem_fin (σ i)))
  intro i
  rw [internalSetSubstitutionValues_value hs he hv
    ((mem_natCast_iff_exists_fin n _).mpr ⟨i, rfl⟩),
    internalSetClosedBoundRenamingMap_value σ i, internalSetTermValue_bvar]
  exact (quoteInternalAssignment_value _ (fun i ↦ hv.value_mem_fin (σ i)) i).symm

/-- Closed renaming semantics applies to arbitrary native formula codes. -/
theorem internalSetEval_closedBoundRename {A p v : V} {n m : ℕ}
    (σ : Fin n → Fin m) (hp : IsInternalSetFormula (∅ : V) (n : V) p)
    (hv : IsInternalAssignment A (m : V) v) :
    InternalSetEval A (∅ : V) (∅ : V) v (internalSetClosedBoundRename σ p) ↔
      InternalSetEval A (∅ : V) (∅ : V)
        (quoteInternalAssignment A (fun i ↦ v ‘ ((σ i).val : V))) p := by
  unfold internalSetClosedBoundRename
  rw [internalSetEval_subst hp (ofNat_mem_ω m)
    (internalSetClosedBoundRenamingMap_mem_function σ)
    (IsInternalAssignment.empty (internalSetTerms (∅ : V) (m : V))).2
    (IsInternalAssignment.empty A).2 hv,
    internalSetSubstitutionValues_empty, internalSetSubstitutionValues_closedBoundRenamingMap σ hv]

/-- Semantics of a fixed finite number of native universal quantifiers.
The quantified formula itself remains an arbitrary native code. -/
theorem internalSetEval_allClosure_partial {A X ε p : V} {m n : ℕ}
    (hp : IsInternalSetFormula X ((m + n : ℕ) : V) p)
    (e : Fin m → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A X ε (quoteInternalAssignment A e) (internalSetAllClosure p (n : V)) ↔
      ∀ w : Fin (m + n) → V, (∀ i, w i ∈ A) →
        (∀ i : Fin m, w (i.addNat n) = e i) →
        InternalSetEval A X ε (quoteInternalAssignment A w) p := by
  induction n generalizing p with
  | zero =>
    rw [cast_zero_def, internalSetAllClosure_zero]
    constructor
    · intro h w _hw hTail
      have hEq : w = e := funext (fun i ↦ hTail i)
      simpa only [hEq] using h
    · intro h
      exact h e he (fun _ ↦ rfl)
  | succ n ih =>
    rw [num_succ_def, internalSetAllClosure_succ_commute _ (ofNat_mem_ω n)]
    have hpAll : IsInternalSetFormula X ((m + n : ℕ) : V) (internalSetAll p) :=
      isInternalSetFormula_all_iff.mpr
        ⟨ofNat_mem_ω (m + n), by simpa only [Nat.add_succ, num_succ_def] using hp⟩
    rw [ih hpAll]
    constructor
    · intro h w hw hTail
      let u : Fin (m + n) → V := fun i ↦ w i.succ
      have hu : ∀ i, u i ∈ A := fun i ↦ hw i.succ
      have hTailU : ∀ i : Fin m, u (i.addNat n) = e i := fun i ↦ hTail i
      have hEvery := (internalSetEval_all (quoteInternalAssignment_valid u hu)
        (by simpa only [Nat.add_succ, num_succ_def] using hp)).mp (h u hu hTailU)
      have hCons : (w 0 :> u) = w := by
        funext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      simpa only [← quoteInternalAssignment_cons, hCons] using hEvery (w 0) (hw 0)
    · intro h u hu hTail
      apply (internalSetEval_all (quoteInternalAssignment_valid u hu)
        (by simpa only [Nat.add_succ, num_succ_def] using hp)).mpr
      intro a ha
      have hAU : ∀ i, (a :> u) i ∈ A := by
        intro i
        exact Fin.cases ha (fun j ↦ hu j) i
      have h := h (a :> u) hAU (fun i ↦ hTail i)
      rw [quoteInternalAssignment_cons] at h
      exact h

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem evalInSet_conj {A : V} {k n : ℕ} (e : Fin k → V)
    (φ : Fin n → Semisentence ℒₛₑₜ k) :
    evalInSet A e Empty.elim (Matrix.conj φ) ↔ ∀ i, evalInSet A e Empty.elim (φ i) := by
  induction n with
  | zero => simp [Matrix.conj, evalInSet_verum_iff]
  | succ n ih => simp [Matrix.conj, evalInSet_and_iff, ih, Fin.forall_fin_succ, Matrix.vecTail]

theorem internalSetEval_closedGraphGuard {A : V} {n m : ℕ}
    (σ : Fin n → Fin m) (w : Fin (m + n) → V) (hw : ∀ i, w i ∈ A) :
    InternalSetEval A (∅ : V) (∅ : V) (quoteInternalAssignment A w)
      (SetSyntaxQuotation.quoteSetSemisentence (internalSetClosedGraphGuard σ)) ↔
      ∀ i : Fin n, w (i.addCast m) = w ((σ i).addNat n) := by
  rw [internalSetEval_quoteSetSemisentence_iff A _ w hw]
  have hGuard : internalSetClosedGraphGuard σ = Matrix.conj (fun i : Fin n ↦
      (Semiformula.rel Language.Eq.eq ![#(i.addCast m), #((σ i).addNat n)] :
        Semisentence ℒₛₑₜ (m + n))) := by
    unfold internalSetClosedGraphGuard
    congr 1
    funext i
    simp [Rewriting.subst, Semiformula.Operator.eq_def]
  rw [hGuard, evalInSet_conj]
  simp only [evalInSet_rel_iff]
  rfl

/-- Exact graph-call semantics for arbitrary native formulas and native
assignments at the fixed external arities, including source arity zero. -/
theorem internalSetEval_closedGraphCall {A p v : V} {n m : ℕ}
    (σ : Fin n → Fin m) (hp : IsInternalSetFormula (∅ : V) (n : V) p)
    (hv : IsInternalAssignment A (m : V) v) :
    InternalSetEval A (∅ : V) (∅ : V) v (internalSetClosedGraphCall σ p) ↔
      InternalSetEval A (∅ : V) (∅ : V)
        (quoteInternalAssignment A (fun i ↦ v ‘ ((σ i).val : V))) p := by
  let e : Fin m → V := fun i ↦ v ‘ ((i : ℕ) : V)
  have he : ∀ i, e i ∈ A := hv.value_mem_fin
  have hη : quoteInternalAssignment A e = v := quoteInternalAssignment_eta hv
  rw [← hη]
  simp only [quoteInternalAssignment_value_fin e he]
  have hGuard := isInternalSetFormula_quoteSetSemisentence (∅ : V) (internalSetClosedGraphGuard σ)
  have hRename := hp.closedBoundRename (fun i : Fin n ↦ i.addCast m)
  unfold internalSetClosedGraphCall
  rw [internalSetEval_allClosure_partial (hGuard.imp hRename) e he]
  have hReduce (w : Fin (m + n) → V) (hw : ∀ i, w i ∈ A) :
      InternalSetEval A (∅ : V) (∅ : V) (quoteInternalAssignment A w)
        (internalSetImp (SetSyntaxQuotation.quoteSetSemisentence (internalSetClosedGraphGuard σ))
          (internalSetClosedBoundRename (fun i : Fin n ↦ i.addCast m) p)) ↔
      ((∀ i : Fin n, w (i.addCast m) = w ((σ i).addNat n)) →
        InternalSetEval A (∅ : V) (∅ : V)
          (quoteInternalAssignment A (fun i : Fin n ↦ w (i.addCast m))) p) := by
    rw [internalSetEval_imp (quoteInternalAssignment_valid w hw) hGuard hRename,
      internalSetEval_closedGraphGuard σ w hw,
      internalSetEval_closedBoundRename _ hp (quoteInternalAssignment_valid w hw)]
    simp only [quoteInternalAssignment_value_fin w hw]
  constructor
  · intro h
    let w : Fin (m + n) → V := Matrix.vecAppend (Nat.add_comm m n) (fun i ↦ e (σ i)) e
    have hFront : ∀ i : Fin n, w (i.addCast m) = e (σ i) := by
      intro i
      simp [w, Matrix.vecAppend_eq_ite, i.isLt]
    have hTail : ∀ i : Fin m, w (i.addNat n) = e i := by
      intro i
      simp [w, Matrix.vecAppend_eq_ite]
    have hw : ∀ i, w i ∈ A := by
      intro i
      simp only [w, Matrix.vecAppend_eq_ite]
      split_ifs <;> exact he _
    have ht := (hReduce w hw).mp (h w hw hTail)
      (fun i ↦ (hFront i).trans (hTail (σ i)).symm)
    have hVals : (fun i : Fin n ↦ w (i.addCast m)) = (fun i ↦ e (σ i)) := funext hFront
    simpa only [hVals] using ht
  · intro h w hw hTail
    apply (hReduce w hw).mpr
    intro hGuardW
    have hVals : (fun i : Fin n ↦ w (i.addCast m)) = (fun i ↦ e (σ i)) :=
      funext (fun i ↦ (hGuardW i).trans (hTail (σ i)))
    simpa only [hVals] using h

/-- The exact call law in finite-tuple notation. Only the fixed finite
tuple is quoted; the formula code p need not be an external quotation. -/
theorem internalSetEval_closedGraphCall_quoteAssignment {A p : V} {n m : ℕ}
    (σ : Fin n → Fin m) (hp : IsInternalSetFormula (∅ : V) (n : V) p)
    (e : Fin m → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A (∅ : V) (∅ : V) (quoteInternalAssignment A e)
      (internalSetClosedGraphCall σ p) ↔
      InternalSetEval A (∅ : V) (∅ : V)
        (quoteInternalAssignment A (fun i ↦ e (σ i))) p := by
  rw [internalSetEval_closedGraphCall σ hp (quoteInternalAssignment_valid e he)]
  simp only [quoteInternalAssignment_value_fin e he]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetClosedGraphCallSubstitution -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem internalSetTermShift_eq_self_of_zero {X t : V}
    (ht : IsInternalSetTerm X (0 : V) t) : internalSetTermShift t = t := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨i,_hi,rfl⟩
  · simp only [zero_def,not_mem_empty] at hi
  · exact internalSetTermShift_fvar i

private theorem term_no_bound {X t : V} (ht : IsInternalSetTerm X (0 : V) t) (b f : V) :
    internalSetTermSubst b f t = internalSetTermSubst ∅ f t := by
  apply internalSetTermSubst_eq_of_agree ht
  · intro i hi
    simp only [zero_def,not_mem_empty] at hi
  · intro x _hx
    rfl

/-- The unary guard is literally a one-atom conjunction with its
trailing verum; no semantic simplification of the guard is used. -/
theorem internalSetClosedGraphGuard_unary {m : ℕ} (σ : Fin 1 → Fin m) :
    SetSyntaxQuotation.quoteSetSemisentence (V := V) (internalSetClosedGraphGuard σ) =
      internalSetAnd
        (internalSetRel (0 : V) (internalSetBvar (0 : V))
          (internalSetBvar (succ ((σ 0).val : V)))) internalSetVerum := by
  simp only [internalSetClosedGraphGuard,Matrix.conj]
  rfl

/-- Substituting a tuple after a unary closed renaming agrees exactly
with substitution of the selected native term. The body is arbitrary
native closed unary syntax, not an external quotation. -/
theorem internalSetSubst_closedBoundRename_unary {m : ℕ} (σ : Fin 1 → Fin m)
    {p b : V} (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V)) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedBoundRename σ p) =
      internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p := by
  have hi : ((σ 0).val : V) ∈ (m : V) :=
    (mem_natCast_iff_exists_fin m _).mpr ⟨σ 0,rfl⟩
  have ht : IsInternalSetTerm (ω : V) (0 : V) (b ‘ ((σ 0).val : V)) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  have hCompose : InternalSetSubstMapsComposeOn
      (∅ : V) (1 : V) ∅ (m : V) (internalSetClosedBoundRenamingMap σ) ∅ ∅
      (ω : V) 0 b internalSetFreeIdentityMap ω
      0 (internalSetBoundSingletonMap (b ‘ ((σ 0).val : V))) internalSetFreeIdentityMap ω := by
    refine ⟨ofNat_mem_ω m,zero_mem_ω,zero_mem_ω,
      internalSetClosedBoundRenamingMap_mem_function σ,empty_term_map _ _,hb,
      internalSetFreeIdentityMap_mem_function,internalSetBoundSingletonMap_mem_function ht,
      internalSetFreeIdentityMap_mem_function,empty_subset _,empty_subset _,empty_subset _,?_,?_⟩
    · intro i hi
      have hiZero : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
      subst i
      have hMap := internalSetClosedBoundRenamingMap_value (V := V) σ (0 : Fin 1)
      change (internalSetClosedBoundRenamingMap σ) ‘ (0 : V) =
        internalSetBvar ((σ 0).val : V) at hMap
      rw [hMap,internalSetTermSubst_bvar,internalSetBoundSingletonMap_value]
    · intro x hx
      exact (not_mem_empty hx).elim
  exact internalSetSubst_comp hp hCompose

/-- Free shifting after substituting a native zero-context term into a
closed unary body shifts just that term, literally on native syntax. -/
theorem internalSetSyntacticShift_subst_of_closed {p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticShift (internalSetSyntacticSubst t p) =
      internalSetSyntacticSubst (internalSetTermFreeShift t) p := by
  have hCompose : InternalSetSubstMapsComposeOn
      (∅ : V) (1 : V) (ω : V) 0
      (internalSetBoundSingletonMap t) internalSetFreeIdentityMap ω
      (ω : V) 0 ∅ internalSetFreeShiftMap ω
      0 (internalSetBoundSingletonMap (internalSetTermFreeShift t))
      internalSetFreeIdentityMap ω := by
    refine ⟨zero_mem_ω, zero_mem_ω, zero_mem_ω,
      internalSetBoundSingletonMap_mem_function ht, internalSetFreeIdentityMap_mem_function, ?_,
      internalSetFreeShiftMap_mem_function,
      internalSetBoundSingletonMap_mem_function ht.termFreeShift,
      internalSetFreeIdentityMap_mem_function, empty_subset _, subset_refl _, empty_subset _,
      ?_, ?_⟩
    · simpa only [zero_def] using empty_term_map (ω : V) (0 : V)
    · intro i hi
      have hiZero : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
      subst i
      rw [internalSetBoundSingletonMap_value,internalSetBoundSingletonMap_value]
      rfl
    · intro x hx
      exact (not_mem_empty hx).elim
  exact internalSetSubst_comp hp hCompose

private theorem subst_closed_bound_front {m : ℕ} {p b : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V)) :
    internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V)
        (internalSetClosedBoundRename (fun i : Fin 1 ↦ i.addCast m) p) = p := by
  have hEmpty : (∅ : V) ∈ internalSetTerms (ω : V) (0 : V) ^ (0 : V) := by
    simpa only [zero_def] using empty_term_map (ω : V) (0 : V)
  have hLift := internalSetBoundLift_mem_function (ofNat_mem_ω m) zero_mem_ω hb
  have hLiftEmpty := internalSetBoundLift_mem_function zero_mem_ω zero_mem_ω hEmpty
  have hShift := internalSetShiftMap_mem_function (internalSetFreeIdentityMap_mem_function (V := V))
  have hSucc0 : succ (0 : V) = (1 : V) := by simp [one_def, zero_def, succ]
  have h1 : ((1 : ℕ) : V) = succ (0 : V) := by simp [one_def, zero_def, succ]
  have hCompose : InternalSetSubstMapsComposeOn
      (∅ : V) (1 : V) ∅ ((m + 1 : ℕ) : V)
      (internalSetClosedBoundRenamingMap (fun i : Fin 1 ↦ i.addCast m)) ∅ ∅
      (ω : V) (1 : V) (internalSetBoundLift (ω : V) 0 b)
      (internalSetShiftMap (ω : V) 0 internalSetFreeIdentityMap) ω
      (1 : V) (internalSetBoundLift (ω : V) 0 ∅)
      (internalSetShiftMap (ω : V) 0 internalSetFreeIdentityMap) ω := by
    refine ⟨ofNat_mem_ω (m + 1),ofNat_mem_ω 1,ofNat_mem_ω 1,
      internalSetClosedBoundRenamingMap_mem_function _,empty_term_map _ _,?_,?_,?_,?_,
      empty_subset _,empty_subset _,empty_subset _,?_,?_⟩
    · rw [← hSucc0]; exact hLift
    · rw [← hSucc0]; exact hShift
    · rw [← hSucc0]; exact hLiftEmpty
    · rw [← hSucc0]; exact hShift
    · intro i hi
      have hiZero : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
      subst i
      rw [show (0 : V) = ((0 : Fin 1).val : V) from rfl,
        internalSetClosedBoundRenamingMap_value (fun i : Fin 1 ↦ i.addCast m) 0,
        internalSetTermSubst_bvar]
      exact (internalSetBoundLift_zero (ofNat_mem_ω m) zero_mem_ω hb).trans
        (internalSetBoundLift_zero zero_mem_ω zero_mem_ω hEmpty).symm
    · intro x hx
      exact (not_mem_empty hx).elim
  have hFusion : internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V)
      (internalSetClosedBoundRename (fun i : Fin 1 ↦ i.addCast m) p) =
      internalSetSubstAt (ω : V) 0 ∅ internalSetFreeIdentityMap (1 : V) p := by
    apply internalSetSubstAt_comp (D₁ := (∅ : V)) (D₂ := (ω : V)) (D₃ := (ω : V))
      hp zero_mem_ω (ofNat_mem_ω 1) (ofNat_mem_ω 1)
    rw [h1, internalSetSubstContextAt_succ _ _ _ _ zero_mem_ω,
      internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
      internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
      internalSetSubstContextAt_succ _ _ _ _ zero_mem_ω,
      internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
      internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω]
    simp only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
      internalSetSubstFreeAt_zero, hSucc0]
    exact hCompose
  rw [hFusion]
  apply internalSetSubstAt_eq_self (D := (ω : V)) hp (ofNat_mem_ω 1)
  have hFix : InternalSetSubstMapsFixOn (∅ : V) (1 : V) (ω : V) (1 : V)
      (internalSetBoundLift (ω : V) 0 ∅)
      (internalSetShiftMap (ω : V) 0 internalSetFreeIdentityMap) ω := by
    refine ⟨ofNat_mem_ω 1,?_,?_,empty_subset _,?_,?_⟩
    · rw [← hSucc0]; exact hLiftEmpty
    · rw [← hSucc0]; exact hShift
    · intro i hi
      have hiZero : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
      subst i
      exact internalSetBoundLift_zero zero_mem_ω zero_mem_ω hEmpty
    · intro x hx
      exact (not_mem_empty hx).elim
  rw [h1, internalSetSubstContextAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω]
  simp only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero, hSucc0]
  exact hFix

/-- Literal normalization of a unary graph call under a valid argument
tuple. Bound lifting leaves the zero-context argument's free names
unchanged; free-name shifting occurs only when the resulting binder is opened. -/
theorem internalSetSubst_closedGraphCall_unary {m : ℕ} (σ : Fin 1 → Fin m)
    {p b : V} (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V)) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetClosedGraphCall σ p) =
      internalSetAll (internalSetImp
        (internalSetAnd (internalSetRel (0 : V) (internalSetBvar (0 : V))
          (b ‘ ((σ 0).val : V))) internalSetVerum) p) := by
  have hi : ((σ 0).val : V) ∈ (m : V) :=
    (mem_natCast_iff_exists_fin m _).mpr ⟨σ 0,rfl⟩
  have ht : IsInternalSetTerm (ω : V) (0 : V) (b ‘ ((σ 0).val : V)) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  unfold internalSetClosedGraphCall
  rw [show ((1 : ℕ) : V) = succ 0 from rfl,internalSetAllClosure_succ _ zero_mem_ω,
    internalSetAllClosure_zero,internalSetClosedGraphGuard_unary]
  unfold internalSetSubst internalSetImp
  rw [internalSetSubstAt_all zero_mem_ω,internalSetNeg_and,internalSetNeg_rel,
    internalSetNeg_verum,internalSetSubstAt_or (ω_succ_closed zero_mem_ω),
    internalSetSubstAt_or (ω_succ_closed zero_mem_ω),
    internalSetSubstAt_nrel (ω_succ_closed zero_mem_ω),
    internalSetSubstAt_falsum (ω_succ_closed zero_mem_ω)]
  simp only [internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_zero,internalSetTermSubst_bvar,
    internalSetBoundLift_zero (ofNat_mem_ω m) zero_mem_ω hb,
    internalSetBoundLift_succ (ofNat_mem_ω m) zero_mem_ω hb hi,
    internalSetTermShift_eq_self_of_zero ht]
  have hFront : internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (succ (0 : V))
      (internalSetClosedBoundRename (fun i : Fin 1 ↦ i.addCast m) p) = p := by
    have hSucc0 : succ (0 : V) = (1 : V) := by simp [one_def, zero_def, succ]
    simpa only [hSucc0] using subst_closed_bound_front hp hb
  rw [hFront,internalSetNeg_and,internalSetNeg_rel,internalSetNeg_verum]

/-- The eigenvariable opening of the normalized graph-call body. The
native body need not be a quotation, or even grammatical for this raw identity. -/
theorem internalSetSyntacticFree_unaryGraphBody {p t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticFree (internalSetImp
      (internalSetAnd (internalSetRel (0 : V) (internalSetBvar (0 : V)) t) internalSetVerum) p) =
      internalSetImp
        (internalSetAnd (internalSetRel (0 : V) (internalSetFvar (0 : V))
          (internalSetTermFreeShift t)) internalSetVerum) (internalSetSyntacticFree p) := by
  have hTerm := term_no_bound ht
    (internalSetBoundSingletonMap (internalSetFvar (0 : V))) internalSetFreeShiftMap
  unfold internalSetSyntacticFree internalSetSubst internalSetImp
  simp only [internalSetNeg_and,internalSetNeg_rel,internalSetNeg_verum,
    internalSetSubstAt_or zero_mem_ω,internalSetSubstAt_nrel zero_mem_ω,
    internalSetSubstAt_falsum zero_mem_ω,internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar,internalSetBoundSingletonMap_value,hTerm,internalSetTermFreeShift]

/-- Instantiating the normalized graph-call body substitutes its bound
zero and leaves the old zero-context argument unchanged. -/
theorem internalSetSyntacticSubst_unaryGraphBody (s : V) {p t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticSubst s (internalSetImp
      (internalSetAnd (internalSetRel (0 : V) (internalSetBvar (0 : V)) t) internalSetVerum) p) =
      internalSetImp (internalSetAnd (internalSetRel (0 : V) s t) internalSetVerum)
        (internalSetSyntacticSubst s p) := by
  have hTerm :
      internalSetTermSubst (internalSetBoundSingletonMap s) internalSetFreeIdentityMap t = t :=
    internalSetTermSubst_eq_self ht (by intro i hi; simp only [zero_def,not_mem_empty] at hi)
      (fun _ hx ↦ internalSetFreeIdentityMap_value hx)
  unfold internalSetSyntacticSubst internalSetSubst internalSetImp
  simp only [internalSetNeg_and,internalSetNeg_rel,internalSetNeg_verum,
    internalSetSubstAt_or zero_mem_ω,internalSetSubstAt_nrel zero_mem_ω,
    internalSetSubstAt_falsum zero_mem_ω,internalSetSubstBoundAt_zero,internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar,internalSetBoundSingletonMap_value,hTerm]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetProofSnoc -/

namespace FFL.FirstOrder.SetTheory
section
/-- Total raw end-adjoin operation on a native graph. No assertion that
the supplied graph is a proof or even a function is built into the graph. -/
def internalSetProofSnoc.dfn : Semisentence ℒₛₑₜ 3 := f“e d Γ.
  !insert.dfn e (!kpair.dfn (!domain.dfn d) Γ) d”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def internalSetProofSnoc (d Γ : V) : V :=
  insert ⟨domain d, Γ⟩ₖ d

instance internalSetProofSnoc.defined :
    ℒₛₑₜ-function₂[V] internalSetProofSnoc via internalSetProofSnoc.dfn :=
  ⟨fun v ↦ by simp [internalSetProofSnoc.dfn, internalSetProofSnoc]⟩

instance internalSetProofSnoc.definable :
    ℒₛₑₜ-function₂[V] internalSetProofSnoc := internalSetProofSnoc.defined.to_definable

/-- Foundation makes the new index fresh for every native function;
the domain need not be a natural number for this conclusion. -/
instance internalSetProofSnoc.isFunction (d Γ : V) [IsFunction d] :
    IsFunction (internalSetProofSnoc d Γ) :=
  IsFunction.insert d (domain d) Γ (mem_irrefl (domain d))

@[simp] theorem internalSetProofSnoc_domain (d Γ : V) :
    domain (internalSetProofSnoc d Γ) = succ (domain d) := by
  simp only [internalSetProofSnoc, domain_insert, succ]

@[simp] theorem internalSetProofSnoc_range (d Γ : V) :
    range (internalSetProofSnoc d Γ) = insert Γ (range d) := by
  simp only [internalSetProofSnoc, range_insert]

theorem internalSetProofSnoc_range_eq_union (d Γ : V) :
    range (internalSetProofSnoc d Γ) = range d ∪ {Γ} := by
  rw [internalSetProofSnoc_range]
  ext p
  simp [or_comm]

theorem internalSetProofSnoc_range_subset (d Γ : V) :
    range d ⊆ range (internalSetProofSnoc d Γ) := by
  intro p hp
  simpa only [internalSetProofSnoc_range, mem_insert] using Or.inr hp

theorem internalSetProofSnoc_mem_range_last (d Γ : V) :
    Γ ∈ range (internalSetProofSnoc d Γ) := by
  simp

theorem internalSetProofSnoc_value_old {d Γ i : V} [IsFunction d]
    (hi : i ∈ domain d) :
    (internalSetProofSnoc d Γ) ‘ i = d ‘ i := by
  apply value_eq_of_kpair_mem (IsFunction.mem_function _)
  apply mem_insert.mpr
  exact Or.inr ((IsFunction.value_eq_iff_kpair_mem hi).mp rfl)

theorem internalSetProofSnoc_value_last {d : V} [IsFunction d] (Γ : V) :
    (internalSetProofSnoc d Γ) ‘ (domain d) = Γ := by
  apply value_eq_of_kpair_mem (IsFunction.mem_function _)
  simp [internalSetProofSnoc]

@[simp] theorem internalSetProofSnoc_empty (Γ : V) :
    internalSetProofSnoc (∅ : V) Γ = {⟨(0 : V), Γ⟩ₖ} := by
  simp [internalSetProofSnoc, zero_def]

/-- Restriction at an earlier internal natural index cannot see the new
last row. No external standardness of the proof length is used. -/
theorem internalSetProofSnoc_prefix_old {d Γ i : V}
    (hn : domain d ∈ (ω : V)) (hi : i ∈ domain d) :
    internalSetProofPrefix (internalSetProofSnoc d Γ) i = internalSetProofPrefix d i := by
  unfold internalSetProofPrefix internalSetProofSnoc
  rw [restrict_insert_kpair_eq_restrict_of_not_mem]
  intro hni
  exact mem_irrefl (domain d) ((IsOrdinal.nat hn).transitive i hi (domain d) hni)

/-- At the new last index the earlier premise set is the full old range.
This identity needs functionhood but not a finite-domain assumption. -/
theorem internalSetProofSnoc_prefix_last {d : V} [IsFunction d] (Γ : V) :
    internalSetProofPrefix (internalSetProofSnoc d Γ) (domain d) = range d := by
  unfold internalSetProofPrefix internalSetProofSnoc
  rw [restrict_insert_kpair_eq_restrict_of_not_mem (mem_irrefl (domain d)),
    IsFunction.restrict_eq_self d (domain d) (subset_refl _)]


/-- Adjoin a justified sequent to an arbitrary native finite derivation.
The premise set for the final rule is exactly the old range. -/
theorem IsInternalSetTaitDerivation.snoc {T d Γ : V}
    (hd : IsInternalSetTaitDerivation T d)
    (hΓ : IsInternalSetTaitRule T (range d) Γ) :
    IsInternalSetTaitDerivation T (internalSetProofSnoc d Γ) := by
  have := hd.isFunction
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [internalSetProofSnoc_domain]
    exact ω_succ_closed hd.domain_mem_omega
  · intro i hi
    rw [internalSetProofSnoc_domain] at hi
    rcases mem_succ_iff.mp hi with rfl | hi
    · simpa only [internalSetProofSnoc_prefix_last, internalSetProofSnoc_value_last] using hΓ
    · simpa only [internalSetProofSnoc_prefix_old hd.domain_mem_omega hi,
        internalSetProofSnoc_value_old hi] using hd.step hi
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitDefinitions -/

namespace FFL.FirstOrder.SetTheory
section
/-! Fixed formulas for the actual ten-rule native Tait calculus. The
native axiom set T remains an explicit argument throughout. Neither a
native ZF schema recognizer nor a particular Con(ZF) is implicit here. -/

def IsInternalSetTaitRule.dfn : Semisentence ℒₛₑₜ 3 := f“T H Γ.
  !IsInternalSetSequent.dfn Γ ∧ (
    (∃ p ∈ Γ, !internalSetNeg.dfn p ∈ Γ) ∨
    (∃ p ∈ Γ, p ∈ T) ∨
    (!internalSetVerum.dfn) ∈ Γ ∨
    (∃ p q, !internalSetAnd.dfn p q ∈ Γ ∧ !insert.dfn p Γ ∈ H ∧ !insert.dfn q Γ ∈ H) ∨
    (∃ p q, !internalSetOr.dfn p q ∈ Γ ∧ !insert.dfn p (!insert.dfn q Γ) ∈ H) ∨
    (∃ p, !internalSetAll.dfn p ∈ Γ ∧
      !insert.dfn (!internalSetSyntacticFree.dfn p) (!internalSetShiftSequent.dfn Γ) ∈ H) ∨
    (∃ p t, !internalSetExs.dfn p ∈ Γ ∧
      !IsInternalSetTerm.dfn (!isω) (!((SetCodeExpr.nat 0).name)) t ∧
      !insert.dfn (!internalSetSyntacticSubst.dfn t p) Γ ∈ H) ∨
    (∃ Δ ∈ H, Δ ⊆ Γ) ∨
    (∃ Δ ∈ H, !IsInternalSetSequent.dfn Δ ∧ Γ = !internalSetShiftSequent.dfn Δ) ∨
    (∃ p, !IsInternalSetOpenFormula.dfn p ∧ !insert.dfn p Γ ∈ H ∧
      !insert.dfn (!internalSetNeg.dfn p) Γ ∈ H))”

def IsInternalSetTaitDerivation.dfn : Semisentence ℒₛₑₜ 2 := f“T d.
  !IsFunction.dfn d ∧ (!domain.dfn d) ∈ !isω ∧
    ∀ i ∈ !domain.dfn d,
      !IsInternalSetTaitRule.dfn T (!internalSetProofPrefix.dfn d i) (!value.dfn d i)”

def InternalSetTaitProvable.dfn : Semisentence ℒₛₑₜ 2 := f“T Γ.
  ∃ d, !IsInternalSetTaitDerivation.dfn T d ∧ Γ ∈ !range.dfn d”

/-- Consistency excludes a native proof of the empty sequent, not a
single sentence called falsum, matching the concrete native definition. -/
def InternalSetTaitConsistent.dfn : Semisentence ℒₛₑₜ 1 := f“T.
  ¬ !InternalSetTaitProvable.dfn T (!(SetCodeExpr.empty.name))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance IsInternalSetTaitRule.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetTaitRule via IsInternalSetTaitRule.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetTaitRule.dfn, IsInternalSetTaitRule]⟩

instance IsInternalSetTaitDerivation.defined :
    ℒₛₑₜ-relation[V] IsInternalSetTaitDerivation via IsInternalSetTaitDerivation.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetTaitDerivation.dfn, IsInternalSetTaitDerivation]⟩

instance InternalSetTaitProvable.defined :
    ℒₛₑₜ-relation[V] InternalSetTaitProvable via InternalSetTaitProvable.dfn :=
  ⟨fun v ↦ by simp [InternalSetTaitProvable.dfn, InternalSetTaitProvable]⟩

instance InternalSetTaitConsistent.defined :
    ℒₛₑₜ-predicate[V] InternalSetTaitConsistent via InternalSetTaitConsistent.dfn :=
  ⟨fun v ↦ by simp [InternalSetTaitConsistent.dfn, InternalSetTaitConsistent, SetCodeExpr.value]⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitMonotonicity -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Enlarging the native theory or the set of earlier sequents preserves
each concrete Tait rule. Unused earlier lines are allowed. -/
theorem IsInternalSetTaitRule.mono {T U H K Γ : V}
    (h : IsInternalSetTaitRule T H Γ) (hTU : T ⊆ U) (hHK : H ⊆ K) :
    IsInternalSetTaitRule U K Γ := by
  obtain ⟨hΓ, h⟩ := h
  refine ⟨hΓ, ?_⟩
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · obtain ⟨p, hpΓ, hpT⟩ := h
    exact Or.inr (Or.inl ⟨p, hpΓ, hTU _ hpT⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · obtain ⟨p, q, hpq, hpH, hqH⟩ := h
    right; right; right; left
    exact ⟨p, q, hpq, hHK _ hpH, hHK _ hqH⟩
  · obtain ⟨p, q, hpq, hpqH⟩ := h
    right; right; right; right; left
    exact ⟨p, q, hpq, hHK _ hpqH⟩
  · obtain ⟨p, hpΓ, hpH⟩ := h
    right; right; right; right; right; left
    exact ⟨p, hpΓ, hHK _ hpH⟩
  · obtain ⟨p, t, hpΓ, ht, hpH⟩ := h
    right; right; right; right; right; right; left
    exact ⟨p, t, hpΓ, ht, hHK _ hpH⟩
  · obtain ⟨Δ, hΔH, hΔΓ⟩ := h
    right; right; right; right; right; right; right; left
    exact ⟨Δ, hHK _ hΔH, hΔΓ⟩
  · obtain ⟨Δ, hΔH, hΔ, hEq⟩ := h
    right; right; right; right; right; right; right; right; left
    exact ⟨Δ, hHK _ hΔH, hΔ, hEq⟩
  · obtain ⟨p, hp, hpH, hnH⟩ := h
    right; right; right; right; right; right; right; right; right
    exact ⟨p, hp, hHK _ hpH, hHK _ hnH⟩

theorem IsInternalSetTaitDerivation.mono {T U d : V}
    (hd : IsInternalSetTaitDerivation T d) (hTU : T ⊆ U) :
    IsInternalSetTaitDerivation U d :=
  ⟨hd.1, hd.2.1, fun _ hi ↦ (hd.step hi).mono hTU (subset_refl _)⟩

theorem InternalSetTaitProvable.mono {T U Γ : V}
    (h : InternalSetTaitProvable T Γ) (hTU : T ⊆ U) :
    InternalSetTaitProvable U Γ := by
  obtain ⟨d, hd, hΓ⟩ := h
  exact ⟨d, hd.mono hTU, hΓ⟩

theorem InternalSetTaitConsistent.anti {T U : V}
    (h : InternalSetTaitConsistent U) (hTU : T ⊆ U) :
    InternalSetTaitConsistent T :=
  fun hp ↦ h (hp.mono hTU)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitClosure -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Merge two native derivations while retaining every line of both.
The construction uses definable native omega induction, not an external
list or an assumption that their internally finite lengths are standard. -/
theorem IsInternalSetTaitDerivation.merge {T d₁ d₂ : V}
    (h₁ : IsInternalSetTaitDerivation T d₁)
    (h₂ : IsInternalSetTaitDerivation T d₂) :
    ∃ e, IsInternalSetTaitDerivation T e ∧ range d₁ ⊆ range e ∧ range d₂ ⊆ range e := by
  have hAll : ∀ n ∈ (ω : V), n ⊆ domain d₂ →
      ∃ e, IsInternalSetTaitDerivation T e ∧
        range d₁ ⊆ range e ∧ range (d₂ ↾ n) ⊆ range e := by
    apply naturalNumber_induction
      (P := fun n ↦ n ⊆ domain d₂ → ∃ e, IsInternalSetTaitDerivation T e ∧
        range d₁ ⊆ range e ∧ range (d₂ ↾ n) ⊆ range e) (by zdef)
    · intro _
      refine ⟨d₁, h₁, subset_refl _, ?_⟩
      intro Γ hΓ
      obtain ⟨i, hi⟩ := mem_range_iff.mp hΓ
      have hiZero := (kpair_mem_restrict_iff.mp hi).2
      exact (not_mem_empty (by simpa only [zero_def] using hiZero)).elim
    · intro n _hn ih hBound
      have hnD : n ∈ domain d₂ := hBound n (mem_succ_self n)
      obtain ⟨e, he, h₁e, h₂e⟩ := ih (subset_trans (mem_subset_refl n) hBound)
      have hStep : IsInternalSetTaitRule T (range e) (d₂ ‘ n) :=
        (h₂.step hnD).mono (subset_refl _) h₂e
      refine ⟨internalSetProofSnoc e (d₂ ‘ n), he.snoc hStep,
        subset_trans h₁e (internalSetProofSnoc_range_subset e (d₂ ‘ n)), ?_⟩
      intro Γ hΓ
      obtain ⟨i, hiΓ⟩ := mem_range_iff.mp hΓ
      obtain ⟨hiD, hiSucc⟩ := kpair_mem_restrict_iff.mp hiΓ
      rcases mem_succ_iff.mp hiSucc with hiEq | hiN
      · subst i
        have hValue := value_eq_of_kpair_mem h₂.1.mem_function hiD
        exact hValue ▸ internalSetProofSnoc_mem_range_last e (d₂ ‘ n)
      · apply internalSetProofSnoc_range_subset e (d₂ ‘ n)
        exact h₂e Γ (mem_range_iff.mpr ⟨i, kpair_mem_restrict_iff.mpr ⟨hiD, hiN⟩⟩)
  have := h₂.isFunction
  obtain ⟨e, he, h₁e, h₂e⟩ := hAll (domain d₂) h₂.domain_mem_omega (subset_refl _)
  exact ⟨e, he, h₁e,
    by simpa only [IsFunction.restrict_eq_self d₂ (domain d₂) (subset_refl _)] using h₂e⟩

/-- Every internally finite family of provable sequents is contained in
one native derivation. Finite-set induction only uses witnesses locally;
no family of chosen proofs and no choice axiom are required. -/
theorem exists_internalSetTaitDerivation_cover {T H : V}
    (hH : IsFinite H) (hProof : ∀ Γ ∈ H, InternalSetTaitProvable T Γ) :
    ∃ d, IsInternalSetTaitDerivation T d ∧ H ⊆ range d := by
  have h := finiteSet_induction
    (P := fun H ↦ (∀ Γ ∈ H, InternalSetTaitProvable T Γ) →
      ∃ d, IsInternalSetTaitDerivation T d ∧ H ⊆ range d) (by zdef) ?_ ?_ hH
  · exact h hProof
  · intro _
    exact ⟨∅, isInternalSetTaitDerivation_empty T, by simp⟩
  · intro Γ H ih hProof
    obtain ⟨d, hd, hHd⟩ := ih (fun Δ hΔ ↦ hProof Δ (mem_insert.mpr (Or.inr hΔ)))
    obtain ⟨e, he, hΓe⟩ := hProof Γ (mem_insert.mpr (Or.inl rfl))
    obtain ⟨f, hf, hdf, hef⟩ := hd.merge he
    refine ⟨f, hf, ?_⟩
    intro Δ hΔ
    rcases mem_insert.mp hΔ with hEq | hΔ
    · subst Δ
      exact hef Γ hΓe
    · exact hdf Δ (hHd Δ hΔ)

/-- Closure under any concrete Tait rule whose internally finite premise
set consists of provable sequents. -/
theorem InternalSetTaitProvable.of_rule {T H Γ : V}
    (hRule : IsInternalSetTaitRule T H Γ) (hH : IsFinite H)
    (hProof : ∀ Δ ∈ H, InternalSetTaitProvable T Δ) : InternalSetTaitProvable T Γ := by
  obtain ⟨d, hd, hHd⟩ := exists_internalSetTaitDerivation_cover hH hProof
  exact ⟨internalSetProofSnoc d Γ, hd.snoc (hRule.mono (subset_refl _) hHd),
    internalSetProofSnoc_mem_range_last d Γ⟩

theorem InternalSetTaitProvable.of_rule_empty {T Γ : V}
    (hRule : IsInternalSetTaitRule T (∅ : V) Γ) : InternalSetTaitProvable T Γ := by
  apply InternalSetTaitProvable.of_rule hRule (IsFinite.of_mem_ω zero_mem_ω)
  intro Δ hΔ
  exact (not_mem_empty hΔ).elim

theorem InternalSetTaitProvable.of_rule_one {T Δ Γ : V}
    (h : InternalSetTaitProvable T Δ) (hRule : IsInternalSetTaitRule T {Δ} Γ) :
    InternalSetTaitProvable T Γ := by
  apply InternalSetTaitProvable.of_rule hRule (IsFinite.singleton Δ)
  intro Λ hΛ
  exact (mem_singleton_iff.mp hΛ) ▸ h

theorem InternalSetTaitProvable.of_rule_two {T Δ Λ Γ : V}
    (hΔ : InternalSetTaitProvable T Δ) (hΛ : InternalSetTaitProvable T Λ)
    (hRule : IsInternalSetTaitRule T {Δ, Λ} Γ) : InternalSetTaitProvable T Γ := by
  have hFinite : IsFinite ({Δ, Λ} : V) := by
    have hEq : ({Δ, Λ} : V) = {Δ} ∪ {Λ} := by ext x; simp
    rw [hEq]
    exact (IsFinite.singleton Δ).union (IsFinite.singleton Λ)
  apply InternalSetTaitProvable.of_rule hRule hFinite
  intro Θ hΘ
  rcases (show Θ = Δ ∨ Θ = Λ by simpa using hΘ) with rfl | rfl
  · exact hΔ
  · exact hΛ

theorem internalSetTaitProvable_closed {T Γ p : V}
    (hΓ : IsInternalSetSequent Γ) (hp : p ∈ Γ) (hn : internalSetNeg p ∈ Γ) :
    InternalSetTaitProvable T Γ :=
  .of_rule_empty ⟨hΓ, Or.inl ⟨p, hp, hn⟩⟩

theorem internalSetTaitProvable_axiom {T Γ p : V}
    (hΓ : IsInternalSetSequent Γ) (hp : p ∈ Γ) (hpT : p ∈ T) :
    InternalSetTaitProvable T Γ :=
  .of_rule_empty ⟨hΓ, Or.inr (Or.inl ⟨p, hp, hpT⟩)⟩

theorem internalSetTaitProvable_verum {T Γ : V}
    (hΓ : IsInternalSetSequent Γ) (hTop : (internalSetVerum : V) ∈ Γ) :
    InternalSetTaitProvable T Γ :=
  .of_rule_empty ⟨hΓ, Or.inr (Or.inr (Or.inl hTop))⟩

theorem InternalSetTaitProvable.and_rule {T Γ p q : V}
    (hp : InternalSetTaitProvable T (insert p Γ))
    (hq : InternalSetTaitProvable T (insert q Γ))
    (hΓ : IsInternalSetSequent Γ) (hpq : internalSetAnd p q ∈ Γ) :
    InternalSetTaitProvable T Γ := by
  apply hp.of_rule_two hq
  refine ⟨hΓ, ?_⟩
  right; right; right; left
  exact ⟨p, q, hpq, by simp, by simp⟩

theorem InternalSetTaitProvable.or_rule {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert p (insert q Γ)))
    (hΓ : IsInternalSetSequent Γ) (hpq : internalSetOr p q ∈ Γ) :
    InternalSetTaitProvable T Γ := by
  apply h.of_rule_one
  refine ⟨hΓ, ?_⟩
  right; right; right; right; left
  exact ⟨p, q, hpq, by simp⟩

theorem InternalSetTaitProvable.all_rule {T Γ p : V}
    (h : InternalSetTaitProvable T
      (insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ)))
    (hΓ : IsInternalSetSequent Γ) (hp : internalSetAll p ∈ Γ) :
    InternalSetTaitProvable T Γ := by
  apply h.of_rule_one
  refine ⟨hΓ, ?_⟩
  right; right; right; right; right; left
  exact ⟨p, hp, by simp⟩

theorem InternalSetTaitProvable.exs_rule {T Γ p t : V}
    (h : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ))
    (hΓ : IsInternalSetSequent Γ) (hp : internalSetExs p ∈ Γ)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) : InternalSetTaitProvable T Γ := by
  apply h.of_rule_one
  refine ⟨hΓ, ?_⟩
  right; right; right; right; right; right; left
  exact ⟨p, t, hp, ht, by simp⟩

theorem InternalSetTaitProvable.weaken {T Δ Γ : V}
    (h : InternalSetTaitProvable T Δ) (hΓ : IsInternalSetSequent Γ) (hΔΓ : Δ ⊆ Γ) :
    InternalSetTaitProvable T Γ := by
  apply h.of_rule_one
  refine ⟨hΓ, ?_⟩
  right; right; right; right; right; right; right; left
  exact ⟨Δ, by simp, hΔΓ⟩

theorem InternalSetTaitProvable.shift {T Δ : V} (h : InternalSetTaitProvable T Δ) :
    InternalSetTaitProvable T (internalSetShiftSequent Δ) := by
  apply h.of_rule_one
  refine ⟨h.sequent.shift, ?_⟩
  right; right; right; right; right; right; right; right; left
  exact ⟨Δ, by simp, h.sequent, rfl⟩

theorem InternalSetTaitProvable.cut {T Γ p : V}
    (hp : InternalSetTaitProvable T (insert p Γ))
    (hn : InternalSetTaitProvable T (insert (internalSetNeg p) Γ))
    (hΓ : IsInternalSetSequent Γ) (hOpen : IsInternalSetOpenFormula p) :
    InternalSetTaitProvable T Γ := by
  apply hp.of_rule_two hn
  refine ⟨hΓ, ?_⟩
  right; right; right; right; right; right; right; right; right
  exact ⟨p, hOpen, by simp, by simp⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitTraces -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The native set of labels occurring in an external finite trace.
Only the supplied finite list is quoted, not an arbitrary external map. -/
noncomputable def internalSetTaitTraceLabels (l : List V) : V := by
  classical
  exact quoteInternalFiniteSet id l.toFinset

@[simp] theorem mem_internalSetTaitTraceLabels {l : List V} {x : V} :
    x ∈ internalSetTaitTraceLabels l ↔ x ∈ l := by
  classical
  simp only [internalSetTaitTraceLabels, mem_quoteInternalFiniteSet, id_eq,
    List.mem_toFinset]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem internalSetTaitTraceLabels_append (l k : List V) :
    internalSetTaitTraceLabels (l ++ k) =
      internalSetTaitTraceLabels l ∪ internalSetTaitTraceLabels k := by
  ext x
  simp only [mem_internalSetTaitTraceLabels, List.mem_append, mem_union_iff]

theorem internalSetTaitTraceLabels_mono {l k : List V} (h : l ⊆ k) :
    internalSetTaitTraceLabels l ⊆ internalSetTaitTraceLabels k :=
  fun _ hx ↦ mem_internalSetTaitTraceLabels.mpr (h (mem_internalSetTaitTraceLabels.mp hx))


/-- A meta-level externally finite trace of native sequents. Each row is
checked against the native set of earlier labels. This definition does not
replace the separately defined native internally finite proof predicate. -/
def IsInternalSetTaitTrace (T : V) (l : List V) : Prop :=
  ∀ i (hi : i < l.length),
    IsInternalSetTaitRule T (internalSetTaitTraceLabels (l.take i)) l[i]

theorem IsInternalSetTaitTrace.step {T : V} {l : List V}
    (hl : IsInternalSetTaitTrace T l) (i : ℕ) (hi : i < l.length) :
    IsInternalSetTaitRule T (internalSetTaitTraceLabels (l.take i)) l[i] := hl i hi

theorem isInternalSetTaitTrace_nil (T : V) : IsInternalSetTaitTrace T ([] : List V) := by
  intro i hi
  exact (Nat.not_lt_zero i hi).elim

theorem IsInternalSetTaitTrace.mono {T U : V} {l : List V}
    (hl : IsInternalSetTaitTrace T l) (hTU : T ⊆ U) : IsInternalSetTaitTrace U l :=
  fun i hi ↦ (hl.step i hi).mono hTU (subset_refl _)

/-- Appending traces retains every earlier premise. Rule monotonicity
moves each row of the second trace to its enlarged native history. -/
theorem IsInternalSetTaitTrace.append {T : V} {l k : List V}
    (hl : IsInternalSetTaitTrace T l) (hk : IsInternalSetTaitTrace T k) :
    IsInternalSetTaitTrace T (l ++ k) := by
  intro i hi
  by_cases hil : i < l.length
  · simpa only [List.take_append_of_le_length (Nat.le_of_lt hil),
      List.getElem_append_left hil] using hl.step i hil
  · have hle : l.length ≤ i := Nat.le_of_not_gt hil
    have hik : i - l.length < k.length := by
      simp only [List.length_append] at hi
      omega
    rw [List.getElem_append_right hle]
    apply (hk.step (i - l.length) hik).mono (subset_refl T)
    intro p hp
    apply mem_internalSetTaitTraceLabels.mpr
    have hp' := mem_internalSetTaitTraceLabels.mp hp
    rw [List.take_append]
    exact List.mem_append.mpr (Or.inr hp')

theorem IsInternalSetTaitTrace.snoc {T Γ : V} {l : List V}
    (hl : IsInternalSetTaitTrace T l)
    (hΓ : IsInternalSetTaitRule T (internalSetTaitTraceLabels l) Γ) :
    IsInternalSetTaitTrace T (l ++ [Γ]) := by
  intro i hi
  by_cases hil : i < l.length
  · simpa only [List.take_append_of_le_length (Nat.le_of_lt hil),
      List.getElem_append_left hil] using hl.step i hil
  · have he : i = l.length := by
      simp only [List.length_append, List.length_singleton] at hi
      omega
    subst i
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa only [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
      Nat.sub_self, List.getElem_cons_zero] using hΓ
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitImplication -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem isInternalSetSequent_singleton_iff {p : V} :
    IsInternalSetSequent ({p} : V) ↔ IsInternalSetOpenFormula p := by
  constructor
  · intro h
    exact h.2 p (by simp)
  · intro h
    simpa only [insert_empty_eq] using isInternalSetSequent_empty.insert h

theorem internalSetNeg_imp {X n p q : V} (hp : IsInternalSetFormula X n p) :
    internalSetNeg (internalSetImp p q) = internalSetAnd p (internalSetNeg q) := by
  rw [internalSetImp, internalSetNeg_or, internalSetNeg_neg hp]

/-- Modus ponens for the actual native finite Tait checker. The supplied
proofs may have nonstandard internal lengths; they are merged by native
induction. Only the fixed logical steps below are adjoined afterward. -/
theorem InternalSetTaitProvable.modusPonens {T p q : V}
    (hpq : InternalSetTaitProvable T ({internalSetImp p q} : V))
    (hp : InternalSetTaitProvable T ({p} : V)) :
    InternalSetTaitProvable T ({q} : V) := by
  have hP : IsInternalSetOpenFormula p := isInternalSetSequent_singleton_iff.mp hp.sequent
  have hImp : IsInternalSetOpenFormula (internalSetImp p q) :=
    isInternalSetSequent_singleton_iff.mp hpq.sequent
  have hQ : IsInternalSetOpenFormula q := (isInternalSetFormula_or_iff.mp hImp).2
  let Γ : V := insert (internalSetNeg p) ({q} : V)
  let Δ : V := insert (internalSetNeg (internalSetImp p q)) Γ
  have hΓ : IsInternalSetSequent Γ := (isInternalSetSequent_singleton_iff.mpr hQ).insert hP.neg
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hImp.neg
  have hPos : InternalSetTaitProvable T (insert p Δ) :=
    internalSetTaitProvable_closed (p := p) (hΔ.insert hP) (by simp) (by simp [Δ, Γ])
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg q) Δ) :=
    internalSetTaitProvable_closed (p := q) (hΔ.insert hQ.neg) (by simp [Δ, Γ]) (by simp)
  have hPrincipal : internalSetAnd p (internalSetNeg q) ∈ Δ := by
    rw [← internalSetNeg_imp hP]
    simp [Δ]
  have hΔProof : InternalSetTaitProvable T Δ := hPos.and_rule hNeg hΔ hPrincipal
  have hImpΓ : InternalSetTaitProvable T (insert (internalSetImp p q) Γ) :=
    hpq.weaken (hΓ.insert hImp) (by simp)
  have hΓProof : InternalSetTaitProvable T Γ := hImpΓ.cut hΔProof hΓ hImp
  have hPQ : InternalSetTaitProvable T (insert p ({q} : V)) :=
    hp.weaken ((isInternalSetSequent_singleton_iff.mpr hQ).insert hP) (by simp)
  exact hPQ.cut hΓProof (isInternalSetSequent_singleton_iff.mpr hQ) hP

/-- Empty-sequent provability and falsum-singleton provability agree for
every native axiom set. The reverse direction is a real cut with the
one-line verum proof, not an identification of the two sequents. -/
theorem internalSetTaitProvable_falsum_iff {T : V} :
    InternalSetTaitProvable T ({internalSetFalsum} : V) ↔
      InternalSetTaitProvable T (∅ : V) := by
  have hF : IsInternalSetOpenFormula (internalSetFalsum : V) :=
    isInternalSetFormula_falsum_iff.mpr zero_mem_ω
  have hTop : IsInternalSetOpenFormula (internalSetVerum : V) :=
    isInternalSetFormula_verum_iff.mpr zero_mem_ω
  constructor
  · intro h
    have hPos : InternalSetTaitProvable T (insert internalSetFalsum (∅ : V)) := by
      simpa only [insert_empty_eq] using h
    have hNeg : InternalSetTaitProvable T (insert (internalSetNeg internalSetFalsum) (∅ : V)) := by
      simpa only [internalSetNeg_falsum, insert_empty_eq] using
        internalSetTaitProvable_verum (T := T)
          (isInternalSetSequent_singleton_iff.mpr hTop) (by simp)
    exact hPos.cut hNeg isInternalSetSequent_empty hF
  · intro h
    exact h.weaken (isInternalSetSequent_singleton_iff.mpr hF) (empty_subset _)

theorem internalSetTaitConsistent_iff_not_provable_falsum {T : V} :
    InternalSetTaitConsistent T ↔ ¬ InternalSetTaitProvable T ({internalSetFalsum} : V) :=
  not_congr internalSetTaitProvable_falsum_iff.symm
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitDerivationTraces -/

section
namespace FFL.FirstOrder
open SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "qf" => SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
  SetSyntaxQuotation.setRelCode (SetSyntaxQuotation.natCode (V := V))
local notation "qs" => quoteInternalSetSequent (V := V)

/-- Every external finite-set derivation has an external finite trace of
native sequent codes. The native theory must contain the quotations of
the actual external axioms used by the schema. This is serialization,
not yet conversion to a native proof or a formalized D1 theorem. -/
theorem LK2.Derivation.exists_internalSetTaitTrace {S : Theory ℒₛₑₜ}
    {Γ : Finset (Proposition ℒₛₑₜ)} (d : S ⟹₂ Γ) {T : V}
    (hS : ∀ σ ∈ S, qf (σ : Proposition ℒₛₑₜ) ∈ T) :
    ∃ l : List V, IsInternalSetTaitTrace T l ∧ qs Γ ∈ l := by
  classical
  induction d with
  | closed Γ φ hφ hNeg =>
    refine ⟨[qs Γ], ?_, by simp⟩
    exact (isInternalSetTaitTrace_nil T).snoc
      (IsInternalSetTaitRule.quote_closed hφ hNeg)
  | @axm Γ φ hAx hφ =>
    refine ⟨[qs Γ], ?_, by simp⟩
    exact (isInternalSetTaitTrace_nil T).snoc
      (IsInternalSetTaitRule.quote_axm hφ (hS φ hAx))
  | @verum Γ hTop =>
    refine ⟨[qs Γ], ?_, by simp⟩
    exact (isInternalSetTaitTrace_nil T).snoc
      (IsInternalSetTaitRule.quote_verum hTop)
  | @and Γ φ ψ hAnd _dp _dq ihp ihq =>
    obtain ⟨l, hl, hp⟩ := ihp
    obtain ⟨k, hk, hq⟩ := ihq
    refine ⟨(l ++ k) ++ [qs Γ], (hl.append hk).snoc ?_, by simp⟩
    apply IsInternalSetTaitRule.quote_and hAnd
    · exact mem_internalSetTaitTraceLabels.mpr (List.mem_append.mpr (Or.inl hp))
    · exact mem_internalSetTaitTraceLabels.mpr (List.mem_append.mpr (Or.inr hq))
  | @or Γ φ ψ hOr _dp ih =>
    obtain ⟨l, hl, hp⟩ := ih
    refine ⟨l ++ [qs Γ], hl.snoc ?_, by simp⟩
    exact IsInternalSetTaitRule.quote_or hOr (mem_internalSetTaitTraceLabels.mpr hp)
  | @all Γ φ hAll _dp ih =>
    obtain ⟨l, hl, hp⟩ := ih
    refine ⟨l ++ [qs Γ], hl.snoc ?_, by simp⟩
    exact IsInternalSetTaitRule.quote_all hAll (mem_internalSetTaitTraceLabels.mpr hp)
  | @exs Γ φ hExs t _dp ih =>
    obtain ⟨l, hl, hp⟩ := ih
    refine ⟨l ++ [qs Γ], hl.snoc ?_, by simp⟩
    exact IsInternalSetTaitRule.quote_exs t hExs (mem_internalSetTaitTraceLabels.mpr hp)
  | @wk Δ Γ _dp hSubset ih =>
    obtain ⟨l, hl, hp⟩ := ih
    refine ⟨l ++ [qs Γ], hl.snoc ?_, by simp⟩
    exact IsInternalSetTaitRule.quote_wk (mem_internalSetTaitTraceLabels.mpr hp) hSubset
  | @shift Γ _dp ih =>
    obtain ⟨l, hl, hp⟩ := ih
    refine ⟨l ++ [qs (Γ.image Rewriting.shift)], hl.snoc ?_, by simp⟩
    exact IsInternalSetTaitRule.quote_shift Γ (mem_internalSetTaitTraceLabels.mpr hp)
  | @cut Γ φ _dp _dn ihp ihn =>
    obtain ⟨l, hl, hp⟩ := ihp
    obtain ⟨k, hk, hn⟩ := ihn
    refine ⟨(l ++ k) ++ [qs Γ], (hl.append hk).snoc ?_, by simp⟩
    apply IsInternalSetTaitRule.quote_cut φ
    · exact mem_internalSetTaitTraceLabels.mpr (List.mem_append.mpr (Or.inl hp))
    · exact mem_internalSetTaitTraceLabels.mpr (List.mem_append.mpr (Or.inr hn))

end FFL.FirstOrder
end

/-! ### InternalSetTaitTraceQuotation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The actual native graph of the supplied external trace, with its
quoted finite set of labels as the codomain. -/
noncomputable def quoteInternalSetTaitTrace (l : List V) : V :=
  quoteInternalAssignment (internalSetTaitTraceLabels l) (fun i : Fin l.length ↦ l.get i)

theorem quoteInternalSetTaitTrace_valid (l : List V) :
    IsInternalAssignment (internalSetTaitTraceLabels l) (l.length : V)
      (quoteInternalSetTaitTrace l) :=
  quoteInternalAssignment_valid _ (fun i ↦ mem_internalSetTaitTraceLabels.mpr (List.get_mem l i))

theorem quoteInternalSetTaitTrace_value (l : List V) (i : Fin l.length) :
    (quoteInternalSetTaitTrace l) ‘ ((i : ℕ) : V) = l.get i := by
  simpa only [quoteInternalSetTaitTrace, SetSyntaxQuotation.natCode] using
    quoteInternalAssignment_value (A := internalSetTaitTraceLabels l)
      (fun i : Fin l.length ↦ l.get i)
      (fun i ↦ mem_internalSetTaitTraceLabels.mpr (List.get_mem l i)) i

theorem quoteInternalSetTaitTrace_domain (l : List V) :
    domain (quoteInternalSetTaitTrace l) = (l.length : V) :=
  (quoteInternalSetTaitTrace_valid l).domain_eq

@[simp] theorem kpair_mem_quoteInternalSetTaitTrace_iff (l : List V) (i : Fin l.length) (Γ : V) :
    ⟨((i : ℕ) : V), Γ⟩ₖ ∈ quoteInternalSetTaitTrace l ↔ Γ = l.get i := by
  simpa only [quoteInternalSetTaitTrace, SetSyntaxQuotation.natCode] using
    pair_mem_quoteInternalAssignment_iff (A := internalSetTaitTraceLabels l)
      (fun i : Fin l.length ↦ l.get i)
      (fun i ↦ mem_internalSetTaitTraceLabels.mpr (List.get_mem l i)) i Γ

@[simp] theorem mem_range_quoteInternalSetTaitTrace {l : List V} {Γ : V} :
    Γ ∈ range (quoteInternalSetTaitTrace l) ↔ Γ ∈ l := by
  constructor
  · intro hΓ
    obtain ⟨x, hxΓ⟩ := mem_range_iff.mp hΓ
    have hx : x ∈ (l.length : V) :=
      (quoteInternalSetTaitTrace_domain l) ▸ mem_domain_of_kpair_mem hxΓ
    obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin l.length x).mp hx
    have he := (kpair_mem_quoteInternalSetTaitTrace_iff l i Γ).mp hxΓ
    exact he ▸ List.get_mem l i
  · intro hΓ
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hΓ
    exact mem_range_iff.mpr ⟨((i : ℕ) : V),
      (kpair_mem_quoteInternalSetTaitTrace_iff l i Γ).mpr hi.symm⟩

theorem quoteInternalSetTaitTrace_range (l : List V) :
    range (quoteInternalSetTaitTrace l) = internalSetTaitTraceLabels l := by
  ext Γ
  simp

/-- The native earlier-proof-label set is exactly the quoted external
prefix set. Repeated rows are harmless: proof prefixes are sets of labels. -/
theorem quoteInternalSetTaitTrace_prefix (l : List V) (i : Fin l.length) :
    internalSetProofPrefix (quoteInternalSetTaitTrace l) ((i : ℕ) : V) =
      internalSetTaitTraceLabels (l.take (i : ℕ)) := by
  ext Γ
  change Γ ∈ range ((quoteInternalSetTaitTrace l) ↾ ((i : ℕ) : V)) ↔ _
  rw [mem_internalSetTaitTraceLabels]
  constructor
  · intro hΓ
    obtain ⟨x, hxΓ⟩ := mem_range_iff.mp hΓ
    obtain ⟨hxD, hxi⟩ := kpair_mem_restrict_iff.mp hxΓ
    obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin (i : ℕ) x).mp hxi
    let j' : Fin l.length := ⟨j, Nat.lt_trans j.isLt i.isLt⟩
    have he := (kpair_mem_quoteInternalSetTaitTrace_iff l j' Γ).mp hxD
    apply List.mem_take_iff_getElem.mpr
    refine ⟨j, lt_min_iff.mpr ⟨j.isLt, j'.isLt⟩, ?_⟩
    simpa only [List.get_eq_getElem] using he.symm
  · intro hΓ
    obtain ⟨j, hj, hΓ⟩ := List.mem_take_iff_getElem.mp hΓ
    have hji := (lt_min_iff.mp hj).1
    have hjLen := (lt_min_iff.mp hj).2
    let j' : Fin l.length := ⟨j, hjLen⟩
    apply mem_range_iff.mpr
    refine ⟨(j : V), kpair_mem_restrict_iff.mpr ⟨?_, ?_⟩⟩
    · apply (kpair_mem_quoteInternalSetTaitTrace_iff l j' Γ).mpr
      simpa only [List.get_eq_getElem] using hΓ.symm
    · simpa only [SetSyntaxQuotation.natCode] using
        (SetSyntaxQuotation.natCode_mem_iff j (i : ℕ)).mpr hji


/-- Serialize an external trace into a genuine internally finite proof
graph. Standardness is used only for this explicitly supplied list. -/
theorem IsInternalSetTaitTrace.derivation {T : V} {l : List V} (hl : IsInternalSetTaitTrace T l) :
    IsInternalSetTaitDerivation T (quoteInternalSetTaitTrace l) := by
  refine ⟨(quoteInternalSetTaitTrace_valid l).isFunction, ?_, ?_⟩
  · rw [quoteInternalSetTaitTrace_domain]
    exact ofNat_mem_ω l.length
  · intro x hx
    rw [quoteInternalSetTaitTrace_domain] at hx
    obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin l.length x).mp hx
    rw [quoteInternalSetTaitTrace_prefix, quoteInternalSetTaitTrace_value]
    exact hl.step i i.isLt

theorem IsInternalSetTaitTrace.provable {T Γ : V} {l : List V}
    (hl : IsInternalSetTaitTrace T l) (hΓ : Γ ∈ l) : InternalSetTaitProvable T Γ :=
  ⟨quoteInternalSetTaitTrace l, hl.derivation, mem_range_quoteInternalSetTaitTrace.mpr hΓ⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFreeBoundsQuotation -/

section
variable {ξ : Type*} {n : ℕ}
namespace FFL.FirstOrder

/-- The external free-variable supremum is the least strict upper bound
on all occurring natural-number free names. -/
theorem Semiformula.fvSup_le_iff {L : Language} {n : ℕ}
    (φ : Semiproposition L n) (k : ℕ) :
    φ.fvSup ≤ k ↔ ∀ x ∈ φ.freeVariables, x < k := by
  constructor
  · intro h x hx
    exact lt_of_lt_of_le (Semiformula.lt_fvSup_of_fvar? hx) h
  · intro h
    rcases φ.freeVariables.eq_empty_or_nonempty with hEmpty | hNonempty
    · simp [Semiformula.fvSup, hEmpty]
    · obtain ⟨x, hMax⟩ := Finset.max_of_nonempty hNonempty
      have hx := Finset.mem_of_max hMax
      simpa [Semiformula.fvSup, hMax, WithBot.recBotCoe] using
        (Nat.succ_le_iff.mpr (h x hx))

namespace SetTheory
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Quoted term validity depends only on the names that actually occur.
The free-name coding need not be injective and need not map unused names
into the native free context. -/
theorem isInternalSetTerm_quoteTerm_iff {ξ : Type*} [DecidableEq ξ]
    (freeCode : ξ → V) (X : V) {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n) :
    IsInternalSetTerm X (n : V)
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode t) ↔
      ∀ x ∈ t.freeVariables, freeCode x ∈ X := by
  cases t with
  | bvar i =>
    have hi : ((i : ℕ) : V) ∈ (n : V) :=
      (SetSyntaxQuotation.natCode_mem_iff (i : ℕ) n).mpr i.isLt
    rw [quoteSetTerm_bvar]
    simp [hi]
  | fvar x =>
    rw [quoteSetTerm_fvar]
    simp
  | func f _ => exact Empty.elim f


/-- Occurrence-sensitive quotation validity, in either direction, for
every native free context X and every external bound-context length. -/
theorem isInternalSetFormula_quoteFormula_iff {ξ : Type*} [DecidableEq ξ]
    (freeCode : ξ → V) (X : V) {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n) :
    IsInternalSetFormula X (n : V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode φ) ↔
      ∀ x ∈ φ.freeVariables, freeCode x ∈ X := by
  induction φ using Semiformula.rec' with
  | @hverum n => simp
  | @hfalsum n => simp
  | @hrel n k r v =>
    cases r <;> rw [quoteSetFormula_rel, isInternalSetFormula_rel_iff] <;>
      simp [isInternalSetTerm_quoteTerm_iff, SetSyntaxQuotation.setRelCode,
        Semiformula.freeVariables_rel, Fin.exists_fin_two, or_imp, forall_and]
  | @hnrel n k r v =>
    cases r <;> rw [quoteSetFormula_nrel, isInternalSetFormula_nrel_iff] <;>
      simp [isInternalSetTerm_quoteTerm_iff, SetSyntaxQuotation.setRelCode,
        Semiformula.freeVariables_nrel, Fin.exists_fin_two, or_imp, forall_and]
  | @hand n p q ihp ihq =>
    simp [ihp, ihq, or_imp, forall_and]
  | @hor n p q ihp ihq =>
    simp [ihp, ihq, or_imp, forall_and]
  | @hall n p ih =>
    rw [quoteSetFormula_all, isInternalSetFormula_all_iff]
    simpa only [ofNat_mem_ω, true_and, Semiformula.freeVariables_all, num_succ_def] using ih
  | @hexs n p ih =>
    rw [quoteSetFormula_exs, isInternalSetFormula_exs_iff]
    simpa only [ofNat_mem_ω, true_and, Semiformula.freeVariables_exs, num_succ_def] using ih

/-- For quoted natural free names, a quoted finite native free context
contains exactly the external names below its bound. -/
theorem isInternalSetFormula_quoteFormula_natCast_iff {n : ℕ}
    (φ : Semiproposition ℒₛₑₜ n) (k : ℕ) :
    IsInternalSetFormula (k : V) (n : V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode φ) ↔ φ.fvSup ≤ k := by
  rw [isInternalSetFormula_quoteFormula_iff]
  change (∀ x ∈ φ.freeVariables,
    SetSyntaxQuotation.natCode (V := V) x ∈ SetSyntaxQuotation.natCode k) ↔ _
  simpa only [SetSyntaxQuotation.natCode_mem_iff] using (φ.fvSup_le_iff k).symm

/-- The least native free bound of an external formula's quotation is
the quotation of its external free-variable supremum. Minimality only
uses standard-index extraction below this specified quoted finite ordinal;
arbitrary internal natural numbers are not assumed to be standard. -/
theorem isInternalSetLeastFreeBound_quoteFormula {n : ℕ}
    (φ : Semiproposition ℒₛₑₜ n) :
    IsInternalSetLeastFreeBound (n : V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode φ) (φ.fvSup : V) := by
  refine ⟨ofNat_mem_ω _, (isInternalSetFormula_quoteFormula_natCast_iff φ _).mpr le_rfl, ?_⟩
  intro j hj hForm
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin φ.fvSup j).mp hj
  have hBound := (isInternalSetFormula_quoteFormula_natCast_iff φ (i : ℕ)).mp hForm
  exact (Nat.not_le_of_gt i.isLt) hBound

/-- Uniqueness applies to an arbitrary native candidate bound k, without
requiring k itself to be externally standard in the statement. -/
theorem IsInternalSetLeastFreeBound.eq_quote_fvSup {n : ℕ}
    {φ : Semiproposition ℒₛₑₜ n} {k : V}
    (h : IsInternalSetLeastFreeBound (n : V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode φ) k) :
    k = (φ.fvSup : V) :=
  h.unique (isInternalSetLeastFreeBound_quoteFormula φ)

theorem isInternalSetLeastFreeBound_quoteFormula_iff {n : ℕ}
    (φ : Semiproposition ℒₛₑₜ n) (k : V) :
    IsInternalSetLeastFreeBound (n : V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode φ) k ↔
      k = (φ.fvSup : V) := by
  constructor
  · exact IsInternalSetLeastFreeBound.eq_quote_fvSup
  · rintro rfl
    exact isInternalSetLeastFreeBound_quoteFormula φ

end SetTheory
end FFL.FirstOrder
end

/-! ### InternalSetTaitProofQuotation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every external finite sequent derivation yields an actual native
finite proof graph. Axiom-code membership is explicit: no particular
native theory is silently identified with an external one.

The constructed witness has a standard finite length. This does not
decode arbitrary native proofs or assume that all internal naturals are
externally standard. -/
theorem exists_internalSetTaitDerivation_of_derivation2
    {S : Theory ℒₛₑₜ} {T : V} {Γ : Finset (Proposition ℒₛₑₜ)}
    (hCodes : ∀ σ ∈ S,
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (SetSyntaxQuotation.natCode (V := V))
        (σ : Proposition ℒₛₑₜ) ∈ T)
    (d : LK2.Derivation S Γ) :
    ∃ e : V, IsInternalSetTaitDerivation T e ∧
      quoteInternalSetSequent Γ ∈ range e ∧ ∃ n : ℕ, domain e = (n : V) := by
  obtain ⟨l, hl, hΓ⟩ := d.exists_internalSetTaitTrace hCodes
  refine ⟨quoteInternalSetTaitTrace l, hl.derivation, ?_, ?_⟩
  · rw [quoteInternalSetTaitTrace_range]
    exact mem_internalSetTaitTraceLabels.mpr hΓ
  · exact ⟨l.length, quoteInternalSetTaitTrace_domain l⟩

/-- Whole-proof quotation, rather than merely quotation of individual
rule instances. This is a semantic coding bridge under hCodes, not the
formalized derivability condition D1 for a completed provability formula. -/
theorem internalSetTaitProvable_of_derivation2
    {S : Theory ℒₛₑₜ} {T : V} {Γ : Finset (Proposition ℒₛₑₜ)}
    (hCodes : ∀ σ ∈ S,
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (SetSyntaxQuotation.natCode (V := V))
        (σ : Proposition ℒₛₑₜ) ∈ T)
    (d : LK2.Derivation S Γ) :
    InternalSetTaitProvable T (quoteInternalSetSequent Γ) := by
  obtain ⟨e, he, hΓ, _⟩ := exists_internalSetTaitDerivation_of_derivation2 hCodes d
  exact ⟨e, he, hΓ⟩
end
end FFL.FirstOrder.SetTheory
