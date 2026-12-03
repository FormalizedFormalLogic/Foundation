module

public import Foundation.FirstOrder.SetTheory.FunctionSet
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.NaturalNumberRec
public import Foundation.FirstOrder.SetTheory.Ordinal.Arithmetic
public import Foundation.FirstOrder.SetTheory.Regularity.Hierarchy
public import Mathlib.Data.List.OfFn

/-!
# Internal Syntax, Quotation, Assignments, and Negation

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))


/-! ### InternalLanguage -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native language data is a pair of omega-indexed families of sets:
the function symbols and the relation symbols of each finite arity.
Symbols are arbitrary internal sets, not necessarily natural numbers. -/
def IsInternalLanguage (L : V) : Prop :=
  L = ⟨kpair.π₁ L, kpair.π₂ L⟩ₖ ∧
    IsFunction (kpair.π₁ L) ∧ domain (kpair.π₁ L) = ω ∧
    IsFunction (kpair.π₂ L) ∧ domain (kpair.π₂ L) = ω

instance IsInternalLanguage.definable : ℒₛₑₜ-predicate[V] IsInternalLanguage := by
  unfold IsInternalLanguage
  zdef

/-- Arity-tagged function symbols of an internal language. Arity tags
distinguish occurrences even when the same set names several symbols. -/
noncomputable def internalFunctionSymbols (L : V) : V :=
  {p ∈ (ω : V) ×ˢ ⋃ˢ range (kpair.π₁ L) ;
    kpair.π₂ p ∈ (kpair.π₁ L) ‘ (kpair.π₁ p)}

/-- Arity-tagged relation symbols of an internal language. -/
noncomputable def internalRelationSymbols (L : V) : V :=
  {p ∈ (ω : V) ×ˢ ⋃ˢ range (kpair.π₂ L) ;
    kpair.π₂ p ∈ (kpair.π₂ L) ‘ (kpair.π₁ p)}

instance internalFunctionSymbols.definable : ℒₛₑₜ-function₁[V] internalFunctionSymbols := by
  have hd : ℒₛₑₜ-relation[V] (fun S L ↦ ∀ p,
      p ∈ S ↔ p ∈ (ω : V) ×ˢ ⋃ˢ range (kpair.π₁ L) ∧
        kpair.π₂ p ∈ (kpair.π₁ L) ‘ (kpair.π₁ p)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = internalFunctionSymbols (v 1) ↔ _
  simp only [mem_ext_iff, internalFunctionSymbols, mem_sep_iff]

instance internalRelationSymbols.definable : ℒₛₑₜ-function₁[V] internalRelationSymbols := by
  have hd : ℒₛₑₜ-relation[V] (fun S L ↦ ∀ p,
      p ∈ S ↔ p ∈ (ω : V) ×ˢ ⋃ˢ range (kpair.π₂ L) ∧
        kpair.π₂ p ∈ (kpair.π₂ L) ‘ (kpair.π₁ p)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = internalRelationSymbols (v 1) ↔ _
  simp only [mem_ext_iff, internalRelationSymbols, mem_sep_iff]

/-- A native set-sized structure is a carrier together with two internal
interpretation functions. An n-ary function symbol denotes a function
A^n -> A, and an n-ary relation symbol denotes a subset of A^n.
The nonempty-carrier condition matches ordinary first-order models. -/
def IsInternalStructure (L M : V) : Prop :=
  IsInternalLanguage L ∧
    M = ⟨kpair.π₁ M, ⟨kpair.π₁ (kpair.π₂ M), kpair.π₂ (kpair.π₂ M)⟩ₖ⟩ₖ ∧
    IsNonempty (kpair.π₁ M) ∧
    IsFunction (kpair.π₁ (kpair.π₂ M)) ∧
    domain (kpair.π₁ (kpair.π₂ M)) = internalFunctionSymbols L ∧
    (∀ p ∈ internalFunctionSymbols L,
      (kpair.π₁ (kpair.π₂ M)) ‘ p ∈ (kpair.π₁ M) ^ ((kpair.π₁ M) ^ (kpair.π₁ p))) ∧
    IsFunction (kpair.π₂ (kpair.π₂ M)) ∧
    domain (kpair.π₂ (kpair.π₂ M)) = internalRelationSymbols L ∧
    ∀ p ∈ internalRelationSymbols L,
      (kpair.π₂ (kpair.π₂ M)) ‘ p ⊆ (kpair.π₁ M) ^ (kpair.π₁ p)

instance IsInternalStructure.definable : ℒₛₑₜ-relation[V] IsInternalStructure := by
  unfold IsInternalStructure
  zdef

/-- A native finite assignment is a function with the specified domain.
This is set-coded data; an arbitrary external Lean tuple is not silently
assumed to be such an internal function. -/
def IsInternalAssignment (A n v : V) : Prop := n ∈ (ω : V) ∧ v ∈ A ^ n

instance IsInternalAssignment.definable : ℒₛₑₜ-relation₃[V] IsInternalAssignment := by
  unfold IsInternalAssignment
  zdef

theorem IsInternalStructure.language {L M : V} (h : IsInternalStructure L M) :
    IsInternalLanguage L := h.1

theorem IsInternalStructure.carrier_nonempty {L M : V} (h : IsInternalStructure L M) :
    IsNonempty (kpair.π₁ M) := h.2.2.1

theorem IsInternalAssignment.isFunction {A n v : V} (h : IsInternalAssignment A n v) :
    IsFunction v := IsFunction.of_mem h.2

theorem IsInternalAssignment.domain_eq {A n v : V} (h : IsInternalAssignment A n v) :
    domain v = n := domain_eq_of_mem_function h.2
end
end FFL.FirstOrder.SetTheory

/-! ### SetSyntaxQuotation -/

section
/-! Native set-tree quotation of external Lean syntax. Only constructor tags,
arities and bound-variable indices are finite ordinals. The tree itself is
built from Kuratowski pairs and finite native lists, not arithmetic codes.

These operations recurse on external Lean syntax. They do not by themselves
define an internal grammar or satisfaction relation for all model codes. -/
namespace FFL.FirstOrder.SetTheory.SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native finite lists: empty set for nil and a Kuratowski pair for cons. -/
noncomputable def quoteList : List V → V
  | [] => ∅
  | x :: xs => ⟨x, quoteList xs⟩ₖ

@[simp] theorem quoteList_nil : quoteList ([] : List V) = ∅ := rfl
@[simp] theorem quoteList_cons (x : V) (xs : List V) :
    quoteList (x :: xs) = ⟨x, quoteList xs⟩ₖ := rfl

private theorem pair_ne_empty (x y : V) : ⟨x, y⟩ₖ ≠ (∅ : V) := by
  intro h
  have hx : ({x} : V) ∈ ⟨x, y⟩ₖ := by simp [kpair]
  rw [h] at hx
  exact not_mem_empty hx

theorem quoteList_injective : Function.Injective (quoteList (V := V)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => exact (pair_ne_empty y (quoteList ys) h.symm).elim
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => exact (pair_ne_empty x (quoteList xs) h).elim
    | cons y ys =>
      obtain ⟨hxy, hTail⟩ := kpair_inj h
      exact congrArg₂ List.cons hxy (ih hTail)

/-- An external finite vector becomes a native set-list in index order. -/
noncomputable def quoteVector {k : ℕ} (v : Fin k → V) : V := quoteList (List.ofFn v)

@[simp] theorem quoteVector_zero (v : Fin 0 → V) : quoteVector v = ∅ := by
  simp [quoteVector]

@[simp] theorem quoteVector_succ {k : ℕ} (v : Fin (k + 1) → V) :
    quoteVector v = ⟨v 0, quoteVector (fun i : Fin k ↦ v i.succ)⟩ₖ := by
  simp only [quoteVector, List.ofFn_succ, quoteList_cons]

theorem quoteVector_injective (k : ℕ) :
    Function.Injective (quoteVector : (Fin k → V) → V) := by
  intro v w h
  exact List.ofFn_injective (quoteList_injective h)

/-- The finite-ordinal leaves used for tags, arities, and bound indices. -/
noncomputable def natCode (n : ℕ) : V := (n : V)

private theorem natCode_injective : Function.Injective (natCode (V := V)) := by
  intro n
  induction n with
  | zero =>
    intro m h
    cases m with
    | zero => rfl
    | succ m =>
      have he : (∅ : V) = succ (m : V) := h
      exact (not_mem_empty (he.symm ▸ mem_succ_self (m : V))).elim
  | succ n ih =>
    intro m h
    cases m with
    | zero =>
      have he : succ (n : V) = (∅ : V) := h
      exact (not_mem_empty (he ▸ mem_succ_self (n : V))).elim
    | succ m => exact congrArg Nat.succ (ih (succ_inj.mp h))

@[simp] theorem natCode_eq_iff (n m : ℕ) : natCode (V := V) n = natCode m ↔ n = m :=
  natCode_injective.eq_iff

variable {L : Language} {ξ : Type*}

/-- Symbol and free-variable codes are supplied explicitly. No encoding,
countability, or definability assumption is made about those external maps. -/
noncomputable def quoteTerm (funcCode : ∀ k, L.Func k → V) (freeCode : ξ → V)
    {n : ℕ} : Semiterm L ξ n → V
  | .bvar i => ⟨natCode 0, natCode (i : ℕ)⟩ₖ
  | .fvar x => ⟨natCode 1, freeCode x⟩ₖ
  | .func (arity := k) f v =>
      ⟨natCode 2, ⟨natCode k,
        ⟨funcCode k f, quoteVector (fun i ↦ quoteTerm funcCode freeCode (v i))⟩ₖ⟩ₖ⟩ₖ

@[simp] theorem quoteTerm_bvar (funcCode : ∀ k, L.Func k → V) (freeCode : ξ → V)
    {n : ℕ} (i : Fin n) :
    quoteTerm funcCode freeCode (.bvar i) = ⟨(0 : V), ((i : ℕ) : V)⟩ₖ := rfl

@[simp] theorem quoteTerm_fvar (funcCode : ∀ k, L.Func k → V) (freeCode : ξ → V)
    {n : ℕ} (x : ξ) :
    quoteTerm funcCode freeCode (.fvar x : Semiterm L ξ n) = ⟨(1 : V), freeCode x⟩ₖ := rfl

@[simp] theorem quoteTerm_func (funcCode : ∀ k, L.Func k → V) (freeCode : ξ → V)
    {n k : ℕ} (f : L.Func k) (v : Fin k → Semiterm L ξ n) :
    quoteTerm funcCode freeCode (.func f v) =
      ⟨(2 : V), ⟨(k : V),
        ⟨funcCode k f, quoteVector (fun i ↦ quoteTerm funcCode freeCode (v i))⟩ₖ⟩ₖ⟩ₖ := rfl

/-- Injective symbol and free-variable maps preserve the complete external
term structure, including the arity and ordered argument vector. -/
theorem quoteTerm_injective (funcCode : ∀ k, L.Func k → V) (freeCode : ξ → V)
    (hFunc : ∀ k, Function.Injective (funcCode k)) (hFree : Function.Injective freeCode)
    (n : ℕ) : Function.Injective (quoteTerm funcCode freeCode : Semiterm L ξ n → V) := by
  intro t
  induction t with
  | bvar i =>
    intro u h
    cases u with
    | bvar j =>
      simp only [quoteTerm, kpair_iff, natCode_eq_iff, true_and] at h
      exact congrArg Semiterm.bvar (Fin.ext h)
    | fvar _ => simp [quoteTerm, kpair_iff] at h
    | func _ _ => simp [quoteTerm, kpair_iff] at h
  | fvar x =>
    intro u h
    cases u with
    | bvar _ => simp [quoteTerm, kpair_iff] at h
    | fvar y =>
      simp only [quoteTerm, kpair_iff, true_and] at h
      exact congrArg Semiterm.fvar (hFree h)
    | func _ _ => simp [quoteTerm, kpair_iff] at h
  | @func k f v ih =>
    intro u h
    cases u with
    | bvar _ => simp [quoteTerm, kpair_iff] at h
    | fvar _ => simp [quoteTerm, kpair_iff] at h
    | @func l g w =>
      simp only [quoteTerm, kpair_iff, natCode_eq_iff, true_and] at h
      obtain ⟨hArity, hSymbol, hArgs⟩ := h
      subst l
      have hFG := hFunc k hSymbol
      subst g
      apply congrArg (Semiterm.func f)
      funext i
      exact ih i (congrFun (quoteVector_injective k hArgs) i)

/-- Formula tags follow the eight constructors of the existing NNF syntax.
Negation is already represented by the external rel/nrel and dual connectives. -/
noncomputable def quoteFormula (funcCode : ∀ k, L.Func k → V)
    (relCode : ∀ k, L.Rel k → V) (freeCode : ξ → V) : {n : ℕ} → Semiformula L ξ n → V
  | _, .rel (arity := k) r v =>
      ⟨natCode 0, ⟨natCode k,
        ⟨relCode k r, quoteVector (fun i ↦ quoteTerm funcCode freeCode (v i))⟩ₖ⟩ₖ⟩ₖ
  | _, .nrel (arity := k) r v =>
      ⟨natCode 1, ⟨natCode k,
        ⟨relCode k r, quoteVector (fun i ↦ quoteTerm funcCode freeCode (v i))⟩ₖ⟩ₖ⟩ₖ
  | _, .verum => ⟨natCode 2, (∅ : V)⟩ₖ
  | _, .falsum => ⟨natCode 3, (∅ : V)⟩ₖ
  | _, .and φ ψ =>
      ⟨natCode 4,
        ⟨quoteFormula funcCode relCode freeCode φ, quoteFormula funcCode relCode freeCode ψ⟩ₖ⟩ₖ
  | _, .or φ ψ =>
      ⟨natCode 5,
        ⟨quoteFormula funcCode relCode freeCode φ, quoteFormula funcCode relCode freeCode ψ⟩ₖ⟩ₖ
  | _, .all φ => ⟨natCode 6, quoteFormula funcCode relCode freeCode φ⟩ₖ
  | _, .exs φ => ⟨natCode 7, quoteFormula funcCode relCode freeCode φ⟩ₖ

section FormulaEquations
variable (funcCode : ∀ k, L.Func k → V) (relCode : ∀ k, L.Rel k → V) (freeCode : ξ → V)
variable {n k : ℕ}

@[simp] theorem quoteFormula_rel (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    quoteFormula funcCode relCode freeCode (.rel r v) =
      ⟨(0 : V), ⟨(k : V),
        ⟨relCode k r, quoteVector (fun i ↦ quoteTerm funcCode freeCode (v i))⟩ₖ⟩ₖ⟩ₖ := rfl
@[simp] theorem quoteFormula_nrel (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    quoteFormula funcCode relCode freeCode (.nrel r v) =
      ⟨(1 : V), ⟨(k : V),
        ⟨relCode k r, quoteVector (fun i ↦ quoteTerm funcCode freeCode (v i))⟩ₖ⟩ₖ⟩ₖ := rfl
@[simp] theorem quoteFormula_verum :
    quoteFormula funcCode relCode freeCode (.verum : Semiformula L ξ n) =
      ⟨(2 : V), (∅ : V)⟩ₖ := rfl
@[simp] theorem quoteFormula_falsum :
    quoteFormula funcCode relCode freeCode (.falsum : Semiformula L ξ n) =
      ⟨(3 : V), (∅ : V)⟩ₖ := rfl
@[simp] theorem quoteFormula_and (φ ψ : Semiformula L ξ n) :
    quoteFormula funcCode relCode freeCode (.and φ ψ) =
      ⟨(4 : V), ⟨quoteFormula funcCode relCode freeCode φ,
        quoteFormula funcCode relCode freeCode ψ⟩ₖ⟩ₖ := rfl
@[simp] theorem quoteFormula_or (φ ψ : Semiformula L ξ n) :
    quoteFormula funcCode relCode freeCode (.or φ ψ) =
      ⟨(5 : V), ⟨quoteFormula funcCode relCode freeCode φ,
        quoteFormula funcCode relCode freeCode ψ⟩ₖ⟩ₖ := rfl
@[simp] theorem quoteFormula_all (φ : Semiformula L ξ (n + 1)) :
    quoteFormula funcCode relCode freeCode (.all φ) =
      ⟨(6 : V), quoteFormula funcCode relCode freeCode φ⟩ₖ := rfl
@[simp] theorem quoteFormula_exs (φ : Semiformula L ξ (n + 1)) :
    quoteFormula funcCode relCode freeCode (.exs φ) =
      ⟨(7 : V), quoteFormula funcCode relCode freeCode φ⟩ₖ := rfl
end FormulaEquations

/-- Quotation is structurally faithful for a fixed variable context whenever
the supplied symbol and free-variable code maps are injective. This is an
external syntax theorem, not a decoding assertion for arbitrary model sets. -/
theorem quoteFormula_injective (funcCode : ∀ k, L.Func k → V)
    (relCode : ∀ k, L.Rel k → V) (freeCode : ξ → V)
    (hFunc : ∀ k, Function.Injective (funcCode k))
    (hRel : ∀ k, Function.Injective (relCode k)) (hFree : Function.Injective freeCode)
    (n : ℕ) :
    Function.Injective (quoteFormula funcCode relCode freeCode : Semiformula L ξ n → V) := by
  intro φ
  induction φ using Semiformula.rec' with
  | @hverum n =>
    intro ψ h
    cases ψ with
    | verum => rfl
    | _ => simp [quoteFormula, kpair_iff] at h
  | @hfalsum n =>
    intro ψ h
    cases ψ with
    | falsum => rfl
    | _ => simp [quoteFormula, kpair_iff] at h
  | @hrel n k r v =>
    intro ψ h
    cases ψ with
    | rel s w =>
      rename_i l
      simp only [quoteFormula, kpair_iff, natCode_eq_iff, true_and] at h
      obtain ⟨hArity, hSymbol, hArgs⟩ := h
      subst l
      have hRS := hRel k hSymbol
      subst s
      apply congrArg (Semiformula.rel r)
      funext i
      exact quoteTerm_injective funcCode freeCode hFunc hFree n
        (congrFun (quoteVector_injective k hArgs) i)
    | _ => simp [quoteFormula, kpair_iff] at h
  | @hnrel n k r v =>
    intro ψ h
    cases ψ with
    | nrel s w =>
      rename_i l
      simp only [quoteFormula, kpair_iff, natCode_eq_iff, true_and] at h
      obtain ⟨hArity, hSymbol, hArgs⟩ := h
      subst l
      have hRS := hRel k hSymbol
      subst s
      apply congrArg (Semiformula.nrel r)
      funext i
      exact quoteTerm_injective funcCode freeCode hFunc hFree n
        (congrFun (quoteVector_injective k hArgs) i)
    | _ => simp [quoteFormula, kpair_iff] at h
  | @hand n φ ψ ihφ ihψ =>
    intro χ h
    cases χ with
    | and φ' ψ' =>
      simp only [quoteFormula, kpair_iff, true_and] at h
      exact congrArg₂ Semiformula.and (ihφ h.1) (ihψ h.2)
    | _ => simp [quoteFormula, kpair_iff] at h
  | @hor n φ ψ ihφ ihψ =>
    intro χ h
    cases χ with
    | or φ' ψ' =>
      simp only [quoteFormula, kpair_iff, true_and] at h
      exact congrArg₂ Semiformula.or (ihφ h.1) (ihψ h.2)
    | _ => simp [quoteFormula, kpair_iff] at h
  | @hall n φ ih =>
    intro ψ h
    cases ψ with
    | all φ' =>
      simp only [quoteFormula, kpair_iff, true_and] at h
      exact congrArg Semiformula.all (ih h)
    | _ => simp [quoteFormula, kpair_iff] at h
  | @hexs n φ ih =>
    intro ψ h
    cases ψ with
    | exs φ' =>
      simp only [quoteFormula, kpair_iff, true_and] at h
      exact congrArg Semiformula.exs (ih h)
    | _ => simp [quoteFormula, kpair_iff] at h

/-- Every native pair is nonordinal, so these trees cannot be mistaken for
von Neumann natural-number codes. -/
theorem pair_not_isOrdinal (x y : V) : ¬ IsOrdinal ⟨x, y⟩ₖ := by
  intro hOrd
  have := hOrd
  have hNe : IsNonempty ⟨x, y⟩ₖ := ⟨{x}, by simp [kpair]⟩
  have hEmpty : (∅ : V) ∈ ⟨x, y⟩ₖ := IsOrdinal.empty_mem_iff_nonempty.mpr hNe
  have hCases : (∅ : V) = {x} ∨ (∅ : V) = {x, y} := by simpa [kpair] using hEmpty
  rcases hCases with h | h
  · exact not_mem_empty (h.symm ▸ (show x ∈ ({x} : V) by simp))
  · exact not_mem_empty (h.symm ▸ (show x ∈ ({x, y} : V) by simp))

theorem quoteTerm_not_isOrdinal (funcCode : ∀ k, L.Func k → V) (freeCode : ξ → V)
    {n : ℕ} (t : Semiterm L ξ n) : ¬ IsOrdinal (quoteTerm funcCode freeCode t) := by
  cases t <;> exact pair_not_isOrdinal _ _

theorem quoteFormula_not_isOrdinal (funcCode : ∀ k, L.Func k → V)
    (relCode : ∀ k, L.Rel k → V) (freeCode : ξ → V)
    {n : ℕ} (φ : Semiformula L ξ n) : ¬ IsOrdinal (quoteFormula funcCode relCode freeCode φ) := by
  cases φ <;> exact pair_not_isOrdinal _ _

/-- The set language has no function symbols. -/
noncomputable def setFuncCode : ∀ k, (ℒₛₑₜ).Func k → V := fun _ f ↦ Empty.elim f

/-- Equality and membership get distinct native symbol tags. -/
noncomputable def setRelCode : ∀ k, (ℒₛₑₜ).Rel k → V
  | _, .eq => 0
  | _, .mem => 1

noncomputable def quoteSetSemisentence {n : ℕ} (φ : Semisentence ℒₛₑₜ n) : V :=
  quoteFormula setFuncCode setRelCode Empty.elim φ

noncomputable def quoteSetSentence (σ : Sentence ℒₛₑₜ) : V := quoteSetSemisentence σ

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem setFuncCode_injective (k : ℕ) : Function.Injective (setFuncCode (V := V) k) := by
  intro f
  exact Empty.elim f

theorem setRelCode_injective (k : ℕ) : Function.Injective (setRelCode (V := V) k) := by
  intro r s h
  cases r <;> cases s <;> simp [setRelCode] at h ⊢

theorem quoteSetSemisentence_injective (n : ℕ) :
    Function.Injective (quoteSetSemisentence (V := V) : Semisentence ℒₛₑₜ n → V) :=
  quoteFormula_injective setFuncCode setRelCode Empty.elim setFuncCode_injective
    setRelCode_injective (by intro x; exact Empty.elim x) n

theorem quoteSetSentence_injective : Function.Injective (quoteSetSentence (V := V)) :=
  quoteSetSemisentence_injective 0

@[simp] theorem quoteSetSemisentence_verum (n : ℕ) :
    quoteSetSemisentence (⊤ : Semisentence ℒₛₑₜ n) = ⟨(2 : V), (∅ : V)⟩ₖ := rfl

@[simp] theorem quoteSetSemisentence_eq {n : ℕ} (i j : Fin n) :
    quoteSetSemisentence (Semiformula.rel Language.Set.Rel.eq ![.bvar i, .bvar j]) =
      ⟨(0 : V), ⟨(2 : V), ⟨(0 : V), quoteList
        [⟨(0 : V), ((i : ℕ) : V)⟩ₖ, ⟨(0 : V), ((j : ℕ) : V)⟩ₖ]⟩ₖ⟩ₖ⟩ₖ := by
  simp [quoteSetSemisentence, quoteFormula, setRelCode,
    quoteVector, List.ofFn_succ, quoteList, natCode]

@[simp] theorem quoteSetSemisentence_mem {n : ℕ} (i j : Fin n) :
    quoteSetSemisentence (Semiformula.rel Language.Set.Rel.mem ![.bvar i, .bvar j]) =
      ⟨(0 : V), ⟨(2 : V), ⟨(1 : V), quoteList
        [⟨(0 : V), ((i : ℕ) : V)⟩ₖ, ⟨(0 : V), ((j : ℕ) : V)⟩ₖ]⟩ₖ⟩ₖ⟩ₖ := by
  simp [quoteSetSemisentence, quoteFormula, setRelCode,
    quoteVector, List.ofFn_succ, quoteList, natCode]

theorem quoteSetSentence_not_isOrdinal (σ : Sentence ℒₛₑₜ) :
    ¬ IsOrdinal (quoteSetSentence (V := V) σ) := quoteFormula_not_isOrdinal _ _ _ σ

end FFL.FirstOrder.SetTheory.SetSyntaxQuotation
end

/-! ### InternalAssignment -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The empty native assignment, also when the carrier is empty. -/
noncomputable def internalEmptyAssignment : V := ∅

theorem IsInternalAssignment.empty (A : V) : IsInternalAssignment A (0 : V) (∅ : V) := by
  refine ⟨zero_mem_ω, ?_⟩
  apply mem_function.intro (empty_subset _)
  intro i hi
  exact False.elim (not_mem_empty (by simpa only [zero_def] using hi))

theorem internalEmptyAssignment_valid (A : V) :
    IsInternalAssignment A (0 : V) (internalEmptyAssignment : V) := IsInternalAssignment.empty A

/-- Every index in succ n is zero or the successor of an index in n.
In particular the statement includes the empty original context n = 0. -/
theorem internalAssignmentIndex_cases {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ succ n) :
    i = (0 : V) ∨ ∃ j ∈ n, i = succ j := by
  have hAll : ∀ n ∈ (ω : V), ∀ i ∈ succ n,
      i = (0 : V) ∨ ∃ j ∈ n, i = succ j := by
    apply naturalNumber_induction (P := fun n ↦ ∀ i ∈ succ n,
      i = (0 : V) ∨ ∃ j ∈ n, i = succ j) (by zdef)
    · intro i hi
      rcases mem_succ_iff.mp hi with he | hi
      · exact Or.inl he
      · exact False.elim (not_mem_empty (by simpa only [zero_def] using hi))
    · intro n _hn ih i hi
      rcases mem_succ_iff.mp hi with rfl | hi
      · exact Or.inr ⟨n, mem_succ_self n, rfl⟩
      · rcases ih i hi with he | ⟨j, hj, he⟩
        · exact Or.inl he
        · exact Or.inr ⟨j, mem_succ_iff.mpr (Or.inr hj), he⟩
  exact hAll n hn i hi

private theorem assignment_zero_mem_succ {n : V} (hn : n ∈ (ω : V)) : (0 : V) ∈ succ n := by
  have := IsOrdinal.nat hn
  have hZero : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using hZero

private theorem assignment_succ_mem_succ {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    succ i ∈ succ n := by
  have hOrdN := IsOrdinal.nat hn
  have hOrdI := IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hi)
  have hSub : succ i ⊆ n := fun x hx ↦
    (mem_succ_iff.mp hx).elim (fun h ↦ h ▸ hi) (fun h ↦ hOrdN.transitive _ hi _ h)
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp hSub)

/-- De Bruijn prepend as Separation on a fixed product. Index zero gets
the new value; every successor index gets the old value at its predecessor.
No Replacement, nonempty-context hypothesis, or choice is used. -/
noncomputable def assignmentPrepend (A n a v : V) : V :=
  {p ∈ (succ n) ×ˢ A ;
    (kpair.π₁ p = (0 : V) ∧ kpair.π₂ p = a) ∨
      ∃ i ∈ n, kpair.π₁ p = succ i ∧ kpair.π₂ p = v ‘ i}

@[simp] theorem pair_mem_assignmentPrepend {A n a v i y : V} :
    ⟨i, y⟩ₖ ∈ assignmentPrepend A n a v ↔
      (i ∈ succ n ∧ y ∈ A) ∧
        ((i = (0 : V) ∧ y = a) ∨ ∃ j ∈ n, i = succ j ∧ y = v ‘ j) := by
  simp only [assignmentPrepend, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]

instance assignmentPrepend.definable : ℒₛₑₜ-function₄[V] assignmentPrepend := by
  have hd : ℒₛₑₜ-relation₅[V] (fun g A n a v ↦ ∀ p,
    p ∈ g ↔ p ∈ (succ n) ×ˢ A ∧
      ((kpair.π₁ p = (0 : V) ∧ kpair.π₂ p = a) ∨
        ∃ i ∈ n, kpair.π₁ p = succ i ∧ kpair.π₂ p = v ‘ i)) := by zdef
  apply hd.of_iff
  intro w
  change w 0 = assignmentPrepend (w 1) (w 2) (w 3) (w 4) ↔ _
  simp only [mem_ext_iff, assignmentPrepend, mem_sep_iff]

/-- Prepending preserves native assignment validity, including n = 0. -/
theorem IsInternalAssignment.prepend {A n a v : V}
    (hv : IsInternalAssignment A n v) (ha : a ∈ A) :
    IsInternalAssignment A (succ n) (assignmentPrepend A n a v) := by
  refine ⟨ω_succ_closed hv.1, ?_⟩
  apply mem_function.intro sep_subset
  intro i hi
  rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j, hj, rfl⟩
  · refine ⟨a, pair_mem_assignmentPrepend.mpr ⟨⟨hi, ha⟩, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    intro y hy
    rcases (pair_mem_assignmentPrepend.mp hy).2 with ⟨_, he⟩ | ⟨j, _hj, he, _⟩
    · exact he
    · have hBad := mem_succ_self j
      rw [← he, zero_def] at hBad
      exact False.elim (not_mem_empty hBad)
  · have hValue : v ‘ j ∈ A := range_subset_of_mem_function hv.2 _ (value_mem_range hv.2 hj)
    refine ⟨v ‘ j, pair_mem_assignmentPrepend.mpr
      ⟨⟨hi, hValue⟩, Or.inr ⟨j, hj, rfl, rfl⟩⟩, ?_⟩
    intro y hy
    rcases (pair_mem_assignmentPrepend.mp hy).2 with ⟨he, _⟩ | ⟨k, _hk, he, hy⟩
    · exact False.elim (not_mem_empty (by simpa only [he, zero_def] using mem_succ_self j))
    · simpa only [succ_inj.mp he] using hy

theorem assignmentPrepend_zero {A n a v : V}
    (hv : IsInternalAssignment A n v) (ha : a ∈ A) :
    (assignmentPrepend A n a v) ‘ (0 : V) = a :=
  value_eq_of_kpair_mem (hv.prepend ha).2
    (pair_mem_assignmentPrepend.mpr ⟨⟨assignment_zero_mem_succ hv.1, ha⟩, Or.inl ⟨rfl, rfl⟩⟩)

theorem assignmentPrepend_succ {A n a v i : V}
    (hv : IsInternalAssignment A n v) (ha : a ∈ A) (hi : i ∈ n) :
    (assignmentPrepend A n a v) ‘ (succ i) = v ‘ i :=
  value_eq_of_kpair_mem (hv.prepend ha).2 (pair_mem_assignmentPrepend.mpr
    ⟨⟨assignment_succ_mem_succ hv.1 hi,
      range_subset_of_mem_function hv.2 _ (value_mem_range hv.2 hi)⟩,
      Or.inr ⟨i, hi, rfl, rfl⟩⟩)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetStructure -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The set language has an empty set of function symbols at every arity. -/
noncomputable def internalSetFunctionFamily : V := (ω : V) ×ˢ ({∅} : V)

instance internalSetFunctionFamily.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetFunctionFamily (V := V)) := by
  unfold internalSetFunctionFamily
  zdef

/-- The only relation-symbol codes are equality `0` and membership `1`,
both of arity `2`. The codomain bound `{∅,2}` keeps this a Z construction. -/
noncomputable def internalSetRelationFamily : V :=
  {p ∈ (ω : V) ×ˢ doubleton (∅ : V) (2 : V) ;
    (kpair.π₁ p = 2 ∧ kpair.π₂ p = 2) ∨
    (kpair.π₁ p ≠ 2 ∧ kpair.π₂ p = ∅)}

instance internalSetRelationFamily.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetRelationFamily (V := V)) := by
  have hd : ℒₛₑₜ-predicate[V] (fun R ↦ ∀ p,
      p ∈ R ↔ p ∈ (ω : V) ×ˢ doubleton (∅ : V) (2 : V) ∧
        ((kpair.π₁ p = 2 ∧ kpair.π₂ p = 2) ∨
        (kpair.π₁ p ≠ 2 ∧ kpair.π₂ p = ∅))) := by zdef
  apply Language.Definable.of_iff hd
  intro v
  change v 0 = internalSetRelationFamily ↔ _
  simp only [mem_ext_iff, internalSetRelationFamily, mem_sep_iff]

/-- Native membership-language data, using the same symbol tags as
`SetSyntaxQuotation.setRelCode`. -/
noncomputable def internalSetLanguage : V :=
  ⟨internalSetFunctionFamily, internalSetRelationFamily⟩ₖ

instance internalSetLanguage.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetLanguage (V := V)) := by
  unfold internalSetLanguage
  zdef

theorem internalSetFunctionFamily_mem_function :
    internalSetFunctionFamily (V := V) ∈ ({∅} : V) ^ (ω : V) := by
  apply mem_function.intro (fun _ h ↦ h)
  intro n hn
  refine ⟨∅, by simp [hn], ?_⟩
  intro y hy
  exact mem_singleton_iff.mp (kpair_mem_iff.mp hy).2

@[simp] theorem internalSetFunctionFamily_value {n : V} (hn : n ∈ (ω : V)) :
    internalSetFunctionFamily ‘ n = ∅ :=
  value_eq_of_kpair_mem internalSetFunctionFamily_mem_function
    (by simp [internalSetFunctionFamily, hn])

@[simp] theorem kpair_mem_internalSetRelationFamily {n y : V} :
    ⟨n, y⟩ₖ ∈ internalSetRelationFamily (V := V) ↔ n ∈ (ω : V) ∧
      ((n = 2 ∧ y = 2) ∨ (n ≠ 2 ∧ y = ∅)) := by
  simp only [internalSetRelationFamily, mem_sep_iff, kpair_mem_iff,
    mem_doubleton_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  constructor
  · exact fun h ↦ ⟨h.1.1, h.2⟩
  · rintro ⟨hn, h⟩
    exact ⟨⟨hn, by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp⟩, h⟩

theorem internalSetRelationFamily_mem_function :
    internalSetRelationFamily (V := V) ∈ doubleton (∅ : V) (2 : V) ^ (ω : V) := by
  apply mem_function.intro sep_subset
  intro n hn
  by_cases h : n = 2
  · subst n
    refine ⟨2, by simp, ?_⟩
    intro y hy
    exact ((kpair_mem_internalSetRelationFamily.mp hy).2.resolve_right (by simp)).2
  · refine ⟨∅, by simp [hn, h], ?_⟩
    intro y hy
    exact ((kpair_mem_internalSetRelationFamily.mp hy).2.resolve_left
      (fun hh ↦ h hh.1)).2

@[simp] theorem internalSetRelationFamily_value_two :
    internalSetRelationFamily ‘ (2 : V) = 2 :=
  value_eq_of_kpair_mem internalSetRelationFamily_mem_function (by simp)

theorem internalSetRelationFamily_value_of_ne {n : V} (hn : n ∈ (ω : V)) (h : n ≠ 2) :
    internalSetRelationFamily ‘ n = ∅ :=
  value_eq_of_kpair_mem internalSetRelationFamily_mem_function (by simp [hn, h])

theorem internalSetLanguage_isInternalLanguage :
    IsInternalLanguage (internalSetLanguage (V := V)) := by
  simpa only [IsInternalLanguage, internalSetLanguage, kpair.π₁_kpair, kpair.π₂_kpair] using
    ⟨True.intro, IsFunction.of_mem internalSetFunctionFamily_mem_function,
      domain_eq_of_mem_function internalSetFunctionFamily_mem_function,
      IsFunction.of_mem internalSetRelationFamily_mem_function,
      domain_eq_of_mem_function internalSetRelationFamily_mem_function⟩

@[simp] theorem internalFunctionSymbols_internalSetLanguage :
    internalFunctionSymbols (internalSetLanguage (V := V)) = ∅ := by
  apply subset_empty_iff_eq_empty.mp
  intro p hp
  obtain ⟨hpProd, hpSym⟩ := mem_sep_iff.mp hp
  obtain ⟨n, hn, s, _hs, rfl⟩ := mem_prod_iff.mp hpProd
  have : s ∈ internalSetFunctionFamily ‘ n := by
    simpa only [internalSetLanguage, kpair.π₁_kpair, kpair.π₂_kpair] using hpSym
  rw [internalSetFunctionFamily_value hn] at this
  exact False.elim (not_mem_empty this)

@[simp] theorem internalRelationSymbols_internalSetLanguage :
    internalRelationSymbols (internalSetLanguage (V := V)) =
      doubleton (⟨(2 : V), (0 : V)⟩ₖ) (⟨(2 : V), (1 : V)⟩ₖ) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpProd, hpSym⟩ := mem_sep_iff.mp hp
    obtain ⟨n, hn, s, _hs, rfl⟩ := mem_prod_iff.mp hpProd
    have hs : s ∈ internalSetRelationFamily ‘ n := by
      simpa only [internalSetLanguage, kpair.π₁_kpair, kpair.π₂_kpair] using hpSym
    by_cases h : n = 2
    · subst n
      rw [internalSetRelationFamily_value_two, mem_two_iff] at hs
      rcases hs with rfl | rfl <;> simp
    · rw [internalSetRelationFamily_value_of_ne hn h] at hs
      exact False.elim (not_mem_empty hs)
  · intro hp
    have hTwoRange : (2 : V) ∈ range (internalSetRelationFamily (V := V)) := by
      simpa only [internalSetRelationFamily_value_two] using
        value_mem_range internalSetRelationFamily_mem_function (two_mem_ω (V := V))
    rcases mem_doubleton_iff.mp hp with rfl | rfl <;>
      apply mem_sep_iff.mpr <;> constructor
    · exact kpair_mem_iff.mpr ⟨two_mem_ω,
        mem_sUnion_iff.mpr ⟨2, by simpa [internalSetLanguage] using hTwoRange, by simp⟩⟩
    · simp [internalSetLanguage]
    · exact kpair_mem_iff.mpr ⟨two_mem_ω,
        mem_sUnion_iff.mpr ⟨2, by simpa [internalSetLanguage] using hTwoRange, by simp⟩⟩
    · simp [internalSetLanguage]

/-- Equality on native two-tuples of elements of `A`. -/
noncomputable def internalSetEquality (A : V) : V :=
  {v ∈ A ^ (2 : V) ; v ‘ (0 : V) = v ‘ (1 : V)}

/-- Inherited membership on native two-tuples of elements of `A`. -/
noncomputable def internalSetMembership (A : V) : V :=
  {v ∈ A ^ (2 : V) ; v ‘ (0 : V) ∈ v ‘ (1 : V)}

instance internalSetEquality.definable : ℒₛₑₜ-function₁[V] internalSetEquality := by
  have hd : ℒₛₑₜ-relation[V] (fun R A ↦ ∀ v,
      v ∈ R ↔ v ∈ A ^ (2 : V) ∧ v ‘ (0 : V) = v ‘ (1 : V)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = internalSetEquality (v 1) ↔ _
  simp only [mem_ext_iff, internalSetEquality, mem_sep_iff]

instance internalSetMembership.definable : ℒₛₑₜ-function₁[V] internalSetMembership := by
  have hd : ℒₛₑₜ-relation[V] (fun R A ↦ ∀ v,
      v ∈ R ↔ v ∈ A ^ (2 : V) ∧ v ‘ (0 : V) ∈ v ‘ (1 : V)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = internalSetMembership (v 1) ↔ _
  simp only [mem_ext_iff, internalSetMembership, mem_sep_iff]

@[simp] theorem mem_internalSetEquality {A v : V} :
    v ∈ internalSetEquality A ↔ v ∈ A ^ (2 : V) ∧ v ‘ (0 : V) = v ‘ (1 : V) := mem_sep_iff

@[simp] theorem mem_internalSetMembership {A v : V} :
    v ∈ internalSetMembership A ↔ v ∈ A ^ (2 : V) ∧ v ‘ (0 : V) ∈ v ‘ (1 : V) := mem_sep_iff

/-- A finite interpretation graph, indexed by arity-tagged relation codes. -/
noncomputable def internalSetRelationInterpretation (A : V) : V :=
  insert ⟨⟨(2 : V), (0 : V)⟩ₖ, internalSetEquality A⟩ₖ
    {⟨⟨(2 : V), (1 : V)⟩ₖ, internalSetMembership A⟩ₖ}

instance internalSetRelationInterpretation.definable :
    ℒₛₑₜ-function₁[V] internalSetRelationInterpretation := by
  unfold internalSetRelationInterpretation
  zdef

instance internalSetRelationInterpretation_isFunction (A : V) :
    IsFunction (internalSetRelationInterpretation A) := by
  apply IsFunction.insert
  simp [mem_domain_iff, kpair_iff]

@[simp] theorem domain_internalSetRelationInterpretation (A : V) :
    domain (internalSetRelationInterpretation A) =
      doubleton (⟨(2 : V), (0 : V)⟩ₖ) (⟨(2 : V), (1 : V)⟩ₖ) := by
  ext p
  simp [internalSetRelationInterpretation, mem_domain_iff, kpair_iff]

@[simp] theorem internalSetRelationInterpretation_eq (A : V) :
    (internalSetRelationInterpretation A) ‘ (⟨(2 : V), (0 : V)⟩ₖ) = internalSetEquality A := by
  apply (IsFunction.value_eq_iff_kpair_mem (by simp)).mpr
  simp [internalSetRelationInterpretation]

@[simp] theorem internalSetRelationInterpretation_mem (A : V) :
    (internalSetRelationInterpretation A) ‘ (⟨(2 : V), (1 : V)⟩ₖ) = internalSetMembership A := by
  apply (IsFunction.value_eq_iff_kpair_mem (by simp)).mpr
  simp [internalSetRelationInterpretation]

/-- The native membership structure on `A`: empty function interpretation,
and equality/membership relations inherited from the ambient universe. -/
noncomputable def internalSetStructure (A : V) : V :=
  ⟨A, ⟨(∅ : V), internalSetRelationInterpretation A⟩ₖ⟩ₖ

instance internalSetStructure.definable : ℒₛₑₜ-function₁[V] internalSetStructure := by
  unfold internalSetStructure
  zdef

@[simp] theorem internalSetStructure_carrier (A : V) :
    kpair.π₁ (internalSetStructure A) = A := by simp [internalSetStructure]

theorem internalSetStructure_isInternalStructure {A : V} (hA : IsNonempty A) :
    IsInternalStructure internalSetLanguage (internalSetStructure A) := by
  simp only [IsInternalStructure, internalSetStructure, kpair.π₁_kpair, kpair.π₂_kpair,
    internalFunctionSymbols_internalSetLanguage, internalRelationSymbols_internalSetLanguage,
    domain_empty, domain_internalSetRelationInterpretation]
  refine ⟨internalSetLanguage_isInternalLanguage, True.intro, hA, inferInstance, True.intro,
    ?_, inferInstance, True.intro, ?_⟩
  · intro p hp
    exact False.elim (not_mem_empty hp)
  · intro p hp
    rcases mem_doubleton_iff.mp hp with rfl | rfl
    · rw [kpair.π₁_kpair, internalSetRelationInterpretation_eq]
      exact sep_subset
    · rw [kpair.π₁_kpair, internalSetRelationInterpretation_mem]
      exact sep_subset

/-- Quoted external equality and membership symbols are present in the
native language at exactly their external arity. -/
theorem setRelCode_mem_internalSetLanguage {k : ℕ} (r : (ℒₛₑₜ).Rel k) :
    ⟨(k : V), SetSyntaxQuotation.setRelCode k r⟩ₖ ∈
      internalRelationSymbols (internalSetLanguage (V := V)) := by
  cases r <;> simp [SetSyntaxQuotation.setRelCode]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSyntax -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native set-language variables. Their indices and free-variable names
are internal sets, not external Lean syntax objects. -/
noncomputable def internalSetBvar (i : V) : V := ⟨(0 : V), i⟩ₖ
noncomputable def internalSetFvar (x : V) : V := ⟨(1 : V), x⟩ₖ

instance internalSetBvar.definable : ℒₛₑₜ-function₁[V] internalSetBvar := by
  unfold internalSetBvar
  zdef
instance internalSetFvar.definable : ℒₛₑₜ-function₁[V] internalSetFvar := by
  unfold internalSetFvar
  zdef

@[simp] theorem internalSetBvar_inj {i j : V} : internalSetBvar i = internalSetBvar j ↔ i = j := by
  simp only [internalSetBvar, kpair_iff, true_and]
@[simp] theorem internalSetFvar_inj {x y : V} : internalSetFvar x = internalSetFvar y ↔ x = y := by
  simp only [internalSetFvar, kpair_iff, true_and]
@[simp] theorem internalSetBvar_ne_fvar (i x : V) : internalSetBvar i ≠ internalSetFvar x := by
  simp [internalSetBvar, internalSetFvar, kpair_iff]
@[simp] theorem internalSetFvar_ne_bvar (x i : V) : internalSetFvar x ≠ internalSetBvar i := by
  exact (internalSetBvar_ne_fvar i x).symm

/-- Uniform native term grammar, including nonstandard finite contexts.
The pure set language has no function-symbol terms. -/
def IsInternalSetTerm (X n t : V) : Prop :=
  n ∈ (ω : V) ∧ ((∃ i ∈ n, t = internalSetBvar i) ∨ ∃ x ∈ X, t = internalSetFvar x)

instance IsInternalSetTerm.definable : ℒₛₑₜ-relation₃[V] IsInternalSetTerm := by
  unfold IsInternalSetTerm
  zdef

@[simp] theorem isInternalSetTerm_bvar_iff {X n i : V} :
    IsInternalSetTerm X n (internalSetBvar i) ↔ n ∈ (ω : V) ∧ i ∈ n := by
  simp [IsInternalSetTerm]
@[simp] theorem isInternalSetTerm_fvar_iff {X n x : V} :
    IsInternalSetTerm X n (internalSetFvar x) ↔ n ∈ (ω : V) ∧ x ∈ X := by
  simp [IsInternalSetTerm]

/-- Atomic codes match the quotation's arity-two, two-term native list.
Relation tag 0 is equality and tag 1 is membership; polarity has its own tag. -/
noncomputable def internalSetRel (r t u : V) : V :=
  ⟨(0 : V), ⟨(2 : V), ⟨r, ⟨t, ⟨u, (∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ
noncomputable def internalSetNRel (r t u : V) : V :=
  ⟨(1 : V), ⟨(2 : V), ⟨r, ⟨t, ⟨u, (∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ

instance internalSetRel.definable : ℒₛₑₜ-function₃[V] internalSetRel := by
  unfold internalSetRel
  zdef
instance internalSetNRel.definable : ℒₛₑₜ-function₃[V] internalSetNRel := by
  unfold internalSetNRel
  zdef

noncomputable def internalSetEq (t u : V) : V := internalSetRel 0 t u
noncomputable def internalSetMem (t u : V) : V := internalSetRel 1 t u
noncomputable def internalSetNe (t u : V) : V := internalSetNRel 0 t u
noncomputable def internalSetNotMem (t u : V) : V := internalSetNRel 1 t u

instance internalSetEq.definable : ℒₛₑₜ-function₂[V] internalSetEq := by
  unfold internalSetEq; zdef
instance internalSetMem.definable : ℒₛₑₜ-function₂[V] internalSetMem := by
  unfold internalSetMem; zdef
instance internalSetNe.definable : ℒₛₑₜ-function₂[V] internalSetNe := by
  unfold internalSetNe; zdef
instance internalSetNotMem.definable : ℒₛₑₜ-function₂[V] internalSetNotMem := by
  unfold internalSetNotMem; zdef

noncomputable def internalSetVerum : V := ⟨(2 : V), (∅ : V)⟩ₖ
noncomputable def internalSetFalsum : V := ⟨(3 : V), (∅ : V)⟩ₖ
noncomputable def internalSetAnd (p q : V) : V := ⟨(4 : V), ⟨p, q⟩ₖ⟩ₖ
noncomputable def internalSetOr (p q : V) : V := ⟨(5 : V), ⟨p, q⟩ₖ⟩ₖ
noncomputable def internalSetAll (p : V) : V := ⟨(6 : V), p⟩ₖ
noncomputable def internalSetExs (p : V) : V := ⟨(7 : V), p⟩ₖ

instance internalSetVerum.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetVerum : V) := by unfold internalSetVerum; zdef
instance internalSetFalsum.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetFalsum : V) := by unfold internalSetFalsum; zdef
instance internalSetAnd.definable : ℒₛₑₜ-function₂[V] internalSetAnd := by
  unfold internalSetAnd; zdef
instance internalSetOr.definable : ℒₛₑₜ-function₂[V] internalSetOr := by
  unfold internalSetOr; zdef
instance internalSetAll.definable : ℒₛₑₜ-function₁[V] internalSetAll := by
  unfold internalSetAll; zdef
instance internalSetExs.definable : ℒₛₑₜ-function₁[V] internalSetExs := by
  unfold internalSetExs; zdef

section Quotation
variable {ξ : Type*} (freeCode : ξ → V)

@[simp] theorem quoteSetTerm_bvar {n : ℕ} (i : Fin n) :
    SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode (.bvar i) =
      internalSetBvar ((i : ℕ) : V) := rfl
@[simp] theorem quoteSetTerm_fvar {n : ℕ} (x : ξ) :
    SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode
        (.fvar x : Semiterm ℒₛₑₜ ξ n) =
      internalSetFvar (freeCode x) := rfl

private theorem natCast_mem_of_lt {i n : ℕ} (hi : i < n) : (i : V) ∈ (n : V) := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    change (i : V) ∈ succ (n : V)
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi | rfl
    · exact mem_succ_iff.mpr (Or.inr (ih hi))
    · exact mem_succ_self _

theorem IsInternalSetTerm.quoteTerm {X : V} (hFree : ∀ x, freeCode x ∈ X)
    {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n) :
    IsInternalSetTerm X (n : V)
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode t) := by
  cases t with
  | bvar i => exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω n, natCast_mem_of_lt i.isLt⟩
  | fvar x => exact isInternalSetTerm_fvar_iff.mpr ⟨ofNat_mem_ω n, hFree x⟩
  | func f _ => exact Empty.elim f

@[simp] theorem quoteSetFormula_rel {n : ℕ} (r : (ℒₛₑₜ).Rel 2)
    (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode (.rel r v) =
      internalSetRel (SetSyntaxQuotation.setRelCode 2 r)
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode (v 0))
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode (v 1)) := by
  simp [SetSyntaxQuotation.quoteFormula, SetSyntaxQuotation.quoteVector, List.ofFn_succ,
    SetSyntaxQuotation.quoteList, SetSyntaxQuotation.natCode, internalSetRel]

@[simp] theorem quoteSetFormula_nrel {n : ℕ} (r : (ℒₛₑₜ).Rel 2)
    (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode (.nrel r v) =
      internalSetNRel (SetSyntaxQuotation.setRelCode 2 r)
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode (v 0))
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode (v 1)) := by
  simp [SetSyntaxQuotation.quoteFormula, SetSyntaxQuotation.quoteVector, List.ofFn_succ,
    SetSyntaxQuotation.quoteList, SetSyntaxQuotation.natCode, internalSetNRel]

@[simp] theorem quoteSetFormula_verum (n : ℕ) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (⊤ : Semiformula ℒₛₑₜ ξ n) =
      (internalSetVerum : V) := rfl
@[simp] theorem quoteSetFormula_falsum (n : ℕ) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (⊥ : Semiformula ℒₛₑₜ ξ n) =
      (internalSetFalsum : V) := rfl
@[simp] theorem quoteSetFormula_and {n : ℕ} (p q : Semiformula ℒₛₑₜ ξ n) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (p ⋏ q) =
      internalSetAnd
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode freeCode p)
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode freeCode q) := rfl
@[simp] theorem quoteSetFormula_or {n : ℕ} (p q : Semiformula ℒₛₑₜ ξ n) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (p ⋎ q) =
      internalSetOr
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode freeCode p)
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode freeCode q) := rfl
@[simp] theorem quoteSetFormula_all {n : ℕ} (p : Semiformula ℒₛₑₜ ξ (n + 1)) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (∀¹ p) =
      internalSetAll
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode freeCode p) := rfl
@[simp] theorem quoteSetFormula_exs {n : ℕ} (p : Semiformula ℒₛₑₜ ξ (n + 1)) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (∃¹ p) =
      internalSetExs
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode freeCode p) := rfl
end Quotation

section RankBounds

/-- Generic native-pair rank bounds, reusable beyond syntax. -/
theorem rank_lt_kpair_left (x y : V) : rank x ∈ rank ⟨x, y⟩ₖ := by
  have hInner : rank x ∈ rank ({x} : V) := rank_lt_of_mem (by simp)
  have hOuter : rank ({x} : V) ∈ rank ⟨x, y⟩ₖ := rank_lt_of_mem (by simp [kpair])
  exact (rank_isOrdinal ⟨x, y⟩ₖ).transitive _ hOuter _ hInner

theorem rank_lt_kpair_right (x y : V) : rank y ∈ rank ⟨x, y⟩ₖ := by
  have hInner : rank y ∈ rank ({x, y} : V) := rank_lt_of_mem (by simp)
  have hOuter : rank ({x, y} : V) ∈ rank ⟨x, y⟩ₖ := rank_lt_of_mem (by simp [kpair])
  exact (rank_isOrdinal ⟨x, y⟩ₖ).transitive _ hOuter _ hInner

theorem rank_lt_internalSetAnd_left (p q : V) : rank p ∈ rank (internalSetAnd p q) :=
  (rank_isOrdinal (internalSetAnd p q)).transitive _
    (rank_lt_kpair_right _ _) _ (rank_lt_kpair_left p q)
theorem rank_lt_internalSetAnd_right (p q : V) : rank q ∈ rank (internalSetAnd p q) :=
  (rank_isOrdinal (internalSetAnd p q)).transitive _
    (rank_lt_kpair_right _ _) _ (rank_lt_kpair_right p q)
theorem rank_lt_internalSetOr_left (p q : V) : rank p ∈ rank (internalSetOr p q) :=
  (rank_isOrdinal (internalSetOr p q)).transitive _
    (rank_lt_kpair_right _ _) _ (rank_lt_kpair_left p q)
theorem rank_lt_internalSetOr_right (p q : V) : rank q ∈ rank (internalSetOr p q) :=
  (rank_isOrdinal (internalSetOr p q)).transitive _
    (rank_lt_kpair_right _ _) _ (rank_lt_kpair_right p q)
theorem rank_lt_internalSetAll (p : V) : rank p ∈ rank (internalSetAll p) := rank_lt_kpair_right _ _
theorem rank_lt_internalSetExs (p : V) : rank p ∈ rank (internalSetExs p) := rank_lt_kpair_right _ _
end RankBounds
end
end FFL.FirstOrder.SetTheory

/-! ### SetCodeNames -/

namespace FFL.FirstOrder.SetTheory
section
/-- Closed finite set constructions can be named by formulas even though
the pure membership language has no closed terms. -/
inductive SetCodeExpr
  | empty : SetCodeExpr
  | succ : SetCodeExpr → SetCodeExpr
  | pair : SetCodeExpr → SetCodeExpr → SetCodeExpr

namespace SetCodeExpr

def nat : ℕ → SetCodeExpr
  | 0 => .empty
  | n + 1 => .succ (nat n)

/-- A parameter-free formula naming the value of the construction. -/
def name : SetCodeExpr → Semisentence ℒₛₑₜ 1
  | .empty => isEmpty
  | .succ a => f“z. ∃ x, !(name a) x ∧ !isSucc z x”
  | .pair a b => f“z. ∃ x y, !(name a) x ∧ !(name b) y ∧ !kpair.dfn z x y”

/-- Apply a unary formula to a formula-named code, without introducing
constant symbols or a model-dependent parameter assignment. -/
def applyTo (a : SetCodeExpr) (φ : Semisentence ℒₛₑₜ 1) : Sentence ℒₛₑₜ :=
  f“∃ z, !(name a) z ∧ !φ z”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def value : SetCodeExpr → V
  | .empty => ∅
  | .succ a => SetTheory.succ (value a)
  | .pair a b => ⟨value a, value b⟩ₖ

@[simp] theorem value_nat (n : ℕ) : (nat n).value = (n : V) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg SetTheory.succ ih

@[simp] theorem eval_name (a : SetCodeExpr) (e : Fin 1 → V) :
    V ⊧/e a.name ↔ e 0 = a.value := by
  induction a generalizing e with
  | empty => simpa [name, value, isEmpty, IsEmpty] using
      (isEmpty_iff_eq_empty (x := e 0))
  | succ a ih => simp [name, value, ih]
  | pair a b ihA ihB => simp [name, value, ihA, ihB]

theorem existsUnique_name (a : SetCodeExpr) : ∃! x : V, V ⊧/![x] a.name := by
  refine ⟨a.value, (eval_name a _).mpr rfl, ?_⟩
  intro x hx
  exact (eval_name a _).mp hx

@[simp] theorem models_applyTo (a : SetCodeExpr) (φ : Semisentence ℒₛₑₜ 1) :
    V↓[ℒₛₑₜ] ⊧ a.applyTo φ ↔ V ⊧/![a.value] φ := by
  simp [applyTo, models_iff]

end SetCodeExpr
end
end FFL.FirstOrder.SetTheory

/-! ### SetNumeralEquality -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Equality of native numeral literals reflects equality of their external
indices. `no_index` lets the generic simplification rule match concrete
numerals, which Lean's discrimination tree otherwise indexes separately. -/
@[simp] theorem ofNat_eq_iff (n m : ℕ) :
    (no_index (OfNat.ofNat n) : V) = no_index (OfNat.ofNat m) ↔ n = m :=
  SetSyntaxQuotation.natCode_eq_iff n m
end
end FFL.FirstOrder.SetTheory

/-! ### InternalAssignmentQuotation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Only the quotation of a specified external natural has these standard
indices. This does not identify arbitrary internal naturals with external
finite ordinals. -/
theorem mem_natCast_iff_exists_fin (n : ℕ) (x : V) :
    x ∈ (n : V) ↔ ∃ i : Fin n, x = ((i : ℕ) : V) := by
  induction n with
  | zero => simp [zero_def]
  | succ n ih =>
    change x ∈ succ (n : V) ↔ ∃ i : Fin (n + 1), x = ((i : ℕ) : V)
    rw [mem_succ_iff]
    constructor
    · rintro (rfl | hx)
      · exact ⟨Fin.last n, rfl⟩
      · obtain ⟨i, rfl⟩ := ih.mp hx
        exact ⟨i.castSucc, rfl⟩
    · rintro ⟨i, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hi | hi
      · exact Or.inr (ih.mpr ⟨⟨i, hi⟩, rfl⟩)
      · exact Or.inl (congrArg (fun k : ℕ ↦ (k : V)) hi)

/-- Native finite-ordinal index comparison for external natural numbers.
This concerns their standard finite quotations, not arbitrary internal naturals. -/
theorem SetSyntaxQuotation.natCode_mem_iff (i n : ℕ) :
    natCode (V := V) i ∈ natCode (V := V) n ↔ i < n := by
  induction n with
  | zero => simp [natCode, zero_def]
  | succ n ih =>
    change natCode (V := V) i ∈ succ (natCode (V := V) n) ↔ i < n + 1
    rw [mem_succ_iff, natCode_eq_iff, ih]
    omega

/-- Quote an external finite tuple as a native assignment graph. The
recursion is on external finite syntax; each step is bounded Separation
through assignmentPrepend, including the initial empty context. -/
noncomputable def quoteInternalAssignment (A : V) : {n : ℕ} → (Fin n → V) → V
  | 0, _ => ∅
  | n + 1, e => assignmentPrepend A (n : V) (e 0)
      (quoteInternalAssignment A (fun i : Fin n ↦ e i.succ))

@[simp] theorem quoteInternalAssignment_empty (A : V) (e : Fin 0 → V) :
    quoteInternalAssignment A e = ∅ := rfl

/-- Quotation commutes literally with the de Bruijn tuple prepend. -/
@[simp] theorem quoteInternalAssignment_cons (A a : V) {n : ℕ} (e : Fin n → V) :
    quoteInternalAssignment A (a :> e) =
      assignmentPrepend A (n : V) a (quoteInternalAssignment A e) := rfl

theorem quoteInternalAssignment_valid {A : V} {n : ℕ} (e : Fin n → V)
    (hA : ∀ i, e i ∈ A) : IsInternalAssignment A (n : V) (quoteInternalAssignment A e) := by
  induction n with
  | zero => exact IsInternalAssignment.empty A
  | succ n ih =>
    change IsInternalAssignment A (succ (n : V))
      (assignmentPrepend A (n : V) (e 0) (quoteInternalAssignment A (fun i : Fin n ↦ e i.succ)))
    exact (ih (fun i : Fin n ↦ e i.succ) (fun i ↦ hA i.succ)).prepend (hA 0)

/-- Each quoted finite index retrieves exactly the corresponding external
tuple entry. No conversion of arbitrary internal naturals is asserted. -/
theorem quoteInternalAssignment_value {A : V} : ∀ {n : ℕ} (e : Fin n → V),
    (∀ i, e i ∈ A) → ∀ i : Fin n,
      (quoteInternalAssignment A e) ‘ (SetSyntaxQuotation.natCode (i : ℕ)) = e i := by
  intro n
  induction n with
  | zero => intro e _hA i; exact Fin.elim0 i
  | succ n ih =>
    intro e hA i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact assignmentPrepend_zero
        (quoteInternalAssignment_valid (fun j : Fin n ↦ e j.succ) (fun j ↦ hA j.succ)) (hA 0)
    · have hTail := quoteInternalAssignment_valid (fun j : Fin n ↦ e j.succ) (fun j ↦ hA j.succ)
      change (assignmentPrepend A (n : V) (e 0)
        (quoteInternalAssignment A (fun j : Fin n ↦ e j.succ))) ‘
          (succ (SetSyntaxQuotation.natCode (j : ℕ))) = e j.succ
      rw [assignmentPrepend_succ hTail (hA 0)
        ((SetSyntaxQuotation.natCode_mem_iff (j : ℕ) n).mpr j.isLt)]
      exact ih (fun j : Fin n ↦ e j.succ) (fun j ↦ hA j.succ) j

theorem quoteInternalAssignment_domain {A : V} {n : ℕ} (e : Fin n → V)
    (hA : ∀ i, e i ∈ A) : domain (quoteInternalAssignment A e) = (n : V) :=
  (quoteInternalAssignment_valid e hA).domain_eq

/-- Graph membership at a quoted index is the corresponding literal
tuple value, not merely equality of a totalized function value. -/
theorem pair_mem_quoteInternalAssignment_iff {A : V} {n : ℕ} (e : Fin n → V)
    (hA : ∀ i, e i ∈ A) (i : Fin n) (y : V) :
    ⟨SetSyntaxQuotation.natCode (i : ℕ), y⟩ₖ ∈ quoteInternalAssignment A e ↔ y = e i := by
  have hv := (quoteInternalAssignment_valid e hA).2
  have hValue := quoteInternalAssignment_value e hA i
  constructor
  · intro hy
    exact (value_eq_of_kpair_mem hv hy).symm.trans hValue
  · intro hy
    obtain ⟨z, _, hiz⟩ := exists_of_mem_function hv (SetSyntaxQuotation.natCode (i : ℕ))
      ((SetSyntaxQuotation.natCode_mem_iff (i : ℕ) n).mpr i.isLt)
    have hzy : z = y := ((value_eq_of_kpair_mem hv hiz).symm.trans hValue).trans hy.symm
    exact hzy ▸ hiz

/-- Valid finite tuple quotation is faithful for each fixed context. -/
theorem quoteInternalAssignment_injective {A : V} {n : ℕ} {e d : Fin n → V}
    (he : ∀ i, e i ∈ A) (hd : ∀ i, d i ∈ A)
    (hEq : quoteInternalAssignment A e = quoteInternalAssignment A d) : e = d := by
  funext i
  exact (quoteInternalAssignment_value e he i).symm.trans
    ((congrArg (fun v : V ↦ v ‘ (SetSyntaxQuotation.natCode (i : ℕ))) hEq).trans
      (quoteInternalAssignment_value d hd i))
end
end FFL.FirstOrder.SetTheory

/-! ### InternalFiniteAssignments -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- All internal finite assignments over A, including the empty assignment.
They form a set already in Z: every such graph is a subset of omega times A. -/
noncomputable def internalFiniteAssignments (A : V) : V :=
  {v ∈ ℘ ((ω : V) ×ˢ A) ; IsFunction v ∧ domain v ∈ (ω : V)}

instance internalFiniteAssignments.definable : ℒₛₑₜ-function₁[V] internalFiniteAssignments := by
  have hd : ℒₛₑₜ-relation[V] (fun S A ↦ ∀ v,
    v ∈ S ↔ v ⊆ (ω : V) ×ˢ A ∧ IsFunction v ∧ domain v ∈ (ω : V)) := by zdef
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalFiniteAssignments, mem_sep_iff, mem_power_iff]
  rfl

theorem mem_internalFiniteAssignments_iff {A v : V} :
    v ∈ internalFiniteAssignments A ↔ IsInternalAssignment A (domain v) v := by
  constructor
  · intro hv
    obtain ⟨hSub, hFun, hDom⟩ := mem_sep_iff.mp hv
    have := hFun
    have hRange : range v ⊆ A := by
      intro y hy
      obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
      exact (kpair_mem_iff.mp ((mem_power_iff.mp hSub) _ hxy)).2
    exact ⟨hDom, mem_function_of_mem_function_of_subset (IsFunction.mem_function v) hRange⟩
  · intro hv
    refine mem_sep_iff.mpr ⟨mem_power_iff.mpr ?_, hv.isFunction, hv.1⟩
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hv.2 _ hp)
    exact kpair_mem_iff.mpr ⟨IsOrdinal.ω.transitive _ hv.1 _ hx, hy⟩

theorem IsInternalAssignment.mem_internalFiniteAssignments {A n v : V}
    (hv : IsInternalAssignment A n v) : v ∈ internalFiniteAssignments A := by
  apply mem_internalFiniteAssignments_iff.mpr
  simpa only [hv.domain_eq] using hv

theorem mem_internalFiniteAssignments_iff_exists {A v : V} :
    v ∈ internalFiniteAssignments A ↔ ∃ n, IsInternalAssignment A n v := by
  exact ⟨fun h ↦ ⟨domain v, mem_internalFiniteAssignments_iff.mp h⟩,
    fun ⟨_, h⟩ ↦ h.mem_internalFiniteAssignments⟩

/-- Evaluation of a set-language term from its native constructor.
Malformed terms are assigned a harmless default branch; all semantic
correctness statements assume the separate native grammar predicate. -/
noncomputable def internalSetTermValue (ε v t : V) : V := by
  classical
  exact if kpair.π₁ t = (0 : V) then v ‘ (kpair.π₂ t) else ε ‘ (kpair.π₂ t)

instance internalSetTermValue.definable : ℒₛₑₜ-function₃[V] internalSetTermValue := by
  have hd : ℒₛₑₜ-relation₄[V] (fun y ε v t ↦
    (kpair.π₁ t = (0 : V) ∧ y = v ‘ (kpair.π₂ t)) ∨
      (kpair.π₁ t ≠ (0 : V) ∧ y = ε ‘ (kpair.π₂ t))) := by zdef
  apply hd.of_iff
  intro w
  change w 0 = internalSetTermValue (w 1) (w 2) (w 3) ↔ _
  unfold internalSetTermValue
  split <;> simp_all

@[simp] theorem internalSetTermValue_bvar (ε v i : V) :
    internalSetTermValue ε v (internalSetBvar i) = v ‘ i := by
  simp [internalSetTermValue, internalSetBvar]

@[simp] theorem internalSetTermValue_fvar (ε v x : V) :
    internalSetTermValue ε v (internalSetFvar x) = ε ‘ x := by
  simp [internalSetTermValue, internalSetFvar]

theorem IsInternalSetTerm.value_mem {X n t A ε v : V}
    (ht : IsInternalSetTerm X n t) (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    internalSetTermValue ε v t ∈ A := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · rw [internalSetTermValue_bvar]
    exact range_subset_of_mem_function hv.2 _ (value_mem_range hv.2 hi)
  · rw [internalSetTermValue_fvar]
    exact range_subset_of_mem_function hε _ (value_mem_range hε hx)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSyntaxDefinitions -/

namespace FFL.FirstOrder.SetTheory
section
/-! Parameter-free graph formulas for the exact native syntax trees.
The output is always the first variable. Numeral tags are formula-named
sets; no closed terms are added to the pure membership language. -/

def internalSetBvar.dfn : Semisentence ℒₛₑₜ 2 := f“p i.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧ !kpair.dfn p z i”

def internalSetFvar.dfn : Semisentence ℒₛₑₜ 2 := f“p x.
  ∃ z, !((SetCodeExpr.nat 1).name) z ∧ !kpair.dfn p z x”

def internalSetRel.dfn : Semisentence ℒₛₑₜ 4 := f“p r t u.
  ∃ z a e, !((SetCodeExpr.nat 0).name) z ∧ !((SetCodeExpr.nat 2).name) a ∧
    !(SetCodeExpr.empty.name) e ∧
    !kpair.dfn p z (!kpair.dfn a (!kpair.dfn r (!kpair.dfn t (!kpair.dfn u e))))”

def internalSetNRel.dfn : Semisentence ℒₛₑₜ 4 := f“p r t u.
  ∃ z a e, !((SetCodeExpr.nat 1).name) z ∧ !((SetCodeExpr.nat 2).name) a ∧
    !(SetCodeExpr.empty.name) e ∧
    !kpair.dfn p z (!kpair.dfn a (!kpair.dfn r (!kpair.dfn t (!kpair.dfn u e))))”

def internalSetVerum.dfn : Semisentence ℒₛₑₜ 1 :=
  (SetCodeExpr.pair (SetCodeExpr.nat 2) SetCodeExpr.empty).name

def internalSetFalsum.dfn : Semisentence ℒₛₑₜ 1 :=
  (SetCodeExpr.pair (SetCodeExpr.nat 3) SetCodeExpr.empty).name

def internalSetAnd.dfn : Semisentence ℒₛₑₜ 3 := f“p a b.
  ∃ z, !((SetCodeExpr.nat 4).name) z ∧ !kpair.dfn p z (!kpair.dfn a b)”

def internalSetOr.dfn : Semisentence ℒₛₑₜ 3 := f“p a b.
  ∃ z, !((SetCodeExpr.nat 5).name) z ∧ !kpair.dfn p z (!kpair.dfn a b)”

def internalSetAll.dfn : Semisentence ℒₛₑₜ 2 := f“p a.
  ∃ z, !((SetCodeExpr.nat 6).name) z ∧ !kpair.dfn p z a”

def internalSetExs.dfn : Semisentence ℒₛₑₜ 2 := f“p a.
  ∃ z, !((SetCodeExpr.nat 7).name) z ∧ !kpair.dfn p z a”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance internalSetBvar.defined :
    ℒₛₑₜ-function₁[V] internalSetBvar via internalSetBvar.dfn :=
  ⟨fun v ↦ by simp [internalSetBvar.dfn, internalSetBvar]⟩

instance internalSetFvar.defined :
    ℒₛₑₜ-function₁[V] internalSetFvar via internalSetFvar.dfn :=
  ⟨fun v ↦ by simp [internalSetFvar.dfn, internalSetFvar]⟩

instance internalSetRel.defined :
    ℒₛₑₜ-function₃[V] internalSetRel via internalSetRel.dfn :=
  ⟨fun v ↦ by simp [internalSetRel.dfn, internalSetRel, SetCodeExpr.value]⟩

instance internalSetNRel.defined :
    ℒₛₑₜ-function₃[V] internalSetNRel via internalSetNRel.dfn :=
  ⟨fun v ↦ by simp [internalSetNRel.dfn, internalSetNRel, SetCodeExpr.value]⟩

instance internalSetVerum.defined :
    ℒₛₑₜ-function₀[V] (internalSetVerum : V) via internalSetVerum.dfn :=
  ⟨fun v ↦ by simp [internalSetVerum.dfn, internalSetVerum, SetCodeExpr.value]⟩

instance internalSetFalsum.defined :
    ℒₛₑₜ-function₀[V] (internalSetFalsum : V) via internalSetFalsum.dfn :=
  ⟨fun v ↦ by simp [internalSetFalsum.dfn, internalSetFalsum, SetCodeExpr.value]⟩

instance internalSetAnd.defined :
    ℒₛₑₜ-function₂[V] internalSetAnd via internalSetAnd.dfn :=
  ⟨fun v ↦ by simp [internalSetAnd.dfn, internalSetAnd]⟩

instance internalSetOr.defined :
    ℒₛₑₜ-function₂[V] internalSetOr via internalSetOr.dfn :=
  ⟨fun v ↦ by simp [internalSetOr.dfn, internalSetOr]⟩

instance internalSetAll.defined :
    ℒₛₑₜ-function₁[V] internalSetAll via internalSetAll.dfn :=
  ⟨fun v ↦ by simp [internalSetAll.dfn, internalSetAll]⟩

instance internalSetExs.defined :
    ℒₛₑₜ-function₁[V] internalSetExs via internalSetExs.dfn :=
  ⟨fun v ↦ by simp [internalSetExs.dfn, internalSetExs]⟩
end
end FFL.FirstOrder.SetTheory

/-! ### SetSentenceNames -/

namespace FFL.FirstOrder.SetTheory
section
namespace SetCodeExpr

def list : List SetCodeExpr → SetCodeExpr
  | [] => .empty
  | x :: xs => .pair x (list xs)

def vector {k : ℕ} (v : Fin k → SetCodeExpr) : SetCodeExpr := list (List.ofFn v)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem value_list (xs : List SetCodeExpr) :
    (list xs).value = SetSyntaxQuotation.quoteList (xs.map (value (V := V))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [list, value, List.map_cons,
      SetSyntaxQuotation.quoteList_cons, ih]

@[simp] theorem value_vector {k : ℕ} (v : Fin k → SetCodeExpr) :
    (vector v).value = SetSyntaxQuotation.quoteVector (fun i ↦ (v i).value (V := V)) := by
  simp only [vector, value_list, SetSyntaxQuotation.quoteVector, List.map_ofFn]
  rfl

end SetCodeExpr

/-- A closed construction for the native quotation of a pure set term.
Bound indices are finite ordinals, not new constant symbols. -/
def setTermCodeExpr {n : ℕ} : Semiterm ℒₛₑₜ Empty n → SetCodeExpr
  | .bvar i => .pair (.nat 0) (.nat i.val)
  | .fvar x => Empty.elim x
  | .func f _ => Empty.elim f

def setRelCodeExpr : ∀ k, (ℒₛₑₜ).Rel k → SetCodeExpr
  | _, .eq => .nat 0
  | _, .mem => .nat 1

/-- A model-independent closed construction for each external formula's
native set-tree quotation. This does not enumerate nonstandard formulas. -/
def setFormulaCodeExpr : {n : ℕ} → Semisentence ℒₛₑₜ n → SetCodeExpr
  | _, .rel (arity := k) r v => .pair (.nat 0) (.pair (.nat k)
      (.pair (setRelCodeExpr k r) (.vector (fun i ↦ setTermCodeExpr (v i)))))
  | _, .nrel (arity := k) r v => .pair (.nat 1) (.pair (.nat k)
      (.pair (setRelCodeExpr k r) (.vector (fun i ↦ setTermCodeExpr (v i)))))
  | _, .verum => .pair (.nat 2) .empty
  | _, .falsum => .pair (.nat 3) .empty
  | _, .and φ ψ => .pair (.nat 4) (.pair (setFormulaCodeExpr φ) (setFormulaCodeExpr ψ))
  | _, .or φ ψ => .pair (.nat 5) (.pair (setFormulaCodeExpr φ) (setFormulaCodeExpr ψ))
  | _, .all φ => .pair (.nat 6) (setFormulaCodeExpr φ)
  | _, .exs φ => .pair (.nat 7) (setFormulaCodeExpr φ)

/-- Parameter-free formula naming the quoted code of one external sentence. -/
def setSentenceCodeName (σ : Sentence ℒₛₑₜ) : Semisentence ℒₛₑₜ 1 :=
  (setFormulaCodeExpr σ).name

/-- Formula substitution by a named native quotation, valid in the pure
membership language despite its lack of closed terms. -/
def applyToSetSentenceCode (φ : Semisentence ℒₛₑₜ 1) (σ : Sentence ℒₛₑₜ) : Sentence ℒₛₑₜ :=
  (setFormulaCodeExpr σ).applyTo φ

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem value_setTermCodeExpr {n : ℕ} (t : Semiterm ℒₛₑₜ Empty n) :
    (setTermCodeExpr t).value = SetSyntaxQuotation.quoteTerm
      (V := V) SetSyntaxQuotation.setFuncCode Empty.elim t := by
  cases t with
  | bvar i => simp [setTermCodeExpr, SetCodeExpr.value,
      SetSyntaxQuotation.quoteTerm, SetSyntaxQuotation.natCode]
  | fvar x => exact Empty.elim x
  | func f _ => exact Empty.elim f

@[simp] theorem value_setRelCodeExpr {k : ℕ} (r : (ℒₛₑₜ).Rel k) :
    (setRelCodeExpr k r).value = SetSyntaxQuotation.setRelCode (V := V) k r := by
  cases r <;> rfl

@[simp] theorem value_setFormulaCodeExpr {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    (setFormulaCodeExpr φ).value = SetSyntaxQuotation.quoteSetSemisentence (V := V) φ := by
  induction φ with
  | rel r v => simp [setFormulaCodeExpr, SetCodeExpr.value,
      SetSyntaxQuotation.quoteSetSemisentence, SetSyntaxQuotation.quoteFormula,
      SetSyntaxQuotation.natCode]
  | nrel r v => simp [setFormulaCodeExpr, SetCodeExpr.value,
      SetSyntaxQuotation.quoteSetSemisentence, SetSyntaxQuotation.quoteFormula,
      SetSyntaxQuotation.natCode]
  | verum => rfl
  | falsum => rfl
  | and φ ψ ihφ ihψ => simp only [setFormulaCodeExpr, SetCodeExpr.value,
      SetCodeExpr.value_nat, ihφ, ihψ, SetSyntaxQuotation.quoteSetSemisentence,
      SetSyntaxQuotation.quoteFormula, SetSyntaxQuotation.natCode]
  | or φ ψ ihφ ihψ => simp only [setFormulaCodeExpr, SetCodeExpr.value,
      SetCodeExpr.value_nat, ihφ, ihψ, SetSyntaxQuotation.quoteSetSemisentence,
      SetSyntaxQuotation.quoteFormula, SetSyntaxQuotation.natCode]
  | all φ ih => simp only [setFormulaCodeExpr, SetCodeExpr.value,
      SetCodeExpr.value_nat, ih, SetSyntaxQuotation.quoteSetSemisentence,
      SetSyntaxQuotation.quoteFormula, SetSyntaxQuotation.natCode]
  | exs φ ih => simp only [setFormulaCodeExpr, SetCodeExpr.value,
      SetCodeExpr.value_nat, ih, SetSyntaxQuotation.quoteSetSemisentence,
      SetSyntaxQuotation.quoteFormula, SetSyntaxQuotation.natCode]

@[simp] theorem eval_setSentenceCodeName (σ : Sentence ℒₛₑₜ) (e : Fin 1 → V) :
    V ⊧/e (setSentenceCodeName σ) ↔ e 0 = SetSyntaxQuotation.quoteSetSentence σ := by
  simp [setSentenceCodeName, SetSyntaxQuotation.quoteSetSentence]

theorem existsUnique_setSentenceCodeName (σ : Sentence ℒₛₑₜ) :
    ∃! x : V, V ⊧/![x] (setSentenceCodeName σ) :=
  (setFormulaCodeExpr σ).existsUnique_name

@[simp] theorem models_applyToSetSentenceCode (φ : Semisentence ℒₛₑₜ 1)
    (σ : Sentence ℒₛₑₜ) :
    V↓[ℒₛₑₜ] ⊧ applyToSetSentenceCode φ σ ↔
      V ⊧/![SetSyntaxQuotation.quoteSetSentence σ] φ := by
  simp [applyToSetSentenceCode, SetSyntaxQuotation.quoteSetSentence]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFormula -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def internalSetFormulaRelClause (X n code : V) : Prop :=
  ∃ r t u, code = internalSetRel r t u ∧ r ∈ (2 : V) ∧
    IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u
def internalSetFormulaNRelClause (X n code : V) : Prop :=
  ∃ r t u, code = internalSetNRel r t u ∧ r ∈ (2 : V) ∧
    IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u
def internalSetFormulaAndClause (n code H : V) : Prop :=
  ∃ p q, code = internalSetAnd p q ∧ n ∈ H ‘ p ∧ n ∈ H ‘ q
def internalSetFormulaOrClause (n code H : V) : Prop :=
  ∃ p q, code = internalSetOr p q ∧ n ∈ H ‘ p ∧ n ∈ H ‘ q
def internalSetFormulaAllClause (n code H : V) : Prop :=
  ∃ p, code = internalSetAll p ∧ succ n ∈ H ‘ p
def internalSetFormulaExsClause (n code H : V) : Prop :=
  ∃ p, code = internalSetExs p ∧ succ n ∈ H ‘ p

instance internalSetFormulaRelClause.definable :
    ℒₛₑₜ-relation₃[V] internalSetFormulaRelClause := by
  unfold internalSetFormulaRelClause
  zdef
instance internalSetFormulaNRelClause.definable :
    ℒₛₑₜ-relation₃[V] internalSetFormulaNRelClause := by
  unfold internalSetFormulaNRelClause
  zdef
instance internalSetFormulaAndClause.definable :
    ℒₛₑₜ-relation₃[V] internalSetFormulaAndClause := by
  unfold internalSetFormulaAndClause
  zdef
instance internalSetFormulaOrClause.definable :
    ℒₛₑₜ-relation₃[V] internalSetFormulaOrClause := by
  unfold internalSetFormulaOrClause
  zdef
instance internalSetFormulaAllClause.definable :
    ℒₛₑₜ-relation₃[V] internalSetFormulaAllClause := by
  unfold internalSetFormulaAllClause
  zdef
instance internalSetFormulaExsClause.definable :
    ℒₛₑₜ-relation₃[V] internalSetFormulaExsClause := by
  unfold internalSetFormulaExsClause
  zdef

def internalSetFormulaStepBody (X n code H : V) : Prop :=
  internalSetFormulaRelClause X n code ∨ internalSetFormulaNRelClause X n code ∨
  code = internalSetVerum ∨ code = internalSetFalsum ∨
  internalSetFormulaAndClause n code H ∨ internalSetFormulaOrClause n code H ∨
  internalSetFormulaAllClause n code H ∨ internalSetFormulaExsClause n code H

instance internalSetFormulaStepBody.definable :
    ℒₛₑₜ-relation₄[V] internalSetFormulaStepBody := by
  unfold internalSetFormulaStepBody
  zdef

/-- The native grammar step only consults the lower-rank history.
Its values are sets of internal finite context lengths. -/
noncomputable def internalSetFormulaStep (X code H : V) : V :=
  {n ∈ (ω : V) ; internalSetFormulaStepBody X n code H}

instance internalSetFormulaStep.definable :
    ℒₛₑₜ-function₃[V] internalSetFormulaStep := by
  have hd : ℒₛₑₜ-relation₄[V] (fun Y X code H ↦
      ∀ n, n ∈ Y ↔ n ∈ (ω : V) ∧ internalSetFormulaStepBody X n code H) := by
    zdef
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, internalSetFormulaStep, mem_sep_iff]
  rfl

theorem internalSetFormulaStep_partial_definable (X : V) :
    ℒₛₑₜ-function₂[V] (internalSetFormulaStep X) :=
  Language.DefinableFunction₃.comp
    (Language.DefinableFunction.const X)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)


/-- A single uniform native rank recursion, not an external recursion
over quotations. It includes nonstandard finite contexts and codes. -/
noncomputable def internalSetFormulaContexts (X code : V) : V :=
  rankRecursion (internalSetFormulaStep X) (internalSetFormulaStep_partial_definable X) code

instance internalSetFormulaContexts.definable :
    ℒₛₑₜ-function₂[V] internalSetFormulaContexts :=
  rankRecursion_parameter_definable internalSetFormulaStep internalSetFormulaStep.definable

def IsInternalSetFormula (X n code : V) : Prop :=
  n ∈ internalSetFormulaContexts X code

instance IsInternalSetFormula.definable :
    ℒₛₑₜ-relation₃[V] IsInternalSetFormula := by
  unfold IsInternalSetFormula
  zdef

/-- All lower-rank formula-context values, with their native codes as keys. -/
noncomputable def internalSetFormulaHistory (X code : V) : V :=
  classFunctionRestriction (internalSetFormulaContexts X) (by zdef)
    (cumulativeHierarchy (rank code))

theorem internalSetFormulaContexts_eq (X code : V) :
    internalSetFormulaContexts X code =
      internalSetFormulaStep X code (internalSetFormulaHistory X code) := by
  exact rankRecursion_eq (internalSetFormulaStep X) (by zdef) code

theorem internalSetFormulaHistory_value {X child code : V}
    (h : rank child ∈ rank code) :
    (internalSetFormulaHistory X code) ‘ (child) = internalSetFormulaContexts X child := by
  exact rankRecursion_history_value (internalSetFormulaStep X) (by zdef) h

theorem internalSetFormulaContexts_subset_omega (X code : V) :
    internalSetFormulaContexts X code ⊆ (ω : V) := by
  rw [internalSetFormulaContexts_eq]
  intro n hn
  exact (mem_sep_iff.mp hn).1

theorem IsInternalSetFormula.context_mem_omega {X n code : V}
    (h : IsInternalSetFormula X n code) : n ∈ (ω : V) :=
  internalSetFormulaContexts_subset_omega X code n h

private theorem internalSetFormulaStep_rel_iff (X n H : V) (r t u : V) :
    n ∈ internalSetFormulaStep X (internalSetRel r t u) H ↔
      n ∈ (ω : V) ∧ r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

private theorem internalSetFormulaStep_nrel_iff (X n H : V) (r t u : V) :
    n ∈ internalSetFormulaStep X (internalSetNRel r t u) H ↔
      n ∈ (ω : V) ∧ r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

private theorem internalSetFormulaStep_verum_iff (X n H : V) :
    n ∈ internalSetFormulaStep X (internalSetVerum) H ↔
      n ∈ (ω : V) := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

private theorem internalSetFormulaStep_falsum_iff (X n H : V) :
    n ∈ internalSetFormulaStep X (internalSetFalsum) H ↔
      n ∈ (ω : V) := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

private theorem internalSetFormulaStep_and_iff (X n H : V) (p q : V) :
    n ∈ internalSetFormulaStep X (internalSetAnd p q) H ↔
      n ∈ (ω : V) ∧ n ∈ H ‘ p ∧ n ∈ H ‘ q := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

private theorem internalSetFormulaStep_or_iff (X n H : V) (p q : V) :
    n ∈ internalSetFormulaStep X (internalSetOr p q) H ↔
      n ∈ (ω : V) ∧ n ∈ H ‘ p ∧ n ∈ H ‘ q := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

private theorem internalSetFormulaStep_all_iff (X n H : V) (p : V) :
    n ∈ internalSetFormulaStep X (internalSetAll p) H ↔
      n ∈ (ω : V) ∧ succ n ∈ H ‘ p := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

private theorem internalSetFormulaStep_exs_iff (X n H : V) (p : V) :
    n ∈ internalSetFormulaStep X (internalSetExs p) H ↔
      n ∈ (ω : V) ∧ succ n ∈ H ‘ p := by
  simp [internalSetFormulaStep, internalSetFormulaStepBody,
    internalSetFormulaRelClause, internalSetFormulaNRelClause,
    internalSetFormulaAndClause, internalSetFormulaOrClause,
    internalSetFormulaAllClause, internalSetFormulaExsClause,
    internalSetRel, internalSetNRel,
    internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
    internalSetAll, internalSetExs, kpair_iff]

@[simp] theorem isInternalSetFormula_rel_iff {X n r t u : V} :
    IsInternalSetFormula X n (internalSetRel r t u) ↔
      n ∈ (ω : V) ∧ r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_rel_iff]

@[simp] theorem isInternalSetFormula_nrel_iff {X n r t u : V} :
    IsInternalSetFormula X n (internalSetNRel r t u) ↔
      n ∈ (ω : V) ∧ r ∈ (2 : V) ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_nrel_iff]

@[simp] theorem isInternalSetFormula_verum_iff {X n : V} :
    IsInternalSetFormula X n internalSetVerum ↔ n ∈ (ω : V) := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_verum_iff]

@[simp] theorem isInternalSetFormula_falsum_iff {X n : V} :
    IsInternalSetFormula X n internalSetFalsum ↔ n ∈ (ω : V) := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_falsum_iff]

@[simp] theorem isInternalSetFormula_and_iff {X n p q : V} :
    IsInternalSetFormula X n (internalSetAnd p q) ↔
      IsInternalSetFormula X n p ∧ IsInternalSetFormula X n q := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_and_iff,
    internalSetFormulaHistory_value (rank_lt_internalSetAnd_left p q),
    internalSetFormulaHistory_value (rank_lt_internalSetAnd_right p q)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨IsInternalSetFormula.context_mem_omega h.1, h⟩⟩

@[simp] theorem isInternalSetFormula_or_iff {X n p q : V} :
    IsInternalSetFormula X n (internalSetOr p q) ↔
      IsInternalSetFormula X n p ∧ IsInternalSetFormula X n q := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_or_iff,
    internalSetFormulaHistory_value (rank_lt_internalSetOr_left p q),
    internalSetFormulaHistory_value (rank_lt_internalSetOr_right p q)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨IsInternalSetFormula.context_mem_omega h.1, h⟩⟩

@[simp] theorem isInternalSetFormula_all_iff {X n p : V} :
    IsInternalSetFormula X n (internalSetAll p) ↔
      n ∈ (ω : V) ∧ IsInternalSetFormula X (succ n) p := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_all_iff,
    internalSetFormulaHistory_value (rank_lt_internalSetAll p)]

@[simp] theorem isInternalSetFormula_exs_iff {X n p : V} :
    IsInternalSetFormula X n (internalSetExs p) ↔
      n ∈ (ω : V) ∧ IsInternalSetFormula X (succ n) p := by
  unfold IsInternalSetFormula
  rw [internalSetFormulaContexts_eq, internalSetFormulaStep_exs_iff,
    internalSetFormulaHistory_value (rank_lt_internalSetExs p)]

/-- External quotation is an embedding into the uniform native grammar.
The induction here proves a bridge for quoted formulas; it is not the
definition of native formula validity. -/
theorem IsInternalSetFormula.quoteFormula {ξ : Type*} (freeCode : ξ → V)
    {X : V} (hFree : ∀ x, freeCode x ∈ X) {n : ℕ}
    (φ : Semiformula ℒₛₑₜ ξ n) :
    IsInternalSetFormula X (n : V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode φ) := by
  induction φ using Semiformula.rec' with
  | @hverum n =>
    rw [quoteSetFormula_verum]
    exact isInternalSetFormula_verum_iff.mpr (ofNat_mem_ω n)
  | @hfalsum n =>
    rw [quoteSetFormula_falsum]
    exact isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω n)
  | @hrel n k r v =>
    cases r <;> rw [quoteSetFormula_rel] <;>
      exact isInternalSetFormula_rel_iff.mpr
        ⟨ofNat_mem_ω n, by simp [SetSyntaxQuotation.setRelCode],
          IsInternalSetTerm.quoteTerm freeCode hFree (v 0),
          IsInternalSetTerm.quoteTerm freeCode hFree (v 1)⟩
  | @hnrel n k r v =>
    cases r <;> rw [quoteSetFormula_nrel] <;>
      exact isInternalSetFormula_nrel_iff.mpr
        ⟨ofNat_mem_ω n, by simp [SetSyntaxQuotation.setRelCode],
          IsInternalSetTerm.quoteTerm freeCode hFree (v 0),
          IsInternalSetTerm.quoteTerm freeCode hFree (v 1)⟩
  | @hand n p q ihp ihq =>
    rw [quoteSetFormula_and]
    exact isInternalSetFormula_and_iff.mpr ⟨ihp, ihq⟩
  | @hor n p q ihp ihq =>
    rw [quoteSetFormula_or]
    exact isInternalSetFormula_or_iff.mpr ⟨ihp, ihq⟩
  | @hall n p ih =>
    rw [quoteSetFormula_all]
    exact isInternalSetFormula_all_iff.mpr ⟨ofNat_mem_ω n, ih⟩
  | @hexs n p ih =>
    rw [quoteSetFormula_exs]
    exact isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω n, ih⟩

theorem isInternalSetFormula_quoteSetSemisentence (X : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) :
    IsInternalSetFormula X (n : V) (SetSyntaxQuotation.quoteSetSemisentence φ) :=
  IsInternalSetFormula.quoteFormula Empty.elim (by intro x; exact Empty.elim x) φ
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNegation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem definableFunction_if {k : ℕ}
    {P : (Fin k → V) → Prop} {f g : (Fin k → V) → V}
    (hP : Language.Definable ℒₛₑₜ P)
    (hf : Language.DefinableFunction ℒₛₑₜ f)
    (hg : Language.DefinableFunction ℒₛₑₜ g) :
    Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ @ite V (P w) (Classical.propDecidable _) (f w) (g w)) := by
  classical
  have hR : Language.Definable ℒₛₑₜ (fun w : Fin (k + 1) → V ↦
      (P (w ·.succ) ∧ w 0 = f (w ·.succ)) ∨
        (¬ P (w ·.succ) ∧ w 0 = g (w ·.succ))) :=
    ((Language.Definable.retraction hP Fin.succ).and hf).or
      ((Language.Definable.retraction hP Fin.succ).not.and hg)
  apply Language.Definable.of_iff hR
  intro w
  change w 0 = (if P (w ·.succ) then f (w ·.succ) else g (w ·.succ)) ↔ _
  by_cases h : P (w ·.succ) <;> simp [h]

/-- The total native negation step. Atom payloads are kept intact, while
compound children are read from the lower-rank history. An unrecognized
outer constructor tag receives the empty-set default. -/
noncomputable def internalSetNegStep (p h : V) : V := by
  classical
  exact if kpair.π₁ p = (0 : V) then ⟨(1 : V), kpair.π₂ p⟩ₖ else
    if kpair.π₁ p = (1 : V) then ⟨(0 : V), kpair.π₂ p⟩ₖ else
    if kpair.π₁ p = (2 : V) then internalSetFalsum else
    if kpair.π₁ p = (3 : V) then internalSetVerum else
    if kpair.π₁ p = (4 : V) then
      internalSetOr (h ‘ (kpair.π₁ (kpair.π₂ p))) (h ‘ (kpair.π₂ (kpair.π₂ p))) else
    if kpair.π₁ p = (5 : V) then
      internalSetAnd (h ‘ (kpair.π₁ (kpair.π₂ p))) (h ‘ (kpair.π₂ (kpair.π₂ p))) else
    if kpair.π₁ p = (6 : V) then internalSetExs (h ‘ (kpair.π₂ p)) else
    if kpair.π₁ p = (7 : V) then internalSetAll (h ‘ (kpair.π₂ p)) else ∅

instance internalSetNegStep.definable : ℒₛₑₜ-function₂[V] internalSetNegStep := by
  unfold internalSetNegStep
  apply definableFunction_if (by zdef)
  · zdef
  · apply definableFunction_if (by zdef)
    · zdef
    · apply definableFunction_if (by zdef)
      · zdef
      · apply definableFunction_if (by zdef)
        · zdef
        · apply definableFunction_if (by zdef)
          · zdef
          · apply definableFunction_if (by zdef)
            · zdef
            · apply definableFunction_if (by zdef)
              · zdef
              · apply definableFunction_if (by zdef)
                · zdef
                · zdef

private theorem negStep_rel (r t u h : V) :
    internalSetNegStep (internalSetRel r t u) h = internalSetNRel r t u := by
  simp [internalSetNegStep, internalSetRel, internalSetNRel]

private theorem negStep_nrel (r t u h : V) :
    internalSetNegStep (internalSetNRel r t u) h = internalSetRel r t u := by
  simp [internalSetNegStep, internalSetRel, internalSetNRel]

private theorem negStep_verum (h : V) :
    internalSetNegStep internalSetVerum h = internalSetFalsum := by
  simp [internalSetNegStep, internalSetVerum]

private theorem negStep_falsum (h : V) :
    internalSetNegStep internalSetFalsum h = internalSetVerum := by
  simp [internalSetNegStep, internalSetFalsum]

private theorem negStep_and (p q h : V) :
    internalSetNegStep (internalSetAnd p q) h = internalSetOr (h ‘ p) (h ‘ q) := by
  simp [internalSetNegStep, internalSetAnd]

private theorem negStep_or (p q h : V) :
    internalSetNegStep (internalSetOr p q) h = internalSetAnd (h ‘ p) (h ‘ q) := by
  simp [internalSetNegStep, internalSetOr]

private theorem negStep_all (p h : V) :
    internalSetNegStep (internalSetAll p) h = internalSetExs (h ‘ p) := by
  simp [internalSetNegStep, internalSetAll]

private theorem negStep_exs (p h : V) :
    internalSetNegStep (internalSetExs p) h = internalSetAll (h ‘ p) := by
  simp [internalSetNegStep, internalSetExs]


/-- Uniform native negation, defined by internal rank recursion. Its
definition does not recurse externally over the elements of the model. -/
noncomputable def internalSetNeg (p : V) : V :=
  rankRecursion internalSetNegStep internalSetNegStep.definable p

instance internalSetNeg.definable : ℒₛₑₜ-function₁[V] internalSetNeg :=
  rankRecursion.definable internalSetNegStep internalSetNegStep.definable

private noncomputable def internalSetNegHistory (p : V) : V :=
  classFunctionRestriction internalSetNeg internalSetNeg.definable (cumulativeHierarchy (rank p))

private theorem internalSetNeg_eq (p : V) :
    internalSetNeg p = internalSetNegStep p (internalSetNegHistory p) :=
  rankRecursion_eq internalSetNegStep internalSetNegStep.definable p

private theorem negHistory_value {p c : V} (h : rank c ∈ rank p) :
    (internalSetNegHistory p) ‘ c = internalSetNeg c :=
  rankRecursion_history_value internalSetNegStep internalSetNegStep.definable h

@[simp] theorem internalSetNeg_rel (r t u : V) :
    internalSetNeg (internalSetRel r t u) = internalSetNRel r t u := by
  rw [internalSetNeg_eq, negStep_rel]

@[simp] theorem internalSetNeg_nrel (r t u : V) :
    internalSetNeg (internalSetNRel r t u) = internalSetRel r t u := by
  rw [internalSetNeg_eq, negStep_nrel]

@[simp] theorem internalSetNeg_verum :
    internalSetNeg (internalSetVerum : V) = internalSetFalsum := by
  rw [internalSetNeg_eq, negStep_verum]

@[simp] theorem internalSetNeg_falsum :
    internalSetNeg (internalSetFalsum : V) = internalSetVerum := by
  rw [internalSetNeg_eq, negStep_falsum]

@[simp] theorem internalSetNeg_and (p q : V) :
    internalSetNeg (internalSetAnd p q) = internalSetOr (internalSetNeg p) (internalSetNeg q) := by
  rw [internalSetNeg_eq, negStep_and,
    negHistory_value (rank_lt_internalSetAnd_left p q),
    negHistory_value (rank_lt_internalSetAnd_right p q)]

@[simp] theorem internalSetNeg_or (p q : V) :
    internalSetNeg (internalSetOr p q) = internalSetAnd (internalSetNeg p) (internalSetNeg q) := by
  rw [internalSetNeg_eq, negStep_or,
    negHistory_value (rank_lt_internalSetOr_left p q),
    negHistory_value (rank_lt_internalSetOr_right p q)]

@[simp] theorem internalSetNeg_all (p : V) :
    internalSetNeg (internalSetAll p) = internalSetExs (internalSetNeg p) := by
  rw [internalSetNeg_eq, negStep_all, negHistory_value (rank_lt_internalSetAll p)]

@[simp] theorem internalSetNeg_exs (p : V) :
    internalSetNeg (internalSetExs p) = internalSetAll (internalSetNeg p) := by
  rw [internalSetNeg_eq, negStep_exs, negHistory_value (rank_lt_internalSetExs p)]

/-- On quotations, the uniform native operation agrees with the existing
external NNF negation. This is a compatibility theorem, not its definition. -/
theorem internalSetNeg_quoteFormula {ξ : Type*} (freeCode : ξ → V) {n : ℕ}
    (φ : Semiformula ℒₛₑₜ ξ n) :
    internalSetNeg (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode φ) =
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (∼φ) := by
  induction φ with
  | rel r v => cases r <;> exact internalSetNeg_rel _ _ _
  | nrel r v => cases r <;> exact internalSetNeg_nrel _ _ _
  | verum => exact internalSetNeg_verum
  | falsum => exact internalSetNeg_falsum
  | and φ ψ ihφ ihψ =>
    change internalSetNeg (internalSetAnd _ _) = internalSetOr _ _
    rw [internalSetNeg_and, ihφ, ihψ]
    simp only [Semiformula.neg_eq]
  | or φ ψ ihφ ihψ =>
    change internalSetNeg (internalSetOr _ _) = internalSetAnd _ _
    rw [internalSetNeg_or, ihφ, ihψ]
    simp only [Semiformula.neg_eq]
  | all φ ih =>
    change internalSetNeg (internalSetAll _) = internalSetExs _
    rw [internalSetNeg_all, ih]
    simp only [Semiformula.neg_eq]
  | exs φ ih =>
    change internalSetNeg (internalSetExs _) = internalSetAll _
    rw [internalSetNeg_exs, ih]
    simp only [Semiformula.neg_eq]

@[simp] theorem internalSetNeg_quoteSetSentence (σ : Sentence ℒₛₑₜ) :
    internalSetNeg (SetSyntaxQuotation.quoteSetSentence (V := V) σ) =
      SetSyntaxQuotation.quoteSetSentence (∼σ) :=
  internalSetNeg_quoteFormula Empty.elim σ
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTerms -/

namespace FFL.FirstOrder.SetTheory
section
/-- A parameter-free description of native variables. The two finite
tags are formula-named sets, not nonexistent closed terms of the language. -/
def IsInternalSetTerm.dfn : Semisentence ℒₛₑₜ 3 := f“X n t.
  n ∈ !isω ∧
    ((∃ i ∈ n, ∃ z, !((SetCodeExpr.nat 0).name) z ∧ !kpair.dfn t z i) ∨
      ∃ x ∈ X, ∃ z, !((SetCodeExpr.nat 1).name) z ∧ !kpair.dfn t z x)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance IsInternalSetTerm.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetTerm via IsInternalSetTerm.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetTerm.dfn, IsInternalSetTerm,
    internalSetBvar, internalSetFvar]⟩

/-- All native terms of a specified free-name set and internally finite
bound context. The finite tags and the supplied name sets bound the set. -/
noncomputable def internalSetTerms (X n : V) : V :=
  {t ∈ (2 : V) ×ˢ (n ∪ X) ; IsInternalSetTerm X n t}

instance internalSetTerms.definable : ℒₛₑₜ-function₂[V] internalSetTerms := by
  have hd : ℒₛₑₜ-relation₃[V] (fun T X n ↦ ∀ t,
      t ∈ T ↔ t ∈ (2 : V) ×ˢ (n ∪ X) ∧ IsInternalSetTerm X n t) := by
    zdef
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, internalSetTerms, mem_sep_iff]
  rfl

@[simp] theorem mem_internalSetTerms {X n t : V} :
    t ∈ internalSetTerms X n ↔ IsInternalSetTerm X n t := by
  constructor
  · intro h
    exact (mem_sep_iff.mp h).2
  · intro h
    apply mem_sep_iff.mpr
    refine ⟨?_, h⟩
    rcases h.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
    · exact kpair_mem_iff.mpr ⟨by simp, mem_union_iff.mpr (Or.inl hi)⟩
    · exact kpair_mem_iff.mpr ⟨by simp, mem_union_iff.mpr (Or.inr hx)⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetCodeTree -/

namespace FFL.FirstOrder.SetTheory
section
/-- Fixed recognition of actual native Kuratowski pairs, including pairs
whose components are not grammatical syntax or finite ordinals. -/
def IsKPair.dfn : Semisentence ℒₛₑₜ 1 := f“p. ∃ x y, !kpair.dfn p x y”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def IsKPair (p : V) : Prop := ∃ x y, p = ⟨x,y⟩ₖ

instance IsKPair.defined : ℒₛₑₜ-predicate[V] IsKPair via IsKPair.dfn :=
  ⟨fun v ↦ by simp [IsKPair.dfn, IsKPair]⟩

instance IsKPair.definable : ℒₛₑₜ-predicate[V] IsKPair := IsKPair.defined.to_definable

@[simp] theorem isKPair_kpair (x y : V) : IsKPair ⟨x,y⟩ₖ := ⟨x,y,rfl⟩

theorem isKPair_iff_eq_kpair_proj {p : V} :
    IsKPair p ↔ p = ⟨kpair.π₁ p,kpair.π₂ p⟩ₖ := by
  constructor
  · rintro ⟨x,y,rfl⟩
    simp
  · intro h
    exact ⟨kpair.π₁ p,kpair.π₂ p,h⟩

theorem IsKPair.eq_kpair_proj {p : V} (hp : IsKPair p) :
    p = ⟨kpair.π₁ p,kpair.π₂ p⟩ₖ := isKPair_iff_eq_kpair_proj.mp hp

theorem IsKPair.not_isOrdinal {p : V} (hp : IsKPair p) : ¬ IsOrdinal p := by
  obtain ⟨x,y,rfl⟩ := hp
  exact SetSyntaxQuotation.pair_not_isOrdinal x y

theorem IsKPair.ne_empty {p : V} (hp : IsKPair p) : p ≠ ∅ := by
  intro h
  apply hp.not_isOrdinal
  rw [h]
  infer_instance

/-- The natural-successor and pair branches of the canonical parser are
disjoint in every native model; no external standardness is required. -/
theorem IsKPair.not_nat_successor {p : V} (hp : IsKPair p) :
    ¬ ∃ i ∈ (ω : V), p = succ i := by
  rintro ⟨i,hi,h⟩
  apply hp.not_isOrdinal
  rw [h]
  have := IsOrdinal.nat hi
  infer_instance

@[simp] theorem succ_ne_empty (x : V) : succ x ≠ ∅ :=
  fun h ↦ not_mem_empty (h ▸ mem_succ_self x)

/-- Taking the union recovers the predecessor of any transitive set's
successor, not just the successor of a quoted standard natural number. -/
theorem IsTransitive.sUnion_succ {x : V} (hx : IsTransitive x) : ⋃ˢ (SetTheory.succ x) = x := by
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    obtain ⟨y,hy,hzy⟩ := mem_sUnion_iff.mp hz
    rcases mem_succ_iff.mp hy with rfl | hy
    · exact hzy
    · exact hx.transitive y hy z hzy
  · intro hz
    exact mem_sUnion_iff.mpr ⟨x,mem_succ_self x,hz⟩


theorem IsKPair.rank_fst_lt {p : V} (hp : IsKPair p) :
    rank (kpair.π₁ p) ∈ rank p := by
  obtain ⟨x,y,rfl⟩ := hp
  simpa only [kpair.π₁_kpair] using rank_lt_kpair_left x y

theorem IsKPair.rank_snd_lt {p : V} (hp : IsKPair p) :
    rank (kpair.π₂ p) ∈ rank p := by
  obtain ⟨x,y,rfl⟩ := hp
  simpa only [kpair.π₂_kpair] using rank_lt_kpair_right x y

theorem rank_sUnion_lt_of_nat_successor {p : V}
    (hp : ∃ i ∈ (ω : V), p = succ i) : rank (⋃ˢ p) ∈ rank p := by
  obtain ⟨i,hi,rfl⟩ := hp
  rw [(IsOrdinal.nat hi).toIsTransitive.sUnion_succ]
  exact rank_lt_of_mem (mem_succ_self i)
end
end FFL.FirstOrder.SetTheory

namespace FFL.FirstOrder.SetTheory.SetCodeExpr

/-- Canonical value trees use natural-number leaves and Kuratowski pairs.
An arbitrary successor of a pair is deliberately not a constructor here. -/
inductive IsTree : SetCodeExpr → Prop
  | nat (n : ℕ) : IsTree (SetCodeExpr.nat n)
  | pair {a b : SetCodeExpr} : IsTree a → IsTree b → IsTree (.pair a b)

theorem IsTree.list {xs : List SetCodeExpr} (h : ∀ a ∈ xs, IsTree a) :
    IsTree (SetCodeExpr.list xs) := by
  induction xs with
  | nil => exact .nat 0
  | cons a xs ih =>
    exact .pair (h a (by simp)) (ih (fun b hb ↦ h b (by simp [hb])))

theorem IsTree.vector {k : ℕ} (v : Fin k → SetCodeExpr) (h : ∀ i, IsTree (v i)) :
    IsTree (SetCodeExpr.vector v) := by
  apply IsTree.list
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact h i

end FFL.FirstOrder.SetTheory.SetCodeExpr

namespace FFL.FirstOrder.SetTheory

theorem setTermCodeExpr_isTree {n : ℕ} (t : Semiterm ℒₛₑₜ Empty n) :
    SetCodeExpr.IsTree (setTermCodeExpr t) := by
  cases t with
  | bvar i => exact .pair (.nat 0) (.nat i.val)
  | fvar x => exact Empty.elim x
  | func f _ => exact Empty.elim f

theorem setRelCodeExpr_isTree {k : ℕ} (r : (ℒₛₑₜ).Rel k) :
    SetCodeExpr.IsTree (setRelCodeExpr k r) := by
  cases r
  · exact .nat 0
  · exact .nat 1

/-- The existing external quotation expressions are canonical value
trees. This is not a claim about arbitrary successor expressions. -/
theorem setFormulaCodeExpr_isTree {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    SetCodeExpr.IsTree (setFormulaCodeExpr φ) := by
  induction φ with
  | rel r v =>
    exact .pair (.nat _) (.pair (.nat _)
      (.pair (setRelCodeExpr_isTree r)
        (SetCodeExpr.IsTree.vector _ (fun i ↦ setTermCodeExpr_isTree (v i)))))
  | nrel r v =>
    exact .pair (.nat _) (.pair (.nat _)
      (.pair (setRelCodeExpr_isTree r)
        (SetCodeExpr.IsTree.vector _ (fun i ↦ setTermCodeExpr_isTree (v i)))))
  | verum => exact .pair (.nat 2) (.nat 0)
  | falsum => exact .pair (.nat 3) (.nat 0)
  | and p q ihp ihq => exact .pair (.nat 4) (.pair ihp ihq)
  | or p q ihp ihq => exact .pair (.nat 5) (.pair ihp ihq)
  | all p ih => exact .pair (.nat 6) ih
  | exs p ih => exact .pair (.nat 7) ih
end FFL.FirstOrder.SetTheory

/-! ### InternalSetAllClosure -/

namespace FFL.FirstOrder.SetTheory
section
/-- Natural-number recursion blueprint iterating `internalSetAll` with parameter `p`. -/
def internalSetAllClosureBlueprint : NaturalNumberRec.Blueprint 1 where
  zero := f“y p. y = p”
  succ := f“y prev i p. !internalSetAll.dfn y prev”

def IsInternalSetAllClosure.dfn : Semisentence ℒₛₑₜ 3 := f“y p k.
  k ∈ !isω ∧ !internalSetAllClosureBlueprint.resultDef y k p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def internalSetAllClosureConstruction :
    NaturalNumberRec.Construction V internalSetAllClosureBlueprint where
  zero v := v 0
  succ _ _ prev := internalSetAll prev
  zero_defined := ⟨fun v ↦ by simp [internalSetAllClosureBlueprint]⟩
  succ_defined := ⟨fun v ↦ by simp [internalSetAllClosureBlueprint]⟩

/-- Iterate universal quantification an internally finite number of times. -/
noncomputable def internalSetAllClosure (p k : V) : V :=
  internalSetAllClosureConstruction.result ![p] k

instance internalSetAllClosure.definable :
    ℒₛₑₜ-function₂[V] internalSetAllClosure := by
  have hd : ℒₛₑₜ-function₂[V] (fun k p ↦ internalSetAllClosure p k) := by
    refine ⟨Rewriting.emb internalSetAllClosureBlueprint.resultDef, fun v ↦ ?_⟩
    simpa [internalSetAllClosure, Semiformula.eval_emb, Matrix.fun_eq_vec_one] using
      internalSetAllClosureConstruction.result_defined.iff v
  exact Language.DefinableFunction₂.comp (F := fun k p ↦ internalSetAllClosure p k) (hF := hd)
    (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 0)

/-- Guarded exact graph, including internally nonstandard natural stages. -/
def IsInternalSetAllClosure (y p k : V) : Prop :=
  k ∈ (ω : V) ∧ y = internalSetAllClosure p k

instance IsInternalSetAllClosure.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetAllClosure via IsInternalSetAllClosure.dfn :=
  ⟨fun v ↦ by
    have : ℒₛₑₜ-relation₃[V] (fun y k p ↦ y = internalSetAllClosure p k)
        via internalSetAllClosureBlueprint.resultDef :=
      ⟨fun w ↦ by
        simpa [internalSetAllClosure, Matrix.fun_eq_vec_one] using
          internalSetAllClosureConstruction.result_defined.iff w⟩
    simp [IsInternalSetAllClosure.dfn, IsInternalSetAllClosure]⟩

instance IsInternalSetAllClosure.definable :
    ℒₛₑₜ-relation₃[V] IsInternalSetAllClosure :=
  IsInternalSetAllClosure.defined.to_definable

@[simp] theorem internalSetAllClosure_zero (p : V) :
    internalSetAllClosure p 0 = p :=
  internalSetAllClosureConstruction.result_zero ![p]

theorem internalSetAllClosure_succ (p : V) {k : V} (hk : k ∈ (ω : V)) :
    internalSetAllClosure p (succ k) = internalSetAll (internalSetAllClosure p k) :=
  internalSetAllClosureConstruction.result_succ ![p] hk

theorem internalSetAllClosure_all (p : V) {k : V} (hk : k ∈ (ω : V)) :
    internalSetAllClosure (internalSetAll p) k = internalSetAll (internalSetAllClosure p k) := by
  have hPredicate : ℒₛₑₜ-predicate[V] (fun k ↦ ∀ p,
      internalSetAllClosure (internalSetAll p) k = internalSetAll (internalSetAllClosure p k)) := by
    zdef
  apply naturalNumber_induction (P := fun k ↦ ∀ p,
    internalSetAllClosure (internalSetAll p) k = internalSetAll (internalSetAllClosure p k))
    hPredicate ?_ ?_ k hk p
  · intro q
    simp only [internalSetAllClosure_zero]
  · intro i hi ih q
    simp only [internalSetAllClosure_succ _ hi, ih]

theorem internalSetAllClosure_succ_commute (p : V) {k : V} (hk : k ∈ (ω : V)) :
    internalSetAllClosure p (succ k) = internalSetAllClosure (internalSetAll p) k := by
  rw [internalSetAllClosure_succ p hk, internalSetAllClosure_all p hk]

/-- This is native natural-number induction, not an induction restricted to
quoted standard contexts. Closing all binders preserves the free-name set. -/
theorem IsInternalSetFormula.allClosure {X k p : V} (hp : IsInternalSetFormula X k p) :
    IsInternalSetFormula X 0 (internalSetAllClosure p k) := by
  have hPredicate : ℒₛₑₜ-predicate[V] (fun k ↦ ∀ p,
      IsInternalSetFormula X k p → IsInternalSetFormula X 0 (internalSetAllClosure p k)) := by
    zdef
  apply naturalNumber_induction (P := fun k ↦ ∀ p,
    IsInternalSetFormula X k p → IsInternalSetFormula X 0 (internalSetAllClosure p k))
    hPredicate ?_ ?_ k hp.context_mem_omega p hp
  · intro q hq
    simpa only [internalSetAllClosure_zero] using hq
  · intro i hi ih q hq
    rw [internalSetAllClosure_succ_commute q hi]
    exact ih _ (isInternalSetFormula_all_iff.mpr ⟨hi, hq⟩)

/-- Compatibility with the existing external syntax's binder closure. -/
theorem internalSetAllClosure_quoteFormula {ξ : Type*} (freeCode : ξ → V) {n : ℕ}
    (φ : Semiformula ℒₛₑₜ ξ n) :
    internalSetAllClosure (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode φ) (n : V) =
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (∀¹* φ) := by
  induction n with
  | zero =>
    rw [allClosure_zero]
    exact internalSetAllClosure_zero (V := V)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode φ)
  | succ n ih =>
    rw [num_succ_def, internalSetAllClosure_succ_commute _ (ofNat_mem_ω n)]
    exact ih (∀¹ φ)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFormulaInduction -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every valid native formula has one of the eight constructors, and its
immediate subformulas are valid in the appropriate native contexts.
This applies to arbitrary native codes, not only external quotations. -/
theorem IsInternalSetFormula.cases {X n p : V} (hp : IsInternalSetFormula X n p) :
    (∃ r t u, p = internalSetRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    (∃ r t u, p = internalSetNRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    p = internalSetVerum ∨ p = internalSetFalsum ∨
    (∃ a b, p = internalSetAnd a b ∧
      IsInternalSetFormula X n a ∧ IsInternalSetFormula X n b) ∨
    (∃ a b, p = internalSetOr a b ∧
      IsInternalSetFormula X n a ∧ IsInternalSetFormula X n b) ∨
    (∃ a, p = internalSetAll a ∧ IsInternalSetFormula X (succ n) a) ∨
    (∃ a, p = internalSetExs a ∧ IsInternalSetFormula X (succ n) a) := by
  have hStep : n ∈ internalSetFormulaStep X p (internalSetFormulaHistory X p) :=
    (internalSetFormulaContexts_eq X p) ▸ hp
  have hBody := (mem_sep_iff.mp hStep).2
  unfold internalSetFormulaStepBody internalSetFormulaRelClause internalSetFormulaNRelClause
    internalSetFormulaAndClause internalSetFormulaOrClause
    internalSetFormulaAllClause internalSetFormulaExsClause at hBody
  rcases hBody with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain ⟨a, b, heq, _, _⟩ := h
    have hab := isInternalSetFormula_and_iff.mp (heq ▸ hp)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, heq, hab⟩))))
  · obtain ⟨a, b, heq, _, _⟩ := h
    have hab := isInternalSetFormula_or_iff.mp (heq ▸ hp)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, heq, hab⟩)))))
  · obtain ⟨a, heq, _⟩ := h
    have ha := (isInternalSetFormula_all_iff.mp (heq ▸ hp)).2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, heq, ha⟩))))))
  · obtain ⟨a, heq, _⟩ := h
    have ha := (isInternalSetFormula_exs_iff.mp (heq ▸ hp)).2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, heq, ha⟩))))))

/-- Structural induction for the genuinely native formula grammar.
The induction property must be first-order definable. Internally
well-founded rank induction supplies the recursive hypotheses; no external
well-foundedness of the model or standardness of contexts is assumed. -/
theorem IsInternalSetFormula.induction {X : V} (P : V → V → Prop)
    (hP : ℒₛₑₜ-relation[V] P)
    (hRel : ∀ n r t u, n ∈ (ω : V) → r ∈ (2 : V) →
      IsInternalSetTerm X n t → IsInternalSetTerm X n u →
      P n (internalSetRel r t u))
    (hNRel : ∀ n r t u, n ∈ (ω : V) → r ∈ (2 : V) →
      IsInternalSetTerm X n t → IsInternalSetTerm X n u →
      P n (internalSetNRel r t u))
    (hVerum : ∀ n, n ∈ (ω : V) → P n internalSetVerum)
    (hFalsum : ∀ n, n ∈ (ω : V) → P n internalSetFalsum)
    (hAnd : ∀ n p q, IsInternalSetFormula X n p → IsInternalSetFormula X n q →
      P n p → P n q → P n (internalSetAnd p q))
    (hOr : ∀ n p q, IsInternalSetFormula X n p → IsInternalSetFormula X n q →
      P n p → P n q → P n (internalSetOr p q))
    (hAll : ∀ n p, n ∈ (ω : V) → IsInternalSetFormula X (succ n) p →
      P (succ n) p → P n (internalSetAll p))
    (hExs : ∀ n p, n ∈ (ω : V) → IsInternalSetFormula X (succ n) p →
      P (succ n) p → P n (internalSetExs p))
    {n p : V} (hp : IsInternalSetFormula X n p) : P n p := by
  have := hP
  have hAllCodes : ∀ p : V, True → ∀ n, IsInternalSetFormula X n p → P n p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable
      rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ ∀ n, IsInternalSetFormula X n p → P n p) (by zdef)
    intro p _ ih n hp
    have hn := IsInternalSetFormula.context_mem_omega hp
    rcases IsInternalSetFormula.cases hp with h | h | h | h | h | h | h | h
    · obtain ⟨r, t, u, rfl, hr, ht, hu⟩ := h
      exact hRel n r t u hn hr ht hu
    · obtain ⟨r, t, u, rfl, hr, ht, hu⟩ := h
      exact hNRel n r t u hn hr ht hu
    · subst p
      exact hVerum n hn
    · subst p
      exact hFalsum n hn
    · obtain ⟨a, b, rfl, ha, hb⟩ := h
      exact hAnd n a b ha hb
        (ih a trivial (rank_lt_internalSetAnd_left a b) n ha)
        (ih b trivial (rank_lt_internalSetAnd_right a b) n hb)
    · obtain ⟨a, b, rfl, ha, hb⟩ := h
      exact hOr n a b ha hb
        (ih a trivial (rank_lt_internalSetOr_left a b) n ha)
        (ih b trivial (rank_lt_internalSetOr_right a b) n hb)
    · obtain ⟨a, rfl, ha⟩ := h
      exact hAll n a hn ha (ih a trivial (rank_lt_internalSetAll a) (succ n) ha)
    · obtain ⟨a, rfl, ha⟩ := h
      exact hExs n a hn ha (ih a trivial (rank_lt_internalSetExs a) (succ n) ha)
  exact hAllCodes p trivial n hp
end
end FFL.FirstOrder.SetTheory
