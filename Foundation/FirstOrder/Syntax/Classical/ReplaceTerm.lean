module

public import Foundation.FirstOrder.Syntax.Classical.Symbols
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Replacing a term in terms and formulas

A term is `S`-pure if every subterm whose head symbol lies outside `S` has no bound variables.
-/

@[expose] public section

namespace FFL.FirstOrder

variable {L : Language} {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ : ℕ} {S S' S₁ S₂ : Set (Σ k, L.Func k)}

namespace Semiterm

def Foreign (S : Set (Σ k, L.Func k)) : Semiterm L ξ n → Prop
  |       #_ => False
  |       &_ => False
  | func f _ => ⟨_, f⟩ ∉ S

def Pure (S : Set (Σ k, L.Func k)) : Semiterm L ξ n → Prop
  |       #_ => True
  |       &_ => True
  | func f v => (⟨_, f⟩ ∈ S ∨ (func f v).bv = ∅) ∧ ∀ i, (v i).Pure S

def Occurs : Semiterm L ξ n → Semiterm L ξ n → Prop
  |       #x, t => #x = t
  |       &x, t => &x = t
  | func f v, t => func f v = t ∨ ∃ i, (v i).Occurs t

def termSize : Semiterm L ξ n → ℕ
  |       #_ => 0
  |       &_ => 0
  | func _ v => ∑ i, (v i).termSize + 1

def replaceTerm [L.DecidableEq] [DecidableEq ξ] (s t u : Semiterm L ξ n) : Semiterm L ξ n :=
  if s = t then u else
    match s with
    |       #x => #x
    |       &x => &x
    | func f v => func f fun i ↦ (v i).replaceTerm t u

section

variable {s t u w : Semiterm L ξ n} {k : ℕ} (f : L.Func k) (v : Fin k → Semiterm L ξ n)

@[simp] lemma foreign_bvar (x : Fin n) : ¬(#x : Semiterm L ξ n).Foreign S := id

@[simp] lemma foreign_fvar (x : ξ) : ¬(&x : Semiterm L ξ n).Foreign S := id

@[simp, grind =] lemma foreign_func : (func f v).Foreign S ↔ ⟨k, f⟩ ∉ S := Iff.rfl

lemma foreign_inter : t.Foreign (S₁ ∩ S₂) ↔ t.Foreign S₁ ∨ t.Foreign S₂ := by
  cases t <;> simp; tauto

lemma Foreign.anti (h : S ⊆ S') : t.Foreign S' → t.Foreign S := by
  cases t <;> simp_all [Foreign]; grind

lemma Foreign.termSize_pos : t.Foreign S → 0 < t.termSize := by
  cases t <;> simp [termSize]

@[simp] lemma pure_bvar (x : Fin n) : (#x : Semiterm L ξ n).Pure S := trivial

@[simp] lemma pure_fvar (x : ξ) : (&x : Semiterm L ξ n).Pure S := trivial

@[grind =] lemma pure_func :
    (func f v).Pure S ↔ (⟨k, f⟩ ∈ S ∨ (func f v).bv = ∅) ∧ ∀ i, (v i).Pure S := Iff.rfl

lemma pure_of_bv_eq_empty (h : t.bv = ∅) : t.Pure S := by
  induction t <;> simp_all [pure_func, bv_func, Finset.biUnion_eq_empty]

@[simp] lemma pure_term (t : Semiterm L ξ 0) : t.Pure S :=
  pure_of_bv_eq_empty (Subsingleton.elim _ _)

lemma Pure.mono (h : S ⊆ S') : t.Pure S → t.Pure S' := by
  induction t <;> simp_all [pure_func]; grind

lemma pure_of_symbols_subset [L.DecidableEq] (h : ↑t.symbols ⊆ S) : t.Pure S := by
  induction t <;> simp_all [pure_func, symbols_func, Set.insert_subset_iff]

lemma Pure.rew {ω : Rew L ξ₁ n₁ ξ₂ n₂} (hb : ∀ i, (ω #i).Pure S) (hf : ∀ x, (ω &x).bv = ∅)
    {t : Semiterm L ξ₁ n₁} : t.Pure S → (ω t).Pure S := by
  sorry

@[simp, grind =] lemma occurs_bvar (x : Fin n) :
    (#x : Semiterm L ξ n).Occurs t ↔ #x = t := Iff.rfl

@[simp, grind =] lemma occurs_fvar (x : ξ) : (&x : Semiterm L ξ n).Occurs t ↔ &x = t := Iff.rfl

@[grind =] lemma occurs_func :
    (func f v).Occurs t ↔ func f v = t ∨ ∃ i, (v i).Occurs t := Iff.rfl

@[simp, grind .] lemma occurs_self (t : Semiterm L ξ n) : t.Occurs t := by
  cases t <;> simp [occurs_func]

lemma Occurs.trans : s.Occurs t → t.Occurs w → s.Occurs w := by
  induction s <;> grind

lemma Occurs.complexity_le : s.Occurs t → t.complexity ≤ s.complexity := by
  induction s with
  | bvar | fvar => rintro rfl; rfl
  | func f v ih =>
    rintro (rfl | ⟨i, hi⟩)
    · rfl
    · exact (ih i hi).trans (complexity_func_lt f v i).le

lemma Occurs.complexity_lt (h : s.Occurs t) (hne : s ≠ t) : t.complexity < s.complexity := by
  cases s with
  | bvar | fvar => exact absurd h hne
  | func f v =>
    obtain ⟨i, hi⟩ := h.resolve_left hne;
    exact hi.complexity_le.trans_lt (complexity_func_lt f v i)

lemma Occurs.symbols_subset [L.DecidableEq] : s.Occurs t → t.symbols ⊆ s.symbols := by
  induction s with
  | bvar | fvar => rintro rfl; rfl
  | func f v ih =>
    rintro (rfl | ⟨i, hi⟩)
    · rfl
    · exact (ih i hi).trans (lang_func_ss f v i)

lemma Occurs.fvar? [DecidableEq ξ] {x : ξ} : s.Occurs t → t.FVar? x → s.FVar? x := by
  induction s <;> grind [fvar?_func]

@[simp] lemma occurs_bShift_iff : (Rew.bShift s).Occurs (Rew.bShift t) ↔ s.Occurs t := by
  sorry

@[simp, grind =] lemma termSize_bvar (x : Fin n) : (#x : Semiterm L ξ n).termSize = 0 := rfl

@[simp, grind =] lemma termSize_fvar (x : ξ) : (&x : Semiterm L ξ n).termSize = 0 := rfl

@[grind =] lemma termSize_func :
    (func f v).termSize = ∑ i, (v i).termSize + 1 := rfl

section replaceTerm

variable [L.DecidableEq] [DecidableEq ξ]

@[grind =] lemma replaceTerm_bvar (x : Fin n) :
    (#x : Semiterm L ξ n).replaceTerm t u = if #x = t then u else #x := rfl

@[grind =] lemma replaceTerm_fvar (x : ξ) :
    (&x : Semiterm L ξ n).replaceTerm t u = if &x = t then u else &x := rfl

@[grind =] lemma replaceTerm_func :
    (func f v).replaceTerm t u =
      if func f v = t then u else func f fun i ↦ (v i).replaceTerm t u := rfl

@[simp] lemma replaceTerm_left : t.replaceTerm t u = u := by
  cases t <;> simp [replaceTerm_func, replaceTerm_bvar, replaceTerm_fvar]

@[simp, grind =] lemma replaceTerm_self (s : Semiterm L ξ n) : s.replaceTerm t t = s := by
  sorry

lemma replaceTerm_of_not_occurs (h : ¬s.Occurs t) : s.replaceTerm t u = s := by
  sorry

@[simp, grind =] lemma replaceTerm_bShift (s : Semiterm L ξ n) :
    (Rew.bShift s).replaceTerm (Rew.bShift t) (Rew.bShift u) =
      Rew.bShift (s.replaceTerm t u) := by
  sorry

@[simp, grind =] lemma replaceTerm_shift {t u : SyntacticSemiterm L n}
    (s : SyntacticSemiterm L n) :
    (Rew.shift s).replaceTerm (Rew.shift t) (Rew.shift u) = Rew.shift (s.replaceTerm t u) := by
  sorry

@[grind →] lemma fvar?_replaceTerm {x : ξ} (h : (s.replaceTerm t u).FVar? x) :
    s.FVar? x ∨ u.FVar? x := by
  sorry

@[grind .] lemma symbols_replaceTerm_subset (s : Semiterm L ξ n) :
    (s.replaceTerm t u).symbols ⊆ s.symbols ∪ u.symbols := by
  sorry

lemma termSize_replaceTerm_le (h : u.termSize ≤ t.termSize) (s : Semiterm L ξ n) :
    (s.replaceTerm t u).termSize ≤ s.termSize := by
  sorry

lemma termSize_replaceTerm_lt (h : u.termSize < t.termSize) (hs : s.Occurs t) :
    (s.replaceTerm t u).termSize < s.termSize := by
  sorry

end replaceTerm

end

end Semiterm

namespace Semiformula

def Pure (S : Set (Σ k, L.Func k)) : {n : ℕ} → Semiformula L ξ n → Prop
  | _,  rel _ v => ∀ i, (v i).Pure S
  | _, nrel _ v => ∀ i, (v i).Pure S
  | _,        ⊤ => True
  | _,        ⊥ => True
  | _,    φ ⋏ ψ => φ.Pure S ∧ ψ.Pure S
  | _,    φ ⋎ ψ => φ.Pure S ∧ ψ.Pure S
  | _,     ∀¹ φ => φ.Pure S
  | _,     ∃¹ φ => φ.Pure S

def Occurs : {n : ℕ} → Semiformula L ξ n → Semiterm L ξ n → Prop
  | _,  rel _ v, t => ∃ i, (v i).Occurs t
  | _, nrel _ v, t => ∃ i, (v i).Occurs t
  | _,        ⊤, _ => False
  | _,        ⊥, _ => False
  | _,    φ ⋏ ψ, t => φ.Occurs t ∨ ψ.Occurs t
  | _,    φ ⋎ ψ, t => φ.Occurs t ∨ ψ.Occurs t
  | _,     ∀¹ φ, t => φ.Occurs (Rew.bShift t)
  | _,     ∃¹ φ, t => φ.Occurs (Rew.bShift t)

def termSize : {n : ℕ} → Semiformula L ξ n → ℕ
  | _,  rel _ v => ∑ i, (v i).termSize
  | _, nrel _ v => ∑ i, (v i).termSize
  | _,        ⊤ => 0
  | _,        ⊥ => 0
  | _,    φ ⋏ ψ => φ.termSize + ψ.termSize
  | _,    φ ⋎ ψ => φ.termSize + ψ.termSize
  | _,     ∀¹ φ => φ.termSize
  | _,     ∃¹ φ => φ.termSize

def replaceTerm [L.DecidableEq] [DecidableEq ξ] :
    {n : ℕ} → Semiformula L ξ n → Semiterm L ξ n → Semiterm L ξ n → Semiformula L ξ n
  | _,  rel r v, t, u => rel r fun i ↦ (v i).replaceTerm t u
  | _, nrel r v, t, u => nrel r fun i ↦ (v i).replaceTerm t u
  | _,        ⊤, _, _ => ⊤
  | _,        ⊥, _, _ => ⊥
  | _,    φ ⋏ ψ, t, u => φ.replaceTerm t u ⋏ ψ.replaceTerm t u
  | _,    φ ⋎ ψ, t, u => φ.replaceTerm t u ⋎ ψ.replaceTerm t u
  | _,     ∀¹ φ, t, u => ∀¹ φ.replaceTerm (Rew.bShift t) (Rew.bShift u)
  | _,     ∃¹ φ, t, u => ∃¹ φ.replaceTerm (Rew.bShift t) (Rew.bShift u)

section

variable {t u : Semiterm L ξ n} (φ ψ : Semiformula L ξ n) {k : ℕ} (r : L.Rel k)
  (v : Fin k → Semiterm L ξ n)

@[simp, grind =] lemma pure_rel : (rel r v).Pure S ↔ ∀ i, (v i).Pure S := Iff.rfl

@[simp, grind =] lemma pure_nrel : (nrel r v).Pure S ↔ ∀ i, (v i).Pure S := Iff.rfl

@[simp] lemma pure_verum : (⊤ : Semiformula L ξ n).Pure S := trivial

@[simp] lemma pure_falsum : (⊥ : Semiformula L ξ n).Pure S := trivial

@[simp, grind =] lemma pure_and : (φ ⋏ ψ).Pure S ↔ φ.Pure S ∧ ψ.Pure S := Iff.rfl

@[simp, grind =] lemma pure_or : (φ ⋎ ψ).Pure S ↔ φ.Pure S ∧ ψ.Pure S := Iff.rfl

@[simp, grind =] lemma pure_all (φ : Semiformula L ξ (n + 1)) :
    (∀¹ φ).Pure S ↔ φ.Pure S := Iff.rfl

@[simp, grind =] lemma pure_exs (φ : Semiformula L ξ (n + 1)) :
    (∃¹ φ).Pure S ↔ φ.Pure S := Iff.rfl

@[simp, grind =] lemma pure_neg : (∼φ).Pure S ↔ φ.Pure S := by
  induction φ using rec' <;> simp [*]

@[simp, grind =] lemma occurs_rel : (rel r v).Occurs t ↔ ∃ i, (v i).Occurs t := Iff.rfl

@[simp, grind =] lemma occurs_nrel : (nrel r v).Occurs t ↔ ∃ i, (v i).Occurs t := Iff.rfl

@[simp] lemma occurs_verum : ¬(⊤ : Semiformula L ξ n).Occurs t := id

@[simp] lemma occurs_falsum : ¬(⊥ : Semiformula L ξ n).Occurs t := id

@[simp, grind =] lemma occurs_and : (φ ⋏ ψ).Occurs t ↔ φ.Occurs t ∨ ψ.Occurs t := Iff.rfl

@[simp, grind =] lemma occurs_or : (φ ⋎ ψ).Occurs t ↔ φ.Occurs t ∨ ψ.Occurs t := Iff.rfl

@[simp, grind =] lemma occurs_all (φ : Semiformula L ξ (n + 1)) :
    (∀¹ φ).Occurs t ↔ φ.Occurs (Rew.bShift t) := Iff.rfl

@[simp, grind =] lemma occurs_exs (φ : Semiformula L ξ (n + 1)) :
    (∃¹ φ).Occurs t ↔ φ.Occurs (Rew.bShift t) := Iff.rfl

@[simp, grind =] lemma occurs_neg : (∼φ).Occurs t ↔ φ.Occurs t := by
  induction φ using rec' <;> simp [*]

@[simp, grind =] lemma termSize_rel :
    (rel r v).termSize = ∑ i, (v i).termSize := rfl

@[simp, grind =] lemma termSize_nrel :
    (nrel r v).termSize = ∑ i, (v i).termSize := rfl

@[simp, grind =] lemma termSize_verum : (⊤ : Semiformula L ξ n).termSize = 0 := rfl

@[simp, grind =] lemma termSize_falsum : (⊥ : Semiformula L ξ n).termSize = 0 := rfl

@[simp, grind =] lemma termSize_and : (φ ⋏ ψ).termSize = φ.termSize + ψ.termSize := rfl

@[simp, grind =] lemma termSize_or : (φ ⋎ ψ).termSize = φ.termSize + ψ.termSize := rfl

@[simp, grind =] lemma termSize_all (φ : Semiformula L ξ (n + 1)) :
    (∀¹ φ).termSize = φ.termSize := rfl

@[simp, grind =] lemma termSize_exs (φ : Semiformula L ξ (n + 1)) :
    (∃¹ φ).termSize = φ.termSize := rfl

@[simp, grind =] lemma termSize_neg : (∼φ).termSize = φ.termSize := by
  induction φ using rec' <;> simp [*]

end

section pure

variable {φ : Semiformula L ξ n}

lemma Pure.mono (h : S ⊆ S') : φ.Pure S → φ.Pure S' := by
  sorry

lemma pure_of_functionSymbols_subset [L.DecidableEq] (h : ↑φ.functionSymbols ⊆ S) :
    φ.Pure S := by
  sorry

lemma Pure.rew {ω : Rew L ξ₁ n₁ ξ₂ n₂} (hb : ∀ i, (ω #i).Pure S) (hf : ∀ x, (ω &x).bv = ∅)
    {φ : Semiformula L ξ₁ n₁} : φ.Pure S → (ω ▹ φ).Pure S := by
  sorry

lemma Pure.shift {φ : Semiproposition L n} : φ.Pure S → (shift φ).Pure S := by
  sorry

lemma Pure.free {φ : Semiproposition L (n + 1)} : φ.Pure S → (free φ).Pure S := by
  sorry

lemma Pure.subst {φ : Semiformula L ξ 1} {t : Semiterm L ξ n} (ht : t.Pure S) :
    φ.Pure S → (φ/[t]).Pure S := by
  sorry

end pure

section occurs

variable {φ : Semiformula L ξ n} {t : Semiterm L ξ n}

lemma Occurs.symbols_subset [L.DecidableEq] :
    φ.Occurs t → t.symbols ⊆ φ.functionSymbols := by
  sorry

lemma Occurs.fvar? [DecidableEq ξ] {x : ξ} : φ.Occurs t → t.FVar? x → φ.FVar? x := by
  sorry

lemma finite_occurs (φ : Semiformula L ξ n) : {t | φ.Occurs t}.Finite := by
  sorry

lemma functionSymbols_subset_of_pure [L.DecidableEq] (hφ : φ.Pure S)
    (h : ∀ t, φ.Occurs t → ¬t.Foreign S) : ↑φ.functionSymbols ⊆ S := by
  sorry

lemma occurs_subst_of_pure {φ : Semiformula L ξ 1} {s t : Semiterm L ξ 0} (hφ : φ.Pure S)
    (ht : t.Foreign S) (h : (φ/[s]).Occurs t) : φ.Occurs (Rew.bShift t) ∨ s.Occurs t := by
  sorry

lemma not_occurs_free_of_pure {φ : Semiproposition L 1} {t : SyntacticTerm L} (hφ : φ.Pure S)
    (ht : t.Foreign S) (h₀ : t.FVar? 0) : ¬(free φ).Occurs t := by
  sorry

end occurs

section replaceTerm

variable [L.DecidableEq] [DecidableEq ξ] {t u : Semiterm L ξ n} (φ ψ : Semiformula L ξ n)
  {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n)

@[simp, grind =] lemma replaceTerm_rel :
    (rel r v).replaceTerm t u = rel r fun i ↦ (v i).replaceTerm t u := rfl

@[simp, grind =] lemma replaceTerm_nrel :
    (nrel r v).replaceTerm t u = nrel r fun i ↦ (v i).replaceTerm t u := rfl

@[simp, grind =] lemma replaceTerm_verum : (⊤ : Semiformula L ξ n).replaceTerm t u = ⊤ := rfl

@[simp, grind =] lemma replaceTerm_falsum : (⊥ : Semiformula L ξ n).replaceTerm t u = ⊥ := rfl

@[simp, grind =] lemma replaceTerm_and :
    (φ ⋏ ψ).replaceTerm t u = φ.replaceTerm t u ⋏ ψ.replaceTerm t u := rfl

@[simp, grind =] lemma replaceTerm_or :
    (φ ⋎ ψ).replaceTerm t u = φ.replaceTerm t u ⋎ ψ.replaceTerm t u := rfl

@[simp, grind =] lemma replaceTerm_all (φ : Semiformula L ξ (n + 1)) :
    (∀¹ φ).replaceTerm t u = ∀¹ φ.replaceTerm (Rew.bShift t) (Rew.bShift u) := rfl

@[simp, grind =] lemma replaceTerm_exs (φ : Semiformula L ξ (n + 1)) :
    (∃¹ φ).replaceTerm t u = ∃¹ φ.replaceTerm (Rew.bShift t) (Rew.bShift u) := rfl

@[simp, grind =] lemma replaceTerm_neg : (∼φ).replaceTerm t u = ∼φ.replaceTerm t u := by
  induction φ using rec' <;> simp [*]

@[simp, grind =] lemma replaceTerm_self : φ.replaceTerm t t = φ := by
  induction φ using rec' <;> simp [*]

lemma replaceTerm_of_not_occurs {φ : Semiformula L ξ n} (h : ¬φ.Occurs t) :
    φ.replaceTerm t u = φ := by
  sorry

@[simp, grind =] lemma posRels_replaceTerm : (φ.replaceTerm t u).posRels = φ.posRels := by
  induction φ using rec' <;> simp [*]

@[simp, grind =] lemma negRels_replaceTerm : (φ.replaceTerm t u).negRels = φ.negRels := by
  induction φ using rec' <;> simp [*]

@[grind →] lemma fvar?_replaceTerm {φ : Semiformula L ξ n} {x : ξ}
    (h : (φ.replaceTerm t u).FVar? x) : φ.FVar? x ∨ u.FVar? x := by
  sorry

@[grind .] lemma functionSymbols_replaceTerm_subset :
    (φ.replaceTerm t u).functionSymbols ⊆ φ.functionSymbols ∪ u.symbols := by
  sorry

lemma replaceTerm_shift (t u : SyntacticSemiterm L n) (φ : Semiproposition L n) :
    (shift φ).replaceTerm (Rew.shift t) (Rew.shift u) = shift (φ.replaceTerm t u) := by
  sorry

lemma replaceTerm_free (t u : SyntacticTerm L) (φ : Semiproposition L 1) :
    (free φ).replaceTerm (Rew.shift t) (Rew.shift u) =
      free (φ.replaceTerm (Rew.bShift t) (Rew.bShift u)) := by
  sorry

lemma replaceTerm_subst {φ : Semiformula L ξ 1} {t : Semiterm L ξ 0} (hφ : φ.Pure S)
    (ht : t.Foreign S) (s u : Semiterm L ξ 0) :
    (φ/[s]).replaceTerm t u =
      (φ.replaceTerm (Rew.bShift t) (Rew.bShift u))/[s.replaceTerm t u] := by
  sorry

end replaceTerm

section abstractTerm

variable [L.DecidableEq]

def abstractTerm (t : SyntacticTerm L) (χ : Proposition L) : Semiproposition L 1 :=
  (Rew.bShift ▹ χ).replaceTerm (Rew.bShift t) #0

variable {χ : Proposition L} {s t : SyntacticTerm L}

@[simp] lemma abstractTerm_subst (u : SyntacticTerm L) :
    (χ.abstractTerm t)/[u] = χ.replaceTerm t u := by
  sorry

@[simp, grind =] lemma abstractTerm_neg : (∼χ).abstractTerm t = ∼χ.abstractTerm t := by
  simp [abstractTerm]

@[grind →] lemma fvar?_of_fvar?_abstractTerm {x : ℕ} (h : (χ.abstractTerm t).FVar? x) :
    χ.FVar? x := by
  sorry

@[grind .] lemma functionSymbols_abstractTerm_subset :
    (χ.abstractTerm t).functionSymbols ⊆ χ.functionSymbols := by
  sorry

@[simp, grind =] lemma posRels_abstractTerm : (χ.abstractTerm t).posRels = χ.posRels := by
  simp [abstractTerm]

@[simp, grind =] lemma negRels_abstractTerm : (χ.abstractTerm t).negRels = χ.negRels := by
  simp [abstractTerm]

lemma occurs_abstractTerm (h : (χ.abstractTerm t).Occurs (Rew.bShift s)) :
    χ.Occurs s ∧ ¬s.Occurs t := by
  sorry

lemma termSize_abstractTerm_lt (ht : 0 < t.termSize) (h : χ.Occurs t) :
    (χ.abstractTerm t).termSize < χ.termSize := by
  sorry

lemma Pure.abstractTerm (hχ : χ.Pure S)
    (h : ∀ s, χ.Occurs s → s.Foreign S → s ≠ t → ¬s.Occurs t) :
    (χ.abstractTerm t).Pure S := by
  sorry

lemma Pure.abstract {x : ℕ} (hχ : χ.Pure S)
    (h : ∀ s, χ.Occurs s → s.Foreign S → ¬s.FVar? x) : (χ.abstract x).Pure S := by
  sorry

end abstractTerm

end Semiformula

end FFL.FirstOrder

end
