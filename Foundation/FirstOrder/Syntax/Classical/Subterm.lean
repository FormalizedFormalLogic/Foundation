module

public import Foundation.FirstOrder.Syntax.Classical.Symbols
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Subterms of terms and formulas
-/

@[expose] public section

namespace Multiset.Traversal

variable {α : Type*}

def sum : {k : ℕ} → {s : Fin k → Multiset α} → ((i : Fin k) → (s i).Traversal) →
    (∑ i, s i).Traversal
  |     0, _, _ => zero.cast (by simp)
  | _ + 1, s, t => ((t 0).add (sum fun i ↦ t i.succ)).cast (Fin.sum_univ_succ s).symm

end Multiset.Traversal

namespace FFL.FirstOrder

variable {L : Language} {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ : ℕ}

namespace Semiterm

def Occurs : Semiterm L ξ n → Semiterm L ξ n → Prop
  |       #x, t => #x = t
  |       &x, t => &x = t
  | func f v, t => func f v = t ∨ ∃ i, (v i).Occurs t

section

variable {s t u w : Semiterm L ξ n} {k : ℕ} (f : L.Func k) (v : Fin k → Semiterm L ξ n)

lemma bShift_injective :
    Function.Injective (Rew.bShift : Semiterm L ξ n → Semiterm L ξ (n + 1)) :=
  Rew.map_inj (Fin.succ_injective _) Function.injective_id

@[simp] lemma bv_bShift_eq_empty : (Rew.bShift t).bv = ∅ ↔ t.bv = ∅ := by
  induction t <;> simp_all [bv_func, Finset.biUnion_eq_empty]

lemma exists_bShift_of_bv_eq_empty {t : Semiterm L ξ (n + 1)} (h : t.bv = ∅) :
    ∃ t', t = Rew.bShift t' ∧ t'.bv = ∅ := by
  obtain ⟨t', rfl⟩ := (Rew.positive_iff (t := t)).mp fun x hx ↦ by simp_all;
  exact ⟨t', rfl, by simpa using h⟩

@[simp, grind =] lemma occurs_bvar (x : Fin n) : (#x : Semiterm L ξ n).Occurs t ↔ #x = t := Iff.rfl
@[simp, grind =] lemma occurs_fvar (x : ξ) : (&x : Semiterm L ξ n).Occurs t ↔ &x = t := Iff.rfl

@[grind =] lemma occurs_func : (func f v).Occurs t ↔ func f v = t ∨ ∃ i, (v i).Occurs t := Iff.rfl

lemma occurs_func_of_occurs (i : Fin k) (h : (v i).Occurs t) : (func f v).Occurs t :=
  (occurs_func f v).mpr <| by right; exact ⟨i, h⟩

@[simp, grind .] lemma occurs_self (t : Semiterm L ξ n) : t.Occurs t := by
  cases t <;> simp [occurs_func]

lemma Occurs.complexity_le : s.Occurs t → t.complexity ≤ s.complexity := by
  induction s with
  | bvar | fvar => rintro rfl; rfl
  | func f v ih =>
    rintro (rfl | ⟨i, hi⟩);
    · rfl
    · exact (ih i hi).trans (complexity_func_lt f v i).le

lemma Occurs.complexity_lt (h : s.Occurs t) (hne : s ≠ t) : t.complexity < s.complexity := by
  cases s with
  | bvar | fvar => exact absurd h hne
  | func f v =>
    obtain ⟨i, hi⟩ := h.resolve_left hne;
    exact hi.complexity_le.trans_lt (complexity_func_lt f v i)

lemma Occurs.symbols_subset : s.Occurs t → t.symbols ⊆ s.symbols := by
  induction s with
  | bvar | fvar => rintro rfl; rfl
  | func f v ih =>
    rintro (rfl | ⟨i, hi⟩);
    · rfl
    · exact Multiset.Subset.trans (ih i hi) (lang_func_ss f v i)

lemma Occurs.fvar? [DecidableEq ξ] {x : ξ} : s.Occurs t → t.FVar? x → s.FVar? x := by
  induction s <;> grind [fvar?_func]

lemma occurs_of_complexity_eq_zero (h : s.complexity = 0) : s.Occurs t ↔ s = t := by
  cases s <;> simp_all [complexity_func]

lemma occurs_bvar_iff_mem_bv {x : Fin n} : s.Occurs #x ↔ x ∈ s.bv := by
  induction s <;> simp_all [occurs_func, bv_func, eq_comm]

lemma occurs_fvar_iff_fvar? [DecidableEq ξ] {x : ξ} : s.Occurs &x ↔ s.FVar? x := by
  induction s <;> simp_all [occurs_func, eq_comm]

/-- The occurrences of subsemiterms in `t`. -/
def subsemiterms : Semiterm L ξ n → Multiset (Semiterm L ξ n)
  |       #x => ⦃#x⦄
  |       &x => ⦃&x⦄
  | func f v => (∑ i, (v i).subsemiterms) + ⦃func f v⦄

def subsemitermsTraversal : (t : Semiterm L ξ n) → t.subsemiterms.Traversal
  |       #x => .atom #x
  |       &x => .atom &x
  | func f v => (Multiset.Traversal.sum fun i ↦ (v i).subsemitermsTraversal).succ (func f v)

@[simp, grind =] lemma mem_subsemiterms : t ∈ s.subsemiterms ↔ s.Occurs t := by
  induction s <;> simp_all [subsemiterms, occurs_func, Multiset.mem_sum, eq_comm, or_comm]

def toTerm? : Semiterm L ξ n → Option (Term L ξ)
  |       #_ => none
  |       &x => some &x
  | func f v =>
    if h : ∀ i, (v i).toTerm?.isSome then some (func f fun i ↦ (v i).toTerm?.get (h i)) else none

@[simp] lemma toTerm?_eq_some {s : Semiterm L ξ n} {t : Term L ξ} :
    s.toTerm? = some t ↔ s = Rew.castLE (Nat.zero_le n) t := by
  constructor;
  · intro h;
    induction s generalizing t with
    | bvar x => simp [toTerm?] at h;
    | fvar x => simp [← Option.some_inj.mp h];
    | func f v ih =>
      simp only [toTerm?] at h;
      split_ifs at h with hs;
      cases h;
      simpa [Rew.func, funext_iff] using fun i ↦ ih i (by simp);
  · rintro rfl;
    induction t with
    | bvar x => exact x.elim0;
    | fvar x => rfl;
    | func f v ih => simp_all [toTerm?, Rew.func];

lemma bShift_castLE (t : Term L ξ) :
    Rew.bShift (Rew.castLE (Nat.zero_le n) t) = Rew.castLE (Nat.zero_le (n + 1)) t := by
  induction t with
  | bvar x => exact x.elim0;
  | fvar x => rfl;
  | func f v ih => simp [Rew.func, Function.comp_def, ih];

section rew

variable {ω : Rew L ξ₁ n₁ ξ₂ n₂}

lemma complexity_rew (hb : ∀ i, (ω #i).complexity = 0) (hf : ∀ x, (ω &x).complexity = 0)
    (t : Semiterm L ξ₁ n₁) : (ω t).complexity = t.complexity := by
  induction t <;> simp_all [complexity_func]

@[simp, grind =] lemma complexity_bShift (t : Semiterm L ξ n) :
    (Rew.bShift t).complexity = t.complexity :=
  complexity_rew (by simp) (by simp) t

lemma occurs_rew_iff (hω : Function.Injective ω) (hb : ∀ i, (ω #i).complexity = 0)
    (hf : ∀ x, (ω &x).complexity = 0) {s t : Semiterm L ξ₁ n₁} :
    (ω s).Occurs (ω t) ↔ s.Occurs t := by
  induction s with
  | bvar x => simp [occurs_of_complexity_eq_zero (hb x), hω.eq_iff]
  | fvar x => simp [occurs_of_complexity_eq_zero (hf x), hω.eq_iff]
  | func f v ih => rw [Rew.func', occurs_func, ← Rew.func', hω.eq_iff]; simp [occurs_func, ih]

@[simp] lemma occurs_bShift_iff : (Rew.bShift s).Occurs (Rew.bShift t) ↔ s.Occurs t :=
  occurs_rew_iff bShift_injective (by simp) (by simp)

lemma bv_rew_eq_empty {t : Semiterm L ξ₁ n₁} (h : t.bv = ∅)
    (hf : ∀ x, t.Occurs &x → (ω &x).bv = ∅) : (ω t).bv = ∅ := by
  induction t <;> simp_all [bv_func, occurs_func, Finset.biUnion_eq_empty]; grind

end rew

end

end Semiterm

namespace Semiformula

def Occurs : {n : ℕ} → Semiformula L ξ n → Semiterm L ξ n → Prop
  | _,  rel _ v, t => ∃ i, (v i).Occurs t
  | _, nrel _ v, t => ∃ i, (v i).Occurs t
  | _,        ⊤, _ => False
  | _,        ⊥, _ => False
  | _,    φ ⋏ ψ, t => φ.Occurs t ∨ ψ.Occurs t
  | _,    φ ⋎ ψ, t => φ.Occurs t ∨ ψ.Occurs t
  | _,     ∀¹ φ, t => φ.Occurs (Rew.bShift t)
  | _,     ∃¹ φ, t => φ.Occurs (Rew.bShift t)

/-- The occurrences of terms in `φ`, i.e. its subsemiterms without bound variables. -/
def subterms : {n : ℕ} → Semiformula L ξ n → Multiset (Term L ξ)
  | _,  rel _ v => ∑ i, (v i).subsemiterms.filterMap Semiterm.toTerm?
  | _, nrel _ v => ∑ i, (v i).subsemiterms.filterMap Semiterm.toTerm?
  | _,        ⊤ => 0
  | _,        ⊥ => 0
  | _,    φ ⋏ ψ => φ.subterms + ψ.subterms
  | _,    φ ⋎ ψ => φ.subterms + ψ.subterms
  | _,     ∀¹ φ => φ.subterms
  | _,     ∃¹ φ => φ.subterms

def subtermsTraversal : {n : ℕ} → (φ : Semiformula L ξ n) → φ.subterms.Traversal
  | _,  rel _ v => .sum fun i ↦ (v i).subsemitermsTraversal.filterMap Semiterm.toTerm?
  | _, nrel _ v => .sum fun i ↦ (v i).subsemitermsTraversal.filterMap Semiterm.toTerm?
  | _,        ⊤ => .zero
  | _,        ⊥ => .zero
  | _,    φ ⋏ ψ => φ.subtermsTraversal.add ψ.subtermsTraversal
  | _,    φ ⋎ ψ => φ.subtermsTraversal.add ψ.subtermsTraversal
  | _,     ∀¹ φ => φ.subtermsTraversal
  | _,     ∃¹ φ => φ.subtermsTraversal

section

variable {t u : Semiterm L ξ n} (φ ψ : Semiformula L ξ n) {k : ℕ} (r : L.Rel k)
  (v : Fin k → Semiterm L ξ n)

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

end

section occurs

variable {φ : Semiformula L ξ n} {t : Semiterm L ξ n}

lemma Occurs.symbols_subset :
    φ.Occurs t → t.symbols ⊆ φ.functionSymbols := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    rintro ⟨i, hi⟩;
    exact Multiset.Subset.trans hi.symbols_subset (functionSymbols_rel_ss r v i)
  | hverum | hfalsum => simp
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    rintro (h | h);
    · exact Multiset.Subset.trans (ihφ h) Multiset.subset_add_left
    · exact Multiset.Subset.trans (ihψ h) Multiset.subset_add_right
  | hall φ ih | hexs φ ih => exact fun h ↦ by simpa using ih (t := Rew.bShift t) h

@[grind →] lemma Occurs.fvar? [DecidableEq ξ] {x : ξ} : φ.Occurs t → t.FVar? x → φ.FVar? x := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    rintro ⟨i, hi⟩ hx;
    simpa using ⟨i, hi.fvar? hx⟩
  | hverum | hfalsum => simp
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ => grind [fvar?_and, fvar?_or]
  | hall φ ih | hexs φ ih => simpa using fun h hx ↦ ih h (by simpa using hx)

lemma occurs_fvar_iff_fvar? [DecidableEq ξ] {x : ξ} : φ.Occurs &x ↔ φ.FVar? x := by
  induction φ using rec' <;> simp_all [Semiterm.occurs_fvar_iff_fvar?]

@[simp, grind =] lemma mem_subterms {t : Term L ξ} :
    t ∈ φ.subterms ↔ φ.Occurs (Rew.castLE (Nat.zero_le n) t) := by
  induction φ using rec' <;> simp_all [subterms, Semiterm.bShift_castLE]

lemma occurs_rew_iff {ω : Rew L ξ₁ n₁ ξ₂ n₂} {ω' : Rew L ξ₂ n₂ ξ₁ n₁}
    (hω : ω'.comp ω = Rew.id) (hb : ∀ i, (ω #i).complexity = 0) (hf : ∀ x, (ω &x).complexity = 0)
    {φ : Semiformula L ξ₁ n₁} {t : Semiterm L ξ₁ n₁} : (ω ▹ φ).Occurs (ω t) ↔ φ.Occurs t := by
  induction φ using rec' generalizing n₂ with
  | hrel r v | hnrel r v =>
    have hinj : Function.Injective ω := fun a b e ↦ by
      simpa [← Rew.comp_app, hω] using congrArg ω' e
    simp [Semiterm.occurs_rew_iff hinj hb hf]
  | hall φ ih | hexs φ ih =>
    simpa using ih (ω := ω.q) (ω' := ω'.q) (t := Rew.bShift t)
      (by rw [← Rew.q_comp, hω, Rew.q_id]) (fun i ↦ by cases i using Fin.cases <;> simp [hb])
      (fun x ↦ by simp [hf])
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ => simp [ihφ hω hb hf, ihψ hω hb hf]
  | hverum | hfalsum => simp

end occurs

end Semiformula

end FFL.FirstOrder

end
