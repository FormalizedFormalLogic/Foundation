module

public import Foundation.FirstOrder.Syntax.Classical.Symbols
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Replacing a term in terms and formulas
-/

@[expose] public section

namespace FFL.FirstOrder

variable {L : Language} {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ : ℕ}

namespace Semiterm

def replaceTerm [L.DecidableEq] [DecidableEq ξ] (s t u : Semiterm L ξ n) : Semiterm L ξ n :=
  if s = t then u else
    match s with
    |       #x => #x
    |       &x => &x
    | func f v => func f fun i ↦ (v i).replaceTerm t u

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

def unbShift? : Semiterm L ξ (n + 1) → Option (Semiterm L ξ n)
  |       #x => Fin.cases none (fun i ↦ some #i) x
  |       &x => some &x
  | func f v =>
    if h : ∀ i, (v i).unbShift?.isSome then some (func f fun i ↦ (v i).unbShift?.get (h i))
    else none

@[simp] lemma unbShift?_bShift (t : Semiterm L ξ n) : (Rew.bShift t).unbShift? = some t := by
  induction t <;> simp_all [unbShift?, Rew.func]

@[simp] lemma unbShift?_eq_some {s : Semiterm L ξ (n + 1)} :
    s.unbShift? = some t ↔ s = Rew.bShift t := by
  constructor;
  · intro h;
    induction s generalizing t with
    | bvar x => cases x using Fin.cases <;> simp [unbShift?] at h; simp [← h];
    | fvar x => simp [← Option.some_inj.mp h];
    | func f v ih =>
      simp only [unbShift?] at h;
      split_ifs at h with hs;
      cases h;
      simpa [Rew.func, funext_iff] using fun i ↦ ih i (by simp);
  · rintro rfl;
    simp

section rew

variable {ω : Rew L ξ₁ n₁ ξ₂ n₂}

lemma complexity_rew (hb : ∀ i, (ω #i).complexity = 0) (hf : ∀ x, (ω &x).complexity = 0)
    (t : Semiterm L ξ₁ n₁) : (ω t).complexity = t.complexity := by
  induction t <;> simp_all [complexity_func]

@[simp, grind =] lemma complexity_bShift (t : Semiterm L ξ n) :
    (Rew.bShift t).complexity = t.complexity :=
  complexity_rew (by simp) (by simp) t

end rew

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
  induction s <;> simp_all [replaceTerm_func, replaceTerm_bvar, replaceTerm_fvar]

lemma replaceTerm_of_complexity_eq_zero (h : s.complexity = 0) :
    s.replaceTerm t u = if s = t then u else s := by
  cases s <;> simp_all [complexity_func, replaceTerm_bvar, replaceTerm_fvar]

lemma rew_replaceTerm_rew [DecidableEq ξ₁] [DecidableEq ξ₂] {ξ₃ : Type*} {n₃ : ℕ}
    {ω : Rew L ξ₁ n₁ ξ₂ n₂} {σ : Rew L ξ₂ n₂ ξ₃ n₃} {σ' : Rew L ξ₁ n₁ ξ₃ n₃}
    (hω : Function.Injective ω) (hb : ∀ i, (ω #i).complexity = 0)
    (hf : ∀ x, (ω &x).complexity = 0) (hσ : ∀ r, σ (ω r) = σ' r)
    {t u : Semiterm L ξ₁ n₁} {x : Semiterm L ξ₂ n₂} (hx : σ x = σ' u) (r : Semiterm L ξ₁ n₁) :
    σ ((ω r).replaceTerm (ω t) x) = σ' (r.replaceTerm t u) := by
  induction r with
  | bvar i =>
    rw [replaceTerm_of_complexity_eq_zero (hb i), replaceTerm_bvar];
    by_cases e : #i = t;
    · subst e; simp [hx]
    · simp only [hω.ne e, e, ↓reduceIte, hσ]
  | fvar y =>
    rw [replaceTerm_of_complexity_eq_zero (hf y), replaceTerm_fvar];
    by_cases e : &y = t;
    · subst e; simp [hx]
    · simp only [hω.ne e, e, ↓reduceIte, hσ]
  | func f v ih =>
    rw [Rew.func', replaceTerm_func, ← Rew.func', replaceTerm_func];
    by_cases e : func f v = t;
    · subst e; simp [hx]
    · simp only [hω.ne e, e, ↓reduceIte];
      simp [Function.comp_def, ih]

@[simp, grind =] lemma replaceTerm_bShift (s : Semiterm L ξ n) :
    (Rew.bShift s).replaceTerm (Rew.bShift t) (Rew.bShift u) =
      Rew.bShift (s.replaceTerm t u) := by
  simpa using rew_replaceTerm_rew (σ := Rew.id) (σ' := Rew.bShift) bShift_injective
    (by simp) (by simp) (by simp) (by simp) s

@[simp, grind =] lemma replaceTerm_shift {t u : SyntacticSemiterm L n}
    (s : SyntacticSemiterm L n) :
    (Rew.shift s).replaceTerm (Rew.shift t) (Rew.shift u) = Rew.shift (s.replaceTerm t u) := by
  simpa using rew_replaceTerm_rew (σ := Rew.id) (σ' := Rew.shift) Rew.shift_Injective
    (by simp) (by simp) (by simp) (by simp) s

@[grind →] lemma fvar?_replaceTerm {x : ξ} (h : (s.replaceTerm t u).FVar? x) :
    s.FVar? x ∨ u.FVar? x := by
  induction s <;> grind [fvar?_func]

end replaceTerm

end

end Semiterm

namespace Semiformula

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

@[grind →] lemma fvar?_replaceTerm {φ : Semiformula L ξ n} {x : ξ}
    (h : (φ.replaceTerm t u).FVar? x) : φ.FVar? x ∨ u.FVar? x := by
  induction φ using rec' with
  | hall φ ih | hexs φ ih => simpa using ih h
  | hverum | hfalsum => simp_all
  | _ => simp_all [fvar?_rel, fvar?_nrel]; grind [Semiterm.fvar?_replaceTerm]

section rew

variable [DecidableEq ξ₁] [DecidableEq ξ₂]

lemma rew_replaceTerm_rew {ξ₃ : Type*} {n₃ : ℕ} {ω : Rew L ξ₁ n₁ ξ₂ n₂}
    {ω' : Rew L ξ₂ n₂ ξ₁ n₁} {σ : Rew L ξ₂ n₂ ξ₃ n₃} {σ' : Rew L ξ₁ n₁ ξ₃ n₃}
    (hω : ω'.comp ω = Rew.id) (hb : ∀ i, (ω #i).complexity = 0) (hf : ∀ x, (ω &x).complexity = 0)
    (hσ : σ.comp ω = σ') {t u : Semiterm L ξ₁ n₁} {x : Semiterm L ξ₂ n₂} (hx : σ x = σ' u)
    (φ : Semiformula L ξ₁ n₁) :
    σ ▹ (ω ▹ φ).replaceTerm (ω t) x = σ' ▹ φ.replaceTerm t u := by
  induction φ using rec' generalizing n₂ n₃ with
  | hrel r v | hnrel r v =>
    have hinj : Function.Injective ω := fun a b e ↦ by
      simpa [← Rew.comp_app, hω] using congrArg ω' e
    simp [Function.comp_def, Semiterm.rew_replaceTerm_rew hinj hb hf
      (fun r ↦ by rw [← Rew.comp_app, hσ]) hx]
  | hall φ ih | hexs φ ih =>
    simpa using ih (ω := ω.q) (ω' := ω'.q) (σ := σ.q) (σ' := σ'.q) (t := Rew.bShift t)
      (u := Rew.bShift u) (x := Rew.bShift x) (by rw [← Rew.q_comp, hω, Rew.q_id])
      (fun i ↦ by cases i using Fin.cases <;> simp [hb]) (fun x ↦ by simp [hf])
      (by rw [← Rew.q_comp, hσ]) (by simp [hx])
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ => simp [ihφ hω hb hf hσ hx, ihψ hω hb hf hσ hx]
  | hverum | hfalsum => simp

end rew

@[simp] lemma replaceTerm_shift (t u : SyntacticSemiterm L n) (φ : Semiproposition L n) :
    (shift φ).replaceTerm (Rew.shift t) (Rew.shift u) = shift (φ.replaceTerm t u) := by
  simpa using rew_replaceTerm_rew (ω' := Rew.map id Nat.pred) (σ := Rew.id) (σ' := Rew.shift)
    (by ext <;> simp [Rew.comp_app]) (by simp) (by simp) (by simp) (u := u) (by simp) φ

@[simp] lemma replaceTerm_free (t u : SyntacticTerm L) (φ : Semiproposition L 1) :
    (free φ).replaceTerm (Rew.shift t) (Rew.shift u) =
      free (φ.replaceTerm (Rew.bShift t) (Rew.bShift u)) := by
  simpa using rew_replaceTerm_rew (ω := Rew.free) (ω' := Rew.fix) (σ := Rew.id)
    (σ' := Rew.free) (t := Rew.bShift t) (u := Rew.bShift u) (x := Rew.shift u) (by simp)
    (fun i ↦ by cases i using Fin.lastCases <;> simp) (by simp) (by simp) (by simp) φ

end replaceTerm

section abstractTerm

variable [L.DecidableEq]

def abstractTerm (t : SyntacticTerm L) (φ : Proposition L) : Semiproposition L 1 :=
  (Rew.bShift ▹ φ).replaceTerm (Rew.bShift t) #0

variable {φ : Proposition L} {s t : SyntacticTerm L}

@[simp] lemma abstractTerm_subst (u : SyntacticTerm L) :
    (φ.abstractTerm t)/[u] = φ.replaceTerm t u := by
  simpa [abstractTerm] using rew_replaceTerm_rew (ω := Rew.bShift) (ω' := Rew.subst ![u])
    (σ := Rew.subst ![u]) (σ' := Rew.id) (t := t) (u := u) (x := #0) (by simp) (by simp)
    (by simp) (by simp) (by simp) φ

@[simp, grind =] lemma abstractTerm_neg : (∼φ).abstractTerm t = ∼φ.abstractTerm t := by
  simp [abstractTerm]

@[grind →] lemma fvar?_of_fvar?_abstractTerm {x : ℕ} (h : (φ.abstractTerm t).FVar? x) :
    φ.FVar? x := by
  rcases fvar?_replaceTerm h with h | h;
  · simpa using fvar?_rew h
  · simp at h

end abstractTerm

end Semiformula

end FFL.FirstOrder

end
