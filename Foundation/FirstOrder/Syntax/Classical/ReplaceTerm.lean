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

@[simp, grind =] lemma occurs_bvar (x : Fin n) :
    (#x : Semiterm L ξ n).Occurs t ↔ #x = t := Iff.rfl

@[simp, grind =] lemma occurs_fvar (x : ξ) : (&x : Semiterm L ξ n).Occurs t ↔ &x = t := Iff.rfl

@[grind =] lemma occurs_func :
    (func f v).Occurs t ↔ func f v = t ∨ ∃ i, (v i).Occurs t := Iff.rfl

lemma occurs_func_of_occurs (i : Fin k) (h : (v i).Occurs t) : (func f v).Occurs t :=
  (occurs_func f v).mpr <| by right; exact ⟨i, h⟩

@[simp, grind .] lemma occurs_self (t : Semiterm L ξ n) : t.Occurs t := by
  cases t <;> simp [occurs_func]

lemma Occurs.trans : s.Occurs t → t.Occurs w → s.Occurs w := by
  induction s <;> grind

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

lemma Occurs.symbols_subset [L.DecidableEq] : s.Occurs t → t.symbols ⊆ s.symbols := by
  induction s with
  | bvar | fvar => rintro rfl; rfl
  | func f v ih =>
    rintro (rfl | ⟨i, hi⟩);
    · rfl
    · exact (ih i hi).trans (lang_func_ss f v i)

lemma Occurs.fvar? [DecidableEq ξ] {x : ξ} : s.Occurs t → t.FVar? x → s.FVar? x := by
  induction s <;> grind [fvar?_func]

@[simp, grind =] lemma termSize_bvar (x : Fin n) : (#x : Semiterm L ξ n).termSize = 0 := rfl

@[simp, grind =] lemma termSize_fvar (x : ξ) : (&x : Semiterm L ξ n).termSize = 0 := rfl

@[grind =] lemma termSize_func :
    (func f v).termSize = ∑ i, (v i).termSize + 1 := rfl

lemma termSize_eq_zero_iff : t.termSize = 0 ↔ (∃ x, t = #x) ∨ ∃ x, t = &x := by
  cases t <;> simp [termSize_func]

lemma occurs_of_termSize_eq_zero (h : s.termSize = 0) : s.Occurs t ↔ s = t := by
  cases s <;> simp_all [termSize_func]

lemma occurs_bvar_iff_mem_bv {x : Fin n} : s.Occurs #x ↔ x ∈ s.bv := by
  induction s <;> simp_all [occurs_func, bv_func, eq_comm]

lemma occurs_fvar_iff_fvar? [DecidableEq ξ] {x : ξ} : s.Occurs &x ↔ s.FVar? x := by
  induction s <;> simp_all [occurs_func, eq_comm]

lemma Pure.bv_eq_empty_of_occurs (hs : s.Pure S) (h : s.Occurs t) (ht : t.Foreign S) :
    t.bv = ∅ := by
  induction s with
  | bvar | fvar => subst h; simp_all
  | func f v ih =>
    rcases h with rfl | ⟨i, hi⟩;
    · exact hs.1.resolve_left ht
    · exact ih i (hs.2 i) hi

lemma bShift_injective :
    Function.Injective (Rew.bShift : Semiterm L ξ n → Semiterm L ξ (n + 1)) :=
  Rew.map_inj (Fin.succ_injective _) Function.injective_id

@[simp] lemma bv_bShift_eq_empty : (Rew.bShift t).bv = ∅ ↔ t.bv = ∅ := by
  induction t <;> simp_all [bv_func, Finset.biUnion_eq_empty]

@[simp, grind =] lemma foreign_bShift : (Rew.bShift t).Foreign S ↔ t.Foreign S := by
  cases t <;> simp

lemma exists_bShift_of_bv_eq_empty {t : Semiterm L ξ (n + 1)} (h : t.bv = ∅) :
    ∃ t', t = Rew.bShift t' ∧ t'.bv = ∅ := by
  obtain ⟨t', rfl⟩ := (Rew.positive_iff (t := t)).mp fun x hx ↦ by simp_all;
  exact ⟨t', rfl, by simpa using h⟩

lemma finite_occurs (s : Semiterm L ξ n) : {t | s.Occurs t}.Finite := by
  induction s with
  | bvar x => simp
  | fvar x => simp
  | func f v ih =>
    apply ((Set.finite_singleton (func f v)).union (Set.finite_iUnion ih)).subset;
    intro t h;
    simpa [occurs_func, eq_comm] using h

lemma symbols_subset_of_not_foreign [L.DecidableEq] (h : ∀ t, s.Occurs t → ¬t.Foreign S) :
    ↑s.symbols ⊆ S := by
  induction s with
  | bvar | fvar => simp
  | func f v ih =>
    have hf : ⟨_, f⟩ ∈ S := by simpa using h _ (occurs_self _);
    simpa [symbols_func, Set.insert_subset_iff, hf] using fun i ↦ ih i fun t ht ↦ h t (by grind)

section rew

variable {ω : Rew L ξ₁ n₁ ξ₂ n₂}

lemma termSize_rew (hb : ∀ i, (ω #i).termSize = 0) (hf : ∀ x, (ω &x).termSize = 0)
    (t : Semiterm L ξ₁ n₁) : (ω t).termSize = t.termSize := by
  induction t <;> simp_all [termSize_func]

lemma occurs_rew_iff (hω : Function.Injective ω) (hb : ∀ i, (ω #i).termSize = 0)
    (hf : ∀ x, (ω &x).termSize = 0) {s t : Semiterm L ξ₁ n₁} :
    (ω s).Occurs (ω t) ↔ s.Occurs t := by
  induction s with
  | bvar x => simp [occurs_of_termSize_eq_zero (hb x), hω.eq_iff]
  | fvar x => simp [occurs_of_termSize_eq_zero (hf x), hω.eq_iff]
  | func f v ih => rw [Rew.func', occurs_func, ← Rew.func', hω.eq_iff]; simp [occurs_func, ih]

@[simp] lemma occurs_bShift_iff : (Rew.bShift s).Occurs (Rew.bShift t) ↔ s.Occurs t :=
  occurs_rew_iff bShift_injective (by simp) (by simp)

@[simp, grind =] lemma termSize_bShift (t : Semiterm L ξ n) :
    (Rew.bShift t).termSize = t.termSize :=
  termSize_rew (by simp) (by simp) t

lemma bv_rew_eq_empty {t : Semiterm L ξ₁ n₁} (h : t.bv = ∅)
    (hf : ∀ x, t.Occurs &x → (ω &x).bv = ∅) : (ω t).bv = ∅ := by
  induction t <;> simp_all [bv_func, occurs_func, Finset.biUnion_eq_empty]; grind

lemma Pure.rew_of (hb : ∀ i, (ω #i).Pure S) (hf : ∀ x, (ω &x).Pure S) {t : Semiterm L ξ₁ n₁}
    (ht : t.Pure S) (h : ∀ s, t.Occurs s → s.Foreign S → ∀ x, s.Occurs &x → (ω &x).bv = ∅) :
    (ω t).Pure S := by
  induction t with
  | bvar i => exact hb i
  | fvar x => exact hf x
  | func f v ih =>
    rw [Rew.func', pure_func, ← Rew.func'];
    and_intros;
    · by_cases hS : ⟨_, f⟩ ∈ S
      · left; exact hS
      · right; exact bv_rew_eq_empty (ht.1.resolve_left hS) (h _ (occurs_self _) hS)
    · intro i;
      exact ih i (ht.2 i) fun s hs ↦ h s (by grind)

lemma Pure.rew (hb : ∀ i, (ω #i).Pure S) (hf : ∀ x, (ω &x).bv = ∅)
    {t : Semiterm L ξ₁ n₁} : t.Pure S → (ω t).Pure S := fun ht ↦
  ht.rew_of hb (fun x ↦ pure_of_bv_eq_empty (hf x)) fun _ _ _ x _ ↦ hf x

lemma Pure.occurs_rew {r : Semiterm L ξ₁ n₁} {t : Semiterm L ξ₂ n₂} (hr : r.Pure S)
    (ht : t.Foreign S) (h : (ω r).Occurs t) :
    (∃ w, r.Occurs w ∧ w.bv = ∅ ∧ ω w = t) ∨ (∃ i, (ω #i).Occurs t) ∨ ∃ x, (ω &x).Occurs t := by
  induction r with
  | bvar i => right; left; exact ⟨i, h⟩
  | fvar x => right; right; exact ⟨x, h⟩
  | func f v ih =>
    rw [Rew.func', occurs_func] at h;
    rcases h with h | ⟨i, hi⟩;
    · left;
      subst h;
      exact ⟨func f v, occurs_self _, hr.1.resolve_left ht, Rew.func' _ _ _⟩
    · rcases ih i (hr.2 i) hi with ⟨w, hw, hb, he⟩ | h | h
      · left; exact ⟨w, by grind, hb, he⟩
      · right; left; exact h
      · right; right; exact h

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

lemma replaceTerm_of_not_occurs (h : ¬s.Occurs t) : s.replaceTerm t u = s := by
  induction s <;> simp_all [occurs_func, replaceTerm_func, replaceTerm_bvar, replaceTerm_fvar]

lemma replaceTerm_of_termSize_eq_zero (h : s.termSize = 0) :
    s.replaceTerm t u = if s = t then u else s := by
  cases s <;> simp_all [termSize_func, replaceTerm_bvar, replaceTerm_fvar]

lemma rew_replaceTerm_rew [DecidableEq ξ₁] [DecidableEq ξ₂] {ξ₃ : Type*} {n₃ : ℕ}
    {ω : Rew L ξ₁ n₁ ξ₂ n₂} {σ : Rew L ξ₂ n₂ ξ₃ n₃} {σ' : Rew L ξ₁ n₁ ξ₃ n₃}
    (hω : Function.Injective ω) (hb : ∀ i, (ω #i).termSize = 0)
    (hf : ∀ x, (ω &x).termSize = 0) (hσ : ∀ r, σ (ω r) = σ' r)
    {t u : Semiterm L ξ₁ n₁} {x : Semiterm L ξ₂ n₂} (hx : σ x = σ' u) (r : Semiterm L ξ₁ n₁) :
    σ ((ω r).replaceTerm (ω t) x) = σ' (r.replaceTerm t u) := by
  induction r with
  | bvar i =>
    rw [replaceTerm_of_termSize_eq_zero (hb i), replaceTerm_bvar];
    by_cases e : #i = t;
    · subst e; simp [hx]
    · simp only [hω.ne e, e, ↓reduceIte, hσ]
  | fvar y =>
    rw [replaceTerm_of_termSize_eq_zero (hf y), replaceTerm_fvar];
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

@[grind .] lemma symbols_replaceTerm_subset (s : Semiterm L ξ n) :
    (s.replaceTerm t u).symbols ⊆ s.symbols ∪ u.symbols := by
  induction s <;> grind

lemma termSize_replaceTerm_le (h : u.termSize ≤ t.termSize) (s : Semiterm L ξ n) :
    (s.replaceTerm t u).termSize ≤ s.termSize := by
  induction s with
  | bvar | fvar => grind
  | func f v ih =>
    rw [replaceTerm_func];
    split_ifs with he;
    · exact he ▸ h
    · simpa [termSize_func] using Finset.sum_le_sum fun i _ ↦ ih i

lemma termSize_replaceTerm_lt (h : u.termSize < t.termSize) (hs : s.Occurs t) :
    (s.replaceTerm t u).termSize < s.termSize := by
  induction s with
  | bvar | fvar => grind
  | func f v ih =>
    rw [replaceTerm_func];
    split_ifs with he;
    · exact he ▸ h
    · obtain ⟨i, hi⟩ := hs.resolve_left he;
      simpa [termSize_func] using Finset.sum_lt_sum
        (fun j _ ↦ termSize_replaceTerm_le h.le (v j)) ⟨i, by simp, ih i hi⟩

lemma Occurs.occurs_replaceTerm (h : s.Occurs t) : (s.replaceTerm t u).Occurs u := by
  induction s with
  | bvar | fvar => subst h; simp
  | func f v ih =>
    rw [replaceTerm_func];
    split_ifs with he;
    · exact occurs_self u
    · obtain ⟨i, hi⟩ := h.resolve_left he;
      exact occurs_func_of_occurs _ _ i (ih i hi)

lemma Occurs.of_replaceTerm (h : (s.replaceTerm t u).Occurs w) (hw : ¬w.Occurs u)
    (hu : ¬u.Occurs w) : s.Occurs w ∧ ¬w.Occurs t := by
  induction s with
  | bvar | fvar => grind
  | func f v ih =>
    rw [replaceTerm_func] at h;
    split_ifs at h with he;
    · exact absurd h hu;
    rcases h with h | ⟨i, hi⟩;
    · have hv : ∀ i, ¬(v i).Occurs t := fun i hi ↦
        hw (h ▸ occurs_func_of_occurs _ _ i hi.occurs_replaceTerm)
      have : w = func f v := by simp [← h, replaceTerm_of_not_occurs (hv _)];
      subst this;
      exact ⟨occurs_self _, by simp [occurs_func, he, hv]⟩
    · obtain ⟨h₁, h₂⟩ := ih i hi;
      exact ⟨occurs_func_of_occurs _ _ i h₁, h₂⟩

lemma Pure.replaceTerm (hs : s.Pure S) (hu : u.Pure S)
    (h : ∀ w, s.Occurs w → w.Foreign S → w ≠ t → ¬w.Occurs t) : (s.replaceTerm t u).Pure S := by
  induction s with
  | bvar | fvar => grind [pure_bvar, pure_fvar]
  | func f v ih =>
    rw [replaceTerm_func];
    split_ifs with he;
    · exact hu;
    rw [pure_func];
    and_intros;
    · by_cases hS : ⟨_, f⟩ ∈ S
      · left; exact hS
      · have hv : ∀ i, ¬(v i).Occurs t := fun i hi ↦
          h _ (occurs_self _) hS he (occurs_func_of_occurs _ _ i hi)
        right;
        simpa [replaceTerm_of_not_occurs (hv _)] using hs.1.resolve_left hS
    · intro i;
      exact ih i (hs.2 i) fun w hw ↦ h w (by grind)

lemma Pure.replaceTerm_rew [DecidableEq ξ₁] [DecidableEq ξ₂] {ω ω' : Rew L ξ₁ n₁ ξ₂ n₂}
    {t₁ u₁ : Semiterm L ξ₁ n₁} {t₂ u₂ : Semiterm L ξ₂ n₂}
    (hb : ∀ i, (ω #i).replaceTerm t₂ u₂ = ω' #i) (hf : ∀ x, (ω &x).replaceTerm t₂ u₂ = ω' &x)
    (hu : ω' u₁ = u₂) (ht : ω t₁ = t₂) (ht' : ∀ w, w.bv = ∅ → ω w = t₂ → w = t₁)
    (ht₁ : t₁.Foreign S) (ht₂ : t₂.Foreign S) {r : Semiterm L ξ₁ n₁} (hr : r.Pure S) :
    (ω r).replaceTerm t₂ u₂ = ω' (r.replaceTerm t₁ u₁) := by
  induction r with
  | bvar i =>
    have : #i ≠ t₁ := by rintro rfl; simp at ht₁;
    simp [replaceTerm_bvar, this, hb]
  | fvar x =>
    have : &x ≠ t₁ := by rintro rfl; simp at ht₁;
    simp [replaceTerm_fvar, this, hf]
  | func f v ih =>
    by_cases he : func f v = t₁;
    · subst he; simp [ht, hu]
    · have : ω (func f v) ≠ t₂ := fun h ↦
        he <| ht' _ (hr.1.resolve_left <| by simpa [← h] using ht₂) h
      rw [Rew.func'] at this ⊢;
      simp [replaceTerm_func, he, this, Function.comp_def, ih _ (hr.2 _)]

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
  induction φ using rec' <;> simp_all [Semiterm.Pure.mono h]

lemma pure_of_functionSymbols_subset [L.DecidableEq] (h : ↑φ.functionSymbols ⊆ S) :
    φ.Pure S := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    exact fun i ↦ Semiterm.pure_of_symbols_subset <|
      (Finset.coe_subset.mpr (functionSymbols_rel_ss r v i)).trans h
  | _ => simp_all [Set.union_subset_iff]

lemma Pure.bv_eq_empty_of_occurs {t : Semiterm L ξ n} (hφ : φ.Pure S) (h : φ.Occurs t)
    (ht : t.Foreign S) : t.bv = ∅ := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    obtain ⟨i, hi⟩ := h;
    exact (hφ i).bv_eq_empty_of_occurs hi ht
  | hverum | hfalsum => simp_all
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    rcases h with h | h;
    · exact ihφ hφ.1 h ht
    · exact ihψ hφ.2 h ht
  | hall φ ih | hexs φ ih => simpa using ih hφ h (by simpa using ht)

lemma Pure.exists_bShift_of_occurs {φ : Semiformula L ξ (n + 1)} {t : Semiterm L ξ (n + 1)}
    (hφ : φ.Pure S) (h : φ.Occurs t) (ht : t.Foreign S) : ∃ t', t = Rew.bShift t' := by
  obtain ⟨t', rfl, -⟩ := Semiterm.exists_bShift_of_bv_eq_empty (hφ.bv_eq_empty_of_occurs h ht);
  exact ⟨t', rfl⟩

lemma Pure.rew_of {ω : Rew L ξ₁ n₁ ξ₂ n₂} (hb : ∀ i, (ω #i).Pure S) (hf : ∀ x, (ω &x).Pure S)
    {φ : Semiformula L ξ₁ n₁} (hφ : φ.Pure S)
    (h : ∀ s, φ.Occurs s → s.Foreign S → ∀ x, s.Occurs &x → (ω &x).bv = ∅) :
    (ω ▹ φ).Pure S := by
  induction φ using rec' generalizing n₂ with
  | hrel r v | hnrel r v =>
    simpa using fun i ↦ (hφ i).rew_of hb hf fun s hs ↦ h s ⟨i, hs⟩
  | hverum | hfalsum => simp
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    simpa using ⟨ihφ hb hf hφ.1 fun s hs ↦ h s (by simp [hs]),
      ihψ hb hf hφ.2 fun s hs ↦ h s (by simp [hs])⟩
  | hall φ ih | hexs φ ih =>
    have hb' : ∀ i, (ω.q #i).Pure S := fun i ↦ by
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa using (hb i).rew (ω := Rew.bShift) (by simp) (by simp)
    have hf' : ∀ x, (ω.q &x).Pure S := fun x ↦ by
      simpa using (hf x).rew (ω := Rew.bShift) (by simp) (by simp)
    have h' : ∀ s, φ.Occurs s → s.Foreign S → ∀ x, s.Occurs &x → (ω.q &x).bv = ∅ := by
      intro s hs hsf x hx;
      obtain ⟨s, rfl⟩ := hφ.exists_bShift_of_occurs hs hsf;
      simpa using h s hs (by simpa using hsf) x ((Semiterm.occurs_bShift_iff (t := &x)).mp hx)
    simpa using ih hb' hf' hφ h'

lemma Pure.rew {ω : Rew L ξ₁ n₁ ξ₂ n₂} (hb : ∀ i, (ω #i).Pure S) (hf : ∀ x, (ω &x).bv = ∅)
    {φ : Semiformula L ξ₁ n₁} : φ.Pure S → (ω ▹ φ).Pure S := fun hφ ↦
  hφ.rew_of hb (fun x ↦ Semiterm.pure_of_bv_eq_empty (hf x)) fun _ _ _ x _ ↦ hf x

lemma Pure.shift {φ : Semiproposition L n} : φ.Pure S → (shift φ).Pure S :=
  Pure.rew (by simp) (by simp)

lemma Pure.free {φ : Semiproposition L (n + 1)} : φ.Pure S → (free φ).Pure S :=
  Pure.rew (fun i ↦ by cases i using Fin.lastCases <;> simp) (by simp)

lemma Pure.subst {φ : Semiformula L ξ 1} {t : Semiterm L ξ n} (ht : t.Pure S) :
    φ.Pure S → (φ/[t]).Pure S :=
  Pure.rew (fun i ↦ by simpa [Fin.fin_one_eq_zero i] using ht) (by simp)

end pure

section occurs

variable {φ : Semiformula L ξ n} {t : Semiterm L ξ n}

lemma Occurs.symbols_subset [L.DecidableEq] :
    φ.Occurs t → t.symbols ⊆ φ.functionSymbols := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    rintro ⟨i, hi⟩;
    exact hi.symbols_subset.trans (functionSymbols_rel_ss r v i)
  | hverum | hfalsum => simp
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    rintro (h | h);
    · exact (ihφ h).trans Finset.subset_union_left
    · exact (ihψ h).trans Finset.subset_union_right
  | hall φ ih | hexs φ ih => exact fun h ↦ by simpa using ih (t := Rew.bShift t) h

lemma Occurs.fvar? [DecidableEq ξ] {x : ξ} : φ.Occurs t → t.FVar? x → φ.FVar? x := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    rintro ⟨i, hi⟩ hx;
    simpa using ⟨i, hi.fvar? hx⟩
  | hverum | hfalsum => simp
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ => grind [fvar?_and, fvar?_or]
  | hall φ ih | hexs φ ih => simpa using fun h hx ↦ ih h (by simpa using hx)

lemma finite_occurs (φ : Semiformula L ξ n) : {t | φ.Occurs t}.Finite := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    simpa [Set.ofPred_exists] using Set.finite_iUnion fun i ↦ (v i).finite_occurs
  | hverum | hfalsum => simp
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ => simpa [Set.ofPred_or] using ihφ.union ihψ
  | hall φ ih | hexs φ ih => simpa using ih.preimage Semiterm.bShift_injective.injOn

lemma functionSymbols_subset_of_pure [L.DecidableEq] (hφ : φ.Pure S)
    (h : ∀ t, φ.Occurs t → ¬t.Foreign S) : ↑φ.functionSymbols ⊆ S := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    simpa [functionSymbols_rel, functionSymbols_nrel] using fun i ↦
      Semiterm.symbols_subset_of_not_foreign fun t ht ↦ h t ⟨i, ht⟩
  | hverum | hfalsum => simp
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    simpa using ⟨ihφ hφ.1 fun t ht ↦ h t (by simp [ht]), ihψ hφ.2 fun t ht ↦ h t (by simp [ht])⟩
  | hall φ ih | hexs φ ih =>
    have h' : ∀ t, φ.Occurs t → ¬t.Foreign S := by
      intro t ht hf;
      obtain ⟨t, rfl⟩ := hφ.exists_bShift_of_occurs ht hf;
      exact h t ht (by simpa using hf)
    simpa using ih hφ h'

lemma Pure.occurs_rew {ω : Rew L ξ₁ n₁ ξ₂ n₂} {φ : Semiformula L ξ₁ n₁} {t : Semiterm L ξ₂ n₂}
    (hφ : φ.Pure S) (ht : t.Foreign S) (h : (ω ▹ φ).Occurs t) :
    (∃ w, φ.Occurs w ∧ w.bv = ∅ ∧ ω w = t) ∨ (∃ i, (ω #i).Occurs t) ∨ ∃ x, (ω &x).Occurs t := by
  induction φ using rec' generalizing n₂ with
  | hrel r v | hnrel r v =>
    obtain ⟨i, hi⟩ : ∃ i, (ω (v i)).Occurs t := by simpa using h;
    rcases (hφ i).occurs_rew ht hi with ⟨w, hw, hb, he⟩ | h | h;
    · left; exact ⟨w, ⟨i, hw⟩, hb, he⟩
    · right; left; exact h
    · right; right; exact h
  | hverum | hfalsum => simp at h
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    rcases (by simpa using h : (ω ▹ φ).Occurs t ∨ (ω ▹ ψ).Occurs t) with h | h;
    · rcases ihφ hφ.1 ht h with ⟨w, hw, hb, he⟩ | h | h
      · left; exact ⟨w, by simp [hw], hb, he⟩
      · right; left; exact h
      · right; right; exact h
    · rcases ihψ hφ.2 ht h with ⟨w, hw, hb, he⟩ | h | h
      · left; exact ⟨w, by simp [hw], hb, he⟩
      · right; left; exact h
      · right; right; exact h
  | hall φ ih | hexs φ ih =>
    rcases ih (ω := ω.q) (t := Rew.bShift t) hφ (by simpa using ht) (by simpa using h) with
      ⟨w, hw, hb, he⟩ | ⟨i, hi⟩ | ⟨x, hx⟩
    · obtain ⟨w, rfl, hb'⟩ := Semiterm.exists_bShift_of_bv_eq_empty hb;
      left; exact ⟨w, hw, hb', Semiterm.bShift_injective (by simpa using he)⟩
    · cases i using Fin.cases with
      | zero => exact absurd hi.symm (Rew.bShift_ne_zero t)
      | succ i => right; left; exact ⟨i, by simpa using hi⟩
    · right; right; exact ⟨x, by simpa using hx⟩

lemma occurs_subst_of_pure {φ : Semiformula L ξ 1} {s t : Semiterm L ξ 0} (hφ : φ.Pure S)
    (ht : t.Foreign S) (h : (φ/[s]).Occurs t) : φ.Occurs (Rew.bShift t) ∨ s.Occurs t := by
  rcases hφ.occurs_rew ht h with ⟨w, hw, hb, rfl⟩ | ⟨i, hi⟩ | ⟨x, hx⟩;
  · obtain ⟨w, rfl, -⟩ := Semiterm.exists_bShift_of_bv_eq_empty hb;
    left; simpa using hw
  · right; simpa [Fin.fin_one_eq_zero i] using hi
  · simp only [Rew.subst_fvar, Semiterm.occurs_fvar] at hx;
    simp [← hx] at ht

lemma not_occurs_free_of_pure {φ : Semiproposition L 1} {t : SyntacticTerm L} (hφ : φ.Pure S)
    (ht : t.Foreign S) (h₀ : t.FVar? 0) : ¬(free φ).Occurs t := by
  intro h;
  rcases hφ.occurs_rew ht h with ⟨w, hw, hb, rfl⟩ | ⟨i, hi⟩ | ⟨x, hx⟩;
  · obtain ⟨w, rfl, -⟩ := Semiterm.exists_bShift_of_bv_eq_empty hb;
    rcases Semiterm.fvar?_rew (ω := Rew.shift) (t := w) (by simpa using h₀) with
      ⟨i, hi⟩ | ⟨z, -, hz⟩
    · simp at hi
    · simp at hz
  · simp at hi;
    simp [← hi] at ht
  · simp at hx;
    simp [← hx] at ht

lemma termSize_rew {ω : Rew L ξ₁ n₁ ξ₂ n₂} (hb : ∀ i, (ω #i).termSize = 0)
    (hf : ∀ x, (ω &x).termSize = 0) (φ : Semiformula L ξ₁ n₁) :
    (ω ▹ φ).termSize = φ.termSize := by
  induction φ using rec' generalizing n₂ with
  | hrel r v | hnrel r v => simp [Semiterm.termSize_rew hb hf]
  | hall φ ih | hexs φ ih =>
    simpa using ih (ω := ω.q) (fun i ↦ by cases i using Fin.cases <;> simp [hb])
      (fun x ↦ by simp [hf])
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ => simp [ihφ hb hf, ihψ hb hf]
  | hverum | hfalsum => simp

lemma occurs_rew_iff {ω : Rew L ξ₁ n₁ ξ₂ n₂} {ω' : Rew L ξ₂ n₂ ξ₁ n₁}
    (hω : ω'.comp ω = Rew.id) (hb : ∀ i, (ω #i).termSize = 0) (hf : ∀ x, (ω &x).termSize = 0)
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
  induction φ using rec' <;> simp_all [Semiterm.replaceTerm_of_not_occurs]

@[simp, grind =] lemma posRels_replaceTerm : (φ.replaceTerm t u).posRels = φ.posRels := by
  induction φ using rec' <;> simp [*]

@[simp, grind =] lemma negRels_replaceTerm : (φ.replaceTerm t u).negRels = φ.negRels := by
  induction φ using rec' <;> simp [*]

@[grind →] lemma fvar?_replaceTerm {φ : Semiformula L ξ n} {x : ξ}
    (h : (φ.replaceTerm t u).FVar? x) : φ.FVar? x ∨ u.FVar? x := by
  induction φ using rec' with
  | hall φ ih | hexs φ ih => simpa using ih h
  | hverum | hfalsum => simp_all
  | _ => simp_all [fvar?_rel, fvar?_nrel]; grind [Semiterm.fvar?_replaceTerm]

@[grind .] lemma functionSymbols_replaceTerm_subset :
    (φ.replaceTerm t u).functionSymbols ⊆ φ.functionSymbols ∪ u.symbols := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    intro s hs;
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hs;
    grind [Semiterm.symbols_replaceTerm_subset (t := t) (u := u) (v i)]
  | hall φ ih | hexs φ ih => simpa using ih (t := Rew.bShift t) (u := Rew.bShift u)
  | _ => grind

lemma termSize_replaceTerm_le (h : u.termSize ≤ t.termSize) (φ : Semiformula L ξ n) :
    (φ.replaceTerm t u).termSize ≤ φ.termSize := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    simpa using Finset.sum_le_sum fun i _ ↦ Semiterm.termSize_replaceTerm_le h (v i)
  | hall φ ih | hexs φ ih => simpa using ih (by simpa using h)
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ => simpa using add_le_add (ihφ h) (ihψ h)
  | hverum | hfalsum => simp

lemma termSize_replaceTerm_lt (h : u.termSize < t.termSize) {φ : Semiformula L ξ n}
    (hφ : φ.Occurs t) : (φ.replaceTerm t u).termSize < φ.termSize := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    obtain ⟨i, hi⟩ := hφ;
    simpa using Finset.sum_lt_sum (fun j _ ↦ Semiterm.termSize_replaceTerm_le h.le (v j))
      ⟨i, by simp, Semiterm.termSize_replaceTerm_lt h hi⟩
  | hall φ ih | hexs φ ih => simpa using ih (by simpa using h) hφ
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    rcases hφ with hφ | hψ;
    · simpa using add_lt_add_of_lt_of_le (ihφ h hφ) (termSize_replaceTerm_le h.le ψ)
    · simpa using add_lt_add_of_le_of_lt (termSize_replaceTerm_le h.le φ) (ihψ h hψ)
  | hverum | hfalsum => simp at hφ

lemma Occurs.of_replaceTerm {φ : Semiformula L ξ n} {w : Semiterm L ξ n}
    (h : (φ.replaceTerm t u).Occurs w) (hw : ¬w.Occurs u) (hu : ¬u.Occurs w) :
    φ.Occurs w ∧ ¬w.Occurs t := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    obtain ⟨i, hi⟩ := h;
    obtain ⟨h₁, h₂⟩ := hi.of_replaceTerm hw hu;
    exact ⟨⟨i, h₁⟩, h₂⟩
  | hverum | hfalsum => simp at h
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    rcases h with h | h;
    · obtain ⟨h₁, h₂⟩ := ihφ h hw hu;
      exact ⟨by simp [h₁], h₂⟩
    · obtain ⟨h₁, h₂⟩ := ihψ h hw hu;
      exact ⟨by simp [h₁], h₂⟩
  | hall φ ih | hexs φ ih =>
    simpa using ih (t := Rew.bShift t) (u := Rew.bShift u) (w := Rew.bShift w) h
      (by simpa using hw) (by simpa using hu)

lemma Pure.replaceTerm {φ : Semiformula L ξ n} (hφ : φ.Pure S) (hu : u.Pure S)
    (h : ∀ w, φ.Occurs w → w.Foreign S → w ≠ t → ¬w.Occurs t) : (φ.replaceTerm t u).Pure S := by
  induction φ using rec' with
  | hrel r v | hnrel r v => exact fun i ↦ (hφ i).replaceTerm hu fun w hw ↦ h w ⟨i, hw⟩
  | hverum | hfalsum => simp
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    exact ⟨ihφ hφ.1 hu fun w hw ↦ h w (by simp [hw]), ihψ hφ.2 hu fun w hw ↦ h w (by simp [hw])⟩
  | hall φ ih | hexs φ ih =>
    have h' : ∀ w, φ.Occurs w → w.Foreign S → w ≠ Rew.bShift t → ¬w.Occurs (Rew.bShift t) := by
      intro w hw hf hne;
      obtain ⟨w, rfl⟩ := hφ.exists_bShift_of_occurs hw hf;
      simpa using h w hw (by simpa using hf) (by rintro rfl; exact hne rfl)
    exact ih hφ (hu.rew (ω := Rew.bShift) (by simp) (by simp)) h'

section rew

variable [DecidableEq ξ₁] [DecidableEq ξ₂]

lemma rew_replaceTerm_rew {ξ₃ : Type*} {n₃ : ℕ} {ω : Rew L ξ₁ n₁ ξ₂ n₂}
    {ω' : Rew L ξ₂ n₂ ξ₁ n₁} {σ : Rew L ξ₂ n₂ ξ₃ n₃} {σ' : Rew L ξ₁ n₁ ξ₃ n₃}
    (hω : ω'.comp ω = Rew.id) (hb : ∀ i, (ω #i).termSize = 0) (hf : ∀ x, (ω &x).termSize = 0)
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

lemma Pure.replaceTerm_rew {ω ω' : Rew L ξ₁ n₁ ξ₂ n₂} {t₁ u₁ : Semiterm L ξ₁ n₁}
    {t₂ u₂ : Semiterm L ξ₂ n₂}
    (hb : ∀ i, (ω #i).replaceTerm t₂ u₂ = ω' #i) (hf : ∀ x, (ω &x).replaceTerm t₂ u₂ = ω' &x)
    (hu : ω' u₁ = u₂) (ht : ω t₁ = t₂) (ht' : ∀ w, w.bv = ∅ → ω w = t₂ → w = t₁)
    (ht₁ : t₁.Foreign S) (ht₂ : t₂.Foreign S) {φ : Semiformula L ξ₁ n₁} (hφ : φ.Pure S) :
    (ω ▹ φ).replaceTerm t₂ u₂ = ω' ▹ φ.replaceTerm t₁ u₁ := by
  induction φ using rec' generalizing n₂ with
  | hrel r v | hnrel r v =>
    simp [Function.comp_def, Semiterm.Pure.replaceTerm_rew hb hf hu ht ht' ht₁ ht₂ (hφ _)]
  | hall φ ih | hexs φ ih =>
    have hb' : ∀ i, (ω.q #i).replaceTerm (Rew.bShift t₂) (Rew.bShift u₂) = ω'.q #i := by
      intro i;
      cases i using Fin.cases with
      | zero => simp [Semiterm.replaceTerm_bvar, (Rew.bShift_ne_zero t₂).symm]
      | succ i => simp [hb]
    have ht'' : ∀ w, w.bv = ∅ → ω.q w = Rew.bShift t₂ → w = Rew.bShift t₁ := by
      intro w hw e;
      obtain ⟨w, rfl, hw'⟩ := Semiterm.exists_bShift_of_bv_eq_empty hw;
      rw [ht' w hw' (Semiterm.bShift_injective (by simpa using e))]
    simpa using ih (ω := ω.q) (ω' := ω'.q) hb' (fun x ↦ by simp [hf]) (by simp [hu])
      (by simp [ht]) ht''
      (by simpa using ht₁) (by simpa using ht₂) hφ
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    simp [ihφ hb hf hu ht ht' ht₁ ht₂ hφ.1, ihψ hb hf hu ht ht' ht₁ ht₂ hφ.2]
  | hverum | hfalsum => simp

end rew

lemma replaceTerm_shift (t u : SyntacticSemiterm L n) (φ : Semiproposition L n) :
    (shift φ).replaceTerm (Rew.shift t) (Rew.shift u) = shift (φ.replaceTerm t u) := by
  simpa using rew_replaceTerm_rew (ω' := Rew.map id Nat.pred) (σ := Rew.id) (σ' := Rew.shift)
    (by ext <;> simp [Rew.comp_app]) (by simp) (by simp) (by simp) (u := u) (by simp) φ

lemma replaceTerm_free (t u : SyntacticTerm L) (φ : Semiproposition L 1) :
    (free φ).replaceTerm (Rew.shift t) (Rew.shift u) =
      free (φ.replaceTerm (Rew.bShift t) (Rew.bShift u)) := by
  simpa using rew_replaceTerm_rew (ω := Rew.free) (ω' := Rew.fix) (σ := Rew.id)
    (σ' := Rew.free) (t := Rew.bShift t) (u := Rew.bShift u) (x := Rew.shift u) (by simp)
    (fun i ↦ by cases i using Fin.lastCases <;> simp) (by simp) (by simp) (by simp) φ

lemma replaceTerm_subst {φ : Semiformula L ξ 1} {t : Semiterm L ξ 0} (hφ : φ.Pure S)
    (ht : t.Foreign S) (s u : Semiterm L ξ 0) :
    (φ/[s]).replaceTerm t u =
      (φ.replaceTerm (Rew.bShift t) (Rew.bShift u))/[s.replaceTerm t u] := by
  have hf : ∀ x, (&x : Semiterm L ξ 0).replaceTerm t u = &x := fun x ↦ by
    have : &x ≠ t := by rintro rfl; simp at ht;
    simp [Semiterm.replaceTerm_fvar, this]
  have ht' : ∀ w, w.bv = ∅ → Rew.subst ![s] w = t → w = Rew.bShift t := by
    intro w hw e;
    obtain ⟨w, rfl, -⟩ := Semiterm.exists_bShift_of_bv_eq_empty hw;
    simp_all
  exact hφ.replaceTerm_rew (ω := Rew.subst ![s]) (ω' := Rew.subst ![s.replaceTerm t u])
    (fun i ↦ by simp) (by simpa using hf) (by simp) (by simp) ht'
    (by simpa using ht) ht

end replaceTerm

section abstractTerm

variable [L.DecidableEq]

def abstractTerm (t : SyntacticTerm L) (χ : Proposition L) : Semiproposition L 1 :=
  (Rew.bShift ▹ χ).replaceTerm (Rew.bShift t) #0

variable {χ : Proposition L} {s t : SyntacticTerm L}

@[simp] lemma abstractTerm_subst (u : SyntacticTerm L) :
    (χ.abstractTerm t)/[u] = χ.replaceTerm t u := by
  simpa [abstractTerm] using rew_replaceTerm_rew (ω := Rew.bShift) (ω' := Rew.subst ![u])
    (σ := Rew.subst ![u]) (σ' := Rew.id) (t := t) (u := u) (x := #0) (by simp) (by simp)
    (by simp) (by simp) (by simp) χ

@[simp, grind =] lemma abstractTerm_neg : (∼χ).abstractTerm t = ∼χ.abstractTerm t := by
  simp [abstractTerm]

@[grind →] lemma fvar?_of_fvar?_abstractTerm {x : ℕ} (h : (χ.abstractTerm t).FVar? x) :
    χ.FVar? x := by
  rcases fvar?_replaceTerm h with h | h;
  · simpa using fvar?_rew h
  · simp at h

@[grind .] lemma functionSymbols_abstractTerm_subset :
    (χ.abstractTerm t).functionSymbols ⊆ χ.functionSymbols := by
  simpa [abstractTerm] using
    functionSymbols_replaceTerm_subset (Rew.bShift ▹ χ) (t := Rew.bShift t) (u := #0)

@[simp, grind =] lemma posRels_abstractTerm : (χ.abstractTerm t).posRels = χ.posRels := by
  simp [abstractTerm]

@[simp, grind =] lemma negRels_abstractTerm : (χ.abstractTerm t).negRels = χ.negRels := by
  simp [abstractTerm]

lemma occurs_abstractTerm (h : (χ.abstractTerm t).Occurs (Rew.bShift s)) :
    χ.Occurs s ∧ ¬s.Occurs t := by
  obtain ⟨h₁, h₂⟩ := Occurs.of_replaceTerm h
    (fun h ↦ lt_irrefl _ (Rew.bShift_positive s 0 (Semiterm.occurs_bvar_iff_mem_bv.mp h)))
    (by simp [(Rew.bShift_ne_zero s).symm])
  exact ⟨(occurs_rew_iff (ω' := Rew.subst ![&0]) (by simp) (by simp) (by simp)).mp h₁,
    by simpa using h₂⟩

lemma termSize_abstractTerm_lt (ht : 0 < t.termSize) (h : χ.Occurs t) :
    (χ.abstractTerm t).termSize < χ.termSize := by
  have h₁ : (Rew.bShift ▹ χ).Occurs (Rew.bShift t) :=
    (occurs_rew_iff (ω' := Rew.subst ![&0]) (by simp) (by simp) (by simp)).mpr h
  have h₂ := termSize_replaceTerm_lt (u := (#0 : SyntacticSemiterm L 1)) (by simpa using ht) h₁;
  rwa [termSize_rew (by simp) (by simp)] at h₂

lemma Pure.abstractTerm (hχ : χ.Pure S)
    (h : ∀ s, χ.Occurs s → s.Foreign S → s ≠ t → ¬s.Occurs t) :
    (χ.abstractTerm t).Pure S := by
  have hχ' : (Rew.bShift ▹ χ).Pure S := hχ.rew (by simp) (by simp);
  apply hχ'.replaceTerm (by simp);
  intro w hw hf hne;
  obtain ⟨w, rfl⟩ := hχ'.exists_bShift_of_occurs hw hf;
  have := (occurs_rew_iff (ω' := Rew.subst ![&0]) (by simp) (by simp) (by simp)).mp hw;
  simpa using h w this (by simpa using hf) (by rintro rfl; exact hne rfl)

omit [L.DecidableEq] in
lemma Pure.abstract {x : ℕ} (hχ : χ.Pure S)
    (h : ∀ s, χ.Occurs s → s.Foreign S → ¬s.FVar? x) : (χ.abstract x).Pure S := by
  apply hχ.rew_of (fun i ↦ i.elim0) (fun y ↦ by by_cases e : y = x <;> simp [e]);
  intro s hs hf y hy;
  have : y ≠ x := by rintro rfl; exact h s hs hf (Semiterm.occurs_fvar_iff_fvar?.mp hy);
  simp [this]

end abstractTerm

end Semiformula

end FFL.FirstOrder

end
