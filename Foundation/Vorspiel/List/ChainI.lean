module

public import Mathlib.Data.Fintype.List
public import Foundation.Vorspiel.List.Basic

/-!
# `List.ChainI`

`List.ChainI R x y l` says that `l` enumerates an `R`-chain from `x` to `y`, endpoints
included.
-/

@[expose]
public section

namespace List

/--
```
  ChainI R x y [a, b, c, d] ↔ x = a ∧ R a b ∧ R b c ∧ R c d ∧ d = y
```
-/
inductive ChainI {α : Type*} (R : α → α → Prop) : α → α → List α → Prop
  | singleton (a : α) : ChainI R a a [a]
  | cons {a b c : α} {l : List α} : R a b → ChainI R b c l → ChainI R a c (a :: l)

namespace ChainI

variable {α : Type*} {R : α → α → Prop}

@[simp] lemma not_nil (a b) : ¬ChainI R a b [] := nofun

@[simp] lemma singletob_iff (a b x) : ChainI R a b [x] ↔ a = x ∧ x = b := by
  constructor
  · rintro ⟨⟩ <;> simp_all
  · rintro ⟨rfl, rfl⟩
    exact .singleton a

attribute [simp] ChainI.singleton

lemma cons_iff {a b c : α} {l : List α} :
    ChainI R a b (c :: l) ↔ a = c ∧ ChainI R c b (c :: l) := by
  constructor
  · rintro (_ | ⟨hR, h⟩)
    · simp
    · exact ⟨rfl, h.cons hR⟩
  · rintro ⟨rfl, h⟩
    exact h

lemma cons_cons_iff {a b c d : α} {l : List α} :
    ChainI R a b (c :: d :: l) ↔ a = c ∧ R c d ∧ ChainI R d b (d :: l) := by
  constructor
  · rintro (_ | ⟨hR, hC⟩)
    obtain ⟨rfl, hC⟩ := cons_iff.mp hC
    exact ⟨rfl, hR, hC⟩
  · rintro ⟨rfl, hR, hC⟩
    exact hC.cons hR

lemma not_mem_of_rel (IR : Std.Irrefl R) (TR : IsTrans α R) {a b x : α} {l : List α} :
    ChainI R a b l → R x a → x ∉ l := by
  match l with
  | [] => simp
  | a' :: l =>
    rintro (_ | ⟨Raa', h⟩) Rxa
    · simpa using ne_of_irrefl Rxa
    · have : x ∉ l := not_mem_of_rel IR TR h (TR.trans _ _ _ Rxa Raa')
      simp_all [ne_of_irrefl Rxa]

lemma nodup (IR : Std.Irrefl R) (TR : IsTrans α R) {a b l} : ChainI R a b l → l.Nodup
  | .singleton _ => by simp
  | .cons Raa' h => nodup_cons.mpr ⟨not_mem_of_rel IR TR h Raa', nodup IR TR h⟩

lemma finite_of_irreflexive_of_transitive [Finite α] (IR : Std.Irrefl R) (TR : IsTrans α R)
    (a b : α) :
    Finite {l : List α // l.ChainI R a b} :=
  Finite.of_injective (β := {l : List α // l.Nodup}) (fun l ↦ ⟨l, l.prop.nodup IR TR⟩)
    fun ⟨_, _⟩ ⟨_, _⟩ ↦ by simp

lemma cons_eq {a b a' : α} {l} : ChainI R a b (a' :: l) → a = a' := by
  rintro ⟨⟩ <;> rfl

lemma eq_of {a₁ b₁ a₂ b₂ : α} {l} (h₁ : ChainI R a₁ b₁ l) (h₂ : ChainI R a₂ b₂ l) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  match l with
  | [] => simp_all
  | [i] => simp_all
  | j :: i :: l =>
    rcases h₁ with _ | ⟨_, h₁⟩
    rcases h₂ with _ | ⟨_, h₂⟩
    exact ⟨rfl, (eq_of h₁ h₂).2⟩

lemma prec_exists_of_ne {a b : α} {l} (h : ChainI R a b l) :
    a ≠ b → ∃ l' c, R a c ∧ l = a :: c :: l' ∧ ChainI R c b (c :: l') := by
  intro _
  match l with
  | [] => simp at h
  | [b'] => simp_all
  | b' :: c :: l' =>
    rcases h with _ | ⟨hR, h⟩
    rcases cons_eq h
    exact ⟨l', _, hR, rfl, h⟩

lemma tail_exists {a b : α} {l : List α} (h : ChainI R a b l) : ∃ l', l = a :: l' := by
  match l with
  | [] => simp at h
  | b' :: l' => exact ⟨l', by rw [cons_eq h]⟩

lemma append_singleton_append_iff {a b c : α} {l₁ l₂ : List α} :
    ChainI R a b (l₁ ++ c :: l₂) ↔ ChainI R a c (l₁ ++ [c]) ∧ ChainI R c b (c :: l₂) := by
  match l₁ with
  | [] => simp [cons_iff (a := a)]
  | [x] => simp [cons_cons_iff, and_assoc]
  | x :: y :: l₁ =>
    have ih := append_singleton_append_iff (l₁ := y :: l₁) (l₂ := l₂) (c := c)
      (a := y) (b := b)
    simp_all [cons_cons_iff, and_assoc]

lemma rel_of_infix {a b : α} {l : List α} (hC : ChainI R a b l) (x y) (h : [x, y] <:+: l) :
    R x y := by
  rcases h with ⟨l₁, l₂, rfl⟩
  have : ChainI R x b (x :: y :: l₂) := by
    simp only [append_assoc, cons_append, nil_append,
      append_singleton_append_iff (l₂ := y :: l₂)] at hC
    exact hC.2
  exact (cons_cons_iff.mp this).2.1

lemma prefix_suffix {a b : α} {l : List α} : ChainI R a b l → [a] <+: l ∧ [b] <:+ l := by
  match l with
  | [] => simp
  | [x] =>
    rintro (_ | ⟨_, ⟨⟩⟩)
    simp
  | x :: y :: l₁ =>
    rintro (_ | ⟨_, h⟩)
    simpa using h.prefix_suffix.2.trans (suffix_cons _ _)

end ChainI

end List

end
