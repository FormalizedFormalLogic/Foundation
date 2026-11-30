module
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.List.GetD
public import Foundation.Vorspiel.Matrix

@[expose]
public section

/-- Compatibility shim: mathlib v4.31 removed the named `Finset.toSet` that used to back the
`Finset → Set` coercion (the coercion is now an inline lambda). Re-introduce the name as a
reducible alias for the coercion so existing `.toSet` call-sites keep elaborating and the
`Finset.coe_*` simp lemmas continue to fire through it. -/
@[reducible] def _root_.Finset.toSet {α : Type*} (s : Finset α) : Set α := (s : Set α)

namespace List

variable {α β : Type*} {l : List α}

lemma getI_map_range [Inhabited α] (f : ℕ → α) {i n : ℕ} (h : i < n) :
    ((List.range n).map f).getI i = f i := by
  simpa [h] using List.getI_eq_getElem ((List.range n).map f) (n := i) (by simpa using h)

def subsetSet (l : List α) (s : Set α) [DecidablePred (· ∈ s)] : Bool :=
  l.foldr (fun a ih => decide (a ∈ s) && ih) true

def upper : List ℕ → ℕ
  | []      => 0
  | n :: ns => max (n + 1) ns.upper

@[simp] lemma upper_nil : upper [] = 0 := rfl

@[simp] lemma upper_cons (n : ℕ) (ns : List ℕ) : upper (n :: ns) = max (n + 1) ns.upper := rfl

lemma lt_upper (l : List ℕ) {n} (h : n ∈ l) : n < l.upper := by
  induction l with
  | nil => simp at h
  | cons m ns ih =>
    suffices n < m + 1 ∨ n < ns.upper by simpa
    rcases show n = m ∨ n ∈ ns by simpa using h with (rfl | h)
    · exact Or.inl (Nat.lt_succ_self _)
    · exact Or.inr (ih h)

section finset

variable [DecidableEq α] [DecidableEq β]

lemma toFinset_map {f : α → β} (l : List α) : (l.map f).toFinset = Finset.image f l.toFinset := by
  induction l <;> simp [*]

lemma toFinset_mono {l l' : List α} (h : l ⊆ l') : l.toFinset ⊆ l'.toFinset :=
  fun _ ha ↦ mem_toFinset.mpr <| h <| mem_toFinset.mp ha

end finset

section sup

variable [SemilatticeSup α] [OrderBot α]

def sup : List α → α
  |      [] => ⊥
  | a :: as => a ⊔ as.sup

@[simp] lemma sup_nil : ([] : List α).sup = ⊥ := rfl

@[simp] lemma sup_cons (a : α) (as : List α) : (a :: as).sup = a ⊔ as.sup := rfl

lemma le_sup {a : α} {l : List α} : a ∈ l → a ≤ l.sup := by
  induction l with
  | nil => simp
  | cons c l ih =>
    intro h
    rcases show a = c ∨ a ∈ l by simpa using h with (rfl | h)
    · simp
    · exact le_sup_of_le_right (ih h)

lemma sup_ofFn {n : ℕ} (f : Fin n → α) : (ofFn f).sup = Finset.sup Finset.univ f := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : (Finset.univ : Finset (Fin (n + 1))) =
        insert 0 ((Finset.univ : Finset (Fin n)).image Fin.succ) := by
      ext i; simp
    have h₂ : Finset.sup Finset.univ (fun i ↦ f (Fin.succ i)) = Finset.sup {0}ᶜ f := by
      simpa [Function.comp] using!
        Eq.symm <| Finset.sup_image (Finset.univ : Finset (Fin n)) Fin.succ f
    calc
      (ofFn f).sup = (f 0 ⊔ Finset.univ.sup fun i : Fin _ ↦ f i.succ) := by simp [ih]
      _            = f 0 ⊔ Finset.sup {0}ᶜ f                          := by rw [h₂]
      _            = Finset.univ.sup f                                := by
        rw [h₁, Finset.sup_insert]; simp

end sup

lemma ofFn_get_eq_map_cast {n : ℕ} (g : α → β) (as : List α) {h : n = as.length} :
    ofFn (fun i => g (as.get (i.cast h)) : Fin n → β) = as.map g := by
  ext i b; simp
  by_cases hi : i < n
  · simp [hi, List.getElem?_eq_getElem (h ▸ hi)]
  · simp [hi, List.getElem?_eq_none (le_of_not_gt <| h ▸ hi)]

variable {m : Type _ → Type _} {α : Type _} {β : Type _} [Monad m]

section remove

def remove [DecidableEq α] (a : α) : List α → List α := List.filter (· ≠ a)

variable [DecidableEq α]

@[simp]
lemma remove_nil (a : α) : [].remove a = [] := by simp [List.remove]

@[simp]
lemma eq_remove_cons {ψ : α} {l : List α} : (ψ :: l).remove ψ = l.remove ψ := by
  induction l <;> simp_all [List.remove]

@[simp]
lemma remove_singleton_of_ne {φ ψ : α} (h : φ ≠ ψ) : [φ].remove ψ = [φ] := by
  simp_all [List.remove]

lemma mem_remove_iff {a b : α} {l : List α} : b ∈ l.remove a ↔ b ∈ l ∧ b ≠ a := by
  simp [List.remove]

lemma mem_of_mem_remove {a b : α} {l : List α} (h : b ∈ l.remove a) : b ∈ l :=
  (mem_remove_iff.mp h).1

@[simp] lemma remove_cons_self (l : List α) (a) :
  (a :: l).remove a = l.remove a := by simp [remove]

lemma remove_cons_of_ne (l : List α) {a b} (ne : a ≠ b) :
    (a :: l).remove b = a :: l.remove b := by simp_all [remove]

@[simp] lemma remove_subset (a) (l : List α) : l.remove a ⊆ l := fun _ ↦ mem_of_mem_remove

@[simp] lemma subset_cons_remove (a) (l : List α) : l ⊆ a :: l.remove a := by
  intro b
  simp only [mem_cons, mem_remove_iff]
  tauto

lemma remove_subset_remove (a) {l₁ l₂ : List α} (h : l₁ ⊆ l₂) :
    l₁.remove a ⊆ l₂.remove a := fun _ hb ↦
  mem_remove_iff.mpr ⟨h (mem_remove_iff.mp hb).1, (mem_remove_iff.mp hb).2⟩

lemma remove_cons_subset_cons_remove (a b) (l : List α) :
    (a :: l).remove b ⊆ a :: l.remove b := by
  intro x
  simp only [mem_remove_iff, mem_cons]
  tauto

lemma remove_map_subset_map_remove [DecidableEq β] (f : α → β) (l : List α) (a) :
    (l.map f).remove (f a) ⊆ (l.remove a).map f := by
  intro x
  simp only [mem_remove_iff, mem_map]
  grind

end remove

@[elab_as_elim]
lemma induction_with_singleton
    {F : Type*} {motive : List F → Prop}
    (hnil : motive [])
    (hsingle : ∀ a, motive [a])
    (hcons : ∀ a as, as ≠ [] → motive as → motive (a :: as)) : ∀ as, motive as
  |           [] => hnil
  |          [a] => hsingle a
  | a :: b :: as =>
    hcons a (b :: as) (cons_ne_nil b as) (induction_with_singleton hnil hsingle hcons (b :: as))

@[elab_as_elim]
def induction_with_singleton'
    {motive : List α → Sort*}
    (hnil : motive [])
    (hsingle : ∀ a, motive [a])
    (hcons : ∀ a b as, motive (b :: as) → motive (a :: b :: as)) : ∀ as, motive as
  |           [] => hnil
  |          [a] => hsingle a
  | a :: b :: as => hcons a b as (induction_with_singleton' hnil hsingle hcons (b :: as))

instance Nodup.finite [Finite α] : Finite {l : List α // l.Nodup} := by
  have : Fintype α := Fintype.ofFinite α
  let N := Fintype.card α + 1
  have : Fintype ((i : Fin N) × Vector α i) := Sigma.instFintype
  let f : {l : List α // l.Nodup} → ((i : Fin N) × Vector α i) := fun l ↦
    ⟨⟨l.val.length, Nat.lt_add_one_of_le <| l.prop.length_le_card⟩, l, by simp⟩
  exact Finite.of_injective f fun ⟨l₁, _⟩ ⟨l₂, _⟩ H ↦ by
    simpa [f] using congrArg (fun p ↦ p.2.val) H

section suffix

lemma exists_of_not_suffix (l₁ l₂ : List α) :
    ¬l₁ <:+ l₂ → ∃ l a, a :: l <:+ l₁ ∧ l <:+ l₂ ∧ ¬a :: l <:+ l₂ :=
  match l₁ with
  |      [] => by simp
  | a :: l₁ => by
    intro h
    by_cases h₁₂ : l₁ <:+ l₂
    · exact ⟨l₁, a, by simp_all⟩
    · rcases exists_of_not_suffix l₁ l₂ h₁₂ with ⟨l, b, hb, hll₂, nh⟩
      exact ⟨l, b, hb.trans (suffix_cons _ _), hll₂, nh⟩

lemma IsSuffix.eq_or_cons_suffix {l₁ l₂ : List α} : l₁ <:+ l₂ → l₁ = l₂ ∨ ∃ a, a :: l₁ <:+ l₂ := by
  rintro ⟨l, rfl⟩
  rcases eq_nil_or_concat' l with (rfl | ⟨l, a, rfl⟩)
  · simp
  · exact Or.inr ⟨a, l, by simp⟩

lemma suffix_trichotomy {l₁ l₂ : List α} (h₁₂ : ¬l₁ <:+ l₂) (h₂₁ : ¬l₂ <:+ l₁) :
    ∃ l a b, a ≠ b ∧ a :: l <:+ l₁ ∧ b :: l <:+ l₂ := by
  rcases exists_of_not_suffix _ _ h₁₂ with ⟨l, a, ha, hkl, _⟩
  obtain ⟨b, hb⟩ : ∃ b, b :: l <:+ l₂ := by
    rcases hkl.eq_or_cons_suffix with (rfl | h)
    · exact absurd ((suffix_cons _ _).trans ha) h₂₁
    · exact h
  exact ⟨l, a, b, by rintro rfl; contradiction, ha, hb⟩

end suffix

namespace Vector

variable {α : Type*}

lemma get_one {n} (v : Vector α (n + 2)) : v.get 1 = v.tail.head := by
  have : v.tail.get ⟨0, by omega⟩ = v.get 1 := Vector.get_tail_succ v 0
  simp [← this]

lemma ofFn_vecCons {n : ℕ} (a : α) (v : Fin n → α) :
    ofFn (a :> v) = a ::ᵥ ofFn v := by
  ext i; cases i using Fin.cases <;> simp

lemma cons_get {k : ℕ} (a : α) (v : List.Vector α k) : (a ::ᵥ v).get = a :> v.get := by
  ext i; cases i using Fin.cases <;> simp

end Vector

/-- getElem version of `List.nodup_iff_getElem?_ne_getElem?` -/
lemma nodup_iff_get_ne_get : l.Nodup ↔ ∀ i j : Fin l.length, i < j → l[i] ≠ l[j] := by
  apply nodup_iff_getElem?_ne_getElem?.trans
  constructor
  · intro h i j hij
    simpa using h i j hij j.2
  · intro h i j hij hj
    simpa [getElem?_eq_getElem (hij.trans hj), getElem?_eq_getElem hj] using
      h ⟨i, hij.trans hj⟩ ⟨j, hj⟩ hij

lemma Nodup.infinite_of_infinite : Infinite {l : List α // l.Nodup} → Infinite α := by
  contrapose!
  intro _
  exact Nodup.finite

lemma single_suffix_uniq {a b : α} {l : List α} (ha : [a] <:+ l) (hb : [b] <:+ l) : a = b := by
  rcases ha with ⟨la, rfl⟩
  rcases hb with ⟨lb, e⟩
  exact (concat_inj.mp <| by simpa using e).2.symm

end List

end
