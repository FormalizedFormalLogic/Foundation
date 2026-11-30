module

public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Cases
public import Mathlib.Tactic.TautoSet


@[expose]
public section

lemma eq_finZeroElim {α : Sort*} (x : Fin 0 → α) : x = finZeroElim :=
  funext (by rintro ⟨_, _⟩; contradiction)


@[simp, grind .]
lemma Nat.sub_one_lt' {n : ℕ} [NeZero n] : n - 1 < n := sub_one_lt <| NeZero.ne n


namespace Fin

variable {n : ℕ} {i : Fin n}

lemma isEmpty_embedding_lt {m : ℕ} (hn : n > m) : IsEmpty (Fin n ↪ Fin m) :=
  Function.Embedding.isEmpty_of_card_lt <| by simpa

@[simp, grind .]
lemma lt_last : n < Fin.last (n + 1) := by simp

@[grind <=]
lemma lt_sub_one_of_pos {a : Fin n} (hn : 0 < n) : a ≤ ⟨n - 1, by omega⟩ :=
  Nat.le_sub_one_of_lt a.is_lt


section last'

variable [NeZero n]

/-- The last element of `Fin n` when `n` is `NeZero`. -/
def last' : Fin n := ⟨n - 1, Nat.sub_one_lt'⟩

@[simp, grind .]
lemma lt_last' : i ≤ Fin.last' := Nat.le_sub_one_of_lt i.is_lt

end last'


section

lemma pos_of_coe_ne_zero {i : Fin (n + 1)} (h : (i : ℕ) ≠ 0) : 0 < i := Nat.pos_of_ne_zero h

@[simp] lemma one_pos'' : (0 : Fin (n + 2)) < 1 := pos_of_coe_ne_zero (Nat.succ_ne_zero 0)

@[simp] lemma two_pos : (0 : Fin (n + 3)) < 2 := pos_of_coe_ne_zero (Nat.succ_ne_zero 1)

@[simp] lemma three_pos : (0 : Fin (n + 4)) < 3 := pos_of_coe_ne_zero (Nat.succ_ne_zero 2)

@[simp] lemma four_pos : (0 : Fin (n + 5)) < 4 := pos_of_coe_ne_zero (Nat.succ_ne_zero 3)

@[simp] lemma five_pos : (0 : Fin (n + 6)) < 5 := pos_of_coe_ne_zero (Nat.succ_ne_zero 4)

end


lemma funext_two {k : ℕ} {α : Type*} {f g : Fin (k + 2) → α}
    (h0 : f 0 = g 0) (h1 : f (Fin.succ 0) = g (Fin.succ 0))
    (hs : ∀ i : Fin k, f i.succ.succ = g i.succ.succ) : f = g :=
  funext <| Fin.cases h0 <| Fin.cases h1 hs

@[inline] def addCast (m : ℕ) : Fin n → Fin (m + n) := castLE <| Nat.le_add_left n m

@[simp] lemma addCast_val {m : ℕ} (i : Fin n) : (i.addCast m : ℕ) = i := rfl


namespace Fin1

variable {n : Fin 1}

-- `n` is intentionally kept as a global simp lemma (every `Fin 1` element is `0`);
-- scoping it would break implicit uses elsewhere.
set_option warning.simp.varHead false in
@[simp] lemma eq_one : n = 0 := Subsingleton.elim _ _
@[simp] lemma not_lt_zero : ¬0 < n := by simp [eq_one]

end Fin1


end Fin

end
