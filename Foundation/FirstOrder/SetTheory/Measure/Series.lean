module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Basic
public import Foundation.FirstOrder.SetTheory.Club.Basic
public import Foundation.FirstOrder.SetTheory.Real.Basic

/-!
# Real Series, Indexed Subsums, and Exact Ordinal Recursion

This file develops real-valued series machinery and set-theoretic recursion helpers for the theory
of measurable and real-valued measurable cardinals in `ZF` and `ZFC`:
- `RealSet V` bridge lemmas for `realLE`, `realLT`, `realAdd`, `realMul`, and `realInv`;
- internal partial-sum sequences (`IsRealPartialSumSequence`, `exists_realPartialSumSequence`) and
  nonnegative series sums (`HasNonnegativeRealSum`, `exists_nonnegativeRealSum_of_bounded`,
  comparison, two-term sums, sparse sums, and positive scaling);
- supremum-of-finite-subsums indexed sums (`IsFiniteIndexedRealSubsum`, `finiteRealSubsums`,
  `HasIndexedRealSum`);
- strictly positive summable error budgets (`HasChoice.exists_positive_summable_budget`);
- choice-free countability of disjoint nonempty subsets of a countable set
  (`countable_index_of_disjoint_nonempty`);
- exact set-bounded ordinal recursion exposing the actual restricted graph `F ↾ i`
  (`exists_exact_bounded_ordinal_recursion`).

## References
- [Jec03], Chapter 10 (Measurable Cardinals).
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Real arithmetic bridges -/

lemma realLE_refl {x : V} (hx : x ∈ (reals : V)) : realLE x x :=
  le_refl (⟨x, hx⟩ : RealSet V)

lemma realLE_antisymm {x y : V} (h₁ : realLE x y) (h₂ : realLE y x) : x = y :=
  congrArg RealSet.val (le_antisymm (a := (⟨x, h₁.1⟩ : RealSet V)) (b := ⟨y, h₁.2.1⟩) h₁ h₂)

lemma realLE_trans {x y z : V} (h₁ : realLE x y) (h₂ : realLE y z) : realLE x z :=
  le_trans (a := (⟨x, h₁.1⟩ : RealSet V)) (b := ⟨y, h₁.2.1⟩) (c := ⟨z, h₂.2.1⟩) h₁ h₂

lemma realLE_of_realLT {x y : V} (h : realLT x y) : realLE x y :=
  le_of_lt (a := (⟨x, h.1⟩ : RealSet V)) (b := ⟨y, h.2.1⟩) h

lemma realLT_of_realLE_of_ne {x y : V} (h : realLE x y) (hne : x ≠ y) : realLT x y :=
  lt_of_le_of_ne (a := (⟨x, h.1⟩ : RealSet V)) (b := ⟨y, h.2.1⟩) h fun he ↦
    hne (congrArg RealSet.val he)

lemma realLT_of_realLE_of_realLT {x y z : V} (h₁ : realLE x y) (h₂ : realLT y z) : realLT x z :=
  lt_of_le_of_lt (a := (⟨x, h₁.1⟩ : RealSet V)) (b := ⟨y, h₁.2.1⟩) (c := ⟨z, h₂.2.1⟩) h₁ h₂

lemma realLT_of_realLT_of_realLE {x y z : V} (h₁ : realLT x y) (h₂ : realLE y z) : realLT x z :=
  lt_of_lt_of_le (a := (⟨x, h₁.1⟩ : RealSet V)) (b := ⟨y, h₁.2.1⟩) (c := ⟨z, h₂.2.1⟩) h₁ h₂

lemma realLT_trans {x y z : V} (h₁ : realLT x y) (h₂ : realLT y z) : realLT x z :=
  lt_trans (a := (⟨x, h₁.1⟩ : RealSet V)) (b := ⟨y, h₁.2.1⟩) (c := ⟨z, h₂.2.1⟩) h₁ h₂

lemma realLT_irrefl {x : V} (h : realLT x x) : False :=
  lt_irrefl (⟨x, h.1⟩ : RealSet V) h

lemma realLT_trichotomy {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realLT x y ∨ x = y ∨ realLT y x := by
  rcases lt_trichotomy (⟨x, hx⟩ : RealSet V) ⟨y, hy⟩ with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (congrArg RealSet.val h))
  · exact Or.inr (Or.inr h)

lemma subset_rationals_of_mem_reals {x : V} (hx : x ∈ (reals : V)) : x ⊆ rationals :=
  (mem_reals_iff.mp hx).1

lemma realZero_le_realOne : realLE (realZero : V) (realOne : V) :=
  zero_le_one (α := RealSet V)

lemma realZero_lt_realOne : realLT (realZero : V) (realOne : V) :=
  zero_lt_one (α := RealSet V)

lemma realOne_ne_realZero : (realOne : V) ≠ realZero := fun he ↦
  realLT_irrefl (he ▸ realZero_lt_realOne)

lemma realAdd_zero_left {x : V} (hx : x ∈ (reals : V)) : realAdd realZero x = x :=
  congrArg RealSet.val (zero_add (⟨x, hx⟩ : RealSet V))

lemma realAdd_zero_right {x : V} (hx : x ∈ (reals : V)) : realAdd x realZero = x :=
  congrArg RealSet.val (add_zero (⟨x, hx⟩ : RealSet V))

lemma realAdd_comm {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realAdd x y = realAdd y x :=
  congrArg RealSet.val (add_comm (⟨x, hx⟩ : RealSet V) ⟨y, hy⟩)

lemma realAdd_assoc {x y z : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hz : z ∈ (reals : V)) : realAdd (realAdd x y) z = realAdd x (realAdd y z) :=
  congrArg RealSet.val (add_assoc (⟨x, hx⟩ : RealSet V) ⟨y, hy⟩ ⟨z, hz⟩)

lemma realAdd_left_neg {x : V} (hx : x ∈ (reals : V)) : realAdd (realNeg x) x = realZero :=
  congrArg RealSet.val (neg_add_cancel (⟨x, hx⟩ : RealSet V))

lemma realAdd_right_neg {x : V} (hx : x ∈ (reals : V)) : realAdd x (realNeg x) = realZero :=
  congrArg RealSet.val (add_neg_cancel (⟨x, hx⟩ : RealSet V))

lemma realAdd_left_cancel {x y z : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hz : z ∈ (reals : V)) (h : realAdd z x = realAdd z y) : x = y :=
  congrArg RealSet.val (add_left_cancel (a := (⟨z, hz⟩ : RealSet V))
    (b := ⟨x, hx⟩) (c := ⟨y, hy⟩) (RealSet.ext h))

lemma realLE_add_left {x y z : V} (hz : z ∈ (reals : V)) (h : realLE x y) :
    realLE (realAdd z x) (realAdd z y) :=
  show (⟨z, hz⟩ : RealSet V) + ⟨x, h.1⟩ ≤ ⟨z, hz⟩ + ⟨y, h.2.1⟩ from
    RealSet.add_le_add_left_real (x := ⟨x, h.1⟩) (y := ⟨y, h.2.1⟩) h ⟨z, hz⟩

lemma realLE_add_right {x y z : V} (h : realLE x y) (hz : z ∈ (reals : V)) :
    realLE (realAdd x z) (realAdd y z) :=
  show (⟨x, h.1⟩ : RealSet V) + ⟨z, hz⟩ ≤ ⟨y, h.2.1⟩ + ⟨z, hz⟩ from by
    simpa only [add_comm] using
      RealSet.add_le_add_left_real (x := ⟨x, h.1⟩) (y := ⟨y, h.2.1⟩) h ⟨z, hz⟩

lemma realLT_add_left {x y z : V} (hz : z ∈ (reals : V)) (h : realLT x y) :
    realLT (realAdd z x) (realAdd z y) :=
  show (⟨z, hz⟩ : RealSet V) + ⟨x, h.1⟩ < ⟨z, hz⟩ + ⟨y, h.2.1⟩ from
    add_lt_add_right (b := (⟨x, h.1⟩ : RealSet V)) (c := ⟨y, h.2.1⟩) h ⟨z, hz⟩

lemma realLT_add_right {x y z : V} (h : realLT x y) (hz : z ∈ (reals : V)) :
    realLT (realAdd x z) (realAdd y z) :=
  show (⟨x, h.1⟩ : RealSet V) + ⟨z, hz⟩ < ⟨y, h.2.1⟩ + ⟨z, hz⟩ from
    add_lt_add_left (b := (⟨x, h.1⟩ : RealSet V)) (c := ⟨y, h.2.1⟩) h ⟨z, hz⟩

lemma realZero_le_realAdd {x y : V} (hx : realLE realZero x) (hy : realLE realZero y) :
    realLE realZero (realAdd x y) :=
  add_nonneg (a := (⟨x, hx.2.1⟩ : RealSet V)) (b := ⟨y, hy.2.1⟩) hx hy

lemma realLT_iff_realZero_LT_add_neg {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realLT x y ↔ realLT realZero (realAdd y (realNeg x)) := by
  have h : ((⟨x, hx⟩ : RealSet V) < ⟨y, hy⟩) ↔ (0 : RealSet V) < ⟨y, hy⟩ + -⟨x, hx⟩ := by
    rw [← sub_eq_add_neg, sub_pos]
  exact h

lemma realMul_zero_left {x : V} (hx : x ∈ (reals : V)) : realMul realZero x = realZero :=
  congrArg RealSet.val (zero_mul (⟨x, hx⟩ : RealSet V))

lemma realMul_zero_right {x : V} (hx : x ∈ (reals : V)) : realMul x realZero = realZero :=
  congrArg RealSet.val (mul_zero (⟨x, hx⟩ : RealSet V))

lemma realMul_one_left {x : V} (hx : x ∈ (reals : V)) : realMul realOne x = x :=
  congrArg RealSet.val (one_mul (⟨x, hx⟩ : RealSet V))

lemma realMul_assoc {x y z : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hz : z ∈ (reals : V)) : realMul (realMul x y) z = realMul x (realMul y z) :=
  congrArg RealSet.val (mul_assoc (⟨x, hx⟩ : RealSet V) ⟨y, hy⟩ ⟨z, hz⟩)

lemma realMul_distrib_right {x y z : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hz : z ∈ (reals : V)) : realMul x (realAdd y z) = realAdd (realMul x y) (realMul x z) :=
  congrArg RealSet.val (mul_add (⟨x, hx⟩ : RealSet V) ⟨y, hy⟩ ⟨z, hz⟩)

lemma realMul_inv_left {x : V} (hx : x ∈ (reals : V)) (hne : x ≠ realZero) :
    realMul (realInv x) x = realOne :=
  congrArg RealSet.val (inv_mul_cancel₀ (a := (⟨x, hx⟩ : RealSet V)) fun he ↦
    hne (congrArg RealSet.val he))

lemma realMul_inv_right {x : V} (hx : x ∈ (reals : V)) (hne : x ≠ realZero) :
    realMul x (realInv x) = realOne :=
  congrArg RealSet.val (mul_inv_cancel₀ (a := (⟨x, hx⟩ : RealSet V)) fun he ↦
    hne (congrArg RealSet.val he))

lemma realInv_pos {r : V} (hr : realLT realZero r) : realLT realZero (realInv r) :=
  show (0 : RealSet V) < (⟨r, hr.2.1⟩ : RealSet V)⁻¹ from inv_pos.mpr hr

lemma realLE_mul_left_of_pos {r x y : V} (hr : realLT realZero r) (h : realLE x y) :
    realLE (realMul r x) (realMul r y) :=
  mul_le_mul_of_nonneg_left (a := (⟨r, hr.2.1⟩ : RealSet V))
    (b := ⟨x, h.1⟩) (c := ⟨y, h.2.1⟩) h (le_of_lt hr)

lemma exists_rational_between_reals {x y : V} (h : realLT x y) :
    ∃ q ∈ (rationals : V), realLT x (realOfRational q) ∧ realLT (realOfRational q) y := by
  obtain ⟨q, h₁, h₂⟩ := RealSet.exists_ofRat_between (x := ⟨x, h.1⟩) (y := ⟨y, h.2.1⟩) h
  exact ⟨q.val, q.mem, h₁, h₂⟩

/-! ### Partial sums and nonnegative real series -/

/-- Internal partial sums, with the empty partial sum at index zero. -/
def IsRealPartialSumSequence (a p : V) : Prop :=
  a ∈ (reals : V) ^ (ω : V) ∧ p ∈ (reals : V) ^ (ω : V) ∧
  p ‘ (0 : V) = realZero ∧
  ∀ n ∈ (ω : V), p ‘ (succ n) = realAdd (p ‘ n) (a ‘ n)

instance IsRealPartialSumSequence.definable :
    ℒₛₑₜ-relation[V] IsRealPartialSumSequence := by
  unfold IsRealPartialSumSequence realZero
  zdef

/-- A finite real sum for a nonnegative series, defined as the supremum of all partial sums. -/
def HasNonnegativeRealSum (a s : V) : Prop :=
  (∀ n ∈ (ω : V), realLE realZero (a ‘ n)) ∧
  ∃ p, IsRealPartialSumSequence a p ∧ IsLeastUpperBound (range p) s

instance HasNonnegativeRealSum.definable :
    ℒₛₑₜ-relation[V] HasNonnegativeRealSum := by
  unfold HasNonnegativeRealSum IsLeastUpperBound IsUpperBound realZero
  zdef

theorem IsRealPartialSumSequence.value_unique {a p q : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence a q) :
    ∀ n ∈ (ω : V), p ‘ n = q ‘ n := by
  apply naturalNumber_induction (P := fun n ↦ p ‘ n = q ‘ n) (by zdef)
  · exact hp.2.2.1.trans hq.2.2.1.symm
  · intro n hn ih
    rw [hp.2.2.2 n hn, hq.2.2.2 n hn, ih]

theorem IsRealPartialSumSequence.unique {a p q : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence a q) : p = q := by
  apply function_ext hp.2.1 hq.2.1
  intro n hn y _ hny
  have he := value_eq_of_kpair_mem hp.2.1 hny
  have hy : q ‘ n = y := (hp.value_unique hq n hn).symm.trans he
  obtain ⟨z, _, hz⟩ := exists_of_mem_function hq.2.1 n hn
  have hzy : z = y := (value_eq_of_kpair_mem hq.2.1 hz).symm.trans hy
  exact hzy ▸ hz

theorem HasNonnegativeRealSum.mem_reals {a s : V} (h : HasNonnegativeRealSum a s) :
    s ∈ (reals : V) := h.2.choose_spec.2.1.1

theorem HasNonnegativeRealSum.unique {a s t : V}
    (hs : HasNonnegativeRealSum a s) (ht : HasNonnegativeRealSum a t) : s = t := by
  obtain ⟨p, hp, hps⟩ := hs.2
  obtain ⟨q, hq, hqt⟩ := ht.2
  have he := hp.unique hq
  subst q
  exact realLE_antisymm (hps.2 t hqt.1) (hqt.2 s hps.1)

theorem HasNonnegativeRealSum.nonneg {a s : V} (h : HasNonnegativeRealSum a s) :
    realLE realZero s := by
  obtain ⟨p, hp, hs⟩ := h.2
  have hh := hs.1.2 _ (value_mem_range hp.2.1 zero_mem_ω)
  simpa only [hp.2.2.1] using hh

/-- Partial sums exist internally in `ZF`. -/
theorem exists_realPartialSumSequence {a : V} (ha : a ∈ (reals : V) ^ (ω : V)) :
    ∃ p, IsRealPartialSumSequence a p := by
  let F : V → V := fun z ↦
    ⟨succ (kpair.π₁ z), realAdd (kpair.π₂ z) (a ‘ (kpair.π₁ z))⟩ₖ
  have hF : ℒₛₑₜ-function₁[V] F := by unfold F; zdef
  have hInit : ⟨(0 : V), (realZero : V)⟩ₖ ∈ (ω : V) ×ˢ (reals : V) :=
    kpair_mem_iff.mpr ⟨zero_mem_ω, realZero_mem_reals⟩
  have hClosed : ∀ z ∈ (ω : V) ×ˢ (reals : V), F z ∈ (ω : V) ×ˢ (reals : V) := by
    intro z hz
    obtain ⟨n, hn, x, hx, rfl⟩ := mem_prod_iff.mp hz
    have haR := range_subset_of_mem_function ha _ (value_mem_range ha hn)
    simpa only [F, kpair.π₁_kpair, kpair.π₂_kpair] using
      kpair_mem_iff.mpr ⟨ω_succ_closed hn, realAdd_mem_reals hx haR⟩
  obtain ⟨T, hT, hT0, hTs⟩ := exists_bounded_omega_iteration F hF hInit hClosed
  have hTv (n : V) (hn : n ∈ (ω : V)) : T ‘ n ∈ (ω : V) ×ˢ (reals : V) :=
    range_subset_of_mem_function hT _ (value_mem_range hT hn)
  have hFirst : ∀ n ∈ (ω : V), kpair.π₁ (T ‘ n) = n := by
    apply naturalNumber_induction (P := fun n ↦ kpair.π₁ (T ‘ n) = n) (by zdef)
    · rw [hT0, kpair.π₁_kpair]
    · intro n hn ih
      rw [hTs n hn]
      simp only [F, kpair.π₁_kpair, ih]
  have hSecond (n : V) (hn : n ∈ (ω : V)) : kpair.π₂ (T ‘ n) ∈ (reals : V) := by
    obtain ⟨_, _, x, hx, hEq⟩ := mem_prod_iff.mp (hTv n hn)
    simpa only [hEq, kpair.π₂_kpair] using hx
  have hpDef : ℒₛₑₜ-function₁[V] (fun n ↦ kpair.π₂ (T ‘ n)) := by zdef
  let p := graphOfDefinable (ω : V) (reals : V) (fun n ↦ kpair.π₂ (T ‘ n)) hpDef
  have hp : p ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hpDef hSecond
  have hv (n : V) (hn : n ∈ (ω : V)) : p ‘ n = kpair.π₂ (T ‘ n) :=
    value_graphOfDefinable hpDef hSecond hn
  refine ⟨p, ha, hp, ?_, fun n hn ↦ ?_⟩
  · rw [hv 0 zero_mem_ω, hT0, kpair.π₂_kpair]
  · rw [hv (succ n) (ω_succ_closed hn), hTs n hn, hv n hn]
    simp only [F, kpair.π₂_kpair, hFirst n hn]

/-- Bounded partial sums of a nonnegative real sequence have a unique real sum. -/
theorem exists_nonnegativeRealSum_of_bounded {a p : V}
    (hp : IsRealPartialSumSequence a p)
    (hn : ∀ n ∈ (ω : V), realLE realZero (a ‘ n))
    (hb : IsBoundedAbove (range p)) : ∃ s, HasNonnegativeRealSum a s :=
  ⟨⋃ˢ range p, hn, p, hp, sUnion_isLeastUpperBound (range_subset_of_mem_function hp.2.1)
    ⟨p ‘ (0 : V), value_mem_range hp.2.1 zero_mem_ω⟩ hb⟩

theorem IsRealPartialSumSequence.mono {a b p q : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence b q)
    (hab : ∀ n ∈ (ω : V), realLE (a ‘ n) (b ‘ n)) :
    ∀ n ∈ (ω : V), realLE (p ‘ n) (q ‘ n) := by
  apply naturalNumber_induction (P := fun n ↦ realLE (p ‘ n) (q ‘ n)) (by zdef)
  · rw [hp.2.2.1, hq.2.2.1]
    exact realLE_refl realZero_mem_reals
  · intro n hn ih
    rw [hp.2.2.2 n hn, hq.2.2.2 n hn]
    exact realLE_trans
      (realLE_add_right ih (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)))
      (realLE_add_left (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn))
        (hab n hn))

theorem HasNonnegativeRealSum.mono {a b s t : V}
    (ha : HasNonnegativeRealSum a s) (hb : HasNonnegativeRealSum b t)
    (hab : ∀ n ∈ (ω : V), realLE (a ‘ n) (b ‘ n)) : realLE s t := by
  obtain ⟨p, hp, hs⟩ := ha.2
  obtain ⟨q, hq, ht⟩ := hb.2
  refine hs.2 _ ⟨ht.1.1, fun z hz ↦ ?_⟩
  obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
  have hn := (mem_of_mem_functions hp.2.1 hnz).1
  rw [← value_eq_of_kpair_mem hp.2.1 hnz]
  exact realLE_trans (hp.mono hq hab n hn) (ht.1.2 _ (value_mem_range hq.2.1 hn))

theorem HasNonnegativeRealSum.eq_add_of_two_terms {a s x y : V}
    (h : HasNonnegativeRealSum a s) (h0 : a ‘ (0 : V) = x) (h1 : a ‘ (1 : V) = y)
    (ht : ∀ n ∈ (ω : V), n ≠ 0 → n ≠ 1 → a ‘ n = realZero) :
    s = realAdd x y := by
  have hx : realLE realZero x := h0 ▸ h.1 0 zero_mem_ω
  have hy : realLE realZero y := h1 ▸ h.1 1 one_mem_ω
  obtain ⟨p, hp, hs⟩ := h.2
  have h10 : succ (0 : V) = 1 := by ext z; simp [one_def, zero_def, mem_succ_iff]
  have hp1 : p ‘ (1 : V) = x := by
    simpa [hp.2.2.1, h0, realAdd_zero_left hx.2.1, h10] using hp.2.2.2 0 zero_mem_ω
  have hp2 : p ‘ (succ (1 : V)) = realAdd x y := by
    rw [hp.2.2.2 1 one_mem_ω, hp1, h1]
  have hcases : ∀ n ∈ (ω : V),
      p ‘ n = realZero ∨ p ‘ n = x ∨ p ‘ n = realAdd x y := by
    apply naturalNumber_induction (P := fun n ↦
      p ‘ n = realZero ∨ p ‘ n = x ∨ p ‘ n = realAdd x y) (by unfold realZero; zdef)
    · exact Or.inl hp.2.2.1
    · intro n hn ih
      by_cases hn0 : n = 0
      · subst n
        exact Or.inr (Or.inl (h10.symm ▸ hp1))
      by_cases hn1 : n = 1
      · subst n
        exact Or.inr (Or.inr hp2)
      have hpR := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
      simpa only [hp.2.2.2 n hn, ht n hn hn0 hn1, realAdd_zero_right hpR] using ih
  have hxle : realLE x (realAdd x y) := by
    simpa only [realAdd_zero_right hx.2.1] using realLE_add_left hx.2.1 hy
  have hub : IsUpperBound (range p) (realAdd x y) := by
    refine ⟨realAdd_mem_reals hx.2.1 hy.2.1, fun z hz ↦ ?_⟩
    obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
    have hn := (mem_of_mem_functions hp.2.1 hnz).1
    have hv := value_eq_of_kpair_mem hp.2.1 hnz
    rcases hcases n hn with hh | hh | hh
    · rw [← hv, hh]; exact realZero_le_realAdd hx hy
    · rw [← hv, hh]; exact hxle
    · rw [← hv, hh]; exact realLE_refl (realAdd_mem_reals hx.2.1 hy.2.1)
  apply realLE_antisymm (hs.2 _ hub)
  have hh := hs.1.2 _ (value_mem_range hp.2.1 (ω_succ_closed one_mem_ω))
  simpa only [hp2] using hh

theorem hasNonnegativeRealSum_zero {a : V} (ha : a ∈ (reals : V) ^ (ω : V))
    (hz : ∀ n ∈ (ω : V), a ‘ n = realZero) : HasNonnegativeRealSum a realZero := by
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence ha
  have hv : ∀ n ∈ (ω : V), p ‘ n = realZero := by
    apply naturalNumber_induction (P := fun n ↦ p ‘ n = realZero) (by unfold realZero; zdef)
    · exact hp.2.2.1
    · intro n hn ih
      rw [hp.2.2.2 n hn, hz n hn, realAdd_zero_right
        (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)), ih]
  refine ⟨fun n hn ↦ (hz n hn).symm ▸ realLE_refl realZero_mem_reals, p, hp,
    ⟨realZero_mem_reals, fun z hzR ↦ ?_⟩, fun u hu ↦ ?_⟩
  · obtain ⟨n, hnz⟩ := mem_range_iff.mp hzR
    have hn := (mem_of_mem_functions hp.2.1 hnz).1
    rw [← value_eq_of_kpair_mem hp.2.1 hnz, hv n hn]
    exact realLE_refl realZero_mem_reals
  · have hh := hu.2 _ (value_mem_range hp.2.1 zero_mem_ω)
    simpa only [hp.2.2.1] using hh

theorem HasNonnegativeRealSum.eq_zero_of_terms_zero {a s : V}
    (h : HasNonnegativeRealSum a s) (hz : ∀ n ∈ (ω : V), a ‘ n = realZero) :
    s = realZero :=
  h.unique (hasNonnegativeRealSum_zero h.2.choose_spec.1.1 hz)

theorem hasNonnegativeRealSum_single_one {a k : V}
    (ha : a ∈ (reals : V) ^ (ω : V)) (hk : k ∈ (ω : V))
    (hak : a ‘ k = realOne)
    (hz : ∀ n ∈ (ω : V), n ≠ k → a ‘ n = realZero) :
    HasNonnegativeRealSum a realOne := by
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence ha
  have hv : ∀ n ∈ (ω : V),
      (k ∈ n → p ‘ n = realOne) ∧ (k ∉ n → p ‘ n = realZero) := by
    apply naturalNumber_induction (P := fun n ↦
      (k ∈ n → p ‘ n = realOne) ∧ (k ∉ n → p ‘ n = realZero)) (by unfold realOne realZero; zdef)
    · exact ⟨fun hh ↦ (not_mem_empty hh).elim, fun _ ↦ hp.2.2.1⟩
    · intro n hn ih
      by_cases hnk : n = k
      · subst n
        have he : p ‘ (succ k) = realOne := by
          rw [hp.2.2.2 k hk, ih.2 (mem_irrefl k), hak, realAdd_zero_left realOne_mem_reals]
        exact ⟨fun _ ↦ he, fun hh ↦ (hh (mem_succ_self k)).elim⟩
      have he : p ‘ (succ n) = p ‘ n := by
        rw [hp.2.2.2 n hn, hz n hn hnk, realAdd_zero_right
          (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))]
      exact ⟨fun hkn ↦ he.trans (ih.1 ((mem_succ_iff.mp hkn).resolve_left (Ne.symm hnk))),
        fun hkn ↦ he.trans (ih.2 fun hh ↦ hkn (mem_succ_iff.mpr (Or.inr hh)))⟩
  refine ⟨fun n hn ↦ ?_, p, hp, ⟨realOne_mem_reals, fun z hzR ↦ ?_⟩, fun u hu ↦ ?_⟩
  · by_cases he : n = k
    · subst n; rw [hak]; exact realZero_le_realOne
    · rw [hz n hn he]; exact realLE_refl realZero_mem_reals
  · obtain ⟨n, hnz⟩ := mem_range_iff.mp hzR
    have hn := (mem_of_mem_functions hp.2.1 hnz).1
    rw [← value_eq_of_kpair_mem hp.2.1 hnz]
    by_cases hkn : k ∈ n
    · rw [(hv n hn).1 hkn]; exact realLE_refl realOne_mem_reals
    · rw [(hv n hn).2 hkn]; exact realZero_le_realOne
  · have hh := hu.2 _ (value_mem_range hp.2.1 (ω_succ_closed hk))
    simpa only [(hv (succ k) (ω_succ_closed hk)).1 (mem_succ_self k)] using hh

/-- Positive multiplication preserves nonnegative series and their sums. -/
theorem HasNonnegativeRealSum.scale {a s r b : V} (h : HasNonnegativeRealSum a s)
    (hr : realLT realZero r) (hb : b ∈ (reals : V) ^ (ω : V))
    (hbv : ∀ n ∈ (ω : V), b ‘ n = realMul r (a ‘ n)) :
    HasNonnegativeRealSum b (realMul r s) := by
  obtain ⟨p, hp, hs⟩ := h.2
  have hpR (n : V) (hn : n ∈ (ω : V)) : p ‘ n ∈ (reals : V) :=
    range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
  have hqDef : ℒₛₑₜ-function₁[V] (fun n ↦ realMul r (p ‘ n)) := by zdef
  have hqMap : ∀ n ∈ (ω : V), realMul r (p ‘ n) ∈ (reals : V) :=
    fun n hn ↦ realMul_mem_reals hr.2.1 (hpR n hn)
  let q := graphOfDefinable (ω : V) (reals : V) (fun n ↦ realMul r (p ‘ n)) hqDef
  have hq : q ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hqDef hqMap
  have hqv (n : V) (hn : n ∈ (ω : V)) : q ‘ n = realMul r (p ‘ n) :=
    value_graphOfDefinable hqDef hqMap hn
  have hpartials : IsRealPartialSumSequence b q := by
    refine ⟨hb, hq, ?_, fun n hn ↦ ?_⟩
    · rw [hqv 0 zero_mem_ω, hp.2.2.1, realMul_zero_right hr.2.1]
    · rw [hqv (succ n) (ω_succ_closed hn), hp.2.2.2 n hn, hqv n hn, hbv n hn]
      exact realMul_distrib_right hr.2.1 (hpR n hn) (h.1 n hn).2.1
  have hne : r ≠ realZero := fun he ↦ realLT_irrefl (he ▸ hr)
  have hi := realInv_pos hr
  have hcancel (x : V) (hx : x ∈ (reals : V)) : realMul (realInv r) (realMul r x) = x := by
    rw [← realMul_assoc hi.2.1 hr.2.1 hx, realMul_inv_left hr.2.1 hne, realMul_one_left hx]
  have hcancel' (x : V) (hx : x ∈ (reals : V)) : realMul r (realMul (realInv r) x) = x := by
    rw [← realMul_assoc hr.2.1 hi.2.1 hx, realMul_inv_right hr.2.1 hne, realMul_one_left hx]
  refine ⟨fun n hn ↦ ?_, q, hpartials, ⟨realMul_mem_reals hr.2.1 hs.1.1, fun z hz ↦ ?_⟩,
    fun u hu ↦ ?_⟩
  · rw [hbv n hn]
    have hh := realLE_mul_left_of_pos hr (h.1 n hn)
    simpa only [realMul_zero_right hr.2.1] using hh
  · obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
    have hn := (mem_of_mem_functions hq hnz).1
    rw [← value_eq_of_kpair_mem hq hnz, hqv n hn]
    exact realLE_mul_left_of_pos hr (hs.1.2 _ (value_mem_range hp.2.1 hn))
  · have hup : IsUpperBound (range p) (realMul (realInv r) u) := by
      refine ⟨realMul_mem_reals hi.2.1 hu.1, fun z hz ↦ ?_⟩
      obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
      have hn := (mem_of_mem_functions hp.2.1 hnz).1
      have hh := realLE_mul_left_of_pos hi (hu.2 _ (value_mem_range hq hn))
      rw [hqv n hn, hcancel _ (hpR n hn), value_eq_of_kpair_mem hp.2.1 hnz] at hh
      exact hh
    have hh := realLE_mul_left_of_pos hr (hs.2 _ hup)
    simpa only [hcancel' u hu.1] using hh

/-! ### Indexed real sums via finite subsums -/

/-- Sum over a finite subfamily, witnessed by a finite enumeration. -/
def IsFiniteIndexedRealSubsum (a I s : V) : Prop :=
  ∃ J, J ⊆ I ∧ ∃ n ∈ (ω : V), ∃ e, Bijective e n J ∧
    ∃ t p, IsRealPartialSumSequence t p ∧
      (∀ m ∈ n, t ‘ m = a ‘ (e ‘ m)) ∧ s = p ‘ n

instance IsFiniteIndexedRealSubsum.definable :
    ℒₛₑₜ-relation₃[V] IsFiniteIndexedRealSubsum := by
  unfold IsFiniteIndexedRealSubsum
  zdef

/-- The set of all finite subsums of `a` over `I`. -/
noncomputable def finiteRealSubsums (a I : V) : V :=
  sep (reals : V) (fun s ↦ IsFiniteIndexedRealSubsum a I s) (by zdef)

@[simp] theorem mem_finiteRealSubsums {a I s : V} :
    s ∈ finiteRealSubsums a I ↔ s ∈ (reals : V) ∧ IsFiniteIndexedRealSubsum a I s := mem_sep_iff

instance finiteRealSubsums.definable : ℒₛₑₜ-function₂[V] finiteRealSubsums := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S a I ↦ ∀ s,
      s ∈ S ↔ s ∈ (reals : V) ∧ IsFiniteIndexedRealSubsum a I s) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = finiteRealSubsums (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_finiteRealSubsums]

/-- Indexed real sum defined as the supremum of all finite subsums. -/
def HasIndexedRealSum (a I s : V) : Prop :=
  a ∈ (reals : V) ^ I ∧ IsLeastUpperBound (finiteRealSubsums a I) s

instance HasIndexedRealSum.definable : ℒₛₑₜ-relation₃[V] HasIndexedRealSum := by
  unfold HasIndexedRealSum IsLeastUpperBound IsUpperBound
  zdef

theorem zero_mem_finiteRealSubsums (a I : V) : (realZero : V) ∈ finiteRealSubsums a I := by
  obtain ⟨e, he⟩ := (CardEQ.refl (∅ : V)).exists_bijective
  have htDef : ℒₛₑₜ-function₁[V] (fun _ : V ↦ (realZero : V)) := by unfold realZero; zdef
  let t := graphOfDefinable (ω : V) (reals : V) (fun _ ↦ (realZero : V)) htDef
  have ht : t ∈ (reals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function htDef fun _ _ ↦ realZero_mem_reals
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence ht
  exact mem_finiteRealSubsums.mpr ⟨realZero_mem_reals, ∅, empty_subset I, 0, zero_mem_ω,
    e, he, t, p, hp, (fun _ hh ↦ (not_mem_empty hh).elim), hp.2.2.1.symm⟩

theorem HasIndexedRealSum.unique {a I s t : V}
    (hs : HasIndexedRealSum a I s) (ht : HasIndexedRealSum a I t) : s = t :=
  realLE_antisymm (hs.2.2 t ht.2.1) (ht.2.2 s hs.2.1)

theorem HasIndexedRealSum.nonneg {a I s : V} (h : HasIndexedRealSum a I s) :
    realLE realZero s := h.2.1.2 _ (zero_mem_finiteRealSubsums a I)

theorem IsFiniteIndexedRealSubsum.eq_zero {a I s : V}
    (h : IsFiniteIndexedRealSubsum a I s) (hz : ∀ i ∈ I, a ‘ i = realZero) : s = realZero := by
  obtain ⟨J, hJI, n, hn, e, he, t, p, hp, ht, rfl⟩ := h
  have hv : ∀ m ∈ (ω : V), m ⊆ n → p ‘ m = realZero := by
    apply naturalNumber_induction (P := fun m ↦ m ⊆ n → p ‘ m = realZero)
      (by unfold realZero; zdef)
    · intro _; exact hp.2.2.1
    · intro m hm ih hmn
      have hmN : m ∈ n := hmn m (mem_succ_self m)
      have hmSub : m ⊆ n := fun _ hx ↦ hmn _ (mem_succ_iff.mpr (Or.inr hx))
      have hem : e ‘ m ∈ J :=
        range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hmN)
      rw [hp.2.2.2 m hm, ih hmSub, ht m hmN, hz _ (hJI _ hem),
        realAdd_zero_right realZero_mem_reals]
  exact hv n hn (subset_refl n)

theorem HasIndexedRealSum.eq_zero_of_terms_zero {a I s : V}
    (h : HasIndexedRealSum a I s) (hz : ∀ i ∈ I, a ‘ i = realZero) : s = realZero := by
  apply realLE_antisymm _ h.nonneg
  refine h.2.2 _ ⟨realZero_mem_reals, fun t ht ↦ ?_⟩
  rw [(mem_finiteRealSubsums.mp ht).2.eq_zero hz]
  exact realLE_refl realZero_mem_reals

theorem hasIndexedRealSum_zero {a I : V} (ha : a ∈ (reals : V) ^ I)
    (hz : ∀ i ∈ I, a ‘ i = realZero) : HasIndexedRealSum a I realZero := by
  refine ⟨ha, ⟨realZero_mem_reals, fun s hs ↦ ?_⟩,
    fun u hu ↦ hu.2 _ (zero_mem_finiteRealSubsums a I)⟩
  rw [(mem_finiteRealSubsums.mp hs).2.eq_zero hz]
  exact realLE_refl realZero_mem_reals

/-- Every ordinary partial sum is one of the finite indexed subsums. -/
theorem IsRealPartialSumSequence.partialSum_mem_finiteRealSubsums {a p n : V}
    (hp : IsRealPartialSumSequence a p) (hn : n ∈ (ω : V)) :
    p ‘ n ∈ finiteRealSubsums a ω := by
  have hid : Bijective (identity n) n n := by
    refine ⟨identity_mem_function n, identity_injective n, ?_⟩
    ext x
    simp only [mem_range_iff, kpair_mem_identity_iff]
    exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  refine mem_finiteRealSubsums.mpr ⟨range_subset_of_mem_function hp.2.1 _
    (value_mem_range hp.2.1 hn), n, IsOrdinal.ω.transitive _ hn, n, hn, identity n, hid,
    a, p, hp, fun m hm ↦ ?_, rfl⟩
  rw [value_eq_of_kpair_mem (identity_mem_function n) (kpair_mem_identity_iff.mpr ⟨hm, rfl⟩)]

/-- The sequential sum cannot exceed the supremum of all finite subsums. -/
theorem HasNonnegativeRealSum.le_indexedRealSum {a s t : V}
    (hs : HasNonnegativeRealSum a s) (ht : HasIndexedRealSum a ω t) : realLE s t := by
  obtain ⟨_, p, hp, hlub⟩ := hs
  refine hlub.2 _ ⟨ht.2.1.1, fun x hx ↦ ?_⟩
  obtain ⟨n, hnx⟩ := mem_range_iff.mp hx
  have hn := (mem_of_mem_functions hp.2.1 hnx).1
  have he := value_eq_of_kpair_mem hp.2.1 hnx
  exact ht.2.1.2 x (he ▸ hp.partialSum_mem_finiteRealSubsums hn)

/-! ### Positive summable budgets, disjoint families, and exact ordinal recursion -/

/-- Strictly positive summable errors below any positive budget. -/
theorem HasChoice.exists_positive_summable_budget (hAC : HasChoice V) {b : V}
    (hb : realLT realZero b) :
    ∃ a ∈ (reals : V) ^ (ω : V), ∃ s,
      HasNonnegativeRealSum a s ∧ realLT s b ∧
      ∀ n ∈ (ω : V), realLT realZero (a ‘ n) := by
  obtain ⟨q, _, h0r, hrb⟩ := exists_rational_between_reals hb
  let r := realOfRational q
  let C : V → V := fun x ↦ sep (reals : V) (fun y ↦ realLT x y ∧ realLT y r) (by zdef)
  have hCd : ℒₛₑₜ-function₁[V] C := by
    have hd : ℒₛₑₜ-relation[V] (fun A x ↦ ∀ y,
      y ∈ A ↔ y ∈ (reals : V) ∧ realLT x y ∧ realLT y r) := by zdef
    apply hd.of_iff
    intro v
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  obtain ⟨c, _, hc⟩ := hAC.exists_power_choiceFunction (reals : V)
  let F : V → V := fun x ↦ c ‘ (C x)
  have hFd : ℒₛₑₜ-function₁[V] F :=
    Language.DefinableFunction₂.comp (F := value) inferInstance hCd
  have hstep {x : V} (hx : realLT x r) : realLT x (F x) ∧ realLT (F x) r := by
    have hne : IsNonempty (C x) := by
      obtain ⟨t, ht, hxt, htr⟩ := exists_rational_between_reals hx
      exact ⟨realOfRational t, mem_sep_iff.mpr ⟨realOfRational_mem_reals ht, hxt, htr⟩⟩
    exact (mem_sep_iff.mp (hc (C x) (fun _ hy ↦ (mem_sep_iff.mp hy).1) hne)).2
  let X := sep (reals : V) (fun x ↦ realLT x r) (by zdef)
  have hInit : (realZero : V) ∈ X := mem_sep_iff.mpr ⟨realZero_mem_reals, h0r⟩
  have hClosed : ∀ x ∈ X, F x ∈ X := fun _ hx ↦
    let hs := (hstep (mem_sep_iff.mp hx).2).2
    mem_sep_iff.mpr ⟨hs.1, hs⟩
  obtain ⟨p, hpX, hp0, hps⟩ := exists_bounded_omega_iteration F hFd hInit hClosed
  have hpTr (n : V) (hn : n ∈ (ω : V)) : realLT (p ‘ n) r :=
    (mem_sep_iff.mp (range_subset_of_mem_function hpX _ (value_mem_range hpX hn))).2
  have hp : p ∈ (reals : V) ^ (ω : V) := mem_function_of_mem_function_of_subset hpX sep_subset
  have hpR (n : V) (hn : n ∈ (ω : V)) : p ‘ n ∈ (reals : V) := (hpTr n hn).1
  have haDef : ℒₛₑₜ-function₁[V] (fun n ↦ realAdd (p ‘ (succ n)) (realNeg (p ‘ n))) := by zdef
  have haMap : ∀ n ∈ (ω : V), realAdd (p ‘ (succ n)) (realNeg (p ‘ n)) ∈ (reals : V) :=
    fun n hn ↦ realAdd_mem_reals (hpR _ (ω_succ_closed hn)) (realNeg_mem_reals (hpR n hn))
  let a := graphOfDefinable (ω : V) (reals : V)
    (fun n ↦ realAdd (p ‘ (succ n)) (realNeg (p ‘ n))) haDef
  have ha : a ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function haDef haMap
  have hav (n : V) (hn : n ∈ (ω : V)) :
      a ‘ n = realAdd (p ‘ (succ n)) (realNeg (p ‘ n)) := value_graphOfDefinable haDef haMap hn
  have hpos : ∀ n ∈ (ω : V), realLT realZero (a ‘ n) := fun n hn ↦ by
    rw [hav n hn]
    apply (realLT_iff_realZero_LT_add_neg (hpR n hn) (hpR _ (ω_succ_closed hn))).mp
    rw [hps n hn]
    exact (hstep (hpTr n hn)).1
  have hpart : IsRealPartialSumSequence a p := by
    refine ⟨ha, hp, hp0, fun n hn ↦ ?_⟩
    rw [hav n hn, realAdd_comm (hpR n hn)
      (realAdd_mem_reals (hpR _ (ω_succ_closed hn)) (realNeg_mem_reals (hpR n hn))),
      realAdd_assoc (hpR _ (ω_succ_closed hn)) (realNeg_mem_reals (hpR n hn)) (hpR n hn),
      realAdd_left_neg (hpR n hn), realAdd_zero_right (hpR _ (ω_succ_closed hn))]
  have hub : IsUpperBound (range p) r := by
    refine ⟨h0r.2.1, fun z hz ↦ ?_⟩
    obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
    have hn := (mem_of_mem_functions hp hnz).1
    rw [← value_eq_of_kpair_mem hp hnz]
    exact realLE_of_realLT (hpTr n hn)
  obtain ⟨s, hs⟩ := exists_nonnegativeRealSum_of_bounded hpart
    (fun n hn ↦ realLE_of_realLT (hpos n hn)) ⟨r, hub⟩
  have hsr : realLE s r := by
    obtain ⟨p', hp', hlub⟩ := hs.2
    rw [hp'.unique hpart] at hlub
    exact hlub.2 r hub
  exact ⟨a, ha, s, hs, realLT_of_realLE_of_realLT hsr hrb, hpos⟩

/-- A disjoint indexed family of nonempty subsets of a countable set has a countable index set,
without using the Axiom of Choice. -/
theorem countable_index_of_disjoint_nonempty {I Q g : V}
    (hQ : Q ≤# (ω : V)) (hg : g ∈ (℘ Q) ^ I)
    (hne : ∀ i ∈ I, IsNonempty (g ‘ i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅) :
    I ≤# (ω : V) := by
  obtain ⟨e, he, hei⟩ := hQ
  let C : V → V := fun i ↦ sep (ω : V) (fun n ↦ ∃ q ∈ g ‘ i, e ‘ q = n) (by zdef)
  have hCd : ℒₛₑₜ-function₁[V] C := by
    have hh : ℒₛₑₜ-relation[V] (fun z i ↦ ∀ n,
      n ∈ z ↔ n ∈ (ω : V) ∧ ∃ q ∈ g ‘ i, e ‘ q = n) := by zdef
    apply hh.of_iff
    intro v
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  have hspec (i : V) (hi : i ∈ I) : ⋂ˢ (C i) ∈ C i := by
    obtain ⟨q, hq⟩ := hne i hi
    have hqQ := mem_power_iff.mp (range_subset_of_mem_function hg _ (value_mem_range hg hi)) q hq
    have : IsNonempty (C i) := ⟨e ‘ q, mem_sep_iff.mpr
      ⟨range_subset_of_mem_function he _ (value_mem_range he hqQ), q, hq, rfl⟩⟩
    exact IsOrdinal.sInter_mem fun _ hn ↦ IsOrdinal.nat (mem_sep_iff.mp hn).1
  have hfDef : ℒₛₑₜ-function₁[V] (fun i ↦ ⋂ˢ (C i)) :=
    Language.DefinableFunction₁.comp (F := sInter) hCd
  have hfMap : ∀ i ∈ I, ⋂ˢ (C i) ∈ (ω : V) := fun i hi ↦ (mem_sep_iff.mp (hspec i hi)).1
  let f := graphOfDefinable I (ω : V) (fun i ↦ ⋂ˢ (C i)) hfDef
  have hf : f ∈ (ω : V) ^ I := graphOfDefinable_mem_function hfDef hfMap
  have hv (i : V) (hi : i ∈ I) : f ‘ i = ⋂ˢ (C i) := value_graphOfDefinable hfDef hfMap hi
  refine ⟨f, hf, fun i j n hin hjn ↦ ?_⟩
  have hi := (mem_of_mem_functions hf hin).1
  have hj := (mem_of_mem_functions hf hjn).1
  have hij : ⋂ˢ (C i) = ⋂ˢ (C j) := (hv i hi).symm.trans
    ((value_eq_of_kpair_mem hf hin).trans ((value_eq_of_kpair_mem hf hjn).symm.trans (hv j hj)))
  obtain ⟨q, hqi, hqv⟩ := (mem_sep_iff.mp (hspec i hi)).2
  obtain ⟨r, hrj, hrv⟩ := (mem_sep_iff.mp (hspec j hj)).2
  have hqQ := mem_power_iff.mp (range_subset_of_mem_function hg _ (value_mem_range hg hi)) q hqi
  have hrQ := mem_power_iff.mp (range_subset_of_mem_function hg _ (value_mem_range hg hj)) r hrj
  have hqr := function_injective_value he hei hqQ hrQ (hqv.trans (hij.trans hrv.symm))
  by_contra hneij
  have hx := mem_inter_iff.mpr ⟨hqi, hqr.symm ▸ hrj⟩
  rw [hd i hi j hj hneij] at hx
  exact not_mem_empty hx

/-- Set-bounded ordinal recursion exposing the exact restricted graph `F ↾ i`. -/
theorem exists_exact_bounded_ordinal_recursion (Step : V → V)
    (hDef : ℒₛₑₜ-function₁[V] Step) {θ M : V} (hθ : IsOrdinal θ)
    (hClosed : ∀ i ∈ θ, ∀ r ∈ M ^ i, Step r ∈ M) :
    ∃ F ∈ M ^ θ, ∀ i ∈ θ, F ‘ i = Step (F ↾ i) := by
  let v := Replacement.transfiniteRec Step hDef
  have hvd : ℒₛₑₜ-function₁[V] v := Replacement.transfiniteRec_definable hDef
  have hPairDef : ℒₛₑₜ-function₁[V] (fun β : V ↦ ⟨β, v β⟩ₖ) :=
    Language.DefinableFunction₂.comp (F := kpair) inferInstance hvd
  let R : V → V := fun α ↦ repl (fun β ↦ ⟨β, v β⟩ₖ) hPairDef α
  have hRmem (α : V) (hPrev : ∀ β ∈ α, v β ∈ M) : R α ∈ M ^ α := by
    refine mem_function.intro (fun p hp ↦ ?_) (fun β hβα ↦ ?_)
    · obtain ⟨β, hβα, rfl⟩ := (repl_spec hPairDef).mp hp
      exact kpair_mem_iff.mpr ⟨hβα, hPrev β hβα⟩
    · refine ExistsUnique.intro (v β) ((repl_spec hPairDef).mpr ⟨β, hβα, rfl⟩) fun y hy ↦ ?_
      obtain ⟨_, _, he⟩ := (repl_spec hPairDef).mp hy
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp he
      rfl
  have hVal (α : V) (hα : IsOrdinal α) : v α = Step (R α) := by
    simpa only [v, R] using Replacement.transfiniteRec_spec Step hDef ⟨α, hα⟩
  have hAll : ∀ α : Ordinal V, α.val ∈ θ → v α.val ∈ M := by
    have : ℒₛₑₜ-function₁[V] v := hvd
    apply transfinite_induction (P := fun α ↦ α ∈ θ → v α ∈ M) (by zdef)
    intro α ih hαθ
    have hm := hRmem α.val fun β hβ ↦ ih ⟨β, α.ordinal.of_mem hβ⟩
      (Ordinal.lt_def.mpr hβ) (hθ.transitive _ hαθ _ hβ)
    rw [hVal α.val α.ordinal]
    exact hClosed α.val hαθ _ hm
  have hMem (α : V) (hα : α ∈ θ) : v α ∈ M := hAll ⟨α, hθ.of_mem hα⟩ hα
  let F := graphOfDefinable θ M v hvd
  have hF : F ∈ M ^ θ := graphOfDefinable_mem_function hvd hMem
  refine ⟨F, hF, fun i hi ↦ ?_⟩
  have hr := hRmem i fun j hj ↦ hMem j (hθ.transitive _ hi _ hj)
  have hres := restrict_mem_function_of_subset hF (hθ.transitive _ hi)
  have he : R i = F ↾ i := by
    apply function_ext hr hres
    intro j hj y _ hjy
    obtain ⟨j', hj', hEq⟩ := (repl_spec hPairDef).mp hjy
    obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq
    have hjθ := hθ.transitive _ hi _ hj'
    exact kpair_mem_restrict_iff.mpr
      ⟨kpair_mem_graphOfDefinable_iff.mpr ⟨hjθ, hMem j hjθ, rfl⟩, hj⟩
  rw [value_graphOfDefinable hvd hMem hi, hVal i (hθ.of_mem hi), he]

end FFL.FirstOrder.SetTheory
