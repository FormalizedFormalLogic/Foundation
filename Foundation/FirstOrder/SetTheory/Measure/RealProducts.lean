module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Measure.Extended

/-!
# Finite Real Sums, Partial Products, and Factor Approximations

This file develops choice-free finite real sum and finite real product combinatorics
needed for Carathéodory extension, `ℝⁿ` box volume, and Fubini sections:

- finite families of running partial sums (`exists_realPartialSumRows_of_finite`);
- finite real sum addition, scaling, telescoping, row/column exchange
  (`real_finite_sum_exchange`), rectangular factorization (`real_rectangular_product_sum`),
  and translated-supremum bounds (`IsLeastUpperBound.add_le_of_forall`);
- upper and lower single-factor product approximations
  (`realMul_upper_factor_approximation`, `realMul_lower_factor_approximation`);
- internal partial products (`IsRealPartialProductSequence`, `HasRealFiniteProduct`),
  multi-factor upper and lower approximations (`HasRealFiniteProduct.exists_upper_approximation`,
  `HasRealFiniteProduct.exists_lower_approximation`), pointwise product multiplication,
  and single-coordinate additive splitting (`HasRealFiniteProduct.split`).

## References

- [Jec03] Thomas Jech, *Set Theory*, Chapter 11 (Borel and Analytic Sets).
-/

@[expose] public section
namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

attribute [local aesop 5 (rule_sets := [Definability]) safe] Language.DefinableFunction₄.comp
attribute [local aesop 6 (rule_sets := [Definability]) safe] Language.DefinableRel₅.comp

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Finite real sum algebra -/

/-- Supplied finite families of real sequences admit a family of running-sum witnesses. -/
theorem exists_realPartialSumRows_of_finite {I T : V} (hI : IsFinite I)
    (hT : T ∈ ((reals : V) ^ (ω : V)) ^ I) :
    ∃ P ∈ ((reals : V) ^ (ω : V)) ^ I,
      ∀ i ∈ I, IsRealPartialSumSequence (T ‘ i) (P ‘ i) := by
  apply exists_function_on_finite_of_definableRelation
    (Y := (reals : V) ^ (ω : V)) hI
    (P := fun i p ↦ IsRealPartialSumSequence (T ‘ i) p) (by zdef)
  intro i hi
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence
    (range_subset_of_mem_function hT _ (value_mem_range hT hi))
  exact ⟨p, hp.2.1, hp⟩

theorem realAdd_shuffle {x y z w : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hz : z ∈ (reals : V)) (hw : w ∈ (reals : V)) :
    realAdd (realAdd x y) (realAdd z w) = realAdd (realAdd x z) (realAdd y w) := by
  rw [realAdd_assoc hx hy (realAdd_mem_reals hz hw),
    ← realAdd_assoc hy hz hw, realAdd_comm hy hz,
    realAdd_assoc hz hy hw, ← realAdd_assoc hx hz (realAdd_mem_reals hy hw)]

/-- Finite real sums commute with termwise addition. -/
theorem IsRealPartialSumSequence.prefix_add {a b c p q r N : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence b q)
    (hr : IsRealPartialSumSequence c r) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, c ‘ i = realAdd (a ‘ i) (b ‘ i)) :
    r ‘ N = realAdd (p ‘ N) (q ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → r ‘ n = realAdd (p ‘ n) (q ‘ n) := by
    apply naturalNumber_induction
      (fun n ↦ n ⊆ N → r ‘ n = realAdd (p ‘ n) (q ‘ n)) (by zdef)
    · intro _; rw [hp.2.2.1, hq.2.2.1, hr.2.2.1, realAdd_zero_right realZero_mem_reals]
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hr.2.2.2 n hn, hp.2.2.2 n hn, hq.2.2.2 n hn, ih hsub, hTerms n hnN]
      exact realAdd_shuffle
        (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn))
        (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))
        (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn))
  exact h N hN (subset_refl N)

/-- Finite real sums commute with multiplication by any real scalar. -/
theorem IsRealPartialSumSequence.prefix_scale {a b p q N ρ : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence b q)
    (hN : N ∈ (ω : V)) (hρ : ρ ∈ (reals : V))
    (hTerms : ∀ i ∈ N, b ‘ i = realMul ρ (a ‘ i)) :
    q ‘ N = realMul ρ (p ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → q ‘ n = realMul ρ (p ‘ n) := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → q ‘ n = realMul ρ (p ‘ n)) (by zdef)
    · intro _; rw [hp.2.2.1, hq.2.2.1, realMul_zero_right hρ]
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hq.2.2.2 n hn, hp.2.2.2 n hn, ih hsub, hTerms n hnN,
        realMul_distrib_right hρ
          (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))
          (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))]
  exact h N hN (subset_refl N)

theorem IsRealPartialSumSequence.prefix_scale_right {a b p q N ρ : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence b q)
    (hN : N ∈ (ω : V)) (hρ : ρ ∈ (reals : V))
    (hTerms : ∀ i ∈ N, b ‘ i = realMul (a ‘ i) ρ) :
    q ‘ N = realMul (p ‘ N) ρ := by
  rw [realMul_comm (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hN)) hρ]
  refine hp.prefix_scale hq hN hρ fun i hi ↦ ?_
  rw [hTerms i hi, realMul_comm
    (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 (IsOrdinal.ω.transitive _ hN _ hi)))
    hρ]

/-- A finite sum of successive additive increments recovers the final value. -/
theorem IsRealPartialSumSequence.prefix_of_increments {a p v N : V}
    (hp : IsRealPartialSumSequence a p) (hv : v ∈ (reals : V) ^ (ω : V)) (hN : N ∈ (ω : V))
    (hStep : ∀ i ∈ N, v ‘ (succ i) = realAdd (v ‘ i) (a ‘ i)) :
    realAdd (v ‘ (0 : V)) (p ‘ N) = v ‘ N := by
  have hv0 := range_subset_of_mem_function hv _ (value_mem_range hv zero_mem_ω)
  have h : ∀ n ∈ (ω : V), n ⊆ N → realAdd (v ‘ (0 : V)) (p ‘ n) = v ‘ n := by
    apply naturalNumber_induction
      (fun n ↦ n ⊆ N → realAdd (v ‘ (0 : V)) (p ‘ n) = v ‘ n) (by zdef)
    · intro _; rw [hp.2.2.1, realAdd_zero_right hv0]
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      have hpR := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
      have haR := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)
      rw [hp.2.2.2 n hn, ← realAdd_assoc hv0 hpR haR, ih hsub, ← hStep n hnN]
  exact h N hN (subset_refl N)

theorem IsRealPartialSumSequence.prefix_of_zero_increments {a p v N : V}
    (hp : IsRealPartialSumSequence a p) (hv : v ∈ (reals : V) ^ (ω : V))
    (hN : N ∈ (ω : V)) (hZero : v ‘ (0 : V) = realZero)
    (hStep : ∀ i ∈ N, v ‘ (succ i) = realAdd (v ‘ i) (a ‘ i)) :
    p ‘ N = v ‘ N := by
  have he := hp.prefix_of_increments hv hN hStep
  rwa [hZero, realAdd_zero_left
    (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hN))] at he

theorem IsRealPartialSumSequence.prefix_zero {a p N : V}
    (hp : IsRealPartialSumSequence a p) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, a ‘ i = realZero) : p ‘ N = realZero := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → p ‘ n = realZero := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → p ‘ n = realZero) (by unfold realZero; zdef)
    · intro _; exact hp.2.2.1
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hp.2.2.2 n hn, ih hsub, hTerms n hnN, realAdd_zero_right realZero_mem_reals]
  exact h N hN (subset_refl N)

/-- Summing a finite real matrix by rows or by columns gives the same total. -/
theorem real_finite_sum_exchange {T P U Q a p b q N K : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence b q)
    (hN : N ∈ (ω : V)) (hK : K ∈ (ω : V))
    (hRows : ∀ i ∈ N, IsRealPartialSumSequence (T ‘ i) (P ‘ i))
    (hCols : ∀ j ∈ K, IsRealPartialSumSequence (U ‘ j) (Q ‘ j))
    (hTranspose : ∀ i ∈ N, ∀ j ∈ K, (T ‘ i) ‘ j = (U ‘ j) ‘ i)
    (hRowTotals : ∀ i ∈ N, a ‘ i = (P ‘ i) ‘ K)
    (hColTotals : ∀ j ∈ K, b ‘ j = (Q ‘ j) ‘ N) : p ‘ N = q ‘ K := by
  classical
  have h : ∀ n ∈ (ω : V), n ⊆ N → ∀ d r,
      IsRealPartialSumSequence d r →
      (∀ j ∈ K, d ‘ j = (Q ‘ j) ‘ n) → r ‘ K = p ‘ n := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → ∀ d r,
      IsRealPartialSumSequence d r →
      (∀ j ∈ K, d ‘ j = (Q ‘ j) ‘ n) → r ‘ K = p ‘ n) (by zdef)
    · intro _ d r hr hd
      rw [hp.2.2.1]
      exact hr.prefix_zero hK (fun j hj ↦ (hd j hj).trans (hCols j hj).2.2.1)
    · intro n hn ih hs d r hr hd
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      let F : V → V := fun j ↦ if j ∈ K then (Q ‘ j) ‘ n else realZero
      have hF : ℒₛₑₜ-function₁[V] F := by
        have hd : ℒₛₑₜ-relation[V] (fun z j ↦
            (j ∈ K ∧ z = (Q ‘ j) ‘ n) ∨ (j ∉ K ∧ z = realZero)) := by unfold realZero; zdef
        apply hd.of_iff
        intro v
        change v 0 = F (v 1) ↔ _
        dsimp [F]
        split <;> simp_all
      have hInto : ∀ j ∈ (ω : V), F j ∈ (reals : V) := fun j _ ↦ by
        by_cases hj : j ∈ K
        · simpa only [F, hj, ite_true] using
            range_subset_of_mem_function (hCols j hj).2.1 _
              (value_mem_range (hCols j hj).2.1 hn)
        · simpa only [F, hj, ite_false] using (realZero_mem_reals (V := V))
      let e := graphOfDefinable (ω : V) reals F hF
      have he : e ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hF hInto
      have hev : ∀ j ∈ K, e ‘ j = (Q ‘ j) ‘ n := fun j hj ↦ by
        have hjω := IsOrdinal.ω.transitive _ hK _ hj
        simpa only [F, hj, ite_true] using value_graphOfDefinable hF hInto hjω
      obtain ⟨s, hsum⟩ := exists_realPartialSumSequence he
      have hprev := ih hsub e s hsum hev
      have hstep : r ‘ K = realAdd (s ‘ K) ((P ‘ n) ‘ K) := by
        refine hsum.prefix_add (hRows n hnN) hr hK fun j hj ↦ ?_
        rw [hd j hj, (hCols j hj).2.2.2 n hn, hev j hj, hTranspose n hnN j hj]
      rw [hstep, hprev, hp.2.2.2 n hn, hRowTotals n hnN]
  exact (h N hN (subset_refl N) b q hq hColTotals).symm

/-- A finite rectangular sum of pairwise products factors as the product of the two sums. -/
theorem real_rectangular_product_sum {a b p q T P c r N K : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence b q)
    (hr : IsRealPartialSumSequence c r) (hN : N ∈ (ω : V)) (hK : K ∈ (ω : V))
    (hRows : ∀ i ∈ N, IsRealPartialSumSequence (T ‘ i) (P ‘ i))
    (hTerms : ∀ i ∈ N, ∀ j ∈ K, (T ‘ i) ‘ j = realMul (a ‘ i) (b ‘ j))
    (hTotals : ∀ i ∈ N, c ‘ i = (P ‘ i) ‘ K) :
    r ‘ N = realMul (p ‘ N) (q ‘ K) := by
  have hqK := range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hK)
  refine hp.prefix_scale_right hr hN hqK fun i hi ↦ ?_
  rw [hTotals i hi]
  exact hq.prefix_scale (hRows i hi) hK
    (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 (IsOrdinal.ω.transitive _ hN _ hi)))
    (hTerms i hi)

/-- A uniform bound on translated elements passes to their supremum. -/
theorem IsLeastUpperBound.add_le_of_forall {A s t u : V}
    (hs : IsLeastUpperBound A s) (ht : t ∈ (reals : V)) (hu : u ∈ (reals : V))
    (h : ∀ x ∈ A, realLE (realAdd x t) u) : realLE (realAdd s t) u := by
  have hneg := realNeg_mem_reals ht
  have hUpper : IsUpperBound A (realAdd u (realNeg t)) := ⟨realAdd_mem_reals hu hneg, fun x hx ↦ by
    have hxR := (hs.1.2 x hx).1
    have hh := realLE_add_right (h x hx) hneg
    rwa [realAdd_assoc hxR ht hneg, realAdd_right_neg ht, realAdd_zero_right hxR] at hh⟩
  have hh := realLE_add_right (hs.2 _ hUpper) ht
  rwa [realAdd_assoc hu hneg ht, realAdd_left_neg ht, realAdd_zero_right hu] at hh

theorem realLE_of_add_right_le {x y z : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) (hz : z ∈ (reals : V))
    (h : realLE (realAdd x z) (realAdd y z)) : realLE x y := by
  have hn := realNeg_mem_reals hz
  simpa only [realAdd_assoc hx hz hn, realAdd_assoc hy hz hn,
    realAdd_right_neg hz, realAdd_zero_right hx, realAdd_zero_right hy] using
    realLE_add_right h hn

/-! ### Factor approximation for products -/

/-- Upper-factor perturbation with a positive error budget for the other factor. -/
theorem realMul_upper_factor_approximation {x y ε : V}
    (hx : realLE realZero x) (hy : realLE realZero y) (hε : realLT realZero ε) :
    ∃ z δ : V, realLT realZero z ∧ realLT y z ∧ realLT realZero δ ∧
      ∀ u : V, realLT u (realAdd x δ) →
        realLT (realMul u z) (realAdd (realMul x y) ε) := by
  let e := realMul ε (realHalf : V)
  have he : realLT realZero e := realMul_pos hε realHalf_pos
  have heTwo : realAdd e e = ε := realMul_half_add_self hε.2.1
  let a := realAdd x (realOne : V)
  have hxa : realLT x a := by
    simpa only [a, realAdd_zero_right hx.2.1] using
      realLT_add_left hx.2.1 (realZero_lt_realOne (V := V))
  have ha : realLT realZero a := realLT_of_realLE_of_realLT hx hxa
  have hia := realInv_pos ha
  let t := realMul e (realInv a)
  have ht : realLT realZero t := realMul_pos he hia
  have hat : realMul a t = e := by
    change realMul a (realMul e (realInv a)) = e
    rw [← realMul_assoc ha.2.1 he.2.1 hia.2.1, realMul_comm ha.2.1 he.2.1,
      realMul_assoc he.2.1 ha.2.1 hia.2.1, realMul_inv_right ha.2.1 (real_ne_zero_of_pos ha),
      realMul_one_right he.2.1]
  have hxt : realLE (realMul x t) e := by
    simpa only [hat] using realLE_mul_right_of_pos (realLE_of_realLT hxa) ht
  let z := realAdd y t
  have hyz : realLT y z := by
    simpa only [z, realAdd_zero_right hy.2.1] using realLT_add_left hy.2.1 ht
  have hz : realLT realZero z := realLT_of_realLE_of_realLT hy hyz
  have hiz := realInv_pos hz
  let δ := realMul e (realInv z)
  have hδ : realLT realZero δ := realMul_pos he hiz
  have hδz : realMul δ z = e := by
    change realMul (realMul e (realInv z)) z = e
    rw [realMul_assoc he.2.1 hiz.2.1 hz.2.1, realMul_inv_left hz.2.1 (real_ne_zero_of_pos hz),
      realMul_one_right he.2.1]
  have hxy : realMul x y ∈ (reals : V) := realMul_mem_reals hx.2.1 hy.2.1
  have hxz : realLE (realMul x z) (realAdd (realMul x y) e) := by
    change realLE (realMul x (realAdd y t)) _
    rw [realMul_distrib_right hx.2.1 hy.2.1 ht.2.1]
    exact realLE_add_left hxy hxt
  have hBound : realLE (realMul (realAdd x δ) z) (realAdd (realMul x y) ε) := by
    rw [realMul_distrib_left hx.2.1 hδ.2.1 hz.2.1, hδz]
    simpa only [realAdd_assoc hxy he.2.1 he.2.1, heTwo] using realLE_add_right hxz he.2.1
  exact ⟨z, δ, hz, hyz, hδ, fun _ hu ↦
    realLT_of_realLT_of_realLE (realLT_mul_right_of_pos hu hz) hBound⟩

/-- Lower-factor perturbation with a positive error budget for the other factor. -/
theorem realMul_lower_factor_approximation {x y ε : V}
    (hx : realLT realZero x) (hy : realLT realZero y) (hε : realLT realZero ε) :
    ∃ z δ : V, realLT realZero z ∧ realLT z y ∧ realLT realZero δ ∧
      ∀ u ∈ (reals : V), realLT x (realAdd u δ) →
        realLT (realMul x y) (realAdd (realMul u z) ε) := by
  let e := realMul ε (realHalf : V)
  have he : realLT realZero e := realMul_pos hε realHalf_pos
  have heTwo : realAdd e e = ε := realMul_half_add_self hε.2.1
  have hix := realInv_pos hx
  let q := realMul e (realInv x)
  have hq : realLT realZero q := realMul_pos he hix
  have hxq : realMul x q = e := by
    change realMul x (realMul e (realInv x)) = e
    rw [← realMul_assoc hx.2.1 he.2.1 hix.2.1, realMul_comm hx.2.1 he.2.1,
      realMul_assoc he.2.1 hx.2.1 hix.2.1, realMul_inv_right hx.2.1 (real_ne_zero_of_pos hx),
      realMul_one_right he.2.1]
  let h := realMul y (realHalf : V)
  have hh : realLT realZero h := realMul_pos hy realHalf_pos
  let t := realMin h q
  have ht : realLT realZero t := realMin_pos hh hq
  have hty : realLT t y := realLT_of_realLE_of_realLT
    (realMin_le_left hh.2.1 hq.2.1) (realMul_half_lt_self hy)
  have hxt : realLE (realMul x t) e := by
    simpa only [hxq] using realLE_mul_left_of_pos hx (realMin_le_right hh.2.1 hq.2.1)
  let z := realAdd y (realNeg t)
  have hzR : z ∈ (reals : V) := realAdd_mem_reals hy.2.1 (realNeg_mem_reals ht.2.1)
  have hz : realLT realZero z := (realLT_iff_realZero_LT_add_neg ht.2.1 hy.2.1).mp hty
  have hneg : realLT (realNeg t) realZero := by
    simpa only [realAdd_zero_left (realNeg_mem_reals ht.2.1),
      realAdd_right_neg ht.2.1] using realLT_add_right ht (realNeg_mem_reals ht.2.1)
  have hzy : realLT z y := by
    simpa only [z, realAdd_zero_right hy.2.1] using realLT_add_left hy.2.1 hneg
  have hiz := realInv_pos hz
  let δ := realMul e (realInv z)
  have hδ : realLT realZero δ := realMul_pos he hiz
  have hδz : realMul δ z = e := by
    change realMul (realMul e (realInv z)) z = e
    rw [realMul_assoc he.2.1 hiz.2.1 hzR, realMul_inv_left hzR (real_ne_zero_of_pos hz),
      realMul_one_right he.2.1]
  have hxy : realLE (realMul x y) (realAdd (realMul x z) e) := by
    have h := realLE_add_left (realMul_mem_reals hx.2.1 hzR) hxt
    rwa [← realMul_distrib_right hx.2.1 hzR ht.2.1, realAdd_neg_add_right hy.2.1 ht.2.1] at h
  refine ⟨z, δ, hz, hzy, hδ, fun u hu hxu ↦ ?_⟩
  have hStep := realLT_mul_right_of_pos hxu hz
  rw [realMul_distrib_left hu hδ.2.1 hzR, hδz] at hStep
  have hAdd := realLT_add_right hStep he.2.1
  have huMul : realMul u z ∈ (reals : V) := realMul_mem_reals hu hzR
  have hBound : realLT (realAdd (realMul x z) e) (realAdd (realMul u z) ε) := by
    simpa only [realAdd_assoc huMul he.2.1 he.2.1, heTwo] using hAdd
  exact realLT_of_realLE_of_realLT hxy hBound

/-! ### Finite real partial products -/

/-- Internal partial products; the empty product at index zero is `1`. -/
def IsRealPartialProductSequence (a p : V) : Prop :=
  a ∈ (reals : V) ^ (ω : V) ∧ p ∈ (reals : V) ^ (ω : V) ∧
  p ‘ (0 : V) = realOne ∧
  ∀ n ∈ (ω : V), p ‘ (succ n) = realMul (p ‘ n) (a ‘ n)

instance IsRealPartialProductSequence.definable :
    ℒₛₑₜ-relation[V] IsRealPartialProductSequence := by
  unfold IsRealPartialProductSequence realOne; zdef

theorem exists_realPartialProductSequence {a : V} (ha : a ∈ (reals : V) ^ (ω : V)) :
    ∃ p, IsRealPartialProductSequence a p := by
  let F : V → V := fun z ↦ ⟨succ (kpair.π₁ z), realMul (kpair.π₂ z) (a ‘ (kpair.π₁ z))⟩ₖ
  have hF : ℒₛₑₜ-function₁[V] F := by unfold F; zdef
  have hL : ℒₛₑₜ-function₁[V] (fun _ : V ↦ (∅ : V)) := by zdef
  let T : V → V := succLimitRec ⟨(0 : V), (realOne : V)⟩ₖ F hF (fun _ ↦ ∅) hL
  have hT : ℒₛₑₜ-function₁[V] T := succLimitRec_definable _ hF hL
  have h0 : T 0 = ⟨(0 : V), (realOne : V)⟩ₖ := succLimitRec_zero _ hF hL
  have hsucc (n : V) (hn : n ∈ (ω : V)) : T (succ n) = F (T n) := by
    have : IsOrdinal n := IsOrdinal.nat hn
    exact succLimitRec_succ _ hF hL
  have hinv : ∀ n ∈ (ω : V), kpair.π₁ (T n) = n ∧ kpair.π₂ (T n) ∈ (reals : V) := by
    apply naturalNumber_induction (fun n ↦ kpair.π₁ (T n) = n ∧
      kpair.π₂ (T n) ∈ (reals : V)) (by zdef)
    · simpa only [h0, kpair.π₁_kpair, kpair.π₂_kpair] using
        And.intro (rfl : (0 : V) = 0) (realOne_mem_reals (V := V))
    · intro n hn ih
      have haR := range_subset_of_mem_function ha _ (value_mem_range ha hn)
      simpa [hsucc n hn, F, ih.1] using
        And.intro (rfl : succ n = succ n) (realMul_mem_reals ih.2 haR)
  have hpDef : ℒₛₑₜ-function₁[V] (fun n ↦ kpair.π₂ (T n)) := by zdef
  let p := graphOfDefinable (ω : V) reals (fun n ↦ kpair.π₂ (T n)) hpDef
  have hp : p ∈ (reals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function hpDef fun n hn ↦ (hinv n hn).2
  have hv (n : V) (hn : n ∈ (ω : V)) : p ‘ n = kpair.π₂ (T n) :=
    value_graphOfDefinable hpDef (fun n hn ↦ (hinv n hn).2) hn
  refine ⟨p, ha, hp, by simpa [h0] using hv 0 zero_mem_ω, fun n hn ↦ ?_⟩
  rw [hv (succ n) (ω_succ_closed hn), hsucc n hn, hv n hn]
  simp [F, (hinv n hn).1]

theorem IsRealPartialProductSequence.prefix_congr {a b p q N : V}
    (hp : IsRealPartialProductSequence a p) (hq : IsRealPartialProductSequence b q)
    (hN : N ∈ (ω : V)) (hTerms : ∀ i ∈ N, a ‘ i = b ‘ i) : p ‘ N = q ‘ N := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → p ‘ n = q ‘ n := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → p ‘ n = q ‘ n) (by zdef)
    · intro _; rw [hp.2.2.1, hq.2.2.1]
    · intro n hn ih hs
      have hnN : n ∈ N := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hp.2.2.2 n hn, hq.2.2.2 n hn, ih hsub, hTerms n hnN]
  exact h N hN (subset_refl N)

theorem IsRealPartialProductSequence.unique_values {a p q : V}
    (hp : IsRealPartialProductSequence a p) (hq : IsRealPartialProductSequence a q) :
    ∀ n ∈ (ω : V), p ‘ n = q ‘ n := fun _ hn ↦ hp.prefix_congr hq hn (fun _ _ ↦ rfl)

theorem IsRealPartialProductSequence.prefix_nonnegative {a p N : V}
    (hp : IsRealPartialProductSequence a p) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, realLE realZero (a ‘ i)) : realLE realZero (p ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → realLE realZero (p ‘ n) := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → realLE realZero (p ‘ n))
      (by unfold realZero; zdef)
    · intro _; rw [hp.2.2.1]; exact realZero_le_realOne
    · intro n hn ih hs
      have hnN : n ∈ N := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hp.2.2.2 n hn]
      exact realZero_le_realMul (ih hsub) (hTerms n hnN)
  exact h N hN (subset_refl N)

theorem IsRealPartialProductSequence.prefix_positive {f p N : V}
    (hp : IsRealPartialProductSequence f p) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, realLT realZero (f ‘ i)) : realLT realZero (p ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → realLT realZero (p ‘ n) := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → realLT realZero (p ‘ n))
      (by unfold realZero; zdef)
    · intro _; rw [hp.2.2.1]; exact realZero_lt_realOne
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hp.2.2.2 n hn]
      exact realMul_pos (ih hsub) (hTerms n hnN)
  exact h N hN (subset_refl N)

/-- The value of an internal finite real product, witnessed by recursion. -/
def HasRealFiniteProduct (a n r : V) : Prop :=
  n ∈ (ω : V) ∧ ∃ p, IsRealPartialProductSequence a p ∧ p ‘ n = r

instance HasRealFiniteProduct.definable : ℒₛₑₜ-relation₃[V] HasRealFiniteProduct := by
  unfold HasRealFiniteProduct; zdef

theorem exists_realFiniteProduct {a n : V} (ha : a ∈ (reals : V) ^ (ω : V))
    (hn : n ∈ (ω : V)) : ∃ r ∈ (reals : V), HasRealFiniteProduct a n r := by
  obtain ⟨p, hp⟩ := exists_realPartialProductSequence ha
  exact ⟨p ‘ n, range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn), hn, p, hp, rfl⟩

theorem HasRealFiniteProduct.unique {a n r s : V}
    (hr : HasRealFiniteProduct a n r) (hs : HasRealFiniteProduct a n s) : r = s := by
  obtain ⟨hn, p, hp, hpr⟩ := hr
  obtain ⟨_, q, hq, hqs⟩ := hs
  exact hpr.symm.trans ((hp.unique_values hq n hn).trans hqs)

theorem HasRealFiniteProduct.zero_iff {a r : V} (ha : a ∈ (reals : V) ^ (ω : V)) :
    HasRealFiniteProduct a 0 r ↔ r = realOne := by
  constructor
  · rintro ⟨_, p, hp, hpr⟩; exact hpr.symm.trans hp.2.2.1
  · rintro rfl
    obtain ⟨p, hp⟩ := exists_realPartialProductSequence ha
    exact ⟨zero_mem_ω, p, hp, hp.2.2.1⟩

theorem HasRealFiniteProduct.sequence_mem_function {f n v : V}
    (hv : HasRealFiniteProduct f n v) : f ∈ (reals : V) ^ (ω : V) := by
  obtain ⟨_, _, hp, _⟩ := hv; exact hp.1

theorem HasRealFiniteProduct.mem_reals {f n v : V}
    (hv : HasRealFiniteProduct f n v) : v ∈ (reals : V) := by
  obtain ⟨hn, p, hp, rfl⟩ := hv
  exact range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)

theorem HasRealFiniteProduct.nonnegative {f n v : V}
    (hv : HasRealFiniteProduct f n v) (hTerms : ∀ i ∈ n, realLE realZero (f ‘ i)) :
    realLE realZero v := by
  obtain ⟨hn, _, hp, rfl⟩ := hv
  exact hp.prefix_nonnegative hn hTerms

theorem HasRealFiniteProduct.positive {f n v : V}
    (hv : HasRealFiniteProduct f n v) (hTerms : ∀ i ∈ n, realLT realZero (f ‘ i)) :
    realLT realZero v := by
  obtain ⟨hn, _, hp, rfl⟩ := hv
  exact hp.prefix_positive hn hTerms

theorem HasRealFiniteProduct.congr_terms {f g n v : V}
    (hv : HasRealFiniteProduct f n v) (hg : g ∈ (reals : V) ^ (ω : V))
    (hTerms : ∀ i ∈ n, f ‘ i = g ‘ i) : HasRealFiniteProduct g n v := by
  obtain ⟨hn, p, hp, hpv⟩ := hv
  obtain ⟨q, hq⟩ := exists_realPartialProductSequence hg
  exact ⟨hn, q, hq, (hp.prefix_congr hq hn hTerms).symm.trans hpv⟩

theorem HasRealFiniteProduct.succ_product {f n v : V} (hv : HasRealFiniteProduct f n v) :
    HasRealFiniteProduct f (succ n) (realMul v (f ‘ n)) := by
  obtain ⟨hn, p, hp, hpv⟩ := hv
  exact ⟨ω_succ_closed hn, p, hp, by rw [hp.2.2.2 n hn, hpv]⟩

/-- Deterministic single-coordinate update of an internal real sequence. -/
theorem exists_realSequence_coordinate_update {f n y : V}
    (hf : f ∈ (reals : V) ^ (ω : V)) (hn : n ∈ (ω : V)) (hy : y ∈ (reals : V)) :
    ∃ g ∈ (reals : V) ^ (ω : V), g ‘ n = y ∧
      ∀ i ∈ (ω : V), i ≠ n → g ‘ i = f ‘ i := by
  classical
  let F := fun i : V ↦ if i = n then y else f ‘ i
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦ (i = n ∧ z = y) ∨ (i ≠ n ∧ z = f ‘ i)) := by zdef
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split <;> simp_all
  have hFMap : ∀ i ∈ (ω : V), F i ∈ (reals : V) := fun i hi ↦ by
    dsimp [F]
    split
    · exact hy
    · exact range_subset_of_mem_function hf _ (value_mem_range hf hi)
  let g := graphOfDefinable (ω : V) reals F hF
  have hg : g ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hF hFMap
  have hValue (i : V) (hi : i ∈ (ω : V)) : g ‘ i = F i := value_graphOfDefinable hF hFMap hi
  exact ⟨g, hg, by simpa only [F, ite_true] using hValue n hn,
    fun i hi hne ↦ by simpa only [F, hne, ite_false] using hValue i hi⟩

/-- Upper multi-factor approximation of a finite nonnegative product. -/
theorem HasRealFiniteProduct.exists_upper_approximation {f n v ε : V}
    (hv : HasRealFiniteProduct f n v)
    (hTerms : ∀ i ∈ n, realLE realZero (f ‘ i)) (hε : realLT realZero ε) :
    ∃ g ∈ (reals : V) ^ (ω : V), ∃ w,
      HasRealFiniteProduct g n w ∧
      (∀ i ∈ n, realLT realZero (g ‘ i) ∧ realLT (f ‘ i) (g ‘ i)) ∧
      realLT w (realAdd v ε) := by
  have hall : ∀ N ∈ (ω : V), ∀ f v ε : V,
      HasRealFiniteProduct f N v →
      (∀ i ∈ N, realLE realZero (f ‘ i)) → realLT realZero ε →
      ∃ g ∈ (reals : V) ^ (ω : V), ∃ w,
        HasRealFiniteProduct g N w ∧
        (∀ i ∈ N, realLT realZero (g ‘ i) ∧ realLT (f ‘ i) (g ‘ i)) ∧
        realLT w (realAdd v ε) := by
    apply naturalNumber_induction
      (P := fun N : V ↦ ∀ f v ε : V,
        HasRealFiniteProduct f N v →
        (∀ i ∈ N, realLE realZero (f ‘ i)) → realLT realZero ε →
        ∃ g ∈ (reals : V) ^ (ω : V), ∃ w,
          HasRealFiniteProduct g N w ∧
          (∀ i ∈ N, realLT realZero (g ‘ i) ∧ realLT (f ‘ i) (g ‘ i)) ∧
          realLT w (realAdd v ε)) (by unfold realZero; zdef)
    · intro f v ε hv _ hε
      exact ⟨f, hv.sequence_mem_function, v, hv,
        fun _ hi ↦ (not_mem_empty (zero_def (V := V) ▸ hi)).elim,
        by simpa only [realAdd_zero_right hv.mem_reals] using realLT_add_left hv.mem_reals hε⟩
    · intro N hN ih f v ε hv hTerms hε
      obtain ⟨_, p, hp, hpv⟩ := hv
      have hSub : N ⊆ succ N := fun i hi ↦ mem_succ_iff.mpr (Or.inr hi)
      have hOld : HasRealFiniteProduct f N (p ‘ N) := ⟨hN, p, hp, rfl⟩
      have hOldTerms : ∀ i ∈ N, realLE realZero (f ‘ i) := fun i hi ↦ hTerms i (hSub i hi)
      obtain ⟨z, δ, hz, hfz, hδ, hControl⟩ := realMul_upper_factor_approximation
        (hOld.nonnegative hOldTerms) (hTerms N (mem_succ_self N)) hε
      obtain ⟨g, hg, w, hw, hGreater, hBound⟩ := ih f (p ‘ N) δ hOld hOldTerms hδ
      obtain ⟨a, ha, hLast, hOff⟩ := exists_realSequence_coordinate_update hg hN hz.2.1
      have hPrefix : HasRealFiniteProduct a N w := hw.congr_terms ha fun i hi ↦
        (hOff i (IsOrdinal.ω.transitive _ hN _ hi) (fun he ↦ mem_irrefl N (he ▸ hi))).symm
      have hProduct := hPrefix.succ_product
      rw [hLast] at hProduct
      have hResult := hControl w hBound
      rw [(hp.2.2.2 N hN).symm.trans hpv] at hResult
      refine ⟨a, ha, realMul w z, hProduct, fun i hi ↦ ?_, hResult⟩
      rcases mem_succ_iff.mp hi with rfl | hi
      · rw [hLast]; exact ⟨hz, hfz⟩
      · rw [hOff i (IsOrdinal.ω.transitive _ hN _ hi) (fun he ↦ mem_irrefl N (he ▸ hi))]
        exact hGreater i hi
  exact hall n hv.1 f v ε hv hTerms hε

/-- Lower multi-factor approximation of a finite positive product. -/
theorem HasRealFiniteProduct.exists_lower_approximation {f n v ε : V}
    (hv : HasRealFiniteProduct f n v)
    (hTerms : ∀ i ∈ n, realLT realZero (f ‘ i)) (hε : realLT realZero ε) :
    ∃ g ∈ (reals : V) ^ (ω : V), ∃ w,
      HasRealFiniteProduct g n w ∧
      (∀ i ∈ n, realLT realZero (g ‘ i) ∧ realLT (g ‘ i) (f ‘ i)) ∧
      realLT v (realAdd w ε) := by
  have hall : ∀ N ∈ (ω : V), ∀ f v ε : V,
      HasRealFiniteProduct f N v →
      (∀ i ∈ N, realLT realZero (f ‘ i)) → realLT realZero ε →
      ∃ g ∈ (reals : V) ^ (ω : V), ∃ w,
        HasRealFiniteProduct g N w ∧
        (∀ i ∈ N, realLT realZero (g ‘ i) ∧ realLT (g ‘ i) (f ‘ i)) ∧
        realLT v (realAdd w ε) := by
    apply naturalNumber_induction
      (P := fun N : V ↦ ∀ f v ε : V,
        HasRealFiniteProduct f N v →
        (∀ i ∈ N, realLT realZero (f ‘ i)) → realLT realZero ε →
        ∃ g ∈ (reals : V) ^ (ω : V), ∃ w,
          HasRealFiniteProduct g N w ∧
          (∀ i ∈ N, realLT realZero (g ‘ i) ∧ realLT (g ‘ i) (f ‘ i)) ∧
          realLT v (realAdd w ε)) (by unfold realZero; zdef)
    · intro f v ε hv _ hε
      exact ⟨f, hv.sequence_mem_function, v, hv,
        fun _ hi ↦ (not_mem_empty (zero_def (V := V) ▸ hi)).elim,
        by simpa only [realAdd_zero_right hv.mem_reals] using realLT_add_left hv.mem_reals hε⟩
    · intro N hN ih f v ε hv hTerms hε
      obtain ⟨_, p, hp, hpv⟩ := hv
      have hSub : N ⊆ succ N := fun i hi ↦ mem_succ_iff.mpr (Or.inr hi)
      have hOld : HasRealFiniteProduct f N (p ‘ N) := ⟨hN, p, hp, rfl⟩
      have hOldTerms : ∀ i ∈ N, realLT realZero (f ‘ i) := fun i hi ↦ hTerms i (hSub i hi)
      obtain ⟨z, δ, hz, hzf, hδ, hControl⟩ := realMul_lower_factor_approximation
        (hOld.positive hOldTerms) (hTerms N (mem_succ_self N)) hε
      obtain ⟨g, hg, w, hw, hSmaller, hBound⟩ := ih f (p ‘ N) δ hOld hOldTerms hδ
      obtain ⟨a, ha, hLast, hOff⟩ := exists_realSequence_coordinate_update hg hN hz.2.1
      have hPrefix : HasRealFiniteProduct a N w := hw.congr_terms ha fun i hi ↦
        (hOff i (IsOrdinal.ω.transitive _ hN _ hi) (fun he ↦ mem_irrefl N (he ▸ hi))).symm
      have hProduct := hPrefix.succ_product
      rw [hLast] at hProduct
      have hResult := hControl w hw.mem_reals hBound
      rw [(hp.2.2.2 N hN).symm.trans hpv] at hResult
      refine ⟨a, ha, realMul w z, hProduct, fun i hi ↦ ?_, hResult⟩
      rcases mem_succ_iff.mp hi with rfl | hi
      · rw [hLast]; exact ⟨hz, hzf⟩
      · rw [hOff i (IsOrdinal.ω.transitive _ hN _ hi) (fun he ↦ mem_irrefl N (he ▸ hi))]
        exact hSmaller i hi
  exact hall n hv.1 f v ε hv hTerms hε

theorem realMul_shuffle {x y z w : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hz : z ∈ (reals : V)) (hw : w ∈ (reals : V)) :
    realMul (realMul x y) (realMul z w) = realMul (realMul x z) (realMul y w) := by
  rw [realMul_assoc hx hy (realMul_mem_reals hz hw),
    ← realMul_assoc hy hz hw, realMul_comm hy hz,
    realMul_assoc hz hy hw, ← realMul_assoc hx hz (realMul_mem_reals hy hw)]

theorem IsRealPartialProductSequence.prefix_mul {a b c p q r N : V}
    (hp : IsRealPartialProductSequence a p) (hq : IsRealPartialProductSequence b q)
    (hr : IsRealPartialProductSequence c r) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, c ‘ i = realMul (a ‘ i) (b ‘ i)) :
    r ‘ N = realMul (p ‘ N) (q ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → r ‘ n = realMul (p ‘ n) (q ‘ n) := by
    apply naturalNumber_induction
      (fun n ↦ n ⊆ N → r ‘ n = realMul (p ‘ n) (q ‘ n)) (by zdef)
    · intro _; rw [hp.2.2.1, hq.2.2.1, hr.2.2.1, realMul_one_right realOne_mem_reals]
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hr.2.2.2 n hn, hp.2.2.2 n hn, hq.2.2.2 n hn, ih hsub, hTerms n hnN]
      exact realMul_shuffle
        (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn))
        (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))
        (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn))
  exact h N hN (subset_refl N)

theorem HasRealFiniteProduct.mul {a b c N x y z : V}
    (hx : HasRealFiniteProduct a N x) (hy : HasRealFiniteProduct b N y)
    (hz : HasRealFiniteProduct c N z)
    (hTerms : ∀ i ∈ N, c ‘ i = realMul (a ‘ i) (b ‘ i)) : z = realMul x y := by
  obtain ⟨hN, p, hp, hpx⟩ := hx
  obtain ⟨_, q, hq, hqy⟩ := hy
  obtain ⟨_, r, hr, hrz⟩ := hz
  rw [← hpx, ← hqy, ← hrz]
  exact hp.prefix_mul hq hr hN hTerms

theorem exists_realProductSequence {a b p q : V}
    (hp : IsRealPartialProductSequence a p) (hq : IsRealPartialProductSequence b q) :
    ∃ c r, IsRealPartialProductSequence c r ∧
      (∀ n ∈ (ω : V), c ‘ n = realMul (a ‘ n) (b ‘ n)) ∧
      ∀ n ∈ (ω : V), r ‘ n = realMul (p ‘ n) (q ‘ n) := by
  have hcDef : ℒₛₑₜ-function₁[V] (fun n ↦ realMul (a ‘ n) (b ‘ n)) := by zdef
  have hcMap : ∀ n ∈ (ω : V), realMul (a ‘ n) (b ‘ n) ∈ (reals : V) := fun n hn ↦ realMul_mem_reals
    (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))
    (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn))
  let c := graphOfDefinable (ω : V) reals (fun n ↦ realMul (a ‘ n) (b ‘ n)) hcDef
  have hc : c ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hcDef hcMap
  have hcv : ∀ n ∈ (ω : V), c ‘ n = realMul (a ‘ n) (b ‘ n) :=
    fun _ hn ↦ value_graphOfDefinable hcDef hcMap hn
  obtain ⟨r, hr⟩ := exists_realPartialProductSequence hc
  exact ⟨c, r, hr, hcv, fun n hn ↦ hp.prefix_mul hq hr hn
    (fun i hi ↦ hcv i (IsOrdinal.ω.transitive _ hn _ hi))⟩

/-- A finite product is additive in any single factor, with all other factors fixed. -/
theorem IsRealPartialProductSequence.prefix_split {a b c p q r N k : V}
    (hp : IsRealPartialProductSequence a p) (hq : IsRealPartialProductSequence b q)
    (hr : IsRealPartialProductSequence c r) (hN : N ∈ (ω : V)) (hk : k ∈ N)
    (hAt : a ‘ k = realAdd (b ‘ k) (c ‘ k))
    (hOff : ∀ i ∈ N, i ≠ k → a ‘ i = b ‘ i ∧ a ‘ i = c ‘ i) :
    p ‘ N = realAdd (q ‘ N) (r ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N →
      (k ∉ n → p ‘ n = q ‘ n ∧ p ‘ n = r ‘ n) ∧
      (k ∈ n → p ‘ n = realAdd (q ‘ n) (r ‘ n)) := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N →
      (k ∉ n → p ‘ n = q ‘ n ∧ p ‘ n = r ‘ n) ∧
      (k ∈ n → p ‘ n = realAdd (q ‘ n) (r ‘ n))) (by zdef)
    · intro _
      exact ⟨fun _ ↦ by rw [hp.2.2.1, hq.2.2.1, hr.2.2.1]; exact ⟨rfl, rfl⟩,
        fun hbad ↦ (not_mem_empty hbad).elim⟩
    · intro n hn ih hs
      have hnN : n ∈ N := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      obtain ⟨hBefore, hAfter⟩ := ih hsub
      have hpR := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
      have hqR := range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn)
      have hrR := range_subset_of_mem_function hr.2.1 _ (value_mem_range hr.2.1 hn)
      have hbR := range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn)
      have hcR := range_subset_of_mem_function hr.1 _ (value_mem_range hr.1 hn)
      constructor
      · intro hnot
        have hkn : k ∉ n := fun hmem ↦ hnot (mem_succ_iff.mpr (Or.inr hmem))
        have hnk : n ≠ k := fun he ↦ hnot (he ▸ mem_succ_self n)
        obtain ⟨hpq, hpr⟩ := hBefore hkn
        obtain ⟨hab, hac⟩ := hOff n hnN hnk
        rw [hp.2.2.2 n hn, hq.2.2.2 n hn, hr.2.2.2 n hn]
        exact ⟨by rw [hpq, hab], by rw [hpr, hac]⟩
      · intro hmem
        rcases mem_succ_iff.mp hmem with he | hkn
        · subst k
          obtain ⟨hpq, hpr⟩ := hBefore (mem_irrefl n)
          rw [hp.2.2.2 n hn, hq.2.2.2 n hn, hr.2.2.2 n hn, hAt,
            realMul_distrib_right hpR hbR hcR, hpq, ← hpq, hpr]
        · have hnk : n ≠ k := fun he ↦ mem_irrefl n (he.symm ▸ hkn)
          obtain ⟨hab, hac⟩ := hOff n hnN hnk
          rw [hp.2.2.2 n hn, hq.2.2.2 n hn, hr.2.2.2 n hn, hAfter hkn,
            hab, ← hab, ← hac, realMul_distrib_left hqR hrR
              (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))]
  exact (h N hN (subset_refl N)).2 hk

theorem HasRealFiniteProduct.split {a b c N k x y z : V}
    (hx : HasRealFiniteProduct a N x) (hy : HasRealFiniteProduct b N y)
    (hz : HasRealFiniteProduct c N z) (hk : k ∈ N)
    (hAt : a ‘ k = realAdd (b ‘ k) (c ‘ k))
    (hOff : ∀ i ∈ N, i ≠ k → a ‘ i = b ‘ i ∧ a ‘ i = c ‘ i) :
    x = realAdd y z := by
  obtain ⟨hN, p, hp, hpx⟩ := hx
  obtain ⟨_, q, hq, hqy⟩ := hy
  obtain ⟨_, r, hr, hrz⟩ := hz
  rw [← hpx, ← hqy, ← hrz]
  exact hp.prefix_split hq hr hN hk hAt hOff

end FFL.FirstOrder.SetTheory
