module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Measure.Extended
public import Foundation.FirstOrder.SetTheory.Measure.ExtendedSums
public import Foundation.FirstOrder.SetTheory.Measure.Outer
public import Foundation.FirstOrder.SetTheory.Measure.RealProducts

/-!
# Finite and Countable Weighted Markov Inequalities and Grid Accounting

This file develops elementary finite and countable weighted Markov estimates, finite-grid cost
accounting, and profile upper bounds for outer measures in `ZF`:

- real product helpers (`realLE_mul_right_of_nonneg`, `realZero_le_realMul_of_nonneg`) and
  finite/indexed simple-function Markov bounds
  (`IsOuterMeasureOn.finite_weighted_subfamily_le_partialSum`,
  `IsOuterMeasureOn.finite_simple_markov`,
  `IsOuterMeasureOn.finite_weighted_subfamily_le_indexedSum`,
  `IsOuterMeasureOn.finite_simple_markov_indexed`);
- finite overlap matrix accounting and subset descent
  (`IsOuterMeasureOn.finite_matrix_weighted_subfamily_markov`,
  `IsOuterMeasureOn.finite_matrix_simple_markov`,
  `IsOuterMeasureOn.realMass_mul_le_of_subset`);
- finite measurable unions of finite mass and countable weighted Markov bounds without choice
  (`IsOuterMeasureOn.finite_measurable_sUnion_value_real`,
  `IsOuterMeasureOn.countable_weighted_subfamily_markov`,
  `IsOuterMeasureOn.countable_simple_markov`);
- automatic finite-grid incidence accounting and profile upper bounds
  (`exists_realPartialSumSequence_family_on_finite`,
  `IsOuterMeasureOn.exists_partialSum_of_finite_disjoint_subfamily`,
  `IsOuterMeasureOn.finite_grid_column_sum`,
  `IsOuterMeasureOn.exists_finite_grid_cost_accounting`,
  `IsOuterMeasureOn.finite_grid_weighted_subfamily_markov`,
  `IsOuterMeasureOn.finite_grid_simple_markov`,
  `IsRealPartialSumSequence.prefix_mono`,
  `exists_realScaledPartialSumSequence`,
  `IsRealPartialSumSequence.prefix_two_scale_le`,
  `IsOuterMeasureOn.finite_weighted_profile_upperBound`).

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

/-! ### Elementary finite weighted Markov inequalities -/

/-- Multiplication by a nonnegative real preserves weak inequalities, including multiplication
by zero. -/
theorem realLE_mul_right_of_nonneg {x y z : V}
    (hxy : realLE x y) (hz : realLE realZero z) :
    realLE (realMul x z) (realMul y z) := by
  classical
  by_cases hZero : realZero = z
  · rw [← hZero, realMul_zero_right hxy.1, realMul_zero_right hxy.2.1]
    exact realLE_refl realZero_mem_reals
  · exact realLE_mul_right_of_pos hxy (realLT_of_realLE_of_ne hz hZero)

/-- The product of two nonnegative finite reals is nonnegative. -/
theorem realZero_le_realMul_of_nonneg {x y : V}
    (hx : realLE realZero x) (hy : realLE realZero y) :
    realLE realZero (realMul x y) :=
  realZero_le_realMul hx hy

/-- For finitely many disjoint measurable cells, a threshold times the mass of selected cells is
bounded by the weighted total. Only terms before `N` are constrained. -/
theorem IsOuterMeasureOn.finite_weighted_subfamily_le_partialSum
    {μ X f a c p N J r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hp : IsRealPartialSumSequence c p)
    (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ N, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ N, μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ N, realLE realZero (a ‘ i))
    (hCosts : ∀ i ∈ N, c ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hr : realLT realZero r) (hJN : J ⊆ N)
    (hThreshold : ∀ i ∈ J, realLE r (a ‘ i)) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ J)))) (p ‘ N) := by
  classical
  let E : V → V := fun n ↦ ⋃ˢ (f “ (J ∩ n))
  have : ℒₛₑₜ-function₁[V] E := by dsimp [E]; zdef
  have hMem {n x : V} (hn : n ⊆ (ω : V)) :
      x ∈ E n ↔ ∃ i ∈ J, i ∈ n ∧ x ∈ f ‘ i := by
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hi, hiA⟩ := mem_image_iff.mp hA
      obtain ⟨hiJ, hin⟩ := mem_inter_iff.mp hi
      exact ⟨i, hiJ, hin, (value_eq_of_kpair_mem hf hiA).symm ▸ hxA⟩
    · rintro ⟨i, hiJ, hin, hxi⟩
      obtain ⟨A, _, hiA⟩ := exists_of_mem_function hf i (hn i hin)
      exact mem_sUnion_iff.mpr ⟨A,
        mem_image_iff.mpr ⟨i, mem_inter_iff.mpr ⟨hiJ, hin⟩, hiA⟩,
        value_eq_of_kpair_mem hf hiA ▸ hxi⟩
  have hEZero : E 0 = ∅ := by
    ext x
    rw [zero_def, hMem (empty_subset (ω : V))]
    simp only [not_mem_empty, false_and, exists_false, and_false]
  have hBound : ∀ n ∈ (ω : V), n ⊆ N →
      μ ‘ (E n) ∈ (reals : V) ∧ IsOuterMeasureMeasurable μ X (E n) ∧
        realLE (realMul r (μ ‘ (E n))) (p ‘ n) := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N →
      μ ‘ (E n) ∈ (reals : V) ∧ IsOuterMeasureMeasurable μ X (E n) ∧
        realLE (realMul r (μ ‘ (E n))) (p ‘ n)) (by zdef)
    · intro _
      rw [hEZero, hμ.2.1, hp.2.2.1, realMul_zero_right hr.2.1]
      exact ⟨realZero_mem_reals, hμ.empty_measurable, realLE_refl realZero_mem_reals⟩
    · intro n hn ih hSucc
      have hnN : n ∈ N := hSucc n (mem_succ_self n)
      have hnSub : n ⊆ N := fun i hi ↦ hSucc i (mem_succ_iff.mpr (Or.inr hi))
      have hnω : n ⊆ (ω : V) := IsOrdinal.ω.transitive _ hn
      have hSuccω : succ n ⊆ (ω : V) := IsOrdinal.ω.transitive _ (ω_succ_closed hn)
      obtain ⟨hOldReal, hOldMeas, hOldBound⟩ := ih hnSub
      have hMassNonneg : realLE realZero (μ ‘ (f ‘ n)) :=
        (zero_extendedNonnegativeRealLE (hμ.value_mem (hMeas n hnN).1)).to_realLE
          (hFinite n hnN)
      have hCostNonneg : realLE realZero (c ‘ n) := by
        rw [hCosts n hnN]
        exact realZero_le_realMul_of_nonneg (hNonneg n hnN) hMassNonneg
      by_cases hnJ : n ∈ J
      · have hStep : E (succ n) = E n ∪ (f ‘ n) := by
          ext x
          rw [hMem hSuccω, mem_union_iff, hMem hnω]
          constructor
          · rintro ⟨i, hiJ, hiSucc, hxi⟩
            rcases mem_succ_iff.mp hiSucc with heq | hin
            · exact Or.inr (heq ▸ hxi)
            · exact Or.inl ⟨i, hiJ, hin, hxi⟩
          · rintro (⟨i, hiJ, hin, hxi⟩ | hxn)
            · exact ⟨i, hiJ, mem_succ_iff.mpr (Or.inr hin), hxi⟩
            · exact ⟨n, hnJ, mem_succ_self n, hxn⟩
        have hDis : E n ∩ (f ‘ n) = ∅ := by
          ext x
          constructor
          · intro hx
            obtain ⟨hxOld, hxn⟩ := mem_inter_iff.mp hx
            obtain ⟨i, _, hin, hxi⟩ := (hMem hnω).mp hxOld
            have hne : i ≠ n := fun heq ↦ mem_irrefl n (heq ▸ hin)
            have hxBad := mem_inter_iff.mpr ⟨hxi, hxn⟩
            rw [hDisjoint i (hnSub i hin) n hnN hne] at hxBad
            exact (not_mem_empty hxBad).elim
          · intro hx; exact (not_mem_empty hx).elim
        have hMassStep : μ ‘ (E (succ n)) = realAdd (μ ‘ (E n)) (μ ‘ (f ‘ n)) := by
          rw [hStep, hOldMeas.add_disjoint (hMeas n hnN).1 hDis,
            extendedNonnegativeRealAdd_eq_realAdd hOldReal (hFinite n hnN)]
        refine ⟨hMassStep.symm ▸ realAdd_mem_reals hOldReal (hFinite n hnN),
          hStep.symm ▸ hOldMeas.union hμ (hMeas n hnN), ?_⟩
        rw [hMassStep, realMul_distrib_right hr.2.1 hOldReal (hFinite n hnN),
          hp.2.2.2 n hn, hCosts n hnN]
        exact realLE_trans
          (realLE_add_right hOldBound (realMul_mem_reals hr.2.1 (hFinite n hnN)))
          (realLE_add_left
            (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))
            (realLE_mul_right_of_nonneg (hThreshold n hnJ) hMassNonneg))
      · have hStep : E (succ n) = E n := by
          ext x
          rw [hMem hSuccω, hMem hnω]
          constructor
          · rintro ⟨i, hiJ, hiSucc, hxi⟩
            rcases mem_succ_iff.mp hiSucc with heq | hin
            · exact (hnJ (heq ▸ hiJ)).elim
            · exact ⟨i, hiJ, hin, hxi⟩
          · rintro ⟨i, hiJ, hin, hxi⟩
            exact ⟨i, hiJ, mem_succ_iff.mpr (Or.inr hin), hxi⟩
        refine ⟨hStep.symm ▸ hOldReal, hStep.symm ▸ hOldMeas, ?_⟩
        rw [hStep, hp.2.2.2 n hn]
        apply realLE_trans hOldBound
        have hh := realLE_add_left
          (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)) hCostNonneg
        simpa only [realAdd_zero_right
          (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))] using hh
  have hInter : J ∩ N = J := by
    ext x
    exact ⟨fun hx ↦ (mem_inter_iff.mp hx).1, fun hx ↦ mem_inter_iff.mpr ⟨hx, hJN x hx⟩⟩
  simpa only [E, hInter] using (hBound N hN (subset_refl N)).2.2

/-- Elementary Markov inequality for a finite nonnegative simple function: the union of cells
with coefficient at least `r` has mass at most `total / r`. -/
theorem IsOuterMeasureOn.finite_simple_markov
    {μ X f a c p N r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hp : IsRealPartialSumSequence c p)
    (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ N, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ N, μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ N, realLE realZero (a ‘ i))
    (hCosts : ∀ i ∈ N, c ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hr : realLT realZero r) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ {i ∈ N; realLE r (a ‘ i)})))) (p ‘ N) :=
  hμ.finite_weighted_subfamily_le_partialSum hf hp hN hMeas hDisjoint hFinite hNonneg
    hCosts hr sep_subset (fun _ hi ↦ (mem_sep_iff.mp hi).2)

/-- Indexed-cost version of the finite weighted subfamily bound. -/
theorem IsOuterMeasureOn.finite_weighted_subfamily_le_indexedSum
    {μ X f a c N J r t : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ N, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ N, μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ N, realLE realZero (a ‘ i))
    (hCosts : ∀ i ∈ N, c ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hs : HasIndexedExtendedSum c N t)
    (hr : realLT realZero r) (hJN : J ⊆ N)
    (hThreshold : ∀ i ∈ J, realLE r (a ‘ i)) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ J)))) t := by
  classical
  let F : V → V := fun i ↦ if i ∈ N then c ‘ i else realZero
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ N ∧ z = c ‘ i) ∨ (i ∉ N ∧ z = realZero)) := by unfold realZero; zdef
    apply hd.of_iff
    intro v; change v 0 = F (v 1) ↔ _; dsimp [F]; split <;> simp_all
  have hMap : ∀ i ∈ (ω : V), F i ∈ (reals : V) := by
    intro i _; dsimp [F]; split
    · next hi => rw [hCosts i hi]; exact realMul_mem_reals (hNonneg i hi).2.1 (hFinite i hi)
    · exact realZero_mem_reals
  let b := graphOfDefinable (ω : V) reals F hFd
  have hb : b ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hFd hMap
  have hv (i : V) (hi : i ∈ (ω : V)) : b ‘ i = F i := value_graphOfDefinable hFd hMap hi
  have hPrefix (i : V) (hi : i ∈ N) : b ‘ i = c ‘ i := by
    simpa only [F, hi, ite_true] using hv i (IsOrdinal.ω.transitive _ hN _ hi)
  have hBNonneg : ∀ i ∈ (ω : V), realLE realZero (b ‘ i) := by
    intro i hi; rw [hv i hi]; dsimp [F]; split
    · next hiN =>
      rw [hCosts i hiN]
      exact realZero_le_realMul_of_nonneg (hNonneg i hiN)
        ((zero_extendedNonnegativeRealLE (hμ.value_mem (hMeas i hiN).1)).to_realLE
          (hFinite i hiN))
    · exact realLE_refl realZero_mem_reals
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hb
  have hIndexed := hp.prefix_to_indexed hBNonneg hN hs.1 (fun i hi ↦ (hPrefix i hi).symm)
  have hBound := hμ.finite_weighted_subfamily_le_partialSum hf hp hN hMeas hDisjoint
    hFinite hNonneg (fun i hi ↦ (hPrefix i hi).trans (hCosts i hi)) hr hJN hThreshold
  simpa only [hIndexed.unique hs] using hBound

/-- Finite simple-function Markov inequality with an indexed weighted cost. -/
theorem IsOuterMeasureOn.finite_simple_markov_indexed
    {μ X f a c N r t : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ N, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ N, ∀ j ∈ N, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ N, μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ N, realLE realZero (a ‘ i))
    (hCosts : ∀ i ∈ N, c ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hs : HasIndexedExtendedSum c N t) (hr : realLT realZero r) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ {i ∈ N; realLE r (a ‘ i)})))) t :=
  hμ.finite_weighted_subfamily_le_indexedSum hf hN hMeas hDisjoint hFinite hNonneg
    hCosts hs hr sep_subset (fun _ hi ↦ (mem_sep_iff.mp hi).2)

/-- Finite overlap accounting followed by elementary Markov. -/
theorem IsOuterMeasureOn.finite_matrix_weighted_subfamily_markov
    {μ X f a d q c p T P U Q K N J r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V))
    (hd : IsRealPartialSumSequence d q) (hc : IsRealPartialSumSequence c p)
    (hK : K ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ K, realLE realZero (a ‘ i))
    (hCellCosts : ∀ i ∈ K, d ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hRows : ∀ i ∈ K, IsRealPartialSumSequence (T ‘ i) (P ‘ i))
    (hCols : ∀ j ∈ N, IsRealPartialSumSequence (U ‘ j) (Q ‘ j))
    (hTranspose : ∀ i ∈ K, ∀ j ∈ N, (T ‘ i) ‘ j = (U ‘ j) ‘ i)
    (hRowTotals : ∀ i ∈ K, d ‘ i = (P ‘ i) ‘ N)
    (hColTotals : ∀ j ∈ N, c ‘ j = (Q ‘ j) ‘ K)
    (hr : realLT realZero r) (hJK : J ⊆ K)
    (hThreshold : ∀ i ∈ J, realLE r (a ‘ i)) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ J)))) (p ‘ N) := by
  have hAccounting := real_finite_sum_exchange hd hc hK hN
    hRows hCols hTranspose hRowTotals hColTotals
  have hBound := hμ.finite_weighted_subfamily_le_partialSum hf hd hK hMeas
    hDisjoint hFinite hNonneg hCellCosts hr hJK hThreshold
  simpa only [hAccounting] using hBound

/-- The threshold-selected form of finite matrix overlap accounting. -/
theorem IsOuterMeasureOn.finite_matrix_simple_markov
    {μ X f a d q c p T P U Q K N r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V))
    (hd : IsRealPartialSumSequence d q) (hc : IsRealPartialSumSequence c p)
    (hK : K ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ K, realLE realZero (a ‘ i))
    (hCellCosts : ∀ i ∈ K, d ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hRows : ∀ i ∈ K, IsRealPartialSumSequence (T ‘ i) (P ‘ i))
    (hCols : ∀ j ∈ N, IsRealPartialSumSequence (U ‘ j) (Q ‘ j))
    (hTranspose : ∀ i ∈ K, ∀ j ∈ N, (T ‘ i) ‘ j = (U ‘ j) ‘ i)
    (hRowTotals : ∀ i ∈ K, d ‘ i = (P ‘ i) ‘ N)
    (hColTotals : ∀ j ∈ N, c ‘ j = (Q ‘ j) ‘ K)
    (hr : realLT realZero r) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ {i ∈ K; realLE r (a ‘ i)})))) (p ‘ N) :=
  hμ.finite_matrix_weighted_subfamily_markov hf hd hc hK hN hMeas hDisjoint
    hFinite hNonneg hCellCosts hRows hCols hTranspose hRowTotals hColTotals hr
    sep_subset (fun _ hi ↦ (mem_sep_iff.mp hi).2)

/-- A finite-mass Markov estimate descends to an arbitrary subset of its selected support, without
requiring that subset to be measurable. -/
theorem IsOuterMeasureOn.realMass_mul_le_of_subset
    {μ X A C r t : V} (hμ : IsOuterMeasureOn μ X)
    (hA : A ⊆ X) (hC : C ⊆ X) (hAC : A ⊆ C)
    (hCR : μ ‘ C ∈ (reals : V)) (hr : realLT realZero r)
    (hBound : realLE (realMul r (μ ‘ C)) t) :
    μ ‘ A ∈ (reals : V) ∧ realLE (realMul r (μ ‘ A)) t := by
  have hMass := hμ.2.2.1 A hA C hC hAC
  exact ⟨hMass.finite_of_right_real hCR,
    realLE_trans (realLE_mul_left_of_pos hr (hMass.to_realLE hCR)) hBound⟩

/-! ### Countable weighted Markov inequality -/

/-- A finite union of finite-mass measurable sets is measurable and has finite mass. -/
theorem IsOuterMeasureOn.finite_measurable_sUnion_value_real
    {μ X H : V} (hμ : IsOuterMeasureOn μ X) (hH : IsFinite H)
    (hEach : ∀ A ∈ H, IsOuterMeasureMeasurable μ X A ∧ μ ‘ A ∈ (reals : V)) :
    IsOuterMeasureMeasurable μ X (⋃ˢ H) ∧ μ ‘ (⋃ˢ H) ∈ (reals : V) := by
  have h := finiteSet_induction
    (P := fun H : V ↦
      (∀ A ∈ H, IsOuterMeasureMeasurable μ X A ∧ μ ‘ A ∈ (reals : V)) →
        IsOuterMeasureMeasurable μ X (⋃ˢ H) ∧ μ ‘ (⋃ˢ H) ∈ (reals : V))
    (by zdef) (by
      intro _
      have he : ⋃ˢ (∅ : V) = ∅ := by ext x; simp
      rw [he, hμ.2.1]
      exact ⟨hμ.empty_measurable, realZero_mem_reals⟩) (by
      intro A H ih hEach
      obtain ⟨hAM, hAR⟩ := hEach A (mem_insert.mpr (Or.inl rfl))
      obtain ⟨hHM, hHR⟩ := ih (fun C hC ↦ hEach C (mem_insert.mpr (Or.inr hC)))
      rw [sUnion_insert]
      refine ⟨hAM.union hμ hHM, ?_⟩
      have hBound := hμ.2.2.2.1 A hAM.1 (⋃ˢ H) hHM.1
      rw [extendedNonnegativeRealAdd_eq_realAdd hAR hHR] at hBound
      exact hBound.finite_of_right_real (realAdd_mem_reals hAR hHR)) hH
  exact h hEach

/-- Countable elementary weighted Markov bound without countable choice. -/
theorem IsOuterMeasureOn.countable_weighted_subfamily_markov
    {μ X f a c s t J r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V))
    (hMeas : ∀ i ∈ (ω : V), IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V),
      i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ (ω : V), μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i))
    (hCosts : ∀ i ∈ (ω : V), c ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hs : HasExtendedNonnegativeSum c s) (ht : t ∈ (reals : V))
    (hBound : extendedNonnegativeRealLE s t)
    (hr : realLT realZero r) (hJ : J ⊆ (ω : V))
    (hThreshold : ∀ i ∈ J, realLE r (a ‘ i)) :
    μ ‘ (⋃ˢ (f “ J)) ∈ (reals : V) ∧
      realLE (μ ‘ (⋃ˢ (f “ J))) (realMul t (realInv r)) := by
  classical
  obtain ⟨q, hq, hSup⟩ := hs
  have hcR : c ∈ (reals : V) ^ (ω : V) := by
    apply mem_function.intro
    · intro z hz
      obtain ⟨i, hi, y, _, rfl⟩ :=
        mem_prod_iff.mp (subset_prod_of_mem_function hq.1 z hz)
      have hVal := value_eq_of_kpair_mem hq.1 hz
      have hReal : c ‘ i ∈ (reals : V) := by
        rw [hCosts i hi]
        exact realMul_mem_reals (hNonneg i hi).2.1 (hFinite i hi)
      exact kpair_mem_iff.mpr ⟨hi, hVal ▸ hReal⟩
    · exact exists_unique_of_mem_function hq.1
  have hcNonneg : ∀ i ∈ (ω : V), realLE realZero (c ‘ i) := by
    intro i hi
    rw [hCosts i hi]
    exact realZero_le_realMul_of_nonneg (hNonneg i hi)
      ((zero_extendedNonnegativeRealLE (hμ.value_mem (hMeas i hi).1)).to_realLE
        (hFinite i hi))
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hcR
  have hPQ := (hp.to_extended_partial hcNonneg).unique hq
  rw [← hPQ] at hSup
  have hpBound : ∀ n ∈ (ω : V), realLE (p ‘ n) t := fun n hn ↦
    (extendedNonnegativeRealLE_trans (hSup.1.2 _ (value_mem_range hp.2.1 hn)) hBound).to_realLE ht
  let E : V → V := fun n ↦ ⋃ˢ (f “ (J ∩ n))
  have hEd : ℒₛₑₜ-function₁[V] E := by dsimp [E]; zdef
  have hMem {n x : V} (hn : n ⊆ (ω : V)) :
      x ∈ E n ↔ ∃ i ∈ J, i ∈ n ∧ x ∈ f ‘ i := by
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hi, hiA⟩ := mem_image_iff.mp hA
      obtain ⟨hiJ, hin⟩ := mem_inter_iff.mp hi
      exact ⟨i, hiJ, hin, (value_eq_of_kpair_mem hf hiA).symm ▸ hxA⟩
    · rintro ⟨i, hiJ, hin, hxi⟩
      obtain ⟨A, _, hiA⟩ := exists_of_mem_function hf i (hn i hin)
      exact mem_sUnion_iff.mpr ⟨A,
        mem_image_iff.mpr ⟨i, mem_inter_iff.mpr ⟨hiJ, hin⟩, hiA⟩,
        value_eq_of_kpair_mem hf hiA ▸ hxi⟩
  have hEMass : ∀ n ∈ (ω : V),
      IsOuterMeasureMeasurable μ X (E n) ∧ μ ‘ (E n) ∈ (reals : V) := by
    intro n hn
    have hIFinite : IsFinite (J ∩ n) := (IsFinite.of_mem_ω hn).of_subset
      (fun i hi ↦ (mem_inter_iff.mp hi).2)
    apply hμ.finite_measurable_sUnion_value_real
      (hIFinite.image_of_mem_function hf (fun i hi ↦ hJ i (mem_inter_iff.mp hi).1))
    intro A hA
    obtain ⟨i, hi, hiA⟩ := mem_image_iff.mp hA
    have hiω := hJ i (mem_inter_iff.mp hi).1
    exact value_eq_of_kpair_mem hf hiA ▸ ⟨hMeas i hiω, hFinite i hiω⟩
  have hgMap : ∀ n ∈ (ω : V), E n ∈ ℘ X := fun n hn ↦ mem_power_iff.mpr (hEMass n hn).1.1
  let g := graphOfDefinable (ω : V) (℘ X) E hEd
  have hg : g ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hEd hgMap
  have hEV (n : V) (hn : n ∈ (ω : V)) : g ‘ n = E n := value_graphOfDefinable hEd hgMap hn
  have hUnion : ⋃ˢ (range g) = ⋃ˢ (f “ J) := by
    ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
      have hn := (mem_of_mem_functions hg hnA).1
      have hxE : x ∈ E n := by rw [← hEV n hn, value_eq_of_kpair_mem hg hnA]; exact hxA
      obtain ⟨i, hiJ, _, hxi⟩ := (hMem (IsOrdinal.ω.transitive _ hn)).mp hxE
      obtain ⟨C, _, hiC⟩ := exists_of_mem_function hf i (hJ i hiJ)
      exact mem_sUnion_iff.mpr ⟨C, mem_image_iff.mpr ⟨i, hiJ, hiC⟩,
        value_eq_of_kpair_mem hf hiC ▸ hxi⟩
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiJ, hiA⟩ := mem_image_iff.mp hA
      have hi := hJ i hiJ
      have hsi := ω_succ_closed hi
      have hxE : x ∈ E (succ i) := (hMem (IsOrdinal.ω.transitive _ hsi)).mpr
        ⟨i, hiJ, mem_succ_self i, (value_eq_of_kpair_mem hf hiA).symm ▸ hxA⟩
      exact mem_sUnion_iff.mpr ⟨g ‘ (succ i), value_mem_range hg hsi, (hEV (succ i) hsi).symm ▸ hxE⟩
  have hInv := realInv_pos hr
  have hrNe : r ≠ realZero := real_ne_zero_of_pos hr
  have htNonneg : realLE realZero t :=
    (zero_extendedNonnegativeRealLE hBound.2.1).to_realLE ht
  have huR := realMul_mem_reals ht hInv.2.1
  have huNonneg := realZero_le_realMul_of_nonneg htNonneg (realLE_of_realLT hInv)
  have hPrefix : ∀ n ∈ (ω : V),
      extendedNonnegativeRealLE (μ ‘ (g ‘ n)) (realMul t (realInv r)) := by
    intro n hn
    have hnω := IsOrdinal.ω.transitive _ hn
    have hFiniteBound := hμ.finite_weighted_subfamily_le_partialSum hf hp hn
      (fun i hi ↦ hMeas i (hnω i hi))
      (fun i hi j hj ↦ hDisjoint i (hnω i hi) j (hnω j hj))
      (fun i hi ↦ hFinite i (hnω i hi))
      (fun i hi ↦ hNonneg i (hnω i hi))
      (fun i hi ↦ hCosts i (hnω i hi)) hr
      (fun i hi ↦ (mem_inter_iff.mp hi).2)
      (fun i hi ↦ hThreshold i (mem_inter_iff.mp hi).1)
    have hRaw : realLE (realMul r (μ ‘ (E n))) t := realLE_trans hFiniteBound (hpBound n hn)
    have hDiv := realLE_mul_left_of_pos hInv hRaw
    rw [← realMul_assoc hInv.2.1 hr.2.1 (hEMass n hn).2,
      realMul_inv_left hr.2.1 hrNe, realMul_one_left (hEMass n hn).2,
      realMul_comm hInv.2.1 ht] at hDiv
    rw [hEV n hn]
    exact ⟨hμ.value_mem (hEMass n hn).1.1,
      mem_extendedNonnegativeReals.mpr (Or.inr huNonneg), hDiv.2.2⟩
  have hTotal := hμ.increasingUnion_le_of_upper_bound hg
    (fun n hn ↦ (hEV n hn).symm ▸ (hEMass n hn).1) (fun n hn m hm hnm x hx ↦ by
      rw [hEV n hn] at hx; rw [hEV m hm]
      obtain ⟨i, hiJ, hin, hxi⟩ := (hMem (IsOrdinal.ω.transitive _ hn)).mp hx
      exact (hMem (IsOrdinal.ω.transitive _ hm)).mpr
        ⟨i, hiJ, (IsOrdinal.nat hm).transitive _ hnm _ hin, hxi⟩)
    (mem_extendedNonnegativeReals.mpr (Or.inr huNonneg)) hPrefix
  rw [hUnion] at hTotal
  exact ⟨hTotal.finite_of_right_real huR, hTotal.to_realLE huR⟩

/-- Threshold-selected version of the countable weighted Markov inequality. -/
theorem IsOuterMeasureOn.countable_simple_markov
    {μ X f a c s t r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V))
    (hMeas : ∀ i ∈ (ω : V), IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V),
      i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ (ω : V), μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i))
    (hCosts : ∀ i ∈ (ω : V), c ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hs : HasExtendedNonnegativeSum c s) (ht : t ∈ (reals : V))
    (hBound : extendedNonnegativeRealLE s t) (hr : realLT realZero r) :
    μ ‘ (⋃ˢ (f “ {i ∈ (ω : V); realLE r (a ‘ i)})) ∈ (reals : V) ∧
      realLE (μ ‘ (⋃ˢ (f “ {i ∈ (ω : V); realLE r (a ‘ i)})))
        (realMul t (realInv r)) :=
  hμ.countable_weighted_subfamily_markov hf hMeas hDisjoint hFinite hNonneg hCosts
    hs ht hBound hr sep_subset (fun _ hi ↦ (mem_sep_iff.mp hi).2)

/-! ### Finite-grid cost accounting and profile upper bounds -/

/-- A nonnegative finite prefix has a nonnegative real running sum, without any condition on the
unused tail. -/
theorem IsRealPartialSumSequence.prefix_nonnegative_sum {a p N : V}
    (hp : IsRealPartialSumSequence a p) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, realLE realZero (a ‘ i)) : realLE realZero (p ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → realLE realZero (p ‘ n) := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → realLE realZero (p ‘ n))
      (by unfold realZero; zdef)
    · intro _; rw [hp.2.2.1]; exact realLE_refl realZero_mem_reals
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hnSub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hp.2.2.2 n hn]
      have hh := realLE_trans (realLE_add_right (ih hnSub) realZero_mem_reals)
        (realLE_add_left
          (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))
          (hTerms n hnN))
      simpa only [realAdd_zero_right realZero_mem_reals] using hh
  exact h N hN (subset_refl N)

/-- Simultaneously construct real running sums for a finite definable family of sequences. -/
theorem exists_realPartialSumSequence_family_on_finite
    {I : V} {F : V → V → V} (hI : IsFinite I)
    (hF : ℒₛₑₜ-function₂[V] F)
    (hReal : ∀ i ∈ I, ∀ j ∈ (ω : V), F i j ∈ (reals : V)) :
    ∃ T P, T ∈ ((reals : V) ^ (ω : V)) ^ I ∧
      P ∈ ((reals : V) ^ (ω : V)) ^ I ∧
      (∀ i ∈ I, IsRealPartialSumSequence (T ‘ i) (P ‘ i)) ∧
      (∀ i ∈ I, ∀ j ∈ (ω : V), (T ‘ i) ‘ j = F i j) := by
  have : ℒₛₑₜ-function₂[V] F := hF
  let S : V := (reals : V) ^ (ω : V)
  let R : V → V → Prop := fun i z ↦
    IsRealPartialSumSequence (kpair.π₁ z) (kpair.π₂ z) ∧
      ∀ j ∈ (ω : V), (kpair.π₁ z) ‘ j = F i j
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; zdef
  obtain ⟨Z, hZ, hSpec⟩ := exists_function_on_finite_of_definableRelation
    (Y := S ×ˢ S) hI hR (by
      intro i hi
      have hFi : ℒₛₑₜ-function₁[V] (F i) := by zdef
      let b := graphOfDefinable (ω : V) reals (F i) hFi
      have hb : b ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hFi (hReal i hi)
      obtain ⟨p, hp⟩ := exists_realPartialSumSequence hb
      refine ⟨⟨b, p⟩ₖ, kpair_mem_iff.mpr ⟨hb, hp.2.1⟩, ?_⟩
      dsimp [R]
      simp only [kpair.π₁_kpair, kpair.π₂_kpair]
      exact ⟨hp, fun j hj ↦ value_graphOfDefinable hFi (hReal i hi) hj⟩)
  have hProjReal (i : V) (hi : i ∈ I) :
      kpair.π₁ (Z ‘ i) ∈ S ∧ kpair.π₂ (Z ‘ i) ∈ S := by
    obtain ⟨x, hx, y, hy, he⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function hZ _ (value_mem_range hZ hi))
    rw [he, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨hx, hy⟩
  have hTDef : ℒₛₑₜ-function₁[V] (fun i ↦ kpair.π₁ (Z ‘ i)) := by zdef
  have hPDef : ℒₛₑₜ-function₁[V] (fun i ↦ kpair.π₂ (Z ‘ i)) := by zdef
  let T := graphOfDefinable I S (fun i ↦ kpair.π₁ (Z ‘ i)) hTDef
  let P := graphOfDefinable I S (fun i ↦ kpair.π₂ (Z ‘ i)) hPDef
  have hT : T ∈ S ^ I := graphOfDefinable_mem_function hTDef (fun i hi ↦ (hProjReal i hi).1)
  have hP : P ∈ S ^ I := graphOfDefinable_mem_function hPDef (fun i hi ↦ (hProjReal i hi).2)
  have hTV i hi : T ‘ i = kpair.π₁ (Z ‘ i) :=
    value_graphOfDefinable hTDef (fun i hi ↦ (hProjReal i hi).1) hi
  have hPV i hi : P ‘ i = kpair.π₂ (Z ‘ i) :=
    value_graphOfDefinable hPDef (fun i hi ↦ (hProjReal i hi).2) hi
  refine ⟨T, P, hT, hP, fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
  · rw [hTV i hi, hPV i hi]; exact (hSpec i hi).1
  · rw [hTV i hi]; exact (hSpec i hi).2 j hj

/-- The finite mass of a selected disjoint family is an ordinary real prefix sum of the selected
cell masses, padded by zero. -/
theorem IsOuterMeasureOn.exists_partialSum_of_finite_disjoint_subfamily
    {μ X f K J : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hK : K ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V)) (hJK : J ⊆ K) :
    ∃ b p, IsRealPartialSumSequence b p ∧
      (∀ i ∈ (ω : V), b ‘ i =
        @ite _ (i ∈ J) (Classical.propDecidable _) (μ ‘ (f ‘ i)) realZero) ∧
      p ‘ K = μ ‘ (⋃ˢ (f “ J)) := by
  classical
  let F : V → V := fun i ↦ if i ∈ J then f ‘ i else ∅
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ J ∧ z = f ‘ i) ∨ (i ∉ J ∧ z = ∅)) := by zdef
    apply hd.of_iff
    intro v; change v 0 = F (v 1) ↔ _; dsimp [F]; split <;> simp_all
  have hgMap : ∀ i ∈ (ω : V), F i ∈ ℘ X := by
    intro i hi; dsimp [F]; split
    · exact range_subset_of_mem_function hf _ (value_mem_range hf hi)
    · exact mem_power_iff.mpr (empty_subset X)
  let g := graphOfDefinable (ω : V) (℘ X) F hFd
  have hg : g ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hFd hgMap
  have hGV i hi : g ‘ i = F i := value_graphOfDefinable hFd hgMap hi
  have hGM : ∀ i ∈ (ω : V), IsOuterMeasureMeasurable μ X (g ‘ i) := by
    intro i hi; rw [hGV i hi]; dsimp [F]; split
    · next hiJ => exact hMeas i (hJK i hiJ)
    · exact hμ.empty_measurable
  have hGR : ∀ i ∈ (ω : V), μ ‘ (g ‘ i) ∈ (reals : V) := by
    intro i hi; rw [hGV i hi]; dsimp [F]; split
    · next hiJ => exact hFinite i (hJK i hiJ)
    · rw [hμ.2.1]; exact realZero_mem_reals
  have hGD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅ := by
    intro i hi j hj hne
    rw [hGV i hi, hGV j hj]
    by_cases hiJ : i ∈ J <;> by_cases hjJ : j ∈ J
    · simpa only [F, hiJ, hjJ, ite_true] using hDisjoint i (hJK i hiJ) j (hJK j hjJ) hne
    · simp only [F, hiJ, hjJ, ite_true, ite_false, inter_empty]
    · simp only [F, hiJ, hjJ, ite_true, ite_false, empty_inter]
    · simp only [F, hiJ, hjJ, ite_false, empty_inter]
  have hbDef : ℒₛₑₜ-function₁[V] (fun i ↦ μ ‘ (g ‘ i)) := by zdef
  let b := graphOfDefinable (ω : V) reals (fun i ↦ μ ‘ (g ‘ i)) hbDef
  have hb : b ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hbDef hGR
  have hBV i hi : b ‘ i = μ ‘ (g ‘ i) := value_graphOfDefinable hbDef hGR hi
  have hBNonneg : ∀ i ∈ (ω : V), realLE realZero (b ‘ i) := fun i hi ↦ by
    rw [hBV i hi]
    exact (zero_extendedNonnegativeRealLE (hμ.value_mem (hGM i hi).1)).to_realLE (hGR i hi)
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence hb
  have hUnion : subsetSequencePartialUnion X g K = ⋃ˢ (f “ J) := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, i, hiK, hxi⟩ := mem_subsetSequencePartialUnion.mp hx
      have hiω := IsOrdinal.ω.transitive _ hK _ hiK
      rw [hGV i hiω] at hxi
      by_cases hiJ : i ∈ J
      · have hxf : x ∈ f ‘ i := by simpa only [F, hiJ, ite_true] using hxi
        obtain ⟨A, _, hiA⟩ := exists_of_mem_function hf i hiω
        exact mem_sUnion_iff.mpr ⟨A, mem_image_iff.mpr ⟨i, hiJ, hiA⟩,
          value_eq_of_kpair_mem hf hiA ▸ hxf⟩
      · have hxe : x ∈ (∅ : V) := by simpa only [F, hiJ, ite_false] using hxi
        exact (not_mem_empty hxe).elim
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiJ, hiA⟩ := mem_image_iff.mp hA
      have hiK := hJK i hiJ
      have hiω := IsOrdinal.ω.transitive _ hK _ hiK
      have hxf : x ∈ f ‘ i := (value_eq_of_kpair_mem hf hiA).symm ▸ hxA
      have hxi : x ∈ g ‘ i := by rw [hGV i hiω]; simpa only [F, hiJ, ite_true] using hxf
      exact mem_subsetSequencePartialUnion.mpr ⟨(hGM i hiω).1 x hxi, i, hiK, hxi⟩
  refine ⟨b, p, hp, ?_, ?_⟩
  · intro i hi
    rw [hBV i hi, hGV i hi]
    dsimp [F]
    split <;> simp_all only [hμ.2.1]
  · rw [← hUnion]
    exact hμ.partialSum_eq_partialUnion hGM hGD (hp.to_extended_partial hBNonneg) hBV K hK

/-- Zero-padded incident column cost, as a definable internal operation. -/
noncomputable def finiteGridColumnEntry (R K w μ f j i : V) : V :=
  @ite _ (i ∈ K ∧ ⟨i, j⟩ₖ ∈ R) (Classical.propDecidable _)
    (realMul (w ‘ j) (μ ‘ (f ‘ i))) realZero

instance finiteGridColumnEntry.definable (R K w μ f : V) :
    ℒₛₑₜ-function₂[V] (finiteGridColumnEntry R K w μ f) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun z j i ↦
    ((i ∈ K ∧ ⟨i, j⟩ₖ ∈ R) ∧ z = realMul (w ‘ j) (μ ‘ (f ‘ i))) ∨
    (¬ (i ∈ K ∧ ⟨i, j⟩ₖ ∈ R) ∧ z = realZero)) := by unfold realZero; zdef
  apply hd.of_iff
  intro v
  change v 0 = finiteGridColumnEntry R K w μ f (v 1) (v 2) ↔ _
  unfold finiteGridColumnEntry
  split <;> simp_all

/-- Zero-padded weighted cell cost, as a definable internal operation. -/
noncomputable def finiteGridCellCostEntry (K a μ f i : V) : V :=
  @ite _ (i ∈ K) (Classical.propDecidable _) (realMul (a ‘ i) (μ ‘ (f ‘ i))) realZero

instance finiteGridCellCostEntry.definable (K a μ f : V) :
    ℒₛₑₜ-function₁[V] (finiteGridCellCostEntry K a μ f) := by
  have hd : ℒₛₑₜ-relation[V] (fun z i ↦
    (i ∈ K ∧ z = realMul (a ‘ i) (μ ‘ (f ‘ i))) ∨
    (i ∉ K ∧ z = realZero)) := by unfold realZero; zdef
  apply hd.of_iff
  intro v
  change v 0 = finiteGridCellCostEntry K a μ f (v 1) ↔ _
  unfold finiteGridCellCostEntry
  split <;> simp_all

/-- Scaled row entries used in finite-grid accounting. -/
noncomputable def finiteGridRowEntry (T μ f i j : V) : V := realMul ((T ‘ i) ‘ j) (μ ‘ (f ‘ i))

instance finiteGridRowEntry.definable (T μ f : V) :
    ℒₛₑₜ-function₂[V] (finiteGridRowEntry T μ f) := by
  unfold finiteGridRowEntry; zdef

/-- A column of the automatically constructed grid cost matrix sums to weight times support mass,
by finite disjoint additivity and scaling. -/
theorem IsOuterMeasureOn.finite_grid_column_sum
    {μ X f R K w g j b q : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hK : K ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ l ∈ K, i ≠ l → (f ‘ i) ∩ (f ‘ l) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V))
    (hw : w ‘ j ∈ (reals : V)) (hb : IsRealPartialSumSequence b q)
    (hTerms : ∀ i ∈ K, b ‘ i = finiteGridColumnEntry R K w μ f j i)
    (hSupport : g ‘ j = ⋃ˢ (f “ {i ∈ K ; ⟨i, j⟩ₖ ∈ R})) :
    q ‘ K = realMul (w ‘ j) (μ ‘ (g ‘ j)) := by
  classical
  obtain ⟨d, s, hd, hMassTerms, hMass⟩ :=
    hμ.exists_partialSum_of_finite_disjoint_subfamily hf hK hMeas hDisjoint hFinite
      (J := {i ∈ K ; ⟨i, j⟩ₖ ∈ R}) sep_subset
  have hScale := hd.prefix_scale hb hK hw (by
    intro i hi
    rw [hTerms i hi, hMassTerms i (IsOrdinal.ω.transitive _ hK _ hi)]
    by_cases hInc : ⟨i, j⟩ₖ ∈ R
    · have hSel : i ∈ {i ∈ K ; ⟨i, j⟩ₖ ∈ R} := mem_sep_iff.mpr ⟨hi, hInc⟩
      simp only [finiteGridColumnEntry, hi, hInc, hSel, and_self, ite_true]
    · have hSel : i ∉ {i ∈ K ; ⟨i, j⟩ₖ ∈ R} := fun h ↦ hInc (mem_sep_iff.mp h).2
      simp only [finiteGridColumnEntry, hInc, hSel, and_false, ite_false, realMul_zero_right hw])
  rw [hMass, ← hSupport] at hScale
  exact hScale

/-- Automatic finite-grid cost accounting. -/
theorem IsOuterMeasureOn.exists_finite_grid_cost_accounting
    {μ X f g w a c p T P R K N : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hc : IsRealPartialSumSequence c p)
    (hK : K ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V))
    (hWeightNonneg : ∀ j ∈ N, realLE realZero (w ‘ j))
    (hRows : ∀ i ∈ K, IsRealPartialSumSequence (T ‘ i) (P ‘ i))
    (hEntries : ∀ i ∈ K, ∀ j ∈ N,
      (T ‘ i) ‘ j = @ite _ (⟨i, j⟩ₖ ∈ R) (Classical.propDecidable _) (w ‘ j) realZero)
    (hTotals : ∀ i ∈ K, a ‘ i = (P ‘ i) ‘ N)
    (hSupports : ∀ j ∈ N, g ‘ j = ⋃ˢ (f “ {i ∈ K ; ⟨i, j⟩ₖ ∈ R}))
    (hCosts : ∀ j ∈ N, c ‘ j = realMul (w ‘ j) (μ ‘ (g ‘ j))) :
    ∃ d q, IsRealPartialSumSequence d q ∧
      (∀ i ∈ K, d ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i))) ∧ q ‘ K = p ‘ N := by
  classical
  have hKω := IsOrdinal.ω.transitive _ hK
  have hNω := IsOrdinal.ω.transitive _ hN
  have hCoeffReal : ∀ i ∈ K, a ‘ i ∈ (reals : V) := fun i hi ↦ by
    rw [hTotals i hi]
    exact range_subset_of_mem_function (hRows i hi).2.1 _
      (value_mem_range (hRows i hi).2.1 hN)
  obtain ⟨M, S, _, _, hRowPS, hRowVal⟩ :=
    exists_realPartialSumSequence_family_on_finite (IsFinite.of_mem_ω hK)
      (finiteGridRowEntry.definable T μ f) (fun i hi j hj ↦
        realMul_mem_reals (range_subset_of_mem_function (hRows i hi).1 _
          (value_mem_range (hRows i hi).1 hj)) (hFinite i hi))
  let C := finiteGridColumnEntry R K w μ f
  have hCF : ℒₛₑₜ-function₂[V] C := finiteGridColumnEntry.definable R K w μ f
  obtain ⟨U, Q, _, _, hColPS, hColVal⟩ :=
    exists_realPartialSumSequence_family_on_finite (IsFinite.of_mem_ω hN) hCF (by
      intro j hj i _
      dsimp [C, finiteGridColumnEntry]; split
      · next hInc => exact realMul_mem_reals (hWeightNonneg j hj).2.1 (hFinite i hInc.1)
      · exact realZero_mem_reals)
  let D := finiteGridCellCostEntry K a μ f
  have hDF : ℒₛₑₜ-function₁[V] D := finiteGridCellCostEntry.definable K a μ f
  have hDMap : ∀ i ∈ (ω : V), D i ∈ (reals : V) := by
    intro i _; dsimp [D, finiteGridCellCostEntry]; split
    · next hi => exact realMul_mem_reals (hCoeffReal i hi) (hFinite i hi)
    · exact realZero_mem_reals
  let d := graphOfDefinable (ω : V) reals D hDF
  have hd : d ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hDF hDMap
  have hDVal i hi : d ‘ i = D i := value_graphOfDefinable hDF hDMap hi
  have hCellCosts : ∀ i ∈ K, d ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)) := fun i hi ↦ by
    simpa only [D, finiteGridCellCostEntry, hi, ite_true] using hDVal i (hKω i hi)
  obtain ⟨q, hq⟩ := exists_realPartialSumSequence hd
  have hRowTotals : ∀ i ∈ K, d ‘ i = (S ‘ i) ‘ N := by
    intro i hi
    have hScale := (hRows i hi).prefix_scale_right (hRowPS i hi) hN
      (hFinite i hi) (fun j hj ↦ hRowVal i hi j (hNω j hj))
    rw [← hTotals i hi] at hScale
    exact (hCellCosts i hi).trans hScale.symm
  have hTranspose : ∀ i ∈ K, ∀ j ∈ N, (M ‘ i) ‘ j = (U ‘ j) ‘ i := by
    intro i hi j hj
    rw [hRowVal i hi j (hNω j hj), hColVal j hj i (hKω i hi)]
    unfold finiteGridRowEntry
    rw [hEntries i hi j hj]
    by_cases hInc : ⟨i, j⟩ₖ ∈ R
    · simp only [C, finiteGridColumnEntry, hi, hInc, and_self, ite_true]
    · simp only [C, finiteGridColumnEntry, hInc, and_false, ite_false,
        realMul_zero_left (hFinite i hi)]
  have hColTotals : ∀ j ∈ N, c ‘ j = (Q ‘ j) ‘ K := by
    intro j hj
    have hScale := hμ.finite_grid_column_sum hf hK hMeas hDisjoint hFinite
      (hWeightNonneg j hj).2.1 (hColPS j hj)
      (fun i hi ↦ hColVal j hj i (hKω i hi)) (hSupports j hj)
    exact (hCosts j hj).trans hScale.symm
  exact ⟨d, q, hq, hCellCosts,
    real_finite_sum_exchange hq hc hK hN hRowPS hColPS hTranspose hRowTotals hColTotals⟩

/-- Automatic finite-grid accounting followed by the elementary finite weighted Markov estimate. -/
theorem IsOuterMeasureOn.finite_grid_weighted_subfamily_markov
    {μ X f g w a c p T P R K N J r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hc : IsRealPartialSumSequence c p)
    (hK : K ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V))
    (hWeightNonneg : ∀ j ∈ N, realLE realZero (w ‘ j))
    (hRows : ∀ i ∈ K, IsRealPartialSumSequence (T ‘ i) (P ‘ i))
    (hEntries : ∀ i ∈ K, ∀ j ∈ N,
      (T ‘ i) ‘ j = @ite _ (⟨i, j⟩ₖ ∈ R) (Classical.propDecidable _) (w ‘ j) realZero)
    (hTotals : ∀ i ∈ K, a ‘ i = (P ‘ i) ‘ N)
    (hSupports : ∀ j ∈ N, g ‘ j = ⋃ˢ (f “ {i ∈ K ; ⟨i, j⟩ₖ ∈ R}))
    (hCosts : ∀ j ∈ N, c ‘ j = realMul (w ‘ j) (μ ‘ (g ‘ j)))
    (hr : realLT realZero r) (hJK : J ⊆ K)
    (hThreshold : ∀ i ∈ J, realLE r (a ‘ i)) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ J)))) (p ‘ N) := by
  classical
  obtain ⟨d, q, hq, hCellCosts, hAccounting⟩ :=
    hμ.exists_finite_grid_cost_accounting hf hc hK hN hMeas hDisjoint hFinite
      hWeightNonneg hRows hEntries hTotals hSupports hCosts
  have hCoeffNonneg : ∀ i ∈ K, realLE realZero (a ‘ i) := by
    intro i hi
    rw [hTotals i hi]
    apply (hRows i hi).prefix_nonnegative_sum hN
    intro j hj
    rw [hEntries i hi j hj]
    split
    · exact hWeightNonneg j hj
    · exact realLE_refl realZero_mem_reals
  have hBound := hμ.finite_weighted_subfamily_le_partialSum hf hq hK hMeas
    hDisjoint hFinite hCoeffNonneg hCellCosts hr hJK hThreshold
  simpa only [hAccounting] using hBound

/-- Threshold-selected version of automatic finite-grid Markov accounting. -/
theorem IsOuterMeasureOn.finite_grid_simple_markov
    {μ X f g w a c p T P R K N r : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hc : IsRealPartialSumSequence c p)
    (hK : K ∈ (ω : V)) (hN : N ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V))
    (hWeightNonneg : ∀ j ∈ N, realLE realZero (w ‘ j))
    (hRows : ∀ i ∈ K, IsRealPartialSumSequence (T ‘ i) (P ‘ i))
    (hEntries : ∀ i ∈ K, ∀ j ∈ N,
      (T ‘ i) ‘ j = @ite _ (⟨i, j⟩ₖ ∈ R) (Classical.propDecidable _) (w ‘ j) realZero)
    (hTotals : ∀ i ∈ K, a ‘ i = (P ‘ i) ‘ N)
    (hSupports : ∀ j ∈ N, g ‘ j = ⋃ˢ (f “ {i ∈ K ; ⟨i, j⟩ₖ ∈ R}))
    (hCosts : ∀ j ∈ N, c ‘ j = realMul (w ‘ j) (μ ‘ (g ‘ j)))
    (hr : realLT realZero r) :
    realLE (realMul r (μ ‘ (⋃ˢ (f “ {i ∈ K; realLE r (a ‘ i)})))) (p ‘ N) :=
  hμ.finite_grid_weighted_subfamily_markov hf hc hK hN hMeas hDisjoint hFinite
    hWeightNonneg hRows hEntries hTotals hSupports hCosts hr sep_subset
    (fun _ hi ↦ (mem_sep_iff.mp hi).2)

/-- Termwise comparison of ordinary real finite prefixes. -/
theorem IsRealPartialSumSequence.prefix_mono {a b p q N : V}
    (hp : IsRealPartialSumSequence a p) (hq : IsRealPartialSumSequence b q)
    (hN : N ∈ (ω : V)) (hTerms : ∀ i ∈ N, realLE (a ‘ i) (b ‘ i)) :
    realLE (p ‘ N) (q ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → realLE (p ‘ n) (q ‘ n) := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → realLE (p ‘ n) (q ‘ n)) (by zdef)
    · intro _; rw [hp.2.2.1, hq.2.2.1]; exact realLE_refl realZero_mem_reals
    · intro n hn ih hSub
      have hnN : n ∈ N := hSub n (mem_succ_self n)
      have hnSub : n ⊆ N := fun i hi ↦ hSub i (mem_succ_iff.mpr (Or.inr hi))
      rw [hp.2.2.2 n hn, hq.2.2.2 n hn]
      exact realLE_trans
        (realLE_add_right (ih hnSub)
          (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)))
        (realLE_add_left
          (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn))
          (hTerms n hnN))
  exact h N hN (subset_refl N)

/-- Scaling an internally given sequence needs only definable graph construction and recursion. -/
theorem exists_realScaledPartialSumSequence {a p ρ : V}
    (hp : IsRealPartialSumSequence a p) (hρ : ρ ∈ (reals : V)) :
    ∃ b q, IsRealPartialSumSequence b q ∧
      (∀ i ∈ (ω : V), b ‘ i = realMul ρ (a ‘ i)) ∧
      ∀ n ∈ (ω : V), q ‘ n = realMul ρ (p ‘ n) := by
  have hbDef : ℒₛₑₜ-function₁[V] (fun i ↦ realMul ρ (a ‘ i)) := by zdef
  have hbMap : ∀ i ∈ (ω : V), realMul ρ (a ‘ i) ∈ (reals : V) := fun i hi ↦
    realMul_mem_reals hρ (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hi))
  let b := graphOfDefinable (ω : V) reals (fun i ↦ realMul ρ (a ‘ i)) hbDef
  have hb : b ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hbDef hbMap
  have hVal i hi : b ‘ i = realMul ρ (a ‘ i) := value_graphOfDefinable hbDef hbMap hi
  obtain ⟨q, hq⟩ := exists_realPartialSumSequence hb
  exact ⟨b, q, hq, hVal, fun n hn ↦ hp.prefix_scale hq hn hρ
    (fun i hi ↦ hVal i (IsOrdinal.ω.transitive _ hn _ hi))⟩

/-- A finite termwise upper bound by two scaled sequences gives the corresponding bound on their
running sums. -/
theorem IsRealPartialSumSequence.prefix_two_scale_le {d q b p c s N ρ σ : V}
    (hq : IsRealPartialSumSequence d q) (hp : IsRealPartialSumSequence b p)
    (hs : IsRealPartialSumSequence c s) (hN : N ∈ (ω : V))
    (hρ : ρ ∈ (reals : V)) (hσ : σ ∈ (reals : V))
    (hTerms : ∀ i ∈ N, realLE (d ‘ i)
      (realAdd (realMul ρ (b ‘ i)) (realMul σ (c ‘ i)))) :
    realLE (q ‘ N) (realAdd (realMul ρ (p ‘ N)) (realMul σ (s ‘ N))) := by
  obtain ⟨u, t, ht, hUVal, hTVal⟩ := exists_realScaledPartialSumSequence hp hρ
  obtain ⟨v, z, hz, hVVal, hZVal⟩ := exists_realScaledPartialSumSequence hs hσ
  have hwDef : ℒₛₑₜ-function₁[V] (fun i ↦ realAdd (u ‘ i) (v ‘ i)) := by zdef
  have hwMap : ∀ i ∈ (ω : V), realAdd (u ‘ i) (v ‘ i) ∈ (reals : V) := fun i hi ↦
    realAdd_mem_reals
      (range_subset_of_mem_function ht.1 _ (value_mem_range ht.1 hi))
      (range_subset_of_mem_function hz.1 _ (value_mem_range hz.1 hi))
  let w := graphOfDefinable (ω : V) reals (fun i ↦ realAdd (u ‘ i) (v ‘ i)) hwDef
  have hw : w ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hwDef hwMap
  have hWVal i hi : w ‘ i = realAdd (u ‘ i) (v ‘ i) := value_graphOfDefinable hwDef hwMap hi
  obtain ⟨l, hl⟩ := exists_realPartialSumSequence hw
  have hSum := ht.prefix_add hz hl hN
    (fun i hi ↦ hWVal i (IsOrdinal.ω.transitive _ hN _ hi))
  have hBound := hq.prefix_mono hl hN (fun i hi ↦ by
    have hiω := IsOrdinal.ω.transitive _ hN _ hi
    rw [hWVal i hiω, hUVal i hiω, hVVal i hiω]
    exact hTerms i hi)
  simpa only [hSum, hTVal N hN, hZVal N hN] using hBound

/-- The weighted cost of a finite disjoint measurable profile is at most the threshold times its
total mass plus the coefficient cap times the mass of its threshold-selected cells. -/
theorem IsOuterMeasureOn.finite_weighted_profile_upperBound
    {μ X f a d q K r M : V} (hμ : IsOuterMeasureOn μ X)
    (hf : f ∈ (℘ X) ^ (ω : V)) (hq : IsRealPartialSumSequence d q)
    (hK : K ∈ (ω : V))
    (hMeas : ∀ i ∈ K, IsOuterMeasureMeasurable μ X (f ‘ i))
    (hDisjoint : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hFinite : ∀ i ∈ K, μ ‘ (f ‘ i) ∈ (reals : V))
    (hNonneg : ∀ i ∈ K, realLE realZero (a ‘ i))
    (hCosts : ∀ i ∈ K, d ‘ i = realMul (a ‘ i) (μ ‘ (f ‘ i)))
    (hr : realLT realZero r) (hM : realLE realZero M)
    (hCap : ∀ i ∈ K, IsNonempty (f ‘ i) → realLE (a ‘ i) M) :
    realLE (q ‘ K)
      (realAdd (realMul r (μ ‘ (⋃ˢ (f “ K))))
        (realMul M (μ ‘ (⋃ˢ (f “ {i ∈ K; realLE r (a ‘ i)}))))) := by
  classical
  let J : V := {i ∈ K; realLE r (a ‘ i)}
  obtain ⟨b, p, hp, hAllTerms, hAllMass⟩ :=
    hμ.exists_partialSum_of_finite_disjoint_subfamily hf hK hMeas hDisjoint
      hFinite (subset_refl K)
  obtain ⟨c, s, hs, hSelectedTerms, hSelectedMass⟩ :=
    hμ.exists_partialSum_of_finite_disjoint_subfamily hf hK hMeas hDisjoint
      hFinite (J := J) sep_subset
  have hTerms : ∀ i ∈ K, realLE (d ‘ i)
      (realAdd (realMul r (b ‘ i)) (realMul M (c ‘ i))) := by
    intro i hi
    have hiω := IsOrdinal.ω.transitive _ hK _ hi
    have hMassNonneg : realLE realZero (μ ‘ (f ‘ i)) :=
      (zero_extendedNonnegativeRealLE (hμ.value_mem (hMeas i hi).1)).to_realLE (hFinite i hi)
    rw [hCosts i hi, hAllTerms i hiω, hSelectedTerms i hiω]
    simp only [hi, ite_true]
    by_cases hiJ : i ∈ J
    · simp only [hiJ, ite_true]
      have hCellBound : realLE (realMul (a ‘ i) (μ ‘ (f ‘ i)))
          (realMul M (μ ‘ (f ‘ i))) := by
        rcases eq_empty_or_isNonempty (f ‘ i) with hEmpty | hNonempty
        · rw [hEmpty, hμ.2.1, realMul_zero_right (hNonneg i hi).2.1,
            realMul_zero_right hM.2.1]
          exact realLE_refl realZero_mem_reals
        · exact realLE_mul_right_of_nonneg (hCap i hi hNonempty) hMassNonneg
      apply realLE_trans hCellBound
      have hh := realLE_add_right
        (realZero_le_realMul_of_nonneg (realLE_of_realLT hr) hMassNonneg)
        (realMul_mem_reals hM.2.1 (hFinite i hi))
      simpa only [realAdd_zero_left (realMul_mem_reals hM.2.1 (hFinite i hi))] using hh
    · have hNotThreshold : ¬ realLE r (a ‘ i) := fun h ↦ hiJ (mem_sep_iff.mpr ⟨hi, h⟩)
      have hCoeffBound : realLE (a ‘ i) r :=
        (realLE_total (hNonneg i hi).2.1 hr.2.1).resolve_right hNotThreshold
      simp only [hiJ, ite_false]
      rw [realMul_zero_right hM.2.1,
        realAdd_zero_right (realMul_mem_reals hr.2.1 (hFinite i hi))]
      exact realLE_mul_right_of_nonneg hCoeffBound hMassNonneg
  have hBound := hq.prefix_two_scale_le hp hs hK hr.2.1 hM.2.1 hTerms
  simpa only [hAllMass, hSelectedMass, J] using hBound

end FFL.FirstOrder.SetTheory
