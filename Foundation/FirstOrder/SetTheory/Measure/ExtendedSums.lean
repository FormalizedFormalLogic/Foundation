module

public import Foundation.FirstOrder.SetTheory.Club.SmallSubsetBasis
public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Measure.Extended
public import Foundation.FirstOrder.SetTheory.Measure.OuterCover
public import Foundation.FirstOrder.SetTheory.Measure.RealProducts

/-!
# Reindexing, Finite Partition Additivity, and Double-Series Bounds

This file develops finite and countable reindexing, flattening, and finite-partition additivity
for extended nonnegative sums in `ZF`:

- finite dominated reindexing (`finite_dominatedReindexedPartialSum_le`,
  `finite_reindexedPartialSum_le`, `HasExtendedNonnegativeSum.le_of_zeroPadded_reindexing`),
  finite-ordinal indexed sums (`IsExtendedNonnegativePartialSumSequence.prefix_to_indexed`),
  and nonnegative real-to-extended bridges (`IsRealPartialSumSequence.to_extended_partial`,
  `IsRealPartialSumSequence.prefix_to_indexed`,
  `IsRealPartialSumSequence.le_of_extended_sum_bound`);
- equivalence between sequential and `ω`-indexed sums (`HasExtendedNonnegativeSum.to_indexed`,
  `hasIndexedExtendedSum_omega_iff`) and injective/bijective reindexing invariance
  (`HasExtendedNonnegativeSum.le_of_injective_reindexing`,
  `HasExtendedNonnegativeSum.eq_of_bijective_reindexing`,
  `HasExtendedNonnegativeSum.eq_indexed_of_enumeration`, `exists_injectivelyReindexedSeries`);
- flattened double-series bounds (`HasExtendedNonnegativeSum.flattenedRow_le`,
  `finiteRowPrefixSum_le`, `HasExtendedNonnegativeSum.flatten_le`);
- finite indexed sum algebra: zero extension (`HasIndexedExtendedSum.finite_zero_extension`,
  `HasIndexedExtendedSum.exists_finite_zero_extension`), support congruence, finite pointwise
  addition and monotonicity, singleton/empty/disjoint-pair sums, zero-padded finite sections
  (`exists_finiteOrdinal_least_section`, `finite_zero_reindexedPartialSum_eq_of_surjective`,
  `finite_zero_family_indexed_sum`, `real_finite_zero_family_indexed_sum`), and finite row /
  partition refinement sums (`finite_rows_indexedExtendedSum`, `finite_indexed_rows_sum`,
  `finite_partition_refinement_indexed_sum`).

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

/-! ### Finite dominated reindexing and `ω`-indexed sums -/

/-- A finite sum dominated by selected prefix terms is bounded by the prefix sum. Repeated indices
are allowed only for zero contributions. -/
theorem finite_dominatedReindexedPartialSum_le {a b p q e N K : V}
    (hN : N ∈ (ω : V)) (hK : K ∈ (ω : V))
    (hp : IsExtendedNonnegativePartialSumSequence b p)
    (hq : IsExtendedNonnegativePartialSumSequence a q)
    (he : e ∈ (ω : V) ^ (ω : V))
    (hBound : ∀ i ∈ N, e ‘ i ∈ K)
    (hInj : ∀ i ∈ N, ∀ j ∈ N, e ‘ i = e ‘ j → i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero)
    (hTerms : ∀ i ∈ N, extendedNonnegativeRealLE (b ‘ i) (a ‘ (e ‘ i))) :
    extendedNonnegativeRealLE (p ‘ N) (q ‘ K) := by
  classical
  let R : V → V → V → V → Prop := fun e b n K ↦
    (∀ i ∈ n, e ‘ i ∈ K) ∧
      (∀ i ∈ n, ∀ j ∈ n, e ‘ i = e ‘ j → i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero)
  let S : V → V → V → V → Prop := fun a b e n ↦
    ∀ i ∈ n, extendedNonnegativeRealLE (b ‘ i) (a ‘ (e ‘ i))
  have : ℒₛₑₜ-relation₄[V] R := by dsimp [R]; unfold realZero; zdef
  have : ℒₛₑₜ-relation₄[V] S := by dsimp [S]; zdef
  have : ℒₛₑₜ-relation[V] (fun x y : V ↦ x ∈ y) := by zdef
  let P : V → Prop := fun n ↦ ∀ (a b p q e K : V), K ∈ (ω : V) →
    IsExtendedNonnegativePartialSumSequence b p →
    IsExtendedNonnegativePartialSumSequence a q → e ∈ (ω : V) ^ (ω : V) →
    R e b n K → S a b e n → extendedNonnegativeRealLE (p ‘ n) (q ‘ K)
  have hP : ℒₛₑₜ-predicate[V] P := by
    unfold P
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
      (Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y) (.projection _) (.const (ω : V)))
    apply Language.Definable.imp
      (Language.DefinableRel.comp (P := IsExtendedNonnegativePartialSumSequence)
        (.projection _) (.projection _))
    apply Language.Definable.imp
      (Language.DefinableRel.comp (P := IsExtendedNonnegativePartialSumSequence)
        (.projection _) (.projection _))
    apply Language.Definable.imp
      (Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y) (.projection _)
        (.const ((ω : V) ^ (ω : V))))
    apply Language.Definable.imp
      (Language.DefinableRel₄.comp (P := R)
        (.projection _) (.projection _) (.projection _) (.projection _))
    apply Language.Definable.imp
      (Language.DefinableRel₄.comp (P := S)
        (.projection _) (.projection _) (.projection _) (.projection _))
    exact Language.DefinableRel.comp (P := extendedNonnegativeRealLE)
      (Language.DefinableFunction₂.comp (F := value) (.projection _) (.projection _))
      (Language.DefinableFunction₂.comp (F := value) (.projection _) (.projection _))
  have hAll : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction P hP
    · intro a b p q e K hK hp hq he _ _
      rw [hp.2.2.1]
      exact zero_extendedNonnegativeRealLE
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hK))
    · intro n hn ih a b p q e K hK hp hq he hIndices hTerms
      obtain ⟨hBound, hInj⟩ := hIndices
      have hen := range_subset_of_mem_function he _ (value_mem_range he hn)
      obtain ⟨a', q', hq', hZero, hOther, hDelete⟩ := exists_deletedTermSequence hq hen
      have hnS : n ∈ succ n := mem_succ_self n
      have hEmbed : ∀ i ∈ n, i ∈ succ n := fun i hi ↦ mem_succ_iff.mpr (Or.inr hi)
      by_cases hbnZero : b ‘ n = realZero
      · rw [hp.2.2.2 n hn, hbnZero, extendedNonnegativeRealAdd_zero_right
          (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))]
        exact ih a b p q e K hK hp hq he
          ⟨fun i hi ↦ hBound i (hEmbed i hi),
            fun i hi j hj ↦ hInj i (hEmbed i hi) j (hEmbed j hj)⟩
          (fun i hi ↦ hTerms i (hEmbed i hi))
      have hSmall : extendedNonnegativeRealLE (p ‘ n) (q' ‘ K) := by
        apply ih a' b p q' e K hK hp hq' he
        · exact ⟨fun i hi ↦ hBound i (hEmbed i hi),
            fun i hi j hj ↦ hInj i (hEmbed i hi) j (hEmbed j hj)⟩
        · intro i hi
          have hei := range_subset_of_mem_function he _
            (value_mem_range he (IsOrdinal.ω.transitive _ hn _ hi))
          by_cases hEq : e ‘ i = e ‘ n
          · rcases hInj i (hEmbed i hi) n hnS hEq with hin | hz | hz
            · exact (mem_irrefl n (hin ▸ hi)).elim
            · rw [hz, hEq, hZero]
              exact extendedNonnegativeRealLE_refl zero_mem_extendedNonnegativeReals
            · exact (hbnZero hz).elim
          · rw [hOther (e ‘ i) hei hEq]
            exact hTerms i (hEmbed i hi)
      rw [hp.2.2.2 n hn]
      have hbn := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)
      have hqK := range_subset_of_mem_function hq'.2.1 _ (value_mem_range hq'.2.1 hK)
      have hAdd := extendedNonnegativeRealLE_trans
        (extendedNonnegativeRealLE_add_right hSmall hbn)
        (extendedNonnegativeRealLE_add_left hqK (hTerms n hnS))
      rw [← hDelete K hK (hBound n hnS)] at hAdd
      exact hAdd
  exact hAll N hN a b p q e K hK hp hq he ⟨hBound, hInj⟩ hTerms

/-- The injective, exact-term version of the general dominated bound. -/
theorem finite_reindexedPartialSum_le {a b p q e N K : V}
    (hN : N ∈ (ω : V)) (hK : K ∈ (ω : V))
    (hp : IsExtendedNonnegativePartialSumSequence b p)
    (hq : IsExtendedNonnegativePartialSumSequence a q)
    (he : e ∈ (ω : V) ^ (ω : V)) (hBound : ∀ i ∈ N, e ‘ i ∈ K)
    (hInj : ∀ i ∈ N, ∀ j ∈ N, e ‘ i = e ‘ j → i = j)
    (hTerms : ∀ i ∈ N, b ‘ i = a ‘ (e ‘ i)) :
    extendedNonnegativeRealLE (p ‘ N) (q ‘ K) := by
  apply finite_dominatedReindexedPartialSum_le hN hK hp hq he hBound
    (fun i hi j hj hEq ↦ Or.inl (hInj i hi j hj hEq))
  intro i hi
  rw [hTerms i hi]
  exact extendedNonnegativeRealLE_refl
    (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1
      (range_subset_of_mem_function he _ (value_mem_range he (IsOrdinal.ω.transitive _ hN _ hi)))))

/-- Zero-padded selections of distinct contributing terms are bounded by the source series,
without requiring increasing selected indices. -/
theorem HasExtendedNonnegativeSum.le_of_zeroPadded_reindexing {a b s t e : V}
    (hs : HasExtendedNonnegativeSum b s) (ht : HasExtendedNonnegativeSum a t)
    (he : e ∈ (ω : V) ^ (ω : V))
    (hInj : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V),
      e ‘ i = e ‘ j → i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero)
    (hTerms : ∀ i ∈ (ω : V), extendedNonnegativeRealLE (b ‘ i) (a ‘ (e ‘ i))) :
    extendedNonnegativeRealLE s t := by
  obtain ⟨p, hp, hS⟩ := hs
  obtain ⟨q, hq, hT⟩ := ht
  apply hS.2
  refine ⟨hT.1.1, ?_⟩
  intro x hx
  obtain ⟨n, hnx⟩ := mem_range_iff.mp hx
  have hn := (mem_of_mem_functions hp.2.1 hnx).1
  obtain ⟨K, hK, hBound⟩ := finite_prefix_bounded he n hn
  rw [← value_eq_of_kpair_mem hp.2.1 hnx]
  exact extendedNonnegativeRealLE_trans
    (finite_dominatedReindexedPartialSum_le hn hK hp hq he hBound
      (fun i hi j hj ↦ hInj i (IsOrdinal.ω.transitive _ hn _ hi)
        j (IsOrdinal.ω.transitive _ hn _ hj))
      (fun i hi ↦ hTerms i (IsOrdinal.ω.transitive _ hn _ hi)))
    (hT.1.2 _ (value_mem_range hq.2.1 hK))

/-- The indexed sum over a finite ordinal is its sequential partial sum. The infinite sequence
need only agree with the finite function before `N`. -/
theorem IsExtendedNonnegativePartialSumSequence.prefix_to_indexed {a p b N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hN : N ∈ (ω : V))
    (hb : b ∈ (extendedNonnegativeReals : V) ^ N)
    (hTerms : ∀ i ∈ N, b ‘ i = a ‘ i) : HasIndexedExtendedSum b N (p ‘ N) := by
  classical
  have hpN := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hN)
  have hFull : p ‘ N ∈ finiteExtendedSubsums b N := by
    have hid : Bijective (identity N) N N := by
      refine ⟨identity_mem_function N, identity_injective N, ?_⟩
      ext y
      simp only [mem_range_iff, kpair_mem_identity_iff]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩
    refine mem_finiteExtendedSubsums.mpr ⟨hpN, N, subset_refl N, N, hN,
      identity N, hid, a, p, hp, ?_, rfl⟩
    intro i hi
    have hId : (identity N) ‘ i = i :=
      value_eq_of_kpair_mem hid.1 (kpair_mem_identity_iff.mpr ⟨hi, rfl⟩)
    rw [hId, hTerms i hi]
  refine ⟨hb, ⟨hpN, ?_⟩, fun u hu ↦ hu.2 _ hFull⟩
  intro s hs
  obtain ⟨J, hJN, M, hM, e, he, t, q, hq, ht, rfl⟩ := (mem_finiteExtendedSubsums.mp hs).2
  let F := fun i : V ↦ if i ∈ M then e ‘ i else 0
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ M ∧ z = e ‘ i) ∨ (i ∉ M ∧ z = 0)) := by zdef
    apply hd.of_iff
    intro v; change v 0 = F (v 1) ↔ _; dsimp [F]; split <;> simp_all
  have hMap : ∀ i ∈ (ω : V), F i ∈ (ω : V) := by
    intro i _; dsimp [F]; split
    · next hi =>
      exact IsOrdinal.ω.transitive _ hN _ (hJN _
        (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi)))
    · exact zero_mem_ω
  let f := graphOfDefinable (ω : V) ω F hFd
  have hf : f ∈ (ω : V) ^ (ω : V) := graphOfDefinable_mem_function hFd hMap
  have hfv : ∀ i ∈ M, f ‘ i = e ‘ i := fun i hi ↦ by
    simpa only [F, hi, ite_true] using
      value_graphOfDefinable hFd hMap (IsOrdinal.ω.transitive _ hM _ hi)
  have hBound : ∀ i ∈ M, f ‘ i ∈ N := fun i hi ↦ by
    rw [hfv i hi]
    exact hJN _ (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi))
  have hInj : ∀ i ∈ M, ∀ j ∈ M, f ‘ i = f ‘ j → i = j := by
    intro i hi j hj hij
    rw [hfv i hi, hfv j hj] at hij
    obtain ⟨x, _, hix⟩ := exists_of_mem_function he.1 i hi
    obtain ⟨y, _, hjy⟩ := exists_of_mem_function he.1 j hj
    have hxy : x = y := (value_eq_of_kpair_mem he.1 hix).symm.trans
      (hij.trans (value_eq_of_kpair_mem he.1 hjy))
    exact he.2.1 i j y (hxy ▸ hix) hjy
  apply finite_reindexedPartialSum_le hM hN hq hp hf hBound hInj
  intro i hi
  rw [hfv i hi, ht i hi, hTerms _ (hJN _
    (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi)))]

/-- Arbitrary finite subsums of a nonnegative sequence are bounded by its sequential sum,
independently of the order of the finite enumeration. -/
theorem IsFiniteIndexedExtendedSubsum.le_sequentialSum {a s u : V}
    (h : IsFiniteIndexedExtendedSubsum a ω s) (hu : HasExtendedNonnegativeSum a u) :
    extendedNonnegativeRealLE s u := by
  classical
  obtain ⟨J, hJ, n, hn, f, hf, b, p, hp, hTerms, rfl⟩ := h
  obtain ⟨q, hq, hSup⟩ := hu
  let F : V → V := fun i ↦ if i ∈ n then f ‘ i else 0
  have hDef : ℒₛₑₜ-function₁[V] F := by
    have hR : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ n ∧ z = f ‘ i) ∨ (i ∉ n ∧ z = 0)) := by zdef
    apply hR.of_iff
    intro v; change v 0 = F (v 1) ↔ _; dsimp [F]; split_ifs <;> simp_all
  have hMap : ∀ i ∈ (ω : V), F i ∈ (ω : V) := by
    intro i _; dsimp [F]; split_ifs with hin
    · exact hJ _ (range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hin))
    · exact zero_mem_ω
  let e := graphOfDefinable (ω : V) ω F hDef
  have he : e ∈ (ω : V) ^ (ω : V) := graphOfDefinable_mem_function hDef hMap
  have hVal : ∀ i ∈ n, e ‘ i = f ‘ i := fun i hi ↦ by
    simpa only [F, hi, ite_true] using
      value_graphOfDefinable hDef hMap (IsOrdinal.ω.transitive _ hn _ hi)
  obtain ⟨K, hK, hBound⟩ := finite_prefix_bounded he n hn
  have hInj : ∀ i ∈ n, ∀ j ∈ n, e ‘ i = e ‘ j → i = j := by
    intro i hi j hj hEq
    rw [hVal i hi, hVal j hj] at hEq
    obtain ⟨x, _, hix⟩ := exists_of_mem_function hf.1 i hi
    obtain ⟨y, _, hjy⟩ := exists_of_mem_function hf.1 j hj
    have hxy : x = y := (value_eq_of_kpair_mem hf.1 hix).symm.trans
      (hEq.trans (value_eq_of_kpair_mem hf.1 hjy))
    exact hf.2.1 i j y (hxy ▸ hix) hjy
  have hFinite := finite_reindexedPartialSum_le hn hK hp hq he hBound hInj
    (fun i hi ↦ by rw [hVal i hi]; exact hTerms i hi)
  exact extendedNonnegativeRealLE_trans hFinite
    (hSup.1.2 _ (value_mem_range hq.2.1 hK))

theorem HasExtendedNonnegativeSum.to_indexed {a s : V}
    (hs : HasExtendedNonnegativeSum a s) : HasIndexedExtendedSum a ω s := by
  obtain ⟨p, hp, hSup⟩ := hs
  have hs : HasExtendedNonnegativeSum a s := ⟨p, hp, hSup⟩
  refine ⟨hp.1, ⟨hSup.1.1, ?_⟩, ?_⟩
  · intro x hx
    exact (mem_finiteExtendedSubsums.mp hx).2.le_sequentialSum hs
  · intro u hu
    apply hSup.2
    refine ⟨hu.1, ?_⟩
    intro x hx
    obtain ⟨n, hnx⟩ := mem_range_iff.mp hx
    have hn := (mem_of_mem_functions hp.2.1 hnx).1
    exact hu.2 x ((value_eq_of_kpair_mem hp.2.1 hnx) ▸
      hp.partialSum_mem_finiteExtendedSubsums hn)

theorem hasIndexedExtendedSum_omega_iff {a s : V} :
    HasIndexedExtendedSum a ω s ↔ HasExtendedNonnegativeSum a s := by
  constructor
  · intro hs
    obtain ⟨t, ht⟩ := exists_extendedNonnegativeSum hs.1
    exact (hs.unique ht.to_indexed).symm ▸ ht
  · exact HasExtendedNonnegativeSum.to_indexed

/-- Arbitrary injective selection of terms cannot increase a nonnegative series. Unlike the earlier
subseries lemma, the indices need not increase. -/
theorem HasExtendedNonnegativeSum.le_of_injective_reindexing {a b e s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (he : e ∈ (ω : V) ^ (ω : V)) (hInj : Injective e)
    (hTerms : ∀ i ∈ (ω : V), a ‘ i = b ‘ (e ‘ i)) :
    extendedNonnegativeRealLE s t :=
  hs.to_indexed.le_of_injective_relabelling ht.to_indexed he hInj hTerms

/-- Every permutation of a nonnegative series preserves its extended sum, including divergent
series with value infinity. -/
theorem HasExtendedNonnegativeSum.eq_of_bijective_reindexing {a b e s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (he : Bijective e (ω : V) (ω : V))
    (hTerms : ∀ i ∈ (ω : V), a ‘ i = b ‘ (e ‘ i)) : s = t :=
  hs.to_indexed.eq_of_bijective_relabelling ht.to_indexed he hTerms

/-- A countable enumeration computes exactly the indexed sum of the family it enumerates. In
particular this applies to natural-number pairs. -/
theorem HasExtendedNonnegativeSum.eq_indexed_of_enumeration {a b Y e s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasIndexedExtendedSum b Y t)
    (he : Bijective e (ω : V) Y)
    (hTerms : ∀ i ∈ (ω : V), a ‘ i = b ‘ (e ‘ i)) : s = t :=
  hs.to_indexed.eq_of_bijective_relabelling ht he hTerms

/-- An injectively reindexed series can be constructed without choice, together with its sum and
the comparison with the original sum. -/
theorem exists_injectivelyReindexedSeries {b e t : V}
    (hb : b ∈ (extendedNonnegativeReals : V) ^ (ω : V))
    (ht : HasExtendedNonnegativeSum b t)
    (he : e ∈ (ω : V) ^ (ω : V)) (hInj : Injective e) :
    ∃ a s, HasExtendedNonnegativeSum a s ∧
      (∀ i ∈ (ω : V), a ‘ i = b ‘ (e ‘ i)) ∧ extendedNonnegativeRealLE s t := by
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ b ‘ (e ‘ i)) :=
    Language.DefinableFunction₂.comp (F := value) (.const b)
      (Language.DefinableFunction₂.comp (F := value) (.const e) (.projection 0))
  have hMap : ∀ i ∈ (ω : V), b ‘ (e ‘ i) ∈ (extendedNonnegativeReals : V) :=
    fun i hi ↦ range_subset_of_mem_function hb _
      (value_mem_range hb (range_subset_of_mem_function he _ (value_mem_range he hi)))
  let a := graphOfDefinable (ω : V) extendedNonnegativeReals (fun i ↦ b ‘ (e ‘ i)) hDef
  have ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function hDef hMap
  have hVal : ∀ i ∈ (ω : V), a ‘ i = b ‘ (e ‘ i) :=
    fun i hi ↦ value_graphOfDefinable hDef hMap hi
  obtain ⟨s, hs⟩ := exists_extendedNonnegativeSum ha
  exact ⟨a, s, hs, hVal, hs.le_of_injective_reindexing ht he hInj hVal⟩

/-! ### Flattened double-series bounds -/

/-- Extract one row of a flattened pair enumeration, padding all other positions with zero. Its
series sum is bounded by the original row sum. -/
theorem HasExtendedNonnegativeSum.flattenedRow_le {a b e row s t : V}
    (hs : HasExtendedNonnegativeSum b s) (ht : HasExtendedNonnegativeSum a t)
    (he : e ∈ ((ω : V) ×ˢ (ω : V)) ^ (ω : V)) (hInj : Injective e)
    (hOn : ∀ i ∈ (ω : V), kpair.π₁ (e ‘ i) = row → b ‘ i = a ‘ (kpair.π₂ (e ‘ i)))
    (hOff : ∀ i ∈ (ω : V), kpair.π₁ (e ‘ i) ≠ row → b ‘ i = realZero) :
    extendedNonnegativeRealLE s t := by
  classical
  have hCol : ∀ i ∈ (ω : V), kpair.π₂ (e ‘ i) ∈ (ω : V) := by
    intro i hi
    obtain ⟨n, _, k, hk, hEq⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function he _ (value_mem_range he hi))
    simpa only [hEq, kpair.π₂_kpair] using hk
  have hgDef : ℒₛₑₜ-function₁[V] (fun i ↦ kpair.π₂ (e ‘ i)) := by zdef
  let g := graphOfDefinable (ω : V) ω (fun i ↦ kpair.π₂ (e ‘ i)) hgDef
  have hg : g ∈ (ω : V) ^ (ω : V) := graphOfDefinable_mem_function hgDef hCol
  have hVal : ∀ i ∈ (ω : V), g ‘ i = kpair.π₂ (e ‘ i) :=
    fun i hi ↦ value_graphOfDefinable hgDef hCol hi
  apply hs.le_of_zeroPadded_reindexing ht hg
  · intro i hi j hj hEq
    by_cases hiRow : kpair.π₁ (e ‘ i) = row
    · by_cases hjRow : kpair.π₁ (e ‘ j) = row
      · left
        rw [hVal i hi, hVal j hj] at hEq
        obtain ⟨n, _, k, _, hPi⟩ := mem_prod_iff.mp
          (range_subset_of_mem_function he _ (value_mem_range he hi))
        obtain ⟨n', _, k', _, hPj⟩ := mem_prod_iff.mp
          (range_subset_of_mem_function he _ (value_mem_range he hj))
        have hPair : e ‘ i = e ‘ j := by
          rw [hPi, kpair.π₁_kpair] at hiRow
          rw [hPj, kpair.π₁_kpair] at hjRow
          simp only [hPi, hPj, kpair.π₂_kpair] at hEq
          rw [hPi, hPj, hiRow, hjRow, hEq]
        obtain ⟨x, _, hix⟩ := exists_of_mem_function he i hi
        obtain ⟨y, _, hjy⟩ := exists_of_mem_function he j hj
        have hxy : x = y := (value_eq_of_kpair_mem he hix).symm.trans
          (hPair.trans (value_eq_of_kpair_mem he hjy))
        exact hInj i j y (hxy ▸ hix) hjy
      · exact Or.inr (Or.inr (hOff j hj hjRow))
    · exact Or.inr (Or.inl (hOff i hi hiRow))
  · intro i hi
    rw [hVal i hi]
    obtain ⟨q, hq, _⟩ := ht
    have hqVal := range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 (hCol i hi))
    by_cases hiRow : kpair.π₁ (e ‘ i) = row
    · rw [hOn i hi hiRow]
      exact extendedNonnegativeRealLE_refl hqVal
    · rw [hOff i hi hiRow]
      exact zero_extendedNonnegativeRealLE hqVal

theorem exists_zeroMaskedSeries {b : V}
    (hb : b ∈ (extendedNonnegativeReals : V) ^ (ω : V))
    (R : V → Prop) (hR : ℒₛₑₜ-predicate[V] R) :
    ∃ x s, HasExtendedNonnegativeSum x s ∧
      ∀ j ∈ (ω : V), (R j → x ‘ j = b ‘ j) ∧ (¬ R j → x ‘ j = realZero) := by
  classical
  have : ℒₛₑₜ-predicate[V] R := hR
  let F : V → V := fun j ↦ if R j then b ‘ j else realZero
  have hDef : ℒₛₑₜ-function₁[V] F := by
    have hh : ℒₛₑₜ-relation[V] (fun z j ↦
      (R j ∧ z = b ‘ j) ∨ (¬ R j ∧ z = realZero)) := by unfold realZero; zdef
    apply hh.of_iff
    intro v; change v 0 = F (v 1) ↔ _; dsimp [F]; split_ifs <;> simp_all
  have hMap : ∀ j ∈ (ω : V), F j ∈ (extendedNonnegativeReals : V) := by
    intro j hj; dsimp [F]; split_ifs
    · exact range_subset_of_mem_function hb _ (value_mem_range hb hj)
    · exact zero_mem_extendedNonnegativeReals
  let x := graphOfDefinable (ω : V) extendedNonnegativeReals F hDef
  have hx : x ∈ (extendedNonnegativeReals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function hDef hMap
  obtain ⟨s, hs⟩ := exists_extendedNonnegativeSum hx
  refine ⟨x, s, hs, fun j hj ↦ ?_⟩
  have hVal := value_graphOfDefinable hDef hMap hj
  exact ⟨fun h ↦ by simpa only [F, h, ite_true] using hVal,
    fun h ↦ by simpa only [F, h, ite_false] using hVal⟩

def IsRowPrefixSeries (e b M x : V) : Prop :=
  ∀ j ∈ (ω : V), (kpair.π₁ (e ‘ j) ∈ M → x ‘ j = b ‘ j) ∧
    (kpair.π₁ (e ‘ j) ∉ M → x ‘ j = realZero)

instance IsRowPrefixSeries.definable : ℒₛₑₜ-relation₄[V] IsRowPrefixSeries := by
  unfold IsRowPrefixSeries realZero; zdef

/-- The series supported on the first `M` rows is bounded by the first `M` row costs. This finite
grouping bound is independent of the pair enumeration. -/
theorem finiteRowPrefixSum_le {A b e c q : V}
    (hb : b ∈ (extendedNonnegativeReals : V) ^ (ω : V))
    (he : e ∈ ((ω : V) ×ˢ (ω : V)) ^ (ω : V)) (hInj : Injective e)
    (hTerms : ∀ j ∈ (ω : V), b ‘ j =
      (A ‘ (kpair.π₁ (e ‘ j))) ‘ (kpair.π₂ (e ‘ j)))
    (hCosts : ∀ i ∈ (ω : V), HasExtendedNonnegativeSum (A ‘ i) (c ‘ i))
    (hq : IsExtendedNonnegativePartialSumSequence c q) :
    ∀ M ∈ (ω : V), ∀ x s, HasExtendedNonnegativeSum x s →
      IsRowPrefixSeries e b M x → extendedNonnegativeRealLE s (q ‘ M) := by
  classical
  let P : V → Prop := fun M ↦ ∀ x s, HasExtendedNonnegativeSum x s →
    IsRowPrefixSeries e b M x → extendedNonnegativeRealLE s (q ‘ M)
  have hP : ℒₛₑₜ-predicate[V] P := by
    unfold P
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
      (Language.DefinableRel.comp (P := HasExtendedNonnegativeSum) (.projection _) (.projection _))
    apply Language.Definable.imp
      (Language.DefinableRel₄.comp (P := IsRowPrefixSeries)
        (.const e) (.const b) (.projection _) (.projection _))
    exact Language.DefinableRel.comp (P := extendedNonnegativeRealLE) (.projection _)
      (Language.DefinableFunction₂.comp (F := value) (.const q) (.projection _))
  apply naturalNumber_induction P hP
  · intro x s hs hMask
    have hZero : ∀ j ∈ (ω : V), x ‘ j = realZero :=
      fun j hj ↦ (hMask j hj).2 (fun h ↦ not_mem_empty h)
    obtain ⟨r, hr, hSup⟩ := hs
    have hs0 : s = realZero := (show HasExtendedNonnegativeSum x s from ⟨r, hr, hSup⟩).unique
      (hasExtendedNonnegativeSum_of_one_term hr.1 zero_mem_extendedNonnegativeReals
        (hZero 0 zero_mem_ω) (fun j hj _ ↦ hZero j hj))
    rw [hs0, hq.2.2.1]
    exact extendedNonnegativeRealLE_refl zero_mem_extendedNonnegativeReals
  · intro M hM ih x s hs hMask
    obtain ⟨y, u, hu, hY⟩ := exists_zeroMaskedSeries hb
      (fun j ↦ kpair.π₁ (e ‘ j) ∈ M) (by zdef)
    obtain ⟨z, v, hv, hZ⟩ := exists_zeroMaskedSeries hb
      (fun j ↦ kpair.π₁ (e ‘ j) = M) (by zdef)
    have huq : extendedNonnegativeRealLE u (q ‘ M) := ih y u hu hY
    have hvc : extendedNonnegativeRealLE v (c ‘ M) := hv.flattenedRow_le (hCosts M hM) he hInj
      (fun j hj hRow ↦ by rw [(hZ j hj).1 hRow, hTerms j hj, hRow])
      (fun j hj hRow ↦ (hZ j hj).2 hRow)
    have hSplit : ∀ j ∈ (ω : V), x ‘ j = extendedNonnegativeRealAdd (y ‘ j) (z ‘ j) := by
      intro j hj
      have hbj := range_subset_of_mem_function hb _ (value_mem_range hb hj)
      by_cases hOld : kpair.π₁ (e ‘ j) ∈ M
      · have hNe : kpair.π₁ (e ‘ j) ≠ M := fun h ↦ mem_irrefl M (h ▸ hOld)
        rw [(hMask j hj).1 (mem_succ_iff.mpr (Or.inr hOld)), (hY j hj).1 hOld,
          (hZ j hj).2 hNe, extendedNonnegativeRealAdd_zero_right hbj]
      · by_cases hLast : kpair.π₁ (e ‘ j) = M
        · rw [(hMask j hj).1 (mem_succ_iff.mpr (Or.inl hLast)), (hY j hj).2 hOld,
            (hZ j hj).1 hLast,
            extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals hbj,
            extendedNonnegativeRealAdd_zero_right hbj]
        · have hOutside : kpair.π₁ (e ‘ j) ∉ succ M :=
            fun h ↦ (mem_succ_iff.mp h).elim hLast hOld
          rw [(hMask j hj).2 hOutside, (hY j hj).2 hOld, (hZ j hj).2 hLast,
            extendedNonnegativeRealAdd_zero_right zero_mem_extendedNonnegativeReals]
    have hSum := hu.add_le hv hs hSplit
    rw [hq.2.2.2 M hM]
    exact extendedNonnegativeRealLE_trans hSum (extendedNonnegativeRealLE_trans
      (extendedNonnegativeRealLE_add_right huq hv.mem_extendedNonnegativeReals)
      (extendedNonnegativeRealLE_add_left
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hM)) hvc))

/-- Flattening a nonnegative double sequence cannot exceed the sum of its row costs. Surjectivity
of the pair enumeration is not needed. -/
theorem HasExtendedNonnegativeSum.flatten_le {A b e c s t : V}
    (hs : HasExtendedNonnegativeSum b s) (ht : HasExtendedNonnegativeSum c t)
    (he : e ∈ ((ω : V) ×ˢ (ω : V)) ^ (ω : V)) (hInj : Injective e)
    (hTerms : ∀ j ∈ (ω : V), b ‘ j =
      (A ‘ (kpair.π₁ (e ‘ j))) ‘ (kpair.π₂ (e ‘ j)))
    (hCosts : ∀ i ∈ (ω : V), HasExtendedNonnegativeSum (A ‘ i) (c ‘ i)) :
    extendedNonnegativeRealLE s t := by
  obtain ⟨p, hp, hS⟩ := hs
  obtain ⟨q, hq, hT⟩ := ht
  apply hS.2
  refine ⟨hT.1.1, ?_⟩
  intro val hVal
  obtain ⟨n, hnVal⟩ := mem_range_iff.mp hVal
  have hn := (mem_of_mem_functions hp.2.1 hnVal).1
  obtain ⟨M, hM, _, _, hRectangle⟩ := finite_pair_prefix_in_rectangle he hn
  obtain ⟨x, u, hu, hMask⟩ := exists_zeroMaskedSeries hp.1
    (fun j ↦ kpair.π₁ (e ‘ j) ∈ M) (by zdef)
  have huq := finiteRowPrefixSum_le hp.1 he hInj hTerms hCosts hq M hM x u hu hMask
  obtain ⟨r, hr, hU⟩ := hu
  have hEq : p ‘ n = r ‘ n := hp.prefix_eq hr hn (fun j hj ↦ by
    obtain ⟨i, hi, _, _, hPair⟩ := mem_prod_iff.mp (hRectangle j hj)
    have hRow : kpair.π₁ (e ‘ j) ∈ M := by simpa only [hPair, kpair.π₁_kpair] using hi
    exact ((hMask j (IsOrdinal.ω.transitive _ hn _ hj)).1 hRow).symm)
  rw [← value_eq_of_kpair_mem hp.2.1 hnVal, hEq]
  exact extendedNonnegativeRealLE_trans (hU.1.2 _ (value_mem_range hr.2.1 hn))
    (extendedNonnegativeRealLE_trans huq (hT.1.2 _ (value_mem_range hq.2.1 hM)))

/-! ### Finite indexed sum algebra and real-to-extended bridges -/

/-- Any prescribed enumeration of a finite index set has an internal padded sequence whose finite
partial sum is the indexed sum. -/
theorem exists_extendedFiniteSumSequence_of_bijective {μ I e N : V}
    (hN : N ∈ (ω : V)) (he : Bijective e N I)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ I) :
    ∃ a p, IsExtendedNonnegativePartialSumSequence a p ∧
      (∀ i ∈ N, a ‘ i = μ ‘ (e ‘ i)) ∧
      (∀ i ∈ (ω : V), i ∉ N → a ‘ i = realZero) ∧
      HasIndexedExtendedSum μ I (p ‘ N) := by
  classical
  let F := fun i : V ↦ if i ∈ N then μ ‘ (e ‘ i) else realZero
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ N ∧ z = μ ‘ (e ‘ i)) ∨ (i ∉ N ∧ z = realZero)) := by unfold realZero; zdef
    apply hd.of_iff
    intro v; change v 0 = F (v 1) ↔ _; dsimp [F]; split <;> simp_all
  have hInto : ∀ i ∈ (ω : V), F i ∈ (extendedNonnegativeReals : V) := by
    intro i _; dsimp [F]; split
    · next hi =>
      exact range_subset_of_mem_function hμ _ (value_mem_range hμ
        (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi)))
    · exact zero_mem_extendedNonnegativeReals
  let a := graphOfDefinable (ω : V) extendedNonnegativeReals F hF
  have ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function hF hInto
  have hav : ∀ i ∈ (ω : V), a ‘ i = F i := fun i hi ↦ value_graphOfDefinable hF hInto hi
  have hIntoN : ∀ i ∈ N, F i ∈ (extendedNonnegativeReals : V) :=
    fun i hi ↦ hInto i (IsOrdinal.ω.transitive _ hN _ hi)
  let v := graphOfDefinable N extendedNonnegativeReals F hF
  have hv : v ∈ (extendedNonnegativeReals : V) ^ N := graphOfDefinable_mem_function hF hIntoN
  have hvv : ∀ i ∈ N, v ‘ i = F i := fun i hi ↦ value_graphOfDefinable hF hIntoN hi
  obtain ⟨p, hp⟩ := exists_extendedNonnegativePartialSumSequence ha
  have hIndex := hp.prefix_to_indexed hN hv (fun i hi ↦
    (hvv i hi).trans (hav i (IsOrdinal.ω.transitive _ hN _ hi)).symm)
  have hSets : finiteExtendedSubsums v N = finiteExtendedSubsums μ I :=
    finiteExtendedSubsums_eq_of_bijective_relabelling he (fun i hi ↦ by
      rw [hvv i hi]; simp only [F, hi, ite_true])
  refine ⟨a, p, hp, ?_, ?_, hμ, ?_⟩
  · intro i hi
    rw [hav i (IsOrdinal.ω.transitive _ hN _ hi)]; simp only [F, hi, ite_true]
  · intro i hi hnot
    rw [hav i hi]; simp only [F, hnot, ite_false]
  · rw [← hSets]; exact hIndex.2

/-- Pointwise addition commutes with an indexed sum on a finite set, including infinite terms. -/
theorem HasIndexedExtendedSum.finite_add {μ ν ρ I s t : V}
    (hs : HasIndexedExtendedSum μ I s) (ht : HasIndexedExtendedSum ν I t)
    (hI : IsFinite I) (hρ : ρ ∈ (extendedNonnegativeReals : V) ^ I)
    (hTerms : ∀ i ∈ I, ρ ‘ i = extendedNonnegativeRealAdd (μ ‘ i) (ν ‘ i)) :
    HasIndexedExtendedSum ρ I (extendedNonnegativeRealAdd s t) := by
  obtain ⟨N, hN, hCard⟩ := hI
  obtain ⟨e, he⟩ := hCard.symm.exists_bijective
  obtain ⟨a, p, hp, hav, _, hps⟩ := exists_extendedFiniteSumSequence_of_bijective hN he hs.1
  obtain ⟨b, q, hq, hbv, _, hqt⟩ := exists_extendedFiniteSumSequence_of_bijective hN he ht.1
  obtain ⟨c, r, hr, hcv, _, hrt⟩ := exists_extendedFiniteSumSequence_of_bijective hN he hρ
  have hsum : r ‘ N = extendedNonnegativeRealAdd (p ‘ N) (q ‘ N) := by
    apply hp.prefix_add hq hr hN
    intro i hi
    rw [hcv i hi, hav i hi, hbv i hi]
    exact hTerms _ (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi))
  rwa [hsum, hps.unique hs, hqt.unique ht] at hrt

/-- Pointwise comparison on a finite index set compares its indexed sums, including sums with
infinite terms. -/
theorem HasIndexedExtendedSum.finite_mono {μ ν I s t : V}
    (hs : HasIndexedExtendedSum μ I s) (ht : HasIndexedExtendedSum ν I t)
    (hI : IsFinite I)
    (hTerms : ∀ i ∈ I, extendedNonnegativeRealLE (μ ‘ i) (ν ‘ i)) :
    extendedNonnegativeRealLE s t := by
  obtain ⟨N, hN, hCard⟩ := hI
  obtain ⟨e, he⟩ := hCard.symm.exists_bijective
  obtain ⟨a, p, hp, hav, _, hps⟩ := exists_extendedFiniteSumSequence_of_bijective hN he hs.1
  obtain ⟨b, q, hq, hbv, _, hqt⟩ := exists_extendedFiniteSumSequence_of_bijective hN he ht.1
  have hBound : extendedNonnegativeRealLE (p ‘ N) (q ‘ N) := by
    apply hp.prefix_mono hq hN
    intro i hi
    rw [hav i hi, hbv i hi]
    exact hTerms _ (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi))
  rwa [hps.unique hs, hqt.unique ht] at hBound

theorem hasIndexedExtendedSum_singleton {μ x : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ ({x} : V)) :
    HasIndexedExtendedSum μ {x} (μ ‘ x) := by
  let e := ({⟨(0 : V), x⟩ₖ} : V)
  have heFun : e ∈ ({x} : V) ^ succ (0 : V) := by
    apply mem_function.intro
    · intro z hz
      have heq := mem_singleton_iff.mp hz
      subst z
      exact kpair_mem_iff.mpr ⟨mem_succ_self 0, mem_singleton_iff.mpr rfl⟩
    · intro i hi
      have hi0 : i = 0 := (mem_succ_iff.mp hi).elim id (fun hi ↦ False.elim (not_mem_empty hi))
      subst i
      exact ⟨x, mem_singleton_iff.mpr rfl,
        fun y hy ↦ (kpair_iff.mp (mem_singleton_iff.mp hy)).2⟩
  have he : Bijective e (succ (0 : V)) {x} := by
    refine ⟨heFun, ?_, ?_⟩
    · intro i j y hi hj
      exact ((kpair_iff.mp (mem_singleton_iff.mp hi)).1).trans
        (kpair_iff.mp (mem_singleton_iff.mp hj)).1.symm
    · ext y
      simp only [e, mem_range_iff, mem_singleton_iff, kpair_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨0, rfl, hy⟩⟩
  obtain ⟨a, p, hp, hav, _, hSum⟩ :=
    exists_extendedFiniteSumSequence_of_bijective (ω_succ_closed zero_mem_ω) he hμ
  have he0 : e ‘ (0 : V) = x := value_eq_of_kpair_mem heFun (mem_singleton_iff.mpr rfl)
  have ha0 := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 zero_mem_ω)
  have hValue : p ‘ (succ (0 : V)) = μ ‘ x := by
    rw [hp.2.2.2 0 zero_mem_ω, hp.2.2.1,
      extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals ha0,
      extendedNonnegativeRealAdd_zero_right ha0, hav 0 (mem_succ_self 0), he0]
  rwa [hValue] at hSum

/-- Passing from a finite enumeration to its image discards repetitions and cannot increase its
nonnegative sum. This does not require zero duplicate terms. -/
theorem finite_image_indexed_sum_le_partialSum {B f μ a p N s : V}
    (hf : f ∈ B ^ (ω : V)) (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, a ‘ i = μ ‘ (f ‘ i))
    (hs : HasIndexedExtendedSum (μ ↾ (f “ N)) (f “ N) s) :
    extendedNonnegativeRealLE s (p ‘ N) := by
  have hNω : N ⊆ (ω : V) := IsOrdinal.ω.transitive _ hN
  have hImageFinite : IsFinite (f “ N) :=
    (IsFinite.of_mem_ω hN).image_of_mem_function hf hNω
  have hTotal : ∀ D ∈ f “ N, ∃ i ∈ N, f ‘ i = D := by
    intro D hD
    obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
    exact ⟨i, hi, value_eq_of_kpair_mem hf hiD⟩
  obtain ⟨e, he, hEv⟩ := exists_function_on_finite_of_definableRelation hImageFinite
    (show ℒₛₑₜ-relation[V] (fun D i ↦ f ‘ i = D) from by zdef) hTotal
  have heInj : Injective e := by
    intro D E i hDi hEi
    have hD := (mem_of_mem_functions he hDi).1
    have hE := (mem_of_mem_functions he hEi).1
    have hValues : e ‘ D = e ‘ E :=
      (value_eq_of_kpair_mem he hDi).trans (value_eq_of_kpair_mem he hEi).symm
    exact (hEv D hD).symm.trans ((congrArg (fun j ↦ f ‘ j) hValues).trans (hEv E hE))
  have hRestr : a ↾ N ∈ (extendedNonnegativeReals : V) ^ N :=
    restrict_mem_function_of_mapsTo hp.1 hNω (fun i hi ↦
      range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 (hNω i hi)))
  have hPrefix : HasIndexedExtendedSum (a ↾ N) N (p ‘ N) :=
    hp.prefix_to_indexed hN hRestr (fun i hi ↦ restrict_value_eq_on_domain hp.1 hRestr hi)
  apply hs.le_of_injective_relabelling hPrefix he heInj
  intro D hD
  have hi : e ‘ D ∈ N := range_subset_of_mem_function he _ (value_mem_range he hD)
  rw [restrict_value_eq_on_domain hμ hs.1 hD,
    restrict_value_eq_on_domain hp.1 hRestr hi, hTerms _ hi, hEv D hD]

/-- Nonnegative real running sums are also extended-nonnegative running sums. -/
theorem IsRealPartialSumSequence.to_extended_partial {a p : V}
    (hp : IsRealPartialSumSequence a p)
    (hNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i)) :
    IsExtendedNonnegativePartialSumSequence a p := by
  have hpNonneg : ∀ i ∈ (ω : V), realLE realZero (p ‘ i) := by
    apply naturalNumber_induction (fun i ↦ realLE realZero (p ‘ i)) (by unfold realZero; zdef)
    · rw [hp.2.2.1]; exact realLE_refl realZero_mem_reals
    · intro i hi ih
      rw [hp.2.2.2 i hi]
      have hpR := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hi)
      have hh := realLE_trans (realLE_add_right ih realZero_mem_reals)
        (realLE_add_left hpR (hNonneg i hi))
      simpa only [realAdd_zero_right realZero_mem_reals] using hh
  refine ⟨mem_extendedSequence_of_nonnegative hp.1 hNonneg,
    mem_extendedSequence_of_nonnegative hp.2.1 hpNonneg, hp.2.2.1, ?_⟩
  intro i hi
  rw [extendedNonnegativeRealAdd_eq_realAdd
    (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hi))
    (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hi))]
  exact hp.2.2.2 i hi

/-- Finite enumerated sums of nonnegative reals give the indexed extended sum required by the
semiring measure-extension interface. -/
theorem IsRealPartialSumSequence.prefix_to_indexed {a p b N : V}
    (hp : IsRealPartialSumSequence a p)
    (hNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i))
    (hN : N ∈ (ω : V)) (hb : b ∈ (extendedNonnegativeReals : V) ^ N)
    (hTerms : ∀ i ∈ N, b ‘ i = a ‘ i) : HasIndexedExtendedSum b N (p ‘ N) :=
  (hp.to_extended_partial hNonneg).prefix_to_indexed hN hb hTerms

/-- Every ordinary running sum of a nonnegative real series is bounded by any finite upper bound
for its extended total. -/
theorem IsRealPartialSumSequence.le_of_extended_sum_bound {a p s t : V}
    (hp : IsRealPartialSumSequence a p)
    (hNonneg : ∀ n ∈ (ω : V), realLE realZero (a ‘ n))
    (hs : HasExtendedNonnegativeSum a s) (ht : t ∈ (reals : V))
    (hBound : extendedNonnegativeRealLE s t) :
    ∀ n ∈ (ω : V), realLE (p ‘ n) t := by
  obtain ⟨q, hq, hSup⟩ := hs
  have hpq := (hp.to_extended_partial hNonneg).unique hq
  rw [← hpq] at hSup
  intro n hn
  exact (extendedNonnegativeRealLE_trans
    (hSup.1.2 _ (value_mem_range hp.2.1 hn)) hBound).to_realLE ht

theorem IsExtendedNonnegativePartialSumSequence.prefix_zero {a p N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, a ‘ i = realZero) : p ‘ N = realZero := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → p ‘ n = realZero := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N → p ‘ n = realZero) (by unfold realZero; zdef)
    · intro _; exact hp.2.2.1
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [hp.2.2.2 n hn, ih hsub, hTerms n hnN,
        extendedNonnegativeRealAdd_zero_right zero_mem_extendedNonnegativeReals]
  exact h N hN (subset_refl N)

/-- Extending a finite indexed family by zero terms leaves its sum unchanged. -/
theorem HasIndexedExtendedSum.finite_zero_extension {μ ν H I s : V}
    (hs : HasIndexedExtendedSum μ H s) (hI : IsFinite I) (hHI : H ⊆ I)
    (hν : ν ∈ (extendedNonnegativeReals : V) ^ I)
    (hTerms : ∀ i ∈ H, ν ‘ i = μ ‘ i)
    (hZero : ∀ i ∈ I, i ∉ H → ν ‘ i = realZero) : HasIndexedExtendedSum ν I s := by
  classical
  obtain ⟨r, hr⟩ := exists_indexedExtendedSum hν
  have hLower : extendedNonnegativeRealLE s r := by
    apply hs.le_of_injective_relabelling hr
      (mem_function_of_mem_function_of_subset (identity_mem_function H) hHI) (identity_injective H)
    intro i hi
    have hid : (identity H) ‘ i = i := value_eq_of_kpair_mem
      (identity_mem_function H) (kpair_mem_identity_iff.mpr ⟨hi, rfl⟩)
    rw [hid, hTerms i hi]
  obtain ⟨N, hN, hCardI⟩ := hI
  obtain ⟨e, he⟩ := hCardI.symm.exists_bijective
  obtain ⟨a, p, hp, hav, _, hpr⟩ := exists_extendedFiniteSumSequence_of_bijective hN he hν
  have hSum : p ‘ N = r := hpr.unique hr
  have heI : ∀ i ∈ N, e ‘ i ∈ I := fun i hi ↦
    range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi)
  have hUpper : extendedNonnegativeRealLE r s := by
    by_cases hne : IsNonempty H
    · obtain ⟨x0, hx0⟩ := hne
      obtain ⟨M, hM, hCardH⟩ := IsFinite.of_subset ⟨N, hN, hCardI⟩ hHI
      obtain ⟨g, hg⟩ := hCardH.symm.exists_bijective
      obtain ⟨b, q, hq, hbv, _, hqs⟩ := exists_extendedFiniteSumSequence_of_bijective hM hg hs.1
      have hInv : ∀ x ∈ H, (inverse g) ‘ x ∈ M := fun x hx ↦
        range_subset_of_mem_function hg.symm.1 _ (value_mem_range hg.symm.1 hx)
      let j0 := (inverse g) ‘ x0
      let F := fun i : V ↦ if e ‘ i ∈ H then (inverse g) ‘ (e ‘ i) else j0
      have hF : ℒₛₑₜ-function₁[V] F := by
        have hd : ℒₛₑₜ-relation[V] (fun z i ↦
          (e ‘ i ∈ H ∧ z = (inverse g) ‘ (e ‘ i)) ∨ (e ‘ i ∉ H ∧ z = j0)) := by zdef
        apply hd.of_iff
        intro v; change v 0 = F (v 1) ↔ _; dsimp [F]; split <;> simp_all
      have hFM : ∀ i, F i ∈ M := by
        intro i; dsimp [F]; split
        · next hi => exact hInv _ hi
        · exact hInv x0 hx0
      have hMap : ∀ i ∈ (ω : V), F i ∈ (ω : V) :=
        fun i _ ↦ IsOrdinal.ω.transitive _ hM _ (hFM i)
      let f := graphOfDefinable (ω : V) ω F hF
      have hf : f ∈ (ω : V) ^ (ω : V) := graphOfDefinable_mem_function hF hMap
      have hfv : ∀ i ∈ (ω : V), f ‘ i = F i := fun i hi ↦ value_graphOfDefinable hF hMap hi
      have hBound : ∀ i ∈ N, f ‘ i ∈ M := fun i hi ↦ by
        rw [hfv i (IsOrdinal.ω.transitive _ hN _ hi)]; exact hFM i
      have hInj : ∀ i ∈ N, ∀ j ∈ N, f ‘ i = f ‘ j →
          i = j ∨ a ‘ i = realZero ∨ a ‘ j = realZero := by
        intro i hi j hj hij
        by_cases hiH : e ‘ i ∈ H
        · by_cases hjH : e ‘ j ∈ H
          · rw [hfv i (IsOrdinal.ω.transitive _ hN _ hi),
              hfv j (IsOrdinal.ω.transitive _ hN _ hj)] at hij
            have hInvEq : (inverse g) ‘ (e ‘ i) = (inverse g) ‘ (e ‘ j) := by
              simpa only [F, hiH, hjH, ite_true] using hij
            have heq := congrArg (fun z ↦ g ‘ z) hInvEq
            rw [hg.value_inverse_value hiH, hg.value_inverse_value hjH] at heq
            have hIndexEq := congrArg (fun z ↦ (inverse e) ‘ z) heq
            exact Or.inl (by
              simpa only [he.inverse_value_value hi, he.inverse_value_value hj] using hIndexEq)
          · exact Or.inr (Or.inr ((hav j hj).trans (hZero _ (heI j hj) hjH)))
        · exact Or.inr (Or.inl ((hav i hi).trans (hZero _ (heI i hi) hiH)))
      have hDom : ∀ i ∈ N, extendedNonnegativeRealLE (a ‘ i) (b ‘ (f ‘ i)) := by
        intro i hi
        by_cases hiH : e ‘ i ∈ H
        · rw [hav i hi, hTerms _ hiH, hbv _ (hBound i hi),
            hfv i (IsOrdinal.ω.transitive _ hN _ hi)]
          simp only [F, hiH, ite_true, hg.value_inverse_value hiH]
          exact extendedNonnegativeRealLE_refl
            (range_subset_of_mem_function hs.1 _ (value_mem_range hs.1 hiH))
        · rw [hav i hi, hZero _ (heI i hi) hiH]
          exact zero_extendedNonnegativeRealLE
            (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1
              (IsOrdinal.ω.transitive _ hM _ (hBound i hi))))
      have hLE := finite_dominatedReindexedPartialSum_le hN hM hp hq hf hBound hInj hDom
      rwa [hSum, hqs.unique hs] at hLE
    · rw [← hSum, hp.prefix_zero hN (fun i hi ↦ by
        rw [hav i hi]; exact hZero _ (heI i hi) (fun hx ↦ hne ⟨e ‘ i, hx⟩))]
      exact zero_extendedNonnegativeRealLE hs.2.1.1
  exact (extendedNonnegativeRealLE_antisymm hUpper hLower) ▸ hr

/-- Construct the zero extension and retain its sum. -/
theorem HasIndexedExtendedSum.exists_finite_zero_extension {μ H I s : V}
    (hs : HasIndexedExtendedSum μ H s) (hI : IsFinite I) (hHI : H ⊆ I) :
    ∃ ν, HasIndexedExtendedSum ν I s ∧
      (∀ i ∈ H, ν ‘ i = μ ‘ i) ∧
      ∀ i ∈ I, i ∉ H → ν ‘ i = realZero := by
  classical
  let F := fun i : V ↦ if i ∈ H then μ ‘ i else realZero
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ H ∧ z = μ ‘ i) ∨ (i ∉ H ∧ z = realZero)) := by unfold realZero; zdef
    apply hd.of_iff
    intro v; change v 0 = F (v 1) ↔ _; dsimp [F]; split <;> simp_all
  have hMap : ∀ i ∈ I, F i ∈ (extendedNonnegativeReals : V) := by
    intro i _; dsimp [F]; split
    · next hi => exact range_subset_of_mem_function hs.1 _ (value_mem_range hs.1 hi)
    · exact zero_mem_extendedNonnegativeReals
  let ν := graphOfDefinable I extendedNonnegativeReals F hF
  have hν : ν ∈ (extendedNonnegativeReals : V) ^ I := graphOfDefinable_mem_function hF hMap
  have hνv : ∀ i ∈ I, ν ‘ i = F i := fun i hi ↦ value_graphOfDefinable hF hMap hi
  have hValues : ∀ i ∈ H, ν ‘ i = μ ‘ i := fun i hi ↦ by
    rw [hνv i (hHI i hi)]; simp only [F, hi, ite_true]
  have hZeros : ∀ i ∈ I, i ∉ H → ν ‘ i = realZero := fun i hi hnot ↦ by
    rw [hνv i hi]; simp only [F, hnot, ite_false]
  exact ⟨ν, hs.finite_zero_extension hI hHI hν hValues hZeros, hValues, hZeros⟩

/-- Finite families with the same nonzero support have the same indexed sum. -/
theorem HasIndexedExtendedSum.eq_of_finite_support_congr {a b H K s t : V}
    (hs : HasIndexedExtendedSum a H s) (ht : HasIndexedExtendedSum b K t)
    (hH : IsFinite H) (hK : IsFinite K)
    (hCommon : ∀ i ∈ H, i ∈ K → a ‘ i = b ‘ i)
    (hLeftZero : ∀ i ∈ H, i ∉ K → a ‘ i = realZero)
    (hRightZero : ∀ i ∈ K, i ∉ H → b ‘ i = realZero) : s = t := by
  classical
  have hHI : H ⊆ H ∪ K := fun i hi ↦ mem_union_iff.mpr (Or.inl hi)
  have hKI : K ⊆ H ∪ K := fun i hi ↦ mem_union_iff.mpr (Or.inr hi)
  obtain ⟨ν, hν, hνTerms, hνZero⟩ := hs.exists_finite_zero_extension (hH.union hK) hHI
  obtain ⟨ρ, hρ, hρTerms, hρZero⟩ := ht.exists_finite_zero_extension (hH.union hK) hKI
  have hValues : ∀ i ∈ H ∪ K, ν ‘ i = ρ ‘ i := by
    intro i hi
    by_cases hiH : i ∈ H
    · by_cases hiK : i ∈ K
      · rw [hνTerms i hiH, hρTerms i hiK]; exact hCommon i hiH hiK
      · rw [hνTerms i hiH, hLeftZero i hiH hiK, hρZero i hi hiK]
    · have hiK : i ∈ K := (mem_union_iff.mp hi).resolve_left hiH
      rw [hνZero i hi hiH, hρTerms i hiK, hRightZero i hiK hiH]
  have hEq : ν = ρ := by
    apply function_ext hν.1 hρ.1
    intro i hi y _ hiy
    obtain ⟨z, _, hiz⟩ := exists_of_mem_function hρ.1 i hi
    have he : z = y := (value_eq_of_kpair_mem hρ.1 hiz).symm.trans
      ((hValues i hi).symm.trans (value_eq_of_kpair_mem hν.1 hiy))
    exact he ▸ hiz
  rw [hEq] at hν
  exact hν.unique hρ

/-- Transfer an indexed sum between finite families differing only at zero-weight indices. -/
theorem HasIndexedExtendedSum.finite_support_congr {a b H K s : V}
    (hs : HasIndexedExtendedSum a H s) (hH : IsFinite H) (hK : IsFinite K)
    (hb : b ∈ (extendedNonnegativeReals : V) ^ K)
    (hCommon : ∀ i ∈ H, i ∈ K → a ‘ i = b ‘ i)
    (hLeftZero : ∀ i ∈ H, i ∉ K → a ‘ i = realZero)
    (hRightZero : ∀ i ∈ K, i ∉ H → b ‘ i = realZero) :
    HasIndexedExtendedSum b K s := by
  obtain ⟨t, ht⟩ := exists_indexedExtendedSum hb
  exact (hs.eq_of_finite_support_congr ht hH hK hCommon hLeftZero hRightZero).symm ▸ ht

/-- Finite union sums are additive when all overlapping indices have zero weight. -/
theorem finite_union_indexedExtendedSum {a b μ H K s t : V}
    (hs : HasIndexedExtendedSum a H s) (ht : HasIndexedExtendedSum b K t)
    (hH : IsFinite H) (hK : IsFinite K)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ (H ∪ K))
    (hLeft : ∀ i ∈ H, a ‘ i = μ ‘ i) (hRight : ∀ i ∈ K, b ‘ i = μ ‘ i)
    (hOverlap : ∀ i ∈ H, i ∈ K → μ ‘ i = realZero) :
    HasIndexedExtendedSum μ (H ∪ K) (extendedNonnegativeRealAdd s t) := by
  classical
  have hHI : H ⊆ H ∪ K := fun i hi ↦ mem_union_iff.mpr (Or.inl hi)
  have hKI : K ⊆ H ∪ K := fun i hi ↦ mem_union_iff.mpr (Or.inr hi)
  obtain ⟨ν, hν, hνTerms, hνZero⟩ := hs.exists_finite_zero_extension (hH.union hK) hHI
  obtain ⟨ρ, hρ, hρTerms, hρZero⟩ := ht.exists_finite_zero_extension (hH.union hK) hKI
  apply hν.finite_add hρ (hH.union hK) hμ
  intro i hi
  have hμi := range_subset_of_mem_function hμ _ (value_mem_range hμ hi)
  by_cases hiH : i ∈ H
  · by_cases hiK : i ∈ K
    · rw [hνTerms i hiH, hρTerms i hiK, hLeft i hiH, hRight i hiK,
        hOverlap i hiH hiK, extendedNonnegativeRealAdd_zero_right zero_mem_extendedNonnegativeReals]
    · rw [hνTerms i hiH, hLeft i hiH, hρZero i hi hiK, extendedNonnegativeRealAdd_zero_right hμi]
  · have hiK : i ∈ K := (mem_union_iff.mp hi).resolve_left hiH
    rw [hνZero i hi hiH, hρTerms i hiK, hRight i hiK,
      extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals hμi,
      extendedNonnegativeRealAdd_zero_right hμi]

/-! ### Finite zero-reindexing, least sections, and partition refinement sums -/

/-- Collapsing repeated zero contributions preserves a finite sum. `e` maps source positions to
target positions and `f` selects a representative for every target. -/
theorem finite_zero_reindexedPartialSum_eq {a b p q e f N M : V}
    (hp : IsExtendedNonnegativePartialSumSequence b p)
    (hq : IsExtendedNonnegativePartialSumSequence a q)
    (hN : N ∈ (ω : V)) (hM : M ∈ (ω : V))
    (he : e ∈ (ω : V) ^ (ω : V)) (hf : f ∈ (ω : V) ^ (ω : V))
    (heBound : ∀ i ∈ N, e ‘ i ∈ M)
    (hfBound : ∀ j ∈ M, f ‘ j ∈ N)
    (hBack : ∀ j ∈ M, e ‘ (f ‘ j) = j)
    (hInj : ∀ i ∈ N, ∀ j ∈ N, e ‘ i = e ‘ j →
      i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero)
    (hTerms : ∀ i ∈ N, b ‘ i = a ‘ (e ‘ i)) : p ‘ N = q ‘ M := by
  apply extendedNonnegativeRealLE_antisymm
  · apply finite_dominatedReindexedPartialSum_le hN hM hp hq he heBound hInj
    intro i hi
    rw [hTerms i hi]
    exact extendedNonnegativeRealLE_refl
      (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1
        (IsOrdinal.ω.transitive _ hM _ (heBound i hi))))
  · apply finite_reindexedPartialSum_le hM hN hq hp hf hfBound
    · intro i hi j hj hij
      exact (hBack i hi).symm.trans ((congrArg (fun z ↦ e ‘ z) hij).trans (hBack j hj))
    · intro j hj
      rw [hTerms _ (hfBound j hj), hBack j hj]

/-- The same zero-reindexing identity for nonnegative real running sums. -/
theorem real_finite_zero_reindexedPartialSum_eq {a b p q e f N M : V}
    (hp : IsRealPartialSumSequence b p) (hq : IsRealPartialSumSequence a q)
    (hbNonneg : ∀ i ∈ (ω : V), realLE realZero (b ‘ i))
    (haNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i))
    (hN : N ∈ (ω : V)) (hM : M ∈ (ω : V))
    (he : e ∈ (ω : V) ^ (ω : V)) (hf : f ∈ (ω : V) ^ (ω : V))
    (heBound : ∀ i ∈ N, e ‘ i ∈ M)
    (hfBound : ∀ j ∈ M, f ‘ j ∈ N)
    (hBack : ∀ j ∈ M, e ‘ (f ‘ j) = j)
    (hInj : ∀ i ∈ N, ∀ j ∈ N, e ‘ i = e ‘ j →
      i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero)
    (hTerms : ∀ i ∈ N, b ‘ i = a ‘ (e ‘ i)) : p ‘ N = q ‘ M :=
  finite_zero_reindexedPartialSum_eq (hp.to_extended_partial hbNonneg)
    (hq.to_extended_partial haNonneg) hN hM he hf heBound hfBound hBack hInj hTerms

/-- A finite-ordinal surjection has a canonical section: choose its least preimage and pad the
section by zero outside the target. No choice axiom is used. -/
theorem exists_finiteOrdinal_least_section {e N M : V}
    (hN : N ∈ (ω : V)) (hM : M ∈ (ω : V))
    (hOnto : ∀ j ∈ M, ∃ i ∈ N, e ‘ i = j) :
    ∃ f ∈ (ω : V) ^ (ω : V),
      ∀ j ∈ M, f ‘ j ∈ N ∧ e ‘ (f ‘ j) = j ∧
        ∀ i ∈ N, e ‘ i = j → f ‘ j ⊆ i := by
  classical
  let R : V → V → Prop := fun j i ↦ i ∈ (ω : V) ∧
    ((j ∈ M ∧ i ∈ N ∧ e ‘ i = j ∧ ∀ k ∈ N, e ‘ k = j → i ⊆ k) ∨
      (j ∉ M ∧ i = 0))
  have : ℒₛₑₜ-relation[V] R := by dsimp [R]; zdef
  have hTotal : ∀ j ∈ (ω : V), ∃! i, R j i := by
    intro j _
    by_cases hj : j ∈ M
    · obtain ⟨k, hk, hkj⟩ := hOnto j hj
      obtain ⟨α, ⟨hi, hij⟩, hLeast⟩ := exists_minimal
        (fun i ↦ i ∈ N ∧ e ‘ i = j) (by zdef)
        ⟨⟨k, IsOrdinal.nat (IsOrdinal.ω.transitive _ hN _ hk)⟩, hk, hkj⟩
      have hMin : ∀ l ∈ N, e ‘ l = j → α.val ⊆ l := fun l hl hlj ↦ by
        have hle := hLeast ⟨l, IsOrdinal.nat (IsOrdinal.ω.transitive _ hN _ hl)⟩ ⟨hl, hlj⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact (IsOrdinal.nat (IsOrdinal.ω.transitive _ hN _ hl)).transitive _ hlt
        · exact (congrArg Ordinal.val heq) ▸ subset_refl _
      refine ⟨α.val, ⟨IsOrdinal.ω.transitive _ hN _ hi, Or.inl ⟨hj, hi, hij, hMin⟩⟩, ?_⟩
      intro l hl
      rcases hl.2 with ⟨_, hlN, hlj, hlMin⟩ | ⟨hnot, _⟩
      · exact subset_antisymm (hlMin α.val hi hij) (hMin l hlN hlj)
      · exact (hnot hj).elim
    · refine ⟨0, ⟨zero_mem_ω, Or.inr ⟨hj, rfl⟩⟩, ?_⟩
      intro i hi
      rcases hi.2 with ⟨hj', _⟩ | ⟨_, he⟩
      · exact (hj hj').elim
      · exact he
  let f := sep ((ω : V) ×ˢ (ω : V)) (fun q ↦ R (kpair.π₁ q) (kpair.π₂ q)) (by zdef)
  have hf : f ∈ (ω : V) ^ (ω : V) := by
    refine mem_function.intro sep_subset fun j hj ↦ ?_
    obtain ⟨i, hi, huniq⟩ := hTotal j hj
    refine ⟨i, mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hj, hi.1⟩, ?_⟩, fun y hy ↦ ?_⟩
    · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hi
    · exact huniq y (by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hy).2)
  refine ⟨f, hf, fun j hj ↦ ?_⟩
  have hjω := IsOrdinal.ω.transitive _ hM _ hj
  obtain ⟨i, hi, _⟩ := hTotal j hjω
  have hmem : ⟨j, i⟩ₖ ∈ f := mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hjω, hi.1⟩, by
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hi⟩
  rw [value_eq_of_kpair_mem hf hmem]
  rcases hi.2 with ⟨_, hiN, hij, hMin⟩ | ⟨hnot, _⟩
  · exact ⟨hiN, hij, hMin⟩
  · exact (hnot hj).elim

/-- The representative-map hypothesis of zero-reindexing follows from surjectivity on the finite
target, even when the source has repeated zeros. -/
theorem finite_zero_reindexedPartialSum_eq_of_surjective {a b p q e N M : V}
    (hp : IsExtendedNonnegativePartialSumSequence b p)
    (hq : IsExtendedNonnegativePartialSumSequence a q)
    (hN : N ∈ (ω : V)) (hM : M ∈ (ω : V))
    (he : e ∈ (ω : V) ^ (ω : V))
    (hBound : ∀ i ∈ N, e ‘ i ∈ M)
    (hOnto : ∀ j ∈ M, ∃ i ∈ N, e ‘ i = j)
    (hInj : ∀ i ∈ N, ∀ j ∈ N, e ‘ i = e ‘ j →
      i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero)
    (hTerms : ∀ i ∈ N, b ‘ i = a ‘ (e ‘ i)) : p ‘ N = q ‘ M := by
  obtain ⟨f, hf, hSection⟩ := exists_finiteOrdinal_least_section hN hM hOnto
  exact finite_zero_reindexedPartialSum_eq hp hq hN hM he hf hBound
    (fun j hj ↦ (hSection j hj).1) (fun j hj ↦ (hSection j hj).2.1) hInj hTerms

theorem real_finite_zero_reindexedPartialSum_eq_of_surjective {a b p q e N M : V}
    (hp : IsRealPartialSumSequence b p) (hq : IsRealPartialSumSequence a q)
    (hbNonneg : ∀ i ∈ (ω : V), realLE realZero (b ‘ i))
    (haNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i))
    (hN : N ∈ (ω : V)) (hM : M ∈ (ω : V))
    (he : e ∈ (ω : V) ^ (ω : V))
    (hBound : ∀ i ∈ N, e ‘ i ∈ M)
    (hOnto : ∀ j ∈ M, ∃ i ∈ N, e ‘ i = j)
    (hInj : ∀ i ∈ N, ∀ j ∈ N, e ‘ i = e ‘ j →
      i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero)
    (hTerms : ∀ i ∈ N, b ‘ i = a ‘ (e ‘ i)) : p ‘ N = q ‘ M :=
  finite_zero_reindexedPartialSum_eq_of_surjective (hp.to_extended_partial hbNonneg)
    (hq.to_extended_partial haNonneg) hN hM he hBound hOnto hInj hTerms

theorem hasIndexedExtendedSum_restrict_singleton {μ B C : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hC : C ∈ B) :
    HasIndexedExtendedSum (μ ↾ ({C} : V)) {C} (μ ‘ C) := by
  have hCB : ({C} : V) ⊆ B := fun D hD ↦ (mem_singleton_iff.mp hD).symm ▸ hC
  have hν := restrict_mem_function_of_mapsTo hμ hCB (fun D hD ↦
    range_subset_of_mem_function hμ _ (value_mem_range hμ (hCB D hD)))
  have hSum := hasIndexedExtendedSum_singleton hν
  rwa [restrict_value_eq_on_domain hμ hν (mem_singleton_iff.mpr rfl)] at hSum

/-- A disjoint pair has the sum of its two weights, including a pair of repeated empty cells when
the empty cell has weight zero. -/
theorem hasIndexedExtendedSum_disjoint_pair {μ B L U : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hL : L ∈ B) (hU : U ∈ B)
    (hDisjoint : L ∩ U = ∅) (hEmpty : μ ‘ (∅ : V) = realZero) :
    HasIndexedExtendedSum (μ ↾ (({L} : V) ∪ {U})) (({L} : V) ∪ {U})
      (extendedNonnegativeRealAdd (μ ‘ L) (μ ‘ U)) := by
  have hJB : (({L} : V) ∪ {U}) ⊆ B := fun D hD ↦
    (mem_union_iff.mp hD).elim
      (fun hD ↦ (mem_singleton_iff.mp hD).symm ▸ hL)
      (fun hD ↦ (mem_singleton_iff.mp hD).symm ▸ hU)
  have hν := restrict_mem_function_of_mapsTo hμ hJB (fun D hD ↦
    range_subset_of_mem_function hμ _ (value_mem_range hμ (hJB D hD)))
  have hs := hasIndexedExtendedSum_restrict_singleton hμ hL
  have ht := hasIndexedExtendedSum_restrict_singleton hμ hU
  refine finite_union_indexedExtendedSum hs ht (IsFinite.singleton L) (IsFinite.singleton U)
    hν ?_ ?_ ?_
  · intro D hD
    rw [restrict_value_eq_on_domain hμ hs.1 hD,
      restrict_value_eq_on_domain hμ hν (mem_union_iff.mpr (Or.inl hD))]
  · intro D hD
    rw [restrict_value_eq_on_domain hμ ht.1 hD,
      restrict_value_eq_on_domain hμ hν (mem_union_iff.mpr (Or.inr hD))]
  · intro D hDL hDU
    have hDL' := mem_singleton_iff.mp hDL
    have hDU' := mem_singleton_iff.mp hDU
    have hLU : L = U := hDL'.symm.trans hDU'
    have hLEmpty : L = ∅ := by simpa only [← hLU, inter_self] using hDisjoint
    rw [restrict_value_eq_on_domain hμ hν (mem_union_iff.mpr (Or.inl hDL)), hDL', hLEmpty, hEmpty]

theorem hasIndexedExtendedSum_empty {μ : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ (∅ : V)) :
    HasIndexedExtendedSum μ ∅ realZero := by
  have he : Bijective (identity (∅ : V)) ∅ ∅ := by
    refine ⟨identity_mem_function ∅, identity_injective ∅, ?_⟩
    ext x
    simp only [mem_range_iff, kpair_mem_identity_iff]
    exact ⟨fun ⟨_, hy, _⟩ ↦ (not_mem_empty hy).elim, fun hx ↦ (not_mem_empty hx).elim⟩
  obtain ⟨_, p, hp, _, _, hSum⟩ :=
    exists_extendedFiniteSumSequence_of_bijective zero_mem_ω he hμ
  rwa [hp.2.2.1] at hSum

/-- Summing finitely many row totals gives the indexed sum over the flattened set of cells. Cells
shared by different rows must have zero weight. -/
theorem finite_rows_indexedExtendedSum {Y R μ a p N : V}
    (hR : R ∈ (℘ Y) ^ (ω : V)) (hμ : μ ∈ (extendedNonnegativeReals : V) ^ Y)
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hN : N ∈ (ω : V))
    (hFinite : ∀ i ∈ N, IsFinite (R ‘ i))
    (hRows : ∀ i ∈ N, HasIndexedExtendedSum (μ ↾ (R ‘ i)) (R ‘ i) (a ‘ i))
    (hOverlap : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      ∀ D ∈ R ‘ i, D ∈ R ‘ j → μ ‘ D = realZero) :
    HasIndexedExtendedSum (μ ↾ (⋃ˢ (R “ N))) (⋃ˢ (R “ N)) (p ‘ N) := by
  let C := fun n : V ↦ ⋃ˢ (R “ n)
  have : ℒₛₑₜ-function₁[V] C := by dsimp [C]; zdef
  have hRowSubset : ∀ i ∈ (ω : V), R ‘ i ⊆ Y := fun i hi ↦
    mem_power_iff.mp (range_subset_of_mem_function hR _ (value_mem_range hR hi))
  have hCSubset : ∀ n ∈ (ω : V), C n ⊆ Y := by
    intro n hn D hD
    obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
    obtain ⟨i, hi, hiJ⟩ := mem_image_iff.mp hJ
    exact hRowSubset i (IsOrdinal.ω.transitive _ hn _ hi) D
      ((value_eq_of_kpair_mem hR hiJ).symm ▸ hDJ)
  have hRestr : ∀ n ∈ (ω : V), μ ↾ (C n) ∈ (extendedNonnegativeReals : V) ^ (C n) := fun n hn ↦
    restrict_mem_function_of_mapsTo hμ (hCSubset n hn) (fun D hD ↦
      range_subset_of_mem_function hμ _ (value_mem_range hμ (hCSubset n hn D hD)))
  have hCZero : C (0 : V) = ∅ := by
    ext x
    simp only [C, mem_sUnion_iff, mem_image_iff, zero_def]
    exact ⟨fun ⟨_, ⟨_, hi, _⟩, _⟩ ↦ (not_mem_empty hi).elim, fun hx ↦ (not_mem_empty hx).elim⟩
  have hCStep : ∀ n ∈ (ω : V), C (succ n) = C n ∪ R ‘ n := by
    intro n hn
    have hImage : R “ (succ n) = insert (R ‘ n) (R “ n) := by
      ext J
      simp only [mem_image_iff, mem_insert]
      constructor
      · rintro ⟨i, hi, hiJ⟩
        rcases mem_succ_iff.mp hi with rfl | hi
        · exact Or.inl (value_eq_of_kpair_mem hR hiJ).symm
        · exact Or.inr ⟨i, hi, hiJ⟩
      · rintro (rfl | ⟨i, hi, hiJ⟩)
        · obtain ⟨J, _, hnJ⟩ := exists_of_mem_function hR n hn
          exact ⟨n, mem_succ_self n, (value_eq_of_kpair_mem hR hnJ).symm ▸ hnJ⟩
        · exact ⟨i, mem_succ_iff.mpr (Or.inr hi), hiJ⟩
    change (⋃ˢ (R “ (succ n))) = (C n ∪ (R ‘ n))
    rw [hImage, sUnion_insert, union_comm]
  have hCF : ∀ n ∈ (ω : V), n ⊆ N → IsFinite (C n) := by
    intro n hn hsub
    apply ((IsFinite.of_mem_ω hn).image_of_mem_function hR
      (IsOrdinal.ω.transitive _ hn)).sUnion
    intro J hJ
    obtain ⟨i, hi, hiJ⟩ := mem_image_iff.mp hJ
    exact value_eq_of_kpair_mem hR hiJ ▸ hFinite i (hsub i hi)
  have h : ∀ n ∈ (ω : V), n ⊆ N →
      HasIndexedExtendedSum (μ ↾ (C n)) (C n) (p ‘ n) := by
    apply naturalNumber_induction (fun n ↦ n ⊆ N →
      HasIndexedExtendedSum (μ ↾ (C n)) (C n) (p ‘ n)) (by zdef)
    · intro _
      have hh := hasIndexedExtendedSum_empty (hCZero ▸ hRestr 0 zero_mem_ω)
      simpa only [hCZero, hp.2.2.1] using hh
    · intro n hn ih hs
      have hnN := hs n (mem_succ_self n)
      have hsub : n ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      have hν : μ ↾ (C n ∪ R ‘ n) ∈ (extendedNonnegativeReals : V) ^ (C n ∪ R ‘ n) := by
        rw [← hCStep n hn]; exact hRestr (succ n) (ω_succ_closed hn)
      have hLeft : ∀ D ∈ C n, (μ ↾ (C n)) ‘ D = (μ ↾ (C n ∪ R ‘ n)) ‘ D := fun D hD ↦ by
        rw [restrict_value_eq_on_domain hμ (hRestr n hn) hD,
          restrict_value_eq_on_domain hμ hν (mem_union_iff.mpr (Or.inl hD))]
      have hRight : ∀ D ∈ R ‘ n, (μ ↾ (R ‘ n)) ‘ D = (μ ↾ (C n ∪ R ‘ n)) ‘ D := fun D hD ↦ by
        rw [restrict_value_eq_on_domain hμ (hRows n hnN).1 hD,
          restrict_value_eq_on_domain hμ hν (mem_union_iff.mpr (Or.inr hD))]
      have hZero : ∀ D ∈ C n, D ∈ R ‘ n → (μ ↾ (C n ∪ R ‘ n)) ‘ D = realZero := by
        intro D hD hDn
        obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
        obtain ⟨i, hi, hiJ⟩ := mem_image_iff.mp hJ
        rw [restrict_value_eq_on_domain hμ hν (mem_union_iff.mpr (Or.inr hDn))]
        exact hOverlap i (hsub i hi) n hnN (fun he ↦ mem_irrefl n (he ▸ hi)) D
          ((value_eq_of_kpair_mem hR hiJ).symm ▸ hDJ) hDn
      have hNext := finite_union_indexedExtendedSum (ih hsub) (hRows n hnN)
        (hCF n hn hsub) (hFinite n hnN) hν hLeft hRight hZero
      simpa only [← hCStep n hn, ← hp.2.2.2 n hn] using hNext
  exact h N hN (subset_refl N)

/-- A finite enumeration may repeat labels only at zero contributions. Its partial sum is the
indexed sum on its image, with repetitions removed. -/
theorem finite_zero_family_indexed_sum {b p D Y N μ : V}
    (hp : IsExtendedNonnegativePartialSumSequence b p)
    (hD : D ∈ Y ^ (ω : V)) (hN : N ∈ (ω : V))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ (D “ N))
    (hTerms : ∀ i ∈ N, b ‘ i = μ ‘ (D ‘ i))
    (hColl : ∀ i ∈ N, ∀ j ∈ N, D ‘ i = D ‘ j →
      i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero) :
    HasIndexedExtendedSum μ (D “ N) (p ‘ N) := by
  classical
  have hFinite := (IsFinite.of_mem_ω hN).image_of_mem_function hD
    (fun i hi ↦ IsOrdinal.ω.transitive _ hN _ hi)
  obtain ⟨M, hM, hCard⟩ := hFinite
  obtain ⟨g, hg⟩ := hCard.symm.exists_bijective
  have hDI : ∀ i ∈ N, D ‘ i ∈ D “ N := by
    intro i hi
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function hD i (IsOrdinal.ω.transitive _ hN _ hi)
    exact (value_eq_of_kpair_mem hD hiy).symm ▸ mem_image_iff.mpr ⟨i, hi, hiy⟩
  let T := fun j : V ↦ μ ‘ (g ‘ j)
  have hT : ℒₛₑₜ-function₁[V] T := Language.DefinableFunction₂.comp (F := value) (.const μ)
    (Language.DefinableFunction₂.comp (F := value) (.const g) (.projection 0))
  have hInto : ∀ j ∈ M, T j ∈ (extendedNonnegativeReals : V) := fun j hj ↦
    range_subset_of_mem_function hμ _ (value_mem_range hμ
      (range_subset_of_mem_function hg.1 _ (value_mem_range hg.1 hj)))
  let A := fun j : V ↦ if j ∈ M then T j else realZero
  have hA : ℒₛₑₜ-function₁[V] A := by
    have hd : ℒₛₑₜ-relation[V] (fun z j ↦
      (j ∈ M ∧ z = T j) ∨ (j ∉ M ∧ z = realZero)) := by unfold realZero; zdef
    apply hd.of_iff
    intro v; change v 0 = A (v 1) ↔ _; dsimp [A]; split <;> simp_all
  have hAMap : ∀ j ∈ (ω : V), A j ∈ (extendedNonnegativeReals : V) := by
    intro j _; dsimp [A]; split
    · next hj => exact hInto j hj
    · exact zero_mem_extendedNonnegativeReals
  let a := graphOfDefinable (ω : V) extendedNonnegativeReals A hA
  have ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function hA hAMap
  have hav : ∀ j ∈ M, a ‘ j = T j := fun j hj ↦ by
    simpa only [A, hj, ite_true] using
      value_graphOfDefinable hA hAMap (IsOrdinal.ω.transitive _ hM _ hj)
  obtain ⟨q, hq⟩ := exists_extendedNonnegativePartialSumSequence ha
  let E := fun i : V ↦ if i ∈ N then (inverse g) ‘ (D ‘ i) else 0
  have hE : ℒₛₑₜ-function₁[V] E := by
    have : ℒₛₑₜ-function₁[V] (fun i ↦ (inverse g) ‘ (D ‘ i)) :=
      Language.DefinableFunction₂.comp (F := value) (.const (inverse g))
        (Language.DefinableFunction₂.comp (F := value) (.const D) (.projection 0))
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ N ∧ z = (inverse g) ‘ (D ‘ i)) ∨ (i ∉ N ∧ z = 0)) := by zdef
    apply hd.of_iff
    intro v; change v 0 = E (v 1) ↔ _; dsimp [E]; split <;> simp_all
  have hInvBound : ∀ i ∈ N, (inverse g) ‘ (D ‘ i) ∈ M := fun i hi ↦
    range_subset_of_mem_function hg.symm.1 _ (value_mem_range hg.symm.1 (hDI i hi))
  have hEMap : ∀ i ∈ (ω : V), E i ∈ (ω : V) := by
    intro i _; dsimp [E]; split
    · next hi => exact IsOrdinal.ω.transitive _ hM _ (hInvBound i hi)
    · exact zero_mem_ω
  let e := graphOfDefinable (ω : V) ω E hE
  have he : e ∈ (ω : V) ^ (ω : V) := graphOfDefinable_mem_function hE hEMap
  have hev : ∀ i ∈ N, e ‘ i = (inverse g) ‘ (D ‘ i) := fun i hi ↦ by
    simpa only [E, hi, ite_true] using
      value_graphOfDefinable hE hEMap (IsOrdinal.ω.transitive _ hN _ hi)
  have hBound : ∀ i ∈ N, e ‘ i ∈ M := fun i hi ↦ hev i hi ▸ hInvBound i hi
  have hLabel : ∀ i ∈ N, g ‘ (e ‘ i) = D ‘ i := fun i hi ↦ by
    rw [hev i hi]; exact hg.value_inverse_value (hDI i hi)
  have hOnto : ∀ j ∈ M, ∃ i ∈ N, e ‘ i = j := by
    intro j hj
    have hgj := range_subset_of_mem_function hg.1 _ (value_mem_range hg.1 hj)
    obtain ⟨i, hi, hig⟩ := mem_image_iff.mp hgj
    have hdi := value_eq_of_kpair_mem hD hig
    refine ⟨i, hi, ?_⟩
    rw [hev i hi, hdi]; exact hg.inverse_value_value hj
  have hEq : p ‘ N = q ‘ M := by
    apply finite_zero_reindexedPartialSum_eq_of_surjective hp hq hN hM he hBound hOnto
    · intro i hi j hj hij
      apply hColl i hi j hj
      exact (hLabel i hi).symm.trans ((congrArg (fun z ↦ g ‘ z) hij).trans (hLabel j hj))
    · intro i hi
      rw [hav _ (hBound i hi)]
      change b ‘ i = μ ‘ (g ‘ (e ‘ i))
      rw [hLabel i hi, hTerms i hi]
  let f := graphOfDefinable M extendedNonnegativeReals T hT
  have hf : f ∈ (extendedNonnegativeReals : V) ^ M := graphOfDefinable_mem_function hT hInto
  have hfv : ∀ j ∈ M, f ‘ j = T j := fun j hj ↦ value_graphOfDefinable hT hInto hj
  have hSum := hq.prefix_to_indexed hM hf (fun j hj ↦ (hfv j hj).trans (hav j hj).symm)
  rw [hEq]
  refine ⟨hμ, ?_⟩
  have hSup := hSum.2
  rw [finiteExtendedSubsums_eq_of_bijective_relabelling hg hfv] at hSup
  exact hSup

/-- Only the finite prefix must be nonnegative. Padding the tail with zero allows the indexed-sum
bridge to ignore every unused value of the sequence. -/
theorem real_finite_zero_family_indexed_sum {b p D Y N μ : V}
    (hp : IsRealPartialSumSequence b p) (hD : D ∈ Y ^ (ω : V)) (hN : N ∈ (ω : V))
    (hNonneg : ∀ i ∈ N, realLE realZero (b ‘ i))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ (D “ N))
    (hTerms : ∀ i ∈ N, b ‘ i = μ ‘ (D ‘ i))
    (hColl : ∀ i ∈ N, ∀ j ∈ N, D ‘ i = D ‘ j →
      i = j ∨ b ‘ i = realZero ∨ b ‘ j = realZero) :
    HasIndexedExtendedSum μ (D “ N) (p ‘ N) := by
  classical
  let F := fun i : V ↦ if i ∈ N then b ‘ i else realZero
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ N ∧ z = b ‘ i) ∨ (i ∉ N ∧ z = realZero)) := by unfold realZero; zdef
    apply hd.of_iff
    intro v; change v 0 = F (v 1) ↔ _; dsimp [F]; split <;> simp_all
  have hMap : ∀ i ∈ (ω : V), F i ∈ (reals : V) := by
    intro i hi; dsimp [F]; split
    · exact range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hi)
    · exact realZero_mem_reals
  let a := graphOfDefinable (ω : V) reals F hF
  have ha : a ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hF hMap
  have hav : ∀ i ∈ (ω : V), a ‘ i = F i := fun i hi ↦ value_graphOfDefinable hF hMap hi
  have hPrefix : ∀ i ∈ N, a ‘ i = b ‘ i := fun i hi ↦ by
    rw [hav i (IsOrdinal.ω.transitive _ hN _ hi)]; simp only [F, hi, ite_true]
  have haNonneg : ∀ i ∈ (ω : V), realLE realZero (a ‘ i) := by
    intro i hi; rw [hav i hi]; dsimp [F]; split
    · next hiN => exact hNonneg i hiN
    · exact realLE_refl realZero_mem_reals
  obtain ⟨q, hq⟩ := exists_realPartialSumSequence ha
  have hEq : q ‘ N = p ‘ N := hq.prefix_of_zero_increments hp.2.1 hN hp.2.2.1 (fun i hi ↦ by
    rw [hPrefix i hi]; exact hp.2.2.2 i (IsOrdinal.ω.transitive _ hN _ hi))
  rw [← hEq]
  refine finite_zero_family_indexed_sum (hq.to_extended_partial haNonneg) hD hN hμ
    (fun i hi ↦ (hPrefix i hi).trans (hTerms i hi)) ?_
  intro i hi j hj he
  simpa only [hPrefix i hi, hPrefix j hj] using hColl i hi j hj he

/-- The indexed sum of finitely many finite row totals equals the indexed sum over the row union. A
cell shared by distinct rows must have zero weight. -/
theorem finite_indexed_rows_sum {B H R μ ν s : V}
    (hH : IsFinite H) (hR : R ∈ (℘ B) ^ H)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hs : HasIndexedExtendedSum ν H s)
    (hFinite : ∀ A ∈ H, IsFinite (R ‘ A))
    (hRows : ∀ A ∈ H, HasIndexedExtendedSum (μ ↾ (R ‘ A)) (R ‘ A) (ν ‘ A))
    (hOverlap : ∀ A ∈ H, ∀ C ∈ H, A ≠ C →
      ∀ D ∈ R ‘ A, D ∈ R ‘ C → μ ‘ D = realZero) :
    HasIndexedExtendedSum (μ ↾ (⋃ˢ (R “ H))) (⋃ˢ (R “ H)) s := by
  classical
  obtain ⟨N, hN, hCard⟩ := hH
  obtain ⟨e, he⟩ := hCard.symm.exists_bijective
  obtain ⟨a, p, hp, hav, _, hParentSum⟩ :=
    exists_extendedFiniteSumSequence_of_bijective hN he hs.1
  have heH : ∀ i ∈ N, e ‘ i ∈ H := fun i hi ↦
    range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi)
  let F := fun i : V ↦ if i ∈ N then R ‘ (e ‘ i) else ∅
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z i ↦
      (i ∈ N ∧ z = R ‘ (e ‘ i)) ∨ (i ∉ N ∧ z = ∅)) := by zdef
    apply hd.of_iff
    intro v; change v 0 = F (v 1) ↔ _; dsimp [F]; split <;> simp_all
  have hMap : ∀ i ∈ (ω : V), F i ∈ ℘ B := by
    intro i _; dsimp [F]; split
    · next hi => exact range_subset_of_mem_function hR _ (value_mem_range hR (heH i hi))
    · exact empty_mem_power B
  let Q := graphOfDefinable (ω : V) (℘ B) F hF
  have hQ : Q ∈ (℘ B) ^ (ω : V) := graphOfDefinable_mem_function hF hMap
  have hQv : ∀ i ∈ N, Q ‘ i = R ‘ (e ‘ i) := fun i hi ↦ by
    simpa only [F, hi, ite_true] using
      value_graphOfDefinable hF hMap (IsOrdinal.ω.transitive _ hN _ hi)
  have hQFinite : ∀ i ∈ N, IsFinite (Q ‘ i) := fun i hi ↦ by
    rw [hQv i hi]; exact hFinite _ (heH i hi)
  have hRowSum : ∀ i ∈ N, HasIndexedExtendedSum (μ ↾ (Q ‘ i)) (Q ‘ i) (a ‘ i) := fun i hi ↦ by
    rw [hQv i hi, hav i hi]; exact hRows _ (heH i hi)
  have hQOverlap : ∀ i ∈ N, ∀ j ∈ N, i ≠ j →
      ∀ D ∈ Q ‘ i, D ∈ Q ‘ j → μ ‘ D = realZero := by
    intro i hi j hj hij D hDi hDj
    rw [hQv i hi] at hDi; rw [hQv j hj] at hDj
    have heij : e ‘ i ≠ e ‘ j := fun heq ↦ hij (by
      have hIndices := congrArg (fun z ↦ (inverse e) ‘ z) heq
      simpa only [he.inverse_value_value hi, he.inverse_value_value hj] using hIndices)
    exact hOverlap _ (heH i hi) _ (heH j hj) heij D hDi hDj
  have hRImage : ∀ A ∈ H, R ‘ A ∈ R “ H := by
    intro A hA
    obtain ⟨J, _, hAJ⟩ := exists_of_mem_function hR A hA
    exact (value_eq_of_kpair_mem hR hAJ).symm ▸ mem_image_iff.mpr ⟨A, hA, hAJ⟩
  have hQImage : ∀ i ∈ N, Q ‘ i ∈ Q “ N := by
    intro i hi
    obtain ⟨J, _, hiJ⟩ := exists_of_mem_function hQ i (IsOrdinal.ω.transitive _ hN _ hi)
    exact (value_eq_of_kpair_mem hQ hiJ).symm ▸ mem_image_iff.mpr ⟨i, hi, hiJ⟩
  have hImage : (Q “ N) = (R “ H) := by
    ext J
    constructor
    · intro hJ
      obtain ⟨i, hi, hiJ⟩ := mem_image_iff.mp hJ
      have hh := hRImage _ (heH i hi)
      rw [← hQv i hi] at hh
      exact value_eq_of_kpair_mem hQ hiJ ▸ hh
    · intro hJ
      obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
      have hi : (inverse e) ‘ A ∈ N :=
        range_subset_of_mem_function he.symm.1 _ (value_mem_range he.symm.1 hA)
      have hh := hQImage _ hi
      have hValue : Q ‘ ((inverse e) ‘ A) = J := by
        rw [hQv _ hi, he.value_inverse_value hA]
        exact value_eq_of_kpair_mem hR hAJ
      exact hValue ▸ hh
  have hSum := finite_rows_indexedExtendedSum hQ hμ hp hN hQFinite hRowSum hQOverlap
  rwa [hImage, hParentSum.unique hs] at hSum

/-- If every row preserves its parent's weight, assembling refinements of a finite disjoint
partition preserves its indexed sum. -/
theorem finite_partition_refinement_indexed_sum {B C H R μ s : V}
    (hH : IsFinitePartitionIn B C H) (hR : R ∈ (℘ B) ^ H)
    (hParts : ∀ A ∈ H, IsFinitePartitionIn B A (R ‘ A))
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hEmpty : μ ‘ (∅ : V) = realZero)
    (hs : HasIndexedExtendedSum (μ ↾ H) H s)
    (hRows : ∀ A ∈ H, HasIndexedExtendedSum (μ ↾ (R ‘ A)) (R ‘ A) (μ ‘ A)) :
    HasIndexedExtendedSum (μ ↾ (⋃ˢ (R “ H))) (⋃ˢ (R “ H)) s := by
  apply finite_indexed_rows_sum hH.2.1 hR hμ hs (fun A hA ↦ (hParts A hA).2.1)
    (fun A hA ↦ by rw [restrict_value_eq_on_domain hμ hs.1 hA]; exact hRows A hA)
  intro A hA C' hC' hNe D hDA hDC'
  have hDEmpty : D = ∅ := by
    ext x
    constructor
    · intro hx
      have hxA : x ∈ A := (hParts A hA).2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hDA, hx⟩
      have hxC : x ∈ C' := (hParts C' hC').2.2.1 ▸ mem_sUnion_iff.mpr ⟨D, hDC', hx⟩
      have hbad := mem_inter_iff.mpr ⟨hxA, hxC⟩
      rw [hH.2.2.2 A hA C' hC' hNe] at hbad
      exact (not_mem_empty hbad).elim
    · intro hx; exact (not_mem_empty hx).elim
  rw [hDEmpty, hEmpty]

end FFL.FirstOrder.SetTheory
