module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Measure.Extended
public import Foundation.FirstOrder.SetTheory.Measure.ExtendedSums
public import Foundation.FirstOrder.SetTheory.Measure.Outer
public import Foundation.FirstOrder.SetTheory.Measure.OuterCover

/-!
# Carathéodory Cover-Infimum Outer Measure, Hulls, Envelopes, and Source Splitting

This file completes the Carathéodory outer-measure construction from a cover-infimum candidate
under countable choice `CC`, together with `σ`-algebra hulls, null sandwiches, finite-mass
envelopes, and source-by-source measurability criteria:

- bounded flattening of double countable covers (`exists_boundedFlattenedCountableCover`,
  `coverOuterMeasureValue_union_le_coverCosts`), summable error bounds
  (`coverOuterMeasureValue_union_le_add_error`,
  `coverOuterMeasureValue_union_le_add_error_of_sum_real`), and countable subadditivity
  (`extendedNonnegativeRealLE_of_arbitrarily_small_errors`,
  `coverOuterMeasureValue_union_le_sum`);
- packaging of the cover-infimum outer measure (`IsExtendedSigmaSubadditiveOn.binary`,
  `coverOuterMeasureCandidate_sigmaSubadditive`, `exists_coverOuterMeasure`,
  `exists_coverOuterMeasure_agreeing`);
- countable intersections in `σ`-algebras (`IsSigmaAlgebraOfSubsetsOn.intersectionWithin_mem`),
  outer hulls and null sandwiches (`IsOuterMeasureOn.exists_sigmaHull_of_excess_approximation`,
  `IsOuterMeasureOn.exists_sigmaNullSandwich_of_excess_approximation`), and measurable
  envelopes (`IsOuterMeasureOn.measurable_subset_difference_null_of_same_finite_mass`,
  `IsOuterMeasureOn.exists_sigmaHull_of_mass_approximation`,
  `IsOuterMeasureOn.exists_sigmaEnvelope_of_mass_approximation`);
- localized cover splitting (`IsOuterMeasureOn.countable_cover_le_sum`,
  `IsOuterMeasureOn.exists_massSeries`, `IsOuterMeasureOn.cover_split_of_source_split`,
  `IsOuterMeasureOn.measurable_of_cover_split`, `IsOuterMeasureOn.measurable_of_source_split`).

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

/-! ### Bounded cover flattening and countable subadditivity -/

/-- Flatten explicit countable covers with explicit term sequences. The resulting union cover
costs no more than the sum of the row costs. -/
theorem exists_boundedFlattenedCountableCover {μ B t F T a c u : V}
    (ht : t ∈ T ^ (ω : V)) (hF : F ∈ (B ^ (ω : V)) ^ (ω : V))
    (ha : a ∈ ((extendedNonnegativeReals : V) ^ (ω : V)) ^ (ω : V))
    (hCover : ∀ n ∈ (ω : V), (t ‘ n) ⊆ ⋃ˢ (range (F ‘ n)))
    (hTerms : ∀ n ∈ (ω : V), ∀ k ∈ (ω : V), (a ‘ n) ‘ k = μ ‘ ((F ‘ n) ‘ k))
    (hCosts : ∀ n ∈ (ω : V), HasExtendedNonnegativeSum (a ‘ n) (c ‘ n))
    (hTotal : HasExtendedNonnegativeSum c u) :
    ∃ s, IsCountableCoverCost μ B (⋃ˢ (range t)) s ∧ extendedNonnegativeRealLE s u := by
  obtain ⟨e, he⟩ := (prod_cardEQ_self_of_isCardinal_of_ω_subset
    (V := V) isCardinal_ω (subset_refl (ω : V))).symm.exists_bijective
  obtain ⟨f, hf, hFVal⟩ := exists_flattenedSequence hF he
  obtain ⟨b, hb, hBVal⟩ := exists_flattenedSequence ha he
  have hVal : ∀ j ∈ (ω : V), b ‘ j = μ ‘ (f ‘ j) := by
    intro j hj
    obtain ⟨n, hn, k, hk, hPair⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hj))
    rw [hBVal j hj, hFVal j hj, hPair, kpair.π₁_kpair, kpair.π₂_kpair]
    exact hTerms n hn k hk
  obtain ⟨s, hs⟩ := exists_extendedNonnegativeSum hb
  exact ⟨s, ⟨f, hf, flattenedSequence_covers_union hF hCover ht he hf hFVal,
    b, hb, hVal, hs⟩, hs.flatten_le hTotal he.1 he.2.1 hBVal hCosts⟩

theorem coverOuterMeasureValue_union_le_coverCosts {μ B t F T a c u : V}
    (ht : t ∈ T ^ (ω : V)) (hF : F ∈ (B ^ (ω : V)) ^ (ω : V))
    (ha : a ∈ ((extendedNonnegativeReals : V) ^ (ω : V)) ^ (ω : V))
    (hCover : ∀ n ∈ (ω : V), (t ‘ n) ⊆ ⋃ˢ (range (F ‘ n)))
    (hTerms : ∀ n ∈ (ω : V), ∀ k ∈ (ω : V), (a ‘ n) ‘ k = μ ‘ ((F ‘ n) ‘ k))
    (hCosts : ∀ n ∈ (ω : V), HasExtendedNonnegativeSum (a ‘ n) (c ‘ n))
    (hTotal : HasExtendedNonnegativeSum c u) :
    extendedNonnegativeRealLE (coverOuterMeasureValue μ B (⋃ˢ (range t))) u := by
  obtain ⟨s, hs, hsu⟩ := exists_boundedFlattenedCountableCover ht hF ha hCover hTerms hCosts hTotal
  exact extendedNonnegativeRealLE_trans (coverOuterMeasureValue_le_cost hs) hsu

/-- Countable choice and any positive summable error sequence give the union estimate. -/
theorem coverOuterMeasureValue_union_le_add_error (hCC : HasCountableChoice V)
    {μ B t T v s ε δ : V} (ht : t ∈ T ^ (ω : V))
    (hVal : ∀ n ∈ (ω : V), v ‘ n = coverOuterMeasureValue μ B (t ‘ n))
    (hSum : HasExtendedNonnegativeSum v s)
    (hFinite : ∀ n ∈ (ω : V), v ‘ n ∈ (reals : V))
    (hError : HasExtendedNonnegativeSum ε δ)
    (hPositive : ∀ n ∈ (ω : V), realLT realZero (ε ‘ n)) :
    extendedNonnegativeRealLE (coverOuterMeasureValue μ B (⋃ˢ (range t)))
      (extendedNonnegativeRealAdd s δ) := by
  obtain ⟨c, hc, F, hF, a, ha, hChosen⟩ := exists_countable_epsilonOptimalCovers hCC
    (μ := μ) (B := B) (t := t) (ε := ε)
    (fun n hn ↦ (hVal n hn) ▸ hFinite n hn) hPositive
  obtain ⟨u, hu⟩ := exists_extendedNonnegativeSum hc
  have hBound : extendedNonnegativeRealLE u (extendedNonnegativeRealAdd s δ) := by
    apply hSum.le_add_of_terms_le hError hu
    intro n hn
    have hLT := (hChosen n hn).2.2.2
    rw [← hVal n hn] at hLT
    have hLE := realLE_of_realLT hLT
    rw [extendedNonnegativeRealAdd_eq_realAdd (hFinite n hn) (hPositive n hn).2.1]
    refine ⟨range_subset_of_mem_function hc _ (value_mem_range hc hn), ?_, hLE.2.2⟩
    have hv := coverOuterMeasureValue_mem μ B (t ‘ n)
    have hε := mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT (hPositive n hn)))
    have hh := extendedNonnegativeRealAdd_mem ((hVal n hn).symm ▸ hv) hε
    simpa only [extendedNonnegativeRealAdd_eq_realAdd (hFinite n hn) (hPositive n hn).2.1] using hh
  have hUnion := coverOuterMeasureValue_union_le_coverCosts ht hF ha
    (fun n hn ↦ (hChosen n hn).1)
    (fun n hn ↦ (hChosen n hn).2.1)
    (fun n hn ↦ (hChosen n hn).2.2.1) hu
  exact extendedNonnegativeRealLE_trans hUnion hBound

/-- If the target series sum is finite, all of its terms are finite, so no separate
term-finiteness hypothesis is needed. -/
theorem coverOuterMeasureValue_union_le_add_error_of_sum_real (hCC : HasCountableChoice V)
    {μ B t T v s ε δ : V} (ht : t ∈ T ^ (ω : V))
    (hVal : ∀ n ∈ (ω : V), v ‘ n = coverOuterMeasureValue μ B (t ‘ n))
    (hSum : HasExtendedNonnegativeSum v s) (hs : s ∈ (reals : V))
    (hError : HasExtendedNonnegativeSum ε δ)
    (hPositive : ∀ n ∈ (ω : V), realLT realZero (ε ‘ n)) :
    extendedNonnegativeRealLE (coverOuterMeasureValue μ B (⋃ˢ (range t)))
      (extendedNonnegativeRealAdd s δ) :=
  coverOuterMeasureValue_union_le_add_error hCC ht hVal hSum
    (fun _ hn ↦ hSum.term_real_of_sum_real hs hn) hError hPositive

/-- Remove arbitrarily small finite additive errors, including when the left side was initially
only known to be an extended nonnegative real. -/
theorem extendedNonnegativeRealLE_of_arbitrarily_small_errors {x s : V}
    (hs : s ∈ (reals : V))
    (hApprox : ∀ b, realLT realZero b → ∃ δ, realLT δ b ∧
      extendedNonnegativeRealLE x (extendedNonnegativeRealAdd s δ)) :
    extendedNonnegativeRealLE x s := by
  obtain ⟨δ, hδ, hBound⟩ := hApprox _ realZero_lt_realOne
  have hx : x ∈ (reals : V) := hBound.finite_of_right_real (by
    rw [extendedNonnegativeRealAdd_eq_realAdd hs hδ.1]
    exact realAdd_mem_reals hs hδ.1)
  have hxs : realLE x s := by
    rcases realLT_trichotomy hx hs with hLT | hEq | hLT
    · exact realLE_of_realLT hLT
    · subst x; exact realLE_refl hs
    · have hb := (realLT_iff_realZero_LT_add_neg hs hx).mp hLT
      obtain ⟨ε, hε, hxe⟩ := hApprox _ hb
      rw [extendedNonnegativeRealAdd_eq_realAdd hs hε.1] at hxe
      have hLess := realLT_add_right hε hs
      have hCancel : realAdd (realAdd x (realNeg s)) s = x := by
        rw [realAdd_assoc hx (realNeg_mem_reals hs) hs,
          realAdd_left_neg hs, realAdd_zero_right hx]
      rw [hCancel, realAdd_comm hε.1 hs] at hLess
      have hEq := realLE_antisymm
        (hxe.to_realLE (realAdd_mem_reals hs hε.1)) (realLE_of_realLT hLess)
      exact (realLT_irrefl (hEq ▸ hLess)).elim
  exact ⟨hBound.1, mem_extendedNonnegativeReals.mpr
    (Or.inr (realLE_trans (by
      rcases mem_extendedNonnegativeReals.mp hBound.1 with hInf | hNonneg
      · exact (ne_nonnegativeRealInfinity_of_real hx hInf).elim
      · exact hNonneg) hxs)), hxs.2.2⟩

/-- The infimum of countable cover costs is countably subadditive under countable choice. -/
theorem coverOuterMeasureValue_union_le_sum (hCC : HasCountableChoice V)
    {μ B t T v s : V} (ht : t ∈ T ^ (ω : V))
    (hVal : ∀ n ∈ (ω : V), v ‘ n = coverOuterMeasureValue μ B (t ‘ n))
    (hSum : HasExtendedNonnegativeSum v s) :
    extendedNonnegativeRealLE (coverOuterMeasureValue μ B (⋃ˢ (range t))) s := by
  rcases mem_extendedNonnegativeReals.mp hSum.mem_extendedNonnegativeReals with hInf | hs
  · rw [hInf]
    exact extendedNonnegativeRealLE_infinity (coverOuterMeasureValue_mem μ B _)
  · apply extendedNonnegativeRealLE_of_arbitrarily_small_errors hs.2.1
    intro b hb
    obtain ⟨ε, _, δ, hError, hδ, hPositive⟩ := exists_positive_extendedSummable_budget_zf hb
    exact ⟨δ, hδ, coverOuterMeasureValue_union_le_add_error_of_sum_real
      hCC ht hVal hSum hs.2.1 hError hPositive⟩

/-! ### Cover-infimum outer measure packaging -/

/-- Countable subadditivity and zero at the empty set imply binary subadditivity. -/
theorem IsExtendedSigmaSubadditiveOn.binary {ν X : V}
    (hν : ν ∈ (extendedNonnegativeReals : V) ^ (℘ X))
    (hZero : ν ‘ (∅ : V) = realZero)
    (hSigma : IsExtendedSigmaSubadditiveOn ν (℘ X))
    {A C : V} (hA : A ⊆ X) (hC : C ⊆ X) :
    extendedNonnegativeRealLE (ν ‘ (A ∪ C))
      (extendedNonnegativeRealAdd (ν ‘ A) (ν ‘ C)) := by
  classical
  let F : V → V := fun n ↦ if n = 0 then A else if n = 1 then C else ∅
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun y n ↦
      (n = 0 ∧ y = A) ∨ (n ≠ 0 ∧ n = 1 ∧ y = C) ∨
        (n ≠ 0 ∧ n ≠ 1 ∧ y = ∅)) := by zdef
    apply hd.of_iff
    intro v; change v 0 = F (v 1) ↔ _; dsimp [F]; split_ifs <;> simp_all
  have hfMap : ∀ n ∈ (ω : V), F n ∈ ℘ X := by
    intro n _; apply mem_power_iff.mpr
    dsimp [F]; split_ifs <;> first | exact hA | exact hC | exact empty_subset X
  let f := graphOfDefinable (ω : V) (℘ X) F hFd
  have hf : f ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hFd hfMap
  have hfv n hn : f ‘ n = F n := value_graphOfDefinable hFd hfMap hn
  have hf0 : f ‘ (0 : V) = A := by simp [hfv _ zero_mem_ω, F]
  have hf1 : f ‘ (1 : V) = C := by simp [hfv _ one_mem_ω, F]
  have hUnion : ⋃ˢ (range f) = A ∪ C := by
    ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
      have hn := (mem_of_mem_functions hf hnD).1
      rw [← value_eq_of_kpair_mem hf hnD, hfv n hn] at hxD
      dsimp [F] at hxD
      split_ifs at hxD
      · exact mem_union_iff.mpr (Or.inl hxD)
      · exact mem_union_iff.mpr (Or.inr hxD)
      · exact (not_mem_empty hxD).elim
    · intro hx
      rcases mem_union_iff.mp hx with hx | hx
      · exact mem_sUnion_iff.mpr ⟨A, hf0 ▸ value_mem_range hf zero_mem_ω, hx⟩
      · exact mem_sUnion_iff.mpr ⟨C, hf1 ▸ value_mem_range hf one_mem_ω, hx⟩
  have haDef : ℒₛₑₜ-function₁[V] (fun n ↦ ν ‘ (f ‘ n)) :=
    Language.DefinableFunction₂.comp (F := value) (.const ν)
      (Language.DefinableFunction₂.comp (F := value) (.const f) (.projection 0))
  have haMap : ∀ n ∈ (ω : V), ν ‘ (f ‘ n) ∈ (extendedNonnegativeReals : V) := fun n hn ↦
    range_subset_of_mem_function hν _
      (value_mem_range hν (range_subset_of_mem_function hf _ (value_mem_range hf hn)))
  let a := graphOfDefinable (ω : V) extendedNonnegativeReals (fun n ↦ ν ‘ (f ‘ n)) haDef
  have ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function haDef haMap
  have hav n hn : a ‘ n = ν ‘ (f ‘ n) := value_graphOfDefinable haDef haMap hn
  obtain ⟨s, hs⟩ := exists_extendedNonnegativeSum ha
  have hsEq := hs.eq_add_of_two_terms
    ((hav _ zero_mem_ω).trans (congrArg (fun D ↦ ν ‘ D) hf0))
    ((hav _ one_mem_ω).trans (congrArg (fun D ↦ ν ‘ D) hf1)) (fun n hn hn0 hn1 ↦ by
      rw [hav n hn, hfv n hn]
      simpa only [F, hn0, hn1, ite_false] using hZero)
  simpa only [hUnion, hsEq] using hSigma f hf a s ha hav hs

/-- A function represented by countable cover infima is `σ`-subadditive. -/
theorem coverOuterMeasureCandidate_sigmaSubadditive (hCC : HasCountableChoice V)
    {μ B ν X : V}
    (hVal : ∀ A ⊆ X, ν ‘ A = coverOuterMeasureValue μ B A) :
    IsExtendedSigmaSubadditiveOn ν (℘ X) := by
  intro f hf a s _ ha hs
  have hfX n hn : f ‘ n ⊆ X :=
    mem_power_iff.mp (range_subset_of_mem_function hf _ (value_mem_range hf hn))
  have hUnion : ⋃ˢ (range f) ⊆ X := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
    have hn := (mem_of_mem_functions hf hnD).1
    rw [← value_eq_of_kpair_mem hf hnD] at hxD
    exact hfX n hn x hxD
  rw [hVal _ hUnion]
  exact coverOuterMeasureValue_union_le_sum hCC hf
    (fun n hn ↦ (ha n hn).trans (hVal _ (hfX n hn))) hs

/-- Countable cover infima define an outer measure under countable choice. -/
theorem exists_coverOuterMeasure (hCC : HasCountableChoice V) {μ B X : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hEmpty : (∅ : V) ∈ B) (hZero : μ ‘ (∅ : V) = realZero) :
    ∃ ν, IsOuterMeasureOn ν X ∧
      ∀ A ⊆ X, ν ‘ A = coverOuterMeasureValue μ B A := by
  obtain ⟨ν, hν, hVal, h0, hMono⟩ := exists_coverOuterMeasureCandidate
    (X := X) hμ hEmpty hZero
  have hSigma := coverOuterMeasureCandidate_sigmaSubadditive hCC hVal
  exact ⟨ν, ⟨hν, h0, hMono,
    fun _ hA _ hC ↦ hSigma.binary hν h0 hA hC, hSigma⟩, hVal⟩

/-- Cover subadditivity supplies agreement on the source domain. -/
theorem exists_coverOuterMeasure_agreeing (hCC : HasCountableChoice V)
    {μ B X : V} (hB : ∀ A ∈ B, A ⊆ X)
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hEmpty : (∅ : V) ∈ B) (hZero : μ ‘ (∅ : V) = realZero)
    (hSub : IsExtendedCoverSubadditiveOn μ B) :
    ∃ ν, IsOuterMeasureOn ν X ∧
      (∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E) ∧
      ∀ A ∈ B, ν ‘ A = μ ‘ A := by
  obtain ⟨ν, hν, hVal⟩ := exists_coverOuterMeasure hCC (X := X) hμ hEmpty hZero
  refine ⟨ν, hν, hVal, fun A hA ↦ ?_⟩
  rw [hVal A (hB A hA)]
  exact coverOuterMeasureValue_eq_source hμ hEmpty hZero hSub hA

/-! ### `σ`-algebra outer hulls, null sandwiches, and measurable envelopes -/

/-- A `σ`-algebra is closed under carrier-relative countable intersections, including the empty
family. -/
theorem IsSigmaAlgebraOfSubsetsOn.intersectionWithin_mem {S X H : V}
    (hS : IsSigmaAlgebraOfSubsetsOn S X) (hH : H ⊆ S) (hCount : H ≤# (ω : V)) :
    intersectionWithin X H ∈ S := by
  have hgDef : ℒₛₑₜ-function₁[V] (fun C ↦ X \ C) := by zdef
  have hgMap : ∀ C ∈ H, X \ C ∈ S := fun C hC ↦ hS.1.compl_mem C (hH C hC)
  let g := graphOfDefinable H S (fun C ↦ X \ C) hgDef
  have hg : g ∈ S ^ H := graphOfDefinable_mem_function hgDef hgMap
  have hVal : ∀ C ∈ H, g ‘ C = X \ C := fun C hC ↦ value_graphOfDefinable hgDef hgMap hC
  have hUnion : ⋃ˢ (range g) ∈ S := hS.2 _ (range_subset_of_mem_function hg)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hg hCount)
  have hEq : intersectionWithin X H = X \ ⋃ˢ (range g) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxX, hxAll⟩ := mem_intersectionWithin.mp hx
      refine mem_sdiff_iff.mpr ⟨hxX, fun hxUnion ↦ ?_⟩
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hxUnion
      obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
      have hC : C ∈ H := (mem_of_mem_functions hg hCD).1
      have hDC : D = X \ C := (value_eq_of_kpair_mem hg hCD).symm.trans (hVal C hC)
      exact (mem_sdiff_iff.mp (hDC ▸ hxD)).2 (hxAll C hC)
    · intro hx
      obtain ⟨hxX, hxNot⟩ := mem_sdiff_iff.mp hx
      refine mem_intersectionWithin.mpr ⟨hxX, fun C hC ↦ ?_⟩
      by_contra hxC
      apply hxNot
      refine mem_sUnion_iff.mpr ⟨g ‘ C, value_mem_range hg hC, ?_⟩
      rw [hVal C hC]
      exact mem_sdiff_iff.mpr ⟨hxX, hxC⟩
  rw [hEq]
  exact hS.1.compl_mem _ hUnion

/-- Arbitrarily small excess approximations in a `σ`-algebra yield an exact outer hull modulo an
outer-null set. -/
theorem IsOuterMeasureOn.exists_sigmaHull_of_excess_approximation {ν X S A : V}
    (hν : IsOuterMeasureOn ν X) (hCC : HasCountableChoice V)
    (hS : IsSigmaAlgebraOfSubsetsOn S X)
    (hApprox : ∀ D, IsOuterMeasureMeasurable ν X D →
      ∀ ε, realLT realZero ε → ∃ C ∈ S, D ⊆ C ∧
        extendedNonnegativeRealLE (ν ‘ (C \ D)) ε)
    (hA : IsOuterMeasureMeasurable ν X A) :
    ∃ U ∈ S, A ⊆ U ∧ ν ‘ (U \ A) = realZero := by
  let P : V := {q ∈ (rationals : V); realLT realZero (realOfRational q)}
  have hPCount : P ≤# (ω : V) :=
    (cardLE_of_subset (show P ⊆ (rationals : V) from sep_subset)).trans rationals_cardEQ_omega.le
  let R : V → V → Prop := fun q C ↦ A ⊆ C ∧
    extendedNonnegativeRealLE (ν ‘ (C \ A)) (realOfRational q)
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; zdef
  obtain ⟨f, hf, hChosen⟩ := hCC.select_definable_relation hPCount R hR
    (fun q hq ↦ hApprox A hA _ (mem_sep_iff.mp hq).2)
  let U : V := intersectionWithin X (range f)
  have hUMem : U ∈ S := hS.intersectionWithin_mem (range_subset_of_mem_function hf)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hf hPCount)
  have hUX : U ⊆ X := fun x hx ↦ (mem_intersectionWithin.mp hx).1
  have hAU : A ⊆ U := by
    intro x hx
    refine mem_intersectionWithin.mpr ⟨hA.1 x hx, fun C hC ↦ ?_⟩
    obtain ⟨q, hqC⟩ := mem_range_iff.mp hC
    have hq : q ∈ P := (mem_of_mem_functions hf hqC).1
    exact (value_eq_of_kpair_mem hf hqC) ▸ (hChosen q hq).1 x hx
  have hDiffX : U \ A ⊆ X := fun x hx ↦ hUX x (mem_sdiff_iff.mp hx).1
  have hBound : ∀ q ∈ P,
      extendedNonnegativeRealLE (ν ‘ (U \ A)) (realOfRational q) := by
    intro q hq
    have hC : f ‘ q ∈ S := range_subset_of_mem_function hf _ (value_mem_range hf hq)
    have hCX : f ‘ q \ A ⊆ X :=
      fun x hx ↦ hS.1.subset_space _ hC x (mem_sdiff_iff.mp hx).1
    have hSub : U \ A ⊆ f ‘ q \ A := fun x hx ↦ by
      obtain ⟨hxU, hxNot⟩ := mem_sdiff_iff.mp hx
      exact mem_sdiff_iff.mpr
        ⟨(mem_intersectionWithin.mp hxU).2 _ (value_mem_range hf hq), hxNot⟩
    exact extendedNonnegativeRealLE_trans (hν.2.2.1 _ hDiffX _ hCX hSub) (hChosen q hq).2
  have hLE : extendedNonnegativeRealLE (ν ‘ (U \ A)) realZero := by
    apply extendedNonnegativeRealLE_of_arbitrarily_small_errors realZero_mem_reals
    intro b hb
    obtain ⟨q, hq, hPos, hLess⟩ := exists_rational_between_reals hb
    refine ⟨realOfRational q, hLess, ?_⟩
    rw [extendedNonnegativeRealAdd_eq_realAdd realZero_mem_reals hPos.2.1,
      realAdd_zero_left hPos.2.1]
    exact hBound q (mem_sep_iff.mpr ⟨hq, hPos⟩)
  exact ⟨U, hUMem, hAU,
    extendedNonnegativeRealLE_antisymm hLE (zero_extendedNonnegativeRealLE (hν.value_mem hDiffX))⟩

/-- Small-excess approximations give a `σ`-algebra null sandwich for every
Carathéodory-measurable set. -/
theorem IsOuterMeasureOn.exists_sigmaNullSandwich_of_excess_approximation {ν X S A : V}
    (hν : IsOuterMeasureOn ν X) (hCC : HasCountableChoice V)
    (hS : IsSigmaAlgebraOfSubsetsOn S X)
    (hApprox : ∀ D, IsOuterMeasureMeasurable ν X D →
      ∀ ε, realLT realZero ε → ∃ C ∈ S, D ⊆ C ∧
        extendedNonnegativeRealLE (ν ‘ (C \ D)) ε)
    (hA : IsOuterMeasureMeasurable ν X A) :
    ∃ L ∈ S, ∃ U ∈ S, L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero := by
  classical
  obtain ⟨U, hU, hAU, hUZero⟩ := hν.exists_sigmaHull_of_excess_approximation hCC hS hApprox hA
  obtain ⟨C, hC, hCompC, hCZero⟩ :=
    hν.exists_sigmaHull_of_excess_approximation hCC hS hApprox (hA.complement hν)
  let L : V := X \ C
  have hL : L ∈ S := hS.1.compl_mem C hC
  have hLA : L ⊆ A := fun x hx ↦ by
    obtain ⟨hxX, hxNot⟩ := mem_sdiff_iff.mp hx
    by_contra hxA
    exact hxNot (hCompC x (mem_sdiff_iff.mpr ⟨hxX, hxA⟩))
  have hUX : U ⊆ X := hS.1.subset_space U hU
  have hUDiff : U \ A ⊆ X := fun x hx ↦ hUX x (mem_sdiff_iff.mp hx).1
  have hCDiff : C \ (X \ A) ⊆ X :=
    fun x hx ↦ hS.1.subset_space C hC x (mem_sdiff_iff.mp hx).1
  have hGap : U \ L ⊆ (U \ A) ∪ (C \ (X \ A)) := by
    intro x hx
    obtain ⟨hxU, hxNotL⟩ := mem_sdiff_iff.mp hx
    by_cases hxA : x ∈ A
    · have hxC : x ∈ C := by
        by_contra hxNotC
        exact hxNotL (mem_sdiff_iff.mpr ⟨hUX x hxU, hxNotC⟩)
      exact mem_union_iff.mpr (Or.inr
        (mem_sdiff_iff.mpr ⟨hxC, fun hh ↦ (mem_sdiff_iff.mp hh).2 hxA⟩))
    · exact mem_union_iff.mpr (Or.inl (mem_sdiff_iff.mpr ⟨hxU, hxA⟩))
  have hGapX : U \ L ⊆ X := fun x hx ↦ hUX x (mem_sdiff_iff.mp hx).1
  have hUnionX : (U \ A) ∪ (C \ (X \ A)) ⊆ X :=
    fun x hx ↦ (mem_union_iff.mp hx).elim (hUDiff x) (hCDiff x)
  have hUnionLE := hν.2.2.2.1 _ hUDiff _ hCDiff
  rw [hUZero, hCZero, extendedNonnegativeRealAdd_zero_right zero_mem_extendedNonnegativeReals]
    at hUnionLE
  refine ⟨L, hL, U, hU, hLA, hAU, ?_⟩
  exact extendedNonnegativeRealLE_antisymm
    (extendedNonnegativeRealLE_trans (hν.2.2.1 _ hGapX _ hUnionX hGap) hUnionLE)
    (zero_extendedNonnegativeRealLE (hν.value_mem hGapX))

/-- A finite equal-outer-mass hull has no positive measurable subset of its excess. -/
theorem IsOuterMeasureOn.measurable_subset_difference_null_of_same_finite_mass
    {ν X A U D : V} (hν : IsOuterMeasureOn ν X)
    (hUX : U ⊆ X) (hAU : A ⊆ U) (hFinite : ν ‘ A ∈ (reals : V))
    (hSame : ν ‘ U = ν ‘ A) (hD : IsOuterMeasureMeasurable ν X D)
    (hDU : D ⊆ U \ A) : ν ‘ D = realZero := by
  have hUReal : ν ‘ U ∈ (reals : V) := hSame.symm ▸ hFinite
  have hSub : D ⊆ U := fun x hx ↦ (mem_sdiff_iff.mp (hDU x hx)).1
  have hDReal := hν.value_real_of_subset_finite hUX hSub hUReal
  have hDiffSub : U \ D ⊆ U := fun x hx ↦ (mem_sdiff_iff.mp hx).1
  have hDiffX := subset_trans hDiffSub hUX
  have hDiffReal := hν.value_real_of_subset_finite hUX hDiffSub hUReal
  have hADiff : A ⊆ U \ D := fun x hx ↦
    mem_sdiff_iff.mpr ⟨hAU x hx, fun hxD ↦ (mem_sdiff_iff.mp (hDU x hxD)).2 hx⟩
  have hDiffSame : ν ‘ (U \ D) = ν ‘ U := by
    apply extendedNonnegativeRealLE_antisymm (hν.2.2.1 _ hDiffX U hUX hDiffSub)
    rw [hSame]
    exact hν.2.2.1 A (subset_trans hAU hUX) _ hDiffX hADiff
  have hSplit := hD.superset_value_eq_add hUX hSub
  rw [extendedNonnegativeRealAdd_eq_realAdd hDReal hDiffReal, hDiffSame] at hSplit
  have hEq : (⟨ν ‘ D, hDReal⟩ : RealSet V) + ⟨ν ‘ U, hUReal⟩ =
      (0 : RealSet V) + ⟨ν ‘ U, hUReal⟩ := by
    apply RealSet.ext
    exact hSplit.symm.trans (realAdd_zero_left hUReal).symm
  exact congrArg RealSet.val (add_right_cancel hEq)

/-- Near-optimal mass approximations of one arbitrary finite-outer-mass set yield an equal-mass
hull in the prescribed `σ`-algebra. -/
theorem IsOuterMeasureOn.exists_sigmaHull_of_mass_approximation {ν X S A : V}
    (hν : IsOuterMeasureOn ν X) (hCC : HasCountableChoice V)
    (hS : IsSigmaAlgebraOfSubsetsOn S X) (hAX : A ⊆ X)
    (hFinite : ν ‘ A ∈ (reals : V))
    (hApprox : ∀ ε, realLT realZero ε → ∃ C ∈ S, A ⊆ C ∧
      extendedNonnegativeRealLE (ν ‘ C) (extendedNonnegativeRealAdd (ν ‘ A) ε)) :
    ∃ U ∈ S, A ⊆ U ∧ ν ‘ U = ν ‘ A := by
  let P : V := {q ∈ (rationals : V); realLT realZero (realOfRational q)}
  have hPCount : P ≤# (ω : V) :=
    (cardLE_of_subset (show P ⊆ (rationals : V) from sep_subset)).trans rationals_cardEQ_omega.le
  let R : V → V → Prop := fun q C ↦ A ⊆ C ∧
    extendedNonnegativeRealLE (ν ‘ C) (extendedNonnegativeRealAdd (ν ‘ A) (realOfRational q))
  have hR : ℒₛₑₜ-relation[V] R := by dsimp [R]; zdef
  obtain ⟨f, hf, hChosen⟩ := hCC.select_definable_relation hPCount R hR
    (fun q hq ↦ hApprox _ (mem_sep_iff.mp hq).2)
  let U : V := intersectionWithin X (range f)
  have hUMem : U ∈ S := hS.intersectionWithin_mem (range_subset_of_mem_function hf)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hf hPCount)
  have hUX : U ⊆ X := fun x hx ↦ (mem_intersectionWithin.mp hx).1
  have hAU : A ⊆ U := by
    intro x hx
    refine mem_intersectionWithin.mpr ⟨hAX x hx, fun C hC ↦ ?_⟩
    obtain ⟨q, hqC⟩ := mem_range_iff.mp hC
    have hq : q ∈ P := (mem_of_mem_functions hf hqC).1
    exact (value_eq_of_kpair_mem hf hqC) ▸ (hChosen q hq).1 x hx
  have hBound : ∀ q ∈ P, extendedNonnegativeRealLE (ν ‘ U)
      (extendedNonnegativeRealAdd (ν ‘ A) (realOfRational q)) := by
    intro q hq
    have hC : f ‘ q ∈ S := range_subset_of_mem_function hf _ (value_mem_range hf hq)
    have hCX : f ‘ q ⊆ X := hS.1.subset_space _ hC
    have hSub : U ⊆ f ‘ q := fun x hx ↦
      (mem_intersectionWithin.mp hx).2 _ (value_mem_range hf hq)
    exact extendedNonnegativeRealLE_trans (hν.2.2.1 U hUX _ hCX hSub) (hChosen q hq).2
  have hLE : extendedNonnegativeRealLE (ν ‘ U) (ν ‘ A) := by
    apply extendedNonnegativeRealLE_of_arbitrarily_small_errors hFinite
    intro b hb
    obtain ⟨q, hq, hPos, hLess⟩ := exists_rational_between_reals hb
    exact ⟨realOfRational q, hLess, hBound q (mem_sep_iff.mpr ⟨hq, hPos⟩)⟩
  exact ⟨U, hUMem, hAU, extendedNonnegativeRealLE_antisymm hLE (hν.2.2.1 A hAX U hUX hAU)⟩

/-- The finite mass hull is an envelope against all completed-measurable subsets of its excess. -/
theorem IsOuterMeasureOn.exists_sigmaEnvelope_of_mass_approximation {ν X S A : V}
    (hν : IsOuterMeasureOn ν X) (hCC : HasCountableChoice V)
    (hS : IsSigmaAlgebraOfSubsetsOn S X) (hAX : A ⊆ X)
    (hFinite : ν ‘ A ∈ (reals : V))
    (hApprox : ∀ ε, realLT realZero ε → ∃ C ∈ S, A ⊆ C ∧
      extendedNonnegativeRealLE (ν ‘ C) (extendedNonnegativeRealAdd (ν ‘ A) ε)) :
    ∃ U ∈ S, A ⊆ U ∧ ν ‘ U = ν ‘ A ∧
      ∀ D, IsOuterMeasureMeasurable ν X D → D ⊆ U \ A → ν ‘ D = realZero := by
  obtain ⟨U, hU, hAU, hSame⟩ :=
    hν.exists_sigmaHull_of_mass_approximation hCC hS hAX hFinite hApprox
  exact ⟨U, hU, hAU, hSame, fun D hD hDU ↦
    hν.measurable_subset_difference_null_of_same_finite_mass
      (hS.1.subset_space U hU) hAU hFinite hSame hD hDU⟩

/-! ### Localized covers and source-by-source measurability -/

/-- To prove a source set measurable, it suffices to bound its two localized outer masses by every
countable cover cost. -/
theorem IsOuterMeasureOn.measurable_of_cover_split {μ B ν X A : V}
    (hν : IsOuterMeasureOn ν X)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hA : A ⊆ X)
    (hSplit : ∀ E ⊆ X, ∀ s, IsCountableCoverCost μ B E s →
      extendedNonnegativeRealLE
        (extendedNonnegativeRealAdd (ν ‘ (E ∩ A)) (ν ‘ (E \ A))) s) :
    IsOuterMeasureMeasurable ν X A := by
  classical
  refine ⟨hA, fun E hE ↦ ?_⟩
  have hEA : E ∩ A ⊆ X := fun x hx ↦ hE x (mem_inter_iff.mp hx).1
  have hDiff : E \ A ⊆ X := fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1
  have hUnion : (E ∩ A) ∪ (E \ A) = E := by
    ext x
    simp only [mem_union_iff, mem_inter_iff, mem_sdiff_iff]
    constructor
    · intro hx; rcases hx with hx | hx <;> exact hx.1
    · intro hx; by_cases hxA : x ∈ A
      · exact Or.inl ⟨hx, hxA⟩
      · exact Or.inr ⟨hx, hxA⟩
  apply extendedNonnegativeRealLE_antisymm
  · simpa only [hUnion] using hν.2.2.2.1 _ hEA _ hDiff
  · rw [hVal E hE]
    exact (extendedNonnegativeInfimum_spec
      (fun s hs ↦ (mem_countableCoverCosts.mp hs).1)).2 _
      ⟨extendedNonnegativeRealAdd_mem (hν.value_mem hEA) (hν.value_mem hDiff),
        fun s hs ↦ hSplit E hE s (mem_countableCoverCosts.mp hs).2⟩

/-- The outer mass of a covered set is bounded by the covering series. -/
theorem IsOuterMeasureOn.countable_cover_le_sum {ν X f a s E : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V))
    (hVal : ∀ n ∈ (ω : V), a ‘ n = ν ‘ (f ‘ n))
    (hSum : HasExtendedNonnegativeSum a s) (hE : E ⊆ X)
    (hCover : E ⊆ ⋃ˢ (range f)) : extendedNonnegativeRealLE (ν ‘ E) s := by
  have hUnion : ⋃ˢ (range f) ⊆ X := fun x hx ↦ by
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact (mem_power_iff.mp (range_subset_of_mem_function hf D hD)) x hxD
  exact extendedNonnegativeRealLE_trans
    (hν.2.2.1 E hE _ hUnion hCover) (hν.2.2.2.2 f hf a s ha hVal hSum)

/-- Obtain the internal sequence of outer masses without selecting witnesses. -/
theorem IsOuterMeasureOn.exists_massSeries {ν X f : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V)) :
    ∃ a ∈ (extendedNonnegativeReals : V) ^ (ω : V), ∃ s,
      HasExtendedNonnegativeSum a s ∧
      ∀ n ∈ (ω : V), a ‘ n = ν ‘ (f ‘ n) := by
  have haDef : ℒₛₑₜ-function₁[V] (fun n ↦ ν ‘ (f ‘ n)) :=
    Language.DefinableFunction₂.comp (F := value) (.const ν)
      (Language.DefinableFunction₂.comp (F := value) (.const f) (.projection 0))
  have haMap : ∀ n ∈ (ω : V), ν ‘ (f ‘ n) ∈ (extendedNonnegativeReals : V) := fun n hn ↦
    hν.value_mem (mem_power_iff.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hn)))
  let a := graphOfDefinable (ω : V) extendedNonnegativeReals (fun n ↦ ν ‘ (f ‘ n)) haDef
  have ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function haDef haMap
  obtain ⟨s, hs⟩ := exists_extendedNonnegativeSum ha
  exact ⟨a, ha, s, hs, fun n hn ↦ value_graphOfDefinable haDef haMap hn⟩

/-- A split inequality on each source member lifts to every countable source cover. -/
theorem IsOuterMeasureOn.cover_split_of_source_split {μ B ν X A : V}
    (hν : IsOuterMeasureOn ν X) (hB : ∀ C ∈ B, C ⊆ X)
    (hLocal : ∀ C ∈ B, extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ (C ∩ A)) (ν ‘ (C \ A))) (μ ‘ C))
    {E s : V} (hE : E ⊆ X) (hCost : IsCountableCoverCost μ B E s) :
    extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ (E ∩ A)) (ν ‘ (E \ A))) s := by
  obtain ⟨f, hf, hCover, c, _, hCosts, hSum⟩ := hCost
  have hfB n hn : f ‘ n ∈ B := range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hgDef : ℒₛₑₜ-function₁[V] (fun n ↦ (f ‘ n) ∩ A) := by zdef
  have hgMap : ∀ n ∈ (ω : V), (f ‘ n) ∩ A ∈ ℘ X := fun n hn ↦
    mem_power_iff.mpr (fun x hx ↦ hB _ (hfB n hn) x (mem_inter_iff.mp hx).1)
  let g := graphOfDefinable (ω : V) (℘ X) (fun n ↦ (f ‘ n) ∩ A) hgDef
  have hg : g ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hgDef hgMap
  have hgv n hn : g ‘ n = (f ‘ n) ∩ A := value_graphOfDefinable hgDef hgMap hn
  have hhDef : ℒₛₑₜ-function₁[V] (fun n ↦ (f ‘ n) \ A) := by zdef
  have hhMap : ∀ n ∈ (ω : V), (f ‘ n) \ A ∈ ℘ X := fun n hn ↦
    mem_power_iff.mpr (fun x hx ↦ hB _ (hfB n hn) x (mem_sdiff_iff.mp hx).1)
  let h := graphOfDefinable (ω : V) (℘ X) (fun n ↦ (f ‘ n) \ A) hhDef
  have hh : h ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hhDef hhMap
  have hhv n hn : h ‘ n = (f ‘ n) \ A := value_graphOfDefinable hhDef hhMap hn
  have hInterCover : E ∩ A ⊆ ⋃ˢ (range g) := by
    intro x hx
    obtain ⟨hxE, hxA⟩ := mem_inter_iff.mp hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (hCover x hxE)
    obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
    have hn := (mem_of_mem_functions hf hnD).1
    rw [← value_eq_of_kpair_mem hf hnD] at hxD
    exact mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn,
      (hgv n hn).symm ▸ mem_inter_iff.mpr ⟨hxD, hxA⟩⟩
  have hDiffCover : E \ A ⊆ ⋃ˢ (range h) := by
    intro x hx
    obtain ⟨hxE, hxA⟩ := mem_sdiff_iff.mp hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (hCover x hxE)
    obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
    have hn := (mem_of_mem_functions hf hnD).1
    rw [← value_eq_of_kpair_mem hf hnD] at hxD
    exact mem_sUnion_iff.mpr ⟨h ‘ n, value_mem_range hh hn,
      (hhv n hn).symm ▸ mem_sdiff_iff.mpr ⟨hxD, hxA⟩⟩
  obtain ⟨a, ha, u, hSu, hVa⟩ := hν.exists_massSeries hg
  obtain ⟨b, hb, v, hSv, hVb⟩ := hν.exists_massSeries hh
  have hLeft := hν.countable_cover_le_sum hg ha hVa hSu
    (fun x hx ↦ hE x (mem_inter_iff.mp hx).1) hInterCover
  have hRight := hν.countable_cover_le_sum hh hb hVb hSv
    (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1) hDiffCover
  have hCombined := hSu.add_le_of_terms_add_le hSv hSum (fun n hn ↦ by
    rw [hVa n hn, hVb n hn, hCosts n hn, hgv n hn, hhv n hn]
    exact hLocal _ (hfB n hn))
  exact extendedNonnegativeRealLE_trans
    (extendedNonnegativeRealLE_trans
      (extendedNonnegativeRealLE_add_right hLeft hRight.1)
      (extendedNonnegativeRealLE_add_left hLeft.2.1 hRight)) hCombined

/-- For the cover-infimum outer measure, source-by-source splitting already proves
measurability. -/
theorem IsOuterMeasureOn.measurable_of_source_split {μ B ν X A : V}
    (hν : IsOuterMeasureOn ν X)
    (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : ∀ C ∈ B, C ⊆ X) (hA : A ⊆ X)
    (hLocal : ∀ C ∈ B, extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ (C ∩ A)) (ν ‘ (C \ A))) (μ ‘ C)) :
    IsOuterMeasureMeasurable ν X A :=
  hν.measurable_of_cover_split hVal hA
    (fun _ hE _ hCost ↦ hν.cover_split_of_source_split hB hLocal hE hCost)

end FFL.FirstOrder.SetTheory
