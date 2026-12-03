module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Measure.Extended
public import Foundation.FirstOrder.SetTheory.Measure.Outer

/-!
# Cover-Infimum Outer Measure Candidates, Semirings, and Cover Approximation

This file develops the Carathéodory cover-infimum construction from a source set function
on a semiring (or arbitrary family of subsets) in `ZF` and `ZF + CC`:

- countable cover costs (`IsCountableCoverCost`, `countableCoverCosts`), cover-infimum
  candidate (`coverOuterMeasureValue`), semiring predicate (`IsSemiringOfSubsetsOn`),
  and cover subadditivity (`IsExtendedCoverSubadditiveOn`);
- agreement with the source function on cover-subadditive families
  (`coverOuterMeasureValue_eq_source`) and packaging of the candidate outer measure on
  `℘ X` (`exists_coverOuterMeasureCandidate`);
- strict infimum approximation (`IsExtendedNonnegativeInfimum.exists_lt`,
  `exists_countableCoverCost_lt_add`) and countable selection of simultaneous
  `ε`-optimal covers under `CC` (`exists_countable_epsilonOptimalCovers`);
- finite-mass and finite-excess cover approximations into `generatedSigmaAlgebra`
  (`IsOuterMeasureOn.exists_countable_source_cover_mass_lt_add`,
  `IsOuterMeasureOn.exists_semiring_cover_excess_lt`);
- deterministic flattening of double sequences (`exists_flattenedSequence`,
  `exists_flattenedCountableCoverCost`) and finite rectangular prefix bounds
  (`finite_pair_prefix_in_rectangle`).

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

/-! ### Countable cover costs, semirings, and cover-infimum candidates -/

/-- A countable cover of `A` from `B` with its full extended cost `s`. -/
def IsCountableCoverCost (μ B A s : V) : Prop :=
  ∃ f, f ∈ B ^ (ω : V) ∧ A ⊆ ⋃ˢ (range f) ∧
    ∃ a, a ∈ (extendedNonnegativeReals : V) ^ (ω : V) ∧
      (∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) ∧ HasExtendedNonnegativeSum a s

instance IsCountableCoverCost.definable : ℒₛₑₜ-relation₄[V] IsCountableCoverCost := by
  unfold IsCountableCoverCost; zdef

noncomputable def countableCoverCosts (μ B A : V) : V :=
  sep (extendedNonnegativeReals : V) (fun s ↦ IsCountableCoverCost μ B A s) (by zdef)

@[simp] theorem mem_countableCoverCosts {μ B A s : V} :
    s ∈ countableCoverCosts μ B A ↔
      s ∈ (extendedNonnegativeReals : V) ∧ IsCountableCoverCost μ B A s := mem_sep_iff

instance countableCoverCosts.definable : ℒₛₑₜ-function₃[V] countableCoverCosts := by
  have h : ℒₛₑₜ-relation₄[V] (fun C μ B A ↦
      ∀ s, s ∈ C ↔ s ∈ (extendedNonnegativeReals : V) ∧ IsCountableCoverCost μ B A s) := by zdef
  apply h.of_iff
  intro v
  change v 0 = countableCoverCosts (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_countableCoverCosts]

/-- The cover-infimum outer measure candidate (infimum of empty cost set is `∞`). -/
noncomputable def coverOuterMeasureValue (μ B A : V) : V :=
  extendedNonnegativeInfimum (countableCoverCosts μ B A)

instance coverOuterMeasureValue.definable : ℒₛₑₜ-function₃[V] coverOuterMeasureValue := by
  unfold coverOuterMeasureValue; zdef

theorem coverOuterMeasureValue_mem (μ B A : V) :
    coverOuterMeasureValue μ B A ∈ (extendedNonnegativeReals : V) :=
  (extendedNonnegativeInfimum_spec (fun _ hs ↦ (mem_countableCoverCosts.mp hs).1)).1.1

theorem coverOuterMeasureValue_le_cost {μ B A s : V} (hs : IsCountableCoverCost μ B A s) :
    extendedNonnegativeRealLE (coverOuterMeasureValue μ B A) s := by
  obtain ⟨f, hf, hCover, a, ha, hTerms, hSum⟩ := hs
  exact (extendedNonnegativeInfimum_spec (fun _ ht ↦ (mem_countableCoverCosts.mp ht).1)).1.2 s
    (mem_countableCoverCosts.mpr ⟨hSum.mem_extendedNonnegativeReals,
      f, hf, hCover, a, ha, hTerms, hSum⟩)

theorem coverOuterMeasureValue_mono {μ B A C : V} (hAC : A ⊆ C) :
    extendedNonnegativeRealLE (coverOuterMeasureValue μ B A) (coverOuterMeasureValue μ B C) := by
  refine extendedNonnegativeInfimum_antitone
    (fun _ hs ↦ (mem_countableCoverCosts.mp hs).1)
    (fun _ hs ↦ (mem_countableCoverCosts.mp hs).1) fun s hs ↦ ?_
  obtain ⟨hsE, f, hf, hCover, a, ha, hTerms, hSum⟩ := mem_countableCoverCosts.mp hs
  exact mem_countableCoverCosts.mpr ⟨hsE, f, hf, subset_trans hAC hCover, a, ha, hTerms, hSum⟩

/-- A semiring of subsets of `X`: contains `∅`, closed under binary intersection, and
differences decompose into finitely many pairwise disjoint members. -/
def IsSemiringOfSubsetsOn (B X : V) : Prop :=
  (∀ A ∈ B, A ⊆ X) ∧ (∅ : V) ∈ B ∧
  (∀ A ∈ B, ∀ C ∈ B, A ∩ C ∈ B) ∧
  ∀ A ∈ B, ∀ C ∈ B, ∃ H, H ⊆ B ∧ IsFinite H ∧ ⋃ˢ H = A \ C ∧
    ∀ D ∈ H, ∀ E ∈ H, D ≠ E → D ∩ E = ∅

instance IsSemiringOfSubsetsOn.definable : ℒₛₑₜ-relation[V] IsSemiringOfSubsetsOn := by
  unfold IsSemiringOfSubsetsOn; zdef

/-- Cover subadditivity for a set function on `B`. -/
def IsExtendedCoverSubadditiveOn (μ B : V) : Prop :=
  ∀ A ∈ B, ∀ s, IsCountableCoverCost μ B A s → extendedNonnegativeRealLE (μ ‘ A) s

instance IsExtendedCoverSubadditiveOn.definable :
    ℒₛₑₜ-relation[V] IsExtendedCoverSubadditiveOn := by
  unfold IsExtendedCoverSubadditiveOn; zdef

theorem countableCoverCost_of_source_member {μ B A : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hEmpty : (∅ : V) ∈ B)
    (hZero : μ ‘ (∅ : V) = realZero) (hA : A ∈ B) :
    IsCountableCoverCost μ B A (μ ‘ A) := by
  classical
  let F : V → V := fun n ↦ if n = 0 then A else ∅
  have hDef : ℒₛₑₜ-function₁[V] F := by
    have hh : ℒₛₑₜ-relation[V] (fun z n ↦ (n = 0 ∧ z = A) ∨ (n ≠ 0 ∧ z = ∅)) := by zdef
    apply hh.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split_ifs <;> simp_all
  have hFMap : ∀ n ∈ (ω : V), F n ∈ B := fun _ _ ↦ by dsimp [F]; split_ifs <;> assumption
  let f := graphOfDefinable (ω : V) B F hDef
  have hf : f ∈ B ^ (ω : V) := graphOfDefinable_mem_function hDef hFMap
  have hVal : ∀ n ∈ (ω : V), f ‘ n = F n := fun _ hn ↦ value_graphOfDefinable hDef hFMap hn
  have hf0 : f ‘ (0 : V) = A := by simpa only [F, ite_true] using hVal 0 zero_mem_ω
  have haDef : ℒₛₑₜ-function₁[V] (fun n ↦ μ ‘ (f ‘ n)) := by zdef
  have haMap : ∀ n ∈ (ω : V), μ ‘ (f ‘ n) ∈ (extendedNonnegativeReals : V) := fun n hn ↦
    range_subset_of_mem_function hμ _
      (value_mem_range hμ (range_subset_of_mem_function hf _ (value_mem_range hf hn)))
  let a := graphOfDefinable (ω : V) extendedNonnegativeReals (fun n ↦ μ ‘ (f ‘ n)) haDef
  have ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function haDef haMap
  have hAVal : ∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n) :=
    fun _ hn ↦ value_graphOfDefinable haDef haMap hn
  refine ⟨f, hf, fun _ hx ↦ mem_sUnion_iff.mpr ⟨f ‘ (0 : V), value_mem_range hf zero_mem_ω,
    hf0.symm ▸ hx⟩, a, ha, hAVal, ?_⟩
  refine hasExtendedNonnegativeSum_of_one_term ha
    (range_subset_of_mem_function hμ _ (value_mem_range hμ hA))
    (by rw [hAVal 0 zero_mem_ω, hf0]) fun n hn hn0 ↦ ?_
  rw [hAVal n hn, hVal n hn]
  simpa only [F, hn0, ite_false] using hZero

theorem coverOuterMeasureValue_eq_source {μ B A : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hEmpty : (∅ : V) ∈ B)
    (hZero : μ ‘ (∅ : V) = realZero) (hSub : IsExtendedCoverSubadditiveOn μ B)
    (hA : A ∈ B) : coverOuterMeasureValue μ B A = μ ‘ A :=
  extendedNonnegativeRealLE_antisymm
    (coverOuterMeasureValue_le_cost (countableCoverCost_of_source_member hμ hEmpty hZero hA))
    ((extendedNonnegativeInfimum_spec (fun _ hs ↦ (mem_countableCoverCosts.mp hs).1)).2 (μ ‘ A)
      ⟨range_subset_of_mem_function hμ _ (value_mem_range hμ hA),
        fun s hs ↦ hSub A hA s (mem_countableCoverCosts.mp hs).2⟩)

theorem coverOuterMeasureValue_empty {μ B : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hEmpty : (∅ : V) ∈ B)
    (hZero : μ ‘ (∅ : V) = realZero) : coverOuterMeasureValue μ B ∅ = realZero := by
  refine extendedNonnegativeRealLE_antisymm ?_
    (zero_extendedNonnegativeRealLE (coverOuterMeasureValue_mem μ B ∅))
  simpa only [hZero] using coverOuterMeasureValue_le_cost
    (countableCoverCost_of_source_member hμ hEmpty hZero hEmpty)

theorem exists_coverOuterMeasureCandidate {μ B X : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) (hEmpty : (∅ : V) ∈ B)
    (hZero : μ ‘ (∅ : V) = realZero) :
    ∃ ν, ν ∈ (extendedNonnegativeReals : V) ^ (℘ X) ∧
      (∀ A ⊆ X, ν ‘ A = coverOuterMeasureValue μ B A) ∧
      ν ‘ (∅ : V) = realZero ∧
      (∀ A ⊆ X, ∀ C ⊆ X, A ⊆ C → extendedNonnegativeRealLE (ν ‘ A) (ν ‘ C)) := by
  have hνDef : ℒₛₑₜ-function₁[V] (coverOuterMeasureValue μ B) := by zdef
  have hνMap : ∀ A ∈ ℘ X, coverOuterMeasureValue μ B A ∈ (extendedNonnegativeReals : V) :=
    fun A _ ↦ coverOuterMeasureValue_mem μ B A
  let ν := graphOfDefinable (℘ X) extendedNonnegativeReals (coverOuterMeasureValue μ B) hνDef
  have hν : ν ∈ (extendedNonnegativeReals : V) ^ (℘ X) :=
    graphOfDefinable_mem_function hνDef hνMap
  have hVal : ∀ A ⊆ X, ν ‘ A = coverOuterMeasureValue μ B A :=
    fun _ hA ↦ value_graphOfDefinable hνDef hνMap (mem_power_iff.mpr hA)
  exact ⟨ν, hν, hVal,
    (hVal ∅ (empty_subset X)).trans (coverOuterMeasureValue_empty hμ hEmpty hZero),
    fun A hA C hC hAC ↦ by rw [hVal A hA, hVal C hC]; exact coverOuterMeasureValue_mono hAC⟩

/-! ### Near-optimal cover approximation and countable selection -/

theorem IsExtendedNonnegativeInfimum.exists_lt {A l u : V}
    (hA : A ⊆ (extendedNonnegativeReals : V))
    (hl : IsExtendedNonnegativeInfimum A l) (hlu : realLT l u) :
    ∃ s ∈ A, realLT s u := by
  classical
  by_contra hNo
  have hu0 : realLE realZero u :=
    realLE_trans ((zero_extendedNonnegativeRealLE hl.1.1).to_realLE hlu.1) (realLE_of_realLT hlu)
  have huE : u ∈ (extendedNonnegativeReals : V) := mem_extendedNonnegativeReals.mpr (Or.inr hu0)
  have hLower : IsExtendedNonnegativeLowerBound A u := ⟨huE, fun s hs ↦ by
    rcases mem_extendedNonnegativeReals.mp (hA s hs) with rfl | hs0
    · exact extendedNonnegativeRealLE_infinity huE
    · rcases realLE_total hlu.2.1 hs0.2.1 with hus | hsu
      · exact ⟨huE, hA s hs, hus.2.2⟩
      · by_cases he : s = u
        · rw [he]; exact extendedNonnegativeRealLE_refl huE
        · exact (hNo ⟨s, hs, realLT_of_realLE_of_ne hsu he⟩).elim⟩
  exact ((ssubset_def (x := l) (y := u)).mp hlu.2.2).2
    (subset_antisymm (realLE_of_realLT hlu).2.2 (hl.2 u hLower).2.2)

theorem exists_countableCoverCost_lt {μ B A u : V}
    (hu : realLT (coverOuterMeasureValue μ B A) u) :
    ∃ s, IsCountableCoverCost μ B A s ∧ realLT s u := by
  obtain ⟨s, hs, hsu⟩ := (extendedNonnegativeInfimum_spec
    (A := countableCoverCosts μ B A)
    (fun _ ht ↦ (mem_countableCoverCosts.mp ht).1)).exists_lt
    (fun _ ht ↦ (mem_countableCoverCosts.mp ht).1) hu
  exact ⟨s, (mem_countableCoverCosts.mp hs).2, hsu⟩

theorem exists_countableCoverCost_lt_add {μ B A ε : V}
    (hFinite : coverOuterMeasureValue μ B A ∈ (reals : V)) (hε : realLT realZero ε) :
    ∃ s, IsCountableCoverCost μ B A s ∧
      realLT s (realAdd (coverOuterMeasureValue μ B A) ε) :=
  exists_countableCoverCost_lt (by
    simpa only [realAdd_zero_right hFinite] using realLT_add_left hFinite hε)

theorem exists_countable_nearOptimalCovers (hCC : HasCountableChoice V)
    {μ B t u : V}
    (hUpper : ∀ n ∈ (ω : V), realLT (coverOuterMeasureValue μ B (t ‘ n)) (u ‘ n)) :
    ∃ c ∈ (extendedNonnegativeReals : V) ^ (ω : V),
    ∃ F ∈ (B ^ (ω : V)) ^ (ω : V),
    ∃ a ∈ ((extendedNonnegativeReals : V) ^ (ω : V)) ^ (ω : V),
      ∀ n ∈ (ω : V), (t ‘ n) ⊆ ⋃ˢ (range (F ‘ n)) ∧
        (∀ k ∈ (ω : V), (a ‘ n) ‘ k = μ ‘ ((F ‘ n) ‘ k)) ∧
        HasExtendedNonnegativeSum (a ‘ n) (c ‘ n) ∧ realLT (c ‘ n) (u ‘ n) := by
  obtain ⟨c, hc, hCosts⟩ := hCC.select_definable_relation (CardLE.refl (ω : V))
    (fun n s ↦ IsCountableCoverCost μ B (t ‘ n) s ∧ realLT s (u ‘ n))
    (by zdef) (Y := extendedNonnegativeReals) fun n hn ↦ by
      obtain ⟨s, hs, hsu⟩ := exists_countableCoverCost_lt (hUpper n hn)
      have ⟨_, _, _, _, _, _, hSum⟩ := hs
      exact ⟨s, hSum.mem_extendedNonnegativeReals, hs, hsu⟩
  obtain ⟨F, hF, hCovers⟩ := hCC.select_definable_relation (CardLE.refl (ω : V))
    (fun n f ↦ (t ‘ n) ⊆ ⋃ˢ (range f) ∧
      ∃ b, b ∈ (extendedNonnegativeReals : V) ^ (ω : V) ∧
        (∀ k ∈ (ω : V), b ‘ k = μ ‘ (f ‘ k)) ∧ HasExtendedNonnegativeSum b (c ‘ n))
    (by zdef) (Y := B ^ (ω : V)) fun n hn ↦ by
      obtain ⟨f, hf, hCov, b, hb, hTerms, hSum⟩ := (hCosts n hn).1
      exact ⟨f, hf, hCov, b, hb, hTerms, hSum⟩
  obtain ⟨a, ha, hSums⟩ := hCC.select_definable_relation (CardLE.refl (ω : V))
    (fun n b ↦ (∀ k ∈ (ω : V), b ‘ k = μ ‘ ((F ‘ n) ‘ k)) ∧
      HasExtendedNonnegativeSum b (c ‘ n))
    (by zdef) (Y := (extendedNonnegativeReals : V) ^ (ω : V))
    (fun n hn ↦ (hCovers n hn).2)
  exact ⟨c, hc, F, hF, a, ha, fun n hn ↦
    ⟨(hCovers n hn).1, (hSums n hn).1, (hSums n hn).2, (hCosts n hn).2⟩⟩

theorem exists_countable_epsilonOptimalCovers (hCC : HasCountableChoice V)
    {μ B t ε : V}
    (hFinite : ∀ n ∈ (ω : V), coverOuterMeasureValue μ B (t ‘ n) ∈ (reals : V))
    (hε : ∀ n ∈ (ω : V), realLT realZero (ε ‘ n)) :
    ∃ c ∈ (extendedNonnegativeReals : V) ^ (ω : V),
    ∃ F ∈ (B ^ (ω : V)) ^ (ω : V),
    ∃ a ∈ ((extendedNonnegativeReals : V) ^ (ω : V)) ^ (ω : V),
      ∀ n ∈ (ω : V), (t ‘ n) ⊆ ⋃ˢ (range (F ‘ n)) ∧
        (∀ k ∈ (ω : V), (a ‘ n) ‘ k = μ ‘ ((F ‘ n) ‘ k)) ∧
        HasExtendedNonnegativeSum (a ‘ n) (c ‘ n) ∧
        realLT (c ‘ n) (realAdd (coverOuterMeasureValue μ B (t ‘ n)) (ε ‘ n)) := by
  have huDef : ℒₛₑₜ-function₁[V]
      (fun n ↦ realAdd (coverOuterMeasureValue μ B (t ‘ n)) (ε ‘ n)) := by zdef
  have huMap : ∀ n ∈ (ω : V), realAdd (coverOuterMeasureValue μ B (t ‘ n)) (ε ‘ n) ∈ (reals : V) :=
    fun n hn ↦ realAdd_mem_reals (hFinite n hn) (hε n hn).2.1
  let u := graphOfDefinable (ω : V) reals
    (fun n ↦ realAdd (coverOuterMeasureValue μ B (t ‘ n)) (ε ‘ n)) huDef
  have hVal : ∀ n ∈ (ω : V), u ‘ n = realAdd (coverOuterMeasureValue μ B (t ‘ n)) (ε ‘ n) :=
    fun _ hn ↦ value_graphOfDefinable huDef huMap hn
  obtain ⟨c, hc, F, hF, a, ha, hChosen⟩ :=
    exists_countable_nearOptimalCovers hCC (μ := μ) (B := B) (t := t) (u := u) fun n hn ↦ by
      rw [hVal n hn]
      simpa only [realAdd_zero_right (hFinite n hn)] using realLT_add_left (hFinite n hn) (hε n hn)
  exact ⟨c, hc, F, hF, a, ha, fun n hn ↦ by simpa only [hVal n hn] using hChosen n hn⟩

/-! ### Finite-mass and finite-excess cover approximations -/

theorem IsOuterMeasureOn.exists_countable_source_cover_mass_lt_add {ν μ B X A ε : V}
    (hν : IsOuterMeasureOn ν X) (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hBX : ∀ D ∈ B, D ⊆ X) (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hAX : A ⊆ X) (hFinite : ν ‘ A ∈ (reals : V)) (hε : realLT realZero ε) :
    ∃ H, H ⊆ B ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H ∧
      ⋃ˢ H ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ H) ∧
      realLT (ν ‘ (⋃ˢ H)) (realAdd (ν ‘ A) ε) := by
  have hCandidateFinite : coverOuterMeasureValue μ B A ∈ (reals : V) := by
    rwa [← hVal A hAX]
  obtain ⟨s, hCost, hSmall⟩ := exists_countableCoverCost_lt_add hCandidateFinite hε
  rw [← hVal A hAX] at hSmall
  obtain ⟨f, hf, hCover, a, ha, hTerms, hSum⟩ := hCost
  let H := range f
  have hHB : H ⊆ B := range_subset_of_mem_function hf
  have hCount : H ≤# (ω : V) :=
    range_cardLE_omega_of_mem_function_of_cardLE_omega hf (CardLE.refl _)
  have hCX : ⋃ˢ H ⊆ X := fun x hx ↦ by
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact hBX D (hHB D hD) x hxD
  have hCostBound := coverOuterMeasureValue_le_cost
    (show IsCountableCoverCost μ B (⋃ˢ H) s from ⟨f, hf, subset_refl _, a, ha, hTerms, hSum⟩)
  rw [← hVal (⋃ˢ H) hCX] at hCostBound
  have hUnionSmall : realLT (ν ‘ (⋃ˢ H)) (realAdd (ν ‘ A) ε) :=
    realLT_of_realLE_of_realLT (hCostBound.to_realLE hSmall.1) hSmall
  have hSourceGen : B ⊆ generatedSigmaAlgebra B X :=
    subset_generatedSigmaAlgebra (fun D hD ↦ mem_power_iff.mpr (hBX D hD))
  have hGenerated : ⋃ˢ H ∈ generatedSigmaAlgebra B X :=
    (generatedSigmaAlgebra_isSigmaAlgebra B X).2 H (subset_trans hHB hSourceGen) hCount
  have hUnionMeas : IsOuterMeasureMeasurable ν X (⋃ˢ H) :=
    mem_outerMeasureMeasurableSets.mp (hν.measurableSets_isSigmaAlgebra.2 H
      (fun D hD ↦ mem_outerMeasureMeasurableSets.mpr (hMeas D (hHB D hD))) hCount)
  exact ⟨H, hHB, hCount, hCover, hGenerated, hUnionMeas, hUnionSmall⟩

theorem IsOuterMeasureMeasurable.superset_value_eq_add {ν X A C : V}
    (hA : IsOuterMeasureMeasurable ν X A) (hC : C ⊆ X) (hAC : A ⊆ C) :
    ν ‘ C = extendedNonnegativeRealAdd (ν ‘ A) (ν ‘ (C \ A)) := by
  have he : C ∩ A = A := by
    ext x; exact ⟨fun hx ↦ (mem_inter_iff.mp hx).2, fun hx ↦ mem_inter_iff.mpr ⟨hAC x hx, hx⟩⟩
  simpa only [he] using hA.2 C hC

theorem IsOuterMeasureMeasurable.excess_le_of_cover_le_add {ν X A C ε : V}
    (hA : IsOuterMeasureMeasurable ν X A) (hν : IsOuterMeasureOn ν X)
    (hFinite : ν ‘ A ∈ (reals : V)) (hC : C ⊆ X) (hAC : A ⊆ C) (hε : realLE realZero ε)
    (hBound : extendedNonnegativeRealLE (ν ‘ C) (extendedNonnegativeRealAdd (ν ‘ A) ε)) :
    extendedNonnegativeRealLE (ν ‘ (C \ A)) ε := by
  rw [extendedNonnegativeRealAdd_eq_realAdd hFinite hε.2.1] at hBound
  have hCReal : ν ‘ C ∈ (reals : V) :=
    hBound.finite_of_right_real (realAdd_mem_reals hFinite hε.2.1)
  have hDiffC : C \ A ⊆ C := fun _ hx ↦ (mem_sdiff_iff.mp hx).1
  have hDiffReal := hν.value_real_of_subset_finite hC hDiffC hCReal
  have hSplit := hA.superset_value_eq_add hC hAC
  rw [extendedNonnegativeRealAdd_eq_realAdd hFinite hDiffReal] at hSplit
  have hCmp := hBound.to_realLE (realAdd_mem_reals hFinite hε.2.1)
  rw [hSplit] at hCmp
  have hSmall : realLE (ν ‘ (C \ A)) ε := by
    simpa only [realAdd_add_left_neg hFinite hDiffReal, realAdd_add_left_neg hFinite hε.2.1] using
      realLE_add_right hCmp (realNeg_mem_reals hFinite)
  exact ⟨hν.value_mem (subset_trans hDiffC hC),
    mem_extendedNonnegativeReals.mpr (Or.inr hε), hSmall.2.2⟩

theorem IsOuterMeasureMeasurable.excess_lt_of_cover_lt_add {ν X A C ε : V}
    (hA : IsOuterMeasureMeasurable ν X A) (hν : IsOuterMeasureOn ν X)
    (hFinite : ν ‘ A ∈ (reals : V)) (hC : C ⊆ X) (hAC : A ⊆ C)
    (hε : ε ∈ (reals : V)) (hBound : realLT (ν ‘ C) (realAdd (ν ‘ A) ε)) :
    realLT (ν ‘ (C \ A)) ε := by
  have hDiffC : C \ A ⊆ C := fun _ hx ↦ (mem_sdiff_iff.mp hx).1
  have hDiffReal := hν.value_real_of_subset_finite hC hDiffC hBound.1
  have hSplit := hA.superset_value_eq_add hC hAC
  rw [extendedNonnegativeRealAdd_eq_realAdd hFinite hDiffReal] at hSplit
  rw [hSplit] at hBound
  simpa only [realAdd_add_left_neg hFinite hDiffReal, realAdd_add_left_neg hFinite hε] using
    realLT_add_right hBound (realNeg_mem_reals hFinite)

theorem IsOuterMeasureOn.exists_countable_source_cover_excess_lt {ν μ B X A ε : V}
    (hν : IsOuterMeasureOn ν X) (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hBX : ∀ D ∈ B, D ⊆ X) (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hA : IsOuterMeasureMeasurable ν X A) (hFinite : ν ‘ A ∈ (reals : V))
    (hε : realLT realZero ε) :
    ∃ H, H ⊆ B ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H ∧
      ⋃ˢ H ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ H) ∧
      realLT (ν ‘ ((⋃ˢ H) \ A)) ε := by
  obtain ⟨H, hHB, hCount, hCover, hGenerated, hUnionMeas, hUnionSmall⟩ :=
    hν.exists_countable_source_cover_mass_lt_add hVal hBX hMeas hA.1 hFinite hε
  exact ⟨H, hHB, hCount, hCover, hGenerated, hUnionMeas,
    hA.excess_lt_of_cover_lt_add hν hFinite hUnionMeas.1 hCover hε.2.1 hUnionSmall⟩

theorem IsOuterMeasureOn.exists_semiring_cover_excess_lt {ν μ B X A ε : V}
    (hν : IsOuterMeasureOn ν X) (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X) (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hA : IsOuterMeasureMeasurable ν X A) (hFinite : ν ‘ A ∈ (reals : V))
    (hε : realLT realZero ε) :
    ∃ H, H ⊆ B ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H ∧
      ⋃ˢ H ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ H) ∧
      realLT (ν ‘ ((⋃ˢ H) \ A)) ε :=
  hν.exists_countable_source_cover_excess_lt hVal hB.1 hMeas hA hFinite hε

theorem IsOuterMeasureOn.exists_semiring_cover_excess_le {ν μ B X A ε : V}
    (hν : IsOuterMeasureOn ν X) (hVal : ∀ E ⊆ X, ν ‘ E = coverOuterMeasureValue μ B E)
    (hB : IsSemiringOfSubsetsOn B X) (hMeas : ∀ D ∈ B, IsOuterMeasureMeasurable ν X D)
    (hA : IsOuterMeasureMeasurable ν X A) (hFinite : ν ‘ A ∈ (reals : V))
    (hε : realLT realZero ε) :
    ∃ H, H ⊆ B ∧ H ≤# (ω : V) ∧ A ⊆ ⋃ˢ H ∧
      ⋃ˢ H ∈ generatedSigmaAlgebra B X ∧ IsOuterMeasureMeasurable ν X (⋃ˢ H) ∧
      extendedNonnegativeRealLE (ν ‘ ((⋃ˢ H) \ A)) ε := by
  obtain ⟨H, hHB, hCount, hCover, hGen, hMeasC, hSmall⟩ :=
    hν.exists_semiring_cover_excess_lt hVal hB hMeas hA hFinite hε
  exact ⟨H, hHB, hCount, hCover, hGen, hMeasC,
    hν.value_mem (fun x hx ↦ hMeasC.1 x (mem_sdiff_iff.mp hx).1),
    mem_extendedNonnegativeReals.mpr (Or.inr (realLE_of_realLT hε)),
    (realLE_of_realLT hSmall).2.2⟩

/-! ### Flattening double sequences and finite pair-prefix bounds -/

theorem exists_flattenedSequence {Y F e : V}
    (hF : F ∈ (Y ^ (ω : V)) ^ (ω : V))
    (he : Bijective e (ω : V) ((ω : V) ×ˢ (ω : V))) :
    ∃ f ∈ Y ^ (ω : V), ∀ j ∈ (ω : V),
      f ‘ j = (F ‘ (kpair.π₁ (e ‘ j))) ‘ (kpair.π₂ (e ‘ j)) := by
  have hDef : ℒₛₑₜ-function₁[V] (fun j ↦ (F ‘ (kpair.π₁ (e ‘ j))) ‘ (kpair.π₂ (e ‘ j))) := by zdef
  have hInto : ∀ j ∈ (ω : V), (F ‘ (kpair.π₁ (e ‘ j))) ‘ (kpair.π₂ (e ‘ j)) ∈ Y := fun j hj ↦ by
    obtain ⟨n, hn, k, hk, hPair⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hj))
    rw [hPair, kpair.π₁_kpair, kpair.π₂_kpair]
    have hFn := range_subset_of_mem_function hF _ (value_mem_range hF hn)
    exact range_subset_of_mem_function hFn _ (value_mem_range hFn hk)
  exact ⟨graphOfDefinable (ω : V) Y
    (fun j ↦ (F ‘ (kpair.π₁ (e ‘ j))) ‘ (kpair.π₂ (e ‘ j))) hDef,
    graphOfDefinable_mem_function hDef hInto,
    fun _ hj ↦ value_graphOfDefinable hDef hInto hj⟩

theorem flattenedSequence_contains_rows {Y F e f : V}
    (he : Bijective e (ω : V) ((ω : V) ×ˢ (ω : V))) (hf : f ∈ Y ^ (ω : V))
    (hVal : ∀ j ∈ (ω : V), f ‘ j = (F ‘ (kpair.π₁ (e ‘ j))) ‘ (kpair.π₂ (e ‘ j)))
    {n k : V} (hn : n ∈ (ω : V)) (hk : k ∈ (ω : V)) :
    (F ‘ n) ‘ k ∈ range f := by
  have hp : ⟨n, k⟩ₖ ∈ range e := he.2.2.symm ▸ kpair_mem_iff.mpr ⟨hn, hk⟩
  obtain ⟨j, hj⟩ := mem_range_iff.mp hp
  have hjω := (mem_of_mem_functions he.1 hj).1
  have hEq := hVal j hjω
  rw [value_eq_of_kpair_mem he.1 hj, kpair.π₁_kpair, kpair.π₂_kpair] at hEq
  exact hEq ▸ value_mem_range hf hjω

theorem flattenedSequence_covers_union {B t F T e f : V}
    (hF : F ∈ (B ^ (ω : V)) ^ (ω : V))
    (hCover : ∀ n ∈ (ω : V), (t ‘ n) ⊆ ⋃ˢ (range (F ‘ n)))
    (ht : t ∈ T ^ (ω : V))
    (he : Bijective e (ω : V) ((ω : V) ×ˢ (ω : V))) (hf : f ∈ B ^ (ω : V))
    (hVal : ∀ j ∈ (ω : V), f ‘ j = (F ‘ (kpair.π₁ (e ‘ j))) ‘ (kpair.π₂ (e ‘ j))) :
    ⋃ˢ (range t) ⊆ ⋃ˢ (range f) := fun x hx ↦ by
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
  obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
  have hn : n ∈ (ω : V) := (mem_of_mem_functions ht hnA).1
  obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp (hCover n hn x ((value_eq_of_kpair_mem ht hnA) ▸ hxA))
  obtain ⟨k, hkC⟩ := mem_range_iff.mp hC
  have hFn := range_subset_of_mem_function hF _ (value_mem_range hF hn)
  have hk := (mem_of_mem_functions hFn hkC).1
  exact mem_sUnion_iff.mpr ⟨(F ‘ n) ‘ k,
    flattenedSequence_contains_rows he hf hVal hn hk, (value_eq_of_kpair_mem hFn hkC) ▸ hxC⟩

theorem exists_flattenedCountableCoverCost {μ B t F T : V}
    (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B)
    (hF : F ∈ (B ^ (ω : V)) ^ (ω : V))
    (hCover : ∀ n ∈ (ω : V), (t ‘ n) ⊆ ⋃ˢ (range (F ‘ n)))
    (ht : t ∈ T ^ (ω : V)) :
    ∃ s, IsCountableCoverCost μ B (⋃ˢ (range t)) s := by
  obtain ⟨e, he⟩ := (prod_cardEQ_self_of_isCardinal_of_ω_subset
    (V := V) isCardinal_ω (subset_refl (ω : V))).symm.exists_bijective
  obtain ⟨f, hf, hVal⟩ := exists_flattenedSequence hF he
  have hUnion := flattenedSequence_covers_union hF hCover ht he hf hVal
  have haDef : ℒₛₑₜ-function₁[V] (fun k ↦ μ ‘ (f ‘ k)) := by zdef
  have haMap : ∀ k ∈ (ω : V), μ ‘ (f ‘ k) ∈ (extendedNonnegativeReals : V) := fun k hk ↦
    range_subset_of_mem_function hμ _
      (value_mem_range hμ (range_subset_of_mem_function hf _ (value_mem_range hf hk)))
  let a := graphOfDefinable (ω : V) extendedNonnegativeReals (fun k ↦ μ ‘ (f ‘ k)) haDef
  have ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function haDef haMap
  obtain ⟨s, hSum⟩ := exists_extendedNonnegativeSum ha
  exact ⟨s, f, hf, hUnion, a, ha, fun _ hk ↦ value_graphOfDefinable haDef haMap hk, hSum⟩

theorem finite_prefix_bounded {f : V} (hf : f ∈ (ω : V) ^ (ω : V)) :
    ∀ N ∈ (ω : V), ∃ M ∈ (ω : V), ∀ j ∈ N, f ‘ j ∈ M := by
  apply naturalNumber_induction (fun N ↦ ∃ M ∈ (ω : V), ∀ j ∈ N, f ‘ j ∈ M) (by zdef)
  · exact ⟨0, zero_mem_ω, fun _ hj ↦ (not_mem_empty hj).elim⟩
  · intro N hN ih
    obtain ⟨M, hM, hBound⟩ := ih
    have ha := range_subset_of_mem_function hf _ (value_mem_range hf hN)
    have : IsOrdinal M := IsOrdinal.nat hM
    have : IsOrdinal (f ‘ N) := IsOrdinal.nat ha
    rcases IsOrdinal.subset_or_supset (α := M) (β := f ‘ N) with hMa | haM
    · refine ⟨succ (f ‘ N), ω_succ_closed ha, fun j hj ↦ ?_⟩
      rcases mem_succ_iff.mp hj with rfl | hj
      · exact mem_succ_self _
      · exact mem_succ_iff.mpr (Or.inr (hMa _ (hBound j hj)))
    · refine ⟨succ M, ω_succ_closed hM, fun j hj ↦ ?_⟩
      rcases mem_succ_iff.mp hj with rfl | hj
      · rcases IsOrdinal.subset_iff.mp haM with hEq | hLt
        · exact mem_succ_iff.mpr (Or.inl hEq)
        · exact mem_succ_iff.mpr (Or.inr hLt)
      · exact mem_succ_iff.mpr (Or.inr (hBound j hj))

theorem finite_pair_prefix_in_rectangle {e N : V}
    (he : e ∈ ((ω : V) ×ˢ (ω : V)) ^ (ω : V)) (hN : N ∈ (ω : V)) :
    ∃ M ∈ (ω : V), ∃ K ∈ (ω : V), ∀ j ∈ N, e ‘ j ∈ M ×ˢ K := by
  have hPair : ∀ j ∈ (ω : V), kpair.π₁ (e ‘ j) ∈ (ω : V) ∧ kpair.π₂ (e ‘ j) ∈ (ω : V) :=
    fun j hj ↦ by
      obtain ⟨n, hn, k, hk, hEq⟩ := mem_prod_iff.mp
        (range_subset_of_mem_function he _ (value_mem_range he hj))
      simpa only [hEq, kpair.π₁_kpair, kpair.π₂_kpair] using And.intro hn hk
  have hfDef : ℒₛₑₜ-function₁[V] (fun j ↦ kpair.π₁ (e ‘ j)) := by zdef
  have hgDef : ℒₛₑₜ-function₁[V] (fun j ↦ kpair.π₂ (e ‘ j)) := by zdef
  let f := graphOfDefinable (ω : V) ω (fun j ↦ kpair.π₁ (e ‘ j)) hfDef
  let g := graphOfDefinable (ω : V) ω (fun j ↦ kpair.π₂ (e ‘ j)) hgDef
  have hf : f ∈ (ω : V) ^ (ω : V) := graphOfDefinable_mem_function hfDef fun j hj ↦ (hPair j hj).1
  have hg : g ∈ (ω : V) ^ (ω : V) := graphOfDefinable_mem_function hgDef fun j hj ↦ (hPair j hj).2
  obtain ⟨M, hM, hMBound⟩ := finite_prefix_bounded hf N hN
  obtain ⟨K, hK, hKBound⟩ := finite_prefix_bounded hg N hN
  refine ⟨M, hM, K, hK, fun j hj ↦ ?_⟩
  have hjω := IsOrdinal.ω.transitive _ hN _ hj
  have hFVal := value_graphOfDefinable hfDef (fun j hj ↦ (hPair j hj).1) hjω
  have hGVal := value_graphOfDefinable hgDef (fun j hj ↦ (hPair j hj).2) hjω
  obtain ⟨n, _, k, _, hEq⟩ := mem_prod_iff.mp
    (range_subset_of_mem_function he _ (value_mem_range he hjω))
  rw [hEq, kpair.π₁_kpair] at hFVal
  rw [hEq, kpair.π₂_kpair] at hGVal
  rw [hEq]
  exact kpair_mem_iff.mpr ⟨hFVal ▸ hMBound j hj, hGVal ▸ hKBound j hj⟩

end FFL.FirstOrder.SetTheory
