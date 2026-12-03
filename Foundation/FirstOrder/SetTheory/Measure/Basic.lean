module

public import Foundation.FirstOrder.SetTheory.Filter.Uniform
public import Foundation.FirstOrder.SetTheory.Measure.Series

/-!
# Set Measures, Conull Filters, Ultrafilter Indicators, and Null Ideals

This file develops the basic theory of set-coded real-valued countably additive measures in `ZF`:
- `σ`-algebras of subsets (`IsSigmaAlgebraOfSubsetsOn`, `powerSet_isSigmaAlgebra`) and
  disjointization of countable sequences (`IsSigmaAlgebraOfSubsetsOn.disjointize`);
- finite nonnegative countably additive measures (`IsMeasureOn`), probability measures
  (`IsProbabilityMeasureOn`), singleton-null measures (`IsNontrivialMeasureOn`), two-valued
  measures (`IsTwoValuedMeasureOn`), and measure atoms (`IsMeasureAtom`);
- finite additivity (`IsMeasureOn.add_disjoint`), splitting of non-atoms
  (`IsMeasureOn.split_of_not_atom`), and countable null unions (`IsMeasureOn.null_countable_union`);
- localized conull `σ`-complete filters (`measureConullFilter`,
  `IsMeasureOn.atom_conull_ultrafilter`) and measure-one sets (`measureOneSets`);
- ultrafilter indicators (`ultrafilterMeasure`, `IsUltrafilterOn.indicator_isMeasure`) and the
  equivalence between nonprincipal `σ`-complete ultrafilters and nontrivial two-valued probability
  measures (`nonprincipalSigmaUltrafilter_iff_nontrivialTwoValuedProbabilityMeasure`);
- measure null ideals (`measureNullIdeal`, `IsProbabilityMeasureOn.nullIdeal_sigmaComplete`),
  least probability-measure cardinals (`IsLeastProbabilityMeasureCardinal`), and uncountability of
  singleton-null probability spaces (`HasNontrivialProbabilityMeasure.not_countable`).

## References
- [Jec03], Chapter 10 (Measurable Cardinals: Two-Valued and Real-Valued Measures).
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Sigma-algebras and countably additive measures -/

/-- Closure under actual countable unions. -/
def IsSigmaAlgebraOfSubsetsOn (B X : V) : Prop :=
  IsAlgebraOfSubsetsOn B X ∧
  ∀ H, H ⊆ B → H ≤# (ω : V) → ⋃ˢ H ∈ B

instance IsSigmaAlgebraOfSubsetsOn.definable :
    ℒₛₑₜ-relation[V] IsSigmaAlgebraOfSubsetsOn := by
  unfold IsSigmaAlgebraOfSubsetsOn
  zdef

theorem powerSet_isSigmaAlgebra (X : V) : IsSigmaAlgebraOfSubsetsOn (℘ X) X := by
  refine ⟨powerSet_isAlgebraOfSubsets X, fun H hH _ ↦ mem_power_iff.mpr fun x hx ↦ ?_⟩
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
  exact mem_power_iff.mp (hH A hA) x hxA

/-- A finite, nonnegative, real-valued countably additive measure. -/
def IsMeasureOn (μ B X : V) : Prop :=
  IsSigmaAlgebraOfSubsetsOn B X ∧ μ ∈ (reals : V) ^ B ∧
  μ ‘ (∅ : V) = realZero ∧
  (∀ A ∈ B, ∀ C ∈ B, A ⊆ C → realLE (μ ‘ A) (μ ‘ C)) ∧
  ∀ f, f ∈ B ^ (ω : V) →
    (∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) →
    ∃ a, a ∈ (reals : V) ^ (ω : V) ∧
      (∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) ∧
      HasNonnegativeRealSum a (μ ‘ (⋃ˢ (range f)))

instance IsMeasureOn.definable : ℒₛₑₜ-relation₃[V] IsMeasureOn := by
  unfold IsMeasureOn realZero
  zdef

def IsProbabilityMeasureOn (μ B X : V) : Prop :=
  IsMeasureOn μ B X ∧ μ ‘ X = realOne

/-- Singleton-null measure on `(X, B)`. -/
def IsNontrivialMeasureOn (μ B X : V) : Prop :=
  IsMeasureOn μ B X ∧ ∀ x ∈ X, ({x} : V) ∈ B ∧ μ ‘ ({x} : V) = realZero

def IsTwoValuedMeasureOn (μ B X : V) : Prop :=
  IsMeasureOn μ B X ∧ ∀ A ∈ B, μ ‘ A = realZero ∨ μ ‘ A = realOne

def IsMeasureAtom (μ B A : V) : Prop :=
  A ∈ B ∧ μ ‘ A ≠ realZero ∧
  ∀ C ∈ B, C ⊆ A → μ ‘ C = realZero ∨ μ ‘ C = μ ‘ A

instance IsProbabilityMeasureOn.definable : ℒₛₑₜ-relation₃[V] IsProbabilityMeasureOn := by
  unfold IsProbabilityMeasureOn realOne
  zdef

instance IsNontrivialMeasureOn.definable : ℒₛₑₜ-relation₃[V] IsNontrivialMeasureOn := by
  unfold IsNontrivialMeasureOn realZero
  zdef

instance IsTwoValuedMeasureOn.definable : ℒₛₑₜ-relation₃[V] IsTwoValuedMeasureOn := by
  unfold IsTwoValuedMeasureOn realZero realOne
  zdef

instance IsMeasureAtom.definable : ℒₛₑₜ-relation₃[V] IsMeasureAtom := by
  unfold IsMeasureAtom realZero
  zdef

theorem IsMeasureOn.nonneg {μ B X A : V} (h : IsMeasureOn μ B X) (hA : A ∈ B) :
    realLE realZero (μ ‘ A) := by
  have hh := h.2.2.2.1 ∅ h.1.1.empty_mem A hA (empty_subset A)
  simpa only [h.2.2.1] using hh

theorem IsMeasureOn.le_total {μ B X A : V} (h : IsMeasureOn μ B X) (hA : A ∈ B) :
    realLE (μ ‘ A) (μ ‘ X) :=
  h.2.2.2.1 A hA X h.1.1.space_mem (h.1.1.subset_space A hA)

theorem IsMeasureOn.eq_zero_of_total_eq_zero {μ B X A : V}
    (h : IsMeasureOn μ B X) (hX : μ ‘ X = realZero) (hA : A ∈ B) :
    μ ‘ A = realZero := by
  apply realLE_antisymm _ (h.nonneg hA)
  simpa only [hX] using h.le_total hA

theorem IsTwoValuedMeasureOn.isProbability_of_nonzero {μ B X : V}
    (h : IsTwoValuedMeasureOn μ B X) (hne : ∃ A ∈ B, μ ‘ A ≠ realZero) :
    IsProbabilityMeasureOn μ B X := by
  refine ⟨h.1, ?_⟩
  rcases h.2 X h.1.1.1.space_mem with hz | ho
  · obtain ⟨A, hA, hn⟩ := hne
    exact (hn (h.1.eq_zero_of_total_eq_zero hz hA)).elim
  · exact ho

theorem IsMeasureOn.positive_iff_ne_zero {μ B X A : V}
    (h : IsMeasureOn μ B X) (hA : A ∈ B) :
    realLT realZero (μ ‘ A) ↔ μ ‘ A ≠ realZero :=
  ⟨fun hp he ↦ realLT_irrefl (he ▸ hp), fun hn ↦ realLT_of_realLE_of_ne (h.nonneg hA) hn.symm⟩

/-- Failure of atomicity gives a measurable part with strictly intermediate mass. -/
theorem IsMeasureOn.exists_intermediate_of_not_atom {μ B X A : V}
    (h : IsMeasureOn μ B X) (hA : A ∈ B) (hpos : μ ‘ A ≠ realZero)
    (hna : ¬ IsMeasureAtom μ B A) :
    ∃ C ∈ B, C ⊆ A ∧ realLT realZero (μ ‘ C) ∧ realLT (μ ‘ C) (μ ‘ A) := by
  have hn : ¬ ∀ C ∈ B, C ⊆ A → μ ‘ C = realZero ∨ μ ‘ C = μ ‘ A :=
    fun hh ↦ hna ⟨hA, hpos, hh⟩
  push Not at hn
  obtain ⟨C, hC, hCA, hC0, hCeq⟩ := hn
  exact ⟨C, hC, hCA, (h.positive_iff_ne_zero hC).mpr hC0,
    realLT_of_realLE_of_ne (h.2.2.2.1 C hC A hA hCA) hCeq⟩

/-! ### Finite additivity and countable null unions -/

theorem IsMeasureOn.add_disjoint {μ B X A C : V} (h : IsMeasureOn μ B X)
    (hA : A ∈ B) (hC : C ∈ B) (hd : A ∩ C = ∅) :
    μ ‘ (A ∪ C) = realAdd (μ ‘ A) (μ ‘ C) := by
  classical
  let F : V → V := fun n ↦ if n = 0 then A else if n = 1 then C else ∅
  have hF : ℒₛₑₜ-function₁[V] F := by
    have hh : ℒₛₑₜ-relation[V] (fun z n ↦
        (n = 0 ∧ z = A) ∨ (n ≠ 0 ∧ n = 1 ∧ z = C) ∨
          (n ≠ 0 ∧ n ≠ 1 ∧ z = ∅)) := by zdef
    apply hh.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split_ifs <;> simp_all
  have hFB : ∀ n ∈ (ω : V), F n ∈ B := by
    intro n _
    dsimp [F]
    split_ifs <;> first | exact hA | exact hC | exact h.1.1.empty_mem
  let f := graphOfDefinable (ω : V) B F hF
  have hf : f ∈ B ^ (ω : V) := graphOfDefinable_mem_function hF hFB
  have hv (n : V) (hn : n ∈ (ω : V)) : f ‘ n = F n := value_graphOfDefinable hF hFB hn
  have hv0 : f ‘ (0 : V) = A := by simpa [F] using hv 0 zero_mem_ω
  have hv1 : f ‘ (1 : V) = C := by simpa [F, one_ne_zero] using hv 1 one_mem_ω
  have hdisj : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅ := by
    intro i hi j hj hij
    rw [hv i hi, hv j hj]
    dsimp [F]
    split_ifs <;> simp_all [inter_comm]
  have hu : ⋃ˢ (range f) = A ∪ C := by
    ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
      have hn := (mem_of_mem_functions hf hnD).1
      have he : F n = D := (hv n hn).symm.trans (value_eq_of_kpair_mem hf hnD)
      rw [← he] at hxD
      dsimp [F] at hxD
      split_ifs at hxD
      · exact mem_union_iff.mpr (Or.inl hxD)
      · exact mem_union_iff.mpr (Or.inr hxD)
      · exact (not_mem_empty hxD).elim
    · intro hx
      rcases mem_union_iff.mp hx with hx | hx
      · exact mem_sUnion_iff.mpr ⟨f ‘ (0 : V), value_mem_range hf zero_mem_ω, hv0.symm ▸ hx⟩
      · exact mem_sUnion_iff.mpr ⟨f ‘ (1 : V), value_mem_range hf one_mem_ω, hv1.symm ▸ hx⟩
  obtain ⟨a, _, ha, hs⟩ := h.2.2.2.2 f hf hdisj
  rw [hu] at hs
  apply hs.eq_add_of_two_terms (by rw [ha 0 zero_mem_ω, hv0]) (by rw [ha 1 one_mem_ω, hv1])
  intro n hn hn0 hn1
  rw [ha n hn, hv n hn]
  simpa [F, hn0, hn1] using h.2.2.1

theorem IsAlgebraOfSubsetsOn.diff_mem {B X A C : V} (h : IsAlgebraOfSubsetsOn B X)
    (hA : A ∈ B) (hC : C ∈ B) : A \ C ∈ B := by
  have he : A \ C = A ∩ (X \ C) := by
    ext x
    have hh := h.subset_space A hA x
    simp only [mem_sdiff_iff, mem_inter_iff]
    tauto
  rw [he]
  exact h.inter_mem A hA _ (h.compl_mem C hC)

/-- A non-atom of positive measure splits into two positive measurable pieces. -/
theorem IsMeasureOn.split_of_not_atom {μ B X A : V}
    (h : IsMeasureOn μ B X) (hA : A ∈ B) (hpos : μ ‘ A ≠ realZero)
    (hna : ¬ IsMeasureAtom μ B A) :
    ∃ C ∈ B, ∃ D ∈ B, C ∪ D = A ∧ C ∩ D = ∅ ∧
      realLT realZero (μ ‘ C) ∧ realLT realZero (μ ‘ D) := by
  obtain ⟨C, hC, hCA, hCpos, hClt⟩ := h.exists_intermediate_of_not_atom hA hpos hna
  have hD := h.1.1.diff_mem hA hC
  have hu : C ∪ (A \ C) = A := by
    ext x
    have hh := hCA x
    simp only [mem_union_iff, mem_sdiff_iff]
    tauto
  have hd : C ∩ (A \ C) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_sdiff_iff, not_mem_empty]
    tauto
  refine ⟨C, hC, A \ C, hD, hu, hd, hCpos, (h.positive_iff_ne_zero hD).mpr fun hz ↦ ?_⟩
  have he := h.add_disjoint hC hD hd
  rw [hu, hz, realAdd_zero_right hCpos.2.1] at he
  exact realLT_irrefl (he ▸ hClt)

theorem IsMeasureOn.null_of_subset {μ B X A C : V} (h : IsMeasureOn μ B X)
    (hA : A ∈ B) (hC : C ∈ B) (hCA : C ⊆ A) (hz : μ ‘ A = realZero) :
    μ ‘ C = realZero := by
  apply realLE_antisymm _ (h.nonneg hC)
  simpa only [hz] using h.2.2.2.1 C hC A hA hCA

/-- Disjointization by subtracting the preceding values of a sequence. -/
theorem IsSigmaAlgebraOfSubsetsOn.disjointize {B X f : V}
    (hB : IsSigmaAlgebraOfSubsetsOn B X) (hf : f ∈ B ^ (ω : V)) :
    ∃ g ∈ B ^ (ω : V),
      (∀ n ∈ (ω : V), g ‘ n ⊆ f ‘ n) ∧
      (∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅) ∧
      ⋃ˢ (range g) = ⋃ˢ (range f) := by
  let D : V → V := fun n ↦ (f ‘ n) \ ⋃ˢ (f “ n)
  have hD : ℒₛₑₜ-function₁[V] D := by unfold D; zdef
  have hfB (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ B :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hDB : ∀ n ∈ (ω : V), D n ∈ B := by
    intro n hn
    have hr := restrict_mem_function_of_subset hf (IsOrdinal.ω.transitive _ hn)
    have hsmall := range_cardLE_omega_of_mem_function_of_cardLE_omega hr
      (cardLE_of_subset (IsOrdinal.ω.transitive _ hn))
    exact hB.1.diff_mem (hfB n hn) (hB.2 _ (range_subset_of_mem_function hr) hsmall)
  let g := graphOfDefinable (ω : V) B D hD
  have hg : g ∈ B ^ (ω : V) := graphOfDefinable_mem_function hD hDB
  have hv (n : V) (hn : n ∈ (ω : V)) : g ‘ n = D n := value_graphOfDefinable hD hDB hn
  have hprior {i j x : V} (hi : i ∈ (ω : V)) (hij : i ∈ j) (hx : x ∈ f ‘ i) :
      x ∈ ⋃ˢ (f “ j) := by
    obtain ⟨y, _, hy⟩ := exists_of_mem_function hf i hi
    exact mem_sUnion_iff.mpr ⟨y, mem_image_iff.mpr ⟨i, hij, hy⟩,
      value_eq_of_kpair_mem hf hy ▸ hx⟩
  have hsub : ∀ n ∈ (ω : V), g ‘ n ⊆ f ‘ n := fun n hn _ hx ↦
    (mem_sdiff_iff.mp (hv n hn ▸ hx)).1
  refine ⟨g, hg, hsub, fun i hi j hj hij ↦ ?_, subset_antisymm ?_ ?_⟩
  · ext x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
    rw [hv i hi] at hxi
    rw [hv j hj] at hxj
    have : IsOrdinal i := IsOrdinal.nat hi
    have : IsOrdinal j := IsOrdinal.nat hj
    rcases IsOrdinal.mem_trichotomy i j with hlt | he | hgt
    · exact (mem_sdiff_iff.mp hxj).2 (hprior hi hlt (mem_sdiff_iff.mp hxi).1)
    · exact hij he
    · exact (mem_sdiff_iff.mp hxi).2 (hprior hj hgt (mem_sdiff_iff.mp hxj).1)
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
    have hn := (mem_of_mem_functions hg hnA).1
    have he := value_eq_of_kpair_mem hg hnA
    exact mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, hsub n hn x (he.symm ▸ hxA)⟩
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
    have hn := (mem_of_mem_functions hf hnA).1
    have he := value_eq_of_kpair_mem hf hnA
    let M := sep (ω : V) (fun i ↦ x ∈ f ‘ i) (by zdef)
    have : IsNonempty M := ⟨n, mem_sep_iff.mpr ⟨hn, he.symm ▸ hxA⟩⟩
    have hiM : ⋂ˢ M ∈ M := IsOrdinal.sInter_mem fun _ hm ↦ IsOrdinal.nat (mem_sep_iff.mp hm).1
    obtain ⟨hi, hxi⟩ := mem_sep_iff.mp hiM
    refine mem_sUnion_iff.mpr ⟨g ‘ (⋂ˢ M), value_mem_range hg hi, ?_⟩
    rw [hv _ hi]
    refine mem_sdiff_iff.mpr ⟨hxi, fun hxprev ↦ ?_⟩
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxprev
    obtain ⟨j, hji, hjC⟩ := mem_image_iff.mp hC
    have hj := (mem_of_mem_functions hf hjC).1
    have hjM : j ∈ M := mem_sep_iff.mpr ⟨hj, (value_eq_of_kpair_mem hf hjC).symm ▸ hxC⟩
    exact mem_irrefl j ((mem_sInter_iff.mp hji).2 j hjM)

theorem IsMeasureOn.null_sequence_union {μ B X f : V} (h : IsMeasureOn μ B X)
    (hf : f ∈ B ^ (ω : V)) (hz : ∀ n ∈ (ω : V), μ ‘ (f ‘ n) = realZero) :
    μ ‘ (⋃ˢ (range f)) = realZero := by
  obtain ⟨g, hg, hsub, hdisj, hu⟩ := h.1.disjointize hf
  obtain ⟨a, _, ha, hs⟩ := h.2.2.2.2 g hg hdisj
  rw [← hu]
  refine hs.eq_zero_of_terms_zero fun n hn ↦ ?_
  rw [ha n hn]
  exact h.null_of_subset
    (range_subset_of_mem_function hf _ (value_mem_range hf hn))
    (range_subset_of_mem_function hg _ (value_mem_range hg hn)) (hsub n hn) (hz n hn)

/-- Countable unions of null measurable sets are null in `ZF`. -/
theorem IsMeasureOn.null_countable_union {μ B X H : V} (h : IsMeasureOn μ B X)
    (hH : H ⊆ B) (hsmall : H ≤# (ω : V))
    (hz : ∀ A ∈ H, μ ‘ A = realZero) : μ ‘ (⋃ˢ H) = realZero := by
  by_cases he : H = ∅
  · simpa [he] using h.2.2.1
  obtain ⟨f, hf, hr⟩ := exists_surjection_of_cardLE (ne_empty_iff_isNonempty.mp he) hsmall
  have hfB : f ∈ B ^ (ω : V) := mem_function_of_mem_function_of_subset hf hH
  rw [← hr]
  exact h.null_sequence_union hfB fun n hn ↦
    hz _ (range_subset_of_mem_function hf _ (value_mem_range hf hn))

/-! ### Conull filters and two-valued measures vs. ultrafilters -/

/-- Sets containing almost all of `A`, viewed as subsets of `X`. -/
noncomputable def measureConullFilter (μ X A : V) : V :=
  sep (℘ X) (fun C ↦ μ ‘ (A \ C) = realZero) (by unfold realZero; zdef)

@[simp] theorem mem_measureConullFilter {μ X A C : V} :
    C ∈ measureConullFilter μ X A ↔ C ⊆ X ∧ μ ‘ (A \ C) = realZero := by
  simp only [measureConullFilter, mem_sep_iff, mem_power_iff]

instance measureConullFilter.definable : ℒₛₑₜ-function₃[V] measureConullFilter := by
  have hd : ℒₛₑₜ-relation₄[V] (fun F μ X A ↦ ∀ C,
      C ∈ F ↔ C ⊆ X ∧ μ ‘ (A \ C) = realZero) := by unfold realZero; zdef
  apply hd.of_iff
  intro v
  change v 0 = measureConullFilter (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_measureConullFilter]

theorem IsMeasureOn.null_union {μ B X C D : V} (h : IsMeasureOn μ B X)
    (hC : C ∈ B) (hD : D ∈ B) (hzC : μ ‘ C = realZero) (hzD : μ ‘ D = realZero) :
    μ ‘ (C ∪ D) = realZero := by
  have hm := h.1.1.diff_mem hD hC
  have hz := h.null_of_subset hD hm (fun _ hx ↦ (mem_sdiff_iff.mp hx).1) hzD
  have hd : C ∩ (D \ C) = ∅ := by
    ext x; simp only [mem_inter_iff, mem_sdiff_iff, not_mem_empty]; tauto
  have hu : C ∪ (D \ C) = C ∪ D := by
    ext x; simp only [mem_union_iff, mem_sdiff_iff]; tauto
  simpa only [hu, hzC, hz, realAdd_zero_right realZero_mem_reals] using h.add_disjoint hC hm hd

/-- Almost-full-measure subsets of a positive set form a `σ`-complete filter. -/
theorem IsMeasureOn.conullFilter_sigmaComplete {μ X A : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) (hpos : μ ‘ A ≠ realZero) :
    IsSigmaCompleteFilterOn (measureConullFilter μ X A) X := by
  have hdiff (C : V) : A \ C ∈ ℘ X :=
    mem_power_iff.mpr fun _ hx ↦ hA _ (mem_sdiff_iff.mp hx).1
  have hfilter : IsFilterOn (measureConullFilter μ X A) X := by
    constructor
    · intro _ hC; exact (mem_measureConullFilter.mp hC).1
    · refine mem_measureConullFilter.mpr ⟨subset_refl _, ?_⟩
      have he : A \ X = ∅ := by
        ext x; have hh := hA x; simp only [mem_sdiff_iff, not_mem_empty]; tauto
      exact he.symm ▸ h.2.2.1
    · intro he
      have hz := (mem_measureConullFilter.mp he).2
      have hh : A \ (∅ : V) = A := by ext x; simp
      exact hpos (hh ▸ hz)
    · intro C hC D hD
      obtain ⟨hCX, hzC⟩ := mem_measureConullFilter.mp hC
      obtain ⟨_, hzD⟩ := mem_measureConullFilter.mp hD
      refine mem_measureConullFilter.mpr ⟨fun _ hx ↦ hCX _ (mem_inter_iff.mp hx).1, ?_⟩
      have he : A \ (C ∩ D) = (A \ C) ∪ (A \ D) := by
        ext x; simp only [mem_sdiff_iff, mem_inter_iff, mem_union_iff]; tauto
      rw [he]
      exact h.null_union (hdiff C) (hdiff D) hzC hzD
    · intro C hC D hCD hDX
      refine mem_measureConullFilter.mpr ⟨hDX,
        h.null_of_subset (hdiff C) (hdiff D) (fun _ hx ↦ ?_) (mem_measureConullFilter.mp hC).2⟩
      obtain ⟨hxA, hxD⟩ := mem_sdiff_iff.mp hx
      exact mem_sdiff_iff.mpr ⟨hxA, fun hxC ↦ hxD (hCD _ hxC)⟩
  refine ⟨hfilter, fun H hH hsmall ↦ ?_⟩
  have hfDef : ℒₛₑₜ-function₁[V] (fun C ↦ A \ C) := by zdef
  have hfMap : ∀ C ∈ H, A \ C ∈ ℘ X := fun C _ ↦ hdiff C
  let f := graphOfDefinable H (℘ X) (fun C ↦ A \ C) hfDef
  have hf : f ∈ (℘ X) ^ H := graphOfDefinable_mem_function hfDef hfMap
  have hv (C : V) (hC : C ∈ H) : f ‘ C = A \ C := value_graphOfDefinable hfDef hfMap hC
  have hz : ∀ D ∈ range f, μ ‘ D = realZero := by
    intro D hD
    obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
    have hC := (mem_of_mem_functions hf hCD).1
    rw [(value_eq_of_kpair_mem hf hCD).symm.trans (hv C hC)]
    exact (mem_measureConullFilter.mp (hH C hC)).2
  have hu : ⋃ˢ (range f) = A \ intersectionWithin X H := by
    ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
      have hC := (mem_of_mem_functions hf hCD).1
      rw [(value_eq_of_kpair_mem hf hCD).symm.trans (hv C hC)] at hxD
      obtain ⟨hxA, hxC⟩ := mem_sdiff_iff.mp hxD
      exact mem_sdiff_iff.mpr ⟨hxA, fun hh ↦ hxC ((mem_intersectionWithin.mp hh).2 C hC)⟩
    · intro hx
      obtain ⟨hxA, hxI⟩ := mem_sdiff_iff.mp hx
      have hn : ¬ ∀ C ∈ H, x ∈ C := fun hh ↦ hxI (mem_intersectionWithin.mpr ⟨hA x hxA, hh⟩)
      push Not at hn
      obtain ⟨C, hC, hxC⟩ := hn
      exact mem_sUnion_iff.mpr ⟨f ‘ C, value_mem_range hf hC,
        (hv C hC).symm ▸ mem_sdiff_iff.mpr ⟨hxA, hxC⟩⟩
  refine mem_measureConullFilter.mpr ⟨fun _ hx ↦ (mem_intersectionWithin.mp hx).1, ?_⟩
  rw [← hu]
  exact h.null_countable_union (range_subset_of_mem_function hf)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hf hsmall) hz

theorem IsMeasureOn.conull_iff_full_inter {μ X A C : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) :
    μ ‘ (A \ C) = realZero ↔ μ ‘ (C ∩ A) = μ ‘ A := by
  have hi : C ∩ A ∈ ℘ X := mem_power_iff.mpr fun _ hx ↦ hA _ (mem_inter_iff.mp hx).2
  have hd : A \ C ∈ ℘ X := mem_power_iff.mpr fun _ hx ↦ hA _ (mem_sdiff_iff.mp hx).1
  have hu : (C ∩ A) ∪ (A \ C) = A := by
    ext x; simp only [mem_inter_iff, mem_union_iff, mem_sdiff_iff]; tauto
  have hdisj : (C ∩ A) ∩ (A \ C) = ∅ := by
    ext x; simp only [mem_inter_iff, mem_sdiff_iff, not_mem_empty]; tauto
  have he := h.add_disjoint hi hd hdisj
  rw [hu] at he
  have hiR := (h.nonneg hi).2.1
  constructor
  · intro hz
    rw [hz, realAdd_zero_right hiR] at he
    exact he.symm
  · intro hf
    apply realAdd_left_cancel (h.nonneg hd).2.1 realZero_mem_reals hiR
    rw [← he, realAdd_zero_right hiR, hf]

/-- A measure atom yields a `σ`-complete ultrafilter on the whole space. -/
theorem IsMeasureOn.atom_conull_ultrafilter {μ X A : V}
    (h : IsMeasureOn μ (℘ X) X) (ha : IsMeasureAtom μ (℘ X) A) :
    IsUltrafilterOn (measureConullFilter μ X A) X ∧
      IsSigmaCompleteFilterOn (measureConullFilter μ X A) X := by
  have hAX := mem_power_iff.mp ha.1
  have hs := h.conullFilter_sigmaComplete hAX ha.2.1
  refine ⟨⟨hs.1, fun C hCX ↦ ?_⟩, hs⟩
  have hCA : C ∩ A ⊆ A := fun _ hx ↦ (mem_inter_iff.mp hx).2
  rcases ha.2.2 (C ∩ A) (mem_power_iff.mpr (subset_trans hCA hAX)) hCA with hz | hf
  · right
    refine mem_measureConullFilter.mpr ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
    have he : A \ (X \ C) = C ∩ A := by
      ext x; have hh := hAX x; simp only [mem_sdiff_iff, mem_inter_iff]; tauto
    exact he.symm ▸ hz
  · exact Or.inl (mem_measureConullFilter.mpr ⟨hCX, (h.conull_iff_full_inter hAX).mpr hf⟩)

theorem IsMeasureOn.mem_atomFilter_iff {μ X A C : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) :
    C ∈ measureConullFilter μ X A ↔ C ⊆ X ∧ μ ‘ (C ∩ A) = μ ‘ A := by
  rw [mem_measureConullFilter, h.conull_iff_full_inter hA]

/-- Subsets of `X` of measure one. -/
noncomputable def measureOneSets (μ X : V) : V :=
  sep (℘ X) (fun C ↦ μ ‘ C = realOne) (by unfold realOne; zdef)

@[simp] theorem mem_measureOneSets {μ X C : V} :
    C ∈ measureOneSets μ X ↔ C ⊆ X ∧ μ ‘ C = realOne := by
  simp only [measureOneSets, mem_sep_iff, mem_power_iff]

instance measureOneSets.definable : ℒₛₑₜ-function₂[V] measureOneSets := by
  have hd : ℒₛₑₜ-relation₃[V] (fun F μ X ↦ ∀ C, C ∈ F ↔ C ⊆ X ∧ μ ‘ C = realOne) := by
    unfold realOne; zdef
  apply hd.of_iff
  intro v
  change v 0 = measureOneSets (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_measureOneSets]

theorem IsProbabilityMeasureOn.measureOneSets_eq_conull {μ X : V}
    (h : IsProbabilityMeasureOn μ (℘ X) X) :
    measureOneSets μ X = measureConullFilter μ X X := by
  ext C
  rw [mem_measureOneSets, h.1.mem_atomFilter_iff (subset_refl X)]
  by_cases hCX : C ⊆ X
  · have he : C ∩ X = C := by
      ext x; have hh := hCX x; simp only [mem_inter_iff]; tauto
    rw [he, h.2]
  · simp only [hCX, false_and]

/-- The measure-one sets of a nonzero two-valued full-power-set measure form a `σ`-complete
ultrafilter in `ZF`. -/
theorem IsTwoValuedMeasureOn.measureOneSets_ultrafilter {μ X : V}
    (h : IsTwoValuedMeasureOn μ (℘ X) X)
    (hne : ∃ C ∈ ℘ X, μ ‘ C ≠ realZero) :
    IsUltrafilterOn (measureOneSets μ X) X ∧
      IsSigmaCompleteFilterOn (measureOneSets μ X) X := by
  have hp := h.isProbability_of_nonzero hne
  have hx : μ ‘ X ≠ realZero := fun hz ↦ by
    obtain ⟨C, hC, hn⟩ := hne
    exact hn (h.1.eq_zero_of_total_eq_zero hz hC)
  have ha : IsMeasureAtom μ (℘ X) X :=
    ⟨mem_power_iff.mpr (subset_refl X), hx, fun C hC _ ↦ by simpa only [hp.2] using h.2 C hC⟩
  rw [hp.measureOneSets_eq_conull]
  exact h.1.atom_conull_ultrafilter ha

theorem IsUltrafilterOn.mem_sequence_union_iff {U X f : V}
    (hU : IsUltrafilterOn U X) (hσ : IsSigmaCompleteFilterOn U X)
    (hf : f ∈ (℘ X) ^ (ω : V)) :
    ⋃ˢ (range f) ∈ U ↔ ∃ n ∈ (ω : V), f ‘ n ∈ U := by
  have hfX (n : V) (hn : n ∈ (ω : V)) : f ‘ n ⊆ X :=
    mem_power_iff.mp (range_subset_of_mem_function hf _ (value_mem_range hf hn))
  have huX : ⋃ˢ (range f) ⊆ X := fun x hx ↦ by
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf A hA) x hxA
  constructor
  · intro hu
    by_contra hn
    push Not at hn
    have hc (n : V) (hnω : n ∈ (ω : V)) : X \ (f ‘ n) ∈ U :=
      (hU.complement_mem_iff (hfX n hnω)).mpr (hn n hnω)
    have hgDef : ℒₛₑₜ-function₁[V] (fun n ↦ X \ (f ‘ n)) := by zdef
    let g := graphOfDefinable (ω : V) U (fun n ↦ X \ (f ‘ n)) hgDef
    have hg : g ∈ U ^ (ω : V) := graphOfDefinable_mem_function hgDef hc
    have hv (n : V) (hnω : n ∈ (ω : V)) : g ‘ n = X \ (f ‘ n) :=
      value_graphOfDefinable hgDef hc hnω
    have hi := hσ.2 (range g) (range_subset_of_mem_function hg)
      (range_cardLE_omega_of_mem_function_of_cardLE_omega hg (CardLE.refl (ω : V)))
    have hd : (⋃ˢ (range f)) ∩ intersectionWithin X (range g) = ∅ := by
      ext x
      simp only [not_mem_empty, iff_false]
      intro hx
      obtain ⟨hxu, hxi⟩ := mem_inter_iff.mp hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxu
      obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
      have hnω := (mem_of_mem_functions hf hnA).1
      have hh := (mem_intersectionWithin.mp hxi).2 _ (value_mem_range hg hnω)
      rw [hv n hnω] at hh
      exact (mem_sdiff_iff.mp hh).2 ((value_eq_of_kpair_mem hf hnA).symm ▸ hxA)
    exact hU.1.empty_not_mem (hd ▸ hU.1.inter_mem _ hu _ hi)
  · rintro ⟨n, hn, hnu⟩
    exact hU.1.upward _ hnu _ (subset_sUnion_of_mem (value_mem_range hf hn)) huX

/-- The internal real-valued indicator of an ultrafilter. -/
noncomputable def ultrafilterMeasure (U X : V) : V :=
  sep ((℘ X) ×ˢ (reals : V)) (fun p ↦
    (kpair.π₁ p ∈ U ∧ kpair.π₂ p = realOne) ∨
    (kpair.π₁ p ∉ U ∧ kpair.π₂ p = realZero)) (by unfold realZero realOne; zdef)

theorem ultrafilterMeasure_pair_iff {U X C r : V} :
    ⟨C, r⟩ₖ ∈ ultrafilterMeasure U X ↔ C ⊆ X ∧ r ∈ (reals : V) ∧
      ((C ∈ U ∧ r = realOne) ∨ (C ∉ U ∧ r = realZero)) := by
  simp only [ultrafilterMeasure, mem_sep_iff, kpair_mem_iff, mem_power_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem ultrafilterMeasure_function (U X : V) : ultrafilterMeasure U X ∈ (reals : V) ^ (℘ X) := by
  apply mem_function.intro sep_subset
  intro C hC
  have hCX := mem_power_iff.mp hC
  by_cases hCU : C ∈ U
  · refine ⟨realOne, ultrafilterMeasure_pair_iff.mpr ⟨hCX, realOne_mem_reals, Or.inl ⟨hCU, rfl⟩⟩,
      fun _ hr ↦ ((ultrafilterMeasure_pair_iff.mp hr).2.2.resolve_right fun hh ↦ hh.1 hCU).2⟩
  · refine ⟨realZero, ultrafilterMeasure_pair_iff.mpr ⟨hCX, realZero_mem_reals, Or.inr ⟨hCU, rfl⟩⟩,
      fun _ hr ↦ ((ultrafilterMeasure_pair_iff.mp hr).2.2.resolve_left fun hh ↦ hCU hh.1).2⟩

theorem ultrafilterMeasure_value_of_mem {U X C : V} (hC : C ⊆ X) (hU : C ∈ U) :
    (ultrafilterMeasure U X) ‘ C = realOne :=
  value_eq_of_kpair_mem (ultrafilterMeasure_function U X)
    (ultrafilterMeasure_pair_iff.mpr ⟨hC, realOne_mem_reals, Or.inl ⟨hU, rfl⟩⟩)

theorem ultrafilterMeasure_value_of_not_mem {U X C : V} (hC : C ⊆ X) (hU : C ∉ U) :
    (ultrafilterMeasure U X) ‘ C = realZero :=
  value_eq_of_kpair_mem (ultrafilterMeasure_function U X)
    (ultrafilterMeasure_pair_iff.mpr ⟨hC, realZero_mem_reals, Or.inr ⟨hU, rfl⟩⟩)

instance ultrafilterMeasure.definable : ℒₛₑₜ-function₂[V] ultrafilterMeasure := by
  have hd : ℒₛₑₜ-relation₃[V] (fun m U X ↦ ∀ p,
      p ∈ m ↔ p ∈ (℘ X) ×ˢ (reals : V) ∧
        ((kpair.π₁ p ∈ U ∧ kpair.π₂ p = realOne) ∨
        (kpair.π₁ p ∉ U ∧ kpair.π₂ p = realZero))) := by unfold realZero realOne; zdef
  apply hd.of_iff
  intro v
  change v 0 = ultrafilterMeasure (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, ultrafilterMeasure, mem_sep_iff]

/-- The indicator of a `σ`-complete ultrafilter is a two-valued probability measure. -/
theorem IsUltrafilterOn.indicator_isMeasure {U X : V}
    (hU : IsUltrafilterOn U X) (hσ : IsSigmaCompleteFilterOn U X) :
    IsProbabilityMeasureOn (ultrafilterMeasure U X) (℘ X) X ∧
      IsTwoValuedMeasureOn (ultrafilterMeasure U X) (℘ X) X := by
  let μ := ultrafilterMeasure U X
  have hm : μ ∈ (reals : V) ^ (℘ X) := ultrafilterMeasure_function U X
  have hmeasure : IsMeasureOn μ (℘ X) X := by
    refine ⟨powerSet_isSigmaAlgebra X, hm,
      ultrafilterMeasure_value_of_not_mem (empty_subset X) hU.1.empty_not_mem, ?_, ?_⟩
    · intro C hC D hD hCD
      have hCX := mem_power_iff.mp hC
      have hDX := mem_power_iff.mp hD
      by_cases hCU : C ∈ U
      · have hDU := hU.1.upward C hCU D hCD hDX
        change realLE ((ultrafilterMeasure U X) ‘ C) ((ultrafilterMeasure U X) ‘ D)
        rw [ultrafilterMeasure_value_of_mem hCX hCU, ultrafilterMeasure_value_of_mem hDX hDU]
        exact realLE_refl realOne_mem_reals
      · change realLE ((ultrafilterMeasure U X) ‘ C) ((ultrafilterMeasure U X) ‘ D)
        rw [ultrafilterMeasure_value_of_not_mem hCX hCU]
        by_cases hDU : D ∈ U
        · rw [ultrafilterMeasure_value_of_mem hDX hDU]; exact realZero_le_realOne
        · rw [ultrafilterMeasure_value_of_not_mem hDX hDU]; exact realLE_refl realZero_mem_reals
    · intro f hf hdisj
      have hfP (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ ℘ X :=
        range_subset_of_mem_function hf _ (value_mem_range hf hn)
      have hvals (n : V) (hn : n ∈ (ω : V)) : μ ‘ (f ‘ n) ∈ (reals : V) :=
        range_subset_of_mem_function hm _ (value_mem_range hm (hfP n hn))
      have haDef : ℒₛₑₜ-function₁[V] (fun n ↦ μ ‘ (f ‘ n)) := by zdef
      let a := graphOfDefinable (ω : V) (reals : V) (fun n ↦ μ ‘ (f ‘ n)) haDef
      have ha : a ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function haDef hvals
      have hav (n : V) (hn : n ∈ (ω : V)) : a ‘ n = μ ‘ (f ‘ n) :=
        value_graphOfDefinable haDef hvals hn
      refine ⟨a, ha, hav, ?_⟩
      have huX : ⋃ˢ (range f) ⊆ X := fun x hx ↦ by
        obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
        exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC
      by_cases hu : ⋃ˢ (range f) ∈ U
      · obtain ⟨k, hk, hkU⟩ := (hU.mem_sequence_union_iff hσ hf).mp hu
        change HasNonnegativeRealSum a ((ultrafilterMeasure U X) ‘ (⋃ˢ (range f)))
        rw [ultrafilterMeasure_value_of_mem huX hu]
        apply hasNonnegativeRealSum_single_one ha hk
        · rw [hav k hk]
          exact ultrafilterMeasure_value_of_mem (mem_power_iff.mp (hfP k hk)) hkU
        · intro n hn hnk
          rw [hav n hn]
          exact ultrafilterMeasure_value_of_not_mem (mem_power_iff.mp (hfP n hn)) fun hnU ↦
            hU.1.empty_not_mem ((hdisj n hn k hk hnk) ▸ hU.1.inter_mem _ hnU _ hkU)
      · change HasNonnegativeRealSum a ((ultrafilterMeasure U X) ‘ (⋃ˢ (range f)))
        rw [ultrafilterMeasure_value_of_not_mem huX hu]
        apply hasNonnegativeRealSum_zero ha fun n hn ↦ ?_
        rw [hav n hn]
        exact ultrafilterMeasure_value_of_not_mem (mem_power_iff.mp (hfP n hn)) fun hnU ↦
          hu ((hU.mem_sequence_union_iff hσ hf).mpr ⟨n, hn, hnU⟩)
  refine ⟨⟨hmeasure, ultrafilterMeasure_value_of_mem (subset_refl X) hU.1.space_mem⟩,
    hmeasure, fun C hC ↦ ?_⟩
  by_cases hh : C ∈ U
  · exact Or.inr (ultrafilterMeasure_value_of_mem (mem_power_iff.mp hC) hh)
  · exact Or.inl (ultrafilterMeasure_value_of_not_mem (mem_power_iff.mp hC) hh)

/-! ### Nonprincipal measures, null ideals, and uncountability -/

def HasNonprincipalSigmaUltrafilter (X : V) : Prop :=
  ∃ U, IsUltrafilterOn U X ∧ IsSigmaCompleteFilterOn U X ∧ ¬ IsPrincipalFilterOn U X

def HasNontrivialTwoValuedProbabilityMeasure (X : V) : Prop :=
  ∃ μ, IsProbabilityMeasureOn μ (℘ X) X ∧ IsTwoValuedMeasureOn μ (℘ X) X ∧
    IsNontrivialMeasureOn μ (℘ X) X

instance HasNonprincipalSigmaUltrafilter.definable :
    ℒₛₑₜ-predicate[V] HasNonprincipalSigmaUltrafilter := by
  unfold HasNonprincipalSigmaUltrafilter
  zdef

instance HasNontrivialTwoValuedProbabilityMeasure.definable :
    ℒₛₑₜ-predicate[V] HasNontrivialTwoValuedProbabilityMeasure := by
  unfold HasNontrivialTwoValuedProbabilityMeasure
  zdef

theorem nonprincipalSigmaUltrafilter_iff_nontrivialTwoValuedProbabilityMeasure {X : V} :
    HasNonprincipalSigmaUltrafilter X ↔ HasNontrivialTwoValuedProbabilityMeasure X := by
  constructor
  · rintro ⟨U, hU, hσ, hnp⟩
    obtain ⟨hp, ht⟩ := hU.indicator_isMeasure hσ
    refine ⟨ultrafilterMeasure U X, hp, ht, hp.1, fun x hx ↦ ?_⟩
    have hs : ({x} : V) ⊆ X := fun _ hy ↦ (mem_singleton_iff.mp hy) ▸ hx
    exact ⟨mem_power_iff.mpr hs, ultrafilterMeasure_value_of_not_mem hs fun hh ↦
      hnp (hU.isPrincipal_iff_singleton_mem.mpr ⟨x, hx, hh⟩)⟩
  · rintro ⟨μ, hp, ht, hn⟩
    have hne : ∃ C ∈ ℘ X, μ ‘ C ≠ realZero :=
      ⟨X, mem_power_iff.mpr (subset_refl X), fun hz ↦ realOne_ne_realZero (hp.2.symm.trans hz)⟩
    obtain ⟨hU, hσ⟩ := ht.measureOneSets_ultrafilter hne
    refine ⟨measureOneSets μ X, hU, hσ, fun hpr ↦ ?_⟩
    obtain ⟨x, hx, hsing⟩ := hU.isPrincipal_iff_singleton_mem.mp hpr
    exact realOne_ne_realZero ((mem_measureOneSets.mp hsing).2.symm.trans (hn.2 x hx).2)

/-- A `σ`-complete ultrafilter on an at most countable set is principal. -/
theorem IsUltrafilterOn.isPrincipal_of_countable {U X : V}
    (hU : IsUltrafilterOn U X) (hσ : IsSigmaCompleteFilterOn U X) (hsmall : X ≤# (ω : V)) :
    IsPrincipalFilterOn U X := by
  obtain ⟨e, he, hr⟩ := exists_surjection_of_cardLE (hU.1.member_nonempty hU.1.space_mem) hsmall
  have hev (n : V) (hn : n ∈ (ω : V)) : e ‘ n ∈ X :=
    range_subset_of_mem_function he _ (value_mem_range he hn)
  have hfDef : ℒₛₑₜ-function₁[V] (fun n ↦ ({e ‘ n} : V)) := by zdef
  have hfMap : ∀ n ∈ (ω : V), ({e ‘ n} : V) ∈ ℘ X :=
    fun n hn ↦ mem_power_iff.mpr fun _ hx ↦ (mem_singleton_iff.mp hx) ▸ hev n hn
  let f := graphOfDefinable (ω : V) (℘ X) (fun n ↦ ({e ‘ n} : V)) hfDef
  have hf : f ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hfDef hfMap
  have hv (n : V) (hn : n ∈ (ω : V)) : f ‘ n = {e ‘ n} := value_graphOfDefinable hfDef hfMap hn
  have hu : ⋃ˢ (range f) = X := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
      exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC
    · intro x hx
      obtain ⟨n, hnx⟩ := mem_range_iff.mp (hr.symm ▸ hx)
      have hn := (mem_of_mem_functions he hnx).1
      refine mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, ?_⟩
      rw [hv n hn, value_eq_of_kpair_mem he hnx]
      simp
  obtain ⟨n, hn, hnU⟩ := (hU.mem_sequence_union_iff hσ hf).mp (hu.symm ▸ hU.1.space_mem)
  exact hU.isPrincipal_iff_singleton_mem.mpr ⟨e ‘ n, hev n hn, hv n hn ▸ hnU⟩

theorem HasNonprincipalSigmaUltrafilter.uncountable {κ : V}
    (h : HasNonprincipalSigmaUltrafilter κ) (hκ : IsCardinal κ) : (ω : V) ∈ κ := by
  obtain ⟨U, hU, hσ, hnp⟩ := h
  have hn : ¬ κ ⊆ (ω : V) := fun hh ↦ hnp (hU.isPrincipal_of_countable hσ (cardLE_of_subset hh))
  have : IsOrdinal κ := hκ.1
  rcases IsOrdinal.mem_trichotomy (ω : V) κ with hh | hh | hh
  · exact hh
  · exact (hn (hh ▸ subset_refl (ω : V))).elim
  · exact (hn (IsOrdinal.ω.transitive _ hh)).elim

/-- The ideal of `μ`-null subsets of `X`. -/
noncomputable def measureNullIdeal (μ X : V) : V :=
  sep (℘ X) (fun A ↦ μ ‘ A = realZero) (by unfold realZero; zdef)

@[simp] theorem mem_measureNullIdeal {μ X A : V} :
    A ∈ measureNullIdeal μ X ↔ A ⊆ X ∧ μ ‘ A = realZero := by
  simp only [measureNullIdeal, mem_sep_iff, mem_power_iff]

instance measureNullIdeal.definable : ℒₛₑₜ-function₂[V] measureNullIdeal := by
  have hd : ℒₛₑₜ-relation₃[V] (fun I μ X ↦ ∀ A, A ∈ I ↔ A ⊆ X ∧ μ ‘ A = realZero) := by
    unfold realZero; zdef
  apply hd.of_iff
  intro v
  change v 0 = measureNullIdeal (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_measureNullIdeal]

theorem IsMeasureOn.nullIdeal_sigmaComplete {μ X : V}
    (h : IsMeasureOn μ (℘ X) X) (hpos : μ ‘ X ≠ realZero) :
    IsSigmaCompleteIdealOn (measureNullIdeal μ X) X := by
  refine ⟨?_, fun H hH hsmall ↦ ?_⟩
  · constructor
    · intro _ hA; exact (mem_measureNullIdeal.mp hA).1
    · exact mem_measureNullIdeal.mpr ⟨empty_subset _, h.2.2.1⟩
    · intro hX; exact hpos (mem_measureNullIdeal.mp hX).2
    · intro A hA C hC
      obtain ⟨hAX, hzA⟩ := mem_measureNullIdeal.mp hA
      obtain ⟨hCX, hzC⟩ := mem_measureNullIdeal.mp hC
      exact mem_measureNullIdeal.mpr ⟨fun _ hx ↦ (mem_union_iff.mp hx).elim (hAX _) (hCX _),
        h.null_union (mem_power_iff.mpr hAX) (mem_power_iff.mpr hCX) hzA hzC⟩
    · intro A hA C hCA
      obtain ⟨hAX, hzA⟩ := mem_measureNullIdeal.mp hA
      have hCX := subset_trans hCA hAX
      exact mem_measureNullIdeal.mpr ⟨hCX,
        h.null_of_subset (mem_power_iff.mpr hAX) (mem_power_iff.mpr hCX) hCA hzA⟩
  · have hHP : H ⊆ ℘ X := fun A hA ↦ mem_power_iff.mpr (mem_measureNullIdeal.mp (hH A hA)).1
    refine mem_measureNullIdeal.mpr ⟨fun x hx ↦ ?_, h.null_countable_union hHP hsmall
      fun A hA ↦ (mem_measureNullIdeal.mp (hH A hA)).2⟩
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (mem_measureNullIdeal.mp (hH A hA)).1 x hxA

theorem IsProbabilityMeasureOn.nullIdeal_sigmaComplete {μ X : V}
    (h : IsProbabilityMeasureOn μ (℘ X) X) :
    IsSigmaCompleteIdealOn (measureNullIdeal μ X) X :=
  h.1.nullIdeal_sigmaComplete fun he ↦ realOne_ne_realZero (h.2.symm.trans he)

theorem IsNontrivialMeasureOn.singleton_mem_nullIdeal {μ X x : V}
    (h : IsNontrivialMeasureOn μ (℘ X) X) (hx : x ∈ X) :
    ({x} : V) ∈ measureNullIdeal μ X :=
  mem_measureNullIdeal.mpr ⟨fun _ hy ↦ (mem_singleton_iff.mp hy) ▸ hx, (h.2 x hx).2⟩

def HasNontrivialProbabilityMeasure (X : V) : Prop :=
  ∃ μ, IsProbabilityMeasureOn μ (℘ X) X ∧ IsNontrivialMeasureOn μ (℘ X) X

def IsLeastProbabilityMeasureCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ HasNontrivialProbabilityMeasure κ ∧
    ∀ ν ∈ κ, IsCardinal ν → ¬ HasNontrivialProbabilityMeasure ν

instance HasNontrivialProbabilityMeasure.definable :
    ℒₛₑₜ-predicate[V] HasNontrivialProbabilityMeasure := by
  unfold HasNontrivialProbabilityMeasure
  zdef

instance IsLeastProbabilityMeasureCardinal.definable :
    ℒₛₑₜ-predicate[V] IsLeastProbabilityMeasureCardinal := by
  unfold IsLeastProbabilityMeasureCardinal
  zdef

/-- A singleton-null probability space on its full power set is uncountable. -/
theorem HasNontrivialProbabilityMeasure.not_countable {X : V}
    (h : HasNontrivialProbabilityMeasure X) : ¬ X ≤# (ω : V) := by
  obtain ⟨μ, hp, hn⟩ := h
  intro hsmall
  have hX : IsNonempty X := by
    by_contra hh
    have he : X = ∅ := by
      ext x; simp only [not_mem_empty, iff_false]; exact fun hx ↦ hh ⟨x, hx⟩
    exact realOne_ne_realZero (hp.2.symm.trans (he ▸ hp.1.2.2.1))
  obtain ⟨e, he, hr⟩ := exists_surjection_of_cardLE hX hsmall
  have hev (n : V) (hn : n ∈ (ω : V)) : e ‘ n ∈ X :=
    range_subset_of_mem_function he _ (value_mem_range he hn)
  have hfDef : ℒₛₑₜ-function₁[V] (fun n ↦ ({e ‘ n} : V)) := by zdef
  have hfMap : ∀ n ∈ (ω : V), ({e ‘ n} : V) ∈ ℘ X :=
    fun n hn ↦ mem_power_iff.mpr fun _ hx ↦ (mem_singleton_iff.mp hx) ▸ hev n hn
  let f := graphOfDefinable (ω : V) (℘ X) (fun n ↦ ({e ‘ n} : V)) hfDef
  have hf : f ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hfDef hfMap
  have hv (n : V) (hn : n ∈ (ω : V)) : f ‘ n = {e ‘ n} := value_graphOfDefinable hfDef hfMap hn
  have hu : ⋃ˢ (range f) = X := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
      exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC
    · intro x hx
      obtain ⟨n, hnx⟩ := mem_range_iff.mp (hr.symm ▸ hx)
      have hn := (mem_of_mem_functions he hnx).1
      refine mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, ?_⟩
      rw [hv n hn, value_eq_of_kpair_mem he hnx]
      simp
  have hz := hp.1.null_sequence_union hf fun n hno ↦ by
    rw [hv n hno]
    exact (hn.2 _ (hev n hno)).2
  rw [hu, hp.2] at hz
  exact realOne_ne_realZero hz

theorem HasNontrivialProbabilityMeasure.uncountable {κ : V}
    (h : HasNontrivialProbabilityMeasure κ) (hκ : IsCardinal κ) : (ω : V) ∈ κ := by
  have hn : ¬ κ ⊆ (ω : V) := fun hh ↦ h.not_countable (cardLE_of_subset hh)
  have : IsOrdinal κ := hκ.1
  rcases IsOrdinal.mem_trichotomy (ω : V) κ with hh | hh | hh
  · exact hh
  · exact (hn (hh ▸ subset_refl (ω : V))).elim
  · exact (hn (IsOrdinal.ω.transitive _ hh)).elim

theorem IsLeastProbabilityMeasureCardinal.uncountable {κ : V}
    (h : IsLeastProbabilityMeasureCardinal κ) : (ω : V) ∈ κ := h.2.1.uncountable h.1

end FFL.FirstOrder.SetTheory
