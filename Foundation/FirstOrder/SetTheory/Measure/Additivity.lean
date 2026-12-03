module

public import Foundation.FirstOrder.SetTheory.Measure.Series
public import Foundation.FirstOrder.SetTheory.Measure.Basic
public import Foundation.FirstOrder.SetTheory.Measure.Measurable
public import Foundation.FirstOrder.SetTheory.Cardinal.Choice
public import Foundation.FirstOrder.SetTheory.Cardinal.Finite

/-!
# Cardinal Additivity, Positive Support, and Quantitative Measure Bounds

This file develops the measure-theoretic engine for real-valued measurable
cardinals:

- scaled pushforwards of full-power-set measures and normalization of positive
  restrictions (`IsMeasureOn.exists_scaled_pushforward`,
  `IsMeasureOn.nontrivial_probability_pushforward`);
- $\kappa$-completeness of the null ideal at the least cardinal supporting a
  nontrivial probability measure (`IsLeastProbabilityMeasureCardinal.nullIdeal_cardinalComplete`);
- finite subsums, countable positive support in $\mathrm{ZF}$ for well-orderable
  disjoint families (`IsMeasureOn.positiveSupport_countable`), and equivalence
  between $\kappa$-additivity and $\kappa$-completeness of the null ideal
  (`IsProbabilityMeasureOn.cardinalAdditive_iff_nullIdeal_complete`), proving
  `IsLeastProbabilityMeasureCardinal.isRealValuedMeasurable` in $\mathrm{ZF}$;
- countable subadditivity against summable upper bounds, finite cutoffs of
  countable covers, and coordinate cutoffs for families of functions in
  $\omega^\omega$.

## References

- [Jec03] Thomas Jech, *Set Theory*, Chapter 10 (Real-Valued Measurable
  Cardinals).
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

/-! ### Scaled pushforwards and least probability measure cardinals -/

/-- Restrict to `A`, push along `f`, and multiply every value by a positive scalar `r`. -/
theorem IsMeasureOn.exists_scaled_pushforward {μ X A Y f r : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) (_hf : f ∈ Y ^ A)
    (hr : realLT realZero r) :
    ∃ m, IsMeasureOn m (℘ Y) Y ∧
      ∀ C ⊆ Y, m ‘ C = realMul r (μ ‘ (filterPreimage f A C)) := by
  have hpre (C : V) : filterPreimage f A C ∈ ℘ X :=
    mem_power_iff.mpr fun x hx ↦ hA x (mem_filterPreimage.mp hx).1
  have hval (C : V) : μ ‘ (filterPreimage f A C) ∈ (reals : V) := (h.nonneg (hpre C)).2.1
  have hmDef : ℒₛₑₜ-function₁[V] (fun C ↦ realMul r (μ ‘ (filterPreimage f A C))) := by zdef
  have hmMap : ∀ C ∈ ℘ Y, realMul r (μ ‘ (filterPreimage f A C)) ∈ (reals : V) := fun C _ ↦
    realMul_mem_reals hr.2.1 (hval C)
  let m := graphOfDefinable (℘ Y) reals (fun C ↦ realMul r (μ ‘ (filterPreimage f A C))) hmDef
  have hm : m ∈ (reals : V) ^ ℘ Y := graphOfDefinable_mem_function hmDef hmMap
  have hmv (C : V) (hC : C ⊆ Y) : m ‘ C = realMul r (μ ‘ (filterPreimage f A C)) :=
    value_graphOfDefinable hmDef hmMap (mem_power_iff.mpr hC)
  refine ⟨m, ⟨powerSet_isSigmaAlgebra Y, hm, ?_, ?_, ?_⟩, hmv⟩
  · have he : filterPreimage f A (∅ : V) = ∅ := by ext x; simp
    rw [hmv ∅ (empty_subset Y), he, h.2.2.1, realMul_zero_right hr.2.1]
  · intro C hC D hD hCD
    rw [hmv C (mem_power_iff.mp hC), hmv D (mem_power_iff.mp hD)]
    apply realLE_mul_left_of_pos hr
    apply h.2.2.2.1 _ (hpre C) _ (hpre D)
    intro x hx
    obtain ⟨hxA, hxC⟩ := mem_filterPreimage.mp hx
    exact mem_filterPreimage.mpr ⟨hxA, hCD _ hxC⟩
  · intro s hs hdisj
    have hsY (n : V) (hn : n ∈ (ω : V)) : s ‘ n ⊆ Y :=
      mem_power_iff.mp (range_subset_of_mem_function hs _ (value_mem_range hs hn))
    have huY : ⋃ˢ (range s) ⊆ Y := by
      intro y hy
      obtain ⟨C, hC, hyC⟩ := mem_sUnion_iff.mp hy
      exact mem_power_iff.mp (range_subset_of_mem_function hs C hC) y hyC
    have hgDef : ℒₛₑₜ-function₁[V] (fun n ↦ filterPreimage f A (s ‘ n)) := by zdef
    have hgMap : ∀ n ∈ (ω : V), filterPreimage f A (s ‘ n) ∈ ℘ X := fun n _ ↦ hpre (s ‘ n)
    let g := graphOfDefinable ω (℘ X) (fun n ↦ filterPreimage f A (s ‘ n)) hgDef
    have hg : g ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hgDef hgMap
    have hgv (n : V) (hn : n ∈ (ω : V)) : g ‘ n = filterPreimage f A (s ‘ n) :=
      value_graphOfDefinable hgDef hgMap hn
    have hgd : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅ := by
      intro i hi j hj hne
      ext x
      simp only [not_mem_empty, iff_false]
      intro hx
      obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
      rw [hgv i hi] at hxi
      rw [hgv j hj] at hxj
      exact not_mem_empty ((hdisj i hi j hj hne) ▸
        mem_inter_iff.mpr ⟨(mem_filterPreimage.mp hxi).2, (mem_filterPreimage.mp hxj).2⟩)
    have hu : ⋃ˢ (range g) = filterPreimage f A (⋃ˢ (range s)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
        obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
        have hn := (mem_of_mem_functions hg hnC).1
        rw [← value_eq_of_kpair_mem hg hnC, hgv n hn] at hxC
        obtain ⟨hxA, hxs⟩ := mem_filterPreimage.mp hxC
        exact mem_filterPreimage.mpr ⟨hxA, mem_sUnion_iff.mpr ⟨s ‘ n, value_mem_range hs hn, hxs⟩⟩
      · intro hx
        obtain ⟨hxA, hxs⟩ := mem_filterPreimage.mp hx
        obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxs
        obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
        have hn := (mem_of_mem_functions hs hnC).1
        refine mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn, ?_⟩
        rw [hgv n hn]
        exact mem_filterPreimage.mpr ⟨hxA, (value_eq_of_kpair_mem hs hnC).symm ▸ hxC⟩
    obtain ⟨a, ha, hav, hsum⟩ := h.2.2.2.2 g hg hgd
    have hbDef : ℒₛₑₜ-function₁[V] (fun n ↦ realMul r (a ‘ n)) := by zdef
    have hbMap : ∀ n ∈ (ω : V), realMul r (a ‘ n) ∈ (reals : V) := fun n hn ↦
      realMul_mem_reals hr.2.1 (range_subset_of_mem_function ha _ (value_mem_range ha hn))
    let b := graphOfDefinable ω reals (fun n ↦ realMul r (a ‘ n)) hbDef
    have hb : b ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hbDef hbMap
    have hbv (n : V) (hn : n ∈ (ω : V)) : b ‘ n = realMul r (a ‘ n) :=
      value_graphOfDefinable hbDef hbMap hn
    refine ⟨b, hb, fun n hn ↦ ?_, ?_⟩
    · rw [hbv n hn, hav n hn, hgv n hn, hmv _ (hsY n hn)]
    · rw [hmv _ huY, ← hu]
      exact hsum.scale hr hb hbv

/-- A positive restricted mass normalizes to a singleton-null probability measure when singleton
fibers are null. -/
theorem IsMeasureOn.nontrivial_probability_pushforward {μ X A Y f : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) (hpos : μ ‘ A ≠ realZero)
    (hf : f ∈ Y ^ A) (hfib : ∀ y ∈ Y, μ ‘ (filterPreimage f A {y}) = realZero) :
    HasNontrivialProbabilityMeasure Y := by
  have hμA := (h.nonneg (mem_power_iff.mpr hA)).2.1
  have hposA := (h.positive_iff_ne_zero (mem_power_iff.mpr hA)).mpr hpos
  have hinv := realInv_pos hposA
  obtain ⟨m, hm, hmv⟩ := h.exists_scaled_pushforward hA hf hinv
  have htop : filterPreimage f A Y = A := by
    ext x
    simp only [mem_filterPreimage]
    exact ⟨And.left, fun hx ↦ ⟨hx, range_subset_of_mem_function hf _ (value_mem_range hf hx)⟩⟩
  refine ⟨m, ⟨hm, ?_⟩, hm, fun y hy ↦ ?_⟩
  · rw [hmv Y (subset_refl Y), htop]
    exact realMul_inv_left hμA hpos
  · have hs : ({y} : V) ⊆ Y := fun z hz ↦ (mem_singleton_iff.mp hz) ▸ hy
    refine ⟨mem_power_iff.mpr hs, ?_⟩
    rw [hmv _ hs, hfib y hy, realMul_zero_right hinv.2.1]

theorem IsMeasureOn.smaller_probability_of_null_union {μ κ H : V}
    (h : IsMeasureOn μ (℘ κ) κ) (hκ : IsCardinal κ)
    (hH : H ⊆ measureNullIdeal μ κ) (hsmall : H <# κ)
    (hpos : μ ‘ (⋃ˢ H) ≠ realZero) :
    ∃ ν ∈ κ, IsCardinal ν ∧ HasNontrivialProbabilityMeasure ν := by
  obtain ⟨ν, hνκ, hν, e, he⟩ := exists_smaller_cardinal_enumeration hκ hsmall
  obtain ⟨f, hf, hfib⟩ := exists_first_cover_index hν.1 he.mem_function
  rw [he.range_eq] at hf hfib
  have hA : ⋃ˢ H ⊆ κ := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact (mem_measureNullIdeal.mp (hH C hC)).1 x hxC
  refine ⟨ν, hνκ, hν, h.nontrivial_probability_pushforward hA hpos hf fun i hi ↦ ?_⟩
  have hei : e ‘ i ∈ H :=
    range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)
  obtain ⟨heκ, hezero⟩ := mem_measureNullIdeal.mp (hH _ hei)
  exact h.null_of_subset (mem_power_iff.mpr heκ)
    (mem_power_iff.mpr (subset_trans (hfib i hi) heκ)) (hfib i hi) hezero

/-- At the least cardinal supporting a singleton-null probability measure, the null ideal of every
probability measure on its power set is `κ`-complete. -/
theorem IsLeastProbabilityMeasureCardinal.nullIdeal_cardinalComplete {κ μ : V}
    (hκ : IsLeastProbabilityMeasureCardinal κ) (hp : IsProbabilityMeasureOn μ (℘ κ) κ) :
    IsCardinalCompleteIdealOn (measureNullIdeal μ κ) κ κ := by
  refine ⟨hp.nullIdeal_sigmaComplete.1, ?_⟩
  intro H hH hsmall
  have hA : ⋃ˢ H ⊆ κ := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact (mem_measureNullIdeal.mp (hH C hC)).1 x hxC
  refine mem_measureNullIdeal.mpr ⟨hA, ?_⟩
  by_contra hpos
  obtain ⟨ν, hνκ, hν, hm⟩ := hp.1.smaller_probability_of_null_union hκ.1 hH hsmall hpos
  exact hκ.2.2 ν hνκ hν hm

/-! ### Finite subsums, countable positive support, and cardinal additivity -/

/-- A finite partial sum along an enumeration equals the measure of the finite union. -/
theorem IsMeasureOn.partialSum_eq_finite_union {μ X I f a J n e t p : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ I)
    (ha : ∀ i ∈ I, a ‘ i = μ ‘ (f ‘ i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hJI : J ⊆ I) (hn : n ∈ (ω : V)) (he : Bijective e n J)
    (hp : IsRealPartialSumSequence t p) (ht : ∀ m ∈ n, t ‘ m = a ‘ (e ‘ m)) :
    p ‘ n = μ ‘ (⋃ˢ (f “ J)) := by
  let U : V → V := fun m ↦ sep X (fun x ↦ ∃ k ∈ m, x ∈ f ‘ (e ‘ k)) (by zdef)
  have hUdef : ℒₛₑₜ-function₁[V] U := by
    have hh : ℒₛₑₜ-relation[V]
        (fun z m ↦ ∀ x, x ∈ z ↔ x ∈ X ∧ ∃ k ∈ m, x ∈ f ‘ (e ‘ k)) := by zdef
    apply hh.of_iff
    intro v
    change v 0 = U (v 1) ↔ _
    simp only [U, mem_ext_iff, mem_sep_iff]
  have hUX (m : V) : U m ⊆ X := fun _ hx ↦ (mem_sep_iff.mp hx).1
  have heI (k : V) (hk : k ∈ n) : e ‘ k ∈ I := hJI _
    (range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hk))
  have hfX (k : V) (hk : k ∈ n) : f ‘ (e ‘ k) ⊆ X := mem_power_iff.mp
    (range_subset_of_mem_function hf _ (value_mem_range hf (heI k hk)))
  have hU0 : U 0 = ∅ := by
    ext x
    simp only [U, mem_sep_iff, not_mem_empty, iff_false]
    rintro ⟨_, k, hk, _⟩
    exact not_mem_empty hk
  have hUs (m : V) (hm : m ∈ n) : U (succ m) = U m ∪ f ‘ (e ‘ m) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxX, k, hk, hxk⟩ := mem_sep_iff.mp hx
      rcases mem_succ_iff.mp hk with rfl | hk
      · exact mem_union_iff.mpr (Or.inr hxk)
      · exact mem_union_iff.mpr (Or.inl (mem_sep_iff.mpr ⟨hxX, k, hk, hxk⟩))
    · intro hx
      rcases mem_union_iff.mp hx with hx | hx
      · obtain ⟨hxX, k, hk, hxk⟩ := mem_sep_iff.mp hx
        exact mem_sep_iff.mpr ⟨hxX, k, mem_succ_iff.mpr (Or.inr hk), hxk⟩
      · exact mem_sep_iff.mpr ⟨hfX m hm x hx, m, mem_succ_self m, hx⟩
  have hv : ∀ m ∈ (ω : V), m ⊆ n → p ‘ m = μ ‘ (U m) := by
    apply naturalNumber_induction (fun m ↦ m ⊆ n → p ‘ m = μ ‘ (U m)) (by zdef)
    · intro _
      rw [hp.2.2.1, hU0, h.2.2.1]
    · intro m hm ih hmn
      have hmN : m ∈ n := hmn m (mem_succ_self m)
      have hmSub : m ⊆ n := fun k hk ↦ hmn k (mem_succ_iff.mpr (Or.inr hk))
      have hdis : U m ∩ f ‘ (e ‘ m) = ∅ := by
        ext x
        simp only [not_mem_empty, iff_false]
        intro hx
        obtain ⟨hxU, hxm⟩ := mem_inter_iff.mp hx
        obtain ⟨_, k, hk, hxk⟩ := mem_sep_iff.mp hxU
        have hne : e ‘ k ≠ e ‘ m := fun heq ↦
          mem_irrefl m ((function_injective_value he.mem_function he.injective
            (hmSub k hk) hmN heq) ▸ hk)
        have hx0 := mem_inter_iff.mpr ⟨hxk, hxm⟩
        rw [hd _ (heI k (hmSub k hk)) _ (heI m hmN) hne] at hx0
        exact not_mem_empty hx0
      rw [hp.2.2.2 m hm, ih hmSub, ht m hmN, ha _ (heI m hmN), hUs m hmN]
      exact (h.add_disjoint (mem_power_iff.mpr (hUX m)) (mem_power_iff.mpr (hfX m hmN)) hdis).symm
  rw [hv n hn (subset_refl n)]
  have hu : U n = ⋃ˢ (f “ J) := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, k, hk, hxk⟩ := mem_sep_iff.mp hx
      have hek := range_subset_of_mem_function he.mem_function _
        (value_mem_range he.mem_function hk)
      obtain ⟨D, _, hpD⟩ := exists_of_mem_function hf _ (hJI _ hek)
      have hvD := value_eq_of_kpair_mem hf hpD
      exact mem_sUnion_iff.mpr ⟨D, mem_image_iff.mpr ⟨_, hek, hpD⟩, hvD ▸ hxk⟩
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
      obtain ⟨k, hki⟩ := mem_range_iff.mp (he.range_eq.symm ▸ hi)
      have hk := (mem_of_mem_functions he.mem_function hki).1
      have hki' := value_eq_of_kpair_mem he.mem_function hki
      have hiD' := value_eq_of_kpair_mem hf hiD
      have hxk : x ∈ f ‘ (e ‘ k) := hki'.symm ▸ (hiD'.symm ▸ hxD)
      exact mem_sep_iff.mpr ⟨hfX k hk x hxk, k, hk, hxk⟩
  rw [hu]

/-- Every finite subsum is bounded by the mass of a containing set. -/
theorem IsMeasureOn.finiteIndexedSubsum_le {μ X I f a s C : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ I)
    (ha : ∀ i ∈ I, a ‘ i = μ ‘ (f ‘ i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hC : C ⊆ X) (hcover : ∀ i ∈ I, f ‘ i ⊆ C)
    (hs : IsFiniteIndexedRealSubsum a I s) : realLE s (μ ‘ C) := by
  obtain ⟨J, hJI, n, hn, e, he, t, p, hp, ht, rfl⟩ := hs
  rw [h.partialSum_eq_finite_union hf ha hd hJI hn he hp ht]
  have hsub : ⋃ˢ (f “ J) ⊆ C := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
    exact hcover i (hJI i hi) x ((value_eq_of_kpair_mem hf hiD).symm ▸ hxD)
  exact h.2.2.2.1 _ (mem_power_iff.mpr (subset_trans hsub hC)) _ (mem_power_iff.mpr hC) hsub

/-- Every finite union in a disjoint family realizes a finite indexed subsum. -/
theorem IsMeasureOn.finite_union_mem_subsums {μ X I f a J : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ I)
    (ha : a ∈ (reals : V) ^ I) (hav : ∀ i ∈ I, a ‘ i = μ ‘ (f ‘ i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hJI : J ⊆ I) (hJ : IsFinite J) : μ ‘ (⋃ˢ (f “ J)) ∈ finiteRealSubsums a I := by
  classical
  obtain ⟨n, hn, hJn⟩ := hJ
  obtain ⟨e, he⟩ := hJn.symm.exists_bijective
  let T : V → V := fun m ↦ if m ∈ n then a ‘ (e ‘ m) else realZero
  have hTd : ℒₛₑₜ-function₁[V] T := by
    have hh : ℒₛₑₜ-relation[V]
        (fun z m ↦ (m ∈ n ∧ z = a ‘ (e ‘ m)) ∨ (m ∉ n ∧ z = realZero)) := by
      unfold realZero; zdef
    apply hh.of_iff
    intro v
    change v 0 = T (v 1) ↔ _
    dsimp [T]
    split_ifs <;> simp_all
  have htMap : ∀ m ∈ (ω : V), T m ∈ (reals : V) := fun m _ ↦ by
    dsimp [T]
    split_ifs with hmn
    · exact range_subset_of_mem_function ha _ (value_mem_range ha
        (hJI _ (range_subset_of_mem_function he.mem_function _
          (value_mem_range he.mem_function hmn))))
    · exact realZero_mem_reals
  let t := graphOfDefinable ω reals T hTd
  have ht : t ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hTd htMap
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence ht
  have hval : ∀ m ∈ n, t ‘ m = a ‘ (e ‘ m) := fun m hm ↦ by
    have hmω := IsOrdinal.ω.transitive _ hn _ hm
    have hv := value_graphOfDefinable hTd htMap hmω
    simpa [T, hm] using hv
  have heq := h.partialSum_eq_finite_union hf hav hd hJI hn he hp hval
  rw [← heq]
  exact mem_finiteRealSubsums.mpr
    ⟨range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn),
      J, hJI, n, hn, e, he, t, p, hp, hval, rfl⟩

/-- Arbitrary disjoint families in a finite measure space have a real-valued indexed sum. -/
theorem IsMeasureOn.exists_indexedRealSum {μ X I f a : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ I)
    (ha : a ∈ (reals : V) ^ I) (hav : ∀ i ∈ I, a ‘ i = μ ‘ (f ‘ i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    ∃ s, HasIndexedRealSum a I s := by
  have hb : IsBoundedAbove (finiteRealSubsums a I) := by
    refine ⟨μ ‘ X, ?_, fun s hs ↦ ?_⟩
    · exact range_subset_of_mem_function h.2.1 _
        (value_mem_range h.2.1 (mem_power_iff.mpr (subset_refl X)))
    · exact h.finiteIndexedSubsum_le hf hav hd (subset_refl X)
        (fun i hi ↦ mem_power_iff.mp (range_subset_of_mem_function hf _ (value_mem_range hf hi)))
        (mem_finiteRealSubsums.mp hs).2
  exact ⟨⋃ˢ finiteRealSubsums a I, ha, sUnion_isLeastUpperBound
    (fun _ hr ↦ (mem_finiteRealSubsums.mp hr).1) ⟨realZero, zero_mem_finiteRealSubsums a I⟩ hb⟩

/-- Countable additivity expressed using the supremum-of-finite-subsums definition. -/
theorem IsMeasureOn.indexedSum_sequence_union {μ X f : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hd : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    ∃ a, a ∈ (reals : V) ^ (ω : V) ∧
      (∀ i ∈ (ω : V), a ‘ i = μ ‘ (f ‘ i)) ∧
      HasIndexedRealSum a ω (μ ‘ (⋃ˢ (range f))) := by
  obtain ⟨a, ha, hav, hseq⟩ := h.2.2.2.2 f hf hd
  obtain ⟨s, hs⟩ := h.exists_indexedRealSum hf ha hav hd
  have hcover : ∀ i ∈ (ω : V), f ‘ i ⊆ ⋃ˢ (range f) :=
    fun i hi x hx ↦ mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf hi, hx⟩
  have hUX : ⋃ˢ (range f) ⊆ X := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC
  have hle : realLE s (μ ‘ (⋃ˢ (range f))) := by
    apply hs.2.2
    refine ⟨range_subset_of_mem_function h.2.1 _
      (value_mem_range h.2.1 (mem_power_iff.mpr hUX)), fun r hr ↦ ?_⟩
    exact h.finiteIndexedSubsum_le hf hav hd hUX hcover (mem_finiteRealSubsums.mp hr).2
  have he : s = μ ‘ (⋃ˢ (range f)) := realLE_antisymm hle (hseq.le_indexedRealSum hs)
  exact ⟨a, ha, hav, he ▸ hs⟩

noncomputable def measurePositiveSupport (μ f I : V) : V :=
  sep I (fun i ↦ μ ‘ (f ‘ i) ≠ realZero) (by unfold realZero; zdef)

@[simp] theorem mem_measurePositiveSupport {μ f I i : V} :
    i ∈ measurePositiveSupport μ f I ↔ i ∈ I ∧ μ ‘ (f ‘ i) ≠ realZero := mem_sep_iff

instance measurePositiveSupport.definable : ℒₛₑₜ-function₃[V] measurePositiveSupport := by
  have hh : ℒₛₑₜ-relation₄[V]
      (fun P μ f I ↦ ∀ i, i ∈ P ↔ i ∈ I ∧ μ ‘ (f ‘ i) ≠ realZero) := by
    unfold realZero; zdef
  apply hh.of_iff
  intro v
  change v 0 = measurePositiveSupport (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_measurePositiveSupport]

/-- Positive support of a well-orderable disjoint family is countable in `ZF`, via disjoint
rational gaps in cumulative masses. -/
theorem IsMeasureOn.positiveSupport_countable {μ X I f θ : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ I)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hθ : IsOrdinal θ) (hI : I ≤# θ) : measurePositiveSupport μ f I ≤# (ω : V) := by
  obtain ⟨e, he, hei⟩ := hI
  let P := measurePositiveSupport μ f I
  let U : V → V := fun i ↦ sep X (fun x ↦ ∃ j ∈ I, e ‘ j ∈ e ‘ i ∧ x ∈ f ‘ j) (by zdef)
  have hUd : ℒₛₑₜ-function₁[V] U := by
    have hh : ℒₛₑₜ-relation[V]
        (fun z i ↦ ∀ x, x ∈ z ↔ x ∈ X ∧ ∃ j ∈ I, e ‘ j ∈ e ‘ i ∧ x ∈ f ‘ j) := by zdef
    apply hh.of_iff
    intro v
    change v 0 = U (v 1) ↔ _
    simp only [U, mem_ext_iff, mem_sep_iff]
  have hUX (i : V) : U i ⊆ X := fun _ hx ↦ (mem_sep_iff.mp hx).1
  have hfX (i : V) (hi : i ∈ I) : f ‘ i ⊆ X := mem_power_iff.mp
    (range_subset_of_mem_function hf _ (value_mem_range hf hi))
  have hVX (i : V) (hi : i ∈ I) : U i ∪ f ‘ i ⊆ X := fun x hx ↦
    (mem_union_iff.mp hx).elim (hUX i x) (hfX i hi x)
  have hmass (A : V) (hA : A ⊆ X) : μ ‘ A ∈ (reals : V) :=
    range_subset_of_mem_function h.2.1 _ (value_mem_range h.2.1 (mem_power_iff.mpr hA))
  have hdis (i : V) (hi : i ∈ I) : U i ∩ f ‘ i = ∅ := by
    ext x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨hxu, hxi⟩ := mem_inter_iff.mp hx
    obtain ⟨_, j, hj, hji, hxj⟩ := mem_sep_iff.mp hxu
    have hne : j ≠ i := by rintro rfl; exact mem_irrefl _ hji
    have hz := mem_inter_iff.mpr ⟨hxj, hxi⟩
    rw [hd j hj i hi hne] at hz
    exact not_mem_empty hz
  have hinc (i : V) (hi : i ∈ P) : realLT (μ ‘ (U i)) (μ ‘ (U i ∪ f ‘ i)) := by
    obtain ⟨hiI, hip⟩ := mem_measurePositiveSupport.mp hi
    have hp := (h.positive_iff_ne_zero (mem_power_iff.mpr (hfX i hiI))).mpr hip
    have ha := realLT_add_left (hmass _ (hUX i)) hp
    rw [realAdd_zero_right (hmass _ (hUX i))] at ha
    rw [h.add_disjoint (mem_power_iff.mpr (hUX i)) (mem_power_iff.mpr (hfX i hiI)) (hdis i hiI)]
    exact ha
  have hstep (i : V) (hi : i ∈ I) (j : V) (hj : j ∈ I) (hij : e ‘ i ∈ e ‘ j) :
      μ ‘ (U i ∪ f ‘ i) ⊆ μ ‘ (U j) := by
    apply (h.2.2.2.1 _ (mem_power_iff.mpr (hVX i hi)) _ (mem_power_iff.mpr (hUX j)) ?_).2.2
    intro x hx
    refine mem_sep_iff.mpr ⟨hVX i hi x hx, ?_⟩
    rcases mem_union_iff.mp hx with hx | hx
    · obtain ⟨_, k, hk, hki, hxk⟩ := mem_sep_iff.mp hx
      have hej : IsOrdinal (e ‘ j) :=
        hθ.of_mem (range_subset_of_mem_function he _ (value_mem_range he hj))
      exact ⟨k, hk, hej.transitive _ hij _ hki, hxk⟩
    · exact ⟨i, hi, hij, hx⟩
  have hgDef : ℒₛₑₜ-function₁[V] (fun i ↦ μ ‘ (U i ∪ f ‘ i) \ μ ‘ (U i)) := by zdef
  have hgMap : ∀ i ∈ P, μ ‘ (U i ∪ f ‘ i) \ μ ‘ (U i) ∈ ℘ (rationals : V) := fun i hi ↦
    mem_power_iff.mpr fun q hq ↦
      subset_rationals_of_mem_reals (hinc i hi).2.1 q (mem_sdiff_iff.mp hq).1
  let g := graphOfDefinable P (℘ (rationals : V)) (fun i ↦ μ ‘ (U i ∪ f ‘ i) \ μ ‘ (U i)) hgDef
  have hg : g ∈ (℘ (rationals : V)) ^ P := graphOfDefinable_mem_function hgDef hgMap
  have hv (i : V) (hi : i ∈ P) : g ‘ i = μ ‘ (U i ∪ f ‘ i) \ μ ‘ (U i) :=
    value_graphOfDefinable hgDef hgMap hi
  apply countable_index_of_disjoint_nonempty rationals_cardEQ_omega.le hg
  · intro i hi
    have hlt := (hinc i hi).2.2
    have hex : ∃ q ∈ μ ‘ (U i ∪ f ‘ i), q ∉ μ ‘ (U i) := by
      by_contra hn
      push Not at hn
      exact hlt.2 (subset_antisymm hlt.1 hn)
    obtain ⟨q, hq, hqn⟩ := hex
    exact ⟨q, (hv i hi).symm ▸ mem_sdiff_iff.mpr ⟨hq, hqn⟩⟩
  · intro i hi j hj hij
    have hiI := (mem_measurePositiveSupport.mp hi).1
    have hjI := (mem_measurePositiveSupport.mp hj).1
    have heiθ := range_subset_of_mem_function he _ (value_mem_range he hiI)
    have hejθ := range_subset_of_mem_function he _ (value_mem_range he hjI)
    have : IsOrdinal (e ‘ i) := hθ.of_mem heiθ
    have : IsOrdinal (e ‘ j) := hθ.of_mem hejθ
    ext q
    simp only [not_mem_empty, iff_false]
    intro hq
    obtain ⟨hqi, hqj⟩ := mem_inter_iff.mp hq
    rw [hv i hi] at hqi
    rw [hv j hj] at hqj
    obtain ⟨hqi, hqin⟩ := mem_sdiff_iff.mp hqi
    obtain ⟨hqj, hqjn⟩ := mem_sdiff_iff.mp hqj
    rcases IsOrdinal.mem_trichotomy (e ‘ i) (e ‘ j) with hlt | heq | hgt
    · exact hqjn (hstep i hiI j hjI hlt q hqi)
    · exact hij (function_injective_value he hei hiI hjI heq)
    · exact hqin (hstep j hjI i hiI hgt q hqj)

/-- A countable subfamily's union has mass at most the indexed sum of the whole disjoint family. -/
theorem IsMeasureOn.countable_subfamily_le_sum {μ X I f a s J : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ I)
    (hav : ∀ i ∈ I, a ‘ i = μ ‘ (f ‘ i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hs : HasIndexedRealSum a I s) (hJI : J ⊆ I) (hJ : J ≤# (ω : V)) :
    realLE (μ ‘ (⋃ˢ (f “ J))) s := by
  by_cases hne : IsNonempty J
  swap
  · have hJ0 : J = ∅ := by
      ext x
      simp only [not_mem_empty, iff_false]
      exact fun hx ↦ hne ⟨x, hx⟩
    have hu : ⋃ˢ (f “ J) = ∅ := by
      ext x
      simp only [not_mem_empty, iff_false]
      intro hx
      obtain ⟨D, hD, _⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hi, _⟩ := mem_image_iff.mp hD
      exact not_mem_empty (hJ0 ▸ hi)
    rw [hu, h.2.2.1]
    exact hs.nonneg
  obtain ⟨e, he, her⟩ := exists_surjection_of_cardLE hne hJ
  have hei (n : V) (hn : n ∈ (ω : V)) : e ‘ n ∈ I :=
    hJI _ (range_subset_of_mem_function he _ (value_mem_range he hn))
  have hbDef : ℒₛₑₜ-function₁[V] (fun n ↦ f ‘ (e ‘ n)) := by zdef
  have hbMap : ∀ n ∈ (ω : V), f ‘ (e ‘ n) ∈ ℘ X := fun n hn ↦
    range_subset_of_mem_function hf _ (value_mem_range hf (hei n hn))
  let b := graphOfDefinable ω (℘ X) (fun n ↦ f ‘ (e ‘ n)) hbDef
  have hb : b ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hbDef hbMap
  have hv (n : V) (hn : n ∈ (ω : V)) : b ‘ n = f ‘ (e ‘ n) := value_graphOfDefinable hbDef hbMap hn
  have hu : ⋃ˢ (range b) = ⋃ˢ (f “ J) := by
    ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
      have hn := (mem_of_mem_functions hb hnD).1
      have hDval := (value_eq_of_kpair_mem hb hnD).symm.trans (hv n hn)
      obtain ⟨C, _, hiC⟩ := exists_of_mem_function hf _ (hei n hn)
      have hCval := value_eq_of_kpair_mem hf hiC
      exact mem_sUnion_iff.mpr ⟨C, mem_image_iff.mpr
        ⟨_, range_subset_of_mem_function he _ (value_mem_range he hn), hiC⟩,
        (hDval.trans hCval) ▸ hxD⟩
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
      obtain ⟨n, hni⟩ := mem_range_iff.mp (her.symm ▸ hi)
      have hn := (mem_of_mem_functions he hni).1
      refine mem_sUnion_iff.mpr ⟨b ‘ n, value_mem_range hb hn, ?_⟩
      rw [hv n hn, value_eq_of_kpair_mem he hni, value_eq_of_kpair_mem hf hiD]
      exact hxD
  obtain ⟨g, hg, hgb, hgd, hgu⟩ := h.1.disjointize hb
  obtain ⟨c, _, hcv, _, p, hp, hlub⟩ := h.2.2.2.2 g hg hgd
  rw [← hu, ← hgu]
  apply hlub.2
  refine ⟨hs.2.1.1, fun r hr ↦ ?_⟩
  obtain ⟨n, hnr⟩ := mem_range_iff.mp hr
  have hn := (mem_of_mem_functions hp.2.1 hnr).1
  have hnω : n ⊆ (ω : V) := IsOrdinal.ω.transitive _ hn
  have hid : Bijective (identity n) n n := by
    refine ⟨identity_mem_function n, identity_injective n, ?_⟩
    ext x
    simp only [mem_range_iff, kpair_mem_identity_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hpn : p ‘ n = μ ‘ (⋃ˢ (g “ n)) := h.partialSum_eq_finite_union hg hcv hgd hnω hn hid hp
    fun m hm ↦ by
      rw [value_eq_of_kpair_mem (identity_mem_function n) (kpair_mem_identity_iff.mpr ⟨hm, rfl⟩)]
  have hEn : (e “ n) ⊆ I := subset_trans (image_subset_of_mem_function he) hJI
  have hfin : IsFinite (e “ n) := (IsFinite.of_mem_ω hn).image_of_mem_function he hnω
  have hsub : ⋃ˢ (g “ n) ⊆ ⋃ˢ (f “ (e “ n)) := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨m, hm, hmD⟩ := mem_image_iff.mp hD
    have hmω := hnω m hm
    have hxb := hgb m hmω x ((value_eq_of_kpair_mem hg hmD).symm ▸ hxD)
    rw [hv m hmω] at hxb
    obtain ⟨i, _, hmi⟩ := exists_of_mem_function he m hmω
    have hmi' := value_eq_of_kpair_mem he hmi
    obtain ⟨C, _, hiC⟩ := exists_of_mem_function hf _ (hei m hmω)
    have hC := value_eq_of_kpair_mem hf hiC
    refine mem_sUnion_iff.mpr ⟨C, mem_image_iff.mpr ⟨e ‘ m, ?_, hiC⟩, hC ▸ hxb⟩
    exact hmi'.symm ▸ mem_image_iff.mpr ⟨m, hm, hmi⟩
  have hbigX : ⋃ˢ (f “ (e “ n)) ⊆ X := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (image_subset_of_mem_function hf D hD) x hxD
  have hle := h.2.2.2.1 _ (mem_power_iff.mpr (subset_trans hsub hbigX)) _
    (mem_power_iff.mpr hbigX) hsub
  have hle' := hs.2.1.2 _ (h.finite_union_mem_subsums hf hs.1 hav hd hEn hfin)
  rw [← hpn, value_eq_of_kpair_mem hp.2.1 hnr] at hle
  exact realLE_trans hle hle'

/-- Additivity on disjoint indexed families of size strictly below `κ`. -/
def IsCardinalAdditiveMeasureOn (μ B X κ : V) : Prop :=
  IsMeasureOn μ B X ∧ ∀ I, I <# κ → ∀ f, f ∈ B ^ I →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) →
    ⋃ˢ (range f) ∈ B ∧ ∃ a, a ∈ (reals : V) ^ I ∧
      (∀ i ∈ I, a ‘ i = μ ‘ (f ‘ i)) ∧ HasIndexedRealSum a I (μ ‘ (⋃ˢ (range f)))

instance IsCardinalAdditiveMeasureOn.definable :
    ℒₛₑₜ-relation₄[V] IsCardinalAdditiveMeasureOn := by
  unfold IsCardinalAdditiveMeasureOn
  zdef

/-- Uncountable cardinals supporting a singleton-null, `κ`-additive probability measure on `℘ κ`. -/
def IsRealValuedMeasurableCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ∈ κ ∧ ∃ μ,
    IsProbabilityMeasureOn μ (℘ κ) κ ∧ IsNontrivialMeasureOn μ (℘ κ) κ ∧
      IsCardinalAdditiveMeasureOn μ (℘ κ) κ κ

instance IsRealValuedMeasurableCardinal.definable :
    ℒₛₑₜ-predicate[V] IsRealValuedMeasurableCardinal := by
  unfold IsRealValuedMeasurableCardinal
  zdef

/-- Disjointization gives `κ`-completeness of the null ideal for arbitrary small families of null
sets (in `ZF`). -/
theorem IsCardinalAdditiveMeasureOn.nullIdeal_cardinalComplete {μ X κ : V}
    (h : IsCardinalAdditiveMeasureOn μ (℘ X) X κ) (hκ : IsCardinal κ)
    (hpos : μ ‘ X ≠ realZero) :
    IsCardinalCompleteIdealOn (measureNullIdeal μ X) X κ := by
  refine ⟨(h.1.nullIdeal_sigmaComplete hpos).1, ?_⟩
  intro H hH hsmall
  obtain ⟨ν, hνκ, hν, e, he⟩ := exists_smaller_cardinal_enumeration hκ hsmall
  obtain ⟨f, hf, hfib⟩ := exists_first_cover_index hν.1 he.mem_function
  rw [he.range_eq] at hf hfib
  let A := ⋃ˢ H
  have hAX : A ⊆ X := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact (mem_measureNullIdeal.mp (hH C hC)).1 x hxC
  have hsub (i : V) : filterPreimage f A {i} ⊆ X :=
    fun x hx ↦ hAX x (mem_filterPreimage.mp hx).1
  have hgDef : ℒₛₑₜ-function₁[V] (fun i ↦ filterPreimage f A {i}) := by zdef
  have hgMap : ∀ i ∈ ν, filterPreimage f A {i} ∈ ℘ X := fun i _ ↦ mem_power_iff.mpr (hsub i)
  let g := graphOfDefinable ν (℘ X) (fun i ↦ filterPreimage f A {i}) hgDef
  have hg : g ∈ (℘ X) ^ ν := graphOfDefinable_mem_function hgDef hgMap
  have hv (i : V) (hi : i ∈ ν) : g ‘ i = filterPreimage f A {i} :=
    value_graphOfDefinable hgDef hgMap hi
  have hU : ⋃ˢ (range g) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
      have hi := (mem_of_mem_functions hg hiC).1
      have hCeq := (value_eq_of_kpair_mem hg hiC).symm.trans (hv i hi)
      exact (mem_filterPreimage.mp (hCeq ▸ hxC)).1
    · intro hx
      have hi : f ‘ x ∈ ν := range_subset_of_mem_function hf _ (value_mem_range hf hx)
      refine mem_sUnion_iff.mpr ⟨g ‘ (f ‘ x), value_mem_range hg hi, ?_⟩
      rw [hv _ hi]
      exact mem_filterPreimage.mpr ⟨hx, mem_singleton_iff.mpr rfl⟩
  have hd : ∀ i ∈ ν, ∀ j ∈ ν, i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅ := by
    intro i hi j hj hij
    ext x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
    rw [hv i hi] at hxi
    rw [hv j hj] at hxj
    exact hij ((mem_singleton_iff.mp (mem_filterPreimage.mp hxi).2).symm.trans
      (mem_singleton_iff.mp (mem_filterPreimage.mp hxj).2))
  obtain ⟨_, a, _, hav, hs⟩ := h.2 ν
    ((cardLT_iff_mem_of_isCardinal hν hκ).mpr hνκ) g hg hd
  have hz : ∀ i ∈ ν, a ‘ i = realZero := by
    intro i hi
    rw [hav i hi, hv i hi]
    have hei : e ‘ i ∈ H :=
      range_subset_of_mem_function he.mem_function _ (value_mem_range he.mem_function hi)
    obtain ⟨heiX, hez⟩ := mem_measureNullIdeal.mp (hH _ hei)
    exact h.1.null_of_subset (mem_power_iff.mpr heiX)
      (mem_power_iff.mpr (hsub i)) (hfib i hi) hez
  have hzero := hs.eq_zero_of_terms_zero hz
  rw [hU] at hzero
  exact mem_measureNullIdeal.mpr ⟨hAX, hzero⟩

/-- For full-power-set finite measures, `κ`-completeness of the null ideal gives `κ`-additivity
(in `ZF`). -/
theorem IsMeasureOn.cardinalAdditive_of_nullIdeal_complete {μ X κ : V}
    (h : IsMeasureOn μ (℘ X) X) (hκ : IsCardinal κ)
    (hc : IsCardinalCompleteIdealOn (measureNullIdeal μ X) X κ) :
    IsCardinalAdditiveMeasureOn μ (℘ X) X κ := by
  refine ⟨h, fun I hsmall f hf hd ↦ ?_⟩
  let A := ⋃ˢ (range f)
  let P := measurePositiveSupport μ f I
  let N := I \ P
  let C := ⋃ˢ (f “ P)
  have hPI : P ⊆ I := fun _ hi ↦ (mem_measurePositiveSupport.mp hi).1
  have hNI : N ⊆ I := fun _ hi ↦ (mem_sdiff_iff.mp hi).1
  have hAX : A ⊆ X := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf D hD) x hxD
  have himg (J : V) : ⋃ˢ (f “ J) ⊆ A := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, _, hiD⟩ := mem_image_iff.mp hD
    exact mem_sUnion_iff.mpr ⟨D, mem_range_iff.mpr ⟨i, hiD⟩, hxD⟩
  have hCA : C ⊆ A := himg P
  have haDef : ℒₛₑₜ-function₁[V] (fun i ↦ μ ‘ (f ‘ i)) := by zdef
  have haMap : ∀ i ∈ I, μ ‘ (f ‘ i) ∈ (reals : V) := fun i hi ↦
    range_subset_of_mem_function h.2.1 _ (value_mem_range h.2.1
      (range_subset_of_mem_function hf _ (value_mem_range hf hi)))
  let a := graphOfDefinable I reals (fun i ↦ μ ‘ (f ‘ i)) haDef
  have ha : a ∈ (reals : V) ^ I := graphOfDefinable_mem_function haDef haMap
  have hav (i : V) (hi : i ∈ I) : a ‘ i = μ ‘ (f ‘ i) := value_graphOfDefinable haDef haMap hi
  obtain ⟨s, hs⟩ := h.exists_indexedRealSum hf ha hav hd
  have hCsum : realLE (μ ‘ C) s := h.countable_subfamily_le_sum hf hav hd hs hPI
    (h.positiveSupport_countable hf hd hκ.1 hsmall.1)
  have hNle : N ≤# I := cardLE_of_subset hNI
  obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal hκ.1 (hNle.trans hsmall.1)
  have hfn := restrict_mem_function_of_subset hf hNI
  have hHran : range (f ↾ N) = f “ N := by
    ext y
    simp only [mem_range_iff, mem_image_iff, kpair_mem_restrict_iff]
    exact ⟨fun ⟨x, hxy, hx⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hxy, hx⟩⟩
  have hHle : (f “ N) ≤# N :=
    hHran ▸ hR.cardLE_of_surjective (mem_function_range_of_mem_function hfn) rfl
  have hHsmall : (f “ N) <# κ := ⟨hHle.trans (hNle.trans hsmall.1),
    fun hh ↦ hsmall.2 (hh.trans (hHle.trans hNle))⟩
  have hHnull : (f “ N) ⊆ measureNullIdeal μ X := by
    intro D hD
    obtain ⟨i, hi, hiD⟩ := mem_image_iff.mp hD
    obtain ⟨hiI, hiP⟩ := mem_sdiff_iff.mp hi
    have hDval := value_eq_of_kpair_mem hf hiD
    refine mem_measureNullIdeal.mpr ⟨mem_power_iff.mp (mem_of_mem_functions hf hiD).2, ?_⟩
    by_contra hz
    exact hiP (mem_measurePositiveSupport.mpr ⟨hiI, hDval.symm ▸ hz⟩)
  have hzero : μ ‘ (⋃ˢ (f “ N)) = realZero :=
    (mem_measureNullIdeal.mp (hc.2 _ hHnull hHsmall)).2
  have hdiff : A \ C ⊆ ⋃ˢ (f “ N) := by
    intro x hx
    obtain ⟨hxA, hxC⟩ := mem_sdiff_iff.mp hx
    obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hxA
    obtain ⟨i, hiD⟩ := mem_range_iff.mp hD
    have hiI := (mem_of_mem_functions hf hiD).1
    have hiN : i ∈ N := mem_sdiff_iff.mpr ⟨hiI, fun hiP ↦ hxC
      (mem_sUnion_iff.mpr ⟨D, mem_image_iff.mpr ⟨i, hiP, hiD⟩, hxD⟩)⟩
    exact mem_sUnion_iff.mpr ⟨D, mem_image_iff.mpr ⟨i, hiN, hiD⟩, hxD⟩
  have hdiff0 := h.null_of_subset (mem_power_iff.mpr (subset_trans (himg N) hAX))
    (mem_power_iff.mpr fun x hx ↦ hAX x (mem_sdiff_iff.mp hx).1) hdiff hzero
  have hmass : μ ‘ C = μ ‘ A := by
    have hh := (h.conull_iff_full_inter hAX).mp hdiff0
    have hi : C ∩ A = C := by
      ext x
      exact ⟨fun hx ↦ (mem_inter_iff.mp hx).1, fun hx ↦ mem_inter_iff.mpr ⟨hx, hCA x hx⟩⟩
    simpa only [hi] using hh
  have hsumA : realLE s (μ ‘ A) := by
    apply hs.2.2
    refine ⟨range_subset_of_mem_function h.2.1 _
      (value_mem_range h.2.1 (mem_power_iff.mpr hAX)), fun r hr ↦ ?_⟩
    exact h.finiteIndexedSubsum_le hf hav hd hAX
      (fun i hi x hx ↦ mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf hi, hx⟩)
      (mem_finiteRealSubsums.mp hr).2
  have heq : s = μ ‘ A := realLE_antisymm hsumA (hmass ▸ hCsum)
  exact ⟨mem_power_iff.mpr hAX, a, ha, hav, heq ▸ hs⟩

theorem IsProbabilityMeasureOn.cardinalAdditive_iff_nullIdeal_complete {μ X κ : V}
    (hp : IsProbabilityMeasureOn μ (℘ X) X) (hκ : IsCardinal κ) :
    IsCardinalAdditiveMeasureOn μ (℘ X) X κ ↔
      IsCardinalCompleteIdealOn (measureNullIdeal μ X) X κ :=
  ⟨fun h ↦ h.nullIdeal_cardinalComplete hκ fun hz ↦ realOne_ne_realZero (hp.2.symm.trans hz),
    hp.1.cardinalAdditive_of_nullIdeal_complete hκ⟩

theorem IsLeastProbabilityMeasureCardinal.cardinalAdditive {κ μ : V}
    (hκ : IsLeastProbabilityMeasureCardinal κ) (hp : IsProbabilityMeasureOn μ (℘ κ) κ) :
    IsCardinalAdditiveMeasureOn μ (℘ κ) κ κ :=
  hp.1.cardinalAdditive_of_nullIdeal_complete hκ.1 (hκ.nullIdeal_cardinalComplete hp)

/-- The least cardinal supporting a singleton-null probability measure is real-valued measurable
(in `ZF`). -/
theorem IsLeastProbabilityMeasureCardinal.isRealValuedMeasurable {κ : V}
    (hκ : IsLeastProbabilityMeasureCardinal κ) : IsRealValuedMeasurableCardinal κ := by
  obtain ⟨μ, hp, hn⟩ := hκ.2.1
  exact ⟨hκ.1, hκ.uncountable, μ, hp, hn, hκ.cardinalAdditive hp⟩

/-! ### Countable subadditivity, finite cutoffs, and coordinate cutoffs -/

/-- Countable subadditivity against any summable upper bounds for the terms. -/
theorem IsMeasureOn.union_le_sum_of_bounds {μ B X f a s : V}
    (h : IsMeasureOn μ B X) (hf : f ∈ B ^ (ω : V))
    (hs : HasNonnegativeRealSum a s)
    (hb : ∀ n ∈ (ω : V), realLE (μ ‘ (f ‘ n)) (a ‘ n)) :
    realLE (μ ‘ (⋃ˢ (range f))) s := by
  obtain ⟨g, hg, hsub, hd, hu⟩ := h.1.disjointize hf
  obtain ⟨b, _, hv, hsum⟩ := h.2.2.2.2 g hg hd
  rw [← hu]
  refine hsum.mono hs fun n hn ↦ ?_
  rw [hv n hn]
  exact realLE_trans (h.2.2.2.1 _
    (range_subset_of_mem_function hg _ (value_mem_range hg hn)) _
    (range_subset_of_mem_function hf _ (value_mem_range hf hn)) (hsub n hn)) (hb n hn)

/-- Every strict lower bound for a countable union's measure is exceeded by some finite initial
union. -/
theorem IsMeasureOn.exists_finite_prefix_above {μ X f t : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ (ω : V))
    (ht : realLT t (μ ‘ (⋃ˢ (range f)))) :
    ∃ n ∈ (ω : V), realLT t (μ ‘ (⋃ˢ (f “ n))) := by
  obtain ⟨g, hg, hsub, hd, hu⟩ := h.1.disjointize hf
  obtain ⟨a, _, hv, _, p, hp, hlub⟩ := h.2.2.2.2 g hg hd
  have hex : ∃ n ∈ (ω : V), realLT t (p ‘ n) := by
    by_contra hn
    have hub : IsUpperBound (range p) t := by
      refine ⟨ht.1, fun z hz ↦ ?_⟩
      obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
      have hno := (mem_of_mem_functions hp.2.1 hnz).1
      have hzR := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hno)
      rw [← value_eq_of_kpair_mem hp.2.1 hnz]
      rcases realLT_trichotomy hzR ht.1 with hh | hh | hh
      · exact realLE_of_realLT hh
      · rw [hh]; exact realLE_refl ht.1
      · exact (hn ⟨n, hno, hh⟩).elim
    have hh := hlub.2 t hub
    rw [hu] at hh
    exact realLT_irrefl (realLT_of_realLT_of_realLE ht hh)
  obtain ⟨n, hn, htn⟩ := hex
  have hnω := IsOrdinal.ω.transitive _ hn
  have hid : Bijective (identity n) n n := by
    refine ⟨identity_mem_function n, identity_injective n, ?_⟩
    ext x
    simp only [mem_range_iff, kpair_mem_identity_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hpn : p ‘ n = μ ‘ (⋃ˢ (g “ n)) := h.partialSum_eq_finite_union hg hv hd hnω hn hid hp
    fun m hm ↦ by
      rw [value_eq_of_kpair_mem (identity_mem_function n) (kpair_mem_identity_iff.mpr ⟨hm, rfl⟩)]
  have hUX (e : V) (he : e ∈ (℘ X) ^ (ω : V)) : ⋃ˢ (e “ n) ⊆ X := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (image_subset_of_mem_function he A hA) x hxA
  have hgf : ⋃ˢ (g “ n) ⊆ ⋃ˢ (f “ n) := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    obtain ⟨m, hm, hmA⟩ := mem_image_iff.mp hA
    have hmω := hnω m hm
    obtain ⟨C, _, hmC⟩ := exists_of_mem_function hf m hmω
    exact mem_sUnion_iff.mpr ⟨C, mem_image_iff.mpr ⟨m, hm, hmC⟩,
      (value_eq_of_kpair_mem hf hmC) ▸ hsub m hmω x
        ((value_eq_of_kpair_mem hg hmA).symm ▸ hxA)⟩
  refine ⟨n, hn, ?_⟩
  rw [hpn] at htn
  exact realLT_of_realLT_of_realLE htn
    (h.2.2.2.1 _ (mem_power_iff.mpr (hUX g hg)) _ (mem_power_iff.mpr (hUX f hf)) hgf)

theorem IsMeasureOn.add_complement {μ X A : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) :
    realAdd (μ ‘ A) (μ ‘ (X \ A)) = μ ‘ X := by
  have hC : X \ A ⊆ X := fun _ hx ↦ (mem_sdiff_iff.mp hx).1
  have hd : A ∩ (X \ A) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_sdiff_iff, not_mem_empty, iff_false]
    tauto
  have hu : A ∪ (X \ A) = X := by
    ext x
    simp only [mem_union_iff, mem_sdiff_iff]
    constructor
    · rintro (hx | hx)
      · exact hA x hx
      · exact hx.1
    · intro hx
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr ⟨hx, hxA⟩
  exact (h.add_disjoint (mem_power_iff.mpr hA) (mem_power_iff.mpr hC) hd).symm.trans
    (congrArg (fun S ↦ μ ‘ S) hu)

theorem IsMeasureOn.positive_complement_of_lt_total {μ X A : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X)
    (hlt : realLT (μ ‘ A) (μ ‘ X)) : μ ‘ (X \ A) ≠ realZero := by
  intro hz
  have he := h.add_complement hA
  rw [hz, realAdd_zero_right (h.nonneg (mem_power_iff.mpr hA)).2.1] at he
  exact realLT_irrefl (he ▸ hlt)

/-- A summable error budget strictly below total mass leaves a positive set. -/
theorem IsMeasureOn.positive_outside_summable_union {μ X f a s : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hs : HasNonnegativeRealSum a s)
    (hb : ∀ n ∈ (ω : V), realLE (μ ‘ (f ‘ n)) (a ‘ n))
    (hlt : realLT s (μ ‘ X)) : μ ‘ (X \ ⋃ˢ (range f)) ≠ realZero := by
  have hsub : ⋃ˢ (range f) ⊆ X := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf A hA) x hxA
  exact h.positive_complement_of_lt_total hsub
    (realLT_of_realLE_of_realLT (h.union_le_sum_of_bounds hf hs hb) hlt)

theorem IsMeasureOn.complement_lt_of_lower_bound {μ X A ε : V}
    (h : IsMeasureOn μ (℘ X) X) (hA : A ⊆ X) (hε : ε ∈ (reals : V))
    (ha : realLT (realAdd (μ ‘ X) (realNeg ε)) (μ ‘ A)) :
    realLT (μ ‘ (X \ A)) ε := by
  have hXR := (h.nonneg (mem_power_iff.mpr (subset_refl X))).2.1
  have hAR := (h.nonneg (mem_power_iff.mpr hA)).2.1
  have hCR :=
    (h.nonneg (mem_power_iff.mpr (show X \ A ⊆ X from fun _ hx ↦ (mem_sdiff_iff.mp hx).1))).2.1
  have ht := realLT_add_right ha hε
  rw [realAdd_assoc hXR (realNeg_mem_reals hε) hε, realAdd_left_neg hε,
    realAdd_zero_right hXR] at ht
  have hbad (hc : realLE ε (μ ‘ (X \ A))) : False := by
    have hh := realLT_of_realLT_of_realLE ht (realLE_add_left hAR hc)
    rw [h.add_complement hA] at hh
    exact realLT_irrefl hh
  rcases realLT_trichotomy hCR hε with hl | he | hr
  · exact hl
  · exact (hbad (he.symm ▸ realLE_refl hε)).elim
  · exact (hbad (realLE_of_realLT hr)).elim

/-- A countable cover admits finite initial unions with arbitrarily small error. -/
theorem IsMeasureOn.exists_finite_cutoff {μ X f ε : V}
    (h : IsMeasureOn μ (℘ X) X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hcover : ⋃ˢ (range f) = X) (hε : realLT realZero ε) :
    ∃ n ∈ (ω : V), realLT (μ ‘ (X \ ⋃ˢ (f “ n))) ε := by
  have hneg : realLT (realNeg ε) realZero := by
    have hh := realLT_add_right hε (realNeg_mem_reals hε.2.1)
    simpa only [realAdd_zero_left (realNeg_mem_reals hε.2.1),
      realAdd_right_neg hε.2.1] using hh
  have hXR := (h.nonneg (mem_power_iff.mpr (subset_refl X))).2.1
  have ht : realLT (realAdd (μ ‘ X) (realNeg ε)) (μ ‘ (⋃ˢ (range f))) := by
    rw [hcover]
    simpa only [realAdd_zero_right hXR] using realLT_add_left hXR hneg
  obtain ⟨n, hn, hlt⟩ := h.exists_finite_prefix_above hf ht
  refine ⟨n, hn, h.complement_lt_of_lower_bound ?_ hε.2.1 hlt⟩
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
  exact mem_power_iff.mp (image_subset_of_mem_function hf A hA) x hxA

noncomputable def natCoordinateTail (F X n k : V) : V :=
  sep X (fun x ↦ (F ‘ x) ‘ n ∉ k) (by zdef)

@[simp] theorem mem_natCoordinateTail {F X n k x : V} :
    x ∈ natCoordinateTail F X n k ↔ x ∈ X ∧ (F ‘ x) ‘ n ∉ k := by
  simp only [natCoordinateTail, mem_sep_iff]

instance natCoordinateTail.definable : ℒₛₑₜ-function₄[V] natCoordinateTail := by
  have hd : ℒₛₑₜ-relation₅[V] (fun A F X n k ↦ ∀ x, x ∈ A ↔ x ∈ X ∧ (F ‘ x) ‘ n ∉ k) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = natCoordinateTail (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_natCoordinateTail]

theorem IsMeasureOn.exists_coordinate_cutoff {μ X F n ε : V}
    (h : IsMeasureOn μ (℘ X) X) (hF : F ∈ ((ω : V) ^ (ω : V)) ^ X)
    (hn : n ∈ (ω : V)) (hε : realLT realZero ε) :
    ∃ k ∈ (ω : V), realLT (μ ‘ (natCoordinateTail F X n k)) ε := by
  let C : V → V := fun m ↦ sep X (fun x ↦ (F ‘ x) ‘ n = m) (by zdef)
  have hCd : ℒₛₑₜ-function₁[V] C := by
    have hd : ℒₛₑₜ-relation[V] (fun A m ↦ ∀ x, x ∈ A ↔ x ∈ X ∧ (F ‘ x) ‘ n = m) := by zdef
    apply hd.of_iff
    intro v
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  have hfMap : ∀ m ∈ (ω : V), C m ∈ ℘ X := fun _ _ ↦
    mem_power_iff.mpr fun _ hx ↦ (mem_sep_iff.mp hx).1
  let f := graphOfDefinable ω (℘ X) C hCd
  have hf : f ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hCd hfMap
  have hval (m : V) (hm : m ∈ (ω : V)) : f ‘ m = C m := value_graphOfDefinable hCd hfMap hm
  have hcover : ⋃ˢ (range f) = X := by
    ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      exact mem_power_iff.mp (range_subset_of_mem_function hf A hA) x hxA
    · intro hx
      have hxF := range_subset_of_mem_function hF _ (value_mem_range hF hx)
      have hm := range_subset_of_mem_function hxF _ (value_mem_range hxF hn)
      exact mem_sUnion_iff.mpr ⟨C ((F ‘ x) ‘ n),
        (hval _ hm) ▸ value_mem_range hf hm, mem_sep_iff.mpr ⟨hx, rfl⟩⟩
  obtain ⟨k, hk, he⟩ := h.exists_finite_cutoff hf hcover hε
  have htail : X \ ⋃ˢ (f “ k) = natCoordinateTail F X n k := by
    ext x
    simp only [mem_sdiff_iff, mem_natCoordinateTail]
    constructor
    · rintro ⟨hx, hout⟩
      refine ⟨hx, fun hm ↦ ?_⟩
      have hmω := IsOrdinal.ω.transitive _ hk _ hm
      have hp : ⟨(F ‘ x) ‘ n, C ((F ‘ x) ‘ n)⟩ₖ ∈ f :=
        kpair_mem_graphOfDefinable_iff.mpr ⟨hmω, hfMap _ hmω, rfl⟩
      exact hout (mem_sUnion_iff.mpr ⟨_, mem_image_iff.mpr ⟨_, hm, hp⟩, mem_sep_iff.mpr ⟨hx, rfl⟩⟩)
    · rintro ⟨hx, hout⟩
      refine ⟨hx, fun hu ↦ ?_⟩
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hu
      obtain ⟨m, hm, hmA⟩ := mem_image_iff.mp hA
      have heA : A = C m := (value_eq_of_kpair_mem hf hmA).symm.trans
        (hval m (IsOrdinal.ω.transitive _ hk _ hm))
      exact hout ((mem_sep_iff.mp (heA ▸ hxA)).2.symm ▸ hm)
  exact ⟨k, hk, htail ▸ he⟩

theorem IsMeasureOn.exists_coordinate_cutoffs {μ X F a : V}
    (h : IsMeasureOn μ (℘ X) X) (hF : F ∈ ((ω : V) ^ (ω : V)) ^ X)
    (ha : ∀ n ∈ (ω : V), realLT realZero (a ‘ n)) (hAC : HasChoice V) :
    ∃ g ∈ (ω : V) ^ (ω : V),
      ∀ n ∈ (ω : V), realLT (μ ‘ (natCoordinateTail F X n (g ‘ n))) (a ‘ n) := by
  let C : V → V := fun n ↦ sep (ω : V)
    (fun k ↦ realLT (μ ‘ (natCoordinateTail F X n k)) (a ‘ n)) (by zdef)
  have hCd : ℒₛₑₜ-function₁[V] C := by
    have hd : ℒₛₑₜ-relation[V] (fun A n ↦ ∀ k, k ∈ A ↔ k ∈ (ω : V) ∧
        realLT (μ ‘ (natCoordinateTail F X n k)) (a ‘ n)) := by zdef
    apply hd.of_iff
    intro v
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  obtain ⟨c, _, hc⟩ := hAC.exists_power_choiceFunction (ω : V)
  have hsel (n : V) (hn : n ∈ (ω : V)) : c ‘ (C n) ∈ C n := by
    apply hc (C n) (fun _ hk ↦ (mem_sep_iff.mp hk).1)
    obtain ⟨k, hk, he⟩ := h.exists_coordinate_cutoff hF hn (ha n hn)
    exact ⟨k, mem_sep_iff.mpr ⟨hk, he⟩⟩
  have hgDef : ℒₛₑₜ-function₁[V] (fun n ↦ c ‘ (C n)) := by zdef
  have hgMap : ∀ n ∈ (ω : V), c ‘ (C n) ∈ (ω : V) := fun n hn ↦ (mem_sep_iff.mp (hsel n hn)).1
  let g := graphOfDefinable ω ω (fun n ↦ c ‘ (C n)) hgDef
  have hg : g ∈ (ω : V) ^ (ω : V) := graphOfDefinable_mem_function hgDef hgMap
  refine ⟨g, hg, fun n hn ↦ ?_⟩
  rw [value_graphOfDefinable hgDef hgMap hn]
  exact (mem_sep_iff.mp (hsel n hn)).2

end FFL.FirstOrder.SetTheory
