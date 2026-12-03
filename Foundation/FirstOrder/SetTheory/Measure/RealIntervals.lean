module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Descriptive.Continuous
public import Foundation.FirstOrder.SetTheory.Measure.OuterCover
public import Foundation.FirstOrder.SetTheory.Topology.Compact

/-!
# Real Half-Open Intervals, Boxes, Closed/Open Boxes, and Borel Generation

This file develops one-dimensional and finite-dimensional real half-open intervals and boxes,
compactness of closed boxes, openness of open boxes, the scalar-to-`ℝ¹` embedding, and Borel
generation on `ℝⁿ` in `ZF`:

- auxiliary real-arithmetic and finite-intersection helpers (`realAdd_add_right_neg`,
  `realLT_of_realAbs_add_neg_lt_right`, `realLE_self_abs`, `realLE_neg_abs`,
  `realNeg_add`, `realNeg_neg`, `prod_cardLE_omega_of_cardLE_omega`,
  `IsTopologyOn.sInter_mem_of_finite_nonempty`);
- one-dimensional bounded half-open intervals (`realHalfOpenInterval`, `realHalfOpenIntervals`,
  `realHalfOpenIntervals_isSemiring`), rational half-open interval basis
  (`rationalRealHalfOpenIntervals`, `rationalRealHalfOpenIntervals_isBasisOn`,
  `rationalRealHalfOpenIntervals_cardLE_omega`), and finite interval bounds
  (`exists_realHalfOpenInterval_bound_of_finite`,
  `exists_realHalfOpenInterval_containing_finite_family`);
- `I`-indexed half-open boxes (`realCoordinateSpace`, `realHalfOpenBox`, `realHalfOpenBoxes`,
  `exists_realHalfOpenBox_intersection`, `realHalfOpenBoxes_inter_mem`,
  `exists_realBox_of_coordinateIntervalFamily`,
  `coordinateProductBasis_subset_realHalfOpenBoxes`);
- bounded open intervals (`realOpenInterval`, `realOpenInterval_mem_topology`,
  `realHalfOpenInterval_subset_pos_expansion`), closed boxes (`realClosedBox`,
  `realClosedBox_isCompactSubset`), open boxes (`realOpenBox`,
  `coordinateSubsetProduct_mem_topology_of_finite`, `realOpenBox_mem_topology`);
- the canonical scalar-to-`ℝ¹` bijection (`realLinePoint`, `realLineEmbedding`,
  `realLineEmbedding_bijective`);
- Borel generation by half-open boxes (`realLowerOpenRay`, `realHalfOpenBox_mem_borelSets`,
  `realPower_open_exists_countable_halfOpenBox_cover`,
  `realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets`).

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

/-! ### Auxiliary real-order, cardinality, and topology helpers -/

lemma realAdd_add_right_neg {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realAdd (realAdd x y) (realNeg y) = x :=
  congrArg RealSet.val
    (a₁ := ((⟨x, hx⟩ : RealSet V) + ⟨y, hy⟩) + -⟨y, hy⟩) (a₂ := ⟨x, hx⟩) (by ring)

lemma realNeg_add {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realNeg (realAdd x y) = realAdd (realNeg x) (realNeg y) :=
  congrArg RealSet.val
    (a₁ := -((⟨x, hx⟩ : RealSet V) + ⟨y, hy⟩)) (a₂ := -⟨x, hx⟩ + -⟨y, hy⟩) (by ring)

lemma realNeg_neg {x : V} (hx : x ∈ (reals : V)) : realNeg (realNeg x) = x :=
  congrArg RealSet.val (a₁ := -(-(⟨x, hx⟩ : RealSet V))) (a₂ := ⟨x, hx⟩) (by ring)

lemma realLE_self_abs {x : V} (hx : x ∈ (reals : V)) : realLE x (realAbs x) := by
  have h : (⟨x, hx⟩ : RealSet V) ≤ |⟨x, hx⟩| := le_abs_self _
  have he : (|⟨x, hx⟩| : RealSet V).val = realAbs x := (RealSet.realAbs_eq_abs ⟨x, hx⟩).symm
  exact ⟨hx, realAbs_mem_reals hx, he ▸ h.2.2⟩

lemma realLE_neg_abs {x : V} (hx : x ∈ (reals : V)) : realLE (realNeg x) (realAbs x) := by
  have h : -(⟨x, hx⟩ : RealSet V) ≤ |⟨x, hx⟩| := neg_le_abs _
  have he : (|⟨x, hx⟩| : RealSet V).val = realAbs x := (RealSet.realAbs_eq_abs ⟨x, hx⟩).symm
  exact ⟨realNeg_mem_reals hx, realAbs_mem_reals hx, he ▸ h.2.2⟩

lemma realLT_of_realAbs_add_neg_lt_right {x y δ : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) (hδ : δ ∈ (reals : V))
    (h : realLT (realAbs (realAdd x (realNeg y))) δ) : realLT x (realAdd y δ) := by
  let X : RealSet V := ⟨x, hx⟩
  let Y : RealSet V := ⟨y, hy⟩
  let D : RealSet V := ⟨δ, hδ⟩
  have hAbs : |X - Y| < D := by
    have he : (|X - Y| : RealSet V).val = realAbs (realAdd x (realNeg y)) :=
      (RealSet.realAbs_eq_abs (X - Y)).symm
    exact ⟨(|X - Y| : RealSet V).mem, hδ, he.symm ▸ h.2.2⟩
  have hlt : X - Y < D := (abs_lt.mp hAbs).2
  change X < Y + D
  linarith

lemma prod_cardLE_omega_of_cardLE_omega {A B : V}
    (hA : A ≤# (ω : V)) (hB : B ≤# (ω : V)) : A ×ˢ B ≤# (ω : V) := by
  obtain ⟨f, hf, hfi⟩ := hA
  obtain ⟨g, hg, hgi⟩ := hB
  have hpDef : ℒₛₑₜ-function₁[V] (fun p ↦ ⟨f ‘ (kpair.π₁ p), g ‘ (kpair.π₂ p)⟩ₖ) := by zdef
  have hpMap : ∀ p ∈ A ×ˢ B, ⟨f ‘ (kpair.π₁ p), g ‘ (kpair.π₂ p)⟩ₖ ∈ (ω : V) ×ˢ (ω : V) := by
    intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    simp only [kpair.π₁_kpair, kpair.π₂_kpair]
    exact kpair_mem_iff.mpr ⟨range_subset_of_mem_function hf _ (value_mem_range hf ha),
      range_subset_of_mem_function hg _ (value_mem_range hg hb)⟩
  let h := graphOfDefinable (A ×ˢ B) ((ω : V) ×ˢ (ω : V))
    (fun p ↦ ⟨f ‘ (kpair.π₁ p), g ‘ (kpair.π₂ p)⟩ₖ) hpDef
  have hh : h ∈ ((ω : V) ×ˢ (ω : V)) ^ (A ×ˢ B) := graphOfDefinable_mem_function hpDef hpMap
  have hInj : Injective h := by
    intro p q z hpz hqz
    have hp := (mem_of_mem_functions hh hpz).1
    have hq := (mem_of_mem_functions hh hqz).1
    have hv : h ‘ p = h ‘ q :=
      (value_eq_of_kpair_mem hh hpz).trans (value_eq_of_kpair_mem hh hqz).symm
    rw [value_graphOfDefinable hpDef hpMap hp, value_graphOfDefinable hpDef hpMap hq] at hv
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_prod_iff.mp hq
    simp only [kpair.π₁_kpair, kpair.π₂_kpair, kpair_iff] at hv
    rw [function_injective_value hf hfi ha₁ ha₂ hv.1,
      function_injective_value hg hgi hb₁ hb₂ hv.2]
  exact CardLE.trans ⟨h, hh, hInj⟩
    (prod_cardEQ_self_of_isCardinal_of_ω_subset isCardinal_ω (subset_refl (ω : V))).le

lemma space_realMetricTopologicalSpace :
    Topology.space (realMetricTopologicalSpace : V) = reals := by
  simp [realMetricTopologicalSpace, Metric.topologicalSpace, space_metricTopologicalSpace,
    realMetricSpace, Metric.space_mk]

lemma realMetricTopologicalSpace_isTopologicalSpace :
    IsTopologicalSpace (realMetricTopologicalSpace : V) :=
  Metric.topologicalSpace_isTopologicalSpace realMetricSpace_isMetricSpace

instance productCylinder.definable : ℒₛₑₜ-function₄[V] productCylinder := by
  have hd : ℒₛₑₜ-relation₅[V] (fun C F I i U ↦
      ∀ f, f ∈ C ↔ f ∈ productSpace F I ∧ f ‘ i ∈ U) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = productCylinder (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, productCylinder, mem_sep_iff]

lemma IsTopologyOn.sInter_mem_of_finite_nonempty {τ X H : V}
    (h : IsTopologyOn τ X) (hH : H ⊆ τ) (hFin : IsFinite H) (hNe : IsNonempty H) :
    ⋂ˢ H ∈ τ := by
  classical
  have hInd := finiteSet_induction (P := fun H : V ↦ H ⊆ τ → IsNonempty H → ⋂ˢ H ∈ τ)
    (by zdef) (fun _ ⟨_, hx⟩ ↦ (not_mem_empty hx).elim) (by
      intro U H ih hSub _
      have hU : U ∈ τ := hSub U (mem_insert.mpr (Or.inl rfl))
      by_cases hHNe : IsNonempty H
      · have hHτ : ⋂ˢ H ∈ τ := ih (fun W hW ↦ hSub W (mem_insert.mpr (Or.inr hW))) hHNe
        have hEq : ⋂ˢ insert U H = U ∩ ⋂ˢ H := by
          ext x
          have : IsNonempty (insert U H) := ⟨U, mem_insert.mpr (Or.inl rfl)⟩
          have : IsNonempty H := hHNe
          simp only [mem_sInter_iff_of_nonempty, mem_inter_iff, mem_insert]
          exact ⟨fun hx ↦ ⟨hx U (Or.inl rfl), fun W hW ↦ hx W (Or.inr hW)⟩,
            fun ⟨hxU, hxH⟩ W hW ↦ hW.elim (fun he ↦ he.symm ▸ hxU) (hxH W)⟩
        rw [hEq]; exact h.inter_mem hU hHτ
      · have hHEmpty : H = ∅ := by
          ext W; exact ⟨fun hW ↦ (hHNe ⟨W, hW⟩).elim, fun hW ↦ (not_mem_empty hW).elim⟩
        rw [hHEmpty]
        have hEq : ⋂ˢ insert U (∅ : V) = U := by
          ext x
          have : IsNonempty (insert U (∅ : V)) := ⟨U, mem_insert.mpr (Or.inl rfl)⟩
          simp only [mem_sInter_iff_of_nonempty, mem_insert, not_mem_empty, or_false]
          exact ⟨fun hx ↦ hx U rfl, fun hx W hW ↦ hW ▸ hx⟩
        rw [hEq]; exact hU) hFin
  exact hInd hH hNe

/-! ### Bounded half-open real intervals -/

/-- Bounded half-open real intervals `[a, b)`, allowing degenerate endpoints. -/
noncomputable def realHalfOpenInterval (a b : V) : V :=
  {x ∈ (reals : V) ; realLE a x ∧ realLT x b}

@[simp] theorem mem_realHalfOpenInterval {a b x : V} :
    x ∈ realHalfOpenInterval a b ↔ x ∈ (reals : V) ∧ realLE a x ∧ realLT x b := mem_sep_iff

instance realHalfOpenInterval.definable : ℒₛₑₜ-function₂[V] realHalfOpenInterval := by
  have hd : ℒₛₑₜ-relation₃[V] (fun I a b ↦ ∀ x,
    x ∈ I ↔ x ∈ (reals : V) ∧ realLE a x ∧ realLT x b) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = realHalfOpenInterval (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_realHalfOpenInterval]

theorem realLT_not_reverse_realLE {x y : V} (h : realLT x y) : ¬ realLE y x := fun hr ↦
  ((ssubset_def).mp h.2.2).2 (realLE_antisymm (realLE_of_realLT h) hr)

theorem realLT_of_not_reverse_realLE {x y : V} (hx : x ∈ (reals : V))
    (hy : y ∈ (reals : V)) (h : ¬ realLE y x) : realLT x y :=
  realLT_of_realLE_of_ne ((realLE_total hx hy).resolve_right h) (fun he ↦ h (he ▸ realLE_refl hx))

theorem realLE_of_not_reverse_realLT {x y : V} (hx : x ∈ (reals : V))
    (hy : y ∈ (reals : V)) (h : ¬ realLT y x) : realLE x y := by
  rcases realLT_trichotomy hx hy with hlt | he | hlt
  · exact realLE_of_realLT hlt
  · subst x; exact realLE_refl hy
  · exact (h hlt).elim

theorem realHalfOpenInterval_eq_empty_of_not_lt {a b : V} (h : ¬ realLT a b) :
    realHalfOpenInterval a b = ∅ := by
  ext x
  exact ⟨fun hx ↦ (h (realLT_of_realLE_of_realLT (mem_realHalfOpenInterval.mp hx).2.1
      (mem_realHalfOpenInterval.mp hx).2.2)).elim,
    fun hx ↦ (not_mem_empty hx).elim⟩

theorem realHalfOpenInterval_nonempty_iff {a b : V} :
    IsNonempty (realHalfOpenInterval a b) ↔ realLT a b :=
  ⟨fun ⟨_, hx⟩ ↦ realLT_of_realLE_of_realLT (mem_realHalfOpenInterval.mp hx).2.1
      (mem_realHalfOpenInterval.mp hx).2.2,
   fun h ↦ ⟨a, mem_realHalfOpenInterval.mpr ⟨h.1, realLE_refl h.1, h⟩⟩⟩

theorem real_union_mem_reals {a b : V} (ha : a ∈ (reals : V))
    (hb : b ∈ (reals : V)) : a ∪ b ∈ (reals : V) := by
  rcases realLE_total ha hb with hab | hba
  · have he : a ∪ b = b := by
      ext x; simp only [mem_union_iff]; exact ⟨fun h ↦ h.elim (hab.2.2 x) id, Or.inr⟩
    rw [he]; exact hb
  · have he : a ∪ b = a := by
      ext x; simp only [mem_union_iff]; exact ⟨fun h ↦ h.elim id (hba.2.2 x), Or.inl⟩
    rw [he]; exact ha

theorem real_inter_mem_reals {a b : V} (ha : a ∈ (reals : V))
    (hb : b ∈ (reals : V)) : a ∩ b ∈ (reals : V) := by
  rcases realLE_total ha hb with hab | hba
  · have he : a ∩ b = a := by
      ext x; simp only [mem_inter_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hab.2.2 x h⟩⟩
    rw [he]; exact ha
  · have he : a ∩ b = b := by
      ext x; simp only [mem_inter_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hba.2.2 x h, h⟩⟩
    rw [he]; exact hb

theorem realHalfOpenInterval_inter {a b c d : V}
    (ha : a ∈ (reals : V)) (hb : b ∈ (reals : V))
    (hc : c ∈ (reals : V)) (hd : d ∈ (reals : V)) :
    realHalfOpenInterval a b ∩ realHalfOpenInterval c d =
      realHalfOpenInterval (a ∪ c) (b ∩ d) := by
  ext x
  simp only [mem_inter_iff, mem_realHalfOpenInterval]
  constructor
  · rintro ⟨⟨hx, hax, hxb⟩, ⟨_, hcx, hxd⟩⟩
    refine ⟨hx, ⟨real_union_mem_reals ha hc, hx,
      fun y hy ↦ (mem_union_iff.mp hy).elim (hax.2.2 y) (hcx.2.2 y)⟩, ?_⟩
    rcases realLE_total hb hd with hbd | hdb
    · have he : b ∩ d = b := by
        ext y; simp only [mem_inter_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hbd.2.2 y h⟩⟩
      rw [he]; exact hxb
    · have he : b ∩ d = d := by
        ext y; simp only [mem_inter_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hdb.2.2 y h, h⟩⟩
      rw [he]; exact hxd
  · rintro ⟨hx, hLower, hUpper⟩
    have habx : realLE x b := realLE_trans (realLE_of_realLT hUpper)
      ⟨real_inter_mem_reals hb hd, hb, fun _ hy ↦ (mem_inter_iff.mp hy).1⟩
    have hadx : realLE x d := realLE_trans (realLE_of_realLT hUpper)
      ⟨real_inter_mem_reals hb hd, hd, fun _ hy ↦ (mem_inter_iff.mp hy).2⟩
    have hxb : realLT x b := realLT_of_realLE_of_ne habx fun he ↦ by
      subst x; exact realLT_not_reverse_realLE hUpper
        ⟨real_inter_mem_reals hb hd, hb, fun _ hy ↦ (mem_inter_iff.mp hy).1⟩
    have hxd : realLT x d := realLT_of_realLE_of_ne hadx fun he ↦ by
      subst x; exact realLT_not_reverse_realLE hUpper
        ⟨real_inter_mem_reals hb hd, hd, fun _ hy ↦ (mem_inter_iff.mp hy).2⟩
    exact ⟨⟨hx, ⟨ha, hx, fun y hy ↦ hLower.2.2 y (mem_union_iff.mpr (Or.inl hy))⟩, hxb⟩,
      ⟨hx, ⟨hc, hx, fun y hy ↦ hLower.2.2 y (mem_union_iff.mpr (Or.inr hy))⟩, hxd⟩⟩

/-- The one-dimensional source family of bounded half-open intervals, including `∅`. -/
noncomputable def realHalfOpenIntervals : V :=
  {I ∈ ℘ (reals : V) ; ∃ a ∈ (reals : V), ∃ b ∈ (reals : V), I = realHalfOpenInterval a b}

@[simp] theorem mem_realHalfOpenIntervals {I : V} :
    I ∈ (realHalfOpenIntervals : V) ↔
      ∃ a ∈ (reals : V), ∃ b ∈ (reals : V), I = realHalfOpenInterval a b := by
  simp only [realHalfOpenIntervals, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun ⟨a, ha, b, hb, h⟩ ↦
    ⟨h ▸ fun _ hx ↦ (mem_realHalfOpenInterval.mp hx).1, a, ha, b, hb, h⟩⟩

theorem realHalfOpenIntervals_empty_mem : (∅ : V) ∈ (realHalfOpenIntervals : V) :=
  mem_realHalfOpenIntervals.mpr ⟨realZero, realZero_mem_reals, realZero, realZero_mem_reals,
    (realHalfOpenInterval_eq_empty_of_not_lt
      (fun h ↦ realLT_not_reverse_realLE h (realLE_refl realZero_mem_reals))).symm⟩

theorem realHalfOpenIntervals_inter_mem {I J : V}
    (hI : I ∈ (realHalfOpenIntervals : V)) (hJ : J ∈ (realHalfOpenIntervals : V)) :
    I ∩ J ∈ (realHalfOpenIntervals : V) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_realHalfOpenIntervals.mp hI
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_realHalfOpenIntervals.mp hJ
  exact mem_realHalfOpenIntervals.mpr ⟨a ∪ c, real_union_mem_reals ha hc,
    b ∩ d, real_inter_mem_reals hb hd, realHalfOpenInterval_inter ha hb hc hd⟩

theorem realHalfOpenIntervals_difference_partition {I J : V}
    (hI : I ∈ (realHalfOpenIntervals : V)) (hJ : J ∈ (realHalfOpenIntervals : V)) :
    ∃ H, H ⊆ (realHalfOpenIntervals : V) ∧ IsFinite H ∧ ⋃ˢ H = I \ J ∧
      ∀ D ∈ H, ∀ E ∈ H, D ≠ E → D ∩ E = ∅ := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_realHalfOpenIntervals.mp hI
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_realHalfOpenIntervals.mp hJ
  by_cases hcd : realLT c d
  · let I := realHalfOpenInterval a b
    let J := realHalfOpenInterval c d
    let L := I ∩ realHalfOpenInterval a c
    let R := I ∩ realHalfOpenInterval d b
    have hIM : I ∈ (realHalfOpenIntervals : V) := mem_realHalfOpenIntervals.mpr ⟨a, ha, b, hb, rfl⟩
    have hLM : L ∈ (realHalfOpenIntervals : V) := realHalfOpenIntervals_inter_mem hIM
      (mem_realHalfOpenIntervals.mpr ⟨a, ha, c, hc, rfl⟩)
    have hRM : R ∈ (realHalfOpenIntervals : V) := realHalfOpenIntervals_inter_mem hIM
      (mem_realHalfOpenIntervals.mpr ⟨d, hd, b, hb, rfl⟩)
    have hDiff : I \ J = L ∪ R := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxI, hxJ⟩ := mem_sdiff_iff.mp hx
        obtain ⟨hxR, hax, hxb⟩ := mem_realHalfOpenInterval.mp hxI
        by_cases hcx : realLE c x
        · have hdx : realLE d x := realLE_of_not_reverse_realLT hd hxR
            (fun hxd ↦ hxJ (mem_realHalfOpenInterval.mpr ⟨hxR, hcx, hxd⟩))
          exact mem_union_iff.mpr (Or.inr (mem_inter_iff.mpr
            ⟨hxI, mem_realHalfOpenInterval.mpr ⟨hxR, hdx, hxb⟩⟩))
        · have hxc := realLT_of_not_reverse_realLE hxR hc hcx
          exact mem_union_iff.mpr (Or.inl (mem_inter_iff.mpr
            ⟨hxI, mem_realHalfOpenInterval.mpr ⟨hxR, hax, hxc⟩⟩))
      · intro hx
        rcases mem_union_iff.mp hx with hx | hx
        · obtain ⟨hxI, hxL⟩ := mem_inter_iff.mp hx
          exact mem_sdiff_iff.mpr ⟨hxI, fun hxJ ↦
            realLT_not_reverse_realLE (mem_realHalfOpenInterval.mp hxL).2.2
              (mem_realHalfOpenInterval.mp hxJ).2.1⟩
        · obtain ⟨hxI, hxR⟩ := mem_inter_iff.mp hx
          exact mem_sdiff_iff.mpr ⟨hxI, fun hxJ ↦
            realLT_not_reverse_realLE (mem_realHalfOpenInterval.mp hxJ).2.2
              (mem_realHalfOpenInterval.mp hxR).2.1⟩
    have hDis : L ∩ R = ∅ := by
      ext x
      exact ⟨fun hx ↦ by
        obtain ⟨hxL, hxR⟩ := mem_inter_iff.mp hx
        have hxc := (mem_realHalfOpenInterval.mp (mem_inter_iff.mp hxL).2).2.2
        have hdx := (mem_realHalfOpenInterval.mp (mem_inter_iff.mp hxR).2).2.1
        exact (realLT_not_reverse_realLE hxc (realLE_trans (realLE_of_realLT hcd) hdx)).elim,
        fun hx ↦ (not_mem_empty hx).elim⟩
    refine ⟨{L, R}, ?_, ?_, ?_, ?_⟩
    · intro D hD
      have hCases : D = L ∨ D = R := by simpa using hD
      exact hCases.elim (fun he ↦ he.symm ▸ hLM) (fun he ↦ he.symm ▸ hRM)
    · have he : ({L, R} : V) = {L} ∪ {R} := by ext x; simp
      rw [he]; exact (IsFinite.singleton L).union (IsFinite.singleton R)
    · have he : ⋃ˢ ({L, R} : V) = L ∪ R := by ext x; simp
      exact he.trans hDiff.symm
    · intro D hD E hE hne
      have hDC : D = L ∨ D = R := by simpa using hD
      have hEC : E = L ∨ E = R := by simpa using hE
      rcases hDC with rfl | rfl <;> rcases hEC with rfl | rfl
      · exact (hne rfl).elim
      · exact hDis
      · rw [inter_comm]; exact hDis
      · exact (hne rfl).elim
  · rw [realHalfOpenInterval_eq_empty_of_not_lt hcd, sdiff_empty]
    refine ⟨{realHalfOpenInterval a b}, ?_, IsFinite.singleton _, by ext x; simp, ?_⟩
    · intro D hD
      have he : D = realHalfOpenInterval a b := by simpa using hD
      rw [he]; exact mem_realHalfOpenIntervals.mpr ⟨a, ha, b, hb, rfl⟩
    · intro D hD E hE hne
      have hD' : D = realHalfOpenInterval a b := by simpa using hD
      have hE' : E = realHalfOpenInterval a b := by simpa using hE
      exact (hne (hD'.trans hE'.symm)).elim

theorem realHalfOpenIntervals_isSemiring :
    IsSemiringOfSubsetsOn (realHalfOpenIntervals : V) (reals : V) := by
  refine ⟨?_, realHalfOpenIntervals_empty_mem, fun _ hI _ hJ ↦
    realHalfOpenIntervals_inter_mem hI hJ, fun _ hI _ hJ ↦
    realHalfOpenIntervals_difference_partition hI hJ⟩
  intro I hI
  obtain ⟨_, _, _, _, rfl⟩ := mem_realHalfOpenIntervals.mp hI
  exact fun _ hx ↦ (mem_realHalfOpenInterval.mp hx).1

/-! ### Rational half-open interval network and finite scalar bounds -/

/-- Bounded half-open intervals with rational endpoints. -/
noncomputable def rationalRealHalfOpenIntervals : V :=
  {U ∈ ℘ (reals : V) ; ∃ p ∈ (rationals : V), ∃ q ∈ (rationals : V),
    U = realHalfOpenInterval (realOfRational p) (realOfRational q)}

@[simp] theorem mem_rationalRealHalfOpenIntervals {U : V} :
    U ∈ (rationalRealHalfOpenIntervals : V) ↔
      ∃ p ∈ (rationals : V), ∃ q ∈ (rationals : V),
        U = realHalfOpenInterval (realOfRational p) (realOfRational q) := by
  simp only [rationalRealHalfOpenIntervals, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun ⟨p, hp, q, hq, h⟩ ↦
    ⟨h ▸ fun _ hx ↦ (mem_realHalfOpenInterval.mp hx).1, p, hp, q, hq, h⟩⟩

instance rationalRealHalfOpenIntervals.definable :
    ℒₛₑₜ-predicate[V] (· = (rationalRealHalfOpenIntervals : V)) := by
  have hd : ℒₛₑₜ-predicate[V] (fun B ↦ ∀ U, U ∈ B ↔
    ∃ p ∈ (rationals : V), ∃ q ∈ (rationals : V),
      U = realHalfOpenInterval (realOfRational p) (realOfRational q)) := by zdef
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, mem_rationalRealHalfOpenIntervals]

theorem realMetricTopology_refines_rationalRealHalfOpenIntervals {U x : V}
    (hU : U ∈ Topology.topology (realMetricTopologicalSpace : V)) (hxU : x ∈ U) :
    ∃ J ∈ (rationalRealHalfOpenIntervals : V), x ∈ J ∧ J ⊆ U := by
  obtain ⟨l, r, hlx, hxr, hClosed⟩ := realMetricTopology_exists_closedInterval hU hxU
  obtain ⟨p, hp, hlp, hpx⟩ := exists_rational_between_reals hlx
  obtain ⟨q, hq, hxq, hqr⟩ := exists_rational_between_reals hxr
  refine ⟨realHalfOpenInterval (realOfRational p) (realOfRational q),
    mem_rationalRealHalfOpenIntervals.mpr ⟨p, hp, q, hq, rfl⟩,
    mem_realHalfOpenInterval.mpr ⟨hpx.2.1, realLE_of_realLT hpx, hxq⟩, fun y hy ↦ ?_⟩
  obtain ⟨hyR, hpy, hyq⟩ := mem_realHalfOpenInterval.mp hy
  exact hClosed y (mem_realClosedInterval.mpr ⟨hyR,
    realLE_trans (realLE_of_realLT hlp) hpy, realLE_of_realLT (realLT_trans hyq hqr)⟩)

theorem rationalRealHalfOpenIntervals_inter_mem {U W : V}
    (hU : U ∈ (rationalRealHalfOpenIntervals : V))
    (hW : W ∈ (rationalRealHalfOpenIntervals : V)) :
    U ∩ W ∈ (rationalRealHalfOpenIntervals : V) := by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_rationalRealHalfOpenIntervals.mp hU
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_rationalRealHalfOpenIntervals.mp hW
  have hpR := realOfRational_mem_reals hp
  have hqR := realOfRational_mem_reals hq
  have hrR := realOfRational_mem_reals hr
  have hsR := realOfRational_mem_reals hs
  have hLower : ∃ t ∈ (rationals : V),
      realOfRational p ∪ realOfRational r = realOfRational t := by
    rcases realLE_total hpR hrR with hpr | hrp
    · exact ⟨r, hr, by
        ext z; simp only [mem_union_iff]; exact ⟨fun hz ↦ hz.elim (hpr.2.2 z) id, Or.inr⟩⟩
    · exact ⟨p, hp, by
        ext z; simp only [mem_union_iff]; exact ⟨fun hz ↦ hz.elim id (hrp.2.2 z), Or.inl⟩⟩
  have hUpper : ∃ t ∈ (rationals : V),
      realOfRational q ∩ realOfRational s = realOfRational t := by
    rcases realLE_total hqR hsR with hqs | hsq
    · exact ⟨q, hq, by
        ext z; simp only [mem_inter_iff]; exact ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, hqs.2.2 z hz⟩⟩⟩
    · exact ⟨s, hs, by
        ext z; simp only [mem_inter_iff]; exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨hsq.2.2 z hz, hz⟩⟩⟩
  obtain ⟨t, ht, hLower⟩ := hLower
  obtain ⟨u, hu, hUpper⟩ := hUpper
  rw [realHalfOpenInterval_inter hpR hqR hrR hsR, hLower, hUpper]
  exact mem_rationalRealHalfOpenIntervals.mpr ⟨t, ht, u, hu, rfl⟩

theorem rationalRealHalfOpenIntervals_isBasisOn :
    IsBasisOn (rationalRealHalfOpenIntervals : V) (reals : V) := by
  refine ⟨sep_subset, fun x hx ↦ ?_,
    fun _ hU _ hW _ hx ↦ ⟨_, rationalRealHalfOpenIntervals_inter_mem hU hW, hx, subset_refl _⟩⟩
  have hRealOpen : (reals : V) ∈ Topology.topology (realMetricTopologicalSpace : V) := by
    simpa only [space_realMetricTopologicalSpace] using
      (realMetricTopologicalSpace_isTopologicalSpace (V := V)).space_mem_topology
  obtain ⟨J, hJ, hxJ, _⟩ := realMetricTopology_refines_rationalRealHalfOpenIntervals hRealOpen hx
  exact ⟨J, hJ, hxJ⟩

theorem rationalRealHalfOpenIntervals_cardLE_omega :
    (rationalRealHalfOpenIntervals : V) ≤# (ω : V) := by
  have hgDef : ℒₛₑₜ-function₁[V] (fun t ↦
      realHalfOpenInterval (realOfRational (kpair.π₁ t)) (realOfRational (kpair.π₂ t))) := by zdef
  have hgMap : ∀ t ∈ (rationals : V) ×ˢ (rationals : V),
      realHalfOpenInterval (realOfRational (kpair.π₁ t)) (realOfRational (kpair.π₂ t)) ∈
        (rationalRealHalfOpenIntervals : V) := by
    intro t ht
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_prod_iff.mp ht
    simp only [kpair.π₁_kpair, kpair.π₂_kpair]
    exact mem_rationalRealHalfOpenIntervals.mpr ⟨p, hp, q, hq, rfl⟩
  let g := graphOfDefinable ((rationals : V) ×ˢ (rationals : V)) rationalRealHalfOpenIntervals
    (fun t ↦ realHalfOpenInterval (realOfRational (kpair.π₁ t)) (realOfRational (kpair.π₂ t))) hgDef
  have hg : g ∈ (rationalRealHalfOpenIntervals : V) ^ ((rationals : V) ×ˢ (rationals : V)) :=
    graphOfDefinable_mem_function hgDef hgMap
  have hRange : range g = (rationalRealHalfOpenIntervals : V) := by
    apply subset_antisymm (range_subset_of_mem_function hg)
    intro J hJ
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_rationalRealHalfOpenIntervals.mp hJ
    have hVal := value_graphOfDefinable hgDef hgMap (kpair_mem_iff.mpr ⟨hp, hq⟩)
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hVal
    exact hVal ▸ value_mem_range hg (kpair_mem_iff.mpr ⟨hp, hq⟩)
  rw [← hRange]
  exact range_cardLE_omega_of_mem_function_of_cardLE_omega hg
    (prod_cardLE_omega_of_cardLE_omega rationals_cardEQ_omega.le rationals_cardEQ_omega.le)

theorem realHalfOpenInterval_subset_of_endpoint_bounds {a b l u : V}
    (hLower : realLE l a) (hUpper : realLE b u) :
    realHalfOpenInterval a b ⊆ realHalfOpenInterval l u := fun _ hx ↦ by
  obtain ⟨hxReal, hax, hxb⟩ := mem_realHalfOpenInterval.mp hx
  exact mem_realHalfOpenInterval.mpr ⟨hxReal,
    realLE_trans hLower hax, realLT_of_realLT_of_realLE hxb hUpper⟩

/-- Finitely many bounded scalar intervals have one bounded scalar interval containing them all. -/
theorem exists_realHalfOpenInterval_bound_of_finite {H : V}
    (hFinite : IsFinite H) (hIntervals : H ⊆ (realHalfOpenIntervals : V)) :
    ∃ l ∈ (reals : V), ∃ u ∈ (reals : V),
      ∀ I ∈ H, I ⊆ realHalfOpenInterval l u := by
  have h := finiteSet_induction (P := fun H : V ↦
    H ⊆ (realHalfOpenIntervals : V) →
      ∃ l ∈ (reals : V), ∃ u ∈ (reals : V),
        ∀ I ∈ H, I ⊆ realHalfOpenInterval l u) (by zdef) (fun _ ↦
      ⟨realZero, realZero_mem_reals, realZero, realZero_mem_reals,
        fun _ hI ↦ (not_mem_empty hI).elim⟩) (by
      intro A H ih hInsert
      obtain ⟨l, hl, u, hu, hOld⟩ := ih (fun I hI ↦ hInsert I (mem_insert.mpr (Or.inr hI)))
      obtain ⟨a, ha, b, hb, hA⟩ :=
        mem_realHalfOpenIntervals.mp (hInsert A (mem_insert.mpr (Or.inl rfl)))
      have hMin := real_inter_mem_reals hl ha
      have hMax := real_union_mem_reals hu hb
      have hOldBound : realHalfOpenInterval l u ⊆ realHalfOpenInterval (l ∩ a) (u ∪ b) :=
        realHalfOpenInterval_subset_of_endpoint_bounds
          ⟨hMin, hl, fun _ hz ↦ (mem_inter_iff.mp hz).1⟩
          ⟨hu, hMax, fun _ hz ↦ mem_union_iff.mpr (Or.inl hz)⟩
      have hNewBound : realHalfOpenInterval a b ⊆ realHalfOpenInterval (l ∩ a) (u ∪ b) :=
        realHalfOpenInterval_subset_of_endpoint_bounds
          ⟨hMin, ha, fun _ hz ↦ (mem_inter_iff.mp hz).2⟩
          ⟨hb, hMax, fun _ hz ↦ mem_union_iff.mpr (Or.inr hz)⟩
      refine ⟨l ∩ a, hMin, u ∪ b, hMax, fun I hI ↦ ?_⟩
      rcases mem_insert.mp hI with rfl | hI
      · simpa only [hA] using hNewBound
      · exact subset_trans (hOld I hI) hOldBound) hFinite
  exact h hIntervals

theorem exists_realHalfOpenInterval_containing_finite_family {H : V}
    (hFinite : IsFinite H) (hIntervals : H ⊆ (realHalfOpenIntervals : V)) :
    ∃ C ∈ (realHalfOpenIntervals : V), ⋃ˢ H ⊆ C := by
  obtain ⟨l, hl, u, hu, hBound⟩ := exists_realHalfOpenInterval_bound_of_finite hFinite hIntervals
  refine ⟨realHalfOpenInterval l u,
    mem_realHalfOpenIntervals.mpr ⟨l, hl, u, hu, rfl⟩, fun x hx ↦ ?_⟩
  obtain ⟨I, hI, hxI⟩ := mem_sUnion_iff.mp hx
  exact hBound I hI x hxI

/-! ### Finite-dimensional half-open, closed, and open real boxes -/

/-- Coordinate tuples indexed by `I`; natural-number `I` gives `ℝⁿ`. -/
noncomputable def realCoordinateSpace (I : V) : V := (reals : V) ^ I

instance realCoordinateSpace.definable : ℒₛₑₜ-function₁[V] realCoordinateSpace := by
  unfold realCoordinateSpace; zdef

/-- Products of bounded half-open intervals `[aᵢ, bᵢ)`. -/
noncomputable def realHalfOpenBox (I a b : V) : V :=
  {x ∈ realCoordinateSpace I ; ∀ i ∈ I, x ‘ i ∈ realHalfOpenInterval (a ‘ i) (b ‘ i)}

@[simp] theorem mem_realHalfOpenBox {I a b x : V} :
    x ∈ realHalfOpenBox I a b ↔ x ∈ realCoordinateSpace I ∧
      ∀ i ∈ I, x ‘ i ∈ realHalfOpenInterval (a ‘ i) (b ‘ i) := mem_sep_iff

instance realHalfOpenBox.definable : ℒₛₑₜ-function₃[V] realHalfOpenBox := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K I a b ↦ ∀ x,
    x ∈ K ↔ x ∈ realCoordinateSpace I ∧
      ∀ i ∈ I, x ‘ i ∈ realHalfOpenInterval (a ‘ i) (b ‘ i)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = realHalfOpenBox (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_realHalfOpenBox]

theorem realHalfOpenBox_subset_space (I a b : V) :
    realHalfOpenBox I a b ⊆ realCoordinateSpace I :=
  fun _ hx ↦ (mem_realHalfOpenBox.mp hx).1

theorem realHalfOpenBox_nonempty_iff {I a b : V}
    (ha : a ∈ realCoordinateSpace I) :
    IsNonempty (realHalfOpenBox I a b) ↔ ∀ i ∈ I, realLT (a ‘ i) (b ‘ i) :=
  ⟨fun ⟨_, hx⟩ i hi ↦ realLT_of_realLE_of_realLT
      (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 i hi)).2.1
      (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 i hi)).2.2,
   fun h ↦ ⟨a, mem_realHalfOpenBox.mpr ⟨ha, fun i hi ↦
      mem_realHalfOpenInterval.mpr ⟨(h i hi).1, realLE_refl (h i hi).1, h i hi⟩⟩⟩⟩

theorem realHalfOpenBox_eq_empty_of_bad_coordinate {I a b i : V}
    (hi : i ∈ I) (hBad : ¬ realLT (a ‘ i) (b ‘ i)) :
    realHalfOpenBox I a b = ∅ := by
  ext x
  exact ⟨fun hx ↦ (hBad (realLT_of_realLE_of_realLT
      (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 i hi)).2.1
      (mem_realHalfOpenInterval.mp ((mem_realHalfOpenBox.mp hx).2 i hi)).2.2)).elim,
    fun hx ↦ (not_mem_empty hx).elim⟩

theorem realHalfOpenBox_empty_dimension (a b : V) :
    realHalfOpenBox ∅ a b = realCoordinateSpace (∅ : V) := by
  ext x
  simp only [mem_realHalfOpenBox]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hi ↦ (not_mem_empty hi).elim⟩⟩

/-- Bounded half-open boxes in `ℝ^I`, explicitly adjoining `∅`. -/
noncomputable def realHalfOpenBoxes (I : V) : V :=
  {K ∈ ℘ (realCoordinateSpace I) ; K = ∅ ∨
    ∃ a ∈ realCoordinateSpace I, ∃ b ∈ realCoordinateSpace I, K = realHalfOpenBox I a b}

@[simp] theorem mem_realHalfOpenBoxes {I K : V} :
    K ∈ realHalfOpenBoxes I ↔ K = ∅ ∨
      ∃ a ∈ realCoordinateSpace I, ∃ b ∈ realCoordinateSpace I, K = realHalfOpenBox I a b := by
  simp only [realHalfOpenBoxes, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun he ↦ he ▸ empty_subset _)
    (fun ⟨_, _, _, _, he⟩ ↦ he ▸ realHalfOpenBox_subset_space _ _ _), h⟩⟩

theorem realHalfOpenBoxes_empty_mem (I : V) : (∅ : V) ∈ realHalfOpenBoxes I :=
  mem_realHalfOpenBoxes.mpr (Or.inl rfl)

theorem exists_realBox_of_coordinateIntervalFamily {I K : V}
    (hI : IsFinite I) (hK : K ∈ (realHalfOpenIntervals : V) ^ I) :
    ∃ a ∈ realCoordinateSpace I, ∃ b ∈ realCoordinateSpace I,
      coordinateSubsetProduct (reals : V) I K = realHalfOpenBox I a b := by
  let P := fun i p : V ↦ K ‘ i = realHalfOpenInterval (kpair.π₁ p) (kpair.π₂ p)
  have hP : ℒₛₑₜ-relation[V] P := by dsimp [P]; zdef
  obtain ⟨f, hf, hValues⟩ := exists_function_on_finite_of_definableRelation
    hI (Y := (reals : V) ×ˢ (reals : V)) hP (by
      intro i hi
      obtain ⟨a, ha, b, hb, hEq⟩ := mem_realHalfOpenIntervals.mp
        (range_subset_of_mem_function hK _ (value_mem_range hK hi))
      exact ⟨⟨a, b⟩ₖ, kpair_mem_iff.mpr ⟨ha, hb⟩,
        by simpa only [P, kpair.π₁_kpair, kpair.π₂_kpair] using hEq⟩)
  have hFirst : ∀ i ∈ I, kpair.π₁ (f ‘ i) ∈ (reals : V) := by
    intro i hi
    obtain ⟨a, ha, _, _, hEq⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hi))
    simpa only [hEq, kpair.π₁_kpair] using ha
  have hSecond : ∀ i ∈ I, kpair.π₂ (f ‘ i) ∈ (reals : V) := by
    intro i hi
    obtain ⟨_, _, b, hb, hEq⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hi))
    simpa only [hEq, kpair.π₂_kpair] using hb
  have haDef : ℒₛₑₜ-function₁[V] (fun i ↦ kpair.π₁ (f ‘ i)) := by zdef
  have hbDef : ℒₛₑₜ-function₁[V] (fun i ↦ kpair.π₂ (f ‘ i)) := by zdef
  let a := graphOfDefinable I reals (fun i ↦ kpair.π₁ (f ‘ i)) haDef
  let b := graphOfDefinable I reals (fun i ↦ kpair.π₂ (f ‘ i)) hbDef
  have ha : a ∈ realCoordinateSpace I := graphOfDefinable_mem_function haDef hFirst
  have hb : b ∈ realCoordinateSpace I := graphOfDefinable_mem_function hbDef hSecond
  have hIntervals : ∀ i ∈ I, K ‘ i = realHalfOpenInterval (a ‘ i) (b ‘ i) := fun i hi ↦ by
    rw [value_graphOfDefinable haDef hFirst hi, value_graphOfDefinable hbDef hSecond hi]
    exact hValues i hi
  refine ⟨a, ha, b, hb, ?_⟩
  ext x
  exact ⟨fun hx ↦ mem_realHalfOpenBox.mpr ⟨(mem_coordinateSubsetProduct.mp hx).1,
      fun i hi ↦ hIntervals i hi ▸ (mem_coordinateSubsetProduct.mp hx).2 i hi⟩,
    fun hx ↦ mem_coordinateSubsetProduct.mpr ⟨(mem_realHalfOpenBox.mp hx).1,
      fun i hi ↦ (hIntervals i hi).symm ▸ (mem_realHalfOpenBox.mp hx).2 i hi⟩⟩

theorem coordinateProductBasis_subset_realHalfOpenBoxes {I B : V}
    (hI : IsFinite I) (hB : B ⊆ (realHalfOpenIntervals : V)) :
    coordinateProductBasis (reals : V) I B ⊆ realHalfOpenBoxes I := by
  intro U hU
  obtain ⟨K, hK, rfl⟩ := mem_coordinateProductBasis.mp hU
  obtain ⟨a, ha, b, hb, hEq⟩ :=
    exists_realBox_of_coordinateIntervalFamily hI (mem_function_of_mem_function_of_subset hK hB)
  exact mem_realHalfOpenBoxes.mpr (Or.inr ⟨a, ha, b, hb, hEq⟩)

theorem exists_realHalfOpenBox_intersection {I a b c d : V}
    (ha : a ∈ realCoordinateSpace I) (hb : b ∈ realCoordinateSpace I)
    (hc : c ∈ realCoordinateSpace I) (hd : d ∈ realCoordinateSpace I) :
    ∃ l ∈ realCoordinateSpace I, ∃ u ∈ realCoordinateSpace I,
      (∀ i ∈ I, l ‘ i = (a ‘ i) ∪ (c ‘ i)) ∧
      (∀ i ∈ I, u ‘ i = (b ‘ i) ∩ (d ‘ i)) ∧
      realHalfOpenBox I a b ∩ realHalfOpenBox I c d = realHalfOpenBox I l u := by
  have hR {f i : V} (hf : f ∈ realCoordinateSpace I) (hi : i ∈ I) : f ‘ i ∈ (reals : V) :=
    range_subset_of_mem_function hf _ (value_mem_range hf hi)
  have hlDef : ℒₛₑₜ-function₁[V] (fun i ↦ (a ‘ i) ∪ (c ‘ i)) := by zdef
  have huDef : ℒₛₑₜ-function₁[V] (fun i ↦ (b ‘ i) ∩ (d ‘ i)) := by zdef
  have hlMap : ∀ i ∈ I, (a ‘ i) ∪ (c ‘ i) ∈ (reals : V) :=
    fun _ hi ↦ real_union_mem_reals (hR ha hi) (hR hc hi)
  have huMap : ∀ i ∈ I, (b ‘ i) ∩ (d ‘ i) ∈ (reals : V) :=
    fun _ hi ↦ real_inter_mem_reals (hR hb hi) (hR hd hi)
  let l := graphOfDefinable I reals (fun i ↦ (a ‘ i) ∪ (c ‘ i)) hlDef
  let u := graphOfDefinable I reals (fun i ↦ (b ‘ i) ∩ (d ‘ i)) huDef
  have hl : l ∈ realCoordinateSpace I := graphOfDefinable_mem_function hlDef hlMap
  have hu : u ∈ realCoordinateSpace I := graphOfDefinable_mem_function huDef huMap
  have hlv i hi : l ‘ i = (a ‘ i) ∪ (c ‘ i) := value_graphOfDefinable hlDef hlMap hi
  have huv i hi : u ‘ i = (b ‘ i) ∩ (d ‘ i) := value_graphOfDefinable huDef huMap hi
  refine ⟨l, hl, u, hu, hlv, huv, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hx1, hx2⟩ := mem_inter_iff.mp hx
    obtain ⟨hxR, hxAB⟩ := mem_realHalfOpenBox.mp hx1
    have hxCD := (mem_realHalfOpenBox.mp hx2).2
    refine mem_realHalfOpenBox.mpr ⟨hxR, fun i hi ↦ ?_⟩
    rw [hlv i hi, huv i hi, ← realHalfOpenInterval_inter
      (hR ha hi) (hR hb hi) (hR hc hi) (hR hd hi)]
    exact mem_inter_iff.mpr ⟨hxAB i hi, hxCD i hi⟩
  · intro hx
    obtain ⟨hxR, hxLU⟩ := mem_realHalfOpenBox.mp hx
    have hBoth (i : V) (hi : i ∈ I) : x ‘ i ∈ realHalfOpenInterval (a ‘ i) (b ‘ i) ∧
        x ‘ i ∈ realHalfOpenInterval (c ‘ i) (d ‘ i) := by
      have h := hxLU i hi
      rw [hlv i hi, huv i hi, ← realHalfOpenInterval_inter
        (hR ha hi) (hR hb hi) (hR hc hi) (hR hd hi)] at h
      exact mem_inter_iff.mp h
    exact mem_inter_iff.mpr ⟨mem_realHalfOpenBox.mpr ⟨hxR, fun i hi ↦ (hBoth i hi).1⟩,
      mem_realHalfOpenBox.mpr ⟨hxR, fun i hi ↦ (hBoth i hi).2⟩⟩

theorem realHalfOpenBoxes_inter_mem {I K L : V}
    (hK : K ∈ realHalfOpenBoxes I) (hL : L ∈ realHalfOpenBoxes I) :
    K ∩ L ∈ realHalfOpenBoxes I := by
  rcases mem_realHalfOpenBoxes.mp hK with rfl | ⟨a, ha, b, hb, rfl⟩
  · simpa only [empty_inter] using realHalfOpenBoxes_empty_mem I
  rcases mem_realHalfOpenBoxes.mp hL with rfl | ⟨c, hc, d, hd, rfl⟩
  · simpa only [inter_empty] using realHalfOpenBoxes_empty_mem I
  obtain ⟨l, hl, u, hu, _, _, hEq⟩ := exists_realHalfOpenBox_intersection ha hb hc hd
  exact mem_realHalfOpenBoxes.mpr (Or.inr ⟨l, hl, u, hu, hEq⟩)

/-- A bounded open interval of internal Dedekind real numbers. -/
noncomputable def realOpenInterval (a b : V) : V :=
  {x ∈ (reals : V) ; realLT a x ∧ realLT x b}

@[simp] theorem mem_realOpenInterval {a b x : V} :
    x ∈ realOpenInterval a b ↔ x ∈ (reals : V) ∧ realLT a x ∧ realLT x b := mem_sep_iff

instance realOpenInterval.definable : ℒₛₑₜ-function₂[V] realOpenInterval := by
  have hd : ℒₛₑₜ-relation₃[V] (fun I a b ↦ ∀ x,
    x ∈ I ↔ x ∈ (reals : V) ∧ realLT a x ∧ realLT x b) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = realOpenInterval (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_realOpenInterval]

theorem realOpenInterval_subset_reals (a b : V) : realOpenInterval a b ⊆ (reals : V) :=
  fun _ hx ↦ (mem_realOpenInterval.mp hx).1

theorem realOpenInterval_mem_topology (a b : V) :
    realOpenInterval a b ∈ Topology.topology (realMetricTopologicalSpace : V) := by
  have hEq : Topology.topology (realMetricTopologicalSpace : V) =
      basisTopology (metricBasis (realDistance : V) (reals : V)) (reals : V) := by
    simp [realMetricTopologicalSpace, realMetricSpace, Metric.topologicalSpace,
      topology_metricTopologicalSpace, metricTopology]
  rw [hEq]
  refine mem_basisTopology_iff.mpr ⟨realOpenInterval_subset_reals a b, fun x hxI ↦ ?_⟩
  obtain ⟨hx, hax, hxb⟩ := mem_realOpenInterval.mp hxI
  have ha : a ∈ (reals : V) := hax.1
  have hb : b ∈ (reals : V) := hxb.2.1
  let δ := realMin (realAdd x (realNeg a)) (realAdd b (realNeg x))
  have hLowerPos : realLT realZero (realAdd x (realNeg a)) :=
    (realLT_iff_realZero_LT_add_neg ha hx).mp hax
  have hUpperPos : realLT realZero (realAdd b (realNeg x)) :=
    (realLT_iff_realZero_LT_add_neg hx hb).mp hxb
  have hδ : realLT realZero δ := realMin_pos hLowerPos hUpperPos
  have hδR : δ ∈ (reals : V) := hδ.2.1
  have hδLower : realLE δ (realAdd x (realNeg a)) :=
    realMin_le_left hLowerPos.2.1 hUpperPos.2.1
  have hδUpper : realLE δ (realAdd b (realNeg x)) :=
    realMin_le_right hLowerPos.2.1 hUpperPos.2.1
  have hLowerMargin : realLE (realAdd a δ) x := by
    simpa only [realAdd_comm hδR ha, realAdd_neg_add_right hx ha] using
      realLE_add_right hδLower ha
  have hUpperMargin : realLE (realAdd x δ) b := by
    simpa only [realAdd_comm hδR hx, realAdd_neg_add_right hb hx] using
      realLE_add_right hδUpper hx
  have hMetric : IsMetricOn (realDistance : V) (reals : V) := realDistance_isMetricOn
  refine ⟨metricBall (realDistance : V) (reals : V) x δ,
    IsMetricOn.metricBall_mem_basis hx hδ, hMetric.mem_metricBall_self hx hδ, fun y hyBall ↦ ?_⟩
  obtain ⟨hy, hDist⟩ := mem_metricBall_iff.mp hyBall
  have hAbs : realLT (realAbs (realAdd x (realNeg y))) δ := by
    simpa only [realDistance_value hx hy] using hDist
  have hAbsRev : realLT (realAbs (realAdd y (realNeg x))) δ := by
    have hDistRev : realLT ((realDistance : V) ‘ ⟨y, x⟩ₖ) δ := by
      simpa only [hMetric.2.2.1 y hy x hx] using hDist
    simpa only [realDistance_value hy hx] using hDistRev
  have hxy : realLT x (realAdd y δ) := realLT_of_realAbs_add_neg_lt_right hx hy hδR hAbs
  have hyx : realLT y (realAdd x δ) := realLT_of_realAbs_add_neg_lt_right hy hx hδR hAbsRev
  have hShift : realLT (realAdd a δ) (realAdd y δ) :=
    realLT_of_realLE_of_realLT hLowerMargin hxy
  have hay : realLT a y := by
    simpa only [realAdd_add_right_neg ha hδR, realAdd_add_right_neg hy hδR] using
      realLT_add_right hShift (realNeg_mem_reals hδR)
  exact mem_realOpenInterval.mpr ⟨hy, hay, realLT_of_realLT_of_realLE hyx hUpperMargin⟩

theorem realOpenInterval_subset_realHalfOpenInterval (a b : V) :
    realOpenInterval a b ⊆ realHalfOpenInterval a b := fun _ hx ↦ by
  obtain ⟨hxR, hax, hxb⟩ := mem_realOpenInterval.mp hx
  exact mem_realHalfOpenInterval.mpr ⟨hxR, realLE_of_realLT hax, hxb⟩

theorem realHalfOpenInterval_subset_realOpenInterval {a b l u : V}
    (hla : realLT l a) (hbu : realLE b u) :
    realHalfOpenInterval a b ⊆ realOpenInterval l u := fun _ hx ↦ by
  obtain ⟨hxR, hax, hxb⟩ := mem_realHalfOpenInterval.mp hx
  exact mem_realOpenInterval.mpr
    ⟨hxR, realLT_of_realLT_of_realLE hla hax, realLT_of_realLT_of_realLE hxb hbu⟩

theorem realHalfOpenInterval_subset_pos_expansion {a b ε : V}
    (ha : a ∈ (reals : V)) (hb : b ∈ (reals : V)) (hε : realLT realZero ε) :
    realHalfOpenInterval a b ⊆
      realOpenInterval (realAdd a (realNeg ε)) (realAdd b ε) := by
  have hεR : ε ∈ (reals : V) := hε.2.1
  have hNeg : realNeg ε ∈ (reals : V) := realNeg_mem_reals hεR
  have hNegLt : realLT (realNeg ε) realZero := by
    simpa only [realAdd_zero_left hNeg, realAdd_right_neg hεR] using realLT_add_right hε hNeg
  have hLower : realLT (realAdd a (realNeg ε)) a := by
    simpa only [realAdd_zero_right ha] using realLT_add_left ha hNegLt
  have hUpper : realLE b (realAdd b ε) := realLE_of_realLT (by
    simpa only [realAdd_zero_right hb] using realLT_add_left hb hε)
  exact realHalfOpenInterval_subset_realOpenInterval hLower hUpper

/-- A function-coded product of bounded closed real intervals. -/
noncomputable def realClosedBox (I a b : V) : V :=
  {x ∈ realCoordinateSpace I ; ∀ i ∈ I, x ‘ i ∈ realClosedInterval (a ‘ i) (b ‘ i)}

@[simp] theorem mem_realClosedBox {I a b x : V} :
    x ∈ realClosedBox I a b ↔ x ∈ realCoordinateSpace I ∧
      ∀ i ∈ I, x ‘ i ∈ realClosedInterval (a ‘ i) (b ‘ i) := mem_sep_iff

instance realClosedBox.definable : ℒₛₑₜ-function₃[V] realClosedBox := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K I a b ↦ ∀ x,
    x ∈ K ↔ x ∈ realCoordinateSpace I ∧
      ∀ i ∈ I, x ‘ i ∈ realClosedInterval (a ‘ i) (b ‘ i)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = realClosedBox (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_realClosedBox]

theorem realClosedBox_subset_space (I a b : V) :
    realClosedBox I a b ⊆ realCoordinateSpace I :=
  fun _ hx ↦ (mem_realClosedBox.mp hx).1

theorem realClosedBox_nonempty_iff {I a b : V} (ha : a ∈ realCoordinateSpace I) :
    IsNonempty (realClosedBox I a b) ↔ ∀ i ∈ I, realLE (a ‘ i) (b ‘ i) :=
  ⟨fun ⟨_, hx⟩ i hi ↦ realLE_trans
      (mem_realClosedInterval.mp ((mem_realClosedBox.mp hx).2 i hi)).2.1
      (mem_realClosedInterval.mp ((mem_realClosedBox.mp hx).2 i hi)).2.2,
   fun h ↦ ⟨a, mem_realClosedBox.mpr ⟨ha, fun i hi ↦
      mem_realClosedInterval.mpr ⟨(h i hi).1, realLE_refl (h i hi).1, h i hi⟩⟩⟩⟩

theorem realClosedBox_eq_empty_of_bad_coordinate {I a b i : V}
    (hi : i ∈ I) (hBad : ¬ realLE (a ‘ i) (b ‘ i)) : realClosedBox I a b = ∅ := by
  ext x
  exact ⟨fun hx ↦ (hBad (realLE_trans
      (mem_realClosedInterval.mp ((mem_realClosedBox.mp hx).2 i hi)).2.1
      (mem_realClosedInterval.mp ((mem_realClosedBox.mp hx).2 i hi)).2.2)).elim,
    fun hx ↦ (not_mem_empty hx).elim⟩

theorem realClosedBox_empty_dimension (a b : V) :
    realClosedBox ∅ a b = realCoordinateSpace (∅ : V) := by
  ext x
  simp only [mem_realClosedBox]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hi ↦ (not_mem_empty hi).elim⟩⟩

theorem realHalfOpenBox_subset_realClosedBox (I a b : V) :
    realHalfOpenBox I a b ⊆ realClosedBox I a b := fun _ hx ↦ by
  obtain ⟨hxSpace, hValues⟩ := mem_realHalfOpenBox.mp hx
  refine mem_realClosedBox.mpr ⟨hxSpace, fun i hi ↦ ?_⟩
  obtain ⟨hxi, hLower, hUpper⟩ := mem_realHalfOpenInterval.mp (hValues i hi)
  exact mem_realClosedInterval.mpr ⟨hxi, hLower, realLE_of_realLT hUpper⟩

theorem realClosedBox_subset_realHalfOpenBox {I a b c d : V}
    (hLower : ∀ i ∈ I, realLE (c ‘ i) (a ‘ i))
    (hUpper : ∀ i ∈ I, realLT (b ‘ i) (d ‘ i)) :
    realClosedBox I a b ⊆ realHalfOpenBox I c d := fun _ hx ↦ by
  obtain ⟨hxSpace, hValues⟩ := mem_realClosedBox.mp hx
  refine mem_realHalfOpenBox.mpr ⟨hxSpace, fun i hi ↦ ?_⟩
  obtain ⟨hxi, hax, hxb⟩ := mem_realClosedInterval.mp (hValues i hi)
  exact mem_realHalfOpenInterval.mpr
    ⟨hxi, realLE_trans (hLower i hi) hax, realLT_of_realLE_of_realLT hxb (hUpper i hi)⟩

/-- Bounded closed real boxes are compact in the native finite Cartesian power topology. -/
theorem realClosedBox_isCompactSubset {n a b : V} (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (hb : b ∈ realCoordinateSpace n) :
    IsCompactSubset (topologicalPower (realMetricTopologicalSpace : V) n)
      (realClosedBox n a b) := by
  have hKDef : ℒₛₑₜ-function₁[V] (fun i ↦ realClosedInterval (a ‘ i) (b ‘ i)) := by zdef
  have hKMap : ∀ i ∈ n, realClosedInterval (a ‘ i) (b ‘ i) ∈ ℘ (reals : V) :=
    fun _ _ ↦ mem_power_iff.mpr (realClosedInterval_subset_reals _ _)
  let K := graphOfDefinable n (℘ (reals : V)) (fun i ↦ realClosedInterval (a ‘ i) (b ‘ i)) hKDef
  have hK : K ∈ (℘ (reals : V)) ^ n := graphOfDefinable_mem_function hKDef hKMap
  have hValue (i : V) (hi : i ∈ n) : K ‘ i = realClosedInterval (a ‘ i) (b ‘ i) :=
    value_graphOfDefinable hKDef hKMap hi
  have hKPower : K ∈ (℘ (Topology.space (realMetricTopologicalSpace : V))) ^ n := by
    simpa only [space_realMetricTopologicalSpace] using hK
  have hEach : ∀ i ∈ n, IsCompactSubset (realMetricTopologicalSpace : V) (K ‘ i) := by
    intro i hi
    rw [hValue i hi]
    exact realClosedInterval_isCompactSubset
      (range_subset_of_mem_function ha _ (value_mem_range ha hi))
      (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  have hCompact := coordinateSubsetProduct_isCompactSubset
    realMetricTopologicalSpace_isTopologicalSpace hn hKPower hEach
  have he : coordinateSubsetProduct (Topology.space (realMetricTopologicalSpace : V)) n K =
      realClosedBox n a b := by
    ext x
    simp only [mem_coordinateSubsetProduct, mem_realClosedBox,
      space_realMetricTopologicalSpace, realCoordinateSpace]
    exact ⟨fun ⟨hx, hV⟩ ↦ ⟨hx, fun i hi ↦ by simpa only [hValue i hi] using hV i hi⟩,
      fun ⟨hx, hV⟩ ↦ ⟨hx, fun i hi ↦ by simpa only [hValue i hi] using hV i hi⟩⟩
  simpa only [he] using hCompact

/-- Finite products of coordinatewise open subsets are open in the native Cartesian-power
topology. -/
theorem coordinateSubsetProduct_mem_topology_of_finite {T I K : V}
    (hT : IsTopologicalSpace T) (hI : IsFinite I)
    (hEach : ∀ i ∈ I, K ‘ i ∈ Topology.topology T) :
    coordinateSubsetProduct (Topology.space T) I K ∈
      Topology.topology (topologicalPower T I) := by
  let F := constantTopologicalFamily T I
  let X := productSpace F I
  have hF : IsTopologicalFamilyOn F I := constantTopologicalFamily_isTopologicalFamily hT
  have hXEq : X = (Topology.space T) ^ I := by
    simpa only [topologicalPower, space_productTopologicalSpace, F, X] using
      space_topologicalPower (I := I) hT
  have hTop : IsTopologicalSpace (topologicalPower T I) := topologicalPower_isTopologicalSpace T I
  have hgDef : ℒₛₑₜ-function₁[V] (fun i ↦ productCylinder F I i (K ‘ i)) :=
    Language.DefinableFunction₄.comp (F := productCylinder)
      (.const F) (.const I) (.projection 0)
      (Language.DefinableFunction₂.comp (F := value) (.const K) (.projection 0))
  have hgMap : ∀ i ∈ I, productCylinder F I i (K ‘ i) ∈ ℘ X :=
    fun _ _ ↦ mem_power_iff.mpr (fun _ hx ↦ (mem_productCylinder_iff.mp hx).1)
  let g := graphOfDefinable I (℘ X) (fun i ↦ productCylinder F I i (K ‘ i)) hgDef
  have hg : g ∈ (℘ X) ^ I := graphOfDefinable_mem_function hgDef hgMap
  have hgv i hi : g ‘ i = productCylinder F I i (K ‘ i) := value_graphOfDefinable hgDef hgMap hi
  have hCylinder (i : V) (hi : i ∈ I) :
      productCylinder F I i (K ‘ i) ∈ Topology.topology (topologicalPower T I) := by
    have hCSub : productCylinder F I i (K ‘ i) ∈ productSubbasis F I := by
      apply hF.productCylinder_mem_subbasis hi
      simpa only [F, constantTopologicalFamily_value hi, Topology.topology_mk] using hEach i hi
    have hCOpen := (productSubbasis_isSubbasis_unconditional F I).mem_subbasisTopology hCSub
    simpa only [topologicalPower, topology_productTopologicalSpace, productTopology, F, X]
      using hCOpen
  let H := insert X (g “ I)
  have hHFinite : IsFinite H := by
    have he : H = {X} ∪ (g “ I) := by
      ext U; simp only [H, mem_insert, mem_union_iff, mem_singleton_iff]
    rw [he]
    exact (IsFinite.singleton X).union (hI.image_of_mem_function hg (subset_refl I))
  have hHNonempty : IsNonempty H := ⟨X, mem_insert.mpr (Or.inl rfl)⟩
  have hHOpen : H ⊆ Topology.topology (topologicalPower T I) := by
    intro U hU
    rcases mem_insert.mp hU with rfl | hUG
    · simpa only [topologicalPower, space_productTopologicalSpace, F, X] using
        hTop.space_mem_topology
    · obtain ⟨i, hi, hiU⟩ := mem_image_iff.mp hUG
      rw [← value_eq_of_kpair_mem hg hiU, hgv i hi]
      exact hCylinder i hi
  have he : coordinateSubsetProduct (Topology.space T) I K = ⋂ˢ H := by
    have : IsNonempty H := hHNonempty
    ext x
    constructor
    · intro hx
      obtain ⟨hxFun, hValues⟩ := mem_coordinateSubsetProduct.mp hx
      have hxX : x ∈ X := hXEq.symm ▸ hxFun
      apply mem_sInter_iff_of_nonempty.mpr
      intro U hU
      rcases mem_insert.mp hU with rfl | hUG
      · exact hxX
      · obtain ⟨i, hi, hiU⟩ := mem_image_iff.mp hUG
        rw [← value_eq_of_kpair_mem hg hiU, hgv i hi]
        exact mem_productCylinder_iff.mpr ⟨hxX, hValues i hi⟩
    · intro hx
      have hxX : x ∈ X := mem_sInter_iff_of_nonempty.mp hx X (mem_insert.mpr (Or.inl rfl))
      refine mem_coordinateSubsetProduct.mpr ⟨hXEq ▸ hxX, fun i hi ↦ ?_⟩
      have hCH : productCylinder F I i (K ‘ i) ∈ H := mem_insert.mpr (Or.inr
        (hgv i hi ▸ mem_image_iff.mpr ⟨i, hi,
          (value_eq_of_kpair_mem hg (exists_of_mem_function hg i hi).choose_spec.2).symm ▸
            (exists_of_mem_function hg i hi).choose_spec.2⟩))
      exact (mem_productCylinder_iff.mp (mem_sInter_iff_of_nonempty.mp hx _ hCH)).2
  rw [he]
  exact hTop.isTopologyOn.sInter_mem_of_finite_nonempty hHOpen hHFinite hHNonempty

/-- A function-coded Cartesian product of bounded open real intervals. -/
noncomputable def realOpenBox (I a b : V) : V :=
  {x ∈ realCoordinateSpace I ; ∀ i ∈ I, x ‘ i ∈ realOpenInterval (a ‘ i) (b ‘ i)}

@[simp] theorem mem_realOpenBox {I a b x : V} :
    x ∈ realOpenBox I a b ↔ x ∈ realCoordinateSpace I ∧
      ∀ i ∈ I, x ‘ i ∈ realOpenInterval (a ‘ i) (b ‘ i) := mem_sep_iff

instance realOpenBox.definable : ℒₛₑₜ-function₃[V] realOpenBox := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K I a b ↦ ∀ x,
    x ∈ K ↔ x ∈ realCoordinateSpace I ∧
      ∀ i ∈ I, x ‘ i ∈ realOpenInterval (a ‘ i) (b ‘ i)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = realOpenBox (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_realOpenBox]

theorem realOpenBox_subset_space (I a b : V) : realOpenBox I a b ⊆ realCoordinateSpace I :=
  fun _ hx ↦ (mem_realOpenBox.mp hx).1

theorem realOpenBox_empty_dimension (a b : V) :
    realOpenBox ∅ a b = realCoordinateSpace (∅ : V) := by
  ext x
  simp only [mem_realOpenBox]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hi ↦ (not_mem_empty hi).elim⟩⟩

theorem realOpenBox_mem_topology_of_finite {I a b : V} (hI : IsFinite I) :
    realOpenBox I a b ∈
      Topology.topology (topologicalPower (realMetricTopologicalSpace : V) I) := by
  have hKDef : ℒₛₑₜ-function₁[V] (fun i ↦ realOpenInterval (a ‘ i) (b ‘ i)) := by zdef
  have hKMap : ∀ i ∈ I, realOpenInterval (a ‘ i) (b ‘ i) ∈ ℘ (reals : V) :=
    fun _ _ ↦ mem_power_iff.mpr (realOpenInterval_subset_reals _ _)
  let K := graphOfDefinable I (℘ (reals : V)) (fun i ↦ realOpenInterval (a ‘ i) (b ‘ i)) hKDef
  have hValue (i : V) (hi : i ∈ I) : K ‘ i = realOpenInterval (a ‘ i) (b ‘ i) :=
    value_graphOfDefinable hKDef hKMap hi
  have hEach : ∀ i ∈ I, K ‘ i ∈ Topology.topology (realMetricTopologicalSpace : V) := fun i hi ↦ by
    rw [hValue i hi]; exact realOpenInterval_mem_topology _ _
  have hOpen := coordinateSubsetProduct_mem_topology_of_finite
    realMetricTopologicalSpace_isTopologicalSpace hI hEach
  have he : coordinateSubsetProduct (Topology.space (realMetricTopologicalSpace : V)) I K =
      realOpenBox I a b := by
    ext x
    simp only [mem_coordinateSubsetProduct, mem_realOpenBox,
      space_realMetricTopologicalSpace, realCoordinateSpace]
    exact ⟨fun ⟨hx, hV⟩ ↦ ⟨hx, fun i hi ↦ by simpa only [hValue i hi] using hV i hi⟩,
      fun ⟨hx, hV⟩ ↦ ⟨hx, fun i hi ↦ by simpa only [hValue i hi] using hV i hi⟩⟩
  simpa only [he] using hOpen

theorem realOpenBox_mem_topology {n a b : V} (hn : n ∈ (ω : V)) :
    realOpenBox n a b ∈ Topology.topology (topologicalPower (realMetricTopologicalSpace : V) n) :=
  realOpenBox_mem_topology_of_finite (IsFinite.of_mem_ω hn)

theorem realOpenBox_subset_realHalfOpenBox (I a b : V) :
    realOpenBox I a b ⊆ realHalfOpenBox I a b := fun _ hx ↦ by
  obtain ⟨hxSpace, hValues⟩ := mem_realOpenBox.mp hx
  exact mem_realHalfOpenBox.mpr ⟨hxSpace,
    fun i hi ↦ realOpenInterval_subset_realHalfOpenInterval _ _ _ (hValues i hi)⟩

theorem realHalfOpenBox_subset_realOpenBox {I a b l u : V}
    (hLower : ∀ i ∈ I, realLT (l ‘ i) (a ‘ i))
    (hUpper : ∀ i ∈ I, realLE (b ‘ i) (u ‘ i)) :
    realHalfOpenBox I a b ⊆ realOpenBox I l u := fun _ hx ↦ by
  obtain ⟨hxSpace, hValues⟩ := mem_realHalfOpenBox.mp hx
  exact mem_realOpenBox.mpr ⟨hxSpace,
    fun i hi ↦ realHalfOpenInterval_subset_realOpenInterval (hLower i hi) (hUpper i hi) _
      (hValues i hi)⟩

/-! ### Canonical scalar-to-`ℝ¹` embedding -/

/-- A scalar real as a native one-coordinate tuple. -/
noncomputable def realLinePoint (x : V) : V := functionAppend ∅ (0 : V) x

instance realLinePoint.definable : ℒₛₑₜ-function₁[V] realLinePoint := by
  unfold realLinePoint; zdef

theorem realEmptyTuple_mem : (∅ : V) ∈ realCoordinateSpace (0 : V) :=
  mem_function.intro (empty_subset _) fun _ hx ↦ (not_mem_empty hx).elim

theorem realLinePoint_mem {x : V} (hx : x ∈ (reals : V)) :
    realLinePoint x ∈ realCoordinateSpace (1 : V) := by
  have h1 : (1 : V) = succ (0 : V) := by ext z; simp [one_def, zero_def, mem_succ_iff]
  rw [realCoordinateSpace, h1]
  exact functionAppend_mem_function realEmptyTuple_mem hx

theorem realLinePoint_value {x : V} (hx : x ∈ (reals : V)) :
    (realLinePoint x) ‘ (0 : V) = x :=
  functionAppend_value_last realEmptyTuple_mem hx

theorem realLinePoint_representation {p : V} (hp : p ∈ realCoordinateSpace (1 : V)) :
    p = realLinePoint (p ‘ (0 : V)) := by
  have hx : p ‘ (0 : V) ∈ (reals : V) :=
    range_subset_of_mem_function hp _ (value_mem_range hp zero_mem_one)
  apply function_ext hp (realLinePoint_mem hx)
  intro i hi y _ hiy
  have hi0 : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
  subst i
  rw [← value_eq_of_kpair_mem hp hiy]
  exact mem_insert.mpr (Or.inl rfl)

/-- The canonical internal bijection from scalar reals to native `ℝ¹`. -/
noncomputable def realLineEmbedding : V :=
  {q ∈ (reals : V) ×ˢ realCoordinateSpace (1 : V) ;
    kpair.π₂ q = realLinePoint (kpair.π₁ q)}

instance realLineEmbedding.definable : ℒₛₑₜ-predicate[V] (· = (realLineEmbedding : V)) := by
  unfold realLineEmbedding; zdef

theorem kpair_mem_realLineEmbedding {x p : V} :
    ⟨x, p⟩ₖ ∈ (realLineEmbedding : V) ↔
      x ∈ (reals : V) ∧ p ∈ realCoordinateSpace (1 : V) ∧ p = realLinePoint x := by
  simp only [realLineEmbedding, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem realLineEmbedding_mem :
    (realLineEmbedding : V) ∈ (realCoordinateSpace (1 : V)) ^ (reals : V) :=
  mem_function.intro sep_subset fun x hx ↦
    ⟨realLinePoint x, kpair_mem_realLineEmbedding.mpr ⟨hx, realLinePoint_mem hx, rfl⟩,
      fun _ hp ↦ (kpair_mem_realLineEmbedding.mp hp).2.2⟩

theorem realLineEmbedding_value {x : V} (hx : x ∈ (reals : V)) :
    (realLineEmbedding : V) ‘ x = realLinePoint x :=
  value_eq_of_kpair_mem realLineEmbedding_mem
    (kpair_mem_realLineEmbedding.mpr ⟨hx, realLinePoint_mem hx, rfl⟩)

theorem realLineEmbedding_injective : Injective (realLineEmbedding : V) := by
  intro x z p hxp hzp
  obtain ⟨hx, _, hpx⟩ := kpair_mem_realLineEmbedding.mp hxp
  obtain ⟨hz, _, hpz⟩ := kpair_mem_realLineEmbedding.mp hzp
  calc
    x = (realLinePoint x) ‘ (0 : V) := (realLinePoint_value hx).symm
    _ = (realLinePoint z) ‘ (0 : V) := by rw [← hpx, hpz]
    _ = z := realLinePoint_value hz

theorem realLineEmbedding_bijective :
    Bijective (realLineEmbedding : V) reals (realCoordinateSpace (1 : V)) := by
  refine ⟨realLineEmbedding_mem, realLineEmbedding_injective,
    subset_antisymm (range_subset_of_mem_function realLineEmbedding_mem) fun p hp ↦ ?_⟩
  have hx : p ‘ (0 : V) ∈ (reals : V) :=
    range_subset_of_mem_function hp _ (value_mem_range hp zero_mem_one)
  exact mem_range_iff.mpr ⟨p ‘ (0 : V),
    kpair_mem_realLineEmbedding.mpr ⟨hx, hp, realLinePoint_representation hp⟩⟩

/-! ### Borel generation by bounded half-open boxes -/

/-- Strict lower rays `(-∞, b)` in the usual real topology. -/
noncomputable def realLowerOpenRay (b : V) : V :=
  {x ∈ (reals : V) ; realLT x b}

@[simp] theorem mem_realLowerOpenRay {b x : V} :
    x ∈ realLowerOpenRay b ↔ x ∈ (reals : V) ∧ realLT x b := mem_sep_iff

instance realLowerOpenRay.definable : ℒₛₑₜ-function₁[V] realLowerOpenRay := by
  have hd : ℒₛₑₜ-relation[V] (fun R b ↦ ∀ x, x ∈ R ↔ x ∈ (reals : V) ∧ realLT x b) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = realLowerOpenRay (v 1) ↔ _
  simp only [mem_ext_iff, mem_realLowerOpenRay]

theorem realLowerOpenRay_mem_topology (b : V) :
    realLowerOpenRay b ∈ Topology.topology (realMetricTopologicalSpace : V) := by
  let H := {U ∈ Topology.topology (realMetricTopologicalSpace : V) ; U ⊆ realLowerOpenRay b}
  have hH : H ⊆ Topology.topology (realMetricTopologicalSpace : V) := sep_subset
  have he : ⋃ˢ H = realLowerOpenRay b := by
    ext x
    constructor
    · intro hx
      obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hx
      exact (mem_sep_iff.mp hU).2 x hxU
    · intro hx
      obtain ⟨hxR, hxb⟩ := mem_realLowerOpenRay.mp hx
      let l := realAdd x (realNeg (realOne : V))
      have hNeg : realLT (realNeg (realOne : V)) realZero := by
        simpa only [realAdd_zero_left (realNeg_mem_reals realOne_mem_reals),
          realAdd_right_neg realOne_mem_reals] using
          realLT_add_right (realZero_lt_realOne (V := V))
            (realNeg_mem_reals (realOne_mem_reals (V := V)))
      have hlx : realLT l x := by
        simpa only [l, realAdd_zero_right hxR] using realLT_add_left hxR hNeg
      have hUR : realOpenInterval l b ⊆ realLowerOpenRay b := fun _ hy ↦
        mem_realLowerOpenRay.mpr ⟨(mem_realOpenInterval.mp hy).1, (mem_realOpenInterval.mp hy).2.2⟩
      exact mem_sUnion_iff.mpr ⟨realOpenInterval l b,
        mem_sep_iff.mpr ⟨realOpenInterval_mem_topology l b, hUR⟩,
        mem_realOpenInterval.mpr ⟨hxR, hlx, hxb⟩⟩
  rw [← he]
  exact realMetricTopologicalSpace_isTopologicalSpace.isTopologyOn.sUnion_mem hH

theorem topologicalPower_openCylinder_mem_topology {T I i U : V}
    (hT : IsTopologicalSpace T) (hi : i ∈ I) (hU : U ∈ Topology.topology T) :
    productCylinder (constantTopologicalFamily T I) I i U ∈
      Topology.topology (topologicalPower T I) := by
  have hF : IsTopologicalFamilyOn (constantTopologicalFamily T I) I :=
    constantTopologicalFamily_isTopologicalFamily hT
  have hU' : U ∈ Topology.topology ((constantTopologicalFamily T I) ‘ i) := by
    simpa only [constantTopologicalFamily_value hi, Topology.topology_mk] using hU
  have hC := hF.productCylinder_mem_subbasis hi hU'
  have hO := (productSubbasis_isSubbasis_unconditional
    (constantTopologicalFamily T I) I).mem_subbasisTopology hC
  simpa only [topologicalPower, topology_productTopologicalSpace, productTopology] using hO

theorem topologicalPower_halfOpenCylinder_mem_borelSets {I i a b : V}
    (hi : i ∈ I) (ha : a ∈ (reals : V)) :
    productCylinder (constantTopologicalFamily (realMetricTopologicalSpace : V) I)
      I i (realHalfOpenInterval a b) ∈
      borelSets (topologicalPower (realMetricTopologicalSpace : V) I) := by
  let T := (realMetricTopologicalSpace : V)
  let P := topologicalPower T I
  let F := constantTopologicalFamily T I
  let C := productCylinder F I i (realLowerOpenRay b)
  let D := productCylinder F I i (realLowerOpenRay a)
  have hP : IsTopologicalSpace P := topologicalPower_isTopologicalSpace T I
  have hC : C ∈ borelSets P := hP.open_mem_borelSets
    (topologicalPower_openCylinder_mem_topology
      realMetricTopologicalSpace_isTopologicalSpace hi (realLowerOpenRay_mem_topology b))
  have hD : D ∈ borelSets P := hP.open_mem_borelSets
    (topologicalPower_openCylinder_mem_topology
      realMetricTopologicalSpace_isTopologicalSpace hi (realLowerOpenRay_mem_topology a))
  have hSpace : Topology.space P = productSpace F I := by
    simp only [P, topologicalPower, F, space_productTopologicalSpace]
  have he : productCylinder F I i (realHalfOpenInterval a b) =
      C ∩ (Topology.space P \ D) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxX, hxI⟩ := mem_productCylinder_iff.mp hx
      obtain ⟨hxiR, haxi, hxib⟩ := mem_realHalfOpenInterval.mp hxI
      exact mem_inter_iff.mpr ⟨mem_productCylinder_iff.mpr
        ⟨hxX, mem_realLowerOpenRay.mpr ⟨hxiR, hxib⟩⟩,
        mem_sdiff_iff.mpr ⟨hSpace.symm ▸ hxX, fun hxD ↦
          realLT_not_reverse_realLE
            (mem_realLowerOpenRay.mp (mem_productCylinder_iff.mp hxD).2).2 haxi⟩⟩
    · intro hx
      obtain ⟨hxC, hxD⟩ := mem_inter_iff.mp hx
      obtain ⟨hxX, hxiB⟩ := mem_productCylinder_iff.mp hxC
      obtain ⟨hxiR, hxib⟩ := mem_realLowerOpenRay.mp hxiB
      have hNot : ¬ realLT (x ‘ i) a := fun hxia ↦
        (mem_sdiff_iff.mp hxD).2 (mem_productCylinder_iff.mpr
          ⟨hxX, mem_realLowerOpenRay.mpr ⟨hxiR, hxia⟩⟩)
      exact mem_productCylinder_iff.mpr ⟨hxX, mem_realHalfOpenInterval.mpr
        ⟨hxiR, realLE_of_not_reverse_realLT ha hxiR hNot, hxib⟩⟩
  rw [he]
  exact (borelSets_isSigmaAlgebra P).1.inter_mem C hC _
    ((borelSets_isSigmaAlgebra P).1.compl_mem D hD)

theorem IsAlgebraOfSubsetsOn.intersectionWithin_mem_of_finite {B X H : V}
    (hB : IsAlgebraOfSubsetsOn B X) (hH : IsFinite H) (hHB : H ⊆ B) :
    intersectionWithin X H ∈ B := by
  have h := finiteSet_induction
    (P := fun H ↦ H ⊆ B → intersectionWithin X H ∈ B) (by zdef)
    (fun _ ↦ by simpa only [intersectionWithin_empty] using hB.space_mem) (by
      intro U H ih hSub
      have hU : U ∈ B := hSub U (mem_insert.mpr (Or.inl rfl))
      have hH' : H ⊆ B := fun Z hZ ↦ hSub Z (mem_insert.mpr (Or.inr hZ))
      have he : intersectionWithin X (insert U H) = U ∩ intersectionWithin X H := by
        ext x
        simp only [mem_intersectionWithin, mem_inter_iff, mem_insert]
        exact ⟨fun hx ↦ ⟨hx.2 U (Or.inl rfl), hx.1, fun Z hZ ↦ hx.2 Z (Or.inr hZ)⟩,
          fun ⟨hxU, hxX, hV⟩ ↦ ⟨hxX, fun Z hZ ↦ hZ.elim (fun he ↦ he.symm ▸ hxU) (hV Z)⟩⟩
      rw [he]
      exact hB.inter_mem U hU _ (ih hH')) hH
  exact h hHB

theorem realHalfOpenBox_mem_borelSets_of_finite {I a b : V}
    (hI : IsFinite I) (ha : a ∈ realCoordinateSpace I) :
    realHalfOpenBox I a b ∈
      borelSets (topologicalPower (realMetricTopologicalSpace : V) I) := by
  let T := (realMetricTopologicalSpace : V)
  let P := topologicalPower T I
  let F := constantTopologicalFamily T I
  let X := productSpace F I
  have hXEq : X = realCoordinateSpace I := by
    simpa only [topologicalPower, space_productTopologicalSpace, F, X,
      space_realMetricTopologicalSpace, realCoordinateSpace] using
        space_topologicalPower (I := I) realMetricTopologicalSpace_isTopologicalSpace
  have hgDef : ℒₛₑₜ-function₁[V]
      (fun i ↦ productCylinder F I i (realHalfOpenInterval (a ‘ i) (b ‘ i))) :=
    Language.DefinableFunction₄.comp (F := productCylinder)
      (.const F) (.const I) (.projection 0) (by zdef)
  have hgMap : ∀ i ∈ I,
      productCylinder F I i (realHalfOpenInterval (a ‘ i) (b ‘ i)) ∈ ℘ X :=
    fun _ _ ↦ mem_power_iff.mpr (fun _ hx ↦ (mem_productCylinder_iff.mp hx).1)
  let g := graphOfDefinable I (℘ X)
    (fun i ↦ productCylinder F I i (realHalfOpenInterval (a ‘ i) (b ‘ i))) hgDef
  have hg : g ∈ (℘ X) ^ I := graphOfDefinable_mem_function hgDef hgMap
  have hgv i hi : g ‘ i = productCylinder F I i (realHalfOpenInterval (a ‘ i) (b ‘ i)) :=
    value_graphOfDefinable hgDef hgMap hi
  have hGFinite : IsFinite (g “ I) := hI.image_of_mem_function hg (subset_refl I)
  have hGB : (g “ I) ⊆ borelSets P := by
    intro U hU
    obtain ⟨i, hi, hiU⟩ := mem_image_iff.mp hU
    rw [← value_eq_of_kpair_mem hg hiU, hgv i hi]
    exact topologicalPower_halfOpenCylinder_mem_borelSets hi
      (range_subset_of_mem_function ha _ (value_mem_range ha hi))
  have he : realHalfOpenBox I a b = intersectionWithin (Topology.space P) (g “ I) := by
    have hSpace : Topology.space P = X := by
      simp only [P, topologicalPower, F, X, space_productTopologicalSpace]
    ext x
    constructor
    · intro hx
      obtain ⟨hxSpace, hxValues⟩ := mem_realHalfOpenBox.mp hx
      have hxX : x ∈ X := hXEq.symm ▸ hxSpace
      refine mem_intersectionWithin.mpr ⟨hSpace.symm ▸ hxX, fun U hU ↦ ?_⟩
      obtain ⟨i, hi, hiU⟩ := mem_image_iff.mp hU
      rw [← value_eq_of_kpair_mem hg hiU, hgv i hi]
      exact mem_productCylinder_iff.mpr ⟨hxX, hxValues i hi⟩
    · intro hx
      obtain ⟨hxSpace, hValues⟩ := mem_intersectionWithin.mp hx
      have hxX : x ∈ X := hSpace ▸ hxSpace
      refine mem_realHalfOpenBox.mpr ⟨hXEq ▸ hxX, fun i hi ↦ ?_⟩
      have hU : productCylinder F I i (realHalfOpenInterval (a ‘ i) (b ‘ i)) ∈ g “ I := by
        obtain ⟨y, _, hiy⟩ := exists_of_mem_function hg i hi
        exact ((value_eq_of_kpair_mem hg hiy).symm.trans (hgv i hi)) ▸
          mem_image_iff.mpr ⟨i, hi, hiy⟩
      exact (mem_productCylinder_iff.mp (hValues _ hU)).2
  rw [he]
  exact (borelSets_isSigmaAlgebra P).1.intersectionWithin_mem_of_finite hGFinite hGB

theorem realHalfOpenBox_mem_borelSets {n a b : V} (hn : n ∈ (ω : V))
    (ha : a ∈ realCoordinateSpace n) (_hb : b ∈ realCoordinateSpace n) :
    realHalfOpenBox n a b ∈
      borelSets (topologicalPower (realMetricTopologicalSpace : V) n) :=
  realHalfOpenBox_mem_borelSets_of_finite (IsFinite.of_mem_ω hn) ha

theorem realHalfOpenBoxes_subset_borelSets {n : V} (hn : n ∈ (ω : V)) :
    realHalfOpenBoxes n ⊆ borelSets (topologicalPower (realMetricTopologicalSpace : V) n) := by
  intro K hK
  rcases mem_realHalfOpenBoxes.mp hK with rfl | ⟨a, ha, b, hb, rfl⟩
  · exact (borelSets_isSigmaAlgebra _).1.empty_mem
  · exact realHalfOpenBox_mem_borelSets hn ha hb

/-- Every open subset of the native finite real coordinate power is a countable union of bounded
half-open boxes. -/
theorem realPower_open_exists_countable_halfOpenBox_cover {n U : V}
    (hn : n ∈ (ω : V))
    (hU : U ∈ Topology.topology (topologicalPower (realMetricTopologicalSpace : V) n)) :
    ∃ H, H ⊆ realHalfOpenBoxes n ∧ H ≤# (ω : V) ∧ ⋃ˢ H = U := by
  have hScalarBasis : IsBasisOn (rationalRealHalfOpenIntervals : V)
      (Topology.space (realMetricTopologicalSpace : V)) := by
    simpa only [space_realMetricTopologicalSpace] using
      (rationalRealHalfOpenIntervals_isBasisOn (V := V))
  have hRefine : ∀ O ∈ Topology.topology (realMetricTopologicalSpace : V),
      ∀ x ∈ O, ∃ J ∈ (rationalRealHalfOpenIntervals : V), x ∈ J ∧ J ⊆ O :=
    fun _ hO _ hx ↦ realMetricTopology_refines_rationalRealHalfOpenIntervals hO hx
  have hOpen := topologicalPower_topology_subset_coordinateBasis
    realMetricTopologicalSpace_isTopologicalSpace (IsFinite.of_mem_ω hn) hScalarBasis hRefine
  have hUNetwork : U ∈ basisTopology
      (coordinateProductBasis (reals : V) n rationalRealHalfOpenIntervals)
      (realCoordinateSpace n) := by
    simpa only [space_realMetricTopologicalSpace, realCoordinateSpace] using hOpen U hU
  have hCount : coordinateProductBasis (reals : V) n rationalRealHalfOpenIntervals ≤# (ω : V) :=
    coordinateProductBasis_cardLE_omega rationalRealHalfOpenIntervals_cardLE_omega hn
  have hIntervals : (rationalRealHalfOpenIntervals : V) ⊆ (realHalfOpenIntervals : V) := by
    intro J hJ
    obtain ⟨p, hp, q, hq, hEq⟩ := mem_rationalRealHalfOpenIntervals.mp hJ
    exact mem_realHalfOpenIntervals.mpr ⟨realOfRational p, realOfRational_mem_reals hp,
      realOfRational q, realOfRational_mem_reals hq, hEq⟩
  have hBoxes := coordinateProductBasis_subset_realHalfOpenBoxes (IsFinite.of_mem_ω hn) hIntervals
  obtain ⟨H, hH, hHCount, hUnion⟩ := mem_basisTopology_exists_countable_cover hCount hUNetwork
  exact ⟨H, subset_trans hH hBoxes, hHCount, hUnion⟩

theorem realPower_open_mem_boxGeneratedSigmaAlgebra {n U : V}
    (hn : n ∈ (ω : V))
    (hU : U ∈ Topology.topology (topologicalPower (realMetricTopologicalSpace : V) n)) :
    U ∈ generatedSigmaAlgebra (realHalfOpenBoxes n) (realCoordinateSpace n) := by
  obtain ⟨H, hH, hCount, hUnion⟩ := realPower_open_exists_countable_halfOpenBox_cover hn hU
  have hSource : realHalfOpenBoxes n ⊆
      generatedSigmaAlgebra (realHalfOpenBoxes n) (realCoordinateSpace n) :=
    subset_generatedSigmaAlgebra (fun C hC ↦ mem_power_iff.mpr (by
      rcases mem_realHalfOpenBoxes.mp hC with rfl | ⟨a, _, b, _, rfl⟩
      · exact empty_subset _
      · exact realHalfOpenBox_subset_space n a b))
  exact hUnion ▸ (generatedSigmaAlgebra_isSigmaAlgebra
    (realHalfOpenBoxes n) (realCoordinateSpace n)).2 H (subset_trans hH hSource) hCount

/-- The bounded half-open boxes generate the Borel `σ`-algebra of `ℝⁿ`. -/
theorem realHalfOpenBoxes_generatedSigmaAlgebra_eq_borelSets {n : V}
    (hn : n ∈ (ω : V)) :
    generatedSigmaAlgebra (realHalfOpenBoxes n) (realCoordinateSpace n) =
      borelSets (topologicalPower (realMetricTopologicalSpace : V) n) := by
  have hSpace : Topology.space (topologicalPower (realMetricTopologicalSpace : V) n) =
      realCoordinateSpace n := by
    simpa only [space_realMetricTopologicalSpace, realCoordinateSpace] using
      space_topologicalPower (I := n) realMetricTopologicalSpace_isTopologicalSpace
  apply subset_antisymm
  · apply generatedSigmaAlgebra_least
      (B := borelSets (topologicalPower (realMetricTopologicalSpace : V) n))
    · simpa only [hSpace] using
        borelSets_isSigmaAlgebra (topologicalPower (realMetricTopologicalSpace : V) n)
    · exact realHalfOpenBoxes_subset_borelSets hn
  · apply borelSets_least
    · simpa only [hSpace] using
        generatedSigmaAlgebra_isSigmaAlgebra (realHalfOpenBoxes n) (realCoordinateSpace n)
    · exact fun _ hU ↦ realPower_open_mem_boxGeneratedSigmaAlgebra hn hU

end FFL.FirstOrder.SetTheory
