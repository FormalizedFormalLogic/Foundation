module

public import Foundation.FirstOrder.SetTheory.Measure.Basic
public import Foundation.FirstOrder.SetTheory.Tree.WeaklyCompact

/-!
# Measurable Cardinals, Ultrafilter Pushforwards, and Large Cardinal Properties

This file develops the theory of measurable cardinals and ultrafilter pushforwards in `ZF` and
`ZFC`:
- filter preimages and pushforwards (`filterPreimage`, `filterPushforward`,
  `IsUltrafilterOn.pushforward`, `IsUltrafilterOn.pushforward_sigmaComplete`,
  `IsUltrafilterOn.pushforward_cardinalComplete`);
- failure of `κ`-completeness yields a smaller nonprincipal `σ`-complete ultrafilter
  (`IsUltrafilterOn.small_fiber_map`, `IsUltrafilterOn.smaller_sigmaComplete_of_failure`);
- least-index cover disjointization (`exists_first_cover_index`,
  `exists_smaller_cardinal_enumeration`);
- measurable cardinals (`IsMeasurableCardinal`), least `σ`-complete ultrafilter / two-valued
  measure cardinals (`IsLeastSigmaUltrafilterCardinal.isMeasurable`,
  `IsLeastTwoValuedMeasureCardinal.isMeasurable`);
- uniformity (`IsUltrafilterOn.member_cardEQ_of_cardinalComplete`), regularity
  (`IsMeasurableCardinal.isRegular`), strong limit / inaccessibility
  (`IsMeasurableCardinal.isStrongLimitCardinal`, `IsMeasurableCardinal.isInaccessible`);
- the tree property and weak compactness (`IsCardinalTree.chain_of_complete_uniform_ultrafilter`,
  `IsMeasurableCardinal.hasTreeProperty`, `IsMeasurableCardinal.isWeaklyCompact`).

## References
- [Jec03], Chapter 10, Theorems 10.2–10.5 (Measurable Cardinals Are Inaccessible and Weakly
  Compact).
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

attribute [local aesop 5 (rule_sets := [Definability]) safe] Language.DefinableFunction₄.comp

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Ultrafilter preimages, pushforwards, and first-cover maps -/

/-- Preimage of `C` under `f` restricted to `X`. -/
noncomputable def filterPreimage (f X C : V) : V := sep X (fun x ↦ f ‘ x ∈ C) (by zdef)

@[simp] theorem mem_filterPreimage {f X C x : V} :
    x ∈ filterPreimage f X C ↔ x ∈ X ∧ f ‘ x ∈ C := mem_sep_iff

instance filterPreimage.definable : ℒₛₑₜ-function₃[V] filterPreimage := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A f X C ↦ ∀ x, x ∈ A ↔ x ∈ X ∧ f ‘ x ∈ C) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = filterPreimage (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_filterPreimage]

/-- Pushforward of a filter `U` on `X` along `f : X → Y`. -/
noncomputable def filterPushforward (U f X Y : V) : V :=
  sep (℘ Y) (fun C ↦ filterPreimage f X C ∈ U) (by zdef)

@[simp] theorem mem_filterPushforward {U f X Y C : V} :
    C ∈ filterPushforward U f X Y ↔ C ⊆ Y ∧ filterPreimage f X C ∈ U := by
  simp only [filterPushforward, mem_sep_iff, mem_power_iff]

instance filterPushforward.definable : ℒₛₑₜ-function₄[V] filterPushforward := by
  have hd : ℒₛₑₜ-relation₅[V] (fun W U f X Y ↦ ∀ C,
      C ∈ W ↔ C ⊆ Y ∧ filterPreimage f X C ∈ U) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = filterPushforward (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_filterPushforward]

theorem IsUltrafilterOn.pushforward {U f X Y : V}
    (hU : IsUltrafilterOn U X) (hf : f ∈ Y ^ X) :
    IsUltrafilterOn (filterPushforward U f X Y) Y := by
  have he : filterPreimage f X (∅ : V) = ∅ := by ext x; simp
  have ht : filterPreimage f X Y = X := by
    ext x
    simp only [mem_filterPreimage]
    exact ⟨And.left, fun hx ↦ ⟨hx, range_subset_of_mem_function hf _ (value_mem_range hf hx)⟩⟩
  refine ⟨?_, fun C hCY ↦ ?_⟩
  · constructor
    · intro _ hC; exact (mem_filterPushforward.mp hC).1
    · exact mem_filterPushforward.mpr ⟨subset_refl Y, ht.symm ▸ hU.1.space_mem⟩
    · intro hh
      exact hU.1.empty_not_mem (he ▸ (mem_filterPushforward.mp hh).2)
    · intro C hC D hD
      obtain ⟨hCY, hCU⟩ := mem_filterPushforward.mp hC
      obtain ⟨_, hDU⟩ := mem_filterPushforward.mp hD
      have hi : filterPreimage f X (C ∩ D) = filterPreimage f X C ∩ filterPreimage f X D := by
        ext x; simp only [mem_filterPreimage, mem_inter_iff]; tauto
      exact mem_filterPushforward.mpr ⟨fun _ hx ↦ hCY _ (mem_inter_iff.mp hx).1,
        hi.symm ▸ hU.1.inter_mem _ hCU _ hDU⟩
    · intro C hC D hCD hDY
      refine mem_filterPushforward.mpr ⟨hDY, hU.1.upward _ (mem_filterPushforward.mp hC).2 _
        (fun _ hx ↦ ?_) (fun _ hx ↦ (mem_filterPreimage.mp hx).1)⟩
      obtain ⟨hxX, hxC⟩ := mem_filterPreimage.mp hx
      exact mem_filterPreimage.mpr ⟨hxX, hCD _ hxC⟩
  · have hsub : filterPreimage f X C ⊆ X := fun _ hx ↦ (mem_filterPreimage.mp hx).1
    rcases hU.2 _ hsub with hh | hh
    · exact Or.inl (mem_filterPushforward.mpr ⟨hCY, hh⟩)
    · right
      have hc : filterPreimage f X (Y \ C) = X \ filterPreimage f X C := by
        ext x
        have hv (hx : x ∈ X) := range_subset_of_mem_function hf _ (value_mem_range hf hx)
        simp only [mem_filterPreimage, mem_sdiff_iff]
        tauto
      exact mem_filterPushforward.mpr ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, hc.symm ▸ hh⟩

theorem filterPreimage_intersectionWithin {f X Y H g : V} (hf : f ∈ Y ^ X)
    (hg : g ∈ (℘ X) ^ H) (hv : ∀ C ∈ H, g ‘ C = filterPreimage f X C) :
    filterPreimage f X (intersectionWithin Y H) = intersectionWithin X (range g) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxX, hxI⟩ := mem_filterPreimage.mp hx
    refine mem_intersectionWithin.mpr ⟨hxX, fun D hD ↦ ?_⟩
    obtain ⟨C, hCD⟩ := mem_range_iff.mp hD
    have hC := (mem_of_mem_functions hg hCD).1
    rw [← value_eq_of_kpair_mem hg hCD, hv C hC]
    exact mem_filterPreimage.mpr ⟨hxX, (mem_intersectionWithin.mp hxI).2 C hC⟩
  · intro hx
    obtain ⟨hxX, hxI⟩ := mem_intersectionWithin.mp hx
    refine mem_filterPreimage.mpr ⟨hxX, mem_intersectionWithin.mpr
      ⟨range_subset_of_mem_function hf _ (value_mem_range hf hxX), fun C hC ↦ ?_⟩⟩
    have hh := hxI _ (value_mem_range hg hC)
    rw [hv C hC] at hh
    exact (mem_filterPreimage.mp hh).2

theorem IsUltrafilterOn.pushforward_sigmaComplete {U f X Y : V}
    (hU : IsUltrafilterOn U X) (hσ : IsSigmaCompleteFilterOn U X) (hf : f ∈ Y ^ X) :
    IsSigmaCompleteFilterOn (filterPushforward U f X Y) Y := by
  refine ⟨(hU.pushforward hf).1, fun H hH hsmall ↦ ?_⟩
  have hgDef : ℒₛₑₜ-function₁[V] (fun C ↦ filterPreimage f X C) := by zdef
  have hgMap : ∀ C ∈ H, filterPreimage f X C ∈ U :=
    fun C hC ↦ (mem_filterPushforward.mp (hH C hC)).2
  let g := graphOfDefinable H U (fun C ↦ filterPreimage f X C) hgDef
  have hg : g ∈ U ^ H := graphOfDefinable_mem_function hgDef hgMap
  have hv (C : V) (hC : C ∈ H) : g ‘ C = filterPreimage f X C :=
    value_graphOfDefinable hgDef hgMap hC
  have hi := hσ.2 (range g) (range_subset_of_mem_function hg)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hg hsmall)
  have hgP : g ∈ (℘ X) ^ H :=
    mem_function_of_mem_function_of_subset hg fun _ hA ↦ mem_power_iff.mpr (hU.1.subset_space _ hA)
  have he := filterPreimage_intersectionWithin hf hgP hv
  exact mem_filterPushforward.mpr ⟨fun _ hx ↦ (mem_intersectionWithin.mp hx).1, he.symm ▸ hi⟩

theorem IsUltrafilterOn.pushforward_nonprincipal {U f X Y : V}
    (hU : IsUltrafilterOn U X) (hf : f ∈ Y ^ X)
    (hfib : ∀ y ∈ Y, filterPreimage f X {y} ∉ U) :
    ¬ IsPrincipalFilterOn (filterPushforward U f X Y) Y := fun hp ↦ by
  obtain ⟨y, hy, hsing⟩ := (hU.pushforward hf).isPrincipal_iff_singleton_mem.mp hp
  exact hfib y hy (mem_filterPushforward.mp hsing).2

/-- Pushforward preserves completeness for arbitrary cardinal bounds. -/
theorem IsUltrafilterOn.pushforward_cardinalComplete {U f X Y κ : V}
    (hU : IsUltrafilterOn U X) (hc : IsCardinalCompleteFilterOn U X κ)
    (hf : f ∈ Y ^ X) (hAC : HasChoice V) :
    IsCardinalCompleteFilterOn (filterPushforward U f X Y) Y κ := by
  refine ⟨(hU.pushforward hf).1, fun H hH hsmall ↦ ?_⟩
  have hgDef : ℒₛₑₜ-function₁[V] (fun C ↦ filterPreimage f X C) := by zdef
  have hgMap : ∀ C ∈ H, filterPreimage f X C ∈ U :=
    fun C hC ↦ (mem_filterPushforward.mp (hH C hC)).2
  let g := graphOfDefinable H U (fun C ↦ filterPreimage f X C) hgDef
  have hg : g ∈ U ^ H := graphOfDefinable_mem_function hgDef hgMap
  have hv (C : V) (hC : C ∈ H) : g ‘ C = filterPreimage f X C :=
    value_graphOfDefinable hgDef hgMap hC
  have hle := hAC.range_cardLE hg
  have hi := hc.2 (range g) (range_subset_of_mem_function hg)
    ⟨hle.trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans hle)⟩
  have hgP : g ∈ (℘ X) ^ H :=
    mem_function_of_mem_function_of_subset hg fun _ hA ↦ mem_power_iff.mpr (hU.1.subset_space _ hA)
  have he := filterPreimage_intersectionWithin hf hgP hv
  exact mem_filterPushforward.mpr ⟨fun _ hx ↦ (mem_intersectionWithin.mp hx).1, he.symm ▸ hi⟩

/-- An injective pushforward preserves a lower cardinal bound on all members. -/
theorem IsUltrafilterOn.pushforward_member_cardLE {U f X Y κ : V}
    (hf : f ∈ Y ^ X) (hinj : Injective f)
    (hunif : ∀ A ∈ U, κ ≤# A) {B : V}
    (hB : B ∈ filterPushforward U f X Y) : κ ≤# B := by
  let A := filterPreimage f X B
  have hr := restrict_mem_function_of_subset hf (show A ⊆ X from sep_subset)
  have hsub : range (f ↾ A) ⊆ B := fun _ hy ↦ by
    obtain ⟨_, hxy⟩ := mem_range_iff.mp hy
    obtain ⟨hxf, hxA⟩ := kpair_mem_restrict_iff.mp hxy
    exact (value_eq_of_kpair_mem hf hxf) ▸ (mem_filterPreimage.mp hxA).2
  exact (hunif A (mem_filterPushforward.mp hB).2).trans ⟨f ↾ A,
    mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function hr) hsub,
    fun x y z hx hy ↦ hinj x y z (kpair_mem_restrict_iff.mp hx).1 (kpair_mem_restrict_iff.mp hy).1⟩

/-- A failed intersection indexed by an ordinal produces a map with no large fiber. -/
theorem IsUltrafilterOn.small_fiber_map {U X ν e : V}
    (hU : IsUltrafilterOn U X) (hν : IsOrdinal ν) (hne : IsNonempty ν)
    (he : e ∈ U ^ ν) (hbad : intersectionWithin X (range e) ∉ U) :
    ∃ f ∈ ν ^ X, ∀ i ∈ ν, filterPreimage f X {i} ∉ U := by
  obtain ⟨i₀, hi₀⟩ := hne
  let I := intersectionWithin X (range e)
  let R : V → V → Prop := fun x i ↦ i ∈ ν ∧
    ((x ∈ I ∧ i = i₀) ∨ (x ∉ I ∧ x ∉ e ‘ i ∧ ∀ j ∈ i, x ∈ e ‘ j))
  have hR : ℒₛₑₜ-relation[V] R := by unfold R; zdef
  have hfun : ∀ x ∈ X, ∃! i, R x i := by
    intro x hxX
    by_cases hxI : x ∈ I
    · exact ⟨i₀, ⟨hi₀, Or.inl ⟨hxI, rfl⟩⟩, fun _ hi ↦ (hi.2.resolve_right fun hh ↦ hh.1 hxI).2⟩
    have hex : ∃ i ∈ ν, x ∉ e ‘ i := by
      by_contra hh
      push Not at hh
      apply hxI
      refine mem_intersectionWithin.mpr ⟨hxX, fun C hC ↦ ?_⟩
      obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
      exact (value_eq_of_kpair_mem he hiC) ▸ hh i (mem_of_mem_functions he hiC).1
    obtain ⟨k, hk, hxk⟩ := hex
    let M := sep ν (fun i ↦ x ∉ e ‘ i) (by zdef)
    have : IsNonempty M := ⟨k, mem_sep_iff.mpr ⟨hk, hxk⟩⟩
    have hiM : ⋂ˢ M ∈ M := IsOrdinal.sInter_mem fun _ hm ↦ hν.of_mem (mem_sep_iff.mp hm).1
    obtain ⟨hi, hxi⟩ := mem_sep_iff.mp hiM
    have hprev : ∀ j ∈ ⋂ˢ M, x ∈ e ‘ j := fun j hji ↦ by
      by_contra hxj
      exact mem_irrefl j ((mem_sInter_iff.mp hji).2 j
        (mem_sep_iff.mpr ⟨hν.transitive _ hi _ hji, hxj⟩))
    refine ⟨⋂ˢ M, ⟨hi, Or.inr ⟨hxI, hxi, hprev⟩⟩, fun j hj ↦ ?_⟩
    obtain ⟨_, hxj, hjprev⟩ := hj.2.resolve_left fun hh ↦ hxI hh.1
    have : IsOrdinal (⋂ˢ M) := hν.of_mem hi
    have : IsOrdinal j := hν.of_mem hj.1
    rcases IsOrdinal.mem_trichotomy (⋂ˢ M) j with hij | hij | hji
    · exact (hxi (hjprev _ hij)).elim
    · exact hij.symm
    · exact (hxj (hprev j hji)).elim
  let f : V := sep (X ×ˢ ν) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) (by zdef)
  have hpair (x i : V) : ⟨x, i⟩ₖ ∈ f ↔ x ∈ X ∧ R x i := by
    simp only [f, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨fun hh ↦ ⟨hh.1.1, hh.2⟩, fun hh ↦ ⟨⟨hh.1, hh.2.1⟩, hh.2⟩⟩
  have hf : f ∈ ν ^ X := by
    refine mem_function.intro sep_subset fun x hx ↦ ?_
    obtain ⟨i, hi, hu⟩ := hfun x hx
    exact ⟨i, (hpair x i).mpr ⟨hx, hi⟩, fun j hj ↦ hu j ((hpair x j).mp hj).2⟩
  have hA : X \ I ∈ U := (hU.complement_mem_iff
    fun _ hx ↦ (mem_intersectionWithin.mp hx).1).mpr hbad
  refine ⟨f, hf, fun i hi hfi ↦ ?_⟩
  have hei : e ‘ i ∈ U := range_subset_of_mem_function he _ (value_mem_range he hi)
  have hmeet := hU.1.inter_mem _ (hU.1.inter_mem _ hfi _ hA) _ hei
  have hempty : (filterPreimage f X {i} ∩ (X \ I)) ∩ (e ‘ i) = ∅ := by
    ext x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨⟨hxf, hxA⟩, hxe⟩ := (mem_inter_iff.mp hx).imp mem_inter_iff.mp id
    obtain ⟨hxX, hval⟩ := mem_filterPreimage.mp hxf
    have hfx : f ‘ x = i := mem_singleton_iff.mp hval
    obtain ⟨j, _, hxj⟩ := exists_of_mem_function hf x hxX
    have hji := (value_eq_of_kpair_mem hf hxj).symm.trans hfx
    have hr := ((hpair x j).mp hxj).2
    rw [hji] at hr
    exact (hr.2.resolve_left fun hh ↦ (mem_sdiff_iff.mp hxA).2 hh.1).2.1 hxe
  exact hU.1.empty_not_mem (hempty ▸ hmeet)

/-- Failure of `κ`-completeness transfers a `σ`-complete ultrafilter to a strictly smaller
cardinal. -/
theorem IsUltrafilterOn.smaller_sigmaComplete_of_failure {U κ H : V}
    (hκ : IsCardinal κ) (hU : IsUltrafilterOn U κ)
    (hσ : IsSigmaCompleteFilterOn U κ) (hH : H ⊆ U) (hsmall : H <# κ)
    (hbad : intersectionWithin κ H ∉ U) :
    ∃ ν ∈ κ, IsCardinal ν ∧ ∃ W, IsUltrafilterOn W ν ∧
      IsSigmaCompleteFilterOn W ν ∧ ¬ IsPrincipalFilterOn W ν := by
  obtain ⟨S, hS⟩ := isWellOrderable_of_cardLE_ordinal hκ.1 hsmall.1
  obtain ⟨ν, hν, hνH⟩ := exists_isCardinal_cardEQ_of_wellOrderOn hS
  have hνκ : ν ∈ κ := (cardLT_iff_mem_of_isCardinal hν hκ).mp
    ⟨hνH.le.trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans hνH.le)⟩
  have hHne : IsNonempty H := ne_empty_iff_isNonempty.mp fun hh ↦
    hbad (by simpa [hh] using hU.1.space_mem)
  obtain ⟨e, he⟩ := hνH.exists_bijective
  have hνne : IsNonempty ν := by
    obtain ⟨C, hC⟩ := hHne
    obtain ⟨i, hiC⟩ := mem_range_iff.mp (he.range_eq.symm ▸ hC)
    exact ⟨i, (mem_of_mem_functions he.mem_function hiC).1⟩
  have heU := mem_function_of_mem_function_of_subset he.mem_function hH
  obtain ⟨f, hf, hfib⟩ := hU.small_fiber_map hν.1 hνne heU (by simpa only [he.range_eq] using hbad)
  exact ⟨ν, hνκ, hν, filterPushforward U f κ ν, hU.pushforward hf,
    hU.pushforward_sigmaComplete hσ hf, hU.pushforward_nonprincipal hf hfib⟩

/-- Least-index disjointization of an ordinal-indexed cover. -/
theorem exists_first_cover_index {ν e B : V} (hν : IsOrdinal ν) (he : e ∈ B ^ ν) :
    ∃ f ∈ ν ^ (⋃ˢ (range e)),
      ∀ i ∈ ν, filterPreimage f (⋃ˢ (range e)) {i} ⊆ e ‘ i := by
  let A := ⋃ˢ (range e)
  let R : V → V → Prop := fun x i ↦ i ∈ ν ∧ x ∈ e ‘ i ∧ ∀ j ∈ i, x ∉ e ‘ j
  have hR : ℒₛₑₜ-relation[V] R := by unfold R; zdef
  have hfun : ∀ x ∈ A, ∃! i, R x i := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    obtain ⟨k, hkC⟩ := mem_range_iff.mp hC
    have hk := (mem_of_mem_functions he hkC).1
    have hxk := (value_eq_of_kpair_mem he hkC).symm ▸ hxC
    let M := sep ν (fun i ↦ x ∈ e ‘ i) (by zdef)
    have : IsNonempty M := ⟨k, mem_sep_iff.mpr ⟨hk, hxk⟩⟩
    have hiM : ⋂ˢ M ∈ M := IsOrdinal.sInter_mem fun _ hm ↦ hν.of_mem (mem_sep_iff.mp hm).1
    obtain ⟨hi, hxi⟩ := mem_sep_iff.mp hiM
    have hprev : ∀ j ∈ ⋂ˢ M, x ∉ e ‘ j := fun j hji hxj ↦
      mem_irrefl j ((mem_sInter_iff.mp hji).2 j (mem_sep_iff.mpr ⟨hν.transitive _ hi _ hji, hxj⟩))
    refine ⟨⋂ˢ M, ⟨hi, hxi, hprev⟩, fun j hj ↦ ?_⟩
    have : IsOrdinal (⋂ˢ M) := hν.of_mem hi
    have : IsOrdinal j := hν.of_mem hj.1
    rcases IsOrdinal.mem_trichotomy (⋂ˢ M) j with hij | hij | hji
    · exact (hj.2.2 _ hij hxi).elim
    · exact hij.symm
    · exact (hprev j hji hj.2.1).elim
  let f : V := sep (A ×ˢ ν) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) (by zdef)
  have hpair (x i : V) : ⟨x, i⟩ₖ ∈ f ↔ x ∈ A ∧ R x i := by
    simp only [f, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨fun hh ↦ ⟨hh.1.1, hh.2⟩, fun hh ↦ ⟨⟨hh.1, hh.2.1⟩, hh.2⟩⟩
  have hf : f ∈ ν ^ A := by
    refine mem_function.intro sep_subset fun x hx ↦ ?_
    obtain ⟨i, hi, hu⟩ := hfun x hx
    exact ⟨i, (hpair x i).mpr ⟨hx, hi⟩, fun j hj ↦ hu j ((hpair x j).mp hj).2⟩
  refine ⟨f, hf, fun _ _ x hx ↦ ?_⟩
  obtain ⟨hxA, hval⟩ := mem_filterPreimage.mp hx
  obtain ⟨j, _, hxj⟩ := exists_of_mem_function hf x hxA
  have hji := (value_eq_of_kpair_mem hf hxj).symm.trans (mem_singleton_iff.mp hval)
  exact hji ▸ ((hpair x j).mp hxj).2.2.1

/-- A family strictly smaller than a cardinal has a cardinal-sized enumeration below it in `ZF`. -/
theorem exists_smaller_cardinal_enumeration {H κ : V} (hκ : IsCardinal κ) (hsmall : H <# κ) :
    ∃ ν ∈ κ, IsCardinal ν ∧ ∃ e, Bijective e ν H := by
  obtain ⟨S, hS⟩ := isWellOrderable_of_cardLE_ordinal hκ.1 hsmall.1
  obtain ⟨ν, hν, hνH⟩ := exists_isCardinal_cardEQ_of_wellOrderOn hS
  have hνκ : ν ∈ κ := (cardLT_iff_mem_of_isCardinal hν hκ).mp
    ⟨hνH.le.trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans hνH.le)⟩
  exact ⟨ν, hνκ, hν, hνH.exists_bijective⟩

/-! ### Measurable cardinals, regularity, inaccessibility, and weak compactness -/

/-- A measurable cardinal: uncountable cardinal carrying a nonprincipal `κ`-complete ultrafilter. -/
def IsMeasurableCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ∈ κ ∧ ∃ U,
    IsUltrafilterOn U κ ∧ ¬ IsPrincipalFilterOn U κ ∧ IsCardinalCompleteFilterOn U κ κ

def IsLeastSigmaUltrafilterCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ HasNonprincipalSigmaUltrafilter κ ∧
    ∀ ν ∈ κ, IsCardinal ν → ¬ HasNonprincipalSigmaUltrafilter ν

def HasNonzeroNontrivialTwoValuedMeasure (X : V) : Prop :=
  ∃ μ, IsTwoValuedMeasureOn μ (℘ X) X ∧ IsNontrivialMeasureOn μ (℘ X) X ∧
    ∃ C ∈ ℘ X, μ ‘ C ≠ realZero

def IsLeastTwoValuedMeasureCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ HasNonzeroNontrivialTwoValuedMeasure κ ∧
    ∀ ν ∈ κ, IsCardinal ν → ¬ HasNonzeroNontrivialTwoValuedMeasure ν

instance IsMeasurableCardinal.definable : ℒₛₑₜ-predicate[V] IsMeasurableCardinal := by
  unfold IsMeasurableCardinal
  zdef

instance IsLeastSigmaUltrafilterCardinal.definable :
    ℒₛₑₜ-predicate[V] IsLeastSigmaUltrafilterCardinal := by
  unfold IsLeastSigmaUltrafilterCardinal
  zdef

instance HasNonzeroNontrivialTwoValuedMeasure.definable :
    ℒₛₑₜ-predicate[V] HasNonzeroNontrivialTwoValuedMeasure := by
  unfold HasNonzeroNontrivialTwoValuedMeasure realZero
  zdef

instance IsLeastTwoValuedMeasureCardinal.definable :
    ℒₛₑₜ-predicate[V] IsLeastTwoValuedMeasureCardinal := by
  unfold IsLeastTwoValuedMeasureCardinal
  zdef

/-- Minimality upgrades `σ`-completeness to `κ`-completeness for every `σ`-complete ultrafilter. -/
theorem IsLeastSigmaUltrafilterCardinal.cardinalComplete {κ U : V}
    (h : IsLeastSigmaUltrafilterCardinal κ) (hU : IsUltrafilterOn U κ)
    (hσ : IsSigmaCompleteFilterOn U κ) : IsCardinalCompleteFilterOn U κ κ := by
  refine ⟨hU.1, fun H hH hsmall ↦ ?_⟩
  by_contra hbad
  obtain ⟨ν, hνκ, hν, W, hW, hWσ, hWnp⟩ :=
    hU.smaller_sigmaComplete_of_failure h.1 hσ hH hsmall hbad
  exact h.2.2 ν hνκ hν ⟨W, hW, hWσ, hWnp⟩

theorem IsLeastSigmaUltrafilterCardinal.isMeasurable {κ : V}
    (h : IsLeastSigmaUltrafilterCardinal κ) : IsMeasurableCardinal κ := by
  obtain ⟨U, hU, hσ, hnp⟩ := h.2.1
  exact ⟨h.1, h.2.1.uncountable h.1, U, hU, hnp, h.cardinalComplete hU hσ⟩

theorem nonzeroNontrivialTwoValuedMeasure_iff_probability {X : V} :
    HasNonzeroNontrivialTwoValuedMeasure X ↔ HasNontrivialTwoValuedProbabilityMeasure X := by
  constructor
  · rintro ⟨μ, ht, hn, hne⟩
    exact ⟨μ, ht.isProbability_of_nonzero hne, ht, hn⟩
  · rintro ⟨μ, hp, ht, hn⟩
    exact ⟨μ, ht, hn, X, mem_power_iff.mpr (subset_refl X),
      fun hz ↦ realOne_ne_realZero (hp.2.symm.trans hz)⟩

theorem nonzeroNontrivialTwoValuedMeasure_iff_sigmaUltrafilter {X : V} :
    HasNonzeroNontrivialTwoValuedMeasure X ↔ HasNonprincipalSigmaUltrafilter X :=
  nonzeroNontrivialTwoValuedMeasure_iff_probability.trans
    nonprincipalSigmaUltrafilter_iff_nontrivialTwoValuedProbabilityMeasure.symm

theorem leastTwoValuedMeasureCardinal_iff_leastSigmaUltrafilterCardinal {κ : V} :
    IsLeastTwoValuedMeasureCardinal κ ↔ IsLeastSigmaUltrafilterCardinal κ := by
  unfold IsLeastTwoValuedMeasureCardinal IsLeastSigmaUltrafilterCardinal
  simp only [nonzeroNontrivialTwoValuedMeasure_iff_sigmaUltrafilter]

theorem IsLeastTwoValuedMeasureCardinal.isMeasurable {κ : V}
    (h : IsLeastTwoValuedMeasureCardinal κ) : IsMeasurableCardinal κ :=
  (leastTwoValuedMeasureCardinal_iff_leastSigmaUltrafilterCardinal.mp h).isMeasurable

theorem IsMeasurableCardinal.hasNonprincipalSigmaUltrafilter {κ : V}
    (h : IsMeasurableCardinal κ) : HasNonprincipalSigmaUltrafilter κ := by
  obtain ⟨U, hU, hnp, hc⟩ := h.2.2
  refine ⟨U, hU, ⟨hU.1, fun H hH hsmall ↦ ?_⟩, hnp⟩
  have hωκ := (cardLT_iff_mem_of_isCardinal isCardinal_ω h.1).mpr h.2.1
  exact hc.2 H hH ⟨hsmall.trans hωκ.1, fun hh ↦ hωκ.2 (hh.trans hsmall)⟩

theorem IsUltrafilterOn.small_complement_mem {U κ A : V}
    (hU : IsUltrafilterOn U κ) (hc : IsCardinalCompleteFilterOn U κ κ)
    (hnp : ¬ IsPrincipalFilterOn U κ) (hAC : HasChoice V)
    (hA : A ⊆ κ) (hsmall : A <# κ) : κ \ A ∈ U := by
  have hs (x : V) (hx : x ∈ A) : κ \ ({x} : V) ∈ U :=
    (hU.complement_mem_iff fun _ hy ↦ (mem_singleton_iff.mp hy) ▸ hA x hx).mpr fun hh ↦
      hnp (hU.isPrincipal_iff_singleton_mem.mpr ⟨x, hA x hx, hh⟩)
  have hfDef : ℒₛₑₜ-function₁[V] (fun x ↦ κ \ ({x} : V)) := by zdef
  let f := graphOfDefinable A U (fun x ↦ κ \ ({x} : V)) hfDef
  have hf : f ∈ U ^ A := graphOfDefinable_mem_function hfDef hs
  have hv (x : V) (hx : x ∈ A) : f ‘ x = κ \ ({x} : V) := value_graphOfDefinable hfDef hs hx
  have hrsmall : range f <# κ :=
    ⟨(hAC.range_cardLE hf).trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans (hAC.range_cardLE hf))⟩
  have hi := hc.2 (range f) (range_subset_of_mem_function hf) hrsmall
  have he : intersectionWithin κ (range f) = κ \ A := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxκ, hxI⟩ := mem_intersectionWithin.mp hx
      refine mem_sdiff_iff.mpr ⟨hxκ, fun hxA ↦ ?_⟩
      have hh := hxI _ (value_mem_range hf hxA)
      rw [hv x hxA] at hh
      exact (mem_sdiff_iff.mp hh).2 (mem_singleton_iff.mpr rfl)
    · intro hx
      obtain ⟨hxκ, hxA⟩ := mem_sdiff_iff.mp hx
      refine mem_intersectionWithin.mpr ⟨hxκ, fun C hC ↦ ?_⟩
      obtain ⟨y, hyC⟩ := mem_range_iff.mp hC
      have hy := (mem_of_mem_functions hf hyC).1
      rw [← value_eq_of_kpair_mem hf hyC, hv y hy]
      exact mem_sdiff_iff.mpr ⟨hxκ, fun hxy ↦ hxA ((mem_singleton_iff.mp hxy).symm ▸ hy)⟩
  exact he ▸ hi

theorem IsUltrafilterOn.member_cardEQ_of_cardinalComplete {U κ A : V}
    (hU : IsUltrafilterOn U κ) (hc : IsCardinalCompleteFilterOn U κ κ)
    (hnp : ¬ IsPrincipalFilterOn U κ) (hAC : HasChoice V) (hA : A ∈ U) : A ≋ κ := by
  have hs := hU.1.subset_space A hA
  have hle := cardLE_of_subset hs
  refine ⟨hle, ?_⟩
  by_contra hn
  exact hU.1.complement_not_mem hA (hU.small_complement_mem hc hnp hAC hs ⟨hle, hn⟩)

theorem IsMeasurableCardinal.isRegular {κ : V} (h : IsMeasurableCardinal κ)
    (hAC : HasChoice V) : IsRegular κ := by
  obtain ⟨U, hU, hnp, hcomplete⟩ := h.2.2
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset h.1 (h.1.1.transitive _ h.2.1)
  have hc := cofinality_isCardinal hl
  by_contra hn
  have hcκ : cofinality κ ∈ κ := by
    have : IsOrdinal κ := h.1.1
    have : IsOrdinal (cofinality κ) := hc.1
    rcases IsOrdinal.subset_iff.mp (cofinality_subset hl) with he | hm
    · exact (hn he).elim
    · exact hm
  have hsmall := (cardLT_iff_mem_of_isCardinal hc h.1).mpr hcκ
  obtain ⟨c, hcf⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal hl)
  have hv (i : V) (hi : i ∈ cofinality κ) : c ‘ i ∈ κ :=
    range_subset_of_mem_function hcf.1.1 _ (value_mem_range hcf.1.1 hi)
  have hcompl (i : V) (hi : i ∈ cofinality κ) : κ \ (c ‘ i) ∈ U := by
    have hs := h.1.1.transitive _ (hv i hi)
    have hle := cardLE_of_subset hs
    exact hU.small_complement_mem hcomplete hnp hAC hs
      ⟨hle, fun hh ↦ h.1.2 _ (hv i hi) ⟨hle, hh⟩⟩
  have hfDef : ℒₛₑₜ-function₁[V] (fun i ↦ κ \ (c ‘ i)) := by zdef
  let f := graphOfDefinable (cofinality κ) U (fun i ↦ κ \ (c ‘ i)) hfDef
  have hf : f ∈ U ^ cofinality κ := graphOfDefinable_mem_function hfDef hcompl
  have hfval (i : V) (hi : i ∈ cofinality κ) : f ‘ i = κ \ (c ‘ i) :=
    value_graphOfDefinable hfDef hcompl hi
  have hI := hcomplete.2 (range f) (range_subset_of_mem_function hf)
    ⟨(hAC.range_cardLE hf).trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans (hAC.range_cardLE hf))⟩
  have hempty : intersectionWithin κ (range f) = ∅ := by
    ext x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨hxκ, hxI⟩ := mem_intersectionWithin.mp hx
    rw [← hcf.2.2] at hxκ
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxκ
    obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
    have hi := (mem_of_mem_functions hcf.1.1 hiC).1
    have hh := hxI _ (value_mem_range hf hi)
    rw [hfval i hi] at hh
    exact (mem_sdiff_iff.mp hh).2 ((value_eq_of_kpair_mem hcf.1.1 hiC).symm ▸ hxC)
  exact hU.1.empty_not_mem (hempty ▸ hI)

/-- The side of a two-piece split selected by an ultrafilter. -/
noncomputable def ultrafilterSide (U X A : V) : V := by
  classical
  exact if A ∈ U then A else X \ A

instance ultrafilterSide.definable : ℒₛₑₜ-function₃[V] ultrafilterSide := by
  have hd : ℒₛₑₜ-relation₄[V] (fun B U X A ↦
      (A ∈ U ∧ B = A) ∨ (A ∉ U ∧ B = X \ A)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = ultrafilterSide (v 1) (v 2) (v 3) ↔ _
  unfold ultrafilterSide
  split_ifs <;> simp_all

theorem IsMeasurableCardinal.not_cardLE_binary_power {κ μ : V}
    (h : IsMeasurableCardinal κ) (hAC : HasChoice V) (hsmall : μ <# κ) :
    ¬ κ ≤# (2 : V) ^ μ := by
  intro hle
  obtain ⟨e, he, hinj⟩ := hle
  obtain ⟨U, hU, hnp, hc⟩ := h.2.2
  let Z : V → V := fun i ↦ sep κ (fun x ↦ (e ‘ x) ‘ i = (0 : V)) (by zdef)
  have hZdef : ℒₛₑₜ-function₁[V] Z := by
    have hd : ℒₛₑₜ-relation[V] (fun A i ↦ ∀ x,
      x ∈ A ↔ x ∈ κ ∧ (e ‘ x) ‘ i = (0 : V)) := by zdef
    apply hd.of_iff
    intro v
    change v 0 = Z (v 1) ↔ _
    simp only [mem_ext_iff, Z, mem_sep_iff]
  let F : V → V := fun i ↦ ultrafilterSide U κ (Z i)
  have hFdef : ℒₛₑₜ-function₁[V] F :=
    Language.DefinableFunction₃.comp (F := ultrafilterSide) (by zdef) (by zdef) hZdef
  have hFU : ∀ i ∈ μ, F i ∈ U := by
    intro i _
    dsimp [F, ultrafilterSide]
    split_ifs with hh
    · exact hh
    · exact (hU.complement_mem_iff fun _ hx ↦ (mem_sep_iff.mp hx).1).mpr hh
  let f := graphOfDefinable μ U F hFdef
  have hf : f ∈ U ^ μ := graphOfDefinable_mem_function hFdef hFU
  have hv (i : V) (hi : i ∈ μ) : f ‘ i = F i := value_graphOfDefinable hFdef hFU hi
  let I := intersectionWithin κ (range f)
  have hIU : I ∈ U := hc.2 (range f) (range_subset_of_mem_function hf)
    ⟨(hAC.range_cardLE hf).trans hsmall.1, fun hh ↦ hsmall.2 (hh.trans (hAC.range_cardLE hf))⟩
  obtain ⟨x, hxI⟩ := hU.1.member_nonempty hIU
  have hxκ := (mem_intersectionWithin.mp hxI).1
  have hefun (z : V) (hz : z ∈ κ) : e ‘ z ∈ (2 : V) ^ μ :=
    range_subset_of_mem_function he _ (value_mem_range he hz)
  have hIsing : I ⊆ ({x} : V) := by
    intro y hyI
    have hyκ := (mem_intersectionWithin.mp hyI).1
    have hcoord : ∀ i ∈ μ, (e ‘ y) ‘ i = (e ‘ x) ‘ i := by
      intro i hi
      have hxf := (mem_intersectionWithin.mp hxI).2 _ (value_mem_range hf hi)
      have hyf := (mem_intersectionWithin.mp hyI).2 _ (value_mem_range hf hi)
      rw [hv i hi] at hxf hyf
      by_cases hZi : Z i ∈ U
      · have hxZ : x ∈ Z i := by simpa only [F, ultrafilterSide, hZi, ↓reduceIte] using hxf
        have hyZ : y ∈ Z i := by simpa only [F, ultrafilterSide, hZi, ↓reduceIte] using hyf
        exact (mem_sep_iff.mp hyZ).2.trans (mem_sep_iff.mp hxZ).2.symm
      · have hxZ : x ∉ Z i := (mem_sdiff_iff.mp (show x ∈ κ \ Z i by
          simpa only [F, ultrafilterSide, hZi, ↓reduceIte] using hxf)).2
        have hyZ : y ∉ Z i := (mem_sdiff_iff.mp (show y ∈ κ \ Z i by
          simpa only [F, ultrafilterSide, hZi, ↓reduceIte] using hyf)).2
        have hx0 : (e ‘ x) ‘ i ≠ (0 : V) := fun hh ↦ hxZ (mem_sep_iff.mpr ⟨hxκ, hh⟩)
        have hy0 : (e ‘ y) ‘ i ≠ (0 : V) := fun hh ↦ hyZ (mem_sep_iff.mpr ⟨hyκ, hh⟩)
        have hxbit := (mem_two_iff _).mp (range_subset_of_mem_function (hefun x hxκ) _
          (value_mem_range (hefun x hxκ) hi))
        have hybit := (mem_two_iff _).mp (range_subset_of_mem_function (hefun y hyκ) _
          (value_mem_range (hefun y hyκ) hi))
        exact (hybit.resolve_left hy0).trans (hxbit.resolve_left hx0).symm
    have hvalues : e ‘ y = e ‘ x := by
      apply function_ext (hefun y hyκ) (hefun x hxκ)
      intro i hi b _ hib
      have hvy := value_eq_of_kpair_mem (hefun y hyκ) hib
      obtain ⟨d, _, hid⟩ := exists_of_mem_function (hefun x hxκ) i hi
      have hdb := (value_eq_of_kpair_mem (hefun x hxκ) hid).symm.trans
        ((hcoord i hi).symm.trans hvy)
      exact hdb ▸ hid
    obtain ⟨b, _, hyb⟩ := exists_of_mem_function he y hyκ
    obtain ⟨d, _, hxd⟩ := exists_of_mem_function he x hxκ
    have hbd := (value_eq_of_kpair_mem he hyb).symm.trans
      (hvalues.trans (value_eq_of_kpair_mem he hxd))
    exact mem_singleton_iff.mpr (hinj y x d (hbd ▸ hyb) hxd)
  have hsingU := hU.1.upward I hIU {x} hIsing fun _ hy ↦ (mem_singleton_iff.mp hy) ▸ hxκ
  exact hnp (hU.isPrincipal_iff_singleton_mem.mpr ⟨x, hxκ, hsingU⟩)

theorem IsMeasurableCardinal.isStrongLimitCardinal {κ : V}
    (h : IsMeasurableCardinal κ) (hAC : HasChoice V) : IsStrongLimitCardinal κ := by
  refine ⟨h.1, h.1.1.transitive _ h.2.1, fun μ hμκ hμ ↦ ?_⟩
  have hno := h.not_cardLE_binary_power hAC ((cardLT_iff_mem_of_isCardinal hμ h.1).mpr hμκ)
  refine ⟨?_, hno⟩
  have hp := hAC.card_spec ((2 : V) ^ μ)
  have : IsOrdinal (card ((2 : V) ^ μ)) := hp.1.1
  have : IsOrdinal κ := h.1.1
  rcases IsOrdinal.subset_or_supset (card ((2 : V) ^ μ)) κ with hs | hs
  · exact hp.2.ge.trans (cardLE_of_subset hs)
  · exact (hno ((cardLE_of_subset hs).trans hp.2.le)).elim

/-- In `ZFC` every measurable cardinal is strongly inaccessible. -/
theorem IsMeasurableCardinal.isInaccessible {κ : V} (h : IsMeasurableCardinal κ)
    (hAC : HasChoice V) : IsInaccessible κ :=
  ⟨h.isStrongLimitCardinal hAC, h.isRegular hAC, fun he ↦ mem_irrefl (ω : V) (he ▸ h.2.1)⟩

/-- Completeness forces one cone at each small level to belong to the ultrafilter. -/
theorem IsCardinalTree.ultrafilter_cone_at_level {R T κ U α : V}
    (h : IsCardinalTree R T κ) (hAC : HasChoice V) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hU : IsUltrafilterOn U T)
    (hc : IsCardinalCompleteFilterOn U T κ) (hu : ∀ A ∈ U, κ ≤# A)
    (hα : α ∈ κ) : ∃ x ∈ treeLevel R T α, treeConeWithin R T x ∈ U := by
  by_contra hn
  have hcom (x : V) (hx : x ∈ treeLevel R T α) : T \ treeConeWithin R T x ∈ U :=
    (hU.complement_mem_iff (show treeConeWithin R T x ⊆ T from sep_subset)).mpr
      fun hh ↦ hn ⟨x, hx, hh⟩
  have hqDef : ℒₛₑₜ-function₁[V] (fun x ↦ T \ treeConeWithin R T x) := by zdef
  let q := graphOfDefinable (treeLevel R T α) U (fun x ↦ T \ treeConeWithin R T x) hqDef
  have hq : q ∈ U ^ treeLevel R T α := graphOfDefinable_mem_function hqDef hcom
  have hL := h.2.2.2 α hα
  have hle := hAC.range_cardLE hq
  have hi := hc.2 (range q) (range_subset_of_mem_function hq)
    ⟨hle.trans hL.1, fun hh ↦ hL.2 (hh.trans hle)⟩
  have hsub : intersectionWithin T (range q) ⊆ treeBelowHeight R T α := by
    intro y hy
    obtain ⟨hyT, hyAll⟩ := mem_intersectionWithin.mp hy
    have hnot (x : V) (hx : x ∈ treeLevel R T α) : ⟨x, y⟩ₖ ∉ R := fun hxy ↦ by
      have hh := hyAll _ (mem_range_of_kpair_mem
        (kpair_mem_graphOfDefinable_iff.mpr ⟨hx, hcom x hx, rfl⟩))
      exact (mem_sdiff_iff.mp hh).2 (mem_treeConeWithin.mpr ⟨hyT, hxy⟩)
    refine mem_treeBelowHeight.mpr ⟨hyT, ?_⟩
    have : IsOrdinal (treeNodeHeight R T y) := (h.2.1.nodeHeight_spec hyT).1
    have : IsOrdinal α := h.1.1.of_mem hα
    rcases IsOrdinal.mem_trichotomy (treeNodeHeight R T y) α with hlt | he | hgt
    · exact hlt
    · exact (hnot y (mem_treeLevel.mpr ⟨hyT, he⟩) (h.2.1.1.2.1 y hyT)).elim
    · obtain ⟨x, hx, _⟩ := h.2.1.existsUnique_predecessor_at_height hyT hgt
      have hp := mem_treePredecessors.mp hx.1
      exact (hnot x (mem_treeLevel.mpr ⟨hp.1, hx.2⟩) hp.2.1).elim
  exact (h.belowHeight_small hAC hr hω hα).2 ((hu _ hi).trans (cardLE_of_subset hsub))

/-- The roots of ultrafilter-large cones form a chain meeting every level. -/
theorem IsCardinalTree.chain_of_complete_uniform_ultrafilter {R T κ U : V}
    (h : IsCardinalTree R T κ) (hAC : HasChoice V) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hU : IsUltrafilterOn U T)
    (hc : IsCardinalCompleteFilterOn U T κ) (hu : ∀ A ∈ U, κ ≤# A) :
    ∃ C, IsChainOn R T C ∧ C ≋ κ := by
  let C := sep T (fun x ↦ treeConeWithin R T x ∈ U) (by zdef)
  have hCT : C ⊆ T := sep_subset
  have hchain : IsChainOn R T C := by
    refine ⟨hCT, fun x hx y hy ↦ ?_⟩
    obtain ⟨z, hz⟩ := hU.1.member_nonempty
      (hU.1.inter_mem _ (mem_sep_iff.mp hx).2 _ (mem_sep_iff.mp hy).2)
    obtain ⟨hzx, hzy⟩ := mem_inter_iff.mp hz
    obtain ⟨hzT, hxz⟩ := mem_treeConeWithin.mp hzx
    have hyz := (mem_treeConeWithin.mp hzy).2
    exact (h.2.1.closedPredecessors_chain hzT).2 x
      ((mem_treeClosedPredecessors h.2.1 hzT).mpr ⟨hCT x hx, hxz⟩) y
      ((mem_treeClosedPredecessors h.2.1 hzT).mpr ⟨hCT y hy, hyz⟩)
  have hqDef : ℒₛₑₜ-function₁[V] (fun x ↦ treeNodeHeight R T x) := by zdef
  have hqMap : ∀ x ∈ C, treeNodeHeight R T x ∈ κ := fun x hx ↦ h.height_mem (hCT x hx)
  let q := graphOfDefinable C κ (fun x ↦ treeNodeHeight R T x) hqDef
  have hq : q ∈ κ ^ C := graphOfDefinable_mem_function hqDef hqMap
  have honto : range q = κ := by
    apply subset_antisymm (range_subset_of_mem_function hq)
    intro α hα
    obtain ⟨x, hx, hxU⟩ := h.ultrafilter_cone_at_level hAC hr hω hU hc hu hα
    obtain ⟨hxT, hxα⟩ := mem_treeLevel.mp hx
    exact mem_range_of_kpair_mem
      (kpair_mem_graphOfDefinable_iff.mpr ⟨mem_sep_iff.mpr ⟨hxT, hxU⟩, hα, hxα.symm⟩)
  exact ⟨C, hchain,
    (cardLE_of_subset hCT).trans (h.carrier_cardEQ hAC (h.1.1.transitive _ hω)).le,
    hAC.cardLE_of_surjective hq honto⟩

/-- A measurable cardinal has the tree property. -/
theorem IsMeasurableCardinal.hasTreeProperty {κ : V} (h : IsMeasurableCardinal κ)
    (hAC : HasChoice V) : HasTreeProperty κ := by
  intro R T hT
  obtain ⟨U, hU, hnp, hc⟩ := h.2.2
  obtain ⟨e, he⟩ := (hT.carrier_cardEQ hAC (h.1.1.transitive _ h.2.1)).symm.exists_bijective
  have hu : ∀ A ∈ U, κ ≤# A := fun A hA ↦
    (hU.member_cardEQ_of_cardinalComplete hc hnp hAC hA).ge
  exact hT.chain_of_complete_uniform_ultrafilter hAC (h.isRegular hAC) h.2.1
    (hU.pushforward he.mem_function)
    (hU.pushforward_cardinalComplete hc he.mem_function hAC)
    fun _ hB ↦ IsUltrafilterOn.pushforward_member_cardLE he.mem_function he.injective hu hB

/-- In `ZFC` every measurable cardinal is weakly compact. -/
theorem IsMeasurableCardinal.isWeaklyCompact {κ : V} (h : IsMeasurableCardinal κ)
    (hAC : HasChoice V) : IsWeaklyCompact κ :=
  (h.isInaccessible hAC).isWeaklyCompact_of_treeProperty hAC (h.hasTreeProperty hAC)

end FFL.FirstOrder.SetTheory
