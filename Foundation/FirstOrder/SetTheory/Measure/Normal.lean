module

public import Foundation.FirstOrder.SetTheory.Club.Silver
public import Foundation.FirstOrder.SetTheory.Club.Splitting
public import Foundation.FirstOrder.SetTheory.Measure.Measurable

/-!
# Normal Measures, Pressing Down, Mahlo, and Ramsey Properties

This file develops normal ultrafilters on measurable cardinals and proves that every measurable
cardinal in `ZFC` is Mahlo and Ramsey:
- equivalence of normality and pressing down for ideals and ultrafilters in `ZF`
  (`HasIdealPressingDown`, `isNormalIdealOn_iff_pressingDown`,
  `isNormalFilterOn_iff_ultrafilter_pressingDown`);
- well-foundedness of the ultrafilter order on `κ ^ κ` (`no_ultrafilter_function_descent`,
  `exists_ultrafilter_minimal_function`) and existence of normal ultrafilters via minimal
  unbounded pushforwards (`IsUltrafilterOn.exists_normal_pushforward`,
  `IsMeasurableCardinal.exists_normal_ultrafilter`);
- concentration of normal measures on regular cardinals (`IsNormalFilterOn.regularCardinals_mem`)
  and Mahlo property (`IsMeasurableCardinal.isMahlo`);
- Rowbottom-style finite homogeneity for normal measures
  (`IsNormalFilterOn.simultaneous_finite_homogeneous_member`,
  `IsNormalFilterOn.finite_partition_member`) and Ramsey property
  (`IsMeasurableCardinal.isRamsey`).

## References
- [Jec03], Chapter 10, Theorems 10.17–10.22 (Normal Measures, Mahlo, and Ramsey Properties of
  Measurable Cardinals).
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

attribute [local aesop 5 (rule_sets := [Definability]) safe] Language.DefinableFunction₄.comp

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Pressing-down characterizations of normal ideals and ultrafilters -/

/-- Pressing down on every ideal-positive domain, expressed using whole fibers. -/
def HasIdealPressingDown (I α : V) : Prop :=
  ∀ S, S ⊆ α → S ∉ I → ∀ f, IsRegressiveOn f S α →
    ∃ β ∈ α, functionLevelSet f S β ∉ I

instance HasIdealPressingDown.definable : ℒₛₑₜ-relation[V] HasIdealPressingDown := by
  unfold HasIdealPressingDown
  zdef

theorem IsNormalIdealOn.pressingDown {I α : V} (h : IsNormalIdealOn I α) :
    HasIdealPressingDown I α := by
  intro S hS hpos f hf
  by_contra hn
  push Not at hn
  have hDdef : ℒₛₑₜ-function₁[V] (fun β ↦ functionLevelSet f S β) := by zdef
  let D := graphOfDefinable α I (fun β ↦ functionLevelSet f S β) hDdef
  have hD : D ∈ I ^ α := graphOfDefinable_mem_function hDdef hn
  have hv (β : V) (hβ : β ∈ α) : D ‘ β = functionLevelSet f S β :=
    value_graphOfDefinable hDdef hn hβ
  apply hpos
  refine h.2.1.downward _ (h.2.2 D hD) S fun x hx ↦ ?_
  have hvα := h.1.transitive x (hS x hx) _ (hf.2 x hx)
  exact mem_diagonalUnion.mpr ⟨hS x hx, f ‘ x, hf.2 x hx,
    (hv _ hvα).symm ▸ mem_functionLevelSet.mpr ⟨hx, rfl⟩⟩

/-- Witnessing indices of `x` in the diagonal union of `D`. -/
noncomputable def diagonalWitnessSet (D x : V) : V := sep x (fun i ↦ x ∈ D ‘ i) (by zdef)

instance diagonalWitnessSet.definable : ℒₛₑₜ-function₂[V] diagonalWitnessSet := by
  have hd : ℒₛₑₜ-relation₃[V] (fun A D x ↦ ∀ i, i ∈ A ↔ i ∈ x ∧ x ∈ D ‘ i) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = diagonalWitnessSet (v 1) (v 2) ↔ _
  simp only [diagonalWitnessSet, mem_ext_iff, mem_sep_iff]

/-- The least witnessing index of `x` in the diagonal union of `D`. -/
noncomputable def diagonalWitnessIndex (D x : V) : V := ⋂ˢ diagonalWitnessSet D x

instance diagonalWitnessIndex.definable : ℒₛₑₜ-function₂[V] diagonalWitnessIndex := by
  unfold diagonalWitnessIndex
  zdef

theorem diagonalWitnessIndex_spec {D α x : V} (hα : IsOrdinal α)
    (hx : x ∈ diagonalUnion D α) :
    diagonalWitnessIndex D x ∈ x ∧ x ∈ D ‘ (diagonalWitnessIndex D x) := by
  obtain ⟨hxα, i, hix, hxi⟩ := mem_diagonalUnion.mp hx
  have : IsNonempty (diagonalWitnessSet D x) := ⟨i, mem_sep_iff.mpr ⟨hix, hxi⟩⟩
  have hm : diagonalWitnessIndex D x ∈ diagonalWitnessSet D x :=
    IsOrdinal.sInter_mem fun _ hj ↦ (hα.of_mem hxα).of_mem (mem_sep_iff.mp hj).1
  exact mem_sep_iff.mp hm

theorem HasIdealPressingDown.isNormalIdeal {I α : V} (h : HasIdealPressingDown I α)
    (hα : IsOrdinal α) (hI : IsIdealOn I α) : IsNormalIdealOn I α := by
  refine ⟨hα, hI, fun D hD ↦ ?_⟩
  by_contra hpos
  let S := diagonalUnion D α
  have hS : S ⊆ α := fun _ hx ↦ (mem_diagonalUnion.mp hx).1
  have hfDef : ℒₛₑₜ-function₁[V] (fun x ↦ diagonalWitnessIndex D x) := by zdef
  have hfMap : ∀ x ∈ S, diagonalWitnessIndex D x ∈ α :=
    fun x hx ↦ hα.transitive x (hS x hx) _ (diagonalWitnessIndex_spec hα hx).1
  let f := graphOfDefinable S α (fun x ↦ diagonalWitnessIndex D x) hfDef
  have hf : f ∈ α ^ S := graphOfDefinable_mem_function hfDef hfMap
  have hv (x : V) (hx : x ∈ S) : f ‘ x = diagonalWitnessIndex D x :=
    value_graphOfDefinable hfDef hfMap hx
  obtain ⟨β, hβ, hposβ⟩ := h S hS hpos f
    ⟨hf, fun x hx ↦ (hv x hx).symm ▸ (diagonalWitnessIndex_spec hα hx).1⟩
  apply hposβ
  refine hI.downward _ (range_subset_of_mem_function hD _ (value_mem_range hD hβ)) _ fun x hx ↦ ?_
  obtain ⟨hxS, hfx⟩ := mem_functionLevelSet.mp hx
  have hs := (diagonalWitnessIndex_spec hα hxS).2
  rwa [← hv x hxS, hfx] at hs

/-- Normality is equivalent to pressing down in `ZF` for an ideal on any ordinal. -/
theorem isNormalIdealOn_iff_pressingDown {I α : V}
    (hα : IsOrdinal α) (hI : IsIdealOn I α) :
    IsNormalIdealOn I α ↔ HasIdealPressingDown I α :=
  ⟨IsNormalIdealOn.pressingDown, fun h ↦ h.isNormalIdeal hα hI⟩

theorem IsNormalIdealOn.exists_positive_constant_subset {I α S f : V}
    (h : IsNormalIdealOn I α) (hS : S ⊆ α) (hpos : S ∉ I)
    (hf : IsRegressiveOn f S α) :
    ∃ β ∈ α, ∃ T, T ⊆ S ∧ T ∉ I ∧ ∀ x ∈ T, f ‘ x = β := by
  obtain ⟨β, hβ, hlevel⟩ := h.pressingDown S hS hpos f hf
  exact ⟨β, hβ, functionLevelSet f S β, sep_subset, hlevel,
    fun _ hx ↦ (mem_functionLevelSet.mp hx).2⟩

theorem isNormalIdealOn_iff_positive_constant_subset {I α : V}
    (hα : IsOrdinal α) (hI : IsIdealOn I α) :
    IsNormalIdealOn I α ↔
      ∀ S, S ⊆ α → S ∉ I → ∀ f, IsRegressiveOn f S α →
        ∃ β ∈ α, ∃ T, T ⊆ S ∧ T ∉ I ∧ ∀ x ∈ T, f ‘ x = β := by
  constructor
  · intro h S hS hpos f hf
    exact h.exists_positive_constant_subset hS hpos hf
  · intro h
    apply HasIdealPressingDown.isNormalIdeal (hα := hα) (hI := hI)
    intro S hS hpos f hf
    obtain ⟨β, hβ, T, hTS, hT, hconst⟩ := h S hS hpos f hf
    exact ⟨β, hβ, fun hlevel ↦ hT (hI.downward _ hlevel T
      fun x hx ↦ mem_functionLevelSet.mpr ⟨hTS x hx, hconst x hx⟩)⟩

theorem IsUltrafilterOn.not_mem_dual_iff {U α S : V} (hU : IsUltrafilterOn U α)
    (hS : S ⊆ α) : S ∉ dualSetIdeal U α ↔ S ∈ U := by
  rw [mem_dualSetIdeal, and_iff_right hS, hU.complement_mem_iff hS]
  exact not_not

theorem IsNormalFilterOn.pressingDown_ultrafilter {U α : V}
    (h : IsNormalFilterOn U α) (hU : IsUltrafilterOn U α)
    {S f : V} (hS : S ∈ U) (hf : IsRegressiveOn f S α) :
    ∃ β ∈ α, functionLevelSet f S β ∈ U := by
  have hSα := hU.1.subset_space S hS
  obtain ⟨β, hβ, hp⟩ := h.dual_isNormalIdeal.pressingDown S hSα
    ((hU.not_mem_dual_iff hSα).mpr hS) f hf
  exact ⟨β, hβ, (hU.not_mem_dual_iff (subset_trans sep_subset hSα)).mp hp⟩

/-- The pressing-down criterion for a normal ultrafilter in `ZF`. -/
theorem IsUltrafilterOn.isNormal_of_pressingDown {U α : V}
    (hU : IsUltrafilterOn U α) (hα : IsOrdinal α)
    (hp : ∀ S ∈ U, ∀ f, IsRegressiveOn f S α →
      ∃ β ∈ α, functionLevelSet f S β ∈ U) : IsNormalFilterOn U α := by
  refine ⟨hα, hU.1, fun D hD ↦ ?_⟩
  by_contra hn
  let S := α \ diagonalIntersection D α
  have hS : S ∈ U := (hU.complement_mem_iff
    fun _ hx ↦ (mem_diagonalIntersection.mp hx).1).mpr hn
  have hEdef : ℒₛₑₜ-function₁[V] (fun i ↦ α \ (D ‘ i)) := by zdef
  have hEmap : ∀ i ∈ α, α \ (D ‘ i) ∈ ℘ α :=
    fun _ _ ↦ mem_power_iff.mpr fun _ hx ↦ (mem_sdiff_iff.mp hx).1
  let E := graphOfDefinable α (℘ α) (fun i ↦ α \ (D ‘ i)) hEdef
  have hEv (i : V) (hi : i ∈ α) : E ‘ i = α \ (D ‘ i) := value_graphOfDefinable hEdef hEmap hi
  have hSdiag (x : V) (hx : x ∈ S) : x ∈ diagonalUnion E α := by
    obtain ⟨hxα, hnot⟩ := mem_sdiff_iff.mp hx
    have hex : ∃ i ∈ x, x ∉ D ‘ i := by
      by_contra hh
      push Not at hh
      exact hnot (mem_diagonalIntersection.mpr ⟨hxα, hh⟩)
    obtain ⟨i, hix, hxi⟩ := hex
    exact mem_diagonalUnion.mpr ⟨hxα, i, hix,
      (hEv i (hα.transitive x hxα i hix)).symm ▸ mem_sdiff_iff.mpr ⟨hxα, hxi⟩⟩
  have hfDef : ℒₛₑₜ-function₁[V] (fun x ↦ diagonalWitnessIndex E x) := by zdef
  have hfMap : ∀ x ∈ S, diagonalWitnessIndex E x ∈ α := fun x hx ↦
    hα.transitive x (hU.1.subset_space S hS x hx) _ (diagonalWitnessIndex_spec hα (hSdiag x hx)).1
  let f := graphOfDefinable S α (fun x ↦ diagonalWitnessIndex E x) hfDef
  have hf : f ∈ α ^ S := graphOfDefinable_mem_function hfDef hfMap
  have hfv (x : V) (hx : x ∈ S) : f ‘ x = diagonalWitnessIndex E x :=
    value_graphOfDefinable hfDef hfMap hx
  obtain ⟨β, hβ, hlevel⟩ := hp S hS f ⟨hf, fun x hx ↦
    (hfv x hx).symm ▸ (diagonalWitnessIndex_spec hα (hSdiag x hx)).1⟩
  apply hU.1.complement_not_mem (range_subset_of_mem_function hD _ (value_mem_range hD hβ))
  refine hU.1.upward _ hlevel _ (fun x hx ↦ ?_) fun _ hx ↦ (mem_sdiff_iff.mp hx).1
  obtain ⟨hxS, hfx⟩ := mem_functionLevelSet.mp hx
  have hh := (diagonalWitnessIndex_spec hα (hSdiag x hxS)).2
  rwa [← hfv x hxS, hfx, hEv β hβ] at hh

theorem isNormalFilterOn_iff_ultrafilter_pressingDown {U α : V}
    (hU : IsUltrafilterOn U α) (hα : IsOrdinal α) :
    IsNormalFilterOn U α ↔ ∀ S ∈ U, ∀ f, IsRegressiveOn f S α →
      ∃ β ∈ α, functionLevelSet f S β ∈ U :=
  ⟨fun h _ hS _ hf ↦ h.pressingDown_ultrafilter hU hS hf, hU.isNormal_of_pressingDown hα⟩

/-! ### Normalization of measurable ultrafilters -/

/-- Countable completeness excludes descending ordinal-valued functions modulo `U`. -/
theorem no_ultrafilter_function_descent {U κ F : V} (hAC : HasChoice V)
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ)
    (hc : IsCardinalCompleteFilterOn U κ κ)
    (hF : F ∈ (κ ^ κ) ^ (ω : V))
    (hdesc : ∀ n ∈ (ω : V), ordinalComparisonSet (F ‘ (succ n)) (F ‘ n) κ ∈ U) : False := by
  have hqDef : ℒₛₑₜ-function₁[V] (fun n ↦ ordinalComparisonSet (F ‘ (succ n)) (F ‘ n) κ) := by zdef
  let q := graphOfDefinable (ω : V) U
    (fun n ↦ ordinalComparisonSet (F ‘ (succ n)) (F ‘ n) κ) hqDef
  have hq : q ∈ U ^ (ω : V) := graphOfDefinable_mem_function hqDef hdesc
  have hle := hAC.range_cardLE hq
  have hwle := cardLE_of_subset (hκ.1.transitive _ hω)
  have hsmall : range q <# κ := ⟨hle.trans hwle, fun hh ↦ hκ.2 ω hω ⟨hwle, hh.trans hle⟩⟩
  obtain ⟨x, hx⟩ := hc.1.member_nonempty (hc.2 (range q) (range_subset_of_mem_function hq) hsmall)
  obtain ⟨hxκ, hxall⟩ := mem_intersectionWithin.mp hx
  have hFn (n : V) (hn : n ∈ (ω : V)) : F ‘ n ∈ κ ^ κ :=
    range_subset_of_mem_function hF _ (value_mem_range hF hn)
  have hvDef : ℒₛₑₜ-function₁[V] (fun n ↦ (F ‘ n) ‘ x) := by zdef
  have hvMap : ∀ n ∈ (ω : V), (F ‘ n) ‘ x ∈ κ :=
    fun n hn ↦ range_subset_of_mem_function (hFn n hn) _ (value_mem_range (hFn n hn) hxκ)
  let v := graphOfDefinable (ω : V) κ (fun n ↦ (F ‘ n) ‘ x) hvDef
  have hv : v ∈ κ ^ (ω : V) := graphOfDefinable_mem_function hvDef hvMap
  have hvv (n : V) (hn : n ∈ (ω : V)) : v ‘ n = (F ‘ n) ‘ x := value_graphOfDefinable hvDef hvMap hn
  have : IsNonempty (range v) := ⟨v ‘ 0, value_mem_range hv zero_mem_ω⟩
  have hmin : ⋂ˢ range v ∈ range v := IsOrdinal.sInter_mem
    fun y hy ↦ hκ.1.of_mem (range_subset_of_mem_function hv y hy)
  obtain ⟨n, hnv⟩ := mem_range_iff.mp hmin
  have hnω := (mem_of_mem_functions hv hnv).1
  have he := value_eq_of_kpair_mem hv hnv
  have hlt : v ‘ (succ n) ∈ v ‘ n := by
    rw [hvv _ (ω_succ_closed hnω), hvv _ hnω]
    exact (mem_ordinalComparisonSet.mp (hxall _ (mem_range_of_kpair_mem
      (kpair_mem_graphOfDefinable_iff.mpr ⟨hnω, hdesc n hnω, rfl⟩)))).2
  have hsub : ⋂ˢ range v ⊆ v ‘ (succ n) :=
    sInter_subset_of_mem_of_nonempty (value_mem_range hv (ω_succ_closed hnω))
  exact mem_irrefl _ (hsub _ (he ▸ hlt))

/-- Every nonempty family of self-maps has a minimal member under ultrafilter comparison. -/
theorem exists_ultrafilter_minimal_function {U κ H : V} (hAC : HasChoice V)
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ)
    (hc : IsCardinalCompleteFilterOn U κ κ) (hH : H ⊆ κ ^ κ) (hne : IsNonempty H) :
    ∃ f ∈ H, ∀ g ∈ H, ordinalComparisonSet g f κ ∉ U := by
  by_contra hmin
  have hnext : ∀ f ∈ H, ∃ g ∈ H, ordinalComparisonSet g f κ ∈ U := fun f hf ↦ by
    by_contra hh
    exact hmin ⟨f, hf, fun g hg hgf ↦ hh ⟨g, hg, hgf⟩⟩
  obtain ⟨q, hq, hqs⟩ := hAC.select_definable_relation H H
    (fun f g ↦ ordinalComparisonSet g f κ ∈ U) (by zdef) hnext
  obtain ⟨f, hf⟩ := hne
  obtain ⟨F, hF, _, hstep⟩ := exists_bounded_omega_iteration (fun f ↦ q ‘ f)
    (by zdef) hf fun _ hg ↦ range_subset_of_mem_function hq _ (value_mem_range hq hg)
  refine no_ultrafilter_function_descent hAC hκ hω hc
    (mem_function_of_mem_function_of_subset hF hH) fun n hn ↦ ?_
  rw [hstep n hn]
  exact hqs _ (range_subset_of_mem_function hF _ (value_mem_range hF hn))

/-- Points where `f ‘ x > β`. -/
noncomputable def ordinalFunctionTail (f κ β : V) : V := sep κ (fun x ↦ β ∈ f ‘ x) (by zdef)

@[simp] theorem mem_ordinalFunctionTail {f κ β x : V} :
    x ∈ ordinalFunctionTail f κ β ↔ x ∈ κ ∧ β ∈ f ‘ x := mem_sep_iff

instance ordinalFunctionTail.definable : ℒₛₑₜ-function₃[V] ordinalFunctionTail := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A f κ β ↦ ∀ x, x ∈ A ↔ x ∈ κ ∧ β ∈ f ‘ x) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = ordinalFunctionTail (v 1) (v 2) (v 3) ↔ _
  simp only [ordinalFunctionTail, mem_ext_iff, mem_sep_iff]

def IsUnboundedModulo (f U κ : V) : Prop :=
  f ∈ κ ^ κ ∧ ∀ β ∈ κ, ordinalFunctionTail f κ β ∈ U

instance IsUnboundedModulo.definable : ℒₛₑₜ-relation₃[V] IsUnboundedModulo := by
  unfold IsUnboundedModulo
  zdef

/-- A function bounded on an ultrafilter member is constant on a member. -/
theorem IsUltrafilterOn.constant_of_not_unbounded {U κ f : V}
    (hU : IsUltrafilterOn U κ) (hc : IsCardinalCompleteFilterOn U κ κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hAC : HasChoice V)
    (hf : f ∈ κ ^ κ) (hn : ¬ IsUnboundedModulo f U κ) :
    ∃ β ∈ κ, functionLevelSet f κ β ∈ U := by
  have hex : ∃ β ∈ κ, ordinalFunctionTail f κ β ∉ U := by
    by_contra hh
    push Not at hh
    exact hn ⟨hf, hh⟩
  obtain ⟨β, hβ, htail⟩ := hex
  have hsβ := (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω).succ_mem hβ
  have hsκ : succ β ⊆ κ := hκ.1.transitive _ hsβ
  by_contra hno
  push Not at hno
  have hqDef : ℒₛₑₜ-function₁[V] (fun γ ↦ κ \ functionLevelSet f κ γ) := by zdef
  have hqMap : ∀ γ ∈ succ β, κ \ functionLevelSet f κ γ ∈ U := fun γ hγ ↦
    (hU.complement_mem_iff (show functionLevelSet f κ γ ⊆ κ from sep_subset)).mpr
      (hno γ (hsκ γ hγ))
  let q := graphOfDefinable (succ β) U (fun γ ↦ κ \ functionLevelSet f κ γ) hqDef
  have hq : q ∈ U ^ succ β := graphOfDefinable_mem_function hqDef hqMap
  have hle := hAC.range_cardLE hq
  have hsk := cardLE_of_subset hsκ
  have hi := hc.2 (range q) (range_subset_of_mem_function hq)
    ⟨hle.trans hsk, fun hh ↦ hκ.2 _ hsβ ⟨hsk, hh.trans hle⟩⟩
  have ht := (hU.complement_mem_iff (show ordinalFunctionTail f κ β ⊆ κ from sep_subset)).mpr htail
  obtain ⟨x, hx⟩ := hU.1.member_nonempty (hU.1.inter_mem _ hi _ ht)
  obtain ⟨hxi, hxt⟩ := mem_inter_iff.mp hx
  obtain ⟨hxκ, hxall⟩ := mem_intersectionWithin.mp hxi
  have hvκ := range_subset_of_mem_function hf _ (value_mem_range hf hxκ)
  have hvβ : f ‘ x ∈ succ β := by
    by_contra hh
    have hbv := (ordinal_not_mem_succ_iff (hκ.1.of_mem hvκ) (hκ.1.of_mem hβ)).mp hh
    exact (mem_sdiff_iff.mp hxt).2 (mem_ordinalFunctionTail.mpr ⟨hxκ, hbv⟩)
  have hh := hxall _ (mem_range_of_kpair_mem
    (kpair_mem_graphOfDefinable_iff.mpr ⟨hvβ, hqMap _ hvβ, rfl⟩))
  exact (mem_sdiff_iff.mp hh).2 (mem_functionLevelSet.mpr ⟨hxκ, rfl⟩)

theorem IsUltrafilterOn.identity_unbounded {U κ : V}
    (hU : IsUltrafilterOn U κ) (hc : IsCardinalCompleteFilterOn U κ κ)
    (hnp : ¬ IsPrincipalFilterOn U κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ⊆ κ) (hAC : HasChoice V) : IsUnboundedModulo (identity κ) U κ := by
  refine ⟨identity_mem_function κ, fun β hβ ↦ ?_⟩
  have hsβ := (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω).succ_mem hβ
  have hsub := hκ.1.transitive _ hsβ
  have hle := cardLE_of_subset hsub
  have ht := hU.small_complement_mem hc hnp hAC hsub ⟨hle, fun hh ↦ hκ.2 _ hsβ ⟨hle, hh⟩⟩
  have he : ordinalFunctionTail (identity κ) κ β = κ \ succ β := by
    ext x
    simp only [mem_ordinalFunctionTail, mem_sdiff_iff]
    constructor
    · rintro ⟨hx, hh⟩
      have hv : (identity κ) ‘ x = x :=
        value_eq_of_kpair_mem (identity_mem_function κ) (kpair_mem_identity_iff.mpr ⟨hx, rfl⟩)
      rw [hv] at hh
      exact ⟨hx, (ordinal_not_mem_succ_iff (hκ.1.of_mem hx) (hκ.1.of_mem hβ)).mpr hh⟩
    · rintro ⟨hx, hh⟩
      have hv : (identity κ) ‘ x = x :=
        value_eq_of_kpair_mem (identity_mem_function κ) (kpair_mem_identity_iff.mpr ⟨hx, rfl⟩)
      exact ⟨hx, hv.symm ▸ (ordinal_not_mem_succ_iff (hκ.1.of_mem hx) (hκ.1.of_mem hβ)).mp hh⟩
  exact he.symm ▸ ht

/-- Normalize a nonprincipal `κ`-complete ultrafilter by pushing forward along a minimal
unbounded self-map. -/
theorem IsUltrafilterOn.exists_normal_pushforward {U κ : V}
    (hU : IsUltrafilterOn U κ) (hc : IsCardinalCompleteFilterOn U κ κ)
    (hnp : ¬ IsPrincipalFilterOn U κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ∈ κ) (hAC : HasChoice V) :
    ∃ f ∈ κ ^ κ, IsUltrafilterOn (filterPushforward U f κ κ) κ ∧
      ¬ IsPrincipalFilterOn (filterPushforward U f κ κ) κ ∧
      IsCardinalCompleteFilterOn (filterPushforward U f κ κ) κ κ ∧
      IsNormalFilterOn (filterPushforward U f κ κ) κ := by
  have hωsub := hκ.1.transitive _ hω
  have hzero : (0 : V) ∈ κ := hωsub _ zero_mem_ω
  let H := sep (κ ^ κ) (fun f ↦ IsUnboundedModulo f U κ) (by zdef)
  have hne : IsNonempty H := ⟨identity κ, mem_sep_iff.mpr
    ⟨identity_mem_function κ, hU.identity_unbounded hc hnp hκ hωsub hAC⟩⟩
  obtain ⟨f, hfH, hmin⟩ := exists_ultrafilter_minimal_function hAC hκ hω hc
    (show H ⊆ κ ^ κ from sep_subset) hne
  obtain ⟨hf, hfu⟩ := mem_sep_iff.mp hfH
  let W := filterPushforward U f κ κ
  have hW : IsUltrafilterOn W κ := hU.pushforward hf
  have hWnp : ¬ IsPrincipalFilterOn W κ := by
    refine hU.pushforward_nonprincipal hf fun β hβ hsing ↦ ?_
    obtain ⟨x, hx⟩ := hU.1.member_nonempty (hU.1.inter_mem _ hsing _ (hfu.2 β hβ))
    obtain ⟨hxs, hxt⟩ := mem_inter_iff.mp hx
    have he := mem_singleton_iff.mp (mem_filterPreimage.mp hxs).2
    exact mem_irrefl β (he ▸ (mem_ordinalFunctionTail.mp hxt).2)
  refine ⟨f, hf, hW, hWnp, hU.pushforward_cardinalComplete hc hf hAC, ?_⟩
  refine hW.isNormal_of_pressingDown hκ.1 fun S hS r hr ↦ ?_
  have hA : filterPreimage f κ S ∈ U := (mem_filterPushforward.mp hS).2
  have hgDef : ℒₛₑₜ-function₁[V] (fun i ↦ productClamp κ (r ‘ (f ‘ i))) := by zdef
  have hgMap : ∀ i ∈ κ, productClamp κ (r ‘ (f ‘ i)) ∈ κ := fun _ _ ↦ productClamp_mem hzero
  let g := graphOfDefinable κ κ (fun i ↦ productClamp κ (r ‘ (f ‘ i))) hgDef
  have hg : g ∈ κ ^ κ := graphOfDefinable_mem_function hgDef hgMap
  have hgv (i : V) (hi : i ∈ filterPreimage f κ S) : g ‘ i = r ‘ (f ‘ i) := by
    obtain ⟨hiκ, hfiS⟩ := mem_filterPreimage.mp hi
    have hrval := range_subset_of_mem_function hr.1 _ (value_mem_range hr.1 hfiS)
    rw [value_graphOfDefinable hgDef hgMap hiκ, productClamp_of_mem hrval]
  have hgf : ordinalComparisonSet g f κ ∈ U := by
    refine hU.1.upward _ hA _ (fun i hi ↦ ?_) fun _ hi ↦ (mem_ordinalComparisonSet.mp hi).1
    obtain ⟨hiκ, hfiS⟩ := mem_filterPreimage.mp hi
    exact mem_ordinalComparisonSet.mpr ⟨hiκ,
      (hgv i (mem_filterPreimage.mpr ⟨hiκ, hfiS⟩)).symm ▸ hr.2 _ hfiS⟩
  have hgn : ¬ IsUnboundedModulo g U κ :=
    fun hgu ↦ hmin g (mem_sep_iff.mpr ⟨hg, hgu⟩) hgf
  obtain ⟨β, hβ, hlevel⟩ := hU.constant_of_not_unbounded hc hκ hωsub hAC hg hgn
  refine ⟨β, hβ, mem_filterPushforward.mpr ⟨subset_trans sep_subset (hW.1.subset_space S hS), ?_⟩⟩
  refine hU.1.upward _ (hU.1.inter_mem _ hA _ hlevel) _ (fun i hi ↦ ?_)
    fun _ hi ↦ (mem_filterPreimage.mp hi).1
  obtain ⟨hiA, hiL⟩ := mem_inter_iff.mp hi
  obtain ⟨hiκ, hfiS⟩ := mem_filterPreimage.mp hiA
  exact mem_filterPreimage.mpr ⟨hiκ, mem_functionLevelSet.mpr
    ⟨hfiS, (hgv i hiA).symm.trans (mem_functionLevelSet.mp hiL).2⟩⟩

theorem IsMeasurableCardinal.exists_normal_ultrafilter {κ : V}
    (h : IsMeasurableCardinal κ) (hAC : HasChoice V) :
    ∃ W, IsUltrafilterOn W κ ∧ ¬ IsPrincipalFilterOn W κ ∧
      IsCardinalCompleteFilterOn W κ κ ∧ IsNormalFilterOn W κ := by
  obtain ⟨U, hU, hnp, hc⟩ := h.2.2
  obtain ⟨f, _, hw⟩ := hU.exists_normal_pushforward hc hnp h.1 h.2.1 hAC
  exact ⟨filterPushforward U f κ κ, hw⟩

/-! ### Measurable cardinals are Mahlo -/

/-- A normal measure cannot contain a family of ordinals with cofinal sequences of a fixed small
length. -/
theorem IsNormalFilterOn.no_fixed_cofinal_matrix {U κ S μ F : V}
    (hn : IsNormalFilterOn U κ) (hU : IsUltrafilterOn U κ)
    (hc : IsCardinalCompleteFilterOn U κ κ) (hnp : ¬ IsPrincipalFilterOn U κ)
    (hκ : IsCardinal κ) (hAC : HasChoice V) (hμ : μ ∈ κ) (hS : S ∈ U)
    (hF : F ∈ (κ ^ μ) ^ S) (hcf : ∀ x ∈ S, IsCofinalFunction (F ‘ x) μ x) : False := by
  have hSκ := hU.1.subset_space S hS
  have hex : ∀ i ∈ μ, ∃ A ∈ U, A ⊆ S ∧
      ∃ β ∈ κ, ∀ x ∈ A, (F ‘ x) ‘ i = β := by
    intro i hi
    have hgDef : ℒₛₑₜ-function₁[V] (fun x ↦ (F ‘ x) ‘ i) := by zdef
    have hgMap : ∀ x ∈ S, (F ‘ x) ‘ i ∈ κ := fun x hx ↦
      hκ.1.transitive x (hSκ x hx) _
        (range_subset_of_mem_function (hcf x hx).1.1 _ (value_mem_range (hcf x hx).1.1 hi))
    let g := graphOfDefinable S κ (fun x ↦ (F ‘ x) ‘ i) hgDef
    have hg : g ∈ κ ^ S := graphOfDefinable_mem_function hgDef hgMap
    have hgv (x : V) (hx : x ∈ S) : g ‘ x = (F ‘ x) ‘ i := value_graphOfDefinable hgDef hgMap hx
    obtain ⟨β, hβ, hlevel⟩ := hn.pressingDown_ultrafilter hU hS
      ⟨hg, fun x hx ↦ (hgv x hx).symm ▸
        range_subset_of_mem_function (hcf x hx).1.1 _ (value_mem_range (hcf x hx).1.1 hi)⟩
    exact ⟨functionLevelSet g S β, hlevel, sep_subset, β, hβ,
      fun x hx ↦ (hgv x (mem_functionLevelSet.mp hx).1).symm.trans
        (mem_functionLevelSet.mp hx).2⟩
  obtain ⟨D, hD, hDs⟩ := hAC.select_definable_relation μ U
    (fun i A ↦ A ⊆ S ∧ ∃ β ∈ κ, ∀ x ∈ A, (F ‘ x) ‘ i = β) (by zdef) hex
  have hle := hAC.range_cardLE hD
  have hmκ := cardLE_of_subset (hκ.1.transitive _ hμ)
  have hiU := hc.2 (range D) (range_subset_of_mem_function hD)
    ⟨hle.trans hmκ, fun hh ↦ hκ.2 μ hμ ⟨hmκ, hh.trans hle⟩⟩
  let J := S ∩ intersectionWithin κ (range D)
  have hJ : J ∈ U := hU.1.inter_mem _ hS _ hiU
  obtain ⟨x, hx⟩ := hU.1.member_nonempty hJ
  have hxS := (mem_inter_iff.mp hx).1
  have hFn (y : V) (hy : y ∈ S) : F ‘ y ∈ κ ^ μ :=
    range_subset_of_mem_function hF _ (value_mem_range hF hy)
  have hsingle : J ⊆ ({x} : V) := by
    intro y hy
    have hyS := (mem_inter_iff.mp hy).1
    have heval (i : V) (hi : i ∈ μ) : (F ‘ y) ‘ i = (F ‘ x) ‘ i := by
      obtain ⟨_, _, _, hconst⟩ := hDs i hi
      have hxD := (mem_intersectionWithin.mp (mem_inter_iff.mp hx).2).2 _ (value_mem_range hD hi)
      have hyD := (mem_intersectionWithin.mp (mem_inter_iff.mp hy).2).2 _ (value_mem_range hD hi)
      exact (hconst y hyD).trans (hconst x hxD).symm
    have hxy : F ‘ y = F ‘ x := by
      apply function_ext (hFn y hyS) (hFn x hxS)
      intro i hi z _ hiz
      obtain ⟨t, _, hit⟩ := exists_of_mem_function (hFn x hxS) i hi
      have hzt : z = t := (value_eq_of_kpair_mem (hFn y hyS) hiz).symm.trans
        ((heval i hi).trans (value_eq_of_kpair_mem (hFn x hxS) hit))
      exact hzt.symm ▸ hit
    apply mem_singleton_iff.mpr
    calc
      y = ⋃ˢ range (F ‘ y) := (hcf y hyS).2.2.symm
      _ = ⋃ˢ range (F ‘ x) := by rw [hxy]
      _ = x := (hcf x hxS).2.2
  have hsing := hU.1.upward _ hJ ({x} : V) hsingle
    fun _ hz ↦ (mem_singleton_iff.mp hz).symm ▸ hSκ x hxS
  exact hnp (hU.isPrincipal_iff_singleton_mem.mpr ⟨x, hSκ x hxS, hsing⟩)

theorem IsUltrafilterOn.containsFinalSegments_of_cardinalComplete {U κ : V}
    (hU : IsUltrafilterOn U κ) (hc : IsCardinalCompleteFilterOn U κ κ)
    (hnp : ¬ IsPrincipalFilterOn U κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ⊆ κ) (hAC : HasChoice V) : ContainsFinalSegments U κ := by
  intro i hi
  have hsi := (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω).succ_mem hi
  have hs := hκ.1.transitive _ hsi
  have hle := cardLE_of_subset hs
  exact hU.small_complement_mem hc hnp hAC hs ⟨hle, fun hh ↦ hκ.2 _ hsi ⟨hle, hh⟩⟩

/-- A normal nonprincipal `κ`-complete ultrafilter concentrates on regular cardinals. -/
theorem IsNormalFilterOn.regularCardinals_mem {U κ : V}
    (hn : IsNormalFilterOn U κ) (hU : IsUltrafilterOn U κ)
    (hc : IsCardinalCompleteFilterOn U κ κ) (hnp : ¬ IsPrincipalFilterOn U κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hAC : HasChoice V) :
    regularCardinalsBelow κ ∈ U := by
  have ht := hU.containsFinalSegments_of_cardinalComplete hc hnp hκ hω hAC
  have hlimU := hn.limitOrdinals_mem ht (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω)
  by_contra hnot
  have hcomp := (hU.complement_mem_iff (show regularCardinalsBelow κ ⊆ κ from sep_subset)).mpr hnot
  let S := limitOrdinalsBelow κ ∩ (κ \ regularCardinalsBelow κ)
  have hS : S ∈ U := hU.1.inter_mem _ hlimU _ hcomp
  have hSκ := hU.1.subset_space S hS
  have hlim (x : V) (hx : x ∈ S) : IsLimitOrdinal x :=
    (mem_limitOrdinalsBelow.mp (mem_inter_iff.mp hx).1).2
  have hcf (x : V) (hx : x ∈ S) : cofinality x ∈ x := by
    have hcard := cofinality_isCardinal (hlim x hx)
    have : IsOrdinal (cofinality x) := hcard.1
    have : IsOrdinal x := (hlim x hx).1
    rcases IsOrdinal.subset_iff.mp (cofinality_subset (hlim x hx)) with he | hm
    · exact ((mem_sdiff_iff.mp (mem_inter_iff.mp hx).2).2
        (mem_regularCardinalsBelow.mpr ⟨hSκ x hx, he ▸ hcard, he⟩)).elim
    · exact hm
  have hgDef : ℒₛₑₜ-function₁[V] (fun x ↦ cofinality x) := by zdef
  have hgMap : ∀ x ∈ S, cofinality x ∈ κ := fun x hx ↦ hκ.1.transitive x (hSκ x hx) _ (hcf x hx)
  let g := graphOfDefinable S κ cofinality hgDef
  have hg : g ∈ κ ^ S := graphOfDefinable_mem_function hgDef hgMap
  have hgv (x : V) (hx : x ∈ S) : g ‘ x = cofinality x := value_graphOfDefinable hgDef hgMap hx
  obtain ⟨μ, hμ, hT⟩ := hn.pressingDown_ultrafilter hU hS
    ⟨hg, fun x hx ↦ (hgv x hx).symm ▸ hcf x hx⟩
  let T := functionLevelSet g S μ
  have hTS : T ⊆ S := sep_subset
  have hTcf (x : V) (hx : x ∈ T) : cofinality x = μ :=
    (hgv x (hTS x hx)).symm.trans (mem_functionLevelSet.mp hx).2
  obtain ⟨F, hF, hFc⟩ := exists_fixed_cofinal_matrix hAC hκ.1 (subset_trans hTS hSκ)
    (fun x hx ↦ hlim x (hTS x hx)) hTcf
  exact hn.no_fixed_cofinal_matrix hU hc hnp hκ hAC hμ hT hF hFc

theorem IsNormalFilterOn.member_stationary {U κ A : V}
    (hn : IsNormalFilterOn U κ) (ht : ContainsFinalSegments U κ)
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hA : A ∈ U) : IsStationaryInOrdinal A κ :=
  ⟨hκ.1, hn.2.1.subset_space A hA, fun _ hC ↦
    hn.2.1.member_nonempty (hn.2.1.inter_mem _ hA _ (hn.club_mem ht hκ hr hω hC))⟩

theorem IsMeasurableCardinal.regularCardinals_stationary {κ : V}
    (h : IsMeasurableCardinal κ) (hAC : HasChoice V) :
    IsStationaryInOrdinal (regularCardinalsBelow κ) κ := by
  obtain ⟨U, hU, hnp, hc, hn⟩ := h.exists_normal_ultrafilter hAC
  have hωsub := h.1.1.transitive _ h.2.1
  exact hn.member_stationary
    (hU.containsFinalSegments_of_cardinalComplete hc hnp h.1 hωsub hAC)
    h.1 (h.isRegular hAC) h.2.1 (hn.regularCardinals_mem hU hc hnp h.1 hωsub hAC)

/-- In `ZFC` every measurable cardinal is Mahlo. -/
theorem IsMeasurableCardinal.isMahlo {κ : V} (h : IsMeasurableCardinal κ)
    (hAC : HasChoice V) : IsMahlo κ :=
  ⟨h.isStrongLimitCardinal hAC, h.1, h.isRegular hAC, h.2.1, h.regularCardinals_stationary hAC⟩

/-! ### Finite homogeneity and Ramsey property -/

/-- A coloring of a filter member with fewer than `κ` colors has a fiber in a `κ`-complete
ultrafilter. -/
theorem IsUltrafilterOn.small_coloring_fiber {U κ S C f : V}
    (hU : IsUltrafilterOn U κ) (hc : IsCardinalCompleteFilterOn U κ κ)
    (hAC : HasChoice V) (hS : S ∈ U) (hC : C <# κ) (hf : f ∈ C ^ S) :
    ∃ c ∈ C, functionLevelSet f S c ∈ U := by
  by_contra hn
  push Not at hn
  have hSκ := hU.1.subset_space S hS
  have hDdef : ℒₛₑₜ-function₁[V] (fun c ↦ κ \ functionLevelSet f S c) := by zdef
  have hDmap : ∀ c ∈ C, κ \ functionLevelSet f S c ∈ U := fun c hc ↦
    (hU.complement_mem_iff (subset_trans sep_subset hSκ)).mpr (hn c hc)
  let D := graphOfDefinable C U (fun c ↦ κ \ functionLevelSet f S c) hDdef
  have hD : D ∈ U ^ C := graphOfDefinable_mem_function hDdef hDmap
  have hle := hAC.range_cardLE hD
  have hi := hc.2 (range D) (range_subset_of_mem_function hD)
    ⟨hle.trans hC.1, fun hh ↦ hC.2 (hh.trans hle)⟩
  obtain ⟨x, hx⟩ := hU.1.member_nonempty (hU.1.inter_mem _ hS _ hi)
  obtain ⟨hxS, hxI⟩ := mem_inter_iff.mp hx
  have hfx := range_subset_of_mem_function hf _ (value_mem_range hf hxS)
  have hh := (mem_intersectionWithin.mp hxI).2 _ (mem_range_of_kpair_mem
    (kpair_mem_graphOfDefinable_iff.mpr ⟨hfx, hDmap _ hfx, rfl⟩))
  exact (mem_sdiff_iff.mp hh).2 (mem_functionLevelSet.mpr ⟨hxS, rfl⟩)

/-- Split off the least point of a finite nonempty subset of an ordinal. -/
theorem finite_ordinal_subset_split_first {q κ n : V} (hκ : IsOrdinal κ)
    (hqκ : q ⊆ κ) (hq : q ≋ succ n) :
    ∃ x ∈ q, ∃ s, s ⊆ q ∧ (∀ y ∈ s, x ∈ y) ∧ s ≋ n ∧ q = insert x s := by
  have : IsNonempty q := by
    obtain ⟨e, he, _⟩ := hq.ge
    obtain ⟨x, hx, _⟩ := exists_of_mem_function he n (mem_succ_self n)
    exact ⟨x, hx⟩
  let x := ⋂ˢ q
  have hx : x ∈ q := IsOrdinal.sInter_mem fun y hy ↦ hκ.of_mem (hqκ y hy)
  refine ⟨x, hx, q \ {x}, fun _ hy ↦ (mem_sdiff_iff.mp hy).1, fun y hy ↦ ?_,
    sdiff_singleton_cardEQ_of_finite_succ hq hx, ?_⟩
  · have hyq := (mem_sdiff_iff.mp hy).1
    have : IsOrdinal x := hκ.of_mem (hqκ x hx)
    have : IsOrdinal y := hκ.of_mem (hqκ y hyq)
    rcases IsOrdinal.subset_iff.mp (sInter_subset_of_mem_of_nonempty hyq) with he | hm
    · exact ((mem_sdiff_iff.mp hy).2 (mem_singleton_iff.mpr he.symm)).elim
    · exact hm
  · ext y
    simp only [mem_insert, mem_sdiff_iff, mem_singleton_iff]
    constructor
    · intro hy
      by_cases he : y = x
      · exact Or.inl he
      · exact Or.inr ⟨hy, he⟩
    · rintro (rfl | hy)
      · exact hx
      · exact hy.1

/-- Each finite arity has a homogeneous member of a normal measure. -/
theorem IsNormalFilterOn.finite_homogeneous_member {U κ C : V}
    (hN : IsNormalFilterOn U κ) (hU : IsUltrafilterOn U κ)
    (hc : IsCardinalCompleteFilterOn U κ κ) (hκ : IsCardinal κ)
    (hAC : HasChoice V) (hC : C <# κ) :
    ∀ n ∈ (ω : V), ∀ f ∈ C ^ finiteSubsets κ,
      ∃ H ∈ U, ∃ c ∈ C, ∀ s ∈ subsetsOfCardinality H n, f ‘ s = c := by
  apply naturalNumber_induction
    (P := fun n ↦ ∀ f ∈ C ^ finiteSubsets κ,
      ∃ H ∈ U, ∃ c ∈ C, ∀ s ∈ subsetsOfCardinality H n, f ‘ s = c) (by zdef)
  · intro f hf
    have he : (∅ : V) ∈ finiteSubsets κ := mem_finiteSubsets.mpr
      ⟨empty_subset _, by simpa only [zero_def] using (IsFinite.of_mem_ω (V := V) zero_mem_ω)⟩
    refine ⟨κ, hU.1.space_mem, f ‘ ∅,
      range_subset_of_mem_function hf _ (value_mem_range hf he), fun s hs ↦ ?_⟩
    have hz : s = ∅ := subset_empty_iff_eq_empty.mp fun x hx ↦ by
      obtain ⟨e, he, _⟩ := (mem_subsetsOfCardinality.mp hs).2.le
      obtain ⟨_, hy, _⟩ := exists_of_mem_function he x hx
      exact (not_mem_empty (by simpa only [zero_def] using hy)).elim
    rw [hz]
  · intro n hn ih f hf
    have hshift : ∀ x ∈ κ, ∃ A ∈ U, ∃ c ∈ C,
        ∀ s ∈ subsetsOfCardinality A n, f ‘ (insert x s) = c := by
      intro x hx
      have hins (s : V) (hs : s ∈ finiteSubsets κ) : insert x s ∈ finiteSubsets κ := by
        obtain ⟨hsκ, hsfin⟩ := mem_finiteSubsets.mp hs
        exact mem_finiteSubsets.mpr ⟨fun _ hy ↦ (mem_insert.mp hy).elim
          (fun he ↦ he.symm ▸ hx) (hsκ _), (IsFinite.singleton x).union hsfin⟩
      have hgDef : ℒₛₑₜ-function₁[V] (fun s ↦ f ‘ (insert x s)) := by zdef
      have hgMap : ∀ s ∈ finiteSubsets κ, f ‘ (insert x s) ∈ C :=
        fun s hs ↦ range_subset_of_mem_function hf _ (value_mem_range hf (hins s hs))
      let g := graphOfDefinable (finiteSubsets κ) C (fun s ↦ f ‘ (insert x s)) hgDef
      have hg : g ∈ C ^ finiteSubsets κ := graphOfDefinable_mem_function hgDef hgMap
      obtain ⟨A, hA, c, hcC, hhom⟩ := ih g hg
      refine ⟨A, hA, c, hcC, fun s hs ↦ ?_⟩
      have hsfin := sizedSubsets_subset_finiteSubsets hn
        s (subsetsOfCardinality_mono (hU.1.subset_space A hA) s hs)
      exact (value_graphOfDefinable hgDef hgMap hsfin).symm.trans (hhom s hs)
    obtain ⟨D, hD, hDs⟩ := hAC.select_definable_relation κ U
      (fun x A ↦ ∃ c ∈ C, ∀ s ∈ subsetsOfCardinality A n, f ‘ (insert x s) = c)
      (by zdef) hshift
    obtain ⟨q, hq, hqs⟩ := hAC.select_definable_relation κ C
      (fun x c ↦ ∀ s ∈ subsetsOfCardinality (D ‘ x) n, f ‘ (insert x s) = c)
      (by zdef) hDs
    obtain ⟨c, hcC, hB⟩ := hU.small_coloring_fiber hc hAC hU.1.space_mem hC hq
    let H := diagonalIntersection D κ ∩ functionLevelSet q κ c
    have hH : H ∈ U := hU.1.inter_mem _ (hN.2.2 D hD) _ hB
    have hHκ := hU.1.subset_space H hH
    refine ⟨H, hH, c, hcC, fun t ht ↦ ?_⟩
    obtain ⟨htH, htn⟩ := mem_subsetsOfCardinality.mp ht
    obtain ⟨x, hxt, s, hst, hafter, hsn, hts⟩ :=
      finite_ordinal_subset_split_first hκ.1 (subset_trans htH hHκ) htn
    have hxH := htH x hxt
    have hxκ := hHκ x hxH
    have hsD : s ⊆ D ‘ x := fun y hy ↦
      (mem_diagonalIntersection.mp (mem_inter_iff.mp (htH y (hst y hy))).1).2 x (hafter y hy)
    rw [hts]
    exact (hqs x hxκ s (mem_subsetsOfCardinality.mpr ⟨hsD, hsn⟩)).trans
      (mem_functionLevelSet.mp (mem_inter_iff.mp hxH).2).2

/-- Simultaneous homogeneity for all finite sizes on a single measure-one set. -/
theorem IsNormalFilterOn.simultaneous_finite_homogeneous_member {U κ C f : V}
    (hN : IsNormalFilterOn U κ) (hU : IsUltrafilterOn U κ)
    (hc : IsCardinalCompleteFilterOn U κ κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ∈ κ) (hAC : HasChoice V) (hC : C <# κ)
    (hf : f ∈ C ^ finiteSubsets κ) :
    ∃ H ∈ U, ∀ n ∈ (ω : V), ∃ c ∈ C,
      ∀ s ∈ subsetsOfCardinality H n, f ‘ s = c := by
  obtain ⟨D, hD, hDs⟩ := hAC.select_definable_relation ω U
    (fun n H ↦ ∃ c ∈ C, ∀ s ∈ subsetsOfCardinality H n, f ‘ s = c)
    (by zdef) fun n hn ↦ hN.finite_homogeneous_member hU hc hκ hAC hC n hn f hf
  have hle := hAC.range_cardLE hD
  have hwκ := cardLE_of_subset (hκ.1.transitive _ hω)
  have hI := hc.2 (range D) (range_subset_of_mem_function hD)
    ⟨hle.trans hwκ, fun hh ↦ hκ.2 ω hω ⟨hwκ, hh.trans hle⟩⟩
  refine ⟨intersectionWithin κ (range D), hI, fun n hn ↦ ?_⟩
  obtain ⟨c, hcC, hhom⟩ := hDs n hn
  exact ⟨c, hcC, fun s hs ↦ hhom s (subsetsOfCardinality_mono
    (fun _ hx ↦ (mem_intersectionWithin.mp hx).2 _ (value_mem_range hD hn)) s hs)⟩

/-- A partition of all finite subsets into fewer than `κ` blocks is homogeneous at each finite
size on one member of the normal measure. -/
theorem IsNormalFilterOn.finite_partition_member {U κ P : V}
    (hN : IsNormalFilterOn U κ) (hU : IsUltrafilterOn U κ)
    (hc : IsCardinalCompleteFilterOn U κ κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ∈ κ) (hAC : HasChoice V)
    (hP : IsPartitionOn P (finiteSubsets κ)) (hSmall : P <# κ) :
    ∃ H ∈ U, ∀ n ∈ (ω : V), ∃ B ∈ P, subsetsOfCardinality H n ⊆ B := by
  obtain ⟨f, hf, hfs⟩ := hAC.select_definable_relation (finiteSubsets κ) P
    (fun s B ↦ s ∈ B) (by zdef) fun _ hs ↦ hP.block_of_point hs
  obtain ⟨H, hH, hhom⟩ := hN.simultaneous_finite_homogeneous_member hU hc hκ hω hAC hSmall hf
  refine ⟨H, hH, fun n hn ↦ ?_⟩
  obtain ⟨B, hBP, hB⟩ := hhom n hn
  refine ⟨B, hBP, fun s hs ↦ ?_⟩
  have hsfin := sizedSubsets_subset_finiteSubsets hn s
    (subsetsOfCardinality_mono (hU.1.subset_space H hH) s hs)
  exact (hB s hs) ▸ hfs s hsfin

theorem IsNormalFilterOn.hasRamseyProperty {U κ : V}
    (hN : IsNormalFilterOn U κ) (hU : IsUltrafilterOn U κ)
    (hc : IsCardinalCompleteFilterOn U κ κ) (hnp : ¬ IsPrincipalFilterOn U κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hAC : HasChoice V) : HasRamseyProperty κ := by
  intro R B hcover _
  obtain ⟨f, hf, hfs⟩ := hAC.select_definable_relation (finiteSubsets κ) (2 : V)
    (fun s i ↦ (s ∈ R ∧ i = 0) ∨ (s ∉ R ∧ i = 1)) (by zdef) fun s _ ↦ by
      by_cases hh : s ∈ R
      · exact ⟨0, by simp, Or.inl ⟨hh, rfl⟩⟩
      · exact ⟨1, by simp, Or.inr ⟨hh, rfl⟩⟩
  have hTwo : (2 : V) <# κ := (IsFinite.of_mem_ω two_mem_ω).cardLT_of_omega_subset
    (hκ.1.transitive _ hω)
  obtain ⟨H, hH, hhom⟩ := hN.simultaneous_finite_homogeneous_member hU hc hκ hω hAC hTwo hf
  have hHκ := hU.1.subset_space H hH
  refine ⟨H, hHκ, hU.member_cardEQ_of_cardinalComplete hc hnp hAC hH, fun n hn ↦ ?_⟩
  obtain ⟨a, _, hConst⟩ := hhom n hn
  have hfinite (s : V) (hs : s ∈ subsetsOfCardinality H n) : s ∈ finiteSubsets κ :=
    sizedSubsets_subset_finiteSubsets hn s (subsetsOfCardinality_mono hHκ s hs)
  by_cases ha : a = 0
  · refine Or.inl fun s hs ↦ ?_
    rcases hfs s (hfinite s hs) with ⟨hm, _⟩ | ⟨_, hv1⟩
    · exact hm
    · exact (one_ne_zero (hv1.symm.trans ((hConst s hs).trans ha))).elim
  · refine Or.inr fun s hs ↦ ?_
    have hnot : s ∉ R := by
      rcases hfs s (hfinite s hs) with ⟨_, hv0⟩ | ⟨hh, _⟩
      · exact (ha ((hConst s hs).symm.trans hv0)).elim
      · exact hh
    exact (mem_union_iff.mp (hcover.symm ▸ hfinite s hs)).resolve_left hnot

/-- In `ZFC` every measurable cardinal is Ramsey. -/
theorem IsMeasurableCardinal.isRamsey {κ : V} (h : IsMeasurableCardinal κ)
    (hAC : HasChoice V) : IsRamseyCardinal κ := by
  obtain ⟨U, hU, hnp, hc, hN⟩ := h.exists_normal_ultrafilter hAC
  exact ⟨h.1, h.1.1.transitive _ h.2.1, hN.hasRamseyProperty hU hc hnp h.1 h.2.1 hAC⟩

end FFL.FirstOrder.SetTheory
