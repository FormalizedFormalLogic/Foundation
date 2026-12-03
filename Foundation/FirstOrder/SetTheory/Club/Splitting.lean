module

public import Foundation.FirstOrder.SetTheory.Club.Normal

/-!
# Solovay's Stationary Splitting Theorem

This file proves Solovay's theorem that every stationary subset of a regular uncountable cardinal
`κ` partitions into `κ` pairwise disjoint stationary subsets (`stationary_splitting`). The proof
proceeds by separating the points of regressive cofinality
(`stationary_regressive_cofinality_splitting`, via fixed-cofinality matrices and pressing down)
from the regular points, passing to nonreflecting points
(`stationary_self_cofinality_nonreflection`), and applying Solovay's normal-matrix argument
(`normal_matrix_uniform_coordinate`, `stationary_regular_nonreflecting_splitting`).

## References

- [Jec03, Chapter 8, Theorem 8.10]
- [Sch14, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-! ### Definitions and basic properties over `Z` -/

section SplittingZ

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Points `x ∈ S` where `(F ‘ x) ‘ i` exceeds `b`. -/
noncomputable def cofinalMatrixTail (F S i b : V) : V :=
  sep S (fun x ↦ b ∈ (F ‘ x) ‘ i) (by definability)

@[simp] theorem mem_cofinalMatrixTail {F S i b x : V} :
    x ∈ cofinalMatrixTail F S i b ↔ x ∈ S ∧ b ∈ (F ‘ x) ‘ i := mem_sep_iff

instance cofinalMatrixTail.definable : ℒₛₑₜ-function₄[V] cofinalMatrixTail := by
  have hd : ℒₛₑₜ-relation₅[V] (fun A F S i b ↦
      ∀ x, x ∈ A ↔ x ∈ S ∧ b ∈ (F ‘ x) ‘ i) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = cofinalMatrixTail (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_cofinalMatrixTail]

/-- Points of `S` below `κ` at which the initial segment `S ∩ α` is nonstationary in `α`. -/
noncomputable def nonreflectionPoints (S κ : V) : V :=
  sep κ (fun α ↦ α ∈ S ∧ ¬ IsStationaryInOrdinal (S ∩ α) α) (by definability)

@[simp] theorem mem_nonreflectionPoints {S κ α : V} :
    α ∈ nonreflectionPoints S κ ↔
      α ∈ κ ∧ α ∈ S ∧ ¬ IsStationaryInOrdinal (S ∩ α) α := mem_sep_iff

instance nonreflectionPoints.definable : ℒₛₑₜ-function₂[V] nonreflectionPoints := by
  have hd : ℒₛₑₜ-relation₃[V] (fun A S κ ↦ ∀ α, α ∈ A ↔
      α ∈ κ ∧ α ∈ S ∧ ¬ IsStationaryInOrdinal (S ∩ α) α) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = nonreflectionPoints (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_nonreflectionPoints]

/-- A closed set restricted to one of its limit points is club there. -/
theorem IsClosedInOrdinal.club_initial_segment {C κ α : V}
    (hC : IsClosedInOrdinal C κ) (hακ : α ∈ κ) (hα : IsOrdinalLimitPoint C α) :
    IsClubInOrdinal (C ∩ α) α :=
  ⟨⟨hα.1, fun _ hx ↦ (mem_inter_iff.mp hx).2, fun β hβα hβ ↦
    mem_inter_iff.mpr ⟨hC.2.2 β (hC.1.transitive α hακ β hβα)
      (hβ.mono fun _ hx ↦ (mem_inter_iff.mp hx).1), hβα⟩⟩,
   hα.1, fun _ hx ↦ (mem_inter_iff.mp hx).2, hα.2.2⟩

/-- A `κ`-indexed disjoint stationary partition covering exactly `S`. -/
def IsStationaryPartitionOn (P S κ : V) : Prop :=
  P ∈ (℘ S) ^ κ ∧ (∀ i ∈ κ, IsStationaryInOrdinal (P ‘ i) κ) ∧
    (∀ i ∈ κ, ∀ j ∈ κ, i ≠ j → (P ‘ i) ∩ (P ‘ j) = ∅) ∧ ⋃ˢ range P = S

instance IsStationaryPartitionOn.definable : ℒₛₑₜ-relation₃[V] IsStationaryPartitionOn := by
  unfold IsStationaryPartitionOn; definability

/-- Values `β ∈ κ` whose `g`-fiber in `S` is stationary in `κ`. -/
noncomputable def stationaryLevelValues (g S κ : V) : V :=
  sep κ (fun β ↦ IsStationaryInOrdinal (functionLevelSet g S β) κ) (by definability)

@[simp] theorem mem_stationaryLevelValues {g S κ β : V} :
    β ∈ stationaryLevelValues g S κ ↔
      β ∈ κ ∧ IsStationaryInOrdinal (functionLevelSet g S β) κ := mem_sep_iff

instance stationaryLevelValues.definable : ℒₛₑₜ-function₃[V] stationaryLevelValues := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A g S κ ↦ ∀ β, β ∈ A ↔
      β ∈ κ ∧ IsStationaryInOrdinal (functionLevelSet g S β) κ) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = stationaryLevelValues (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_stationaryLevelValues]

/-- Points `x ∈ S` with `b ∈ g(x)`. -/
noncomputable def regressiveTail (g S b : V) : V :=
  sep S (fun x ↦ b ∈ g ‘ x) (by definability)

@[simp] theorem mem_regressiveTail {g S b x : V} :
    x ∈ regressiveTail g S b ↔ x ∈ S ∧ b ∈ g ‘ x := mem_sep_iff

instance regressiveTail.definable : ℒₛₑₜ-function₃[V] regressiveTail := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A g S b ↦
      ∀ x, x ∈ A ↔ x ∈ S ∧ b ∈ g ‘ x) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = regressiveTail (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_regressiveTail]

/-- Add all leftover points of `S` outside `⋃ˢ range F` to the zeroth piece. -/
noncomputable def completedStationaryPiece (F S i : V) : V :=
  sep S (fun x ↦ x ∈ F ‘ i ∨ (i = 0 ∧ x ∉ ⋃ˢ range F)) (by definability)

@[simp] theorem mem_completedStationaryPiece {F S i x : V} :
    x ∈ completedStationaryPiece F S i ↔
      x ∈ S ∧ (x ∈ F ‘ i ∨ (i = 0 ∧ x ∉ ⋃ˢ range F)) := mem_sep_iff

instance completedStationaryPiece.definable : ℒₛₑₜ-function₃[V] completedStationaryPiece := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A F S i ↦ ∀ x, x ∈ A ↔
      x ∈ S ∧ (x ∈ F ‘ i ∨ (i = 0 ∧ x ∉ ⋃ˢ range F))) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = completedStationaryPiece (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_completedStationaryPiece]

/-- A normal self-map of `α` whose range avoids `S`. -/
def IsNormalAvoidingOn (f α S : V) : Prop :=
  IsNormalOrdinalFunction f α α ∧ ∀ i ∈ α, f ‘ i ∉ S

instance IsNormalAvoidingOn.definable : ℒₛₑₜ-relation₃[V] IsNormalAvoidingOn := by
  unfold IsNormalAvoidingOn; definability

theorem IsNormalAvoidingOn.mem_function {f α S : V} (h : IsNormalAvoidingOn f α S) :
    f ∈ α ^ α := h.1.2.2.1.1

theorem IsNormalAvoidingOn.value_mem {f α S i : V} (h : IsNormalAvoidingOn f α S) (hi : i ∈ α) :
    f ‘ i ∈ α := range_subset_of_mem_function h.mem_function _ (value_mem_range h.mem_function hi)

/-- Column `i` of a normal matrix restricted to rows `α ∈ S` with `i ∈ α` and `b ∈ (F ‘ α) ‘ i`. -/
noncomputable def normalMatrixTail (F S i b : V) : V :=
  sep S (fun α ↦ i ∈ α ∧ b ∈ (F ‘ α) ‘ i) (by definability)

@[simp] theorem mem_normalMatrixTail {F S i b α : V} :
    α ∈ normalMatrixTail F S i b ↔ α ∈ S ∧ i ∈ α ∧ b ∈ (F ‘ α) ‘ i := mem_sep_iff

instance normalMatrixTail.definable : ℒₛₑₜ-function₄[V] normalMatrixTail := by
  have hd : ℒₛₑₜ-relation₅[V] (fun A F S i b ↦ ∀ α, α ∈ A ↔
      α ∈ S ∧ i ∈ α ∧ b ∈ (F ‘ α) ‘ i) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = normalMatrixTail (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_normalMatrixTail]

end SplittingZ

/-! ### Stationary matrices, nonreflection, partitions, and Solovay's splitting over `ZF` -/

section SplittingZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Internal choice for a definable relation with a fixed codomain set. -/
theorem HasChoice.select_definable_relation (hAC : HasChoice V) (X Y : V)
    (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R) (h : ∀ x ∈ X, ∃ y ∈ Y, R x y) :
    ∃ f ∈ Y ^ X, ∀ x ∈ X, R x (f ‘ x) := by
  have : ℒₛₑₜ-relation[V] R := hR
  let W : V → V := fun x ↦ sep Y (R x) (by definability)
  have hWd : ℒₛₑₜ-function₁[V] W := by
    have hd : ℒₛₑₜ-relation[V] (fun A x ↦ ∀ y, y ∈ A ↔ y ∈ Y ∧ R x y) := by definability
    refine hd.of_iff fun v ↦ ?_
    change v 0 = W (v 1) ↔ _
    simp only [mem_ext_iff, W, mem_sep_iff]
  obtain ⟨q, _, hq⟩ := hAC.exists_power_choiceFunction Y
  have hv (x : V) (hx : x ∈ X) : q ‘ (W x) ∈ Y ∧ R x (q ‘ (W x)) := by
    refine mem_sep_iff.mp (hq _ sep_subset ?_)
    obtain ⟨y, hy, hr⟩ := h x hx
    exact ⟨y, mem_sep_iff.mpr ⟨hy, hr⟩⟩
  have hDef : ℒₛₑₜ-function₁[V] (fun x ↦ q ‘ (W x)) := by definability
  let f := graphOfDefinable X Y (fun x ↦ q ‘ (W x)) hDef
  exact ⟨f, graphOfDefinable_mem_function hDef fun x hx ↦ (hv x hx).1, fun x hx ↦
    (value_graphOfDefinable hDef (fun x hx ↦ (hv x hx).1) hx).symm ▸ (hv x hx).2⟩

theorem exists_fixed_cofinal_matrix (hAC : HasChoice V) {S μ κ : V}
    (hκ : IsOrdinal κ) (hS : S ⊆ κ) (hlim : ∀ x ∈ S, IsLimitOrdinal x)
    (hcf : ∀ x ∈ S, cofinality x = μ) :
    ∃ F ∈ (κ ^ μ) ^ S, ∀ x ∈ S, IsCofinalFunction (F ‘ x) μ x := by
  refine hAC.select_definable_relation S (κ ^ μ)
    (fun x g ↦ IsCofinalFunction g μ x) (by definability) fun x hx ↦ ?_
  obtain ⟨g, hg⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal (hlim x hx))
  rw [hcf x hx] at hg
  exact ⟨g, mem_function_of_mem_function_of_subset hg.1.1 (hκ.transitive x (hS x hx)), hg⟩

theorem cofinal_matrix_stationary_tail (hAC : HasChoice V) {F S μ κ b : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) (hμ : μ ∈ κ)
    (hS : IsStationaryInOrdinal S κ) (hAbove : ∀ x ∈ S, μ ∈ x)
    (hF : ∀ x ∈ S, IsCofinalFunction (F ‘ x) μ x) (hb : b ∈ κ) :
    ∃ i ∈ μ, IsStationaryInOrdinal (cofinalMatrixTail F S i b) κ := by
  have hT := hS.above hκ hreg hω hb
  obtain ⟨g, hg, hChoice⟩ := hAC.select_definable_relation (S \ succ b) μ
    (fun x i ↦ b ∈ (F ‘ x) ‘ i) (by definability) fun x hx ↦ by
      obtain ⟨hxs, hn⟩ := mem_sdiff_iff.mp hx
      have hbx : b ∈ x := (ordinal_not_mem_succ_iff (hκ.1.of_mem (hS.2.1 x hxs))
        (hκ.1.of_mem hb)).mp hn
      obtain ⟨y, hy, hby⟩ := mem_sUnion_iff.mp ((hF x hxs).2.2.symm ▸ hbx)
      obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
      exact ⟨i, (mem_of_mem_functions (hF x hxs).1.1 hiy).1,
        (value_eq_of_kpair_mem (hF x hxs).1.1 hiy).symm ▸ hby⟩
  have hgr : IsRegressiveOn g (S \ succ b) κ :=
    ⟨mem_function_of_mem_function_of_subset hg (hκ.1.transitive _ hμ), fun x hx ↦
      (hκ.1.of_mem (hT.2.1 x hx)).transitive μ (hAbove x (mem_sdiff_iff.mp hx).1) _
        (range_subset_of_mem_function hg _ (value_mem_range hg hx))⟩
  obtain ⟨i, _, hiStat⟩ := pressingDown_stationary_level hAC hκ hreg hω hT hgr
  obtain ⟨x, hx, _⟩ := hiStat.exists_above hκ hω hω
  have hiμ : i ∈ μ := (mem_functionLevelSet.mp hx).2 ▸
    range_subset_of_mem_function hg _ (value_mem_range hg (mem_functionLevelSet.mp hx).1)
  refine ⟨i, hiμ, hiStat.mono (fun x hx ↦ ?_)
    fun x hx ↦ hS.2.1 x (mem_cofinalMatrixTail.mp hx).1⟩
  obtain ⟨hxt, he⟩ := mem_functionLevelSet.mp hx
  exact mem_cofinalMatrixTail.mpr ⟨(mem_sdiff_iff.mp hxt).1, he ▸ hChoice x hxt⟩

theorem cofinal_matrix_uniform_coordinate (hAC : HasChoice V) {F S μ κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) (hμ : μ ∈ κ)
    (hS : IsStationaryInOrdinal S κ) (hAbove : ∀ x ∈ S, μ ∈ x)
    (hF : ∀ x ∈ S, IsCofinalFunction (F ‘ x) μ x) :
    ∃ i ∈ μ, ∀ b ∈ κ, IsStationaryInOrdinal (cofinalMatrixTail F S i b) κ := by
  have hK := (isLimitOrdinal_of_isCardinal_of_ω_subset hκ
    (hκ.1.transitive _ hω)).club_self.stationary hκ hreg hω
  have hT := hK.above hκ hreg hω hμ
  obtain ⟨g, hg, hChoice⟩ := hAC.select_definable_relation (κ \ succ μ) μ
    (fun b i ↦ IsStationaryInOrdinal (cofinalMatrixTail F S i b) κ)
    (Language.DefinableRel.comp (P := IsStationaryInOrdinal)
      (Language.DefinableFunction₄.comp (F := cofinalMatrixTail)
        (by definability) (by definability) (by definability) (by definability))
      (by definability))
    fun b hb ↦ cofinal_matrix_stationary_tail hAC hκ hreg hω hμ hS hAbove hF
      (mem_sdiff_iff.mp hb).1
  have hgr : IsRegressiveOn g (κ \ succ μ) κ :=
    ⟨mem_function_of_mem_function_of_subset hg (hκ.1.transitive _ hμ), fun b hb ↦ by
      obtain ⟨hbκ, hn⟩ := mem_sdiff_iff.mp hb
      have hμb : μ ∈ b := (ordinal_not_mem_succ_iff (hκ.1.of_mem hbκ) (hκ.1.of_mem hμ)).mp hn
      exact (hκ.1.of_mem hbκ).transitive μ hμb _
        (range_subset_of_mem_function hg _ (value_mem_range hg (mem_sdiff_iff.mpr ⟨hbκ, hn⟩)))⟩
  obtain ⟨i, _, hiStat⟩ := pressingDown_stationary_level hAC hκ hreg hω hT hgr
  obtain ⟨t, ht, _⟩ := hiStat.exists_above hκ hω hω
  have hiμ : i ∈ μ := (mem_functionLevelSet.mp ht).2 ▸
    range_subset_of_mem_function hg _ (value_mem_range hg (mem_functionLevelSet.mp ht).1)
  refine ⟨i, hiμ, fun b hb ↦ ?_⟩
  obtain ⟨t, ht, hbt⟩ := hiStat.exists_above hκ hω hb
  obtain ⟨htT, he⟩ := mem_functionLevelSet.mp ht
  refine (he ▸ hChoice t htT).mono (fun x hx ↦ ?_)
    fun x hx ↦ hS.2.1 x (mem_cofinalMatrixTail.mp hx).1
  obtain ⟨hxS, htx⟩ := mem_cofinalMatrixTail.mp hx
  have hvx := (hF x hxS).2.1 _ (value_mem_range (hF x hxS).1.1 hiμ)
  exact mem_cofinalMatrixTail.mpr ⟨hxS,
    ((hκ.1.of_mem (hS.2.1 x hxS)).of_mem hvx).transitive t htx b hbt⟩

/-- A stationary set of ordinals with `cf(α) = α` has stationarily many nonreflection points
(in `ZF`). -/
theorem stationary_self_cofinality_nonreflection {S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInOrdinal S κ) (hcf : ∀ α ∈ S, cofinality α = α) :
    IsStationaryInOrdinal (nonreflectionPoints S κ) κ := by
  refine ⟨hκ.1, fun α hα ↦ (mem_nonreflectionPoints.mp hα).1, fun C hC ↦ ?_⟩
  obtain ⟨_, E, hE, hEtail⟩ := mem_clubFilter.mp (mem_nonstationaryIdeal.mp
    (bounded_nonstationary hκ hω hω (subset_refl (succ (ω : V))))).2
  let D := C ∩ E
  have hD : IsClubInOrdinal D κ := hC.inter hE hκ hreg hω
  let H := S ∩ ordinalLimitPoints D κ
  have : IsNonempty H := hS.2.2 _ (hD.2.limitPoints_club hκ hreg hω)
  let α := ⋂ˢ H
  have hαH : α ∈ H := IsOrdinal.sInter_mem (X := H) fun _ hx ↦
    hκ.1.of_mem (mem_ordinalLimitPoints.mp (mem_inter_iff.mp hx).2).1
  have hαS : α ∈ S := (mem_inter_iff.mp hαH).1
  have hακ : α ∈ κ := (mem_ordinalLimitPoints.mp (mem_inter_iff.mp hαH).2).1
  have hαlim : IsOrdinalLimitPoint D α := (mem_ordinalLimitPoints.mp (mem_inter_iff.mp hαH).2).2
  have hαD : α ∈ D := hD.1.2.2 α hακ hαlim
  have hωα : (ω : V) ∈ α := (ordinal_not_mem_succ_iff (hκ.1.of_mem hακ) isCardinal_ω.1).mp
    (mem_sdiff_iff.mp (hEtail α (mem_inter_iff.mp hαD).2)).2
  have hαcard : IsCardinal α := hcf α hαS ▸ cofinality_isCardinal hαlim.isLimitOrdinal
  have hL := (hD.1.club_initial_segment hακ hαlim).2.limitPoints_club hαcard (hcf α hαS) hωα
  have hNo : ¬ IsStationaryInOrdinal (S ∩ α) α := fun hStat ↦ by
    obtain ⟨β, hβ⟩ := hStat.2.2 _ hL
    obtain ⟨hβSα, hβL⟩ := mem_inter_iff.mp hβ
    obtain ⟨hβS, hβα⟩ := mem_inter_iff.mp hβSα
    have hβH : β ∈ H := mem_inter_iff.mpr ⟨hβS, mem_ordinalLimitPoints.mpr
      ⟨hκ.1.transitive α hακ β hβα,
       (mem_ordinalLimitPoints.mp hβL).2.mono fun _ hx ↦ (mem_inter_iff.mp hx).1⟩⟩
    exact mem_irrefl β (sInter_subset_of_mem_of_nonempty hβH β hβα)
  exact ⟨α, mem_inter_iff.mpr ⟨mem_nonreflectionPoints.mpr ⟨hακ, hαS, hNo⟩,
    (mem_inter_iff.mp hαD).1⟩⟩

theorem IsStationaryPartitionOn.range_cardEQ {P S κ : V} (hP : IsStationaryPartitionOn P S κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) : range P ≋ κ := by
  have hinj : Injective P := fun i j _ hiA hjA ↦ by
    have hi := (mem_of_mem_functions hP.1 hiA).1
    have hj := (mem_of_mem_functions hP.1 hjA).1
    by_contra hne
    obtain ⟨x, hxi, _⟩ := (hP.2.1 i hi).exists_above hκ hω hω
    have he := (value_eq_of_kpair_mem hP.1 hiA).trans (value_eq_of_kpair_mem hP.1 hjA).symm
    exact not_mem_empty (hP.2.2.1 i hi j hj hne ▸ mem_inter_iff.mpr ⟨hxi, he ▸ hxi⟩)
  exact (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hP.1, hinj, rfl⟩).symm

theorem stationary_levels_unbounded (hAC : HasChoice V) {g S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : S ⊆ κ) (hg : IsRegressiveOn g S κ)
    (hTail : ∀ b ∈ κ, IsStationaryInOrdinal (regressiveTail g S b) κ) :
    IsUnboundedInOrdinal (stationaryLevelValues g S κ) κ := by
  have hw (b : V) (hb : b ∈ κ) : ∃ β ∈ stationaryLevelValues g S κ, b ∈ β := by
    let T := regressiveTail g S b
    have htS : T ⊆ S := fun _ hx ↦ (mem_regressiveTail.mp hx).1
    have htx (x : V) (hx : x ∈ T) : b ∈ g ‘ x := (mem_regressiveTail.mp hx).2
    have hDef : ℒₛₑₜ-function₁[V] (fun x ↦ g ‘ x) := by definability
    have hMap : ∀ x ∈ T, g ‘ x ∈ κ := fun x hx ↦
      range_subset_of_mem_function hg.1 _ (value_mem_range hg.1 (htS x hx))
    let f := graphOfDefinable T κ (fun x ↦ g ‘ x) hDef
    have hf : f ∈ κ ^ T := graphOfDefinable_mem_function hDef hMap
    have hv (x : V) (hx : x ∈ T) : f ‘ x = g ‘ x := value_graphOfDefinable hDef hMap hx
    obtain ⟨β, hβ, hStat⟩ := pressingDown_stationary_level hAC hκ hreg hω (hTail b hb)
      ⟨hf, fun x hx ↦ (hv x hx).symm ▸ hg.2 x (htS x hx)⟩
    have hFull : IsStationaryInOrdinal (functionLevelSet g S β) κ := hStat.mono (fun x hx ↦ by
      obtain ⟨hxt, he⟩ := mem_functionLevelSet.mp hx
      exact mem_functionLevelSet.mpr ⟨htS x hxt, (hv x hxt).symm.trans he⟩)
      fun x hx ↦ hS x (mem_functionLevelSet.mp hx).1
    obtain ⟨x, hx, _⟩ := hStat.exists_above hκ hω hω
    obtain ⟨hxt, he⟩ := mem_functionLevelSet.mp hx
    exact ⟨β, mem_stationaryLevelValues.mpr ⟨hβ, hFull⟩,
      ((hv x hxt).symm.trans he) ▸ htx x hxt⟩
  exact ⟨hκ.1, sep_subset, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact hκ.1.transitive y (mem_stationaryLevelValues.mp hy).1 x hxy)
    (fun b hb ↦ by
      obtain ⟨β, hβ, hbβ⟩ := hw b hb
      exact mem_sUnion_iff.mpr ⟨β, hβ, hbβ⟩)⟩

theorem disjoint_stationary_fibers {g S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hG : IsUnboundedInOrdinal (stationaryLevelValues g S κ) κ) :
    ∃ F ∈ (℘ S) ^ κ, (∀ i ∈ κ, IsStationaryInOrdinal (F ‘ i) κ) ∧
      ∀ i ∈ κ, ∀ j ∈ κ, i ≠ j → (F ‘ i) ∩ (F ‘ j) = ∅ := by
  obtain ⟨e, he⟩ := hG.exists_bijective hκ hreg hω
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ functionLevelSet g S (e ‘ i)) := by definability
  have hMap : ∀ i ∈ κ, functionLevelSet g S (e ‘ i) ∈ ℘ S := fun _ _ ↦
    mem_power_iff.mpr fun _ hx ↦ (mem_functionLevelSet.mp hx).1
  let F := graphOfDefinable κ (℘ S) (fun i ↦ functionLevelSet g S (e ‘ i)) hDef
  have hv (i : V) (hi : i ∈ κ) : F ‘ i = functionLevelSet g S (e ‘ i) :=
    value_graphOfDefinable hDef hMap hi
  refine ⟨F, graphOfDefinable_mem_function hDef hMap, fun i hi ↦
    (hv i hi).symm ▸ (mem_stationaryLevelValues.mp
      (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi))).2,
    fun i hi j hj hne ↦ ?_⟩
  ext x; simp only [not_mem_empty, iff_false]; intro hx
  obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
  rw [hv i hi] at hxi; rw [hv j hj] at hxj
  exact hne (function_injective_value he.1 he.2.1 hi hj
    ((mem_functionLevelSet.mp hxi).2.symm.trans (mem_functionLevelSet.mp hxj).2))

theorem stationary_partition_of_disjoint_family {F S κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hS : S ⊆ κ)
    (hF : F ∈ (℘ S) ^ κ) (hStat : ∀ i ∈ κ, IsStationaryInOrdinal (F ‘ i) κ)
    (hDis : ∀ i ∈ κ, ∀ j ∈ κ, i ≠ j → (F ‘ i) ∩ (F ‘ j) = ∅) :
    ∃ P, IsStationaryPartitionOn P S κ := by
  have hfS (i : V) (hi : i ∈ κ) : F ‘ i ⊆ S :=
    mem_power_iff.mp (range_subset_of_mem_function hF _ (value_mem_range hF hi))
  have hDef : ℒₛₑₜ-function₁[V] (completedStationaryPiece F S) := by definability
  have hMap : ∀ i ∈ κ, completedStationaryPiece F S i ∈ ℘ S := fun _ _ ↦
    mem_power_iff.mpr fun _ hx ↦ (mem_completedStationaryPiece.mp hx).1
  let P := graphOfDefinable κ (℘ S) (completedStationaryPiece F S) hDef
  have hP : P ∈ (℘ S) ^ κ := graphOfDefinable_mem_function hDef hMap
  have hmem (i : V) (hi : i ∈ κ) (x : V) : x ∈ P ‘ i ↔
      x ∈ S ∧ (x ∈ F ‘ i ∨ (i = 0 ∧ x ∉ ⋃ˢ range F)) := by
    rw [value_graphOfDefinable hDef hMap hi, mem_completedStationaryPiece]
  refine ⟨P, hP, fun i hi ↦ (hStat i hi).mono
      (fun x hx ↦ (hmem i hi x).mpr ⟨hfS i hi x hx, Or.inl hx⟩)
      (fun x hx ↦ hS x ((hmem i hi x).mp hx).1),
    fun i hi j hj hne ↦ ?_, subset_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · ext x; simp only [not_mem_empty, iff_false]; intro hx
    obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
    rcases ((hmem i hi x).mp hxi).2 with hxi | ⟨hi0, hxi⟩ <;>
      rcases ((hmem j hj x).mp hxj).2 with hxj | ⟨hj0, hxj⟩
    · exact not_mem_empty (hDis i hi j hj hne ▸ mem_inter_iff.mpr ⟨hxi, hxj⟩)
    · exact hxj (mem_sUnion_iff.mpr ⟨F ‘ i, value_mem_range hF hi, hxi⟩)
    · exact hxi (mem_sUnion_iff.mpr ⟨F ‘ j, value_mem_range hF hj, hxj⟩)
    · exact hne (hi0.trans hj0.symm)
  · obtain ⟨A, hA, hxa⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hP A hA) x hxa
  · by_cases hu : x ∈ ⋃ˢ range F
    · obtain ⟨A, hA, hxa⟩ := mem_sUnion_iff.mp hu
      obtain ⟨i, hi, he⟩ := function_range_preimage hF hA
      exact mem_sUnion_iff.mpr ⟨P ‘ i, value_mem_range hP hi,
        (hmem i hi x).mpr ⟨hx, Or.inl (he.symm ▸ hxa)⟩⟩
    · have h0 : (0 : V) ∈ κ := hκ.1.transitive _ hω _ zero_mem_ω
      exact mem_sUnion_iff.mpr ⟨P ‘ 0, value_mem_range hP h0,
        (hmem 0 h0 x).mpr ⟨hx, Or.inr ⟨rfl, hu⟩⟩⟩

/-- Extend a stationary partition of a subset `T ⊆ S` by absorbing the leftover points. -/
theorem IsStationaryPartitionOn.extend {P T S κ : V} (hP : IsStationaryPartitionOn P T κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hTS : T ⊆ S) (hS : S ⊆ κ) :
    ∃ Q, IsStationaryPartitionOn Q S κ :=
  stationary_partition_of_disjoint_family hκ hω hS
    (mem_function_of_mem_function_of_subset hP.1 fun _ hA ↦
      mem_power_iff.mpr (subset_trans (mem_power_iff.mp hA) hTS))
    hP.2.1 hP.2.2.1

/-- Fixed-cofinality stationary splitting into `κ` pairwise disjoint stationary pieces. -/
theorem stationary_fixed_cofinality_splitting (hAC : HasChoice V) {S μ κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hμ : μ ∈ κ) (hS : IsStationaryInOrdinal S κ)
    (hcf : ∀ x ∈ S, cofinality x = μ) :
    ∃ P, IsStationaryPartitionOn P S κ := by
  let T := (S ∩ limitOrdinalsBelow κ) \ succ μ
  have hT : IsStationaryInOrdinal T κ :=
    (hS.inter_club (limitOrdinalsBelow_club hκ hω) hκ hreg hω).above hκ hreg hω hμ
  have htS : T ⊆ S := fun _ hx ↦ (mem_inter_iff.mp (mem_sdiff_iff.mp hx).1).1
  have hlim (x : V) (hx : x ∈ T) : IsLimitOrdinal x :=
    (mem_sep_iff.mp (mem_inter_iff.mp (mem_sdiff_iff.mp hx).1).2).2
  have hAbove (x : V) (hx : x ∈ T) : μ ∈ x :=
    (ordinal_not_mem_succ_iff (hκ.1.of_mem (hT.2.1 x hx)) (hκ.1.of_mem hμ)).mp
      (mem_sdiff_iff.mp hx).2
  obtain ⟨C, _, hC⟩ := exists_fixed_cofinal_matrix hAC hκ.1 hT.2.1 hlim fun x hx ↦ hcf x (htS x hx)
  obtain ⟨i, hi, hTail⟩ := cofinal_matrix_uniform_coordinate hAC hκ hreg hω hμ hT hAbove hC
  have hvx (x : V) (hx : x ∈ T) : (C ‘ x) ‘ i ∈ x :=
    (hC x hx).2.1 _ (value_mem_range (hC x hx).1.1 hi)
  have hDef : ℒₛₑₜ-function₁[V] (fun x ↦ (C ‘ x) ‘ i) := by definability
  have hMap : ∀ x ∈ T, (C ‘ x) ‘ i ∈ κ := fun x hx ↦
    hκ.1.transitive x (hT.2.1 x hx) _ (hvx x hx)
  let g := graphOfDefinable T κ (fun x ↦ (C ‘ x) ‘ i) hDef
  have hv (x : V) (hx : x ∈ T) : g ‘ x = (C ‘ x) ‘ i := value_graphOfDefinable hDef hMap hx
  have hgr : IsRegressiveOn g T κ :=
    ⟨graphOfDefinable_mem_function hDef hMap, fun x hx ↦ (hv x hx).symm ▸ hvx x hx⟩
  have hgTail (b : V) (hb : b ∈ κ) : IsStationaryInOrdinal (regressiveTail g T b) κ := by
    have he : cofinalMatrixTail C T i b = regressiveTail g T b := mem_ext fun x ↦
      ⟨fun hx ↦ by
        obtain ⟨hxt, hh⟩ := mem_cofinalMatrixTail.mp hx
        exact mem_regressiveTail.mpr ⟨hxt, (hv x hxt).symm ▸ hh⟩,
       fun hx ↦ by
        obtain ⟨hxt, hh⟩ := mem_regressiveTail.mp hx
        exact mem_cofinalMatrixTail.mpr ⟨hxt, hv x hxt ▸ hh⟩⟩
    exact he ▸ hTail b hb
  obtain ⟨F, hF, hStat, hDis⟩ := disjoint_stationary_fibers hκ hreg hω
    (stationary_levels_unbounded hAC hκ hreg hω hT.2.1 hgr hgTail)
  exact stationary_partition_of_disjoint_family hκ hω hS.2.1
    (mem_function_of_mem_function_of_subset hF fun _ hA ↦
      mem_power_iff.mpr (subset_trans (mem_power_iff.mp hA) htS))
    hStat hDis

/-- A stationary set of ordinals of regressive cofinality splits into `κ` stationary pieces. -/
theorem stationary_regressive_cofinality_splitting (hAC : HasChoice V) {S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInOrdinal S κ) (hcf : ∀ x ∈ S, cofinality x ∈ x) :
    ∃ P, IsStationaryPartitionOn P S κ := by
  have hMap : ∀ x ∈ S, cofinality x ∈ κ := fun x hx ↦
    hκ.1.transitive x (hS.2.1 x hx) _ (hcf x hx)
  let f := graphOfDefinable S κ cofinality (by definability)
  have hv (x : V) (hx : x ∈ S) : f ‘ x = cofinality x :=
    value_graphOfDefinable (by definability) hMap hx
  obtain ⟨μ, hμ, T, hTS, hT, hConst⟩ := pressingDown hAC hκ hreg hω hS
    ⟨graphOfDefinable_mem_function (by definability) hMap, fun x hx ↦ (hv x hx).symm ▸ hcf x hx⟩
  obtain ⟨F, hF⟩ := stationary_fixed_cofinality_splitting hAC hκ hreg hω hμ hT
    fun x hx ↦ (hv x (hTS x hx)).symm.trans (hConst x hx)
  exact hF.extend hκ hω hTS hS.2.1

theorem exists_nonreflecting_normal_matrix (hAC : HasChoice V) {S κ : V}
    (hκ : IsOrdinal κ) (hS : S ⊆ κ)
    (hReg : ∀ α ∈ S, IsCardinal α ∧ IsRegular α ∧ (ω : V) ∈ α)
    (hNon : ∀ α ∈ S, ¬ IsStationaryInOrdinal (S ∩ α) α) :
    ∃ F ∈ (℘ (κ ×ˢ κ)) ^ S, ∀ α ∈ S, IsNormalAvoidingOn (F ‘ α) α S := by
  refine hAC.select_definable_relation S (℘ (κ ×ˢ κ))
    (fun α f ↦ IsNormalAvoidingOn f α S) (by definability) fun α hα ↦ ?_
  obtain ⟨hαcard, hαreg, hωα⟩ := hReg α hα
  have hNS := (nonstationary_iff_not_stationary hαcard.1
    fun _ hx ↦ (mem_inter_iff.mp hx).2).mpr (hNon α hα)
  obtain ⟨_, C, hC, hDis⟩ := mem_nonstationaryIdeal_iff.mp hNS
  obtain ⟨f, hf, hIso⟩ := hC.exists_normal_enumeration hαcard hαreg (hαcard.1.transitive _ hωα)
  refine ⟨f, mem_power_iff.mpr fun p hp ↦ ?_, hf.2, fun i hi hfiS ↦ ?_⟩
  · obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf.2.2.2.1.1 p hp)
    exact kpair_mem_iff.mpr ⟨hκ.transitive α (hS α hα) i hi, hκ.transitive α (hS α hα) j hj⟩
  · have hfiC := range_subset_of_mem_function hIso.1 _ (value_mem_range hIso.1 hi)
    exact not_mem_empty (hDis ▸ mem_inter_iff.mpr ⟨hfiC,
      mem_inter_iff.mpr ⟨hfiS, hC.1.2.1 _ hfiC⟩⟩)

/-- Solovay's uniform-column argument for a normal matrix avoiding `S`. -/
theorem normal_matrix_uniform_coordinate (hAC : HasChoice V) {F S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInOrdinal S κ) (hLim : ∀ α ∈ S, IsLimitOrdinal α)
    (hF : ∀ α ∈ S, IsNormalAvoidingOn (F ‘ α) α S) :
    ∃ i ∈ κ, ∀ b ∈ κ, IsStationaryInOrdinal (normalMatrixTail F S i b) κ := by
  by_contra hn
  push Not at hn
  obtain ⟨q, hq, hBound⟩ := hAC.select_definable_relation κ κ
    (fun i b ↦ ¬ IsStationaryInOrdinal (normalMatrixTail F S i b) κ)
    (Language.Definable.not (Language.DefinableRel.comp (P := IsStationaryInOrdinal)
      (Language.DefinableFunction₄.comp (F := normalMatrixTail)
        (by definability) (by definability) (by definability) (by definability))
      (by definability))) hn
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ normalMatrixTail F S i (q ‘ i)) :=
    Language.DefinableFunction₄.comp (F := normalMatrixTail)
      (by definability) (by definability) (by definability) (by definability)
  have hMap : ∀ i ∈ κ, normalMatrixTail F S i (q ‘ i) ∈ ℘ κ := fun _ _ ↦
    mem_power_iff.mpr fun x hx ↦ hS.2.1 x (mem_normalMatrixTail.mp hx).1
  let D := graphOfDefinable κ (℘ κ) (fun i ↦ normalMatrixTail F S i (q ‘ i)) hDef
  have hv (i : V) (hi : i ∈ κ) : D ‘ i = normalMatrixTail F S i (q ‘ i) :=
    value_graphOfDefinable hDef hMap hi
  have hNS := diagonalUnion_nonstationary hAC hκ hreg hω fun i hi ↦ (hv i hi).symm ▸
    (nonstationary_iff_not_stationary hκ.1
      fun x hx ↦ hS.2.1 x (mem_normalMatrixTail.mp hx).1).mpr (hBound i hi)
  have hT := (hS.sdiff_nonstationary hNS hκ hreg hω).inter_club
    (ordinalFunctionClosurePoints_club hAC hκ hreg hω hq) hκ hreg hω
  obtain ⟨α, hαT, _⟩ := hT.exists_above hκ hω hω
  obtain ⟨β, hβT, hαβ⟩ := hT.exists_above hκ hω (hT.2.1 α hαT)
  have hαS := (mem_sdiff_iff.mp (mem_inter_iff.mp hαT).1).1
  have hβS := (mem_sdiff_iff.mp (mem_inter_iff.mp hβT).1).1
  have hβNo := (mem_sdiff_iff.mp (mem_inter_iff.mp hβT).1).2
  have hClose := (mem_ordinalFunctionClosurePoints.mp (mem_inter_iff.mp hαT).2).2
  have hαord := (hLim α hαS).isOrdinal
  have hβord := (hLim β hβS).isOrdinal
  have hValues (i : V) (hi : i ∈ α) : (F ‘ β) ‘ i ∈ α := by
    have hiβ := hβord.transitive α hαβ i hi
    have hiκ := hκ.1.transitive α (hS.2.1 α hαS) i hi
    have hNo : ¬ q ‘ i ∈ (F ‘ β) ‘ i := fun hh ↦ hβNo (mem_diagonalUnion.mpr
      ⟨hS.2.1 β hβS, i, hiβ, (hv i hiκ).symm ▸ mem_normalMatrixTail.mpr ⟨hβS, hiβ, hh⟩⟩)
    have hqi := hClose i hi
    have : IsOrdinal (q ‘ i) := hαord.of_mem hqi
    have : IsOrdinal ((F ‘ β) ‘ i) := hβord.of_mem ((hF β hβS).value_mem hiβ)
    rcases IsOrdinal.mem_trichotomy ((F ‘ β) ‘ i) (q ‘ i) with hm | he | hm
    · exact hαord.transitive _ hqi _ hm
    · exact he.symm ▸ hqi
    · exact (hNo hm).elim
  have hUpper : (F ‘ β) ‘ α ⊆ α := by
    rw [(hF β hβS).1.2.2.2 α hαβ (hLim α hαS)]
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hi, hiy⟩ := mem_image_iff.mp hy
    exact hαord.transitive y
      (value_eq_of_kpair_mem (hF β hβS).mem_function hiy ▸ hValues i hi) x hxy
  have he : (F ‘ β) ‘ α = α := subset_antisymm hUpper
    ((hF β hβS).1.2.2.1.index_subset_value hβord hβord hαβ)
  exact (hF β hβS).2 α hαβ (he.symm ▸ hαS)

theorem stationary_regular_nonreflecting_splitting (hAC : HasChoice V) {S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInOrdinal S κ)
    (hReg : ∀ α ∈ S, IsCardinal α ∧ IsRegular α ∧ (ω : V) ∈ α)
    (hNon : ∀ α ∈ S, ¬ IsStationaryInOrdinal (S ∩ α) α) :
    ∃ P, IsStationaryPartitionOn P S κ := by
  obtain ⟨F, _, hF⟩ := exists_nonreflecting_normal_matrix hAC hκ.1 hS.2.1 hReg hNon
  have hLim (α : V) (hα : α ∈ S) : IsLimitOrdinal α :=
    isLimitOrdinal_of_isCardinal_of_ω_subset (hReg α hα).1
      ((hReg α hα).1.1.transitive _ (hReg α hα).2.2)
  obtain ⟨i, hi, hTail⟩ := normal_matrix_uniform_coordinate hAC hκ hreg hω hS hLim hF
  let T := S \ succ i
  have htS : T ⊆ S := fun _ hx ↦ (mem_sdiff_iff.mp hx).1
  have hiX (x : V) (hx : x ∈ T) : i ∈ x :=
    (ordinal_not_mem_succ_iff (hκ.1.of_mem (hS.2.1 x (htS x hx))) (hκ.1.of_mem hi)).mp
      (mem_sdiff_iff.mp hx).2
  have hDef : ℒₛₑₜ-function₁[V] (fun x ↦ (F ‘ x) ‘ i) := by definability
  have hMap : ∀ x ∈ T, (F ‘ x) ‘ i ∈ κ := fun x hx ↦
    hκ.1.transitive x (hS.2.1 x (htS x hx)) _ ((hF x (htS x hx)).value_mem (hiX x hx))
  let g := graphOfDefinable T κ (fun x ↦ (F ‘ x) ‘ i) hDef
  have hv (x : V) (hx : x ∈ T) : g ‘ x = (F ‘ x) ‘ i := value_graphOfDefinable hDef hMap hx
  have hgr : IsRegressiveOn g T κ :=
    ⟨graphOfDefinable_mem_function hDef hMap, fun x hx ↦
      (hv x hx).symm ▸ (hF x (htS x hx)).value_mem (hiX x hx)⟩
  have hgt (b : V) (hb : b ∈ κ) : IsStationaryInOrdinal (regressiveTail g T b) κ :=
    (hTail b hb).mono (fun x hx ↦ by
      obtain ⟨hxs, hix, hbv⟩ := mem_normalMatrixTail.mp hx
      have hxt : x ∈ T := mem_sdiff_iff.mpr ⟨hxs,
        (ordinal_not_mem_succ_iff (hκ.1.of_mem (hS.2.1 x hxs)) (hκ.1.of_mem hi)).mpr hix⟩
      exact mem_regressiveTail.mpr ⟨hxt, (hv x hxt).symm ▸ hbv⟩)
      fun x hx ↦ hS.2.1 x (htS x (mem_regressiveTail.mp hx).1)
  obtain ⟨P, hP, hStat, hDis⟩ := disjoint_stationary_fibers hκ hreg hω
    (stationary_levels_unbounded hAC hκ hreg hω (subset_trans htS hS.2.1) hgr hgt)
  exact stationary_partition_of_disjoint_family hκ hω hS.2.1
    (mem_function_of_mem_function_of_subset hP fun _ hA ↦
      mem_power_iff.mpr (subset_trans (mem_power_iff.mp hA) htS))
    hStat hDis

/-- **Solovay's stationary splitting theorem**: every stationary subset of a regular uncountable
cardinal `κ` partitions into `κ` pairwise disjoint stationary subsets. -/
theorem stationary_splitting (hAC : HasChoice V) {S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInOrdinal S κ) : ∃ P, IsStationaryPartitionOn P S κ := by
  let B := (S ∩ limitOrdinalsBelow κ) \ succ (ω : V)
  have hB : IsStationaryInOrdinal B κ :=
    (hS.inter_club (limitOrdinalsBelow_club hκ hω) hκ hreg hω).above hκ hreg hω hω
  have hBS : B ⊆ S := fun _ hx ↦ (mem_inter_iff.mp (mem_sdiff_iff.mp hx).1).1
  have hLim (x : V) (hx : x ∈ B) : IsLimitOrdinal x :=
    (mem_limitOrdinalsBelow.mp (mem_inter_iff.mp (mem_sdiff_iff.mp hx).1).2).2
  have hAbove (x : V) (hx : x ∈ B) : (ω : V) ∈ x :=
    (ordinal_not_mem_succ_iff (hLim x hx).isOrdinal isCardinal_ω.1).mp (mem_sdiff_iff.mp hx).2
  let A := sep B (fun x ↦ cofinality x ∈ x) (by definability)
  have hAB : A ⊆ B := sep_subset
  by_cases hA : IsStationaryInOrdinal A κ
  · obtain ⟨P, hP⟩ := stationary_regressive_cofinality_splitting hAC hκ hreg hω hA
      fun _ hx ↦ (mem_sep_iff.mp hx).2
    exact hP.extend hκ hω (subset_trans hAB hBS) hS.2.1
  · have hANS := (nonstationary_iff_not_stationary hκ.1 (subset_trans hAB hB.2.1)).mpr hA
    let R := B \ A
    have hR : IsStationaryInOrdinal R κ := hB.sdiff_nonstationary hANS hκ hreg hω
    have hRB : R ⊆ B := fun _ hx ↦ (mem_sdiff_iff.mp hx).1
    have hSelf (x : V) (hx : x ∈ R) : cofinality x = x := by
      have : IsOrdinal x := (hLim x (hRB x hx)).isOrdinal
      have : IsOrdinal (cofinality x) := (cofinality_isCardinal (hLim x (hRB x hx))).1
      rcases IsOrdinal.subset_iff.mp (cofinality_subset (hLim x (hRB x hx))) with he | hm
      · exact he
      · exact ((mem_sdiff_iff.mp hx).2 (mem_sep_iff.mpr ⟨hRB x hx, hm⟩)).elim
    let T := nonreflectionPoints R κ
    have hT : IsStationaryInOrdinal T κ :=
      stationary_self_cofinality_nonreflection hκ hreg hω hR hSelf
    have hTR : T ⊆ R := fun _ hx ↦ (mem_nonreflectionPoints.mp hx).2.1
    have hRegT (x : V) (hx : x ∈ T) : IsCardinal x ∧ IsRegular x ∧ (ω : V) ∈ x :=
      ⟨hSelf x (hTR x hx) ▸ cofinality_isCardinal (hLim x (hRB x (hTR x hx))),
        hSelf x (hTR x hx), hAbove x (hRB x (hTR x hx))⟩
    have hNonT (x : V) (hx : x ∈ T) : ¬ IsStationaryInOrdinal (T ∩ x) x := fun hs ↦
      (mem_nonreflectionPoints.mp hx).2.2 (hs.mono
        (fun y hy ↦ mem_inter_iff.mpr ⟨hTR y (mem_inter_iff.mp hy).1, (mem_inter_iff.mp hy).2⟩)
        fun _ hy ↦ (mem_inter_iff.mp hy).2)
    obtain ⟨P, hP⟩ := stationary_regular_nonreflecting_splitting hAC hκ hreg hω hT hRegT hNonT
    exact hP.extend hκ hω (subset_trans hTR (subset_trans hRB hBS)) hS.2.1

end SplittingZF

end FFL.FirstOrder.SetTheory
