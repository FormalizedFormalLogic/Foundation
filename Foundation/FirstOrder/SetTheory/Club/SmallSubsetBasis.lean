module

public import Foundation.FirstOrder.SetTheory.Club.SmallSubset
public import Foundation.FirstOrder.SetTheory.Topology.Basic

/-!
# Club Bases, Stationary Projection and Lift, and Single-Operation Compression on `P_κ(X)`

This file establishes the finite-function club basis theorems and projection/lift stability for
`P_κ(X)` (`subsetsBelowCardinality X κ`):

- Closure clubs of finite-subset functions (`finiteSubsetFunctionClosedSets_club`), monotone club
  maps (`IsClubInSmallSubsets.exists_monotone_finite_map`), and the general club basis theorem
  (`IsClubInSmallSubsets.exists_finite_function_subclub`).
- Projections and lifts between `P_κ(X)` and `P_κ(Y)` for `Y ⊆ X`: lifting clubs
  (`smallSubsetClubLift_club`), projecting stationary sets
  (`IsStationaryInSmallSubsets.projection`), projecting clubs
  (`IsClubInSmallSubsets.projection_contains_club`), and lifting stationary sets
  (`IsStationaryInSmallSubsets.lift`).
- Element-valued and countable-output finitary operations (`finiteElementFunctionClosedSets_club`,
  `IsClubInSmallSubsets.exists_countable_finite_function_subclub`).
- Finite arity coding (`finiteArityCode`), ordinal padding (`finite_ordinal_subset_padding`),
  compression of countably many finitary operations into a single element-valued operation
  (`exists_finiteElementFunction_compression`), and **Kueker's club basis theorem** on `P_{ℵ₁}(X)`
  (`IsClubInSmallSubsets.exists_finite_element_function_subclub`).

## References

- [Jec03, Chapter 8, Theorems 8.26–8.28]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Finite-subset function clubs and the general club basis -/

/-- Closure of `a` under a function `f` assigning a set `f(s) ⊆ a` to each finite `s ⊆ a`. -/
def IsClosedUnderFiniteSubsetFunction (f a : V) : Prop :=
  ∀ s ∈ finiteSubsets a, f ‘ s ⊆ a

instance IsClosedUnderFiniteSubsetFunction.definable :
    ℒₛₑₜ-relation[V] IsClosedUnderFiniteSubsetFunction := by
  unfold IsClosedUnderFiniteSubsetFunction; definability

/-- Members of `P_κ(X)` closed under `f`. -/
noncomputable def finiteSubsetFunctionClosedSets (f X κ : V) : V :=
  sep (subsetsBelowCardinality X κ) (fun a ↦ IsClosedUnderFiniteSubsetFunction f a)
    (by definability)

@[simp] theorem mem_finiteSubsetFunctionClosedSets {f X κ a : V} :
    a ∈ finiteSubsetFunctionClosedSets f X κ ↔
      a ∈ subsetsBelowCardinality X κ ∧ IsClosedUnderFiniteSubsetFunction f a := mem_sep_iff

instance finiteSubsetFunctionClosedSets.definable :
    ℒₛₑₜ-function₃[V] finiteSubsetFunctionClosedSets := by
  have hd : ℒₛₑₜ-relation₄[V] (fun C f X κ ↦ ∀ a, a ∈ C ↔
      a ∈ subsetsBelowCardinality X κ ∧ IsClosedUnderFiniteSubsetFunction f a) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = finiteSubsetFunctionClosedSets (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_finiteSubsetFunctionClosedSets]

theorem closedUnderFiniteSubsetFunction_sUnion {f H : V} (hH : IsInclusionDirected H)
    (hClosed : ∀ a ∈ H, IsClosedUnderFiniteSubsetFunction f a) :
    IsClosedUnderFiniteSubsetFunction f (⋃ˢ H) := fun s hs ↦ by
  obtain ⟨hsU, hsFin⟩ := mem_finiteSubsets.mp hs
  obtain ⟨a, ha, hsa⟩ := hH.captures_finite hsFin hsU
  exact subset_trans (hClosed a ha s (mem_finiteSubsets.mpr ⟨hsa, hsFin⟩)) (subset_sUnion_of_mem ha)

theorem finiteSubsetFunctionClosedSets_closed (hAC : HasChoice V) {f X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsClosedInSmallSubsets (finiteSubsetFunctionClosedSets f X κ) X κ :=
  ⟨fun _ ha ↦ (mem_finiteSubsetFunctionClosedSets.mp ha).1, fun α hα hn g hg ↦ by
    have hgP : IsSubsetIncreasingFunction g α (subsetsBelowCardinality X κ) :=
      ⟨mem_function_of_mem_function_of_subset hg.1
        fun _ ha ↦ (mem_finiteSubsetFunctionClosedSets.mp ha).1, hg.2⟩
    have hαe : α ≠ ∅ := by simpa [zero_def] using hn
    exact mem_finiteSubsetFunctionClosedSets.mpr
      ⟨(smallSubsets_club_self hAC hκ hr hω).1.2 α hα hn g hgP,
       closedUnderFiniteSubsetFunction_sUnion (hg.range_directed (hκ.1.of_mem hα) hαe) fun a ha ↦
        (mem_finiteSubsetFunctionClosedSets.mp (range_subset_of_mem_function hg.1 a ha)).2⟩⟩

theorem finiteSubsetFunction_step_mem (hAC : HasChoice V) {f X κ a : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hf : f ∈ (subsetsBelowCardinality X κ) ^ (finiteSubsets X))
    (ha : a ∈ subsetsBelowCardinality X κ) :
    a ∪ ⋃ˢ (image f (finiteSubsets a)) ∈ subsetsBelowCardinality X κ := by
  have has := (hAC.mem_subsetsBelowCardinality_iff hκ).mp ha
  have hFinite := hAC.finiteSubsets_cardLT hκ hω has.2
  have hle := hAC.image_cardLE_of_subset hf (finiteSubsets_mono has.1)
  have hu := hAC.sUnion_mem_subsetsBelowCardinality hκ hr hω
    (image_subset_of_mem_function hf) ⟨hle.trans hFinite.1, fun h ↦ hFinite.2 (h.trans hle)⟩
  have hus := (hAC.mem_subsetsBelowCardinality_iff hκ).mp hu
  exact (hAC.mem_subsetsBelowCardinality_iff hκ).mpr
    ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (has.1 x) (hus.1 x),
     hAC.union_cardLT (hκ.1.transitive _ hω) has.2 hus.2⟩

theorem finiteSubsetFunctionClosedSets_unbounded (hAC : HasChoice V) {f X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hf : f ∈ (subsetsBelowCardinality X κ) ^ (finiteSubsets X)) :
    IsUnboundedInSmallSubsets (finiteSubsetFunctionClosedSets f X κ) X κ := by
  refine ⟨fun _ ha ↦ (mem_finiteSubsetFunctionClosedSets.mp ha).1, fun a ha ↦ ?_⟩
  let F : V → V := fun b ↦ b ∪ ⋃ˢ (image f (finiteSubsets b))
  have hFd : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  obtain ⟨g, hg, hg0, hgs⟩ := exists_bounded_omega_iteration F hFd ha
    fun _ hb ↦ finiteSubsetFunction_step_mem hAC hκ hr hω hf hb
  have hgv (n : V) (hn : n ∈ (ω : V)) : g ‘ n ∈ subsetsBelowCardinality X κ :=
    range_subset_of_mem_function hg _ (value_mem_range hg hn)
  have hInc := subsetIncreasing_omega_of_successor hg fun n hn ↦
    (hgs n hn).symm ▸ subset_union_left _ _
  have hωne0 : (ω : V) ≠ 0 := fun he ↦ by have h := zero_mem_ω (V := V); simp [he, zero_def] at h
  have hωne : (ω : V) ≠ ∅ := by simp
  have hb := (smallSubsets_club_self hAC hκ hr hω).1.2 ω hω hωne0 g hInc
  refine ⟨⋃ˢ range g, mem_finiteSubsetFunctionClosedSets.mpr ⟨hb, fun s hs ↦ ?_⟩,
    hg0 ▸ subset_sUnion_of_mem (value_mem_range hg zero_mem_ω)⟩
  obtain ⟨hsU, hsFin⟩ := mem_finiteSubsets.mp hs
  obtain ⟨b, hb', hsb⟩ := (hInc.range_directed IsOrdinal.ω hωne).captures_finite hsFin hsU
  obtain ⟨n, hnb⟩ := mem_range_iff.mp hb'
  have hn := (mem_of_mem_functions hg hnb).1
  have hsG : s ∈ finiteSubsets (g ‘ n) :=
    mem_finiteSubsets.mpr ⟨(value_eq_of_kpair_mem hg hnb).symm ▸ hsb, hsFin⟩
  have hsX := finiteSubsets_mono (mem_subsetsBelowCardinality.mp (hgv n hn)).1 s hsG
  have hImage : f ‘ s ∈ image f (finiteSubsets (g ‘ n)) := by
    obtain ⟨_, _, hsy⟩ := exists_of_mem_function hf s hsX
    exact (value_eq_of_kpair_mem hf hsy).symm ▸ mem_image_iff.mpr ⟨s, hsG, hsy⟩
  have hNext : f ‘ s ⊆ g ‘ (succ n) :=
    (hgs n hn).symm ▸ subset_trans (subset_sUnion_of_mem hImage) (subset_union_right _ _)
  exact subset_trans hNext (subset_sUnion_of_mem (value_mem_range hg (ω_succ_closed hn)))

theorem finiteSubsetFunctionClosedSets_club (hAC : HasChoice V) {f X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hf : f ∈ (subsetsBelowCardinality X κ) ^ (finiteSubsets X)) :
    IsClubInSmallSubsets (finiteSubsetFunctionClosedSets f X κ) X κ :=
  ⟨finiteSubsetFunctionClosedSets_closed hAC hκ hr hω,
   finiteSubsetFunctionClosedSets_unbounded hAC hκ hr hω hf⟩

theorem closedSets_subset_of_monotone_club_map (hAC : HasChoice V) {f C X κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hC : IsClosedInSmallSubsets C X κ)
    (hf : f ∈ C ^ (finiteSubsets X))
    (hCover : ∀ s ∈ finiteSubsets X, s ⊆ f ‘ s)
    (hMono : ∀ s ∈ finiteSubsets X, ∀ t ∈ finiteSubsets X, s ⊆ t → f ‘ s ⊆ f ‘ t) :
    finiteSubsetFunctionClosedSets f X κ ⊆ C := fun a ha ↦ by
  obtain ⟨haP, haClosed⟩ := mem_finiteSubsetFunctionClosedSets.mp ha
  have haX := (mem_subsetsBelowCardinality.mp haP).1
  let H := image f (finiteSubsets a)
  have hHC : H ⊆ C := image_subset_of_mem_function hf
  have hImage (s : V) (hs : s ∈ finiteSubsets a) : f ‘ s ∈ H := by
    obtain ⟨_, _, hsb⟩ := exists_of_mem_function hf s (finiteSubsets_mono haX s hs)
    exact (value_eq_of_kpair_mem hf hsb).symm ▸ mem_image_iff.mpr ⟨s, hs, hsb⟩
  have hDir : IsInclusionDirected H :=
    ⟨⟨f ‘ ∅, hImage ∅ (mem_finiteSubsets.mpr ⟨empty_subset a, IsFinite.of_mem_ω zero_mem_ω⟩)⟩,
     fun _ hb _ hc ↦ by
      obtain ⟨s, hs, hsb⟩ := mem_image_iff.mp hb
      obtain ⟨t, ht, htc⟩ := mem_image_iff.mp hc
      have hs' := mem_finiteSubsets.mp hs
      have ht' := mem_finiteSubsets.mp ht
      have hst : s ∪ t ∈ finiteSubsets a := mem_finiteSubsets.mpr
        ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hs'.1 x) (ht'.1 x), hs'.2.union ht'.2⟩
      exact ⟨f ‘ (s ∪ t), hImage _ hst,
        value_eq_of_kpair_mem hf hsb ▸ hMono s (finiteSubsets_mono haX s hs)
          _ (finiteSubsets_mono haX _ hst) (subset_union_left _ _),
        value_eq_of_kpair_mem hf htc ▸ hMono t (finiteSubsets_mono haX t ht)
          _ (finiteSubsets_mono haX _ hst) (subset_union_right _ _)⟩⟩
  have hSmallFin :=
    hAC.finiteSubsets_cardLT hκ hω ((hAC.mem_subsetsBelowCardinality_iff hκ).mp haP).2
  have hle := hAC.image_cardLE_of_subset hf (finiteSubsets_mono haX)
  have hEq : ⋃ˢ H = a := subset_antisymm
    (fun x hx ↦ by
      obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp hx
      obtain ⟨s, hs, hsb⟩ := mem_image_iff.mp hb
      exact haClosed s hs x ((value_eq_of_kpair_mem hf hsb).symm ▸ hxb))
    (fun x hx ↦ by
      have hs : ({x} : V) ∈ finiteSubsets a := mem_finiteSubsets.mpr
        ⟨fun _ hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx, IsFinite.singleton x⟩
      exact mem_sUnion_iff.mpr ⟨f ‘ {x}, hImage _ hs,
        hCover _ (finiteSubsets_mono haX _ hs) x (by simp)⟩)
  exact hEq ▸ hC.sUnion_mem_of_directed hAC hκ hDir hHC
    ⟨hle.trans hSmallFin.1, fun h ↦ hSmallFin.2 (h.trans hle)⟩

noncomputable def finiteClubStageValues (r C s : V) : V :=
  sep C (fun b ↦ ∃ n ∈ (ω : V), b = (r ‘ n) ‘ s) (by definability)

@[simp] theorem mem_finiteClubStageValues {r C s b : V} :
    b ∈ finiteClubStageValues r C s ↔ b ∈ C ∧ ∃ n ∈ (ω : V), b = (r ‘ n) ‘ s := mem_sep_iff

instance finiteClubStageValues.definable : ℒₛₑₜ-function₃[V] finiteClubStageValues := by
  have hd : ℒₛₑₜ-relation₄[V] (fun B r C s ↦ ∀ b, b ∈ B ↔
      b ∈ C ∧ ∃ n ∈ (ω : V), b = (r ‘ n) ‘ s) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = finiteClubStageValues (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_finiteClubStageValues]

theorem IsClubInSmallSubsets.exists_monotone_finite_map (hAC : HasChoice V) {C X κ : V}
    (hC : IsClubInSmallSubsets C X κ) (hκ : IsCardinal κ) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) : ∃ f ∈ C ^ (finiteSubsets X),
      (∀ s ∈ finiteSubsets X, s ⊆ f ‘ s) ∧
      ∀ s ∈ finiteSubsets X, ∀ t ∈ finiteSubsets X, s ⊆ t → f ‘ s ⊆ f ‘ t := by
  let P := subsetsBelowCardinality X κ
  let I := finiteSubsets X
  have hIP : I ⊆ P := fun _ hs ↦ by
    obtain ⟨hsX, hsFin⟩ := mem_finiteSubsets.mp hs
    exact (hAC.mem_subsetsBelowCardinality_iff hκ).mpr ⟨hsX,
      hsFin.cardLE_of_omega_subset (hκ.1.transitive _ hω),
      hsFin.not_cardLE_of_omega_subset (hκ.1.transitive _ hω)⟩
  obtain ⟨q, hq, hqCover⟩ := hAC.select_definable_relation P C (fun a b ↦ a ⊆ b)
    (by definability) fun a ha ↦ hC.2.2 a ha
  have hqC (a : V) (ha : a ∈ P) : q ‘ a ∈ C :=
    range_subset_of_mem_function hq _ (value_mem_range hq ha)
  obtain ⟨g₀, hg₀, hg₀v⟩ : ∃ g₀ ∈ C ^ I, ∀ s ∈ I, g₀ ‘ s = q ‘ s := by
    have hg₀Def : ℒₛₑₜ-function₁[V] (fun s ↦ q ‘ s) :=
      Language.DefinableFunction₂.comp (F := value) inferInstance inferInstance
    have hg₀Map : ∀ s ∈ I, q ‘ s ∈ C := fun s hs ↦ hqC s (hIP s hs)
    exact ⟨graphOfDefinable I C (fun s ↦ q ‘ s) hg₀Def,
      graphOfDefinable_mem_function hg₀Def hg₀Map,
      fun s hs ↦ value_graphOfDefinable hg₀Def hg₀Map hs⟩
  let Z := C ^ I
  have hArg (g s : V) (hg : g ∈ Z) (hs : s ∈ I) : s ∪ ⋃ˢ (image g (finiteSubsets s)) ∈ P :=
    finiteSubsetFunction_step_mem hAC hκ hr hω
      (mem_function_of_mem_function_of_subset hg hC.1.1) (hIP s hs)
  obtain ⟨Q, hQ, hQSpec⟩ := hAC.select_definable_relation Z Z
    (fun g h ↦ ∀ s ∈ I, h ‘ s = q ‘ (s ∪ ⋃ˢ (image g (finiteSubsets s)))) (by definability)
    fun g hg ↦ by
      have hDef : ℒₛₑₜ-function₁[V] (fun s ↦ q ‘ (s ∪ ⋃ˢ (image g (finiteSubsets s)))) := by
        definability
      have hMap : ∀ s ∈ I, q ‘ (s ∪ ⋃ˢ (image g (finiteSubsets s))) ∈ C := fun s hs ↦
        hqC _ (hArg g s hg hs)
      exact ⟨graphOfDefinable I C (fun s ↦ q ‘ (s ∪ ⋃ˢ (image g (finiteSubsets s)))) hDef,
        graphOfDefinable_mem_function hDef hMap,
        fun s hs ↦ value_graphOfDefinable hDef hMap hs⟩
  obtain ⟨r, hrFun, hr0, hrs⟩ := exists_bounded_omega_iteration (fun g ↦ Q ‘ g)
    (Language.DefinableFunction₂.comp (F := value) inferInstance inferInstance) hg₀
    fun _ hg ↦ range_subset_of_mem_function hQ _ (value_mem_range hQ hg)
  have hrn (n : V) (hn : n ∈ (ω : V)) : r ‘ n ∈ Z :=
    range_subset_of_mem_function hrFun _ (value_mem_range hrFun hn)
  have hVal (n s : V) (hn : n ∈ (ω : V)) (hs : s ∈ I) : (r ‘ n) ‘ s ∈ C :=
    range_subset_of_mem_function (hrn n hn) _ (value_mem_range (hrn n hn) hs)
  have hNext (n s : V) (hn : n ∈ (ω : V)) (hs : s ∈ I) :
      (r ‘ (succ n)) ‘ s = q ‘ (s ∪ ⋃ˢ (image (r ‘ n) (finiteSubsets s))) := by
    rw [hrs n hn]; exact hQSpec _ (hrn n hn) s hs
  have hCross (n s t : V) (hn : n ∈ (ω : V)) (hs : s ∈ I) (ht : t ∈ I)
      (hst : s ⊆ t) : (r ‘ n) ‘ s ⊆ (r ‘ (succ n)) ‘ t := by
    have hImage : (r ‘ n) ‘ s ∈ image (r ‘ n) (finiteSubsets t) := by
      obtain ⟨_, _, hsb⟩ := exists_of_mem_function (hrn n hn) s hs
      exact (value_eq_of_kpair_mem (hrn n hn) hsb).symm ▸ mem_image_iff.mpr
        ⟨s, mem_finiteSubsets.mpr ⟨hst, (mem_finiteSubsets.mp hs).2⟩, hsb⟩
    rw [hNext n t hn ht]
    exact subset_trans (subset_sUnion_of_mem hImage)
      (subset_trans (subset_union_right _ _) (hqCover _ (hArg _ t (hrn n hn) ht)))
  let U : V → V := fun s ↦ ⋃ˢ finiteClubStageValues r C s
  have hUd : ℒₛₑₜ-function₁[V] U :=
    Language.DefinableFunction₁.comp (F := sUnion)
      (Language.DefinableFunction₃.comp (F := finiteClubStageValues)
        inferInstance inferInstance inferInstance)
  have hInto (n s : V) (hn : n ∈ (ω : V)) (hs : s ∈ I) : (r ‘ n) ‘ s ⊆ U s :=
    subset_sUnion_of_mem (mem_finiteClubStageValues.mpr ⟨hVal n s hn hs, n, hn, rfl⟩)
  have hUC (s : V) (hs : s ∈ I) : U s ∈ C := by
    obtain ⟨g, hg, hgv⟩ : ∃ g ∈ C ^ (ω : V), ∀ n ∈ (ω : V), g ‘ n = (r ‘ n) ‘ s := by
      have hDef : ℒₛₑₜ-function₁[V] (fun n ↦ (r ‘ n) ‘ s) :=
        Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction₂.comp (F := value) inferInstance inferInstance) inferInstance
      exact ⟨graphOfDefinable (ω : V) C (fun n ↦ (r ‘ n) ‘ s) hDef,
        graphOfDefinable_mem_function hDef fun n hn ↦ hVal n s hn hs,
        fun n hn ↦ value_graphOfDefinable hDef (fun n hn ↦ hVal n s hn hs) hn⟩
    have hInc := subsetIncreasing_omega_of_successor hg fun n hn ↦ by
      rw [hgv n hn, hgv (succ n) (ω_succ_closed hn)]; exact hCross n s s hn hs hs (subset_refl s)
    have he : range g = finiteClubStageValues r C s := mem_ext fun b ↦
      ⟨fun hb ↦ by
        obtain ⟨n, hnb⟩ := mem_range_iff.mp hb
        have hn := (mem_of_mem_functions hg hnb).1
        exact mem_finiteClubStageValues.mpr ⟨range_subset_of_mem_function hg b hb, n, hn,
          (value_eq_of_kpair_mem hg hnb).symm.trans (hgv n hn)⟩,
       fun hb ↦ by
        obtain ⟨_, n, hn, he⟩ := mem_finiteClubStageValues.mp hb
        exact he.symm ▸ (hgv n hn ▸ value_mem_range hg hn)⟩
    have hωne : (ω : V) ≠ 0 := fun he ↦ by have h := zero_mem_ω (V := V); simp [he, zero_def] at h
    have hh := hC.1.2 ω hω hωne g hInc
    change ⋃ˢ finiteClubStageValues r C s ∈ C
    exact he ▸ hh
  have hCover (s : V) (hs : s ∈ I) : s ⊆ U s :=
    subset_trans (by rw [hr0, hg₀v s hs]; exact hqCover s (hIP s hs)) (hInto 0 s zero_mem_ω hs)
  have hMono (s : V) (hs : s ∈ I) (t : V) (ht : t ∈ I) (hst : s ⊆ t) : U s ⊆ U t := fun x hx ↦ by
    obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp hx
    obtain ⟨_, n, hn, he⟩ := mem_finiteClubStageValues.mp hb
    exact hInto (succ n) t (ω_succ_closed hn) ht x (hCross n s t hn hs ht hst x (he ▸ hxb))
  obtain ⟨f, hf, hfv⟩ : ∃ f ∈ C ^ I, ∀ s ∈ I, f ‘ s = U s :=
    ⟨graphOfDefinable I C U hUd, graphOfDefinable_mem_function hUd hUC,
      fun s hs ↦ value_graphOfDefinable hUd hUC hs⟩
  exact ⟨f, hf, fun s hs ↦ (hfv s hs).symm ▸ hCover s hs,
    fun s hs t ht hst ↦ by rw [hfv s hs, hfv t ht]; exact hMono s hs t ht hst⟩

/-- Every club on `P_κ(X)` contains the closure club of a finite-subset function. -/
theorem IsClubInSmallSubsets.exists_finite_function_subclub (hAC : HasChoice V) {C X κ : V}
    (hC : IsClubInSmallSubsets C X κ) (hκ : IsCardinal κ) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) :
    ∃ f ∈ (subsetsBelowCardinality X κ) ^ (finiteSubsets X),
      finiteSubsetFunctionClosedSets f X κ ⊆ C ∧
      IsClubInSmallSubsets (finiteSubsetFunctionClosedSets f X κ) X κ := by
  obtain ⟨f, hf, hCover, hMono⟩ := hC.exists_monotone_finite_map hAC hκ hr hω
  have hfP := mem_function_of_mem_function_of_subset hf hC.1.1
  exact ⟨f, hfP, closedSets_subset_of_monotone_club_map hAC hκ hω hC.1 hf hCover hMono,
    finiteSubsetFunctionClosedSets_club hAC hκ hr hω hfP⟩

/-! ### Projections and lifts between `P_κ(X)` and `P_κ(Y)` -/

noncomputable def smallSubsetProjection (S Y κ : V) : V :=
  sep (subsetsBelowCardinality Y κ) (fun b ↦ ∃ a ∈ S, b = a ∩ Y) (by definability)

@[simp] theorem mem_smallSubsetProjection {b S Y κ : V} :
    b ∈ smallSubsetProjection S Y κ ↔
      b ∈ subsetsBelowCardinality Y κ ∧ ∃ a ∈ S, b = a ∩ Y := mem_sep_iff

instance smallSubsetProjection.definable : ℒₛₑₜ-function₃[V] smallSubsetProjection := by
  have hd : ℒₛₑₜ-relation₄[V] (fun T S Y κ ↦ ∀ b, b ∈ T ↔
      b ∈ subsetsBelowCardinality Y κ ∧ ∃ a ∈ S, b = a ∩ Y) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = smallSubsetProjection (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_smallSubsetProjection]

/-- Inverse image `{a ∈ P_κ(X) | a ∩ Y ∈ C}` under intersection with `Y`. -/
noncomputable def smallSubsetClubLift (C X Y κ : V) : V :=
  sep (subsetsBelowCardinality X κ) (fun a ↦ a ∩ Y ∈ C) (by definability)

@[simp] theorem mem_smallSubsetClubLift {a C X Y κ : V} :
    a ∈ smallSubsetClubLift C X Y κ ↔ a ∈ subsetsBelowCardinality X κ ∧ a ∩ Y ∈ C := mem_sep_iff

instance smallSubsetClubLift.definable : ℒₛₑₜ-function₄[V] smallSubsetClubLift := by
  have hd : ℒₛₑₜ-relation₅[V] (fun D C X Y κ ↦ ∀ a, a ∈ D ↔
      a ∈ subsetsBelowCardinality X κ ∧ a ∩ Y ∈ C) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = smallSubsetClubLift (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_smallSubsetClubLift]

theorem HasChoice.inter_mem_subsetsBelowCardinality (hAC : HasChoice V) {a X Y κ : V}
    (hκ : IsCardinal κ) (ha : a ∈ subsetsBelowCardinality X κ) :
    a ∩ Y ∈ subsetsBelowCardinality Y κ := by
  have hs := ((hAC.mem_subsetsBelowCardinality_iff hκ).mp ha).2
  have hle : a ∩ Y ≤# a := cardLE_of_subset fun _ hx ↦ (mem_inter_iff.mp hx).1
  exact (hAC.mem_subsetsBelowCardinality_iff hκ).mpr
    ⟨fun _ hx ↦ (mem_inter_iff.mp hx).2, hle.trans hs.1, fun h ↦ hs.2 (h.trans hle)⟩

theorem smallSubsetClubLift_closed (hAC : HasChoice V) {C X Y κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hC : IsClosedInSmallSubsets C Y κ) :
    IsClosedInSmallSubsets (smallSubsetClubLift C X Y κ) X κ := by
  refine ⟨fun _ ha ↦ (mem_smallSubsetClubLift.mp ha).1, fun α hα hn f hf ↦ ?_⟩
  have hfP : IsSubsetIncreasingFunction f α (subsetsBelowCardinality X κ) :=
    ⟨mem_function_of_mem_function_of_subset hf.1 fun _ ha ↦ (mem_smallSubsetClubLift.mp ha).1,
     hf.2⟩
  have hSmall := (smallSubsets_club_self hAC hκ hr hω).1.2 α hα hn f hfP
  have hVal (i : V) (hi : i ∈ α) : (f ‘ i) ∩ Y ∈ C :=
    (mem_smallSubsetClubLift.mp (range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hi))).2
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ (f ‘ i) ∩ Y) := by definability
  let g := graphOfDefinable α C (fun i ↦ (f ‘ i) ∩ Y) hDef
  have hg : g ∈ C ^ α := graphOfDefinable_mem_function hDef hVal
  have hgv (i : V) (hi : i ∈ α) : g ‘ i = (f ‘ i) ∩ Y := value_graphOfDefinable hDef hVal hi
  have hgInc : IsSubsetIncreasingFunction g α C := ⟨hg, fun i hi j hj hij ↦ by
    rw [hgv i hi, hgv j hj]
    exact fun x hx ↦ mem_inter_iff.mpr
      ⟨hf.2 i hi j hj hij x (mem_inter_iff.mp hx).1, (mem_inter_iff.mp hx).2⟩⟩
  have hEq : ⋃ˢ range g = (⋃ˢ range f) ∩ Y := mem_ext fun x ↦
    ⟨fun hx ↦ by
      obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hib⟩ := mem_range_iff.mp hb
      have hi := (mem_of_mem_functions hg hib).1
      obtain ⟨hxf, hxY⟩ := mem_inter_iff.mp
        (((value_eq_of_kpair_mem hg hib).symm.trans (hgv i hi)) ▸ hxb)
      exact mem_inter_iff.mpr ⟨mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf.1 hi, hxf⟩, hxY⟩,
     fun hx ↦ by
      obtain ⟨hxU, hxY⟩ := mem_inter_iff.mp hx
      obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp hxU
      obtain ⟨i, hib⟩ := mem_range_iff.mp hb
      have hi := (mem_of_mem_functions hf.1 hib).1
      exact mem_sUnion_iff.mpr ⟨g ‘ i, value_mem_range hg hi,
        (hgv i hi).symm ▸ mem_inter_iff.mpr ⟨(value_eq_of_kpair_mem hf.1 hib).symm ▸ hxb, hxY⟩⟩⟩
  exact mem_smallSubsetClubLift.mpr ⟨hSmall, hEq ▸ hC.2 α hα hn g hgInc⟩

theorem smallSubsetClubLift_unbounded (hAC : HasChoice V) {C X Y κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hYX : Y ⊆ X)
    (hC : IsUnboundedInSmallSubsets C Y κ) :
    IsUnboundedInSmallSubsets (smallSubsetClubLift C X Y κ) X κ := by
  refine ⟨fun _ ha ↦ (mem_smallSubsetClubLift.mp ha).1, fun a ha ↦ ?_⟩
  obtain ⟨b, hb, hab⟩ := hC.2 (a ∩ Y) (hAC.inter_mem_subsetsBelowCardinality hκ ha)
  have has := (hAC.mem_subsetsBelowCardinality_iff hκ).mp ha
  have hbs := (hAC.mem_subsetsBelowCardinality_iff hκ).mp (hC.1 b hb)
  have hUnion : a ∪ b ∈ subsetsBelowCardinality X κ :=
    (hAC.mem_subsetsBelowCardinality_iff hκ).mpr
      ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (has.1 x) fun h ↦ hYX x (hbs.1 x h),
       hAC.union_cardLT (hκ.1.transitive _ hω) has.2 hbs.2⟩
  have hEq : (a ∪ b) ∩ Y = b := mem_ext fun x ↦
    ⟨fun hx ↦ by
      obtain ⟨hxU, hxY⟩ := mem_inter_iff.mp hx
      exact (mem_union_iff.mp hxU).elim (fun h ↦ hab x (mem_inter_iff.mpr ⟨h, hxY⟩)) id,
     fun hx ↦ mem_inter_iff.mpr ⟨mem_union_iff.mpr (Or.inr hx), hbs.1 x hx⟩⟩
  exact ⟨a ∪ b, mem_smallSubsetClubLift.mpr ⟨hUnion, hEq.symm ▸ hb⟩, subset_union_left _ _⟩

theorem smallSubsetClubLift_club (hAC : HasChoice V) {C X Y κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) (hYX : Y ⊆ X)
    (hC : IsClubInSmallSubsets C Y κ) :
    IsClubInSmallSubsets (smallSubsetClubLift C X Y κ) X κ :=
  ⟨smallSubsetClubLift_closed hAC hκ hr hω hC.1,
   smallSubsetClubLift_unbounded hAC hκ hω hYX hC.2⟩

theorem IsStationaryInSmallSubsets.projection (hAC : HasChoice V) {S X Y κ : V}
    (hS : IsStationaryInSmallSubsets S X κ) (hκ : IsCardinal κ) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hYX : Y ⊆ X) :
    IsStationaryInSmallSubsets (smallSubsetProjection S Y κ) Y κ :=
  ⟨fun _ hb ↦ (mem_smallSubsetProjection.mp hb).1, fun C hC ↦ by
    obtain ⟨a, ha⟩ := hS.2 _ (smallSubsetClubLift_club hAC hκ hr hω hYX hC)
    obtain ⟨haS, haLift⟩ := mem_inter_iff.mp ha
    exact ⟨a ∩ Y, mem_inter_iff.mpr
      ⟨mem_smallSubsetProjection.mpr
        ⟨hAC.inter_mem_subsetsBelowCardinality hκ (hS.1 a haS), a, haS, rfl⟩,
       (mem_smallSubsetClubLift.mp haLift).2⟩⟩⟩

theorem IsClubInSmallSubsets.projection_contains_club (hAC : HasChoice V) {C X Y κ : V}
    (hC : IsClubInSmallSubsets C X κ) (hκ : IsCardinal κ) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hYX : Y ⊆ X) :
    ∃ D, IsClubInSmallSubsets D Y κ ∧ D ⊆ smallSubsetProjection C Y κ := by
  obtain ⟨f, hf, hCover, hMono⟩ := hC.exists_monotone_finite_map hAC hκ hr hω
  have hVal (s : V) (hs : s ∈ finiteSubsets Y) : (f ‘ s) ∩ Y ∈ subsetsBelowCardinality Y κ :=
    hAC.inter_mem_subsetsBelowCardinality hκ (hC.1.1 _
      (range_subset_of_mem_function hf _ (value_mem_range hf (finiteSubsets_mono hYX s hs))))
  have hDef : ℒₛₑₜ-function₁[V] (fun s ↦ (f ‘ s) ∩ Y) := by definability
  let g := graphOfDefinable (finiteSubsets Y) (subsetsBelowCardinality Y κ)
    (fun s ↦ (f ‘ s) ∩ Y) hDef
  have hg : g ∈ (subsetsBelowCardinality Y κ) ^ (finiteSubsets Y) :=
    graphOfDefinable_mem_function hDef hVal
  have hgv (s : V) (hs : s ∈ finiteSubsets Y) : g ‘ s = (f ‘ s) ∩ Y :=
    value_graphOfDefinable hDef hVal hs
  refine ⟨finiteSubsetFunctionClosedSets g Y κ,
    finiteSubsetFunctionClosedSets_club hAC hκ hr hω hg, fun b hb ↦ ?_⟩
  obtain ⟨hbP, hbClosed⟩ := mem_finiteSubsetFunctionClosedSets.mp hb
  have hbY := (mem_subsetsBelowCardinality.mp hbP).1
  have hbX : b ⊆ X := subset_trans hbY hYX
  let H := image f (finiteSubsets b)
  have hHC : H ⊆ C := image_subset_of_mem_function hf
  have hImage (s : V) (hs : s ∈ finiteSubsets b) : f ‘ s ∈ H := by
    obtain ⟨_, _, hsa⟩ := exists_of_mem_function hf s (finiteSubsets_mono hbX s hs)
    exact (value_eq_of_kpair_mem hf hsa).symm ▸ mem_image_iff.mpr ⟨s, hs, hsa⟩
  have hDir : IsInclusionDirected H :=
    ⟨⟨f ‘ ∅, hImage ∅ (mem_finiteSubsets.mpr ⟨empty_subset b, IsFinite.of_mem_ω zero_mem_ω⟩)⟩,
     fun _ ha _ hc ↦ by
      obtain ⟨s, hs, hsa⟩ := mem_image_iff.mp ha
      obtain ⟨t, ht, htc⟩ := mem_image_iff.mp hc
      have hs' := mem_finiteSubsets.mp hs
      have ht' := mem_finiteSubsets.mp ht
      have hst : s ∪ t ∈ finiteSubsets b := mem_finiteSubsets.mpr
        ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hs'.1 x) (ht'.1 x), hs'.2.union ht'.2⟩
      exact ⟨f ‘ (s ∪ t), hImage _ hst,
        value_eq_of_kpair_mem hf hsa ▸ hMono s (finiteSubsets_mono hbX s hs)
          _ (finiteSubsets_mono hbX _ hst) (subset_union_left _ _),
        value_eq_of_kpair_mem hf htc ▸ hMono t (finiteSubsets_mono hbX t ht)
          _ (finiteSubsets_mono hbX _ hst) (subset_union_right _ _)⟩⟩
  have hSmallFin :=
    hAC.finiteSubsets_cardLT hκ hω ((hAC.mem_subsetsBelowCardinality_iff hκ).mp hbP).2
  have hle := hAC.image_cardLE_of_subset hf (finiteSubsets_mono hbX)
  have hUnionC := hC.1.sUnion_mem_of_directed hAC hκ hDir hHC
    ⟨hle.trans hSmallFin.1, fun h ↦ hSmallFin.2 (h.trans hle)⟩
  have hEq : (⋃ˢ H) ∩ Y = b := subset_antisymm
    (fun x hx ↦ by
      obtain ⟨hxU, hxY⟩ := mem_inter_iff.mp hx
      obtain ⟨a, ha, hxa⟩ := mem_sUnion_iff.mp hxU
      obtain ⟨s, hs, hsa⟩ := mem_image_iff.mp ha
      exact hbClosed s hs x ((hgv s (finiteSubsets_mono hbY s hs)).symm ▸
        mem_inter_iff.mpr ⟨(value_eq_of_kpair_mem hf hsa).symm ▸ hxa, hxY⟩))
    (fun x hx ↦ by
      have hs : ({x} : V) ∈ finiteSubsets b := mem_finiteSubsets.mpr
        ⟨fun _ hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx, IsFinite.singleton x⟩
      exact mem_inter_iff.mpr ⟨mem_sUnion_iff.mpr ⟨f ‘ {x}, hImage _ hs,
        hCover _ (finiteSubsets_mono hbX _ hs) x (by simp)⟩, hbY x hx⟩)
  exact mem_smallSubsetProjection.mpr ⟨hbP, ⋃ˢ H, hUnionC, hEq.symm⟩

theorem IsStationaryInSmallSubsets.lift (hAC : HasChoice V) {S X Y κ : V}
    (hS : IsStationaryInSmallSubsets S Y κ) (hκ : IsCardinal κ) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hYX : Y ⊆ X) :
    IsStationaryInSmallSubsets (smallSubsetClubLift S X Y κ) X κ :=
  ⟨fun _ ha ↦ (mem_smallSubsetClubLift.mp ha).1, fun C hC ↦ by
    obtain ⟨D, hD, hDC⟩ := hC.projection_contains_club hAC hκ hr hω hYX
    obtain ⟨b, hb⟩ := hS.2 D hD
    obtain ⟨hbS, hbD⟩ := mem_inter_iff.mp hb
    obtain ⟨_, a, haC, hba⟩ := mem_smallSubsetProjection.mp (hDC b hbD)
    exact ⟨a, mem_inter_iff.mpr
      ⟨mem_smallSubsetClubLift.mpr ⟨hC.1.1 a haC, hba ▸ hbS⟩, haC⟩⟩⟩

/-! ### Element-valued and countable-output finitary club bases -/

/-- Closure of `a` under an element-valued operation `f` on finite subsets (including `∅`). -/
def IsClosedUnderFiniteElementFunction (f a : V) : Prop :=
  ∀ s ∈ finiteSubsets a, f ‘ s ∈ a

instance IsClosedUnderFiniteElementFunction.definable :
    ℒₛₑₜ-relation[V] IsClosedUnderFiniteElementFunction := by
  unfold IsClosedUnderFiniteElementFunction; definability

noncomputable def finiteElementFunctionClosedSets (f X κ : V) : V :=
  sep (subsetsBelowCardinality X κ)
    (fun a ↦ IsClosedUnderFiniteElementFunction f a) (by definability)

@[simp] theorem mem_finiteElementFunctionClosedSets {f X κ a : V} :
    a ∈ finiteElementFunctionClosedSets f X κ ↔
      a ∈ subsetsBelowCardinality X κ ∧ IsClosedUnderFiniteElementFunction f a := mem_sep_iff

instance finiteElementFunctionClosedSets.definable :
    ℒₛₑₜ-function₃[V] finiteElementFunctionClosedSets := by
  have hd : ℒₛₑₜ-relation₄[V] (fun C f X κ ↦ ∀ a, a ∈ C ↔
      a ∈ subsetsBelowCardinality X κ ∧ IsClosedUnderFiniteElementFunction f a) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = finiteElementFunctionClosedSets (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_finiteElementFunctionClosedSets]

theorem exists_singleton_finiteSubsetFunction (hAC : HasChoice V) {f X κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hf : f ∈ X ^ (finiteSubsets X)) :
    ∃ g ∈ (subsetsBelowCardinality X κ) ^ (finiteSubsets X),
      (∀ s ∈ finiteSubsets X, g ‘ s = {f ‘ s}) ∧
      finiteSubsetFunctionClosedSets g X κ = finiteElementFunctionClosedSets f X κ := by
  have hVal (s : V) (hs : s ∈ finiteSubsets X) : ({f ‘ s} : V) ∈ subsetsBelowCardinality X κ := by
    have hv := range_subset_of_mem_function hf _ (value_mem_range hf hs)
    have hFin := IsFinite.singleton (f ‘ s)
    exact (hAC.mem_subsetsBelowCardinality_iff hκ).mpr
      ⟨fun _ hx ↦ (mem_singleton_iff.mp hx).symm ▸ hv,
       hFin.cardLE_of_omega_subset (hκ.1.transitive _ hω),
       hFin.not_cardLE_of_omega_subset (hκ.1.transitive _ hω)⟩
  have hDef : ℒₛₑₜ-function₁[V] (fun s ↦ ({f ‘ s} : V)) := by definability
  let g := graphOfDefinable (finiteSubsets X) (subsetsBelowCardinality X κ)
    (fun s ↦ ({f ‘ s} : V)) hDef
  have hgv (s : V) (hs : s ∈ finiteSubsets X) : g ‘ s = {f ‘ s} :=
    value_graphOfDefinable hDef hVal hs
  refine ⟨g, graphOfDefinable_mem_function hDef hVal, hgv, mem_ext fun a ↦ ?_⟩
  simp only [mem_finiteSubsetFunctionClosedSets, mem_finiteElementFunctionClosedSets]
  refine ⟨fun ⟨ha, hc⟩ ↦ ⟨ha, fun s hs ↦ ?_⟩, fun ⟨ha, hc⟩ ↦ ⟨ha, fun s hs _ hx ↦ ?_⟩⟩
  · have he := hgv s (finiteSubsets_mono (mem_subsetsBelowCardinality.mp ha).1 s hs)
    exact hc s hs _ (he.symm ▸ (by simp : f ‘ s ∈ ({f ‘ s} : V)))
  · have he := hgv s (finiteSubsets_mono (mem_subsetsBelowCardinality.mp ha).1 s hs)
    exact (mem_singleton_iff.mp (he ▸ hx)).symm ▸ hc s hs

theorem finiteElementFunctionClosedSets_club (hAC : HasChoice V) {f X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hf : f ∈ X ^ (finiteSubsets X)) :
    IsClubInSmallSubsets (finiteElementFunctionClosedSets f X κ) X κ := by
  obtain ⟨g, hg, _, he⟩ := exists_singleton_finiteSubsetFunction hAC hκ hω hf
  exact he ▸ finiteSubsetFunctionClosedSets_club hAC hκ hr hω hg

theorem IsClosedUnderFiniteElementFunction.nonempty {f a : V}
    (ha : IsClosedUnderFiniteElementFunction f a) : IsNonempty a :=
  ⟨f ‘ ∅, ha ∅ (mem_finiteSubsets.mpr ⟨empty_subset a, IsFinite.of_mem_ω zero_mem_ω⟩)⟩

theorem nonempty_of_mem_finiteElementFunctions {f X : V}
    (hf : f ∈ X ^ (finiteSubsets X)) : IsNonempty X :=
  ⟨f ‘ ∅, range_subset_of_mem_function hf _ (value_mem_range hf
    (mem_finiteSubsets.mpr ⟨empty_subset X, IsFinite.of_mem_ω zero_mem_ω⟩))⟩

/-- Closure of `a` under a countable family of element-valued operations on finite subsets. -/
def IsClosedUnderCountableFiniteFunctions (q a : V) : Prop :=
  ∀ s ∈ finiteSubsets a, ∀ n ∈ (ω : V), (q ‘ s) ‘ n ∈ a

instance IsClosedUnderCountableFiniteFunctions.definable :
    ℒₛₑₜ-relation[V] IsClosedUnderCountableFiniteFunctions := by
  unfold IsClosedUnderCountableFiniteFunctions; definability

noncomputable def countableFiniteFunctionClosedSets (q X κ : V) : V :=
  sep (subsetsBelowCardinality X κ)
    (fun a ↦ IsClosedUnderCountableFiniteFunctions q a) (by definability)

@[simp] theorem mem_countableFiniteFunctionClosedSets {q X κ a : V} :
    a ∈ countableFiniteFunctionClosedSets q X κ ↔
      a ∈ subsetsBelowCardinality X κ ∧ IsClosedUnderCountableFiniteFunctions q a := mem_sep_iff

instance countableFiniteFunctionClosedSets.definable :
    ℒₛₑₜ-function₃[V] countableFiniteFunctionClosedSets := by
  have hd : ℒₛₑₜ-relation₄[V] (fun C q X κ ↦ ∀ a, a ∈ C ↔
      a ∈ subsetsBelowCardinality X κ ∧
        IsClosedUnderCountableFiniteFunctions q a) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = countableFiniteFunctionClosedSets (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_countableFiniteFunctionClosedSets]

theorem countableFiniteFunctionClosedSets_eq {q f X κ : V}
    (hq : q ∈ ((X ^ (ω : V)) ^ (finiteSubsets X)))
    (hRange : ∀ s ∈ finiteSubsets X, range (q ‘ s) = f ‘ s) :
    countableFiniteFunctionClosedSets q X κ = finiteSubsetFunctionClosedSets f X κ := by
  refine mem_ext fun a ↦ ?_
  simp only [mem_countableFiniteFunctionClosedSets, mem_finiteSubsetFunctionClosedSets]
  refine ⟨fun ⟨ha, hc⟩ ↦ ⟨ha, fun s hs x hx ↦ ?_⟩, fun ⟨ha, hc⟩ ↦ ⟨ha, fun s hs n hn ↦ ?_⟩⟩
  · have hsX := finiteSubsets_mono (mem_subsetsBelowCardinality.mp ha).1 s hs
    have he := range_subset_of_mem_function hq _ (value_mem_range hq hsX)
    obtain ⟨n, hnx⟩ := mem_range_iff.mp ((hRange s hsX).symm ▸ hx)
    exact value_eq_of_kpair_mem he hnx ▸ hc s hs n (mem_of_mem_functions he hnx).1
  · have hsX := finiteSubsets_mono (mem_subsetsBelowCardinality.mp ha).1 s hs
    have he := range_subset_of_mem_function hq _ (value_mem_range hq hsX)
    exact hc s hs _ (hRange s hsX ▸ value_mem_range he hn)

theorem countableFiniteFunctionClosedSets_club (hAC : HasChoice V) {q X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hq : q ∈ ((X ^ (ω : V)) ^ (finiteSubsets X))) :
    IsClubInSmallSubsets (countableFiniteFunctionClosedSets q X κ) X κ := by
  have hωSmall : (ω : V) <# κ := (cardLT_iff_mem_of_isCardinal isCardinal_ω hκ).mpr hω
  have hVal (s : V) (hs : s ∈ finiteSubsets X) : range (q ‘ s) ∈ subsetsBelowCardinality X κ := by
    have he := range_subset_of_mem_function hq _ (value_mem_range hq hs)
    have hle := hAC.range_cardLE he
    exact (hAC.mem_subsetsBelowCardinality_iff hκ).mpr
      ⟨range_subset_of_mem_function he, hle.trans hωSmall.1, fun h ↦ hωSmall.2 (h.trans hle)⟩
  have hDef : ℒₛₑₜ-function₁[V] (fun s ↦ range (q ‘ s)) := by definability
  let f := graphOfDefinable (finiteSubsets X) (subsetsBelowCardinality X κ)
    (fun s ↦ range (q ‘ s)) hDef
  have hf : f ∈ (subsetsBelowCardinality X κ) ^ (finiteSubsets X) :=
    graphOfDefinable_mem_function hDef hVal
  have hRange (s : V) (hs : s ∈ finiteSubsets X) : range (q ‘ s) = f ‘ s :=
    (value_graphOfDefinable hDef hVal hs).symm
  rw [countableFiniteFunctionClosedSets_eq hq hRange]
  exact finiteSubsetFunctionClosedSets_club hAC hκ hr hω hf

theorem IsClubInSmallSubsets.exists_countable_finite_function_subclub
    (hAC : HasChoice V) {C X : V}
    (hC : IsClubInSmallSubsets C X (hartogs (ω : V))) (hX : IsNonempty X) :
    ∃ q ∈ ((X ^ (ω : V)) ^ (finiteSubsets X)),
      countableFiniteFunctionClosedSets q X (hartogs (ω : V)) ⊆ C ∧
      IsClubInSmallSubsets (countableFiniteFunctionClosedSets q X (hartogs (ω : V)))
        X (hartogs (ω : V)) := by
  have hκ := hartogs_isCardinal (ω : V)
  have hr := hAC.hartogs_isRegular isCardinal_ω (subset_refl (ω : V))
  have hω : (ω : V) ∈ hartogs (ω : V) := self_mem_hartogs_of_isOrdinal isCardinal_ω.1
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨f, hf, hCover, hMono⟩ := hC.exists_monotone_finite_map hAC hκ hr hω
  have hsX (s : V) (hs : s ∈ finiteSubsets X) : s ∪ {x₀} ∈ finiteSubsets X := by
    obtain ⟨hsSub, hsFin⟩ := mem_finiteSubsets.mp hs
    exact mem_finiteSubsets.mpr ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hsSub x)
      (fun h ↦ (mem_singleton_iff.mp h).symm ▸ hx₀), hsFin.union (IsFinite.singleton x₀)⟩
  have hVal (s : V) (hs : s ∈ finiteSubsets X) : f ‘ (s ∪ {x₀}) ∈ C :=
    range_subset_of_mem_function hf _ (value_mem_range hf (hsX s hs))
  have hDef : ℒₛₑₜ-function₁[V] (fun s ↦ f ‘ (s ∪ {x₀})) := by definability
  let g := graphOfDefinable (finiteSubsets X) C (fun s ↦ f ‘ (s ∪ {x₀})) hDef
  have hg : g ∈ C ^ (finiteSubsets X) := graphOfDefinable_mem_function hDef hVal
  have hgv (s : V) (hs : s ∈ finiteSubsets X) : g ‘ s = f ‘ (s ∪ {x₀}) :=
    value_graphOfDefinable hDef hVal hs
  have hgCover (s : V) (hs : s ∈ finiteSubsets X) : s ⊆ g ‘ s := by
    rw [hgv s hs]; exact subset_trans (subset_union_left _ _) (hCover _ (hsX s hs))
  have hgMono : ∀ s ∈ finiteSubsets X, ∀ t ∈ finiteSubsets X, s ⊆ t → g ‘ s ⊆ g ‘ t :=
    fun s hs t ht hst ↦ by
      rw [hgv s hs, hgv t ht]
      exact hMono _ (hsX s hs) _ (hsX t ht) fun x hx ↦
        (mem_union_iff.mp hx).elim (fun h ↦ mem_union_iff.mpr (Or.inl (hst x h)))
          fun h ↦ mem_union_iff.mpr (Or.inr h)
  have hgp := mem_function_of_mem_function_of_subset hg hC.1.1
  have hTotal : ∀ s ∈ finiteSubsets X, ∃ e ∈ X ^ (ω : V), range e = g ‘ s := fun s hs ↦ by
    have hgsSmall := (hAC.mem_subsetsBelowCardinality_iff hκ).mp
      (range_subset_of_mem_function hgp _ (value_mem_range hgp hs))
    have hNonempty : IsNonempty (g ‘ s) := by
      rw [hgv s hs]
      exact ⟨x₀, hCover _ (hsX s hs) x₀ (mem_union_iff.mpr (Or.inr (by simp)))⟩
    obtain ⟨e, he, hRange⟩ := exists_surjection_of_cardLE hNonempty
      (hAC.cardLE_of_cardLT_hartogs hgsSmall.2)
    exact ⟨e, mem_function_of_mem_function_of_subset he hgsSmall.1, hRange⟩
  obtain ⟨q, hq, hRange⟩ := hAC.select_definable_relation (finiteSubsets X) (X ^ (ω : V))
    (fun s e ↦ range e = g ‘ s) (by definability) hTotal
  have he := countableFiniteFunctionClosedSets_eq (κ := hartogs (ω : V)) hq hRange
  exact ⟨q, hq, he ▸ closedSets_subset_of_monotone_club_map hAC hκ hω hC.1 hg hgCover hgMono,
    he ▸ finiteSubsetFunctionClosedSets_club hAC hκ hr hω hgp⟩

/-! ### Finite arity coding, ordinal padding, compression, and Kueker's club basis theorem -/

theorem omegaPairCode_left_subset {a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    a ⊆ omegaPairCode a b := by
  have : IsOrdinal a := IsOrdinal.nat ha
  have : IsOrdinal b := IsOrdinal.nat hb
  exact subset_ordAdd_right _ a

theorem omegaPairCode_right_subset {a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    b ⊆ omegaPairCode a b := by
  have : IsOrdinal a := IsOrdinal.nat ha
  have : IsOrdinal b := IsOrdinal.nat hb
  have hsum : b ⊆ ordAdd a b := subset_ordAdd_right a b
  by_cases hs0 : ordAdd a b = 0
  · have : b = ∅ := subset_empty_iff_eq_empty.mp (by simpa [hs0, zero_def] using hsum)
    rw [this]; exact empty_subset _
  · have h1 : (1 : V) ⊆ ordAdd a b := fun x hx ↦ by
      have hx0 : x = 0 := by simpa only [one_def, mem_singleton_iff] using hx
      have hne : ordAdd a b ≠ ∅ := by simpa [zero_def] using hs0
      simpa [hx0, zero_def] using IsOrdinal.empty_mem_iff_nonempty.mpr
        (ne_empty_iff_isNonempty.mp hne)
    have hmul : ordAdd a b ⊆ ordMul (ordAdd a b) (ordAdd a b) := by
      have : IsOrdinal (1 : V) := IsOrdinal.nat one_mem_ω
      have hm := ordMul_mono_right (ordAdd a b) h1
      simpa using hm
    exact subset_trans hsum (subset_trans hmul (subset_ordAdd_left _ a))

/-- Arity code reserving `0` and `1` while encoding a finite input size `k` and output index `n`. -/
noncomputable def finiteArityCode (k n : V) : V := succ (succ (omegaPairCode k n))

instance finiteArityCode.definable : ℒₛₑₜ-function₂[V] finiteArityCode := by
  unfold finiteArityCode; definability

theorem finiteArityCode_mem_omega {k n : V} (hk : k ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    finiteArityCode k n ∈ (ω : V) :=
  ω_succ_closed (ω_succ_closed (omegaPairCode_mem_ω hk hn))

theorem finiteArityCode_injective {k n l m : V}
    (hk : k ∈ (ω : V)) (hn : n ∈ (ω : V)) (hl : l ∈ (ω : V)) (hm : m ∈ (ω : V))
    (he : finiteArityCode k n = finiteArityCode l m) : k = l ∧ n = m :=
  omegaPairCode_inj hk hn hl hm (succ_inj.mp (succ_inj.mp he))

theorem finiteArityCode_input_subset {k n : V} (hk : k ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    k ⊆ finiteArityCode k n :=
  subset_trans (omegaPairCode_left_subset hk hn)
    (subset_trans (mem_subset_refl _) (mem_subset_refl _))

theorem two_subset_finiteArityCode {k n : V} (hk : k ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    (2 : V) ⊆ finiteArityCode k n := by
  have : IsOrdinal (omegaPairCode k n) := IsOrdinal.nat (omegaPairCode_mem_ω hk hn)
  have h0 : (0 : V) ∈ succ (omegaPairCode k n) := by
    rcases IsOrdinal.subset_iff.mp (empty_subset (omegaPairCode k n)) with he | hm
    · exact mem_succ_iff.mpr (Or.inl he)
    · exact mem_succ_iff.mpr (Or.inr hm)
  have h1 : (1 : V) ⊆ succ (omegaPairCode k n) := fun x hx ↦ by
    have hx0 : x = 0 := by simpa only [one_def, mem_singleton_iff] using hx
    exact hx0.symm ▸ h0
  intro x hx
  rcases (mem_two_iff x).mp hx with rfl | rfl
  · exact mem_succ_iff.mpr (Or.inr h0)
  · have : IsOrdinal (1 : V) := IsOrdinal.nat one_mem_ω
    rcases IsOrdinal.subset_iff.mp h1 with he | hm
    · exact mem_succ_iff.mpr (Or.inl he)
    · exact mem_succ_iff.mpr (Or.inr hm)

theorem CardEQ.insert_succ {s n x : V} (hs : s ≋ n) (hx : x ∉ s) :
    insert x s ≋ succ n := by
  obtain ⟨e, he⟩ := hs.symm.exists_bijective
  have : IsFunction e := IsFunction.of_mem he.1
  have hn : n ∉ domain e := by rw [domain_eq_of_mem_function he.1]; exact mem_irrefl n
  let g := insert ⟨n, x⟩ₖ e
  have : IsFunction g := IsFunction.insert e n x hn
  have hg : g ∈ (insert x s) ^ (succ n) := by
    have h := IsFunction.mem_function g
    simpa only [g, domain_insert, range_insert,
      domain_eq_of_mem_function he.1, he.2.2, succ] using h
  have hInj : Injective g := fun a b y ha hb ↦ by
    have ha' : (a = n ∧ y = x) ∨ ⟨a, y⟩ₖ ∈ e := by simpa only [g, mem_insert, kpair_iff] using ha
    have hb' : (b = n ∧ y = x) ∨ ⟨b, y⟩ₖ ∈ e := by simpa only [g, mem_insert, kpair_iff] using hb
    rcases ha' with ⟨rfl, rfl⟩ | ha'
    · rcases hb' with ⟨rfl, _⟩ | hb'
      · rfl
      · exact (hx ((mem_of_mem_functions he.1 hb').2)).elim
    · rcases hb' with ⟨rfl, rfl⟩ | hb'
      · exact (hx ((mem_of_mem_functions he.1 ha').2)).elim
      · exact he.2.1 _ _ _ ha' hb'
  exact (CardEQ.of_bijective ⟨hg, hInj, by simp only [g, range_insert, he.2.2]⟩).symm

theorem finite_subset_has_strict_upper_bound {a s : V} (ha : IsNonempty a)
    (hOrd : ∀ x ∈ a, IsOrdinal x) (hNext : ∀ x ∈ a, ∃ y ∈ a, x ∈ y)
    (hs : IsFinite s) (hsa : s ⊆ a) : ∃ y ∈ a, ∀ x ∈ s, x ∈ y :=
  finiteSet_induction (P := fun s : V ↦ s ⊆ a → ∃ y ∈ a, ∀ x ∈ s, x ∈ y) (by definability)
    (fun _ ↦ by obtain ⟨y, hy⟩ := ha; exact ⟨y, hy, fun _ hx ↦ (not_mem_empty hx).elim⟩)
    (fun x t ih hta ↦ by
      have hx : x ∈ a := hta x (mem_insert.mpr (Or.inl rfl))
      obtain ⟨y, hy, hyt⟩ := ih fun _ hz ↦ hta _ (mem_insert.mpr (Or.inr hz))
      have : IsOrdinal x := hOrd x hx
      have : IsOrdinal y := hOrd y hy
      rcases IsOrdinal.subset_or_supset x y with hxy | hyx
      · obtain ⟨z, hz, hyz⟩ := hNext y hy
        have hxz : x ∈ z := (IsOrdinal.subset_iff.mp hxy).elim (fun he ↦ he.symm ▸ hyz)
          ((hOrd z hz).transitive _ hyz _)
        exact ⟨z, hz, fun w hw ↦ (mem_insert.mp hw).elim (fun he ↦ he.symm ▸ hxz)
          fun hm ↦ (hOrd z hz).transitive _ hyz _ (hyt w hm)⟩
      · obtain ⟨z, hz, hxz⟩ := hNext x hx
        exact ⟨z, hz, fun w hw ↦ (mem_insert.mp hw).elim (fun he ↦ he.symm ▸ hxz)
          fun hm ↦ (hOrd z hz).transitive _ hxz _ (hyx w (hyt w hm))⟩) hs hsa

theorem finite_ordinal_subset_padding {a s k n : V} (ha : IsNonempty a)
    (hOrd : ∀ x ∈ a, IsOrdinal x) (hNext : ∀ x ∈ a, ∃ y ∈ a, x ∈ y)
    (hsa : s ⊆ a) (hk : k ∈ (ω : V)) (hs : s ≋ k) (hn : n ∈ (ω : V)) (hkn : k ⊆ n) :
    ∃ t ∈ finiteSubsets a, s ⊆ t ∧ t ≋ n ∧ ∀ x ∈ s, ∀ y ∈ t, y ∉ s → x ∈ y :=
  naturalNumber_induction
    (P := fun n : V ↦ k ⊆ n →
      ∃ t ∈ finiteSubsets a, s ⊆ t ∧ t ≋ n ∧ ∀ x ∈ s, ∀ y ∈ t, y ∉ s → x ∈ y)
    (by definability)
    (fun hk0 ↦ by
      have he : k = 0 := subset_empty_iff_eq_empty.mp hk0
      exact ⟨s, mem_finiteSubsets.mpr ⟨hsa, k, hk, hs⟩, subset_refl s, he ▸ hs,
        fun _ _ _ hy hys ↦ (hys hy).elim⟩)
    (fun m hm ih hks ↦ by
      have : IsOrdinal k := IsOrdinal.nat hk
      have : IsOrdinal m := IsOrdinal.nat hm
      by_cases he : k = succ m
      · exact ⟨s, mem_finiteSubsets.mpr ⟨hsa, k, hk, hs⟩, subset_refl s, he ▸ hs,
          fun _ _ _ hy hys ↦ (hys hy).elim⟩
      have hkm : k ⊆ m := (mem_succ_iff.mp ((IsOrdinal.subset_iff.mp hks).resolve_left he)).elim
        (fun he' ↦ he' ▸ subset_refl k) ((IsOrdinal.nat hm).transitive _)
      obtain ⟨t, ht, hst, htm, hInitial⟩ := ih hkm
      obtain ⟨y, hy, hAbove⟩ := finite_subset_has_strict_upper_bound ha hOrd hNext
        (mem_finiteSubsets.mp ht).2 (mem_finiteSubsets.mp ht).1
      have hyt : y ∉ t := fun h ↦ mem_irrefl y (hAbove y h)
      exact ⟨insert y t, mem_finiteSubsets.mpr
        ⟨fun z hz ↦ (mem_insert.mp hz).elim (fun he' ↦ he'.symm ▸ hy)
           ((mem_finiteSubsets.mp ht).1 z),
         (IsFinite.singleton y).union (mem_finiteSubsets.mp ht).2⟩,
        fun _ hz ↦ mem_insert.mpr (Or.inr (hst _ hz)), htm.insert_succ hyt,
        fun x hx z hz hzs ↦ (mem_insert.mp hz).elim (fun he' ↦ he'.symm ▸ hAbove x (hst x hx))
          fun hzt ↦ hInitial x hx z hzt hzs⟩) n hn hkn

theorem eq_of_subset_of_cardEQ_finite {s t k : V} (hk : k ∈ (ω : V))
    (hs : s ≋ k) (ht : t ≋ k) (hst : s ⊆ t) : s = t := by
  refine subset_antisymm hst fun x hx ↦ ?_
  by_contra hxs
  have hInsert : insert x s ⊆ t := fun y hy ↦
    (mem_insert.mp hy).elim (fun he ↦ he.symm ▸ hx) (hst y)
  exact not_cardLE_succ_of_mem_ω hk
    ((hs.insert_succ hxs).ge.trans ((cardLE_of_subset hInsert).trans ht.le))

theorem finite_ordinal_initial_subset_unique {s t u k : V} (hk : k ∈ (ω : V))
    (hs : s ⊆ u) (ht : t ⊆ u) (hsk : s ≋ k) (htk : t ≋ k)
    (hsInit : ∀ x ∈ s, ∀ y ∈ u, y ∉ s → x ∈ y)
    (htInit : ∀ x ∈ t, ∀ y ∈ u, y ∉ t → x ∈ y) : s = t := by
  by_cases hst : s ⊆ t
  · exact eq_of_subset_of_cardEQ_finite hk hsk htk hst
  · have hts : t ⊆ s := by
      have hWitness : ∃ x ∈ s, x ∉ t := by
        by_contra hNo
        refine hst fun x hx ↦ ?_
        by_contra hxt; exact hNo ⟨x, hx, hxt⟩
      obtain ⟨x, hxs, hxt⟩ := hWitness
      intro y hyt
      by_contra hys
      exact mem_asymm (hsInit x hxs y (ht y hyt) hys) (htInit y hyt x (hs x hxs) hxt)
    exact (eq_of_subset_of_cardEQ_finite hk htk hsk hts).symm

/-- `t` encodes an initial finite subset `s` and output index `n` through its cardinality. -/
def IsFiniteArityInput (t s n : V) : Prop :=
  ∃ k ∈ (ω : V), n ∈ (ω : V) ∧ s ⊆ t ∧ s ≋ k ∧ t ≋ finiteArityCode k n ∧
    ∀ x ∈ s, ∀ y ∈ t, y ∉ s → x ∈ y

instance IsFiniteArityInput.definable : ℒₛₑₜ-relation₃[V] IsFiniteArityInput := by
  unfold IsFiniteArityInput; definability

theorem IsFiniteArityInput.unique {t s u n m : V}
    (h : IsFiniteArityInput t s n) (h' : IsFiniteArityInput t u m) : s = u ∧ n = m := by
  obtain ⟨k, hk, hn, hst, hsk, htk, hsInit⟩ := h
  obtain ⟨l, hl, hm, hut, hul, htl, huInit⟩ := h'
  have he := IsCardinal.eq_of_cardEQ
    (isCardinal_of_mem_ω (finiteArityCode_mem_omega hk hn))
    (isCardinal_of_mem_ω (finiteArityCode_mem_omega hl hm)) (htk.symm.trans htl)
  obtain ⟨rfl, rfl⟩ := finiteArityCode_injective hk hn hl hm he
  exact ⟨finite_ordinal_initial_subset_unique hk hst hut hsk hul hsInit huInit, rfl⟩

theorem IsFiniteArityInput.not_singleton {t s n x : V} (h : IsFiniteArityInput t s n) :
    t ≠ {x} := fun he ↦ by
  obtain ⟨k, hk, hn, _, _, htk, _⟩ := h
  have hOne : ({x} : V) ≋ (1 : V) := by
    simpa [succ, one_def, zero_def] using (CardEQ.refl (∅ : V)).insert_succ (not_mem_empty (x := x))
  have he1 := IsCardinal.eq_of_cardEQ
    (isCardinal_of_mem_ω (finiteArityCode_mem_omega hk hn))
    (isCardinal_of_mem_ω one_mem_ω) (htk.symm.trans (he.symm ▸ hOne))
  have h21 : (2 : V) ⊆ (1 : V) := he1 ▸ two_subset_finiteArityCode hk hn
  exact mem_irrefl (1 : V) (h21 1 ((mem_two_iff 1).mpr (Or.inr rfl)))

def FiniteCompressionRule (q K t y : V) : Prop :=
  (∀ x ∈ K, t = {x} → y = succ x) ∧
  ∀ s ∈ finiteSubsets K, ∀ n ∈ (ω : V), IsFiniteArityInput t s n → y = (q ‘ s) ‘ n

instance FiniteCompressionRule.definable : ℒₛₑₜ-relation₄[V] FiniteCompressionRule := by
  unfold FiniteCompressionRule; definability

theorem exists_finiteElementFunction_compression_on_cardinal (hAC : HasChoice V) {q K : V}
    (hK : IsCardinal K) (hωK : (ω : V) ⊆ K)
    (hq : q ∈ ((K ^ (ω : V)) ^ (finiteSubsets K))) :
    ∃ f ∈ K ^ (finiteSubsets K), ∀ a ⊆ K,
      IsClosedUnderFiniteElementFunction f a → IsClosedUnderCountableFiniteFunctions q a := by
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hK hωK
  have hTotal : ∀ t ∈ finiteSubsets K, ∃ y ∈ K, FiniteCompressionRule q K t y := fun t _ ↦ by
    by_cases hCode : ∃ s ∈ finiteSubsets K, ∃ n ∈ (ω : V), IsFiniteArityInput t s n
    · obtain ⟨s, hs, n, hn, hInput⟩ := hCode
      have he := range_subset_of_mem_function hq _ (value_mem_range hq hs)
      exact ⟨(q ‘ s) ‘ n, range_subset_of_mem_function he _ (value_mem_range he hn),
        fun _ _ htx ↦ (hInput.not_singleton htx).elim,
        fun _ _ _ _ hInput' ↦ by obtain ⟨rfl, rfl⟩ := hInput.unique hInput'; rfl⟩
    · by_cases hSingle : ∃ x ∈ K, t = {x}
      · obtain ⟨x, hx, htx⟩ := hSingle
        exact ⟨succ x, hLim.succ_mem hx,
          fun _ _ htz ↦ congrArg succ
            (mem_singleton_iff.mp ((htx.symm.trans htz) ▸ (by simp : x ∈ ({x} : V)))),
          fun s hs n hn hInput ↦ (hCode ⟨s, hs, n, hn, hInput⟩).elim⟩
      · exact ⟨0, hωK 0 zero_mem_ω,
          fun x hx htx ↦ (hSingle ⟨x, hx, htx⟩).elim,
          fun s hs n hn hInput ↦ (hCode ⟨s, hs, n, hn, hInput⟩).elim⟩
  obtain ⟨f, hf, hRule⟩ := hAC.select_definable_relation (finiteSubsets K) K
    (FiniteCompressionRule q K) (by definability) hTotal
  refine ⟨f, hf, fun a ha hClosed s hs n hn ↦ ?_⟩
  have hOrd : ∀ x ∈ a, IsOrdinal x := fun x hx ↦ hK.1.of_mem (ha x hx)
  have hNext : ∀ x ∈ a, ∃ y ∈ a, x ∈ y := fun x hx ↦ by
    have hsA : ({x} : V) ∈ finiteSubsets a := mem_finiteSubsets.mpr
      ⟨fun _ hz ↦ (mem_singleton_iff.mp hz).symm ▸ hx, IsFinite.singleton x⟩
    have he := (hRule {x} (finiteSubsets_mono ha _ hsA)).1 x (ha x hx) rfl
    exact ⟨succ x, he ▸ hClosed {x} hsA, mem_succ_self x⟩
  obtain ⟨k, hk, hsk⟩ := (mem_finiteSubsets.mp hs).2
  obtain ⟨t, ht, hst, hSize, hInit⟩ := finite_ordinal_subset_padding hClosed.nonempty hOrd hNext
    (mem_finiteSubsets.mp hs).1 hk hsk (finiteArityCode_mem_omega hk hn)
    (finiteArityCode_input_subset hk hn)
  have he := (hRule t (finiteSubsets_mono ha t ht)).2 s (finiteSubsets_mono ha s hs) n hn
    ⟨k, hk, hn, hst, hsk, hSize, hInit⟩
  exact he ▸ hClosed t ht

theorem IsClubInSmallSubsets.exists_finite_element_function_subclub_on_cardinal
    (hAC : HasChoice V) {C K : V} (hC : IsClubInSmallSubsets C K (hartogs (ω : V)))
    (hK : IsCardinal K) (hωK : (ω : V) ⊆ K) :
    ∃ f ∈ K ^ (finiteSubsets K),
      finiteElementFunctionClosedSets f K (hartogs (ω : V)) ⊆ C ∧
      IsClubInSmallSubsets (finiteElementFunctionClosedSets f K (hartogs (ω : V)))
        K (hartogs (ω : V)) := by
  obtain ⟨q, hq, hsub, _⟩ := hC.exists_countable_finite_function_subclub hAC ⟨0, hωK 0 zero_mem_ω⟩
  obtain ⟨f, hf, hCompress⟩ := exists_finiteElementFunction_compression_on_cardinal hAC hK hωK hq
  refine ⟨f, hf, fun a ha ↦ ?_, finiteElementFunctionClosedSets_club hAC (hartogs_isCardinal _)
    (hAC.hartogs_isRegular isCardinal_ω (subset_refl _))
    (self_mem_hartogs_of_isOrdinal isCardinal_ω.1) hf⟩
  obtain ⟨haP, haClosed⟩ := mem_finiteElementFunctionClosedSets.mp ha
  exact hsub a (mem_countableFiniteFunctionClosedSets.mpr
    ⟨haP, hCompress a (mem_subsetsBelowCardinality.mp haP).1 haClosed⟩)

private theorem value_mem_image {f X Y A x : V} (hf : f ∈ Y ^ X)
    (hx : x ∈ X) (hxA : x ∈ A) : f ‘ x ∈ image f A := by
  obtain ⟨_, _, hxy⟩ := exists_of_mem_function hf x hx
  exact mem_image_iff.mpr ⟨x, hxA, (value_eq_of_kpair_mem hf hxy).symm ▸ hxy⟩

theorem Bijective.inverse_image_image {e X Y A : V} (he : Bijective e X Y) (hA : A ⊆ X) :
    image (inverse e) (image e A) = A := mem_ext fun x ↦
  ⟨fun hx ↦ by
    obtain ⟨y, hy, hyx⟩ := mem_image_iff.mp hx
    obtain ⟨z, hz, hzy⟩ := mem_image_iff.mp hy
    exact he.2.1 z x y hzy (kpair_mem_inverse_iff.mp hyx) ▸ hz,
   fun hx ↦ by
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function he.1 x (hA x hx)
    exact mem_image_iff.mpr ⟨y, mem_image_iff.mpr ⟨x, hx, hxy⟩, kpair_mem_inverse_iff.mpr hxy⟩⟩

theorem Bijective.image_inverse_image {e X Y A : V} (he : Bijective e X Y) (hA : A ⊆ Y) :
    image e (image (inverse e) A) = A := mem_ext fun y ↦
  ⟨fun hy ↦ by
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    obtain ⟨z, hz, hzx⟩ := mem_image_iff.mp hx
    exact ((value_eq_of_kpair_mem he.1 (kpair_mem_inverse_iff.mp hzx)).symm.trans
      (value_eq_of_kpair_mem he.1 hxy)) ▸ hz,
   fun hy ↦ by
    obtain ⟨x, _, hyx⟩ := exists_of_mem_function he.symm.1 y (hA y hy)
    exact mem_image_iff.mpr ⟨x, mem_image_iff.mpr ⟨y, hy, hyx⟩, kpair_mem_inverse_iff.mp hyx⟩⟩

theorem Bijective.value_inverse_value {e X Y y : V} (he : Bijective e X Y) (hy : y ∈ Y) :
    e ‘ ((inverse e) ‘ y) = y := by
  obtain ⟨x, _, hyx⟩ := exists_of_mem_function he.symm.1 y hy
  rw [value_eq_of_kpair_mem he.symm.1 hyx]
  exact value_eq_of_kpair_mem he.1 (kpair_mem_inverse_iff.mp hyx)

theorem finiteElementFunction_compression_transport {e K X : V} (he : Bijective e K X)
    (hCompress : ∀ q ∈ ((K ^ (ω : V)) ^ (finiteSubsets K)),
      ∃ f ∈ K ^ (finiteSubsets K), ∀ a ⊆ K,
        IsClosedUnderFiniteElementFunction f a → IsClosedUnderCountableFiniteFunctions q a)
    {q : V} (hq : q ∈ ((X ^ (ω : V)) ^ (finiteSubsets X))) :
    ∃ f ∈ X ^ (finiteSubsets X), ∀ a ⊆ X,
      IsClosedUnderFiniteElementFunction f a → IsClosedUnderCountableFiniteFunctions q a := by
  have hImage (s : V) (hs : s ∈ finiteSubsets K) : image e s ∈ finiteSubsets X :=
    mem_finiteSubsets.mpr ⟨image_subset_of_mem_function he.1,
      (mem_finiteSubsets.mp hs).2.image_of_mem_function he.1 (mem_finiteSubsets.mp hs).1⟩
  have hInvImage (s : V) (hs : s ∈ finiteSubsets X) : image (inverse e) s ∈ finiteSubsets K :=
    mem_finiteSubsets.mpr ⟨image_subset_of_mem_function he.symm.1,
      (mem_finiteSubsets.mp hs).2.image_of_mem_function he.symm.1 (mem_finiteSubsets.mp hs).1⟩
  have hVal (s : V) (hs : s ∈ finiteSubsets K) :
      compose (q ‘ (image e s)) (inverse e) ∈ K ^ (ω : V) :=
    compose_function
      (range_subset_of_mem_function hq _ (value_mem_range hq (hImage s hs))) he.symm.1
  have hrDef : ℒₛₑₜ-function₁[V] (fun s ↦ compose (q ‘ (image e s)) (inverse e)) := by definability
  let r := graphOfDefinable (finiteSubsets K) (K ^ (ω : V))
    (fun s ↦ compose (q ‘ (image e s)) (inverse e)) hrDef
  have hr : r ∈ (K ^ (ω : V)) ^ (finiteSubsets K) := graphOfDefinable_mem_function hrDef hVal
  have hrv (s : V) (hs : s ∈ finiteSubsets K) : r ‘ s = compose (q ‘ (image e s)) (inverse e) :=
    value_graphOfDefinable hrDef hVal hs
  obtain ⟨g, hg, hgClose⟩ := hCompress r hr
  have hfVal (s : V) (hs : s ∈ finiteSubsets X) : e ‘ (g ‘ (image (inverse e) s)) ∈ X :=
    range_subset_of_mem_function he.1 _ (value_mem_range he.1
      (range_subset_of_mem_function hg _ (value_mem_range hg (hInvImage s hs))))
  have hfDef : ℒₛₑₜ-function₁[V] (fun s ↦ e ‘ (g ‘ (image (inverse e) s))) := by definability
  let f := graphOfDefinable (finiteSubsets X) X (fun s ↦ e ‘ (g ‘ (image (inverse e) s))) hfDef
  have hfv (s : V) (hs : s ∈ finiteSubsets X) : f ‘ s = e ‘ (g ‘ (image (inverse e) s)) :=
    value_graphOfDefinable hfDef hfVal hs
  refine ⟨f, graphOfDefinable_mem_function hfDef hfVal, fun a ha hClosed ↦ ?_⟩
  let b := image (inverse e) a
  have hbK : b ⊆ K := image_subset_of_mem_function he.symm.1
  have hEb : image e b = a := he.image_inverse_image ha
  have hbClosed : IsClosedUnderFiniteElementFunction g b := fun t ht ↦ by
    have htK := finiteSubsets_mono hbK t ht
    have hEt : image e t ∈ finiteSubsets a := mem_finiteSubsets.mpr
      ⟨hEb ▸ image_mono (mem_finiteSubsets.mp ht).1,
       (mem_finiteSubsets.mp ht).2.image_of_mem_function he.1 (mem_finiteSubsets.mp htK).1⟩
    have hOut := hClosed (image e t) hEt
    rw [hfv _ (hImage t htK), he.inverse_image_image (mem_finiteSubsets.mp htK).1] at hOut
    have hgK := range_subset_of_mem_function hg _ (value_mem_range hg htK)
    have hBack := value_mem_image he.symm.1 (ha _ hOut) hOut
    rwa [he.inverse_value_value hgK] at hBack
  have hbAll := hgClose b hbK hbClosed
  intro s hs n hn
  have hsX := finiteSubsets_mono ha s hs
  have hsB : image (inverse e) s ∈ finiteSubsets b := mem_finiteSubsets.mpr
    ⟨image_mono (mem_finiteSubsets.mp hs).1,
     (mem_finiteSubsets.mp hs).2.image_of_mem_function he.symm.1 (mem_finiteSubsets.mp hsX).1⟩
  have hOut := hbAll _ hsB n hn
  rw [hrv _ (hInvImage s hsX)] at hOut
  have hEnum := range_subset_of_mem_function hq _ (value_mem_range hq (hImage _ (hInvImage s hsX)))
  rw [value_compose_eq hEnum he.symm.1 hn, he.image_inverse_image (mem_finiteSubsets.mp hsX).1]
    at hOut
  have hForward := value_mem_image he.1 (hbK _ hOut) hOut
  have hqEnum := range_subset_of_mem_function hq _ (value_mem_range hq hsX)
  rw [he.value_inverse_value (range_subset_of_mem_function hqEnum _ (value_mem_range hqEnum hn))]
    at hForward
  exact hEb ▸ hForward

theorem exists_finiteElementFunction_compression (hAC : HasChoice V) {q X : V}
    (hX : IsNonempty X) (hq : q ∈ ((X ^ (ω : V)) ^ (finiteSubsets X))) :
    ∃ f ∈ X ^ (finiteSubsets X), ∀ a ⊆ X,
      IsClosedUnderFiniteElementFunction f a → IsClosedUnderCountableFiniteFunctions q a := by
  by_cases hFin : IsFinite X
  · have hTotal : ∀ t ∈ finiteSubsets X, ∃ y ∈ X, t ≠ X → y ∉ t := fun t ht ↦ by
      by_cases he : t = X
      · obtain ⟨x, hx⟩ := hX; exact ⟨x, hx, fun h ↦ (h he).elim⟩
      · have hWitness : ∃ y ∈ X, y ∉ t := by
          by_contra hNo
          refine he (subset_antisymm (mem_finiteSubsets.mp ht).1 fun y hy ↦ ?_)
          by_contra hyt; exact hNo ⟨y, hy, hyt⟩
        obtain ⟨y, hy, hyt⟩ := hWitness
        exact ⟨y, hy, fun _ ↦ hyt⟩
    obtain ⟨f, hf, hRule⟩ := hAC.select_definable_relation (finiteSubsets X) X
      (fun t y ↦ t ≠ X → y ∉ t) (by definability) hTotal
    refine ⟨f, hf, fun a ha hClosed ↦ ?_⟩
    have haFin : a ∈ finiteSubsets X := mem_finiteSubsets.mpr ⟨ha, hFin.of_subset ha⟩
    have he : a = X := by
      by_contra hne
      exact hRule a haFin hne (hClosed a (mem_finiteSubsets.mpr ⟨subset_refl a, hFin.of_subset ha⟩))
    subst a
    intro s hs n hn
    have hEnum := range_subset_of_mem_function hq _ (value_mem_range hq hs)
    exact range_subset_of_mem_function hEnum _ (value_mem_range hEnum hn)
  · obtain ⟨e, he⟩ := (hAC.card_spec X).2.exists_bijective
    exact finiteElementFunction_compression_transport he
      (fun _ hr ↦ exists_finiteElementFunction_compression_on_cardinal hAC
        (hAC.card_spec X).1 (hAC.omega_subset_card_of_infinite hFin) hr) hq

/-- **Kueker's club basis theorem on `P_{ℵ₁}(X)`**: for nonempty `X`, every club in `P_{ℵ₁}(X)`
contains the closure club of a single element-valued operation `f : [X]^{<ω} → X`. -/
theorem IsClubInSmallSubsets.exists_finite_element_function_subclub
    (hAC : HasChoice V) {C X : V}
    (hC : IsClubInSmallSubsets C X (hartogs (ω : V))) (hX : IsNonempty X) :
    ∃ f ∈ X ^ (finiteSubsets X),
      finiteElementFunctionClosedSets f X (hartogs (ω : V)) ⊆ C ∧
      IsClubInSmallSubsets (finiteElementFunctionClosedSets f X (hartogs (ω : V)))
        X (hartogs (ω : V)) := by
  obtain ⟨q, hq, hsub, _⟩ := hC.exists_countable_finite_function_subclub hAC hX
  obtain ⟨f, hf, hCompress⟩ := exists_finiteElementFunction_compression hAC hX hq
  refine ⟨f, hf, fun a ha ↦ ?_, finiteElementFunctionClosedSets_club hAC (hartogs_isCardinal _)
    (hAC.hartogs_isRegular isCardinal_ω (subset_refl _))
    (self_mem_hartogs_of_isOrdinal isCardinal_ω.1) hf⟩
  obtain ⟨haP, haClosed⟩ := mem_finiteElementFunctionClosedSets.mp ha
  exact hsub a (mem_countableFiniteFunctionClosedSets.mpr
    ⟨haP, hCompress a (mem_subsetsBelowCardinality.mp haP).1 haClosed⟩)

end FFL.FirstOrder.SetTheory
