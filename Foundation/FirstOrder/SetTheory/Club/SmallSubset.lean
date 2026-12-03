module

public import Foundation.FirstOrder.SetTheory.Club.Splitting

/-!
# Clubs, Stationary Sets, Diagonal Intersections, and Fodor's Lemma on `P_κ(X)`

This file develops the club and stationary theory on `P_κ(X)` (`subsetsBelowCardinality X κ`)
for a regular uncountable cardinal `κ` and an arbitrary set `X`:

- `< κ`-sized unions of `< κ`-sized sets (`HasChoice.sUnion_cardLT_of_regular`,
  `HasChoice.sUnion_mem_subsetsBelowCardinality`),
- closed, unbounded, club, and stationary subsets of `P_κ(X)`
  (`IsClosedInSmallSubsets`, `IsUnboundedInSmallSubsets`, `IsClubInSmallSubsets`,
  `IsStationaryInSmallSubsets`),
- `< κ`-intersections of clubs (`smallSubsets_club_intersection`) and the `κ`-complete club
  filter `smallSubsetClubFilter`,
- tail and shift stability for increasing chains
  (`IsClosedInSmallSubsets.union_mem_of_eventually_mem`,
  `IsSubsetIncreasingFunction.exists_successor_shift`),
- diagonal intersections and diagonal unions on `P_κ(X)`
  (`smallSubsetDiagonalIntersection_club`, `smallSubsetDiagonalUnion_nonstationary`),
- Fodor's pressing-down lemma on `P_κ(X)` (`pressingDown_smallSubsets_stationary_level`,
  `pressingDown_smallSubsets`),
- inclusion-directed families, binary closure hulls (`binarySubsetHull`), closure under `< κ`-sized
  directed unions (`IsClosedInSmallSubsets.sUnion_mem_of_directed`), and finite-subset capture
  (`IsInclusionDirected.captures_finite`, `HasChoice.finiteSubsets_cardLT`).

## References

- [Jec03, Chapter 8, Section "The Space P_κ(λ)"]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Small unions and basic definitions on `P_κ(X)` -/

theorem HasChoice.mem_subsetsBelowCardinality_iff (hAC : HasChoice V) {A X κ : V}
    (hκ : IsCardinal κ) : A ∈ subsetsBelowCardinality X κ ↔ A ⊆ X ∧ A <# κ := by
  rw [mem_subsetsBelowCardinality]
  refine ⟨fun ⟨hAX, μ, hμκ, hμ, he⟩ ↦ ?_, fun ⟨hAX, ht⟩ ↦ ?_⟩
  · have ht := (cardLT_iff_mem_of_isCardinal hμ hκ).mpr hμκ
    exact ⟨hAX, he.le.trans ht.1, fun h ↦ ht.2 (h.trans he.le)⟩
  · have hc := hAC.card_spec A
    exact ⟨hAX, card A, (cardLT_iff_mem_of_isCardinal hc.1 hκ).mp
      ⟨hc.2.le.trans ht.1, fun h ↦ ht.2 (h.trans hc.2.le)⟩, hc.1, hc.2.symm⟩

/-- Regularity bounds a union of fewer than `κ` sets, each of size below `κ`. -/
theorem HasChoice.sUnion_cardLT_of_regular (hAC : HasChoice V) {H κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hH : H <# κ) (hSmall : ∀ A ∈ H, A <# κ) : ⋃ˢ H <# κ := by
  obtain ⟨α, hα, e, he⟩ := exists_small_ordinal_enumeration hκ.1 hH
  have hv (i : V) (hi : i ∈ α) : e ‘ i ∈ H :=
    range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi)
  have hc (i : V) (hi : i ∈ α) : card (e ‘ i) ∈ κ := by
    have hs := hSmall _ (hv i hi)
    have hp := hAC.card_spec (e ‘ i)
    exact (cardLT_iff_mem_of_isCardinal hp.1 hκ).mp
      ⟨hp.2.le.trans hs.1, fun h ↦ hs.2 (h.trans hp.2.le)⟩
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ card (e ‘ i)) := by definability
  let f := graphOfDefinable α κ (fun i ↦ card (e ‘ i)) hDef
  have hf : f ∈ κ ^ α := graphOfDefinable_mem_function hDef hc
  have hfv (i : V) (hi : i ∈ α) : f ‘ i = card (e ‘ i) := value_graphOfDefinable hDef hc hi
  let σ := ⋃ˢ range f
  have hσ : σ ∈ κ := hr.sup_range_mem hκ (hκ.1.transitive _ hω) hα hf
  have hmax {a b : V} (ha : a ∈ κ) (hb : b ∈ κ) : a ∪ b ∈ κ := by
    have : IsOrdinal a := hκ.1.of_mem ha
    have : IsOrdinal b := hκ.1.of_mem hb
    rcases IsOrdinal.subset_or_supset a b with h | h
    · exact (union_eq_iff_left.mpr h).symm ▸ hb
    · exact (union_eq_iff_right.mpr h).symm ▸ ha
  let θ := (ω : V) ∪ (α ∪ σ)
  have hθ : θ ∈ κ := hmax hω (hmax hα hσ)
  have hθc := hAC.card_spec θ
  have hθκ := card_mem_of_mem_of_isCardinal hκ (hκ.1.of_mem hθ) hθ
  have hωθ : (ω : V) ⊆ θ := subset_union_left _ _
  have hαθ : α ⊆ θ := subset_trans (subset_union_left _ _) (subset_union_right _ _)
  have hσθ : σ ⊆ θ := subset_trans (subset_union_right _ _) (subset_union_right _ _)
  have hωc : (ω : V) ⊆ card θ := (cardLE_iff_subset_of_isCardinal isCardinal_ω hθc.1).mp
    ((cardLE_of_subset hωθ).trans hθc.2.ge)
  have hHc : H ≤# card θ := (CardEQ.of_bijective he).ge.trans
    ((cardLE_of_subset hαθ).trans hθc.2.ge)
  have hAc : ∀ A ∈ H, A ≤# card θ := fun A hA ↦ by
    obtain ⟨i, hiA⟩ := mem_range_iff.mp (he.2.2.symm ▸ hA)
    have hi := (mem_of_mem_functions he.1 hiA).1
    have hsub : card A ⊆ σ := by
      rw [← value_eq_of_kpair_mem he.1 hiA, ← hfv i hi]
      exact subset_sUnion_of_mem (value_mem_range hf hi)
    exact (hAC.card_spec A).2.ge.trans ((cardLE_of_subset (subset_trans hsub hσθ)).trans hθc.2.ge)
  have hu := hAC.sUnion_cardLE_of_bound hθc.1 hωc hHc hAc
  have ht := (cardLT_iff_mem_of_isCardinal hθc.1 hκ).mpr hθκ
  exact ⟨hu.trans ht.1, fun h ↦ ht.2 (h.trans hu)⟩

theorem HasChoice.sUnion_mem_subsetsBelowCardinality (hAC : HasChoice V) {H X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hH : H ⊆ subsetsBelowCardinality X κ) (hSmall : H <# κ) :
    ⋃ˢ H ∈ subsetsBelowCardinality X κ :=
  (hAC.mem_subsetsBelowCardinality_iff hκ).mpr ⟨fun x hx ↦ by
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (mem_subsetsBelowCardinality.mp (hH A hA)).1 x hxA,
   hAC.sUnion_cardLT_of_regular hκ hr hω hSmall fun A hA ↦
    ((hAC.mem_subsetsBelowCardinality_iff hκ).mp (hH A hA)).2⟩

/-- A function `f : α → X` that is nondecreasing with respect to `⊆`. -/
def IsSubsetIncreasingFunction (f α X : V) : Prop :=
  f ∈ X ^ α ∧ ∀ i ∈ α, ∀ j ∈ α, i ∈ j → f ‘ i ⊆ f ‘ j

instance IsSubsetIncreasingFunction.definable :
    ℒₛₑₜ-relation₃[V] IsSubsetIncreasingFunction := by
  unfold IsSubsetIncreasingFunction; definability

/-- Cofinality in `(P_κ(X), ⊆)`. -/
def IsUnboundedInSmallSubsets (C X κ : V) : Prop :=
  C ⊆ subsetsBelowCardinality X κ ∧ ∀ a ∈ subsetsBelowCardinality X κ, ∃ b ∈ C, a ⊆ b

/-- Closure under unions of nonempty `⊆`-increasing chains of length `< κ`. -/
def IsClosedInSmallSubsets (C X κ : V) : Prop :=
  C ⊆ subsetsBelowCardinality X κ ∧ ∀ α ∈ κ, α ≠ 0 →
    ∀ f, IsSubsetIncreasingFunction f α C → ⋃ˢ range f ∈ C

/-- Closed and unbounded subsets of `P_κ(X)`. -/
def IsClubInSmallSubsets (C X κ : V) : Prop :=
  IsClosedInSmallSubsets C X κ ∧ IsUnboundedInSmallSubsets C X κ

/-- Stationary subsets of `P_κ(X)`. -/
def IsStationaryInSmallSubsets (S X κ : V) : Prop :=
  S ⊆ subsetsBelowCardinality X κ ∧ ∀ C, IsClubInSmallSubsets C X κ → IsNonempty (S ∩ C)

instance IsUnboundedInSmallSubsets.definable :
    ℒₛₑₜ-relation₃[V] IsUnboundedInSmallSubsets := by
  unfold IsUnboundedInSmallSubsets; definability

instance IsClosedInSmallSubsets.definable : ℒₛₑₜ-relation₃[V] IsClosedInSmallSubsets := by
  unfold IsClosedInSmallSubsets; definability

instance IsClubInSmallSubsets.definable : ℒₛₑₜ-relation₃[V] IsClubInSmallSubsets := by
  unfold IsClubInSmallSubsets; definability

instance IsStationaryInSmallSubsets.definable :
    ℒₛₑₜ-relation₃[V] IsStationaryInSmallSubsets := by
  unfold IsStationaryInSmallSubsets; definability

theorem subsetIncreasing_omega_of_successor {f X : V} (hf : f ∈ X ^ (ω : V))
    (hs : ∀ n ∈ (ω : V), f ‘ n ⊆ f ‘ (succ n)) :
    IsSubsetIncreasingFunction f ω X :=
  ⟨hf, fun i _ j hj hij ↦
    (naturalNumber_induction (P := fun j ↦ ∀ i ∈ j, f ‘ i ⊆ f ‘ j) (by definability)
      (fun _ hi ↦ (not_mem_empty hi).elim)
      (fun j hj ih i hi ↦ (mem_succ_iff.mp hi).elim
        (fun he ↦ he ▸ hs j hj) (fun hm ↦ subset_trans (ih i hm) (hs j hj))) j hj) i hij⟩

theorem smallSubsets_empty_mem {X κ : V} (hω : (ω : V) ∈ κ) (hκ : IsOrdinal κ) :
    ∅ ∈ subsetsBelowCardinality X κ :=
  mem_subsetsBelowCardinality.mpr ⟨empty_subset X, 0, hκ.transitive _ hω _ zero_mem_ω,
    isCardinal_of_mem_ω zero_mem_ω, CardEQ.refl ∅⟩

theorem smallSubsets_club_self (hAC : HasChoice V) {X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsClubInSmallSubsets (subsetsBelowCardinality X κ) X κ :=
  ⟨⟨subset_refl _, fun α hα _ f hf ↦ by
    have hlt : α <# κ := ⟨cardLE_of_subset (hκ.1.transitive _ hα),
      fun h ↦ hκ.2 α hα ⟨cardLE_of_subset (hκ.1.transitive _ hα), h⟩⟩
    have hle := hAC.range_cardLE hf.1
    exact hAC.sUnion_mem_subsetsBelowCardinality hκ hr hω (range_subset_of_mem_function hf.1)
      ⟨hle.trans hlt.1, fun h ↦ hlt.2 (h.trans hle)⟩⟩,
   subset_refl _, fun a ha ↦ ⟨a, ha, subset_refl a⟩⟩

theorem smallSubsets_closed_intersection (hAC : HasChoice V) {H X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hH : ∀ C ∈ H, IsClosedInSmallSubsets C X κ) :
    IsClosedInSmallSubsets (intersectionWithin (subsetsBelowCardinality X κ) H) X κ :=
  ⟨fun _ ha ↦ (mem_intersectionWithin.mp ha).1, fun α hα hn f hf ↦
    mem_intersectionWithin.mpr
      ⟨(smallSubsets_club_self hAC hκ hr hω).1.2 α hα hn f
        ⟨mem_function_of_mem_function_of_subset hf.1 fun _ ha ↦ (mem_intersectionWithin.mp ha).1,
         hf.2⟩,
       fun C hC ↦ (hH C hC).2 α hα hn f
        ⟨mem_function_of_mem_function_of_subset hf.1
          fun _ ha ↦ (mem_intersectionWithin.mp ha).2 C hC, hf.2⟩⟩⟩

/-! ### Club intersections and the club filter on `P_κ(X)` -/

noncomputable def smallSubsetClubChoices (q H X κ a : V) : V :=
  sep (subsetsBelowCardinality X κ) (fun b ↦ ∃ C ∈ H, b = q ‘ ⟨C, a⟩ₖ) (by definability)

@[simp] theorem mem_smallSubsetClubChoices {q H X κ a b : V} :
    b ∈ smallSubsetClubChoices q H X κ a ↔
      b ∈ subsetsBelowCardinality X κ ∧ ∃ C ∈ H, b = q ‘ ⟨C, a⟩ₖ := mem_sep_iff

instance smallSubsetClubChoices.definable (q H X κ : V) :
    ℒₛₑₜ-function₁[V] (smallSubsetClubChoices q H X κ) := by
  have hd : ℒₛₑₜ-relation[V] (fun B a ↦ ∀ b, b ∈ B ↔
      b ∈ subsetsBelowCardinality X κ ∧ ∃ C ∈ H, b = q ‘ ⟨C, a⟩ₖ) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = smallSubsetClubChoices q H X κ (v 1) ↔ _
  simp only [mem_ext_iff, mem_smallSubsetClubChoices]

theorem smallSubsets_club_intersection (hAC : HasChoice V) {H X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hClubs : ∀ C ∈ H, IsClubInSmallSubsets C X κ) (hSmall : H <# κ) :
    IsClubInSmallSubsets (intersectionWithin (subsetsBelowCardinality X κ) H) X κ := by
  let P := subsetsBelowCardinality X κ
  have hClosed := smallSubsets_closed_intersection hAC hκ hr hω fun C hC ↦ (hClubs C hC).1
  refine ⟨hClosed, hClosed.1, fun a ha ↦ ?_⟩
  obtain ⟨q, _, hqSpec⟩ := hAC.select_definable_relation (H ×ˢ P) P
    (fun p b ↦ b ∈ kpair.π₁ p ∧ kpair.π₂ p ⊆ b) (by definability) fun p hp ↦ by
      obtain ⟨C, hC, a, ha, rfl⟩ := mem_prod_iff.mp hp
      obtain ⟨b, hb, hab⟩ := (hClubs C hC).2.2 a ha
      exact ⟨b, (hClubs C hC).1.1 b hb, by
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using And.intro hb hab⟩
  have hqv (C b : V) (hC : C ∈ H) (hb : b ∈ P) :
      q ‘ ⟨C, b⟩ₖ ∈ C ∧ b ⊆ q ‘ ⟨C, b⟩ₖ := by
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hqSpec _ (kpair_mem_iff.mpr ⟨hC, hb⟩)
  let F : V → V := fun b ↦ b ∪ ⋃ˢ smallSubsetClubChoices q H X κ b
  have hFd : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  have hFp (b : V) (hb : b ∈ P) : F b ∈ P := by
    have hval (C : V) (hC : C ∈ H) : q ‘ ⟨C, b⟩ₖ ∈ P :=
      (hClubs C hC).1.1 _ (hqv C b hC hb).1
    have hDef : ℒₛₑₜ-function₁[V] (fun C ↦ q ‘ ⟨C, b⟩ₖ) := by definability
    let g := graphOfDefinable H P (fun C ↦ q ‘ ⟨C, b⟩ₖ) hDef
    have hg : g ∈ P ^ H := graphOfDefinable_mem_function hDef hval
    have hEq : range g = smallSubsetClubChoices q H X κ b := mem_ext fun y ↦
      ⟨fun hy ↦ by
        obtain ⟨C, hCy⟩ := mem_range_iff.mp hy
        have hC := (mem_of_mem_functions hg hCy).1
        exact mem_smallSubsetClubChoices.mpr ⟨range_subset_of_mem_function hg y hy,
          C, hC, (kpair_mem_graphOfDefinable_iff.mp hCy).2.2⟩,
       fun hy ↦ by
        obtain ⟨hyP, C, hC, he⟩ := mem_smallSubsetClubChoices.mp hy
        exact mem_range_iff.mpr ⟨C, kpair_mem_graphOfDefinable_iff.mpr ⟨hC, hyP, he⟩⟩⟩
    have hle := hAC.range_cardLE hg
    have hUnion := hAC.sUnion_mem_subsetsBelowCardinality hκ hr hω
      (range_subset_of_mem_function hg)
      ⟨hle.trans hSmall.1, fun h ↦ hSmall.2 (h.trans hle)⟩
    rw [hEq] at hUnion
    have hbs := (hAC.mem_subsetsBelowCardinality_iff hκ).mp hb
    have hus := (hAC.mem_subsetsBelowCardinality_iff hκ).mp hUnion
    exact (hAC.mem_subsetsBelowCardinality_iff hκ).mpr
      ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hbs.1 x) (hus.1 x),
       hAC.union_cardLT (hκ.1.transitive _ hω) hbs.2 hus.2⟩
  have hFchoice (C b : V) (hC : C ∈ H) (hb : b ∈ P) : q ‘ ⟨C, b⟩ₖ ⊆ F b :=
    subset_trans (subset_sUnion_of_mem (mem_smallSubsetClubChoices.mpr
      ⟨(hClubs C hC).1.1 _ (hqv C b hC hb).1, C, hC, rfl⟩)) (subset_union_right _ _)
  obtain ⟨f, hf, hf0, hfs⟩ := exists_bounded_omega_iteration F hFd ha hFp
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ P :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hInc := subsetIncreasing_omega_of_successor hf fun n hn ↦
    (hfs n hn).symm ▸ subset_union_left _ _
  have hωne : (ω : V) ≠ 0 := fun he ↦ by have h := zero_mem_ω (V := V); simp [he, zero_def] at h
  let b := ⋃ˢ range f
  have hb : b ∈ P := (smallSubsets_club_self hAC hκ hr hω).1.2 ω hω hωne f hInc
  refine ⟨b, mem_intersectionWithin.mpr ⟨hb, fun C hC ↦ ?_⟩,
    hf0 ▸ subset_sUnion_of_mem (value_mem_range hf zero_mem_ω)⟩
  have hDef : ℒₛₑₜ-function₁[V] (fun n ↦ q ‘ ⟨C, f ‘ n⟩ₖ) := by definability
  have hMap : ∀ n ∈ (ω : V), q ‘ ⟨C, f ‘ n⟩ₖ ∈ C := fun n hn ↦ (hqv C _ hC (hfn n hn)).1
  let g := graphOfDefinable (ω : V) C (fun n ↦ q ‘ ⟨C, f ‘ n⟩ₖ) hDef
  have hg : g ∈ C ^ (ω : V) := graphOfDefinable_mem_function hDef hMap
  have hgv (n : V) (hn : n ∈ (ω : V)) : g ‘ n = q ‘ ⟨C, f ‘ n⟩ₖ :=
    value_graphOfDefinable hDef hMap hn
  have hfg (n : V) (hn : n ∈ (ω : V)) : f ‘ n ⊆ g ‘ n :=
    (hgv n hn).symm ▸ (hqv C _ hC (hfn n hn)).2
  have hgf (n : V) (hn : n ∈ (ω : V)) : g ‘ n ⊆ f ‘ (succ n) := by
    rw [hgv n hn, hfs n hn]; exact hFchoice C _ hC (hfn n hn)
  have hgInc := subsetIncreasing_omega_of_successor hg
    fun n hn ↦ subset_trans (hgf n hn) (hfg (succ n) (ω_succ_closed hn))
  have hEq : ⋃ˢ range g = b := subset_antisymm
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hny⟩ := mem_range_iff.mp hy
      have hn := (mem_of_mem_functions hg hny).1
      exact mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hf (ω_succ_closed hn),
        hgf n hn x ((value_eq_of_kpair_mem hg hny).symm ▸ hxy)⟩)
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hny⟩ := mem_range_iff.mp hy
      have hn := (mem_of_mem_functions hf hny).1
      exact mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn,
        hfg n hn x ((value_eq_of_kpair_mem hf hny).symm ▸ hxy)⟩)
  exact hEq ▸ (hClubs C hC).1.2 ω hω hωne g hgInc

theorem IsClubInSmallSubsets.inter {C D X κ : V}
    (hC : IsClubInSmallSubsets C X κ) (hD : IsClubInSmallSubsets D X κ)
    (hAC : HasChoice V) (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsClubInSmallSubsets (C ∩ D) X κ := by
  let H : V := {C} ∪ {D}
  have hFin : IsFinite H := (IsFinite.singleton C).union (IsFinite.singleton D)
  have hSmall : H <# κ := ⟨hFin.cardLE_of_omega_subset (hκ.1.transitive _ hω),
    hFin.not_cardLE_of_omega_subset (hκ.1.transitive _ hω)⟩
  have hClubs : ∀ E ∈ H, IsClubInSmallSubsets E X κ := fun _ hE ↦
    (mem_union_iff.mp hE).elim (fun h ↦ (mem_singleton_iff.mp h).symm ▸ hC)
      fun h ↦ (mem_singleton_iff.mp h).symm ▸ hD
  have he : intersectionWithin (subsetsBelowCardinality X κ) H = C ∩ D := mem_ext fun a ↦
    ⟨fun ha ↦ by
      have hh := (mem_intersectionWithin.mp ha).2
      exact mem_inter_iff.mpr ⟨hh C (mem_union_iff.mpr (Or.inl (by simp))),
        hh D (mem_union_iff.mpr (Or.inr (by simp)))⟩,
     fun ha ↦ by
      obtain ⟨haC, haD⟩ := mem_inter_iff.mp ha
      exact mem_intersectionWithin.mpr ⟨hC.1.1 a haC, fun _ hE ↦
        (mem_union_iff.mp hE).elim (fun h ↦ (mem_singleton_iff.mp h).symm ▸ haC)
          fun h ↦ (mem_singleton_iff.mp h).symm ▸ haD⟩⟩
  exact he ▸ smallSubsets_club_intersection hAC hκ hr hω hClubs hSmall

noncomputable def smallSubsetClubs (X κ : V) : V :=
  sep (℘ (subsetsBelowCardinality X κ)) (fun C ↦ IsClubInSmallSubsets C X κ) (by definability)

@[simp] theorem mem_smallSubsetClubs {C X κ : V} :
    C ∈ smallSubsetClubs X κ ↔ IsClubInSmallSubsets C X κ := by
  simp only [smallSubsetClubs, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun h ↦ ⟨h.1.1, h⟩⟩

instance smallSubsetClubs.definable : ℒₛₑₜ-function₂[V] smallSubsetClubs := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H X κ ↦
      ∀ C, C ∈ H ↔ IsClubInSmallSubsets C X κ) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = smallSubsetClubs (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_smallSubsetClubs]

/-- The club filter on `P_κ(X)`. -/
noncomputable def smallSubsetClubFilter (X κ : V) : V :=
  sep (℘ (subsetsBelowCardinality X κ))
    (fun A ↦ ∃ C, IsClubInSmallSubsets C X κ ∧ C ⊆ A) (by definability)

@[simp] theorem mem_smallSubsetClubFilter {A X κ : V} :
    A ∈ smallSubsetClubFilter X κ ↔ A ⊆ subsetsBelowCardinality X κ ∧
      ∃ C, IsClubInSmallSubsets C X κ ∧ C ⊆ A := by
  simp only [smallSubsetClubFilter, mem_sep_iff, mem_power_iff]

instance smallSubsetClubFilter.definable : ℒₛₑₜ-function₂[V] smallSubsetClubFilter := by
  have hd : ℒₛₑₜ-relation₃[V] (fun F X κ ↦ ∀ A, A ∈ F ↔
      A ⊆ subsetsBelowCardinality X κ ∧
        ∃ C, IsClubInSmallSubsets C X κ ∧ C ⊆ A) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = smallSubsetClubFilter (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_smallSubsetClubFilter]

theorem IsClubInSmallSubsets.mem_clubFilter {C X κ : V} (hC : IsClubInSmallSubsets C X κ) :
    C ∈ smallSubsetClubFilter X κ := mem_smallSubsetClubFilter.mpr ⟨hC.1.1, C, hC, subset_refl C⟩

theorem smallSubsetClubFilter_least {F X κ : V}
    (hF : IsFilterOn F (subsetsBelowCardinality X κ))
    (hClubs : ∀ C, IsClubInSmallSubsets C X κ → C ∈ F) : smallSubsetClubFilter X κ ⊆ F :=
  fun A hA ↦ by
    obtain ⟨hAP, C, hC, hCA⟩ := mem_smallSubsetClubFilter.mp hA
    exact hF.upward C (hClubs C hC) A hCA hAP

theorem smallSubsetClubFilter_isFilter (hAC : HasChoice V) {X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsFilterOn (smallSubsetClubFilter X κ) (subsetsBelowCardinality X κ) :=
  ⟨fun _ hA ↦ (mem_smallSubsetClubFilter.mp hA).1,
   (smallSubsets_club_self hAC hκ hr hω).mem_clubFilter,
   fun h ↦ by
    obtain ⟨_, C, hC, hCE⟩ := mem_smallSubsetClubFilter.mp h
    obtain ⟨b, hb, _⟩ := hC.2.2 ∅ (smallSubsets_empty_mem hω hκ.1)
    exact not_mem_empty (hCE b hb),
   fun _ hA _ hB ↦ by
    obtain ⟨hAP, C, hC, hCA⟩ := mem_smallSubsetClubFilter.mp hA
    obtain ⟨_, D, hD, hDB⟩ := mem_smallSubsetClubFilter.mp hB
    exact mem_smallSubsetClubFilter.mpr ⟨fun a ha ↦ hAP a (mem_inter_iff.mp ha).1,
      C ∩ D, hC.inter hD hAC hκ hr hω, fun a ha ↦ mem_inter_iff.mpr
        ⟨hCA a (mem_inter_iff.mp ha).1, hDB a (mem_inter_iff.mp ha).2⟩⟩,
   fun _ hA _ hAB hBP ↦ by
    obtain ⟨_, C, hC, hCA⟩ := mem_smallSubsetClubFilter.mp hA
    exact mem_smallSubsetClubFilter.mpr ⟨hBP, C, hC, subset_trans hCA hAB⟩⟩

theorem smallSubsetClubs_finiteIntersectionProperty (hAC : HasChoice V) {X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    HasFiniteIntersectionProperty (smallSubsetClubs X κ) := fun H hH hFin hNe ↦
  (smallSubsetClubFilter_isFilter hAC hκ hr hω).finiteIntersectionProperty H
    (fun C hC ↦ (mem_smallSubsetClubs.mp (hH C hC)).mem_clubFilter) hFin hNe

theorem smallSubsetClubFilter_eq_generatedFilter (hAC : HasChoice V) {X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    smallSubsetClubFilter X κ =
      generatedFilter (smallSubsetClubs X κ) (subsetsBelowCardinality X κ) := by
  have hSub : ∀ C ∈ smallSubsetClubs X κ, C ⊆ subsetsBelowCardinality X κ :=
    fun _ hC ↦ (mem_smallSubsetClubs.mp hC).1.1
  have hGen := generatedFilter_isFilterOn ⟨∅, smallSubsets_empty_mem hω hκ.1⟩ hSub
    (smallSubsetClubs_finiteIntersectionProperty hAC hκ hr hω)
  exact subset_antisymm
    (smallSubsetClubFilter_least hGen
      fun C hC ↦ subset_generatedFilter hSub C (mem_smallSubsetClubs.mpr hC))
    (generatedFilter_minimal (smallSubsetClubFilter_isFilter hAC hκ hr hω)
      fun _ hC ↦ (mem_smallSubsetClubs.mp hC).mem_clubFilter)

theorem smallSubsetClubFilter_isCardinalComplete (hAC : HasChoice V) {X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsCardinalCompleteFilterOn (smallSubsetClubFilter X κ) (subsetsBelowCardinality X κ) κ := by
  refine ⟨smallSubsetClubFilter_isFilter hAC hκ hr hω, fun H hH hSmall ↦ ?_⟩
  let P := subsetsBelowCardinality X κ
  obtain ⟨g, hg, hChoice⟩ := hAC.select_definable_relation H (℘ P)
    (fun A C ↦ IsClubInSmallSubsets C X κ ∧ C ⊆ A) (by definability) fun A hA ↦ by
      obtain ⟨_, C, hC, hCA⟩ := mem_smallSubsetClubFilter.mp (hH A hA)
      exact ⟨C, mem_power_iff.mpr hC.1.1, hC, hCA⟩
  have hClubs : ∀ C ∈ range g, IsClubInSmallSubsets C X κ := fun _ hC ↦ by
    obtain ⟨A, hAC'⟩ := mem_range_iff.mp hC
    exact value_eq_of_kpair_mem hg hAC' ▸ (hChoice A (mem_of_mem_functions hg hAC').1).1
  have hle := hAC.range_cardLE hg
  have hClub := smallSubsets_club_intersection hAC hκ hr hω hClubs
    ⟨hle.trans hSmall.1, fun h ↦ hSmall.2 (h.trans hle)⟩
  refine mem_smallSubsetClubFilter.mpr ⟨fun _ ha ↦ (mem_intersectionWithin.mp ha).1,
    intersectionWithin P (range g), hClub, fun a ha ↦ ?_⟩
  obtain ⟨haP, hall⟩ := mem_intersectionWithin.mp ha
  exact mem_intersectionWithin.mpr ⟨haP, fun A hA ↦
    (hChoice A hA).2 a (hall _ (value_mem_range hg hA))⟩

theorem stationaryInSmallSubsets_iff_meets_clubFilter {S X κ : V}
    (hS : S ⊆ subsetsBelowCardinality X κ) : IsStationaryInSmallSubsets S X κ ↔
      ∀ A ∈ smallSubsetClubFilter X κ, IsNonempty (S ∩ A) :=
  ⟨fun hs _ hA ↦ by
    obtain ⟨_, C, hC, hCA⟩ := mem_smallSubsetClubFilter.mp hA
    obtain ⟨a, ha⟩ := hs.2 C hC
    exact ⟨a, mem_inter_iff.mpr ⟨(mem_inter_iff.mp ha).1, hCA a (mem_inter_iff.mp ha).2⟩⟩,
   fun h ↦ ⟨hS, fun C hC ↦ h C hC.mem_clubFilter⟩⟩

/-! ### Tail stability, diagonal clubs, nonstationary sets, and Fodor's lemma on `P_κ(X)` -/

theorem IsSubsetIncreasingFunction.mono {f α Y i j : V}
    (hf : IsSubsetIncreasingFunction f α Y) (hα : IsOrdinal α)
    (hi : i ∈ α) (hj : j ∈ α) (hij : i ⊆ j) : f ‘ i ⊆ f ‘ j := by
  have : IsOrdinal i := hα.of_mem hi
  have : IsOrdinal j := hα.of_mem hj
  rcases IsOrdinal.subset_iff.mp hij with he | hm
  · rw [he]
  · exact hf.2 i hi j hj hm

theorem IsClosedInSmallSubsets.union_mem_of_eventually_mem {C X κ f α Y n : V}
    (hC : IsClosedInSmallSubsets C X κ) (hκ : IsOrdinal κ) (hακ : α ∈ κ)
    (hf : IsSubsetIncreasingFunction f α Y) (hn : n ∈ α)
    (hTail : ∀ i ∈ α, n ⊆ i → f ‘ i ∈ C) : ⋃ˢ range f ∈ C := by
  have hα : IsOrdinal α := hκ.of_mem hακ
  have : IsOrdinal n := hα.of_mem hn
  have hMax (i : V) (hi : i ∈ α) : n ∪ i ∈ α := by
    have : IsOrdinal i := hα.of_mem hi
    rcases IsOrdinal.subset_or_supset n i with h | h
    · exact (union_eq_iff_left.mpr h).symm ▸ hi
    · exact (union_eq_iff_right.mpr h).symm ▸ hn
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ f ‘ (n ∪ i)) := by definability
  have hMap : ∀ i ∈ α, f ‘ (n ∪ i) ∈ C := fun i hi ↦ hTail _ (hMax i hi) (subset_union_left _ _)
  let g := graphOfDefinable α C (fun i ↦ f ‘ (n ∪ i)) hDef
  have hg : g ∈ C ^ α := graphOfDefinable_mem_function hDef hMap
  have hgv (i : V) (hi : i ∈ α) : g ‘ i = f ‘ (n ∪ i) := value_graphOfDefinable hDef hMap hi
  have hgInc : IsSubsetIncreasingFunction g α C := ⟨hg, fun i hi j hj hij ↦ by
    rw [hgv i hi, hgv j hj]
    refine hf.mono hα (hMax i hi) (hMax j hj) fun x hx ↦ ?_
    rcases mem_union_iff.mp hx with hx | hx
    · exact mem_union_iff.mpr (Or.inl hx)
    · exact mem_union_iff.mpr (Or.inr ((hα.of_mem hj).transitive i hij x hx))⟩
  have hEq : ⋃ˢ range g = ⋃ˢ range f := subset_antisymm
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
      have hi := (mem_of_mem_functions hg hiy).1
      exact mem_sUnion_iff.mpr ⟨f ‘ (n ∪ i), value_mem_range hf.1 (hMax i hi),
        ((value_eq_of_kpair_mem hg hiy).symm.trans (hgv i hi)) ▸ hxy⟩)
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
      have hi := (mem_of_mem_functions hf.1 hiy).1
      exact mem_sUnion_iff.mpr ⟨g ‘ i, value_mem_range hg hi, (hgv i hi).symm ▸
        hf.mono hα hi (hMax i hi) (subset_union_right _ _) x
          ((value_eq_of_kpair_mem hf.1 hiy).symm ▸ hxy)⟩)
  exact hEq ▸ hC.2 α hακ (fun he ↦ by simp [he, zero_def] at hn) g hgInc

theorem IsSubsetIncreasingFunction.exists_successor_shift {f Y : V}
    (hf : IsSubsetIncreasingFunction f ω Y) :
    ∃ g, IsSubsetIncreasingFunction g ω Y ∧
      (∀ n ∈ (ω : V), g ‘ n = f ‘ (succ n)) ∧ ⋃ˢ range g = ⋃ˢ range f := by
  have hDef : ℒₛₑₜ-function₁[V] (fun n ↦ f ‘ (succ n)) := by definability
  have hMap : ∀ n ∈ (ω : V), f ‘ (succ n) ∈ Y := fun _ hn ↦
    range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 (ω_succ_closed hn))
  let g := graphOfDefinable (ω : V) Y (fun n ↦ f ‘ (succ n)) hDef
  have hg : g ∈ Y ^ (ω : V) := graphOfDefinable_mem_function hDef hMap
  have hgv (n : V) (hn : n ∈ (ω : V)) : g ‘ n = f ‘ (succ n) :=
    value_graphOfDefinable hDef hMap hn
  have hs (n : V) (hn : n ∈ (ω : V)) : f ‘ n ⊆ f ‘ (succ n) :=
    hf.2 n hn (succ n) (ω_succ_closed hn) (mem_succ_self n)
  refine ⟨g, subsetIncreasing_omega_of_successor hg fun n hn ↦ by
      rw [hgv n hn, hgv (succ n) (ω_succ_closed hn)]; exact hs (succ n) (ω_succ_closed hn),
    hgv, subset_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hny⟩ := mem_range_iff.mp hy
    have hn := (mem_of_mem_functions hg hny).1
    exact mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hf.1 (ω_succ_closed hn),
      ((value_eq_of_kpair_mem hg hny).symm.trans (hgv n hn)) ▸ hxy⟩
  · obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hny⟩ := mem_range_iff.mp hy
    have hn := (mem_of_mem_functions hf.1 hny).1
    exact mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn,
      (hgv n hn).symm ▸ hs n hn x ((value_eq_of_kpair_mem hf.1 hny).symm ▸ hxy)⟩

/-- Diagonal intersection `Δ_{x ∈ X} D(x) = {a ∈ P_κ(X) | ∀ x ∈ a, a ∈ D(x)}`. -/
noncomputable def smallSubsetDiagonalIntersection (D X κ : V) : V :=
  sep (subsetsBelowCardinality X κ) (fun a ↦ ∀ x ∈ a, a ∈ D ‘ x) (by definability)

@[simp] theorem mem_smallSubsetDiagonalIntersection {a D X κ : V} :
    a ∈ smallSubsetDiagonalIntersection D X κ ↔
      a ∈ subsetsBelowCardinality X κ ∧ ∀ x ∈ a, a ∈ D ‘ x := mem_sep_iff

instance smallSubsetDiagonalIntersection.definable :
    ℒₛₑₜ-function₃[V] smallSubsetDiagonalIntersection := by
  have hd : ℒₛₑₜ-relation₄[V] (fun B D X κ ↦ ∀ a, a ∈ B ↔
      a ∈ subsetsBelowCardinality X κ ∧ ∀ x ∈ a, a ∈ D ‘ x) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = smallSubsetDiagonalIntersection (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_smallSubsetDiagonalIntersection]

theorem smallSubsetDiagonalIntersection_empty_mem {D X κ : V}
    (hκ : IsOrdinal κ) (hω : (ω : V) ∈ κ) :
    ∅ ∈ smallSubsetDiagonalIntersection D X κ :=
  mem_smallSubsetDiagonalIntersection.mpr ⟨smallSubsets_empty_mem hω hκ,
    fun _ hx ↦ (not_mem_empty hx).elim⟩

theorem smallSubsetDiagonalIntersection_closed (hAC : HasChoice V) {D X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hClosed : ∀ x ∈ X, IsClosedInSmallSubsets (D ‘ x) X κ) :
    IsClosedInSmallSubsets (smallSubsetDiagonalIntersection D X κ) X κ := by
  refine ⟨fun _ ha ↦ (mem_smallSubsetDiagonalIntersection.mp ha).1, fun α hα hn f hf ↦ ?_⟩
  have hfP : IsSubsetIncreasingFunction f α (subsetsBelowCardinality X κ) :=
    ⟨mem_function_of_mem_function_of_subset hf.1
      fun _ ha ↦ (mem_smallSubsetDiagonalIntersection.mp ha).1, hf.2⟩
  have hb := (smallSubsets_club_self hAC hκ hr hω).1.2 α hα hn f hfP
  refine mem_smallSubsetDiagonalIntersection.mpr ⟨hb, fun x hx ↦ ?_⟩
  have hxX := (mem_subsetsBelowCardinality.mp hb).1 x hx
  obtain ⟨a, ha, hxa⟩ := mem_sUnion_iff.mp hx
  obtain ⟨n, hna⟩ := mem_range_iff.mp ha
  have hnα := (mem_of_mem_functions hf.1 hna).1
  have hxn : x ∈ f ‘ n := (value_eq_of_kpair_mem hf.1 hna).symm ▸ hxa
  refine (hClosed x hxX).union_mem_of_eventually_mem hκ.1 hα hf hnα fun i hi hni ↦ ?_
  have hfi := range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hi)
  exact (mem_smallSubsetDiagonalIntersection.mp hfi).2 x
    (hf.mono (hκ.1.of_mem hα) hnα hi hni x hxn)

theorem exists_smallSubsetDiagonalExtension (hAC : HasChoice V) {D X κ a : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : D ∈ (℘ (subsetsBelowCardinality X κ)) ^ X)
    (hClubs : ∀ x ∈ X, IsClubInSmallSubsets (D ‘ x) X κ)
    (ha : a ∈ subsetsBelowCardinality X κ) :
    ∃ b ∈ subsetsBelowCardinality X κ, a ⊆ b ∧ ∀ x ∈ a, b ∈ D ‘ x := by
  have has := (hAC.mem_subsetsBelowCardinality_iff hκ).mp ha
  have hDef : ℒₛₑₜ-function₁[V] (fun x ↦ D ‘ x) := by definability
  have hMap : ∀ x ∈ a, D ‘ x ∈ ℘ (subsetsBelowCardinality X κ) := fun x hx ↦
    range_subset_of_mem_function hD _ (value_mem_range hD (has.1 x hx))
  let g := graphOfDefinable a (℘ (subsetsBelowCardinality X κ)) (fun x ↦ D ‘ x) hDef
  have hg : g ∈ (℘ (subsetsBelowCardinality X κ)) ^ a := graphOfDefinable_mem_function hDef hMap
  have hgv (x : V) (hx : x ∈ a) : g ‘ x = D ‘ x := value_graphOfDefinable hDef hMap hx
  have hRange : ∀ C ∈ range g, IsClubInSmallSubsets C X κ := fun _ hC ↦ by
    obtain ⟨x, hxC⟩ := mem_range_iff.mp hC
    have hx := (mem_of_mem_functions hg hxC).1
    exact ((value_eq_of_kpair_mem hg hxC).symm.trans (hgv x hx)).symm ▸ hClubs x (has.1 x hx)
  have hle := hAC.range_cardLE hg
  have hClub := smallSubsets_club_intersection hAC hκ hr hω hRange
    ⟨hle.trans has.2.1, fun h ↦ has.2.2 (h.trans hle)⟩
  obtain ⟨b, hb, hab⟩ := hClub.2.2 a ha
  obtain ⟨hbP, hbAll⟩ := mem_intersectionWithin.mp hb
  exact ⟨b, hbP, hab, fun x hx ↦ hgv x hx ▸ hbAll _ (value_mem_range hg hx)⟩

/-- Diagonal intersections of `X`-indexed clubs on `P_κ(X)` are club. -/
theorem smallSubsetDiagonalIntersection_club (hAC : HasChoice V) {D X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : D ∈ (℘ (subsetsBelowCardinality X κ)) ^ X)
    (hClubs : ∀ x ∈ X, IsClubInSmallSubsets (D ‘ x) X κ) :
    IsClubInSmallSubsets (smallSubsetDiagonalIntersection D X κ) X κ := by
  have hClosed := smallSubsetDiagonalIntersection_closed hAC hκ hr hω fun x hx ↦ (hClubs x hx).1
  refine ⟨hClosed, hClosed.1, fun a ha ↦ ?_⟩
  let P := subsetsBelowCardinality X κ
  obtain ⟨q, hq, hqSpec⟩ := hAC.select_definable_relation P P
    (fun a b ↦ a ⊆ b ∧ ∀ x ∈ a, b ∈ D ‘ x) (by definability)
    fun a ha ↦ exists_smallSubsetDiagonalExtension hAC hκ hr hω hD hClubs ha
  obtain ⟨f, hf, hf0, hfs⟩ := exists_bounded_omega_iteration (fun a ↦ q ‘ a) (by definability)
    ha fun _ hb ↦ range_subset_of_mem_function hq _ (value_mem_range hq hb)
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ P :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hInc := subsetIncreasing_omega_of_successor hf fun n hn ↦
    (hfs n hn).symm ▸ (hqSpec _ (hfn n hn)).1
  have hωne : (ω : V) ≠ 0 := fun he ↦ by have h := zero_mem_ω (V := V); simp [he, zero_def] at h
  have hb : ⋃ˢ range f ∈ P := (smallSubsets_club_self hAC hκ hr hω).1.2 ω hω hωne f hInc
  refine ⟨⋃ˢ range f, mem_smallSubsetDiagonalIntersection.mpr ⟨hb, fun x hx ↦ ?_⟩,
    hf0 ▸ subset_sUnion_of_mem (value_mem_range hf zero_mem_ω)⟩
  have hxX := (mem_subsetsBelowCardinality.mp hb).1 x hx
  obtain ⟨b, hb', hxb⟩ := mem_sUnion_iff.mp hx
  obtain ⟨n, hnb⟩ := mem_range_iff.mp hb'
  have hn := (mem_of_mem_functions hf hnb).1
  have hxn : x ∈ f ‘ n := (value_eq_of_kpair_mem hf hnb).symm ▸ hxb
  obtain ⟨g, hgInc, hgv, hEq⟩ := hInc.exists_successor_shift
  rw [← hEq]
  refine (hClubs x hxX).1.union_mem_of_eventually_mem hκ.1 hω hgInc hn fun i hi hni ↦ ?_
  rw [hgv i hi, hfs i hi]
  exact (hqSpec _ (hfn i hi)).2 x (hInc.mono IsOrdinal.ω hn hi hni x hxn)

/-- Nonstationary subsets of `P_κ(X)`. -/
def IsNonstationaryInSmallSubsets (A X κ : V) : Prop :=
  A ⊆ subsetsBelowCardinality X κ ∧ ∃ C, IsClubInSmallSubsets C X κ ∧ C ∩ A = ∅

instance IsNonstationaryInSmallSubsets.definable :
    ℒₛₑₜ-relation₃[V] IsNonstationaryInSmallSubsets := by
  unfold IsNonstationaryInSmallSubsets; definability

theorem nonstationaryInSmallSubsets_iff_not_stationary {A X κ : V}
    (hA : A ⊆ subsetsBelowCardinality X κ) :
    IsNonstationaryInSmallSubsets A X κ ↔ ¬ IsStationaryInSmallSubsets A X κ := by
  refine ⟨fun ⟨_, C, hC, hd⟩ hs ↦ ?_, fun hn ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hs.2 C hC
    exact not_mem_empty (hd ▸ mem_inter_iff.mpr ⟨(mem_inter_iff.mp ha).2, (mem_inter_iff.mp ha).1⟩)
  · have h : ∃ C, IsClubInSmallSubsets C X κ ∧ ¬ IsNonempty (A ∩ C) := by
      by_contra h
      refine hn ⟨hA, fun C hC ↦ ?_⟩
      by_contra he
      exact h ⟨C, hC, he⟩
    obtain ⟨C, hC, he⟩ := h
    refine ⟨hA, C, hC, mem_ext fun a ↦ ?_⟩
    simp only [not_mem_empty, iff_false]
    exact fun ha ↦ he ⟨a, mem_inter_iff.mpr ⟨(mem_inter_iff.mp ha).2, (mem_inter_iff.mp ha).1⟩⟩

theorem IsNonstationaryInSmallSubsets.mono {A B X κ : V}
    (hB : IsNonstationaryInSmallSubsets B X κ) (hAB : A ⊆ B) :
    IsNonstationaryInSmallSubsets A X κ := by
  obtain ⟨hBP, C, hC, hd⟩ := hB
  refine ⟨subset_trans hAB hBP, C, hC, mem_ext fun a ↦ ?_⟩
  simp only [not_mem_empty, iff_false]
  exact fun ha ↦ not_mem_empty (hd ▸ mem_inter_iff.mpr
    ⟨(mem_inter_iff.mp ha).1, hAB a (mem_inter_iff.mp ha).2⟩)

theorem IsNonstationaryInSmallSubsets.union {A B X κ : V}
    (hA : IsNonstationaryInSmallSubsets A X κ) (hB : IsNonstationaryInSmallSubsets B X κ)
    (hAC : HasChoice V) (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsNonstationaryInSmallSubsets (A ∪ B) X κ := by
  obtain ⟨hAP, C, hC, hCA⟩ := hA
  obtain ⟨hBP, E, hE, hEB⟩ := hB
  refine ⟨fun a ha ↦ (mem_union_iff.mp ha).elim (hAP a) (hBP a),
    C ∩ E, hC.inter hE hAC hκ hr hω, mem_ext fun a ↦ ?_⟩
  simp only [not_mem_empty, iff_false]; intro ha
  obtain ⟨hCE, hAB⟩ := mem_inter_iff.mp ha
  rcases mem_union_iff.mp hAB with h | h
  · exact not_mem_empty (hCA ▸ mem_inter_iff.mpr ⟨(mem_inter_iff.mp hCE).1, h⟩)
  · exact not_mem_empty (hEB ▸ mem_inter_iff.mpr ⟨(mem_inter_iff.mp hCE).2, h⟩)

/-- Diagonal union `∇_{x ∈ X} D(x) = {a ∈ P_κ(X) | ∃ x ∈ a, a ∈ D(x)}`. -/
noncomputable def smallSubsetDiagonalUnion (D X κ : V) : V :=
  sep (subsetsBelowCardinality X κ) (fun a ↦ ∃ x ∈ a, a ∈ D ‘ x) (by definability)

@[simp] theorem mem_smallSubsetDiagonalUnion {a D X κ : V} :
    a ∈ smallSubsetDiagonalUnion D X κ ↔
      a ∈ subsetsBelowCardinality X κ ∧ ∃ x ∈ a, a ∈ D ‘ x := mem_sep_iff

instance smallSubsetDiagonalUnion.definable :
    ℒₛₑₜ-function₃[V] smallSubsetDiagonalUnion := by
  have hd : ℒₛₑₜ-relation₄[V] (fun B D X κ ↦ ∀ a, a ∈ B ↔
      a ∈ subsetsBelowCardinality X κ ∧ ∃ x ∈ a, a ∈ D ‘ x) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = smallSubsetDiagonalUnion (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_smallSubsetDiagonalUnion]

theorem smallSubsetDiagonalUnion_nonstationary (hAC : HasChoice V) {D X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hNS : ∀ x ∈ X, IsNonstationaryInSmallSubsets (D ‘ x) X κ) :
    IsNonstationaryInSmallSubsets (smallSubsetDiagonalUnion D X κ) X κ := by
  obtain ⟨E, hE, hChoice⟩ := hAC.select_definable_relation X (℘ (subsetsBelowCardinality X κ))
    (fun x C ↦ IsClubInSmallSubsets C X κ ∧ C ∩ (D ‘ x) = ∅) (by definability) fun x hx ↦ by
      obtain ⟨_, C, hC, hd⟩ := hNS x hx
      exact ⟨C, mem_power_iff.mpr hC.1.1, hC, hd⟩
  have hClub := smallSubsetDiagonalIntersection_club hAC hκ hr hω hE fun x hx ↦ (hChoice x hx).1
  refine ⟨fun _ ha ↦ (mem_smallSubsetDiagonalUnion.mp ha).1,
    smallSubsetDiagonalIntersection E X κ, hClub, mem_ext fun a ↦ ?_⟩
  simp only [not_mem_empty, iff_false]; intro ha
  obtain ⟨haE, haD⟩ := mem_inter_iff.mp ha
  obtain ⟨haP, x, hxa, haDx⟩ := mem_smallSubsetDiagonalUnion.mp haD
  have hxX := (mem_subsetsBelowCardinality.mp haP).1 x hxa
  exact not_mem_empty ((hChoice x hxX).2 ▸ mem_inter_iff.mpr
    ⟨(mem_smallSubsetDiagonalIntersection.mp haE).2 x hxa, haDx⟩)

/-- A function on `S ⊆ P_κ(X)` selecting an element of every nonempty `a ∈ S`. -/
def IsRegressiveOnSmallSubsets (f S : V) : Prop :=
  f ∈ (range f) ^ S ∧ ∀ a ∈ S, a ≠ ∅ → f ‘ a ∈ a

instance IsRegressiveOnSmallSubsets.definable :
    ℒₛₑₜ-relation[V] IsRegressiveOnSmallSubsets := by
  unfold IsRegressiveOnSmallSubsets; definability

theorem isRegressiveOnSmallSubsets_of_mem_function {f S Y : V}
    (hf : f ∈ Y ^ S) (hreg : ∀ a ∈ S, a ≠ ∅ → f ‘ a ∈ a) :
    IsRegressiveOnSmallSubsets f S := ⟨mem_function_range_of_mem_function hf, hreg⟩

/-- **Fodor's pressing-down lemma on `P_κ(X)`**: a regressive function on a stationary subset of
`P_κ(X)` has a stationary fiber. -/
theorem pressingDown_smallSubsets_stationary_level (hAC : HasChoice V) {f S X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInSmallSubsets S X κ) (hf : IsRegressiveOnSmallSubsets f S) :
    ∃ β ∈ range f, IsStationaryInSmallSubsets (functionLevelSet f S β) X κ := by
  by_contra hn
  have hLevel (β : V) : functionLevelSet f S β ⊆ subsetsBelowCardinality X κ :=
    fun a ha ↦ hS.1 a (mem_functionLevelSet.mp ha).1
  have hNS (β : V) : IsNonstationaryInSmallSubsets (functionLevelSet f S β) X κ :=
    (nonstationaryInSmallSubsets_iff_not_stationary (hLevel β)).mpr fun hs ↦ by
      obtain ⟨a, ha⟩ := hs.2 _ (smallSubsets_club_self hAC hκ hr hω)
      obtain ⟨haS, he⟩ := mem_functionLevelSet.mp (mem_inter_iff.mp ha).1
      exact hn ⟨β, he ▸ value_mem_range hf.1 haS, hs⟩
  have hDef : ℒₛₑₜ-function₁[V] (functionLevelSet f S) := by definability
  have hMap : ∀ β ∈ X, functionLevelSet f S β ∈ ℘ (subsetsBelowCardinality X κ) := fun β _ ↦
    mem_power_iff.mpr (hLevel β)
  let D := graphOfDefinable X (℘ (subsetsBelowCardinality X κ)) (functionLevelSet f S) hDef
  have hv (β : V) (hβ : β ∈ X) : D ‘ β = functionLevelSet f S β :=
    value_graphOfDefinable hDef hMap hβ
  have hDiag := smallSubsetDiagonalUnion_nonstationary hAC hκ hr hω
    fun β hβ ↦ (hv β hβ).symm ▸ hNS β
  have hCover : S ⊆ smallSubsetDiagonalUnion D X κ ∪ functionLevelSet f S (f ‘ ∅) := fun a ha ↦ by
    by_cases he : a = ∅
    · exact mem_union_iff.mpr (Or.inr (mem_functionLevelSet.mpr ⟨ha, congrArg (fun a ↦ f ‘ a) he⟩))
    · have hfa := hf.2 a ha he
      have hfaX := (mem_subsetsBelowCardinality.mp (hS.1 a ha)).1 _ hfa
      exact mem_union_iff.mpr (Or.inl (mem_smallSubsetDiagonalUnion.mpr
        ⟨hS.1 a ha, f ‘ a, hfa, (hv _ hfaX).symm ▸ mem_functionLevelSet.mpr ⟨ha, rfl⟩⟩))
  exact (nonstationaryInSmallSubsets_iff_not_stationary hS.1).mp
    ((hDiag.union (hNS (f ‘ ∅)) hAC hκ hr hω).mono hCover) hS

theorem pressingDown_smallSubsets (hAC : HasChoice V) {f S X κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInSmallSubsets S X κ) (hf : IsRegressiveOnSmallSubsets f S) :
    ∃ β ∈ range f, ∃ T, T ⊆ S ∧ IsStationaryInSmallSubsets T X κ ∧
      ∀ a ∈ T, f ‘ a = β := by
  obtain ⟨β, hβ, hs⟩ := pressingDown_smallSubsets_stationary_level hAC hκ hr hω hS hf
  exact ⟨β, hβ, functionLevelSet f S β, fun _ ha ↦ (mem_functionLevelSet.mp ha).1,
    hs, fun _ ha ↦ (mem_functionLevelSet.mp ha).2⟩

/-! ### Inclusion-directed families, binary hulls, directed closure, and finite capture -/

/-- A nonempty family directed under `⊆`. -/
def IsInclusionDirected (H : V) : Prop :=
  IsNonempty H ∧ ∀ a ∈ H, ∀ b ∈ H, ∃ c ∈ H, a ⊆ c ∧ b ⊆ c

instance IsInclusionDirected.definable : ℒₛₑₜ-predicate[V] IsInclusionDirected := by
  unfold IsInclusionDirected; definability

theorem IsInclusionDirected.finite_upper_bound {H A : V} (hH : IsInclusionDirected H)
    (hA : IsFinite A) (hAH : A ⊆ H) : ∃ b ∈ H, ⋃ˢ A ⊆ b :=
  finiteSet_induction (P := fun A : V ↦ A ⊆ H → ∃ b ∈ H, ⋃ˢ A ⊆ b) (by definability)
    (fun _ ↦ by obtain ⟨b, hb⟩ := hH.1; exact ⟨b, hb, by simp⟩)
    (fun a A ih hs ↦ by
      obtain ⟨b, hb, hub⟩ := ih fun _ hx ↦ hs _ (mem_insert.mpr (Or.inr hx))
      obtain ⟨c, hc, hac, hbc⟩ := hH.2 a (hs a (mem_insert.mpr (Or.inl rfl))) b hb
      refine ⟨c, hc, fun x hx ↦ ?_⟩
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact (mem_insert.mp hy).elim (fun he ↦ hac x (he ▸ hxy))
        fun hy ↦ hbc x (hub x (mem_sUnion_iff.mpr ⟨y, hy, hxy⟩))) hA hAH

theorem IsInclusionDirected.sUnion_mem_of_finite {H : V} (hH : IsInclusionDirected H)
    (hFin : IsFinite H) : ⋃ˢ H ∈ H := by
  obtain ⟨b, hb, hUb⟩ := hH.finite_upper_bound hFin (subset_refl H)
  exact (subset_antisymm hUb (subset_sUnion_of_mem hb)).symm ▸ hb

theorem IsInclusionDirected.exists_upper_function (hAC : HasChoice V) {H : V}
    (hH : IsInclusionDirected H) :
    ∃ q ∈ H ^ (H ×ˢ H), ∀ a ∈ H, ∀ b ∈ H, a ⊆ q ‘ ⟨a, b⟩ₖ ∧ b ⊆ q ‘ ⟨a, b⟩ₖ := by
  obtain ⟨q, hq, hs⟩ := hAC.select_definable_relation (H ×ˢ H) H
    (fun p c ↦ kpair.π₁ p ⊆ c ∧ kpair.π₂ p ⊆ c) (by definability) fun p hp ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hH.2 a ha b hb
  exact ⟨q, hq, fun a ha b hb ↦ by
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hs _ (kpair_mem_iff.mpr ⟨ha, hb⟩)⟩

theorem IsInclusionDirected.exists_omega_chain (hAC : HasChoice V) {H : V}
    (hH : IsInclusionDirected H) (hCount : H ≋ (ω : V)) :
    ∃ g, IsSubsetIncreasingFunction g ω H ∧ ⋃ˢ range g = ⋃ˢ H := by
  obtain ⟨e, he⟩ := hCount.symm.exists_bijective
  have hev (n : V) (hn : n ∈ (ω : V)) : e ‘ n ∈ H :=
    range_subset_of_mem_function he.1 _ (value_mem_range he.1 hn)
  obtain ⟨q, hq, hUpper⟩ := hH.exists_upper_function hAC
  let F : V → V := fun p ↦ ⟨succ (kpair.π₁ p), q ‘ ⟨kpair.π₂ p, e ‘ (kpair.π₁ p)⟩ₖ⟩ₖ
  have hFd : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  have hF (p : V) (hp : p ∈ (ω : V) ×ˢ H) : F p ∈ (ω : V) ×ˢ H := by
    obtain ⟨n, hn, b, hb, rfl⟩ := mem_prod_iff.mp hp
    simp only [F, kpair.π₁_kpair, kpair.π₂_kpair]
    exact kpair_mem_iff.mpr ⟨ω_succ_closed hn, range_subset_of_mem_function hq _
      (value_mem_range hq (kpair_mem_iff.mpr ⟨hb, hev n hn⟩))⟩
  obtain ⟨r, hr, hr0, hrs⟩ := exists_bounded_omega_iteration F hFd
    (kpair_mem_iff.mpr ⟨zero_mem_ω, hev 0 zero_mem_ω⟩) hF
  have hrv (n : V) (hn : n ∈ (ω : V)) : r ‘ n ∈ (ω : V) ×ˢ H :=
    range_subset_of_mem_function hr _ (value_mem_range hr hn)
  have hFirst : ∀ n ∈ (ω : V), kpair.π₁ (r ‘ n) = n :=
    naturalNumber_induction (P := fun n ↦ kpair.π₁ (r ‘ n) = n) (by definability)
      (by rw [hr0, kpair.π₁_kpair])
      fun n hn ih ↦ by rw [hrs n hn]; simp only [F, kpair.π₁_kpair, ih]
  have hSecond (n : V) (hn : n ∈ (ω : V)) : kpair.π₂ (r ‘ n) ∈ H := by
    obtain ⟨_, _, b, hb, hh⟩ := mem_prod_iff.mp (hrv n hn)
    rw [hh, kpair.π₂_kpair]; exact hb
  have hDef : ℒₛₑₜ-function₁[V] (fun n ↦ kpair.π₂ (r ‘ n)) := by definability
  let g := graphOfDefinable (ω : V) H (fun n ↦ kpair.π₂ (r ‘ n)) hDef
  have hg : g ∈ H ^ (ω : V) := graphOfDefinable_mem_function hDef hSecond
  have hgv (n : V) (hn : n ∈ (ω : V)) : g ‘ n = kpair.π₂ (r ‘ n) :=
    value_graphOfDefinable hDef hSecond hn
  have hgs (n : V) (hn : n ∈ (ω : V)) : g ‘ (succ n) = q ‘ ⟨g ‘ n, e ‘ n⟩ₖ := by
    rw [hgv (succ n) (ω_succ_closed hn), hrs n hn]
    simp only [F, kpair.π₂_kpair, hFirst n hn, hgv n hn]
  have hgvH (n : V) (hn : n ∈ (ω : V)) : g ‘ n ∈ H :=
    range_subset_of_mem_function hg _ (value_mem_range hg hn)
  refine ⟨g, subsetIncreasing_omega_of_successor hg fun n hn ↦ by
      rw [hgs n hn]; exact (hUpper _ (hgvH n hn) _ (hev n hn)).1,
    subset_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp hx
    exact mem_sUnion_iff.mpr ⟨b, range_subset_of_mem_function hg b hb, hxb⟩
  · obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hnb⟩ := mem_range_iff.mp (he.2.2.symm ▸ hb)
    have hn := (mem_of_mem_functions he.1 hnb).1
    refine mem_sUnion_iff.mpr ⟨g ‘ (succ n), value_mem_range hg (ω_succ_closed hn), ?_⟩
    rw [hgs n hn]
    exact (hUpper _ (hgvH n hn) _ (hev n hn)).2 x ((value_eq_of_kpair_mem he.1 hnb).symm ▸ hxb)

theorem HasChoice.image_cardLE_of_subset (hAC : HasChoice V) {f X Y A : V}
    (hf : f ∈ Y ^ X) (hA : A ⊆ X) : (f “ A) ≤# A := by
  let r := f ↾ A
  have : IsFunction f := IsFunction.of_mem hf
  have : IsFunction r := IsFunction.restrict f A
  have hd : domain r = A := by
    rw [domain_restrict_eq, domain_eq_of_mem_function hf, inter_eq_right_of_subset hA]
  have hr : r ∈ (range r) ^ A := by simpa only [hd] using IsFunction.mem_function r
  exact hAC.range_cardLE hr

/-- Closure of `B` under a binary operation `q`. -/
def IsBinaryClosed (q B : V) : Prop := ∀ a ∈ B, ∀ b ∈ B, q ‘ ⟨a, b⟩ₖ ∈ B

instance IsBinaryClosed.definable : ℒₛₑₜ-relation[V] IsBinaryClosed := by
  unfold IsBinaryClosed; definability

/-- Smallest `q`-closed subset of `H` containing `A`. -/
noncomputable def binarySubsetHull (q H A : V) : V :=
  intersectionWithin H (sep (℘ H) (fun B ↦ A ⊆ B ∧ IsBinaryClosed q B) (by definability))

@[simp] theorem mem_binarySubsetHull {q H A x : V} : x ∈ binarySubsetHull q H A ↔
    x ∈ H ∧ ∀ B, B ⊆ H → A ⊆ B → IsBinaryClosed q B → x ∈ B := by
  simp only [binarySubsetHull, mem_intersectionWithin, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ ⟨h.1, fun B hBH hAB hB ↦ h.2 B ⟨hBH, hAB, hB⟩⟩,
    fun h ↦ ⟨h.1, fun B hB ↦ h.2 B hB.1 hB.2.1 hB.2.2⟩⟩

instance binarySubsetHull.definable : ℒₛₑₜ-function₃[V] binarySubsetHull := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K q H A ↦ ∀ x, x ∈ K ↔
      x ∈ H ∧ ∀ B, B ⊆ H → A ⊆ B → IsBinaryClosed q B → x ∈ B) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = binarySubsetHull (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_binarySubsetHull]

theorem binarySubsetHull_subset (q H A : V) : binarySubsetHull q H A ⊆ H :=
  fun _ hx ↦ (mem_binarySubsetHull.mp hx).1

theorem subset_binarySubsetHull {q H A : V} (hA : A ⊆ H) : A ⊆ binarySubsetHull q H A :=
  fun x hx ↦ mem_binarySubsetHull.mpr ⟨hA x hx, fun _ _ hAB _ ↦ hAB x hx⟩

theorem binarySubsetHull_least {q H A B : V} (hB : B ⊆ H) (hAB : A ⊆ B)
    (hClosed : IsBinaryClosed q B) : binarySubsetHull q H A ⊆ B :=
  fun _ hx ↦ (mem_binarySubsetHull.mp hx).2 B hB hAB hClosed

theorem binarySubsetHull_closed {q H A : V} (hq : q ∈ H ^ (H ×ˢ H)) :
    IsBinaryClosed q (binarySubsetHull q H A) := fun a ha b hb ↦
  mem_binarySubsetHull.mpr
    ⟨range_subset_of_mem_function hq _ (value_mem_range hq
      (kpair_mem_iff.mpr ⟨(mem_binarySubsetHull.mp ha).1, (mem_binarySubsetHull.mp hb).1⟩)),
     fun B hBH hAB hB ↦ hB a ((mem_binarySubsetHull.mp ha).2 B hBH hAB hB)
      b ((mem_binarySubsetHull.mp hb).2 B hBH hAB hB)⟩

theorem binarySubsetHull_mono {q H A B : V} (hAB : A ⊆ B) :
    binarySubsetHull q H A ⊆ binarySubsetHull q H B := fun _ hx ↦ by
  obtain ⟨hxH, hx⟩ := mem_binarySubsetHull.mp hx
  exact mem_binarySubsetHull.mpr ⟨hxH, fun K hKH hBK hK ↦ hx K hKH (subset_trans hAB hBK) hK⟩

theorem binarySubsetHull_cardLE (hAC : HasChoice V) {q H A ν : V}
    (hq : q ∈ H ^ (H ×ˢ H)) (hA : A ⊆ H) (hν : IsCardinal ν)
    (hων : (ω : V) ⊆ ν) (hSize : A ≤# ν) : binarySubsetHull q H A ≤# ν := by
  let Z := sep (℘ H) (fun B ↦ B ≤# ν) (by definability)
  let F : V → V := fun B ↦ B ∪ (q “ (B ×ˢ B))
  have hFd : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  have hF (B : V) (hB : B ∈ Z) : F B ∈ Z := by
    obtain ⟨hBP, hSize⟩ := mem_sep_iff.mp hB
    have hBH := mem_power_iff.mp hBP
    have hi := hAC.image_cardLE_of_subset hq (prod_subset_prod_of_subset hBH hBH)
    have hProd := (hSize.prod hSize).trans (prod_cardEQ_self_of_isCardinal_of_ω_subset hν hων).le
    exact mem_sep_iff.mpr ⟨mem_power_iff.mpr fun x hx ↦
      (mem_union_iff.mp hx).elim (hBH x) (image_subset_of_mem_function hq x),
      hAC.union_cardLE_of_bound hν hων hSize (hi.trans hProd)⟩
  obtain ⟨f, hf, hf0, hfs⟩ := exists_bounded_omega_iteration F hFd
    (mem_sep_iff.mpr ⟨mem_power_iff.mpr hA, hSize⟩ : A ∈ Z) hF
  have hInc := subsetIncreasing_omega_of_successor hf fun n hn ↦
    (hfs n hn).symm ▸ subset_union_left _ _
  let K := ⋃ˢ range f
  have hKH : K ⊆ H := fun x hx ↦ by
    obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (mem_sep_iff.mp (range_subset_of_mem_function hf B hB)).1 x hxB
  have hAK : A ⊆ K := hf0 ▸ subset_sUnion_of_mem (value_mem_range hf zero_mem_ω)
  have hKSize : K ≤# ν := hAC.sUnion_cardLE_of_bound hν hων
    ((hAC.range_cardLE hf).trans (cardLE_of_subset hων))
    fun B hB ↦ (mem_sep_iff.mp (range_subset_of_mem_function hf B hB)).2
  have hKClosed : IsBinaryClosed q K := fun a ha b hb ↦ by
    obtain ⟨B, hB, haB⟩ := mem_sUnion_iff.mp ha
    obtain ⟨n, hnB⟩ := mem_range_iff.mp hB
    have hn := (mem_of_mem_functions hf hnB).1
    have han : a ∈ f ‘ n := (value_eq_of_kpair_mem hf hnB).symm ▸ haB
    obtain ⟨E, hE, hbE⟩ := mem_sUnion_iff.mp hb
    obtain ⟨m, hmE⟩ := mem_range_iff.mp hE
    have hm := (mem_of_mem_functions hf hmE).1
    have hbm : b ∈ f ‘ m := (value_eq_of_kpair_mem hf hmE).symm ▸ hbE
    have : IsOrdinal n := IsOrdinal.of_mem hn
    have : IsOrdinal m := IsOrdinal.of_mem hm
    have hk : n ∪ m ∈ (ω : V) := by
      rcases IsOrdinal.subset_or_supset n m with h | h
      · exact (union_eq_iff_left.mpr h).symm ▸ hm
      · exact (union_eq_iff_right.mpr h).symm ▸ hn
    have hp : ⟨a, b⟩ₖ ∈ (f ‘ (n ∪ m)) ×ˢ (f ‘ (n ∪ m)) := kpair_mem_iff.mpr
      ⟨hInc.mono IsOrdinal.ω hn hk (subset_union_left _ _) a han,
       hInc.mono IsOrdinal.ω hm hk (subset_union_right _ _) b hbm⟩
    have hqim : q ‘ ⟨a, b⟩ₖ ∈ q “ ((f ‘ (n ∪ m)) ×ˢ (f ‘ (n ∪ m))) := by
      obtain ⟨_, _, hpc⟩ := exists_of_mem_function hq _ (kpair_mem_iff.mpr ⟨hKH a ha, hKH b hb⟩)
      exact (value_eq_of_kpair_mem hq hpc).symm ▸ mem_image_iff.mpr ⟨_, hp, hpc⟩
    refine mem_sUnion_iff.mpr ⟨f ‘ (succ (n ∪ m)), value_mem_range hf (ω_succ_closed hk), ?_⟩
    rw [hfs _ hk]
    exact mem_union_iff.mpr (Or.inr hqim)
  exact (cardLE_of_subset (binarySubsetHull_least hKH hAK hKClosed)).trans hKSize

/-- Chain closure in `P_κ(X)` implies closure under nonempty directed unions of size `< κ`. -/
theorem IsClosedInSmallSubsets.sUnion_mem_of_directed (hAC : HasChoice V) {C X κ H : V}
    (hC : IsClosedInSmallSubsets C X κ) (hκ : IsCardinal κ)
    (hH : IsInclusionDirected H) (hHC : H ⊆ C) (hSmall : H <# κ) : ⋃ˢ H ∈ C := by
  let P : V → Prop := fun μ ↦ IsCardinal μ → μ ∈ κ →
    ∀ H, H ≋ μ → IsInclusionDirected H → H ⊆ C → ⋃ˢ H ∈ C
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have hall : ∀ μ : Ordinal V, P μ.val := by
    apply transfinite_induction (P := P) hP
    intro μ ih hμ hμκ H heH hDir hHC
    have : IsOrdinal μ.val := hμ.1
    have hcases : μ.val ∈ (ω : V) ∨ (ω : V) ⊆ μ.val := by
      rcases IsOrdinal.mem_trichotomy μ.val (ω : V) with hm | he | hm
      · exact Or.inl hm
      · exact Or.inr (he.symm ▸ subset_refl (ω : V))
      · exact Or.inr (hμ.1.transitive _ hm)
    rcases hcases with hfin | hωμ
    · exact hHC _ (hDir.sUnion_mem_of_finite ⟨μ.val, hfin, heH⟩)
    by_cases heω : μ.val = (ω : V)
    · obtain ⟨g, hg, hgU⟩ := hDir.exists_omega_chain hAC (heω ▸ heH)
      have hωne : (ω : V) ≠ 0 := fun he ↦ by have h := zero_mem_ω (V := V); simp [he, zero_def] at h
      exact hgU ▸ hC.2 ω (heω ▸ hμκ) hωne g
        ⟨mem_function_of_mem_function_of_subset hg.1 hHC, hg.2⟩
    have hωμ' : (ω : V) ∈ μ.val :=
      (IsOrdinal.subset_iff.mp hωμ).elim (fun he ↦ (heω he.symm).elim) id
    have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hμ hωμ
    obtain ⟨e, he⟩ := heH.symm.exists_bijective
    obtain ⟨q, hq, hUpper⟩ := hDir.exists_upper_function hAC
    let K : V → V := fun α ↦ binarySubsetHull q H (image e (succ α))
    have hKd : ℒₛₑₜ-function₁[V] K := by unfold K; definability
    have hSeed (α : V) : image e (succ α) ⊆ H := image_subset_of_mem_function he.1
    have hKH (α : V) : K α ⊆ H := binarySubsetHull_subset q H _
    have heK (α : V) (hα : α ∈ μ.val) : e ‘ α ∈ K α := by
      refine subset_binarySubsetHull (hSeed α) _ ?_
      obtain ⟨_, _, hαb⟩ := exists_of_mem_function he.1 α hα
      exact (value_eq_of_kpair_mem he.1 hαb).symm ▸ mem_image_iff.mpr ⟨α, mem_succ_self α, hαb⟩
    have hKdir (α : V) (hα : α ∈ μ.val) : IsInclusionDirected (K α) :=
      ⟨⟨e ‘ α, heK α hα⟩, fun a ha b hb ↦
        ⟨q ‘ ⟨a, b⟩ₖ, binarySubsetHull_closed hq a ha b hb,
         hUpper a (hKH α a ha) b (hKH α b hb)⟩⟩
    have hKsmall (α : V) (hα : α ∈ μ.val) : card (K α) ∈ μ.val := by
      have hsα := hlim.succ_mem hα
      have hρ := hAC.card_spec (succ α)
      have hρμ := card_mem_of_mem_of_isCardinal hμ (hμ.1.of_mem hsα) hsα
      have : IsOrdinal (card (succ α)) := hρ.1.1
      let ν := (ω : V) ∪ card (succ α)
      have hν : IsCardinal ν ∧ ν ∈ μ.val ∧ (ω : V) ⊆ ν ∧ card (succ α) ⊆ ν := by
        rcases IsOrdinal.subset_or_supset (ω : V) (card (succ α)) with h | h
        · have heν : ν = card (succ α) := union_eq_iff_left.mpr h
          exact heν.symm ▸ ⟨hρ.1, hρμ, h, subset_refl _⟩
        · have heν : ν = (ω : V) := union_eq_iff_right.mpr h
          exact heν.symm ▸ ⟨isCardinal_ω, hωμ', subset_refl _, h⟩
      have hSeedSize : image e (succ α) ≤# ν :=
        (hAC.image_cardLE_of_subset he.1 (hμ.1.transitive _ hsα)).trans
          (hρ.2.ge.trans (cardLE_of_subset hν.2.2.2))
      have hSize := binarySubsetHull_cardLE hAC hq (hSeed α) hν.1 hν.2.2.1 hSeedSize
      have hc := hAC.card_spec (K α)
      have hlt := (cardLT_iff_mem_of_isCardinal hν.1 hμ).mpr hν.2.1
      exact (cardLT_iff_mem_of_isCardinal hc.1 hμ).mp
        ⟨hc.2.le.trans (hSize.trans hlt.1), fun h ↦ hlt.2 (h.trans (hc.2.le.trans hSize))⟩
    have hUC (α : V) (hα : α ∈ μ.val) : ⋃ˢ K α ∈ C := by
      have hc := hAC.card_spec (K α)
      exact ih ⟨card (K α), hc.1.1⟩ (Ordinal.lt_def.mpr (hKsmall α hα)) hc.1
        (hκ.1.transitive μ.val hμκ _ (hKsmall α hα)) (K α) hc.2.symm (hKdir α hα)
        (subset_trans (hKH α) hHC)
    have hKmono {α β : V} (hα : α ∈ μ.val) (hβ : β ∈ μ.val) (hαβ : α ∈ β) : K α ⊆ K β :=
      binarySubsetHull_mono (image_mono fun z hz ↦ (mem_succ_iff.mp hz).elim
        (fun he ↦ mem_succ_iff.mpr (Or.inr (he.symm ▸ hαβ)))
        fun hm ↦ mem_succ_iff.mpr (Or.inr ((hμ.1.of_mem hβ).transitive α hαβ z hm)))
    have hUdef : ℒₛₑₜ-function₁[V] (fun α ↦ ⋃ˢ K α) := by definability
    let u := graphOfDefinable μ.val C (fun α ↦ ⋃ˢ K α) hUdef
    have hu : u ∈ C ^ μ.val := graphOfDefinable_mem_function hUdef hUC
    have huv (α : V) (hα : α ∈ μ.val) : u ‘ α = ⋃ˢ K α := value_graphOfDefinable hUdef hUC hα
    have hInc : IsSubsetIncreasingFunction u μ.val C := ⟨hu, fun α hα β hβ hαβ ↦ by
      rw [huv α hα, huv β hβ]
      intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_sUnion_iff.mp hx
      exact mem_sUnion_iff.mpr ⟨a, hKmono hα hβ hαβ a ha, hxa⟩⟩
    have hEq : ⋃ˢ range u = ⋃ˢ H := subset_antisymm
      (fun x hx ↦ by
        obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp hx
        obtain ⟨α, hαb⟩ := mem_range_iff.mp hb
        have hα := (mem_of_mem_functions hu hαb).1
        obtain ⟨a, ha, hxa⟩ := mem_sUnion_iff.mp
          (((value_eq_of_kpair_mem hu hαb).symm.trans (huv α hα)) ▸ hxb)
        exact mem_sUnion_iff.mpr ⟨a, hKH α a ha, hxa⟩)
      (fun x hx ↦ by
        obtain ⟨a, ha, hxa⟩ := mem_sUnion_iff.mp hx
        obtain ⟨α, hαa⟩ := mem_range_iff.mp (he.2.2.symm ▸ ha)
        have hα := (mem_of_mem_functions he.1 hαa).1
        exact mem_sUnion_iff.mpr ⟨u ‘ α, value_mem_range hu hα,
          (huv α hα).symm ▸ mem_sUnion_iff.mpr
            ⟨e ‘ α, heK α hα, (value_eq_of_kpair_mem he.1 hαa).symm ▸ hxa⟩⟩)
    exact hEq ▸ hC.2 μ.val hμκ (fun he ↦ by simp [he, zero_def] at hωμ') u hInc
  have hc := hAC.card_spec H
  have hcardκ := (cardLT_iff_mem_of_isCardinal hc.1 hκ).mp
    ⟨hc.2.le.trans hSmall.1, fun h ↦ hSmall.2 (h.trans hc.2.le)⟩
  exact hall ⟨card H, hc.1.1⟩ hc.1 hcardκ H hc.2.symm hH hHC

theorem finiteSubsets_mono {A B : V} (hAB : A ⊆ B) : finiteSubsets A ⊆ finiteSubsets B :=
  fun _ hs ↦ mem_finiteSubsets.mpr ⟨subset_trans (mem_finiteSubsets.mp hs).1 hAB,
    (mem_finiteSubsets.mp hs).2⟩

/-- A finite subset of a directed union is contained in a single member. -/
theorem IsInclusionDirected.captures_finite {H s : V} (hH : IsInclusionDirected H)
    (hs : IsFinite s) (hsU : s ⊆ ⋃ˢ H) : ∃ a ∈ H, s ⊆ a :=
  finiteSet_induction (P := fun s : V ↦ s ⊆ ⋃ˢ H → ∃ a ∈ H, s ⊆ a) (by definability)
    (fun _ ↦ by obtain ⟨a, ha⟩ := hH.1; exact ⟨a, ha, empty_subset a⟩)
    (fun x s ih hsub ↦ by
      obtain ⟨a, ha, hsa⟩ := ih fun _ hy ↦ hsub _ (mem_insert.mpr (Or.inr hy))
      obtain ⟨b, hb, hxb⟩ := mem_sUnion_iff.mp (hsub x (mem_insert.mpr (Or.inl rfl)))
      obtain ⟨c, hc, hac, hbc⟩ := hH.2 a ha b hb
      exact ⟨c, hc, fun y hy ↦ (mem_insert.mp hy).elim (fun he ↦ he.symm ▸ hbc x hxb)
        fun hy ↦ hac y (hsa y hy)⟩) hs hsU

theorem IsSubsetIncreasingFunction.range_directed {g α Y : V}
    (hg : IsSubsetIncreasingFunction g α Y) (hα : IsOrdinal α) (hne : α ≠ ∅) :
    IsInclusionDirected (range g) := by
  obtain ⟨n, hn⟩ := ne_empty_iff_isNonempty.mp hne
  refine ⟨⟨g ‘ n, value_mem_range hg.1 hn⟩, fun a ha b hb ↦ ?_⟩
  obtain ⟨i, hia⟩ := mem_range_iff.mp ha
  obtain ⟨j, hjb⟩ := mem_range_iff.mp hb
  have hi := (mem_of_mem_functions hg.1 hia).1
  have hj := (mem_of_mem_functions hg.1 hjb).1
  have hia' := value_eq_of_kpair_mem hg.1 hia
  have hjb' := value_eq_of_kpair_mem hg.1 hjb
  have : IsOrdinal i := hα.of_mem hi
  have : IsOrdinal j := hα.of_mem hj
  rcases IsOrdinal.subset_or_supset i j with h | h
  · exact ⟨b, hb, by simpa only [hia', hjb'] using hg.mono hα hi hj h, subset_refl b⟩
  · exact ⟨a, ha, subset_refl a, by simpa only [hia', hjb'] using hg.mono hα hj hi h⟩

theorem HasChoice.finiteSubsets_cardLT (hAC : HasChoice V) {a κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (ha : a <# κ) : finiteSubsets a <# κ := by
  by_cases hFin : IsFinite a
  · have hFin' : IsFinite (finiteSubsets a) := hFin.power.of_subset
      fun _ hs ↦ mem_power_iff.mpr (mem_finiteSubsets.mp hs).1
    exact ⟨hFin'.cardLE_of_omega_subset (hκ.1.transitive _ hω),
      hFin'.not_cardLE_of_omega_subset (hκ.1.transitive _ hω)⟩
  · have hc := hAC.card_spec a
    have he := (hAC.finiteSubsets_cardEQ_of_cardEQ hc.1
      (hAC.omega_subset_card_of_infinite hFin) hc.2.symm).trans hc.2
    exact ⟨he.le.trans ha.1, fun h ↦ ha.2 (h.trans he.le)⟩

end FFL.FirstOrder.SetTheory
