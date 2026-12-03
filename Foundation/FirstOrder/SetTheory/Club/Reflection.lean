module

public import Foundation.FirstOrder.SetTheory.Club.Silver
public import Foundation.FirstOrder.SetTheory.Regularity.Mostowski

/-!
# Cofinality Clubs, Normal Stationary Transport, the Mahlo Operation, and Stationary Reflection

This file extends the club and nonstationary theory from regular cardinals to arbitrary limit
ordinals of uncountable cofinality, establishes normal-function transport of clubs and stationary
sets, defines the Mahlo reflection operation and its representative-free lift to the Boolean
quotient `℘(α)/NS_α`, and proves that the stationary reflection order `A < B` on stationary
subsets of a regular uncountable cardinal `κ` is transitive, invariant modulo `NS_κ`, and
well-founded (`stationaryReflects_isWellFoundedClassRelation`).

## References

- [Jec03, Chapter 8]
- [Sch14, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Clubs and cofinality completeness on arbitrary limit ordinals -/

/-- A sequence shorter than `cf(κ)` has bounded supremum below `κ`, choice-free. -/
theorem IsLimitOrdinal.sup_range_mem_of_cofinality {κ β f : V}
    (hκ : IsLimitOrdinal κ) (hβ : β ∈ cofinality κ) (hf : f ∈ κ ^ β) :
    ⋃ˢ range f ∈ κ := by
  have hSub : ⋃ˢ range f ⊆ κ := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hκ.isOrdinal.transitive y (range_subset_of_mem_function hf y hy) x hxy
  have : IsOrdinal κ := hκ.isOrdinal
  have : IsOrdinal (⋃ˢ range f) :=
    IsOrdinal.sUnion fun _ hy ↦ hκ.isOrdinal.of_mem (range_subset_of_mem_function hf _ hy)
  rcases IsOrdinal.subset_iff.mp hSub with he | hm
  · exact (not_isCofinal_range_of_mem_cofinality hκ hβ hf
      ⟨range_subset_of_mem_function hf, he⟩).elim
  · exact hm

theorem IsClubInOrdinal.inter_above_of_cofinality {C D κ x : V} (hC : IsClubInOrdinal C κ)
    (hD : IsClubInOrdinal D κ) (hκ : IsLimitOrdinal κ)
    (hω : (ω : V) ∈ cofinality κ) (hx : x ∈ κ) : ∃ δ ∈ C ∩ D, x ∈ δ := by
  obtain ⟨f, hf, hf0, hfs⟩ := exists_clubAlternatingSequence hC.2 hD.2 hx
  let δ := ⋃ˢ range f
  have hδκ : δ ∈ κ := hκ.sup_range_mem_of_cofinality hω hf
  have hδord := hκ.isOrdinal.of_mem hδκ
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hcn (n : V) (hn : n ∈ (ω : V)) := hC.2.next_spec (hfn n hn)
  have hdn (n : V) (hn : n ∈ (ω : V)) := hD.2.next_spec (hC.1.2.1 _ (hcn n hn).1)
  have hcs (n : V) (hn : n ∈ (ω : V)) : nextClubPoint C (f ‘ n) ∈ f ‘ (succ n) := by
    rw [hfs n hn]; exact (hdn n hn).2
  have hGrow (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ f ‘ (succ n) :=
    (hκ.isOrdinal.of_mem (hfn (succ n) (ω_succ_closed hn))).transitive _ (hcs n hn) _ (hcn n hn).2
  have hfδ (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ δ :=
    mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hf (ω_succ_closed hn), hGrow n hn⟩
  have hxδ : x ∈ δ := hf0 ▸ hfδ 0 zero_mem_ω
  have hδne : δ ≠ 0 := fun he ↦ by simp [he, zero_def] at hxδ
  have hLimC : IsOrdinalLimitPoint C δ :=
    ⟨hδord, hδne, subset_antisymm
      (fun z hz ↦ by
        obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
        exact hδord.transitive y (mem_inter_iff.mp hy).2 z hzy)
      (fun z hz ↦ by
        obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
        obtain ⟨n, hny⟩ := mem_range_iff.mp hy
        have hn := (mem_of_mem_functions hf hny).1
        rw [← value_eq_of_kpair_mem hf hny] at hzy
        have hcδ := hδord.transitive _ (hfδ (succ n) (ω_succ_closed hn)) _ (hcs n hn)
        exact mem_sUnion_iff.mpr ⟨nextClubPoint C (f ‘ n), mem_inter_iff.mpr ⟨(hcn n hn).1, hcδ⟩,
          (hκ.isOrdinal.of_mem (hC.1.2.1 _ (hcn n hn).1)).transitive _ (hcn n hn).2 z hzy⟩)⟩
  have hLimD : IsOrdinalLimitPoint D δ :=
    ⟨hδord, hδne, subset_antisymm
      (fun z hz ↦ by
        obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
        exact hδord.transitive y (mem_inter_iff.mp hy).2 z hzy)
      (fun z hz ↦ by
        obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
        obtain ⟨n, hny⟩ := mem_range_iff.mp hy
        have hn := (mem_of_mem_functions hf hny).1
        rw [← value_eq_of_kpair_mem hf hny] at hzy
        have hsD : f ‘ (succ n) ∈ D := by rw [hfs n hn]; exact (hdn n hn).1
        exact mem_sUnion_iff.mpr ⟨f ‘ (succ n),
          mem_inter_iff.mpr ⟨hsD, hfδ (succ n) (ω_succ_closed hn)⟩,
          (hκ.isOrdinal.of_mem (hfn (succ n) (ω_succ_closed hn))).transitive _
            (hGrow n hn) z hzy⟩)⟩
  exact ⟨δ, mem_inter_iff.mpr ⟨hC.1.2.2 δ hδκ hLimC, hD.1.2.2 δ hδκ hLimD⟩, hxδ⟩

theorem IsClubInOrdinal.inter_of_cofinality {C D κ : V} (hC : IsClubInOrdinal C κ)
    (hD : IsClubInOrdinal D κ) (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) :
    IsClubInOrdinal (C ∩ D) κ :=
  ⟨hC.1.inter hD.1, hκ.isOrdinal, (hC.1.inter hD.1).2.1, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact hκ.isOrdinal.transitive y (hC.1.2.1 y (mem_inter_iff.mp hy).1) x hxy)
    (fun x hx ↦ by
      obtain ⟨δ, hδ, hxδ⟩ := hC.inter_above_of_cofinality hD hκ hω hx
      exact mem_sUnion_iff.mpr ⟨δ, hδ, hxδ⟩)⟩

theorem clubFamilyStep_spec_of_cofinality {D α κ x : V} (hκ : IsLimitOrdinal κ)
    (hα : α ∈ cofinality κ) (hx : x ∈ κ)
    (hD : ∀ i ∈ α, IsUnboundedInOrdinal (D ‘ i) κ) :
    clubFamilyStep D α κ x ∈ κ ∧ x ∈ clubFamilyStep D α κ x ∧
      ∀ i ∈ α, nextClubPoint (D ‘ i) x ∈ clubFamilyStep D α κ x := by
  have hNext (i : V) (hi : i ∈ α) : nextClubPoint (D ‘ i) x ∈ κ :=
    (hD i hi).2.1 _ ((hD i hi).next_spec hx).1
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ nextClubPoint (D ‘ i) x) := by definability
  let g := graphOfDefinable α κ (fun i ↦ nextClubPoint (D ‘ i) x) hDef
  have hg : g ∈ κ ^ α := graphOfDefinable_mem_function hDef hNext
  have hv (i : V) (hi : i ∈ α) : g ‘ i = nextClubPoint (D ‘ i) x :=
    value_graphOfDefinable hDef hNext hi
  have hr : range g = clubFamilyNextValues D α κ x := mem_ext fun y ↦
    ⟨fun hy ↦ by
      obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
      have hi := (mem_of_mem_functions hg hiy).1
      exact mem_clubFamilyNextValues.mpr ⟨range_subset_of_mem_function hg y hy,
        i, hi, (value_eq_of_kpair_mem hg hiy).symm.trans (hv i hi)⟩,
     fun hy ↦ by
      obtain ⟨_, i, hi, he⟩ := mem_clubFamilyNextValues.mp hy
      exact ((hv i hi).trans he.symm) ▸ value_mem_range hg hi⟩
  have hSup : ⋃ˢ clubFamilyNextValues D α κ x ∈ κ := hr ▸ hκ.sup_range_mem_of_cofinality hα hg
  have hU : ⋃ˢ insert x (clubFamilyNextValues D α κ x) ∈ κ := by
    have he : ⋃ˢ insert x (clubFamilyNextValues D α κ x) =
        x ∪ ⋃ˢ clubFamilyNextValues D α κ x := by
      ext y; simp only [mem_sUnion_iff, mem_insert, mem_union_iff]; aesop
    have : IsOrdinal x := hκ.isOrdinal.of_mem hx
    have : IsOrdinal (⋃ˢ clubFamilyNextValues D α κ x) := hκ.isOrdinal.of_mem hSup
    rw [he]
    rcases IsOrdinal.subset_or_supset x (⋃ˢ clubFamilyNextValues D α κ x) with hs | hs
    · exact (union_eq_iff_left.mpr hs).symm ▸ hSup
    · exact (union_eq_iff_right.mpr hs).symm ▸ hx
  have hUord : IsOrdinal (⋃ˢ insert x (clubFamilyNextValues D α κ x)) := hκ.isOrdinal.of_mem hU
  refine ⟨hκ.succ_mem hU, ?_, fun i hi ↦ ?_⟩
  · have : IsOrdinal x := hκ.isOrdinal.of_mem hx
    have hxm : x ∈ insert x (clubFamilyNextValues D α κ x) := mem_insert.mpr (Or.inl rfl)
    rcases IsOrdinal.subset_iff.mp (subset_sUnion_of_mem hxm) with he | hm
    · exact mem_succ_iff.mpr (Or.inl he)
    · exact mem_succ_iff.mpr (Or.inr hm)
  · have hm : nextClubPoint (D ‘ i) x ∈ insert x (clubFamilyNextValues D α κ x) :=
      mem_insert.mpr (Or.inr (mem_clubFamilyNextValues.mpr ⟨hNext i hi, i, hi, rfl⟩))
    have : IsOrdinal (nextClubPoint (D ‘ i) x) := hκ.isOrdinal.of_mem (hNext i hi)
    rcases IsOrdinal.subset_iff.mp (subset_sUnion_of_mem hm) with he | hm
    · exact mem_succ_iff.mpr (Or.inl he)
    · exact mem_succ_iff.mpr (Or.inr hm)

theorem club_indexed_intersection_above_of_cofinality {D α κ x : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) (hα : α ∈ cofinality κ)
    (hD : D ∈ (℘ κ) ^ α) (hClubs : ∀ i ∈ α, IsClubInOrdinal (D ‘ i) κ) (hx : x ∈ κ) :
    ∃ δ ∈ intersectionWithin κ (range D), x ∈ δ := by
  have hStep (y : V) (hy : y ∈ κ) := clubFamilyStep_spec_of_cofinality hκ
    hα hy fun i hi ↦ (hClubs i hi).2
  obtain ⟨f, hf, hf0, hfs⟩ := exists_bounded_omega_iteration (clubFamilyStep D α κ)
    (Language.DefinableFunction₄.comp (F := clubFamilyStep)
      (by definability) (by definability) (by definability) (by definability)) hx
    fun y hy ↦ (hStep y hy).1
  let δ := ⋃ˢ range f
  have hδκ : δ ∈ κ := hκ.sup_range_mem_of_cofinality hω hf
  have hδord := hκ.isOrdinal.of_mem hδκ
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hGrow (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ f ‘ (succ n) :=
    (hfs n hn).symm ▸ (hStep _ (hfn n hn)).2.1
  have hfδ (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ δ :=
    mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hf (ω_succ_closed hn), hGrow n hn⟩
  have hxδ : x ∈ δ := hf0 ▸ hfδ 0 zero_mem_ω
  have hδne : δ ≠ 0 := fun he ↦ by simp [he, zero_def] at hxδ
  have hIn (i : V) (hi : i ∈ α) : δ ∈ D ‘ i :=
    (hClubs i hi).1.2.2 δ hδκ ⟨hδord, hδne, subset_antisymm
      (fun z hz ↦ by
        obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
        exact hδord.transitive y (mem_inter_iff.mp hy).2 z hzy)
      (fun z hz ↦ by
        obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
        obtain ⟨n, hny⟩ := mem_range_iff.mp hy
        have hn := (mem_of_mem_functions hf hny).1
        rw [← value_eq_of_kpair_mem hf hny] at hzy
        have hc := (hClubs i hi).2.next_spec (hfn n hn)
        have hcNext : nextClubPoint (D ‘ i) (f ‘ n) ∈ f ‘ (succ n) :=
          (hfs n hn).symm ▸ (hStep _ (hfn n hn)).2.2 i hi
        have hcδ := hδord.transitive _ (hfδ (succ n) (ω_succ_closed hn)) _ hcNext
        exact mem_sUnion_iff.mpr ⟨nextClubPoint (D ‘ i) (f ‘ n), mem_inter_iff.mpr ⟨hc.1, hcδ⟩,
          (hκ.isOrdinal.of_mem ((hClubs i hi).1.2.1 _ hc.1)).transitive _ hc.2 z hzy⟩)⟩
  refine ⟨δ, mem_intersectionWithin.mpr ⟨hδκ, fun C hC ↦ ?_⟩, hxδ⟩
  obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
  exact value_eq_of_kpair_mem hD hiC ▸ hIn i (mem_of_mem_functions hD hiC).1

theorem club_indexed_intersection_of_cofinality {D α κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) (hα : α ∈ cofinality κ)
    (hD : D ∈ (℘ κ) ^ α) (hClubs : ∀ i ∈ α, IsClubInOrdinal (D ‘ i) κ) :
    IsClubInOrdinal (intersectionWithin κ (range D)) κ := by
  have hClosed := closedInOrdinal_intersectionWithin hκ.isOrdinal (H := range D) fun _ hC ↦ by
    obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
    exact value_eq_of_kpair_mem hD hiC ▸ (hClubs i (mem_of_mem_functions hD hiC).1).1
  exact ⟨hClosed, hκ.isOrdinal, hClosed.2.1, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨δ, hδ, hxδ⟩ := mem_sUnion_iff.mp hx
      exact hκ.isOrdinal.transitive δ (mem_intersectionWithin.mp hδ).1 x hxδ)
    (fun x hx ↦ by
      obtain ⟨δ, hδ, hxδ⟩ := club_indexed_intersection_above_of_cofinality hκ hω hα hD hClubs hx
      exact mem_sUnion_iff.mpr ⟨δ, hδ, hxδ⟩)⟩

theorem club_small_intersection_of_cofinality {H κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ)
    (hH : ∀ C ∈ H, IsClubInOrdinal C κ) (hSmall : H <# cofinality κ) :
    IsClubInOrdinal (intersectionWithin κ H) κ := by
  obtain ⟨α, hα, e, he⟩ := exists_small_ordinal_enumeration
    (cofinality_isOrdinal (hasCofinalFunction_of_isLimitOrdinal hκ)) hSmall
  have hef : e ∈ (℘ κ) ^ α := mem_function_of_mem_function_of_subset he.1
    fun C hC ↦ mem_power_iff.mpr (hH C hC).1.2.1
  have hClubs : ∀ i ∈ α, IsClubInOrdinal (e ‘ i) κ := fun _ hi ↦
    hH _ (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi))
  have hh := club_indexed_intersection_of_cofinality hκ hω hα hef hClubs
  rwa [he.2.2] at hh

theorem clubFilter_isFilter_of_cofinality {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) :
    IsFilterOn (clubFilter κ) κ := by
  have hωκ := cofinality_subset hκ _ hω
  refine ⟨fun _ hA ↦ (mem_clubFilter.mp hA).1, hκ.club_self.mem_clubFilter, fun he ↦ ?_,
    fun _ hA _ hB ↦ ?_, fun _ hA _ hAB hBκ ↦ ?_⟩
  · obtain ⟨_, C, hC, hCE⟩ := mem_clubFilter.mp he
    obtain ⟨y, hy, _⟩ := mem_sUnion_iff.mp (hC.2.2.2.symm ▸ hωκ)
    exact not_mem_empty (hCE y hy)
  · obtain ⟨hAκ, C, hC, hCA⟩ := mem_clubFilter.mp hA
    obtain ⟨_, D, hD, hDB⟩ := mem_clubFilter.mp hB
    exact mem_clubFilter.mpr ⟨fun x hx ↦ hAκ x (mem_inter_iff.mp hx).1,
      C ∩ D, hC.inter_of_cofinality hD hκ hω, fun x hx ↦
        mem_inter_iff.mpr ⟨hCA x (mem_inter_iff.mp hx).1, hDB x (mem_inter_iff.mp hx).2⟩⟩
  · obtain ⟨_, C, hC, hCA⟩ := mem_clubFilter.mp hA
    exact mem_clubFilter.mpr ⟨hBκ, C, hC, subset_trans hCA hAB⟩

theorem clubFilter_isCofinalityComplete (hAC : HasChoice V) {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) :
    IsCardinalCompleteFilterOn (clubFilter κ) κ (cofinality κ) := by
  refine ⟨clubFilter_isFilter_of_cofinality hκ hω, fun H hH hSmall ↦ ?_⟩
  obtain ⟨q, _, hChoose⟩ := hAC.exists_power_choiceFunction (℘ κ)
  have hChosen (A : V) (hA : A ∈ H) :
      IsClubInOrdinal (q ‘ (clubsWithin A κ)) κ ∧ (q ‘ (clubsWithin A κ)) ⊆ A := by
    obtain ⟨_, C, hC, hCA⟩ := mem_clubFilter.mp (hH A hA)
    exact mem_clubsWithin.mp (hChoose _
      (fun _ hD ↦ mem_power_iff.mpr (mem_clubsWithin.mp hD).1.1.2.1)
      ⟨C, mem_clubsWithin.mpr ⟨hC, hCA⟩⟩)
  have hDef : ℒₛₑₜ-function₁[V] (fun A ↦ q ‘ (clubsWithin A κ)) := by definability
  have hMap : ∀ A ∈ H, q ‘ (clubsWithin A κ) ∈ ℘ κ := fun A hA ↦
    mem_power_iff.mpr (hChosen A hA).1.1.2.1
  let g := graphOfDefinable H (℘ κ) (fun A ↦ q ‘ (clubsWithin A κ)) hDef
  have hg : g ∈ (℘ κ) ^ H := graphOfDefinable_mem_function hDef hMap
  have hgVal (A : V) (hA : A ∈ H) : g ‘ A = q ‘ (clubsWithin A κ) :=
    value_graphOfDefinable hDef hMap hA
  have hClubs : ∀ C ∈ range g, IsClubInOrdinal C κ := fun _ hC ↦ by
    obtain ⟨A, hAC'⟩ := mem_range_iff.mp hC
    have hA := (mem_of_mem_functions hg hAC').1
    exact ((value_eq_of_kpair_mem hg hAC').symm.trans (hgVal A hA)).symm ▸ (hChosen A hA).1
  have hle : range g ≤# H := hAC.range_cardLE hg
  have hClub := club_small_intersection_of_cofinality hκ hω hClubs
    ⟨hle.trans hSmall.1, fun hback ↦ hSmall.2 (hback.trans hle)⟩
  refine mem_clubFilter.mpr ⟨fun _ hx ↦ (mem_intersectionWithin.mp hx).1,
    intersectionWithin κ (range g), hClub, fun x hx ↦ ?_⟩
  obtain ⟨hxκ, hxAll⟩ := mem_intersectionWithin.mp hx
  refine mem_intersectionWithin.mpr ⟨hxκ, fun A hA ↦ ?_⟩
  have hxg := hxAll (g ‘ A) (value_mem_range hg hA)
  rw [hgVal A hA] at hxg
  exact (hChosen A hA).2 x hxg

theorem IsUnboundedInOrdinal.exists_limitPoint_above_of_cofinality {A κ x : V}
    (hA : IsUnboundedInOrdinal A κ) (hκ : IsLimitOrdinal κ)
    (hω : (ω : V) ∈ cofinality κ) (hx : x ∈ κ) : ∃ δ ∈ κ, x ∈ δ ∧ IsOrdinalLimitPoint A δ := by
  obtain ⟨f, hf, hf0, hfs⟩ := exists_clubAlternatingSequence hA hA hx
  let δ := ⋃ˢ range f
  have hδκ : δ ∈ κ := hκ.sup_range_mem_of_cofinality hω hf
  have hδord := hκ.isOrdinal.of_mem hδκ
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hstep (n : V) (hn : n ∈ (ω : V)) : f ‘ (succ n) ∈ A ∧ f ‘ n ∈ f ‘ (succ n) := by
    have h1 := hA.next_spec (hfn n hn)
    have h2 := hA.next_spec (hA.2.1 _ h1.1)
    rw [hfs n hn]
    exact ⟨h2.1, (hκ.isOrdinal.of_mem (hA.2.1 _ h2.1)).transitive _ h2.2 _ h1.2⟩
  have hfδ (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ δ :=
    mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hf (ω_succ_closed hn), (hstep n hn).2⟩
  have hxδ : x ∈ δ := hf0 ▸ hfδ 0 zero_mem_ω
  refine ⟨δ, hδκ, hxδ, hδord, fun he ↦ by simp [he, zero_def] at hxδ,
    subset_antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)⟩
  · obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
    exact hδord.transitive y (mem_inter_iff.mp hy).2 z hzy
  · obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
    obtain ⟨n, hny⟩ := mem_range_iff.mp hy
    have hn := (mem_of_mem_functions hf hny).1
    rw [← value_eq_of_kpair_mem hf hny] at hzy
    exact mem_sUnion_iff.mpr ⟨f ‘ (succ n),
      mem_inter_iff.mpr ⟨(hstep n hn).1, hfδ (succ n) (ω_succ_closed hn)⟩,
      (hκ.isOrdinal.of_mem (hfn (succ n) (ω_succ_closed hn))).transitive _ (hstep n hn).2 z hzy⟩

theorem IsUnboundedInOrdinal.limitPoints_club_of_cofinality {A κ : V}
    (hA : IsUnboundedInOrdinal A κ) (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) :
    IsClubInOrdinal (ordinalLimitPoints A κ) κ :=
  ⟨ordinalLimitPoints_closed hκ.isOrdinal, hκ.isOrdinal, sep_subset, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨δ, hδ, hxδ⟩ := mem_sUnion_iff.mp hx
      exact hκ.isOrdinal.transitive δ (mem_ordinalLimitPoints.mp hδ).1 x hxδ)
    (fun x hx ↦ by
      obtain ⟨δ, hδ, hxδ, hlim⟩ := hA.exists_limitPoint_above_of_cofinality hκ hω hx
      exact mem_sUnion_iff.mpr ⟨δ, mem_ordinalLimitPoints.mpr ⟨hδ, hlim⟩, hxδ⟩)⟩

theorem nonstationaryIdeal_isIdeal_of_cofinality {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) :
    IsIdealOn (nonstationaryIdeal κ) κ :=
  (clubFilter_isFilter_of_cofinality hκ hω).dual_isIdeal

theorem nonstationaryIdeal_isCofinalityComplete (hAC : HasChoice V) {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ) :
    IsCardinalCompleteIdealOn (nonstationaryIdeal κ) κ (cofinality κ) :=
  (clubFilter_isCofinalityComplete hAC hκ hω).dual_isCardinalComplete hAC

/-! ### Normal transport of clubs and stationary sets -/

/-- Preimage `{i ∈ μ | f(i) ∈ A}` of `A` along `f`. -/
noncomputable def ordinalPreimage (f μ A : V) : V :=
  sep μ (fun i ↦ f ‘ i ∈ A) (by definability)

@[simp] theorem mem_ordinalPreimage {f μ A i : V} :
    i ∈ ordinalPreimage f μ A ↔ i ∈ μ ∧ f ‘ i ∈ A := mem_sep_iff

instance ordinalPreimage.definable : ℒₛₑₜ-function₃[V] ordinalPreimage := by
  have hd : ℒₛₑₜ-relation₄[V] (fun P f μ A ↦
      ∀ i, i ∈ P ↔ i ∈ μ ∧ f ‘ i ∈ A) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = ordinalPreimage (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_ordinalPreimage]

theorem IsNormalOrdinalFunction.value_mem_iff {f μ α i j : V}
    (hf : IsNormalOrdinalFunction f μ α) (hi : i ∈ μ) (hj : j ∈ μ) :
    f ‘ i ∈ f ‘ j ↔ i ∈ j := by
  refine ⟨fun h ↦ ?_, hf.2.2.1.2 i hi j hj⟩
  have : IsOrdinal i := hf.1.of_mem hi
  have : IsOrdinal j := hf.1.of_mem hj
  rcases IsOrdinal.mem_trichotomy i j with hh | rfl | hh
  · exact hh
  · exact (mem_irrefl (f ‘ i) h).elim
  · have ho := hf.2.1.of_mem (range_subset_of_mem_function hf.2.2.1.1 _
      (value_mem_range hf.2.2.1.1 hi))
    exact (mem_irrefl (f ‘ i) (ho.transitive _ (hf.2.2.1.2 j hj i hi hh) _ h)).elim

theorem IsNormalOrdinalFunction.club_image {f μ α C : V}
    (hf : IsNormalOrdinalFunction f μ α) (hcof : IsCofinal (range f) α)
    (hC : IsClubInOrdinal C μ) : IsClubInOrdinal (f “ C) α := by
  have hFun := hf.2.2.1.1
  have hv (i : V) (hi : i ∈ μ) : f ‘ i ∈ α :=
    range_subset_of_mem_function hFun _ (value_mem_range hFun hi)
  have hSub : (f “ C) ⊆ α := image_subset_of_mem_function hFun
  have hClosed : IsClosedInOrdinal (f “ C) α := by
    refine ⟨hf.2.1, hSub, fun δ hδ hl ↦ ?_⟩
    have hδr := (hf.closed_range hcof).2.2 δ hδ
      (hl.mono fun _ hx ↦ by
        obtain ⟨i, _, hix⟩ := mem_image_iff.mp hx
        exact mem_range_iff.mpr ⟨i, hix⟩)
    obtain ⟨i, hiδ⟩ := mem_range_iff.mp hδr
    have hi := (mem_of_mem_functions hFun hiδ).1
    have he := value_eq_of_kpair_mem hFun hiδ
    have hbelow {y : V} (hy : y ∈ (f “ C) ∩ δ) : ∃ j ∈ C ∩ i, f ‘ j = y := by
      obtain ⟨j, hjC, hjy⟩ := mem_image_iff.mp (mem_inter_iff.mp hy).1
      have hj := hC.1.2.1 j hjC
      have hjv := value_eq_of_kpair_mem hFun hjy
      have hji : j ∈ i := (hf.value_mem_iff hj hi).mp
        (by rw [hjv, he]; exact (mem_inter_iff.mp hy).2)
      exact ⟨j, mem_inter_iff.mpr ⟨hjC, hji⟩, hjv⟩
    have hin : i ≠ 0 := fun hz ↦ by
      have hδe : δ ≠ ∅ := by simpa [zero_def] using hl.2.1
      obtain ⟨x, hx⟩ := ne_empty_iff_isNonempty.mp hδe
      obtain ⟨y, hy, _⟩ := mem_sUnion_iff.mp (hl.2.2.symm ▸ hx)
      obtain ⟨j, hj, _⟩ := hbelow hy
      have hj0 := (mem_inter_iff.mp hj).2
      simp [hz, zero_def] at hj0
    have hli : IsOrdinalLimitPoint C i :=
      ⟨hf.1.of_mem hi, hin, subset_antisymm
        (fun x hx ↦ by
          obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
          exact (hf.1.of_mem hi).transitive y (mem_inter_iff.mp hy).2 x hxy)
        (fun j hji ↦ by
          have hj := hf.1.transitive i hi j hji
          have hfjδ : f ‘ j ∈ δ := he ▸ hf.2.2.1.2 j hj i hi hji
          obtain ⟨y, hy, hfy⟩ := mem_sUnion_iff.mp (hl.2.2.symm ▸ hfjδ)
          obtain ⟨k, hk, hky⟩ := hbelow hy
          have hkμ := hC.1.2.1 k (mem_inter_iff.mp hk).1
          exact mem_sUnion_iff.mpr ⟨k, hk, (hf.value_mem_iff hj hkμ).mp (hky.symm ▸ hfy)⟩)⟩
    exact mem_image_iff.mpr ⟨i, hC.1.2.2 i hi hli, hiδ⟩
  exact ⟨hClosed, hf.2.1, hSub, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact hf.2.1.transitive y (hSub y hy) x hxy)
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp (hcof.2.symm ▸ hx)
      obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
      have hi := (mem_of_mem_functions hFun hiy).1
      obtain ⟨j, hjC, hij⟩ := mem_sUnion_iff.mp (hC.2.2.2.symm ▸ hi)
      have hj := hC.1.2.1 j hjC
      have hxfj := (hf.2.1.of_mem (hv j hj)).transitive _ (hf.2.2.1.2 i hi j hj hij) _
        ((value_eq_of_kpair_mem hFun hiy).symm ▸ hxy)
      exact mem_sUnion_iff.mpr ⟨f ‘ j, ordinal_function_value_mem_image hFun hj hjC, hxfj⟩)⟩

theorem IsNormalOrdinalFunction.closed_preimage {f μ α C : V}
    (hf : IsNormalOrdinalFunction f μ α) (hC : IsClosedInOrdinal C α) :
    IsClosedInOrdinal (ordinalPreimage f μ C) μ := by
  have hFun := hf.2.2.1.1
  have hv (i : V) (hi : i ∈ μ) : f ‘ i ∈ α :=
    range_subset_of_mem_function hFun _ (value_mem_range hFun hi)
  refine ⟨hf.1, sep_subset, fun δ hδ hl ↦ ?_⟩
  have hlf := hf.isLimitOrdinal_value hδ hl.isLimitOrdinal
  refine mem_ordinalPreimage.mpr ⟨hδ, hC.2.2 _ (hv δ hδ)
    ⟨hlf.isOrdinal, by simpa [zero_def] using hlf.ne_empty,
      subset_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩⟩
  · obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hlf.isOrdinal.transitive y (mem_inter_iff.mp hy).2 x hxy
  · rw [hf.2.2.2 δ hδ hl.isLimitOrdinal] at hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨j, hjδ, hjy⟩ := mem_image_iff.mp hy
    have hj := hf.1.transitive δ hδ j hjδ
    obtain ⟨k, hk, hjk⟩ := mem_sUnion_iff.mp (hl.2.2.symm ▸ hjδ)
    have hkδ := (mem_inter_iff.mp hk).2
    have hkP := mem_ordinalPreimage.mp (mem_inter_iff.mp hk).1
    have hxfk := (hf.2.1.of_mem (hv k hkP.1)).transitive _
      (hf.2.2.1.2 j hj k hkP.1 hjk) _ ((value_eq_of_kpair_mem hFun hjy).symm ▸ hxy)
    exact mem_sUnion_iff.mpr ⟨f ‘ k,
      mem_inter_iff.mpr ⟨hkP.2, hf.2.2.1.2 k hkP.1 δ hδ hkδ⟩, hxfk⟩

theorem IsNormalOrdinalFunction.club_preimage {f μ α C : V}
    (hf : IsNormalOrdinalFunction f μ α) (hcof : IsCofinal (range f) α)
    (hα : IsLimitOrdinal α) (hω : (ω : V) ∈ cofinality α)
    (hC : IsClubInOrdinal C α) : IsClubInOrdinal (ordinalPreimage f μ C) μ := by
  have hFun := hf.2.2.1.1
  have hI := hC.inter_of_cofinality ⟨hf.closed_range hcof, hf.2.1, hcof⟩ hα hω
  have hClosed := hf.closed_preimage hC.1
  exact ⟨hClosed, hf.1, hClosed.2.1, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact hf.1.transitive y (mem_ordinalPreimage.mp hy).1 x hxy)
    (fun i hi ↦ by
      have hfi := range_subset_of_mem_function hFun _ (value_mem_range hFun hi)
      obtain ⟨y, hy, hfy⟩ := mem_sUnion_iff.mp (hI.2.2.2.symm ▸ hfi)
      obtain ⟨j, hjy⟩ := mem_range_iff.mp (mem_inter_iff.mp hy).2
      have hj := (mem_of_mem_functions hFun hjy).1
      have he := value_eq_of_kpair_mem hFun hjy
      exact mem_sUnion_iff.mpr ⟨j, mem_ordinalPreimage.mpr ⟨hj, he.symm ▸ (mem_inter_iff.mp hy).1⟩,
        (hf.value_mem_iff hi hj).mp (he.symm ▸ hfy)⟩)⟩

theorem IsNormalOrdinalFunction.stationary_preimage {f μ α S : V}
    (hf : IsNormalOrdinalFunction f μ α) (hcof : IsCofinal (range f) α)
    (hS : IsStationaryInOrdinal S α) : IsStationaryInOrdinal (ordinalPreimage f μ S) μ :=
  ⟨hf.1, sep_subset, fun C hC ↦ by
    obtain ⟨y, hy⟩ := hS.2.2 _ (hf.club_image hcof hC)
    obtain ⟨i, hiC, hiy⟩ := mem_image_iff.mp (mem_inter_iff.mp hy).2
    exact ⟨i, mem_inter_iff.mpr ⟨mem_ordinalPreimage.mpr
      ⟨hC.1.2.1 i hiC, value_eq_of_kpair_mem hf.2.2.1.1 hiy ▸ (mem_inter_iff.mp hy).1⟩, hiC⟩⟩⟩

theorem IsNormalOrdinalFunction.stationary_image {f μ α S : V}
    (hf : IsNormalOrdinalFunction f μ α) (hcof : IsCofinal (range f) α)
    (hα : IsLimitOrdinal α) (hω : (ω : V) ∈ cofinality α)
    (hS : IsStationaryInOrdinal S μ) : IsStationaryInOrdinal (f “ S) α :=
  ⟨hf.2.1, image_subset_of_mem_function hf.2.2.1.1, fun C hC ↦ by
    obtain ⟨i, hi⟩ := hS.2.2 _ (hf.club_preimage hcof hα hω hC)
    obtain ⟨hiμ, hfi⟩ := mem_ordinalPreimage.mp (mem_inter_iff.mp hi).2
    exact ⟨f ‘ i, mem_inter_iff.mpr
      ⟨ordinal_function_value_mem_image hf.2.2.1.1 hiμ (mem_inter_iff.mp hi).1, hfi⟩⟩⟩

/-! ### The Mahlo operation and its Boolean quotient lift -/

/-- The Mahlo (trace) operation `Tr(A) = {β ∈ α | cf(β) > ω ∧ A ∩ β is stationary in β}`. -/
noncomputable def mahloOperation (A α : V) : V :=
  sep α (fun β ↦ IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β ∧
    IsStationaryInOrdinal (A ∩ β) β) (by definability)

@[simp] theorem mem_mahloOperation {A α β : V} : β ∈ mahloOperation A α ↔
    β ∈ α ∧ IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β ∧
      IsStationaryInOrdinal (A ∩ β) β := mem_sep_iff

instance mahloOperation.definable : ℒₛₑₜ-function₂[V] mahloOperation := by
  have hd : ℒₛₑₜ-relation₃[V] (fun M A α ↦ ∀ β, β ∈ M ↔ β ∈ α ∧
      IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β ∧
        IsStationaryInOrdinal (A ∩ β) β) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = mahloOperation (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_mahloOperation]

theorem mahloOperation_mono {A B α : V} (h : A ⊆ B) :
    mahloOperation A α ⊆ mahloOperation B α := fun _ hβ ↦ by
  obtain ⟨hb, hl, hω, hs⟩ := mem_mahloOperation.mp hβ
  exact mem_mahloOperation.mpr ⟨hb, hl, hω, hs.mono
    (fun x hx ↦ mem_inter_iff.mpr ⟨h x (mem_inter_iff.mp hx).1, (mem_inter_iff.mp hx).2⟩)
    fun _ hx ↦ (mem_inter_iff.mp hx).2⟩

@[simp] theorem mahloOperation_empty (α : V) : mahloOperation ∅ α = ∅ := mem_ext fun β ↦ by
  simp only [not_mem_empty, iff_false]; intro hβ
  obtain ⟨_, hl, _, hs⟩ := mem_mahloOperation.mp hβ
  obtain ⟨x, hx⟩ := hs.2.2 β hl.club_self
  exact not_mem_empty (mem_inter_iff.mp (mem_inter_iff.mp hx).1).1

theorem stationary_union_iff_of_cofinality {A B α : V}
    (hα : IsLimitOrdinal α) (hω : (ω : V) ∈ cofinality α)
    (hA : A ⊆ α) (hB : B ⊆ α) :
    IsStationaryInOrdinal (A ∪ B) α ↔ IsStationaryInOrdinal A α ∨ IsStationaryInOrdinal B α := by
  have hu : A ∪ B ⊆ α := fun x hx ↦ (mem_union_iff.mp hx).elim (hA x) (hB x)
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs.elim
    (fun h ↦ h.mono (fun _ hx ↦ mem_union_iff.mpr (Or.inl hx)) hu)
    (fun h ↦ h.mono (fun _ hx ↦ mem_union_iff.mpr (Or.inr hx)) hu)⟩
  by_contra hn
  have hI := nonstationaryIdeal_isIdeal_of_cofinality hα hω
  exact (nonstationary_iff_not_stationary hα.isOrdinal hu).mp
    (hI.union_mem A ((nonstationary_iff_not_stationary hα.isOrdinal hA).mpr fun h ↦ hn (Or.inl h))
      B ((nonstationary_iff_not_stationary hα.isOrdinal hB).mpr fun h ↦ hn (Or.inr h))) hs

theorem mahloOperation_union (A B α : V) :
    mahloOperation (A ∪ B) α = mahloOperation A α ∪ mahloOperation B α := mem_ext fun β ↦ by
  constructor
  · intro h
    obtain ⟨hb, hl, hω, hs⟩ := mem_mahloOperation.mp h
    have he : (A ∪ B) ∩ β = (A ∩ β) ∪ (B ∩ β) := by
      ext x; simp only [mem_inter_iff, mem_union_iff]; tauto
    rw [he] at hs
    have hOr := (stationary_union_iff_of_cofinality hl hω
      (fun _ hx ↦ (mem_inter_iff.mp hx).2) (fun _ hx ↦ (mem_inter_iff.mp hx).2)).mp hs
    exact mem_union_iff.mpr (hOr.elim
      (fun h ↦ Or.inl (mem_mahloOperation.mpr ⟨hb, hl, hω, h⟩))
      (fun h ↦ Or.inr (mem_mahloOperation.mpr ⟨hb, hl, hω, h⟩)))
  · intro h
    exact (mem_union_iff.mp h).elim
      (mahloOperation_mono (fun _ hx ↦ mem_union_iff.mpr (Or.inl hx)) β)
      (mahloOperation_mono (fun _ hx ↦ mem_union_iff.mpr (Or.inr hx)) β)

theorem mahloOperation_nonstationary {A α : V}
    (hα : IsLimitOrdinal α) (hω : (ω : V) ∈ cofinality α)
    (hA : A ∈ nonstationaryIdeal α) : mahloOperation A α ∈ nonstationaryIdeal α := by
  obtain ⟨_, C, hC, hd⟩ := mem_nonstationaryIdeal_iff.mp hA
  refine mem_nonstationaryIdeal_iff.mpr ⟨sep_subset, ordinalLimitPoints C α,
    hC.2.limitPoints_club_of_cofinality hα hω, mem_ext fun β ↦ ?_⟩
  simp only [not_mem_empty, iff_false]; intro h
  obtain ⟨hβC, hβM⟩ := mem_inter_iff.mp h
  obtain ⟨hβα, hp⟩ := mem_ordinalLimitPoints.mp hβC
  obtain ⟨x, hx⟩ := (mem_mahloOperation.mp hβM).2.2.2.2.2 _ (hC.1.club_initial_segment hβα hp)
  exact not_mem_empty (hd ▸ mem_inter_iff.mpr
    ⟨(mem_inter_iff.mp (mem_inter_iff.mp hx).2).1, (mem_inter_iff.mp (mem_inter_iff.mp hx).1).1⟩)

theorem mahloOperation_difference_subset (A B α : V) :
    mahloOperation A α \ mahloOperation B α ⊆ mahloOperation (A \ B) α := by
  have h : A ⊆ B ∪ (A \ B) := fun x hx ↦ by
    by_cases hb : x ∈ B
    · exact mem_union_iff.mpr (Or.inl hb)
    · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hx, hb⟩))
  intro β hβ
  obtain ⟨ha, hb⟩ := mem_sdiff_iff.mp hβ
  have hh := mahloOperation_mono (α := α) h β ha
  rw [mahloOperation_union] at hh
  exact (mem_union_iff.mp hh).resolve_left hb

theorem mahloOperation_compatible {A B α : V}
    (hα : IsLimitOrdinal α) (hω : (ω : V) ∈ cofinality α)
    (h : (A \ B) ∪ (B \ A) ∈ nonstationaryIdeal α) :
    (mahloOperation A α \ mahloOperation B α) ∪
      (mahloOperation B α \ mahloOperation A α) ∈ nonstationaryIdeal α := by
  have hI := nonstationaryIdeal_isIdeal_of_cofinality hα hω
  have hab := hI.downward _ h (A \ B) fun _ hx ↦ mem_union_iff.mpr (Or.inl hx)
  have hba := hI.downward _ h (B \ A) fun _ hx ↦ mem_union_iff.mpr (Or.inr hx)
  exact hI.union_mem _ (hI.downward _ (mahloOperation_nonstationary hα hω hab) _
      (mahloOperation_difference_subset A B α))
    _ (hI.downward _ (mahloOperation_nonstationary hα hω hba) _
      (mahloOperation_difference_subset B A α))

instance mahloOperation.definable_left (α : V) :
    ℒₛₑₜ-function₁[V] (fun A ↦ mahloOperation A α) := by definability

/-- Representative-free lift of the Mahlo operation to `℘(α)/NS_α`. -/
noncomputable def mahloQuotientOperation (α j m c X : V) : V :=
  quotientLift (booleanIdealRelation (nonstationaryIdeal α) (℘ α) j m c)
    (℘ α) (fun A ↦ mahloOperation A α) X

instance mahloQuotientOperation.definable (α j m c : V) :
    ℒₛₑₜ-function₁[V] (mahloQuotientOperation α j m c) := by
  unfold mahloQuotientOperation
  exact quotientLift.definable _ _ _

namespace IsPowerSetBooleanAlgebraOn

variable {α j m c : V} (h : IsPowerSetBooleanAlgebraOn α j m c)
include h

theorem symmDiff_eq {A B : V} (hA : A ∈ ℘ α) (hB : B ∈ ℘ α) :
    booleanSymmDiff j m c A B = (A \ B) ∪ (B \ A) := by
  unfold booleanSymmDiff
  rw [h.join_eq _ (h.algebra.difference_mem hA hB) _ (h.algebra.difference_mem hB hA),
    h.difference_eq hA hB, h.difference_eq hB hA]

theorem mahlo_relation_compatible (hα : IsLimitOrdinal α) (hω : (ω : V) ∈ cofinality α)
    {A B : V} (hA : A ∈ ℘ α) (hB : B ∈ ℘ α)
    (hab : ⟨A, B⟩ₖ ∈ booleanIdealRelation (nonstationaryIdeal α) (℘ α) j m c) :
    ⟨mahloOperation A α, mahloOperation B α⟩ₖ ∈
      booleanIdealRelation (nonstationaryIdeal α) (℘ α) j m c := by
  have hmA : mahloOperation A α ∈ ℘ α := mem_power_iff.mpr sep_subset
  have hmB : mahloOperation B α ∈ ℘ α := mem_power_iff.mpr sep_subset
  have hh := (mem_booleanIdealRelation.mp hab).2.2
  rw [h.symmDiff_eq hA hB] at hh
  refine mem_booleanIdealRelation.mpr ⟨hmA, hmB, ?_⟩
  rw [h.symmDiff_eq hmA hmB]
  exact mahloOperation_compatible hα hω hh

theorem mahloQuotientOperation_eq_class (hα : IsLimitOrdinal α)
    (hω : (ω : V) ∈ cofinality α) {A : V} (hA : A ∈ ℘ α) :
    let R := booleanIdealRelation (nonstationaryIdeal α) (℘ α) j m c
    mahloQuotientOperation α j m c (eqClass R (℘ α) A) =
      eqClass R (℘ α) (mahloOperation A α) := by
  have hR := h.algebra.idealRelation_isEquivalence
    (h.ideal (nonstationaryIdeal_isIdeal_of_cofinality hα hω))
  exact hR.quotientLift_eq_eqClass hR (fun _ _ ↦ mem_power_iff.mpr sep_subset)
    (fun _ ha _ hb ↦ h.mahlo_relation_compatible hα hω ha hb) hA

theorem mahloQuotientOperation_mem (hα : IsLimitOrdinal α)
    (hω : (ω : V) ∈ cofinality α) {X : V}
    (hX : X ∈ booleanQuotient (nonstationaryIdeal α) (℘ α) j m c) :
    mahloQuotientOperation α j m c X ∈ booleanQuotient (nonstationaryIdeal α) (℘ α) j m c := by
  obtain ⟨A, hA, rfl⟩ := exists_eqClass_of_mem_quotientSet hX
  rw [h.mahloQuotientOperation_eq_class hα hω hA]
  exact eqClass_mem_quotientSet (mem_power_iff.mpr sep_subset)

theorem exists_mahloQuotientFunction (hα : IsLimitOrdinal α) (hω : (ω : V) ∈ cofinality α) :
    let Q := booleanQuotient (nonstationaryIdeal α) (℘ α) j m c
    ∃ F ∈ Q ^ Q, ∀ X ∈ Q, F ‘ X = mahloQuotientOperation α j m c X := by
  let Q := booleanQuotient (nonstationaryIdeal α) (℘ α) j m c
  have hMap : ∀ X ∈ Q, mahloQuotientOperation α j m c X ∈ Q := fun _ hX ↦
    h.mahloQuotientOperation_mem hα hω hX
  exact ⟨graphOfDefinable Q Q (mahloQuotientOperation α j m c) inferInstance,
    graphOfDefinable_mem_function inferInstance hMap,
    fun _ hX ↦ value_graphOfDefinable inferInstance hMap hX⟩

end IsPowerSetBooleanAlgebraOn

/-! ### The stationary reflection order and its well-foundedness -/

/-- `A < B` in the stationary reflection order on `κ`: both sets are stationary and almost every
point of `B` is an uncountable-cofinality reflection point of `A`. -/
def StationaryReflects (A B κ : V) : Prop :=
  IsStationaryInOrdinal A κ ∧ IsStationaryInOrdinal B κ ∧
    B \ mahloOperation A κ ∈ nonstationaryIdeal κ

instance StationaryReflects.definable : ℒₛₑₜ-relation₃[V] StationaryReflects := by
  unfold StationaryReflects; definability

/-- Limit ordinals of uncountable cofinality strictly below `κ`. -/
noncomputable def uncountableCofinalityPoints (κ : V) : V :=
  sep κ (fun β ↦ IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β) (by definability)

@[simp] theorem mem_uncountableCofinalityPoints {β κ : V} :
    β ∈ uncountableCofinalityPoints κ ↔ β ∈ κ ∧ IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β :=
  mem_sep_iff

theorem mahloOperation_iterate_subset (A κ : V) :
    mahloOperation (mahloOperation A κ) κ ⊆ mahloOperation A κ := fun _ hβ ↦ by
  obtain ⟨hβκ, hl, hω, hs⟩ := mem_mahloOperation.mp hβ
  refine mem_mahloOperation.mpr ⟨hβκ, hl, hω, hl.isOrdinal,
    (fun _ hx ↦ (mem_inter_iff.mp hx).2), fun D hD ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hs.2.2 _ (hD.2.limitPoints_club_of_cofinality hl hω)
  obtain ⟨hγMβ, hγL⟩ := mem_inter_iff.mp hγ
  obtain ⟨hγM, hγβ⟩ := mem_inter_iff.mp hγMβ
  obtain ⟨x, hx⟩ := (mem_mahloOperation.mp hγM).2.2.2.2.2 _
    (hD.1.club_initial_segment hγβ (mem_ordinalLimitPoints.mp hγL).2)
  obtain ⟨hxAγ, hxDγ⟩ := mem_inter_iff.mp hx
  exact ⟨x, mem_inter_iff.mpr ⟨mem_inter_iff.mpr
    ⟨(mem_inter_iff.mp hxAγ).1, hl.isOrdinal.transitive γ hγβ x (mem_inter_iff.mp hxAγ).2⟩,
    (mem_inter_iff.mp hxDγ).1⟩⟩

theorem mahloOperation_almost_mono {A B κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ cofinality κ)
    (hAB : A \ B ∈ nonstationaryIdeal κ) :
    mahloOperation A κ \ mahloOperation B κ ∈ nonstationaryIdeal κ :=
  (nonstationaryIdeal_isIdeal_of_cofinality hκ hω).downward _
    (mahloOperation_nonstationary hκ hω hAB) _ (mahloOperation_difference_subset A B κ)

theorem StationaryReflects.club_witness {A B κ : V} (h : StationaryReflects A B κ) :
    ∃ C, IsClubInOrdinal C κ ∧ ∀ β ∈ B ∩ C,
      IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β ∧ IsStationaryInOrdinal (A ∩ β) β := by
  obtain ⟨_, C, hC, hd⟩ := mem_nonstationaryIdeal_iff.mp h.2.2
  refine ⟨C, hC, fun β hβ ↦ ?_⟩
  obtain ⟨hβB, hβC⟩ := mem_inter_iff.mp hβ
  have hβM : β ∈ mahloOperation A κ := by
    by_contra hn
    exact not_mem_empty (hd ▸ mem_inter_iff.mpr ⟨hβC, mem_sdiff_iff.mpr ⟨hβB, hn⟩⟩)
  exact (mem_mahloOperation.mp hβM).2

theorem stationaryReflects_of_club {A B C κ : V}
    (hA : IsStationaryInOrdinal A κ) (hB : IsStationaryInOrdinal B κ)
    (hC : IsClubInOrdinal C κ)
    (hLocal : ∀ β ∈ B ∩ C, IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β ∧
      IsStationaryInOrdinal (A ∩ β) β) : StationaryReflects A B κ :=
  ⟨hA, hB, mem_nonstationaryIdeal_iff.mpr
    ⟨fun x hx ↦ hB.2.1 x (mem_sdiff_iff.mp hx).1, C, hC, mem_ext fun β ↦ by
      simp only [not_mem_empty, iff_false]; intro hβ
      obtain ⟨hc, hb⟩ := mem_inter_iff.mp hβ
      obtain ⟨hb, hn⟩ := mem_sdiff_iff.mp hb
      exact hn (mem_mahloOperation.mpr ⟨hB.2.1 β hb, hLocal β (mem_inter_iff.mpr ⟨hb, hc⟩)⟩)⟩⟩

theorem StationaryReflects.target_concentrated {A B κ : V}
    (h : StationaryReflects A B κ) (hκ : IsCardinal κ) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) : B \ uncountableCofinalityPoints κ ∈ nonstationaryIdeal κ :=
  (nonstationaryIdeal_isIdeal hκ hr hω).downward _ h.2.2 _ fun _ hβ ↦ by
    obtain ⟨hb, hn⟩ := mem_sdiff_iff.mp hβ
    refine mem_sdiff_iff.mpr ⟨hb, fun hm ↦ ?_⟩
    obtain ⟨hβκ, hl, hcf, _⟩ := mem_mahloOperation.mp hm
    exact hn (mem_uncountableCofinalityPoints.mpr ⟨hβκ, hl, hcf⟩)

theorem stationaryReflects_mahlo {A κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hA : IsStationaryInOrdinal A κ) (hM : IsStationaryInOrdinal (mahloOperation A κ) κ) :
    StationaryReflects A (mahloOperation A κ) κ := by
  refine ⟨hA, hM, ?_⟩
  have he : mahloOperation A κ \ mahloOperation A κ = ∅ := by
    ext x; simp only [mem_sdiff_iff, not_mem_empty]; tauto
  rw [he]
  exact (nonstationaryIdeal_isIdeal hκ hr hω).empty_mem

theorem StationaryReflects.trans {A B C κ : V}
    (hAB : StationaryReflects A B κ) (hBC : StationaryReflects B C κ)
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    StationaryReflects A C κ := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  have hcf : (ω : V) ∈ cofinality κ := hr.symm ▸ hω
  have hI := nonstationaryIdeal_isIdeal hκ hr hω
  have hMA : mahloOperation B κ \ mahloOperation A κ ∈ nonstationaryIdeal κ :=
    hI.downward _ (mahloOperation_almost_mono hl hcf hAB.2.2) _ fun x hx ↦ by
      obtain ⟨hxB, hn⟩ := mem_sdiff_iff.mp hx
      exact mem_sdiff_iff.mpr ⟨hxB, fun hh ↦ hn (mahloOperation_iterate_subset A κ x hh)⟩
  refine ⟨hAB.1, hBC.2.1, hI.downward _ (hI.union_mem _ hBC.2.2 _ hMA) _ fun x hx ↦ ?_⟩
  obtain ⟨hxC, hn⟩ := mem_sdiff_iff.mp hx
  by_cases hb : x ∈ mahloOperation B κ
  · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hb, hn⟩))
  · exact mem_union_iff.mpr (Or.inl (mem_sdiff_iff.mpr ⟨hxC, hb⟩))

theorem IsStationaryInOrdinal.of_almost_subset {A B κ : V}
    (hA : IsStationaryInOrdinal A κ) (hB : B ⊆ κ)
    (hAB : A \ B ∈ nonstationaryIdeal κ)
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsStationaryInOrdinal B κ :=
  (hA.sdiff_nonstationary hAB hκ hr hω).mono (fun _ hx ↦ by
    obtain ⟨hxA, hn⟩ := mem_sdiff_iff.mp hx
    by_contra hxB
    exact hn (mem_sdiff_iff.mpr ⟨hxA, hxB⟩)) hB

theorem StationaryReflects.congr {A B A' B' κ : V}
    (h : StationaryReflects A B κ) (hκ : IsCardinal κ) (hr : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hA' : A' ⊆ κ) (hB' : B' ⊆ κ)
    (heA : (A \ A') ∪ (A' \ A) ∈ nonstationaryIdeal κ)
    (heB : (B \ B') ∪ (B' \ B) ∈ nonstationaryIdeal κ) :
    StationaryReflects A' B' κ := by
  have hI := nonstationaryIdeal_isIdeal hκ hr hω
  have ha := hI.downward _ heA (A \ A') fun _ hx ↦ mem_union_iff.mpr (Or.inl hx)
  have hb := hI.downward _ heB (B \ B') fun _ hx ↦ mem_union_iff.mpr (Or.inl hx)
  have hb' := hI.downward _ heB (B' \ B) fun _ hx ↦ mem_union_iff.mpr (Or.inr hx)
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  have hcf : (ω : V) ∈ cofinality κ := hr.symm ▸ hω
  have hm := mahloOperation_almost_mono hl hcf ha
  refine ⟨h.1.of_almost_subset hA' ha hκ hr hω, h.2.1.of_almost_subset hB' hb hκ hr hω,
    hI.downward _ (hI.union_mem _ hb' _ (hI.union_mem _ h.2.2 _ hm)) _ fun x hx ↦ ?_⟩
  obtain ⟨hxB', hn⟩ := mem_sdiff_iff.mp hx
  by_cases hxB : x ∈ B
  · by_cases hxM : x ∈ mahloOperation A κ
    · exact mem_union_iff.mpr (Or.inr (mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hxM, hn⟩))))
    · exact mem_union_iff.mpr (Or.inr (mem_union_iff.mpr (Or.inl (mem_sdiff_iff.mpr ⟨hxB, hxM⟩))))
  · exact mem_union_iff.mpr (Or.inl (mem_sdiff_iff.mpr ⟨hxB', hxB⟩))

theorem stationaryReflects_congr_iff {A B A' B' κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hA : A ⊆ κ) (hB : B ⊆ κ) (hA' : A' ⊆ κ) (hB' : B' ⊆ κ)
    (heA : (A \ A') ∪ (A' \ A) ∈ nonstationaryIdeal κ)
    (heB : (B \ B') ∪ (B' \ B) ∈ nonstationaryIdeal κ) :
    StationaryReflects A B κ ↔ StationaryReflects A' B' κ := by
  have hI := nonstationaryIdeal_isIdeal hκ hr hω
  have hs {X Y : V} (he : (X \ Y) ∪ (Y \ X) ∈ nonstationaryIdeal κ) :
      (Y \ X) ∪ (X \ Y) ∈ nonstationaryIdeal κ :=
    hI.union_mem _ (hI.downward _ he _ fun _ hx ↦ mem_union_iff.mpr (Or.inr hx))
      _ (hI.downward _ he _ fun _ hx ↦ mem_union_iff.mpr (Or.inl hx))
  exact ⟨fun h ↦ h.congr hκ hr hω hA' hB' heA heB,
    fun h ↦ h.congr hκ hr hω hA hB (hs heA) (hs heB)⟩

theorem no_stationaryReflects_descent_with_clubs {S D κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : S ∈ (℘ κ) ^ (ω : V)) (hD : D ∈ (℘ κ) ^ (ω : V))
    (hs : ∀ n ∈ (ω : V), IsStationaryInOrdinal (S ‘ n) κ)
    (hd : ∀ n ∈ (ω : V), IsClubInOrdinal (D ‘ n) κ)
    (href : ∀ n ∈ (ω : V), ∀ β ∈ (S ‘ n) ∩ (D ‘ n),
      IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β ∧
        IsStationaryInOrdinal ((S ‘ (succ n)) ∩ β) β) : False := by
  let C := intersectionWithin κ (range D)
  have hC : IsClubInOrdinal C κ := club_indexed_intersection hκ hr hω hω hD hd
  let H := (⋃ˢ range S) ∩ ordinalLimitPoints C κ
  have : IsNonempty H := by
    obtain ⟨β, hβ⟩ := (hs 0 zero_mem_ω).2.2 _ (hC.2.limitPoints_club hκ hr hω)
    exact ⟨β, mem_inter_iff.mpr ⟨mem_sUnion_iff.mpr
      ⟨S ‘ 0, value_mem_range hS zero_mem_ω, (mem_inter_iff.mp hβ).1⟩,
      (mem_inter_iff.mp hβ).2⟩⟩
  let β := ⋂ˢ H
  have hβH : β ∈ H := IsOrdinal.sInter_mem (X := H) fun _ hx ↦
    hκ.1.of_mem (mem_ordinalLimitPoints.mp (mem_inter_iff.mp hx).2).1
  obtain ⟨hβU, hβL⟩ := mem_inter_iff.mp hβH
  obtain ⟨hβκ, hβlim⟩ := mem_ordinalLimitPoints.mp hβL
  obtain ⟨A, hA, hβA⟩ := mem_sUnion_iff.mp hβU
  obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
  have hn := (mem_of_mem_functions hS hnA).1
  have hβS : β ∈ S ‘ n := (value_eq_of_kpair_mem hS hnA).symm ▸ hβA
  have hβC := hC.1.2.2 β hβκ hβlim
  have hβD := (mem_intersectionWithin.mp hβC).2 _ (value_mem_range hD hn)
  obtain ⟨hl, hcf, hstat⟩ := href n hn β (mem_inter_iff.mpr ⟨hβS, hβD⟩)
  obtain ⟨γ, hγ⟩ := hstat.2.2 _
    ((hC.1.club_initial_segment hβκ hβlim).2.limitPoints_club_of_cofinality hl hcf)
  obtain ⟨hγSβ, hγL⟩ := mem_inter_iff.mp hγ
  obtain ⟨hγS, hγβ⟩ := mem_inter_iff.mp hγSβ
  have hγH : γ ∈ H := mem_inter_iff.mpr ⟨mem_sUnion_iff.mpr
    ⟨S ‘ (succ n), value_mem_range hS (ω_succ_closed hn), hγS⟩,
    mem_ordinalLimitPoints.mpr ⟨hκ.1.transitive β hβκ γ hγβ,
      (mem_ordinalLimitPoints.mp hγL).2.mono fun _ hx ↦ (mem_inter_iff.mp hx).1⟩⟩
  exact mem_irrefl γ (sInter_subset_of_mem_of_nonempty hγH γ hγβ)

theorem no_stationaryReflects_descent (hAC : HasChoice V) {S κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : S ∈ (℘ κ) ^ (ω : V))
    (hdesc : ∀ n ∈ (ω : V), StationaryReflects (S ‘ (succ n)) (S ‘ n) κ) : False := by
  obtain ⟨D, hD, hd⟩ := hAC.select_definable_relation (ω : V) (℘ κ)
    (fun n C ↦ IsClubInOrdinal C κ ∧ ∀ β ∈ (S ‘ n) ∩ C,
      IsLimitOrdinal β ∧ (ω : V) ∈ cofinality β ∧
        IsStationaryInOrdinal ((S ‘ (succ n)) ∩ β) β) (by definability) fun n hn ↦ by
      obtain ⟨C, hC, href⟩ := (hdesc n hn).club_witness
      exact ⟨C, mem_power_iff.mpr hC.1.2.1, hC, href⟩
  exact no_stationaryReflects_descent_with_clubs hκ hr hω hS hD
    (fun n hn ↦ (hdesc n hn).2.1) (fun n hn ↦ (hd n hn).1) (fun n hn ↦ (hd n hn).2)

/-- The stationary reflection order on stationary subsets of a regular uncountable `κ` is a
well-founded class relation. -/
theorem stationaryReflects_isWellFoundedClassRelation (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsWellFoundedClassRelation (fun A ↦ IsStationaryInOrdinal A κ)
      (fun A B ↦ StationaryReflects A B κ) where
  setLike B _ :=
    ⟨sep (℘ κ) (fun A ↦ StationaryReflects A B κ) (by definability), fun _ ↦ by
      simp only [mem_sep_iff, relationExtension]
      exact ⟨fun h ↦ ⟨h.2.1, h.2⟩, fun h ↦ ⟨mem_power_iff.mpr h.1.2.1, h.2⟩⟩⟩
  minimal X hX hne := by
    by_contra hmin
    have hnext : ∀ A ∈ X, ∃ B ∈ X, StationaryReflects B A κ := fun A hA ↦ by
      by_contra hn
      exact hmin ⟨A, hA, fun B hB hBA ↦ hn ⟨B, hB, hBA⟩⟩
    obtain ⟨q, hq, hrel⟩ := hAC.select_definable_relation X X
      (fun A B ↦ StationaryReflects B A κ) (by definability) hnext
    obtain ⟨A, hA⟩ := hne
    obtain ⟨S, hS, _, hstep⟩ := exists_bounded_omega_iteration (fun A ↦ q ‘ A) (by definability)
      hA fun _ hB ↦ range_subset_of_mem_function hq _ (value_mem_range hq hB)
    have hSX (n : V) (hn : n ∈ (ω : V)) : S ‘ n ∈ X :=
      range_subset_of_mem_function hS _ (value_mem_range hS hn)
    have hSP : S ∈ (℘ κ) ^ (ω : V) := mem_function_of_mem_function_of_subset hS
      fun B hB ↦ mem_power_iff.mpr (hX B hB).2.1
    exact no_stationaryReflects_descent hAC hκ hr hω hSP fun n hn ↦
      (hstep n hn).symm ▸ hrel _ (hSX n hn)

end FFL.FirstOrder.SetTheory
