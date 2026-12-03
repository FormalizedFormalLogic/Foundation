module

public import Foundation.FirstOrder.SetTheory.Club.Basic
public import Foundation.FirstOrder.SetTheory.Cardinal.Hypotheses

/-!
# Normal Functions, Normal Filters, Cardinal Clubs, and Mahlo Cardinals

This file develops the theory of limit points of subsets of ordinals, normal ordinal functions
and their club ranges, normal filters and ideals (including minimality of the club filter among
normal filters containing final segments), clubs of cardinals, limit cardinals, and strong limit
cardinals, and weakly and strongly Mahlo cardinals.

## References

- [Jec03, Chapter 8]
- [Sch14, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-! ### Limit points, normal functions, and normal filters over `Z` -/

section NormalZ

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Limit points of `A` below `α`. -/
noncomputable def ordinalLimitPoints (A α : V) : V :=
  sep α (fun δ ↦ IsOrdinalLimitPoint A δ) (by definability)

@[simp] theorem mem_ordinalLimitPoints {A α δ : V} :
    δ ∈ ordinalLimitPoints A α ↔ δ ∈ α ∧ IsOrdinalLimitPoint A δ := mem_sep_iff

instance ordinalLimitPoints.definable : ℒₛₑₜ-function₂[V] ordinalLimitPoints := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H A α ↦
      ∀ δ, δ ∈ H ↔ δ ∈ α ∧ IsOrdinalLimitPoint A δ) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = ordinalLimitPoints (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_ordinalLimitPoints]

theorem IsOrdinalLimitPoint.isLimitOrdinal {A δ : V} (h : IsOrdinalLimitPoint A δ) :
    IsLimitOrdinal δ := by
  refine ⟨h.1, by simpa [zero_def] using h.2.1, fun β hβ ↦ ?_⟩
  obtain ⟨y, hy, hβy⟩ := mem_sUnion_iff.mp (h.2.2.symm ▸ hβ)
  have hyδ := (mem_inter_iff.mp hy).2
  have : IsOrdinal β := h.1.of_mem hβ
  have : IsOrdinal y := h.1.of_mem hyδ
  rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hβy) with he | hm
  · exact he.symm ▸ hyδ
  · exact h.1.transitive y hyδ _ hm

/-- A limit point of limit points is a limit point of the original set. -/
theorem IsOrdinalLimitPoint.of_limitPoints {A α δ : V}
    (h : IsOrdinalLimitPoint (ordinalLimitPoints A α) δ) : IsOrdinalLimitPoint A δ := by
  refine ⟨h.1, h.2.1, subset_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact h.1.transitive y (mem_inter_iff.mp hy).2 x hxy
  · obtain ⟨γ, hγ, hxγ⟩ := mem_sUnion_iff.mp (h.2.2.symm ▸ hx)
    have hγlim := (mem_ordinalLimitPoints.mp (mem_inter_iff.mp hγ).1).2
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp (hγlim.2.2.symm ▸ hxγ)
    exact mem_sUnion_iff.mpr ⟨y, mem_inter_iff.mpr ⟨(mem_inter_iff.mp hy).1,
      h.1.transitive γ (mem_inter_iff.mp hγ).2 y (mem_inter_iff.mp hy).2⟩, hxy⟩

theorem ordinalLimitPoints_closed {A α : V} (hα : IsOrdinal α) :
    IsClosedInOrdinal (ordinalLimitPoints A α) α :=
  ⟨hα, sep_subset, fun _ hδ hlim ↦ mem_ordinalLimitPoints.mpr ⟨hδ, hlim.of_limitPoints⟩⟩

/-- Limit ordinals strictly below `α`. -/
noncomputable def limitOrdinalsBelow (α : V) : V := sep α IsLimitOrdinal (by definability)

@[simp] theorem mem_limitOrdinalsBelow {α δ : V} :
    δ ∈ limitOrdinalsBelow α ↔ δ ∈ α ∧ IsLimitOrdinal δ := mem_sep_iff

instance limitOrdinalsBelow.definable : ℒₛₑₜ-function₁[V] limitOrdinalsBelow := by
  have hd : ℒₛₑₜ-relation[V] (fun H α ↦ ∀ δ, δ ∈ H ↔ δ ∈ α ∧ IsLimitOrdinal δ) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = limitOrdinalsBelow (v 1) ↔ _
  simp only [mem_ext_iff, mem_limitOrdinalsBelow]

theorem limitOrdinalsBelow_closed {α : V} (hα : IsOrdinal α) :
    IsClosedInOrdinal (limitOrdinalsBelow α) α :=
  ⟨hα, sep_subset, fun _ hδ hlim ↦ mem_limitOrdinalsBelow.mpr ⟨hδ, hlim.isLimitOrdinal⟩⟩

theorem ordinal_not_mem_succ_iff {a b : V} (ha : IsOrdinal a) (hb : IsOrdinal b) :
    a ∉ succ b ↔ b ∈ a := by
  have : IsOrdinal a := ha
  have : IsOrdinal b := hb
  refine ⟨fun hn ↦ ?_, fun hba hm ↦ ?_⟩
  · rcases IsOrdinal.mem_trichotomy b a with hm | he | hm
    · exact hm
    · exact (hn (mem_succ_iff.mpr (Or.inl he.symm))).elim
    · exact (hn (mem_succ_iff.mpr (Or.inr hm))).elim
  · rcases mem_succ_iff.mp hm with he | hm
    · exact mem_irrefl b (he ▸ hba)
    · exact mem_irrefl a (ha.transitive b hba a hm)

/-- Closure points `{α ∈ κ | ∀ i ∈ α, f(i) ∈ α}` of an ordinal function `f`. -/
noncomputable def ordinalFunctionClosurePoints (f κ : V) : V :=
  sep κ (fun α ↦ ∀ i ∈ α, f ‘ i ∈ α) (by definability)

@[simp] theorem mem_ordinalFunctionClosurePoints {f κ α : V} :
    α ∈ ordinalFunctionClosurePoints f κ ↔ α ∈ κ ∧ ∀ i ∈ α, f ‘ i ∈ α := mem_sep_iff

instance ordinalFunctionClosurePoints.definable :
    ℒₛₑₜ-function₂[V] ordinalFunctionClosurePoints := by
  have hd : ℒₛₑₜ-relation₃[V] (fun C f κ ↦
      ∀ α, α ∈ C ↔ α ∈ κ ∧ ∀ i ∈ α, f ‘ i ∈ α) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = ordinalFunctionClosurePoints (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_ordinalFunctionClosurePoints]

theorem ordinalFunctionClosurePoints_closed {f κ : V} (hκ : IsOrdinal κ) :
    IsClosedInOrdinal (ordinalFunctionClosurePoints f κ) κ := by
  refine ⟨hκ, fun _ hx ↦ (mem_ordinalFunctionClosurePoints.mp hx).1, fun α hα hlim ↦ ?_⟩
  refine mem_ordinalFunctionClosurePoints.mpr ⟨hα, fun i hi ↦ ?_⟩
  obtain ⟨β, hβ, hiβ⟩ := mem_sUnion_iff.mp (hlim.2.2.symm ▸ hi)
  obtain ⟨hβC, hβα⟩ := mem_inter_iff.mp hβ
  exact hlim.1.transitive β hβα _ ((mem_ordinalFunctionClosurePoints.mp hβC).2 i hiβ)

/-- Strict increase and continuity at nonzero limit indices, with internal ordinal domains. -/
def IsNormalOrdinalFunction (f α β : V) : Prop :=
  IsOrdinal α ∧ IsOrdinal β ∧ IsStrictIncreasingFunction f α β ∧
    ∀ δ ∈ α, IsLimitOrdinal δ → f ‘ δ = ⋃ˢ (f “ δ)

/-- A normal self-map of a cardinal; the range need only be a subset of the cardinal. -/
def IsNormalOnCardinal (f κ : V) : Prop := IsCardinal κ ∧ IsNormalOrdinalFunction f κ κ

instance IsNormalOrdinalFunction.definable : ℒₛₑₜ-relation₃[V] IsNormalOrdinalFunction := by
  unfold IsNormalOrdinalFunction; definability

instance IsNormalOnCardinal.definable : ℒₛₑₜ-relation[V] IsNormalOnCardinal := by
  unfold IsNormalOnCardinal; definability

theorem ordinal_function_value_mem_image {f α β S i : V} (hf : f ∈ β ^ α)
    (hi : i ∈ α) (hiS : i ∈ S) : f ‘ i ∈ f “ S := by
  obtain ⟨y, hy⟩ := (exists_unique_of_mem_function hf i hi).exists
  exact (value_eq_of_kpair_mem hf hy).symm ▸ mem_image_iff.mpr ⟨i, hiS, hy⟩

/-- An inherited order enumeration of a closed set is continuous at limit indices. -/
theorem IsOrderIso.normal_of_closed {f α C κ : V} (hα : IsOrdinal α)
    (hf : IsOrderIso (memRelOn α) α (memRelOn C) C f)
    (hC : IsClosedInOrdinal C κ) : IsNormalOrdinalFunction f α κ := by
  have hFun := mem_function_of_mem_function_of_subset hf.1 hC.2.1
  have hStrict : IsStrictIncreasingFunction f α κ := ⟨hFun, fun i hi j hj hij ↦
    (kpair_mem_memRelOn_iff.mp ((hf.2.2.2 i hi j hj).mp
      (kpair_mem_memRelOn_iff.mpr ⟨hi, hj, hij⟩))).2.2⟩
  have hval (i : V) (hi : i ∈ α) : f ‘ i ∈ κ :=
    range_subset_of_mem_function hFun _ (value_mem_range hFun hi)
  refine ⟨hα, hC.1, hStrict, fun δ hδ hlim ↦ ?_⟩
  let s := ⋃ˢ (f “ δ)
  have hImage : (f “ δ) ⊆ C := image_subset_of_mem_function hf.1
  have hsOrd : IsOrdinal s := IsOrdinal.sUnion fun y hy ↦ hC.1.of_mem (hC.2.1 y (hImage y hy))
  have hsSub : s ⊆ f ‘ δ := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hiδ, hiy⟩ := mem_image_iff.mp hy
    have hi := hα.transitive δ hδ i hiδ
    exact (hC.1.of_mem (hval δ hδ)).transitive _
      (value_eq_of_kpair_mem hf.1 hiy ▸ hStrict.2 i hi δ hδ hiδ) x hxy
  have hsκ : s ∈ κ := by
    have : IsOrdinal s := hsOrd
    have : IsOrdinal (f ‘ δ) := hC.1.of_mem (hval δ hδ)
    rcases IsOrdinal.subset_iff.mp hsSub with he | hm
    · exact he.symm ▸ hval δ hδ
    · exact hC.1.transitive _ (hval δ hδ) s hm
  have hImageNe : IsNonempty (f “ δ) := by
    obtain ⟨i, hiδ⟩ := ne_empty_iff_isNonempty.mp hlim.ne_empty
    exact ⟨f ‘ i, ordinal_function_value_mem_image hf.1 (hα.transitive δ hδ i hiδ) hiδ⟩
  have hsRange : s ∈ range f := hf.2.2.1.symm ▸ hC.sup_mem hImage hImageNe hsκ
  obtain ⟨i, his⟩ := mem_range_iff.mp hsRange
  have hi := (mem_of_mem_functions hf.1 his).1
  have he := value_eq_of_kpair_mem hf.1 his
  have : IsOrdinal i := hα.of_mem hi
  have : IsOrdinal δ := hlim.isOrdinal
  rcases IsOrdinal.mem_trichotomy i δ with hid | rfl | hdi
  · have hsiδ := hlim.succ_mem hid
    have hsi := hα.transitive δ hδ _ hsiδ
    have hfiS : f ‘ i ∈ s := mem_sUnion_iff.mpr
      ⟨f ‘ (succ i), ordinal_function_value_mem_image hf.1 hsi hsiδ,
        hStrict.2 i hi (succ i) hsi (mem_succ_self i)⟩
    exact (mem_irrefl s (he ▸ hfiS)).elim
  · exact he
  · exact (mem_irrefl (f ‘ δ) (hsSub _ (he ▸ hStrict.2 δ hδ i hi hdi))).elim

/-- Normality of a filter on an ordinal `α`: closure under diagonal intersections. -/
def IsNormalFilterOn (F α : V) : Prop :=
  IsOrdinal α ∧ IsFilterOn F α ∧ ∀ D ∈ F ^ α, diagonalIntersection D α ∈ F

/-- The dual notion: an ideal on an ordinal `α` closed under diagonal unions. -/
def IsNormalIdealOn (I α : V) : Prop :=
  IsOrdinal α ∧ IsIdealOn I α ∧ ∀ D ∈ I ^ α, diagonalUnion D α ∈ I

/-- A filter contains every final segment `α \ succ i` for `i ∈ α`. -/
def ContainsFinalSegments (F α : V) : Prop := ∀ i ∈ α, α \ succ i ∈ F

instance IsNormalFilterOn.definable : ℒₛₑₜ-relation[V] IsNormalFilterOn := by
  unfold IsNormalFilterOn; definability

instance IsNormalIdealOn.definable : ℒₛₑₜ-relation[V] IsNormalIdealOn := by
  unfold IsNormalIdealOn; definability

instance ContainsFinalSegments.definable : ℒₛₑₜ-relation[V] ContainsFinalSegments := by
  unfold ContainsFinalSegments; definability

theorem IsFilterOn.sdiff_mem_iff {F α A B : V} (hF : IsFilterOn F α)
    (hA : A ⊆ α) (hB : α \ B ∈ F) : A \ B ∈ F ↔ A ∈ F :=
  ⟨fun h ↦ hF.upward _ h _ (fun _ hx ↦ (mem_sdiff_iff.mp hx).1) hA, fun h ↦ by
    have he : A \ B = A ∩ (α \ B) := mem_ext fun x ↦ by
      simp only [mem_sdiff_iff, mem_inter_iff]
      exact ⟨fun hx ↦ ⟨hx.1, hA x hx.1, hx.2⟩, fun hx ↦ ⟨hx.1, hx.2.2⟩⟩
    exact he.symm ▸ hF.inter_mem _ h _ hB⟩

theorem IsIdealOn.union_mem_iff_of_mem {I α A B : V} (hI : IsIdealOn I α)
    (hB : B ∈ I) : A ∪ B ∈ I ↔ A ∈ I :=
  ⟨fun h ↦ hI.downward _ h _ fun _ hx ↦ mem_union_iff.mpr (Or.inl hx),
   fun h ↦ hI.union_mem _ h _ hB⟩

theorem IsClosedInOrdinal.club_of_contains_club {A C κ : V}
    (hA : IsClosedInOrdinal A κ) (hC : IsClubInOrdinal C κ) (hCA : C ⊆ A) :
    IsClubInOrdinal A κ :=
  ⟨hA, hA.1, hA.2.1, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact hA.1.transitive y (hA.2.1 y hy) x hxy)
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp (hC.2.2.2.symm ▸ hx)
      exact mem_sUnion_iff.mpr ⟨y, hCA y hy, hxy⟩)⟩

theorem diagonalIntersection_successor_tails {D κ : V} (hκ : IsOrdinal κ)
    (hD : ∀ i ∈ κ, D ‘ i = κ \ succ (succ i)) :
    diagonalIntersection D κ \ succ (0 : V) = limitOrdinalsBelow κ := mem_ext fun δ ↦ by
  constructor
  · intro hδ
    obtain ⟨hδ, hn⟩ := mem_sdiff_iff.mp hδ
    obtain ⟨hδκ, hall⟩ := mem_diagonalIntersection.mp hδ
    have hδord := hκ.of_mem hδκ
    refine mem_limitOrdinalsBelow.mpr ⟨hδκ, hδord, fun he ↦ hn ?_, fun i hi ↦ ?_⟩
    · have he0 : δ = 0 := by simpa [zero_def] using he
      exact he0.symm ▸ mem_succ_self (0 : V)
    · have hh := hall i hi
      rw [hD i (hκ.transitive δ hδκ i hi)] at hh
      have : IsOrdinal i := hδord.of_mem hi
      exact (ordinal_not_mem_succ_iff hδord IsOrdinal.succ).mp (mem_sdiff_iff.mp hh).2
  · intro hδ
    obtain ⟨hδκ, hl⟩ := mem_limitOrdinalsBelow.mp hδ
    refine mem_sdiff_iff.mpr ⟨mem_diagonalIntersection.mpr ⟨hδκ, fun i hi ↦ ?_⟩, fun hm ↦ ?_⟩
    · rw [hD i (hκ.transitive δ hδκ i hi)]
      exact mem_sdiff_iff.mpr ⟨hδκ,
        (ordinal_not_mem_succ_iff hl.isOrdinal (hl.isOrdinal.of_mem (hl.succ_mem hi))).mpr
          (hl.succ_mem hi)⟩
    · rcases mem_succ_iff.mp hm with he | hm
      · exact hl.ne_empty (by simpa [zero_def] using he)
      · simp [zero_def] at hm

end NormalZ

/-! ### Normal functions, normal filters, cardinal clubs, and Mahlo cardinals over `ZF` -/

section NormalZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem IsUnboundedInOrdinal.exists_limitPoint_above {A κ x : V}
    (hA : IsUnboundedInOrdinal A κ) (hκ : IsCardinal κ) (hreg : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hx : x ∈ κ) : ∃ δ ∈ κ, x ∈ δ ∧ IsOrdinalLimitPoint A δ := by
  obtain ⟨f, hf, hf0, hfs⟩ := exists_clubAlternatingSequence hA hA hx
  let δ := ⋃ˢ range f
  have hδκ : δ ∈ κ := hreg.sup_range_mem hκ (hκ.1.transitive _ hω) hω hf
  have hδord := hκ.1.of_mem hδκ
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hstep (n : V) (hn : n ∈ (ω : V)) : f ‘ (succ n) ∈ A ∧ f ‘ n ∈ f ‘ (succ n) := by
    have h1 := hA.next_spec (hfn n hn)
    have h2 := hA.next_spec (hA.2.1 _ h1.1)
    rw [hfs n hn]
    exact ⟨h2.1, (hκ.1.of_mem (hA.2.1 _ h2.1)).transitive _ h2.2 _ h1.2⟩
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
      (hκ.1.of_mem (hfn (succ n) (ω_succ_closed hn))).transitive _ (hstep n hn).2 z hzy⟩

theorem IsUnboundedInOrdinal.limitPoints_club {A κ : V} (hA : IsUnboundedInOrdinal A κ)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsClubInOrdinal (ordinalLimitPoints A κ) κ :=
  ⟨ordinalLimitPoints_closed hκ.1, hκ.1, sep_subset, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨δ, hδ, hxδ⟩ := mem_sUnion_iff.mp hx
      exact hκ.1.transitive δ (mem_ordinalLimitPoints.mp hδ).1 x hxδ)
    (fun x hx ↦ by
      obtain ⟨δ, hδ, hxδ, hlim⟩ := hA.exists_limitPoint_above hκ hreg hω hx
      exact mem_sUnion_iff.mpr ⟨δ, mem_ordinalLimitPoints.mpr ⟨hδ, hlim⟩, hxδ⟩)⟩

theorem limitOrdinalsBelow_club_of_regular {κ : V} (hκ : IsCardinal κ)
    (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) : IsClubInOrdinal (limitOrdinalsBelow κ) κ := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  refine ⟨limitOrdinalsBelow_closed hκ.1, hκ.1, sep_subset,
    subset_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · obtain ⟨δ, hδ, hxδ⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive δ (mem_limitOrdinalsBelow.mp hδ).1 x hxδ
  · obtain ⟨δ, hδ, hxδ, hp⟩ := hlim.club_self.2.exists_limitPoint_above hκ hreg hω hx
    exact mem_sUnion_iff.mpr ⟨δ, mem_limitOrdinalsBelow.mpr ⟨hδ, hp.isLimitOrdinal⟩, hxδ⟩

/-- Adding `ω` stays below an uncountable initial ordinal, even if it is singular. -/
theorem ordinalAdd_omega_mem_cardinal {κ x : V} (hκ : IsCardinal κ)
    (hω : (ω : V) ∈ κ) (hx : x ∈ κ) : ordAdd x (ω : V) ∈ κ := by
  have hxord : IsOrdinal x := hκ.1.of_mem hx
  let δ := ordAdd x (ω : V)
  have hδord : IsOrdinal δ := ordAdd_isOrdinal x (ω : V)
  obtain ⟨f, hf⟩ := ordAdd_isOrderIso_orderSum (α := x) (β := (ω : V))
  have hδEQ : δ ≋ orderSumCarrier x (ω : V) := (CardEQ.of_bijective hf.bijective).symm
  have hcx := card_isCardinal_of_isOrdinal hxord
  have : IsOrdinal (card x) := hcx.1
  have hcxEQ := card_cardEQ_of_isOrdinal hxord
  have hAdd := cardAdd_spec_of_isOrdinal (α := card x) (β := (ω : V))
  have hCard : card δ = cardAdd (card x) (ω : V) :=
    ((card_eq_iff (exists_isCardinal_cardEQ_of_isOrdinal hδord)).mpr ⟨hAdd.1,
      hAdd.2.trans ((hcxEQ.orderSumCarrier (CardEQ.refl (ω : V))).trans hδEQ.symm)⟩).symm
  have hcxκ := card_mem_of_mem_of_isCardinal hκ hxord hx
  have hCardκ : card δ ∈ κ := by
    rw [hCard]
    rcases IsOrdinal.subset_or_supset (card x) (ω : V) with hcω | hωc
    · rw [cardAdd_comm, cardAdd_eq_self_of_isCardinal_of_ω_subset isCardinal_ω
        (subset_refl (ω : V)) hcx.1 hcω]
      exact hω
    · rw [cardAdd_eq_self_of_isCardinal_of_ω_subset hcx hωc isCardinal_ω.1 hωc]
      exact hcxκ
  have : IsOrdinal κ := hκ.1
  rcases IsOrdinal.mem_trichotomy δ κ with hm | he | hm
  · exact hm
  · rw [he, card_eq_self_of_isCardinal hκ] at hCardκ
    exact (mem_irrefl κ hCardκ).elim
  · have hle : κ ≤# card δ :=
      (cardLE_of_subset (hδord.transitive κ hm)).trans (card_cardEQ_of_isOrdinal hδord).ge
    exact (mem_irrefl (card δ)
      (hκ.subset_of_cardLE_of_isCardinal (card_isCardinal_of_isOrdinal hδord) hle _ hCardκ)).elim

theorem ordinalAdd_omega_isLimit {x : V} (hx : IsOrdinal x) :
    IsLimitOrdinal (ordAdd x (ω : V)) := by
  have : IsOrdinal x := hx
  exact ordAdd_isLimitOrdinal x (isLimitOrdinal_of_isCardinal_of_ω_subset isCardinal_ω
    (subset_refl (ω : V)))

/-- Limit ordinals form a club below every uncountable cardinal, without regularity or AC. -/
theorem limitOrdinalsBelow_club {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) :
    IsClubInOrdinal (limitOrdinalsBelow κ) κ :=
  ⟨limitOrdinalsBelow_closed hκ.1, hκ.1, sep_subset, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨δ, hδ, hxδ⟩ := mem_sUnion_iff.mp hx
      exact hκ.1.transitive δ (mem_limitOrdinalsBelow.mp hδ).1 x hxδ)
    (fun x hx ↦ by
      have hxord : IsOrdinal x := hκ.1.of_mem hx
      have hxδ : x ∈ ordAdd x (ω : V) := by
        simpa using ordAdd_strictMono_right x (β := (0 : V)) (γ := (ω : V)) zero_mem_ω
      exact mem_sUnion_iff.mpr ⟨ordAdd x (ω : V),
        mem_limitOrdinalsBelow.mpr
          ⟨ordinalAdd_omega_mem_cardinal hκ hω hx, ordinalAdd_omega_isLimit hxord⟩, hxδ⟩)⟩

theorem IsStationaryInOrdinal.mono {S T κ : V} (hS : IsStationaryInOrdinal S κ)
    (hST : S ⊆ T) (hT : T ⊆ κ) : IsStationaryInOrdinal T κ :=
  ⟨hS.1, hT, fun C hC ↦ by
    obtain ⟨x, hx⟩ := hS.2.2 C hC
    exact ⟨x, mem_inter_iff.mpr ⟨hST x (mem_inter_iff.mp hx).1, (mem_inter_iff.mp hx).2⟩⟩⟩

theorem IsStationaryInOrdinal.inter_club {S C κ : V} (hS : IsStationaryInOrdinal S κ)
    (hC : IsClubInOrdinal C κ) (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsStationaryInOrdinal (S ∩ C) κ :=
  ⟨hκ.1, fun x hx ↦ hS.2.1 x (mem_inter_iff.mp hx).1, fun D hD ↦ by
    obtain ⟨x, hx⟩ := hS.2.2 (C ∩ D) (hC.inter hD hκ hreg hω)
    obtain ⟨hxs, hxcd⟩ := mem_inter_iff.mp hx
    obtain ⟨hxc, hxd⟩ := mem_inter_iff.mp hxcd
    exact ⟨x, mem_inter_iff.mpr ⟨mem_inter_iff.mpr ⟨hxs, hxc⟩, hxd⟩⟩⟩

theorem IsStationaryInOrdinal.sdiff_nonstationary {S A κ : V} (hS : IsStationaryInOrdinal S κ)
    (hA : A ∈ nonstationaryIdeal κ) (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsStationaryInOrdinal (S \ A) κ := by
  obtain ⟨_, C, hC, hd⟩ := mem_nonstationaryIdeal_iff.mp hA
  refine (hS.inter_club hC hκ hreg hω).mono (fun x hx ↦ ?_)
    fun x hx ↦ hS.2.1 x (mem_sdiff_iff.mp hx).1
  obtain ⟨hxs, hxc⟩ := mem_inter_iff.mp hx
  exact mem_sdiff_iff.mpr ⟨hxs, fun hxa ↦ not_mem_empty (hd ▸ mem_inter_iff.mpr ⟨hxc, hxa⟩)⟩

theorem IsStationaryInOrdinal.above {S κ b : V} (hS : IsStationaryInOrdinal S κ)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) (hb : b ∈ κ) :
    IsStationaryInOrdinal (S \ succ b) κ :=
  hS.sdiff_nonstationary (bounded_nonstationary hκ hω hb (subset_refl _)) hκ hreg hω

theorem IsStationaryInOrdinal.exists_above {S κ b : V} (hS : IsStationaryInOrdinal S κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hb : b ∈ κ) : ∃ x ∈ S, b ∈ x := by
  by_contra hn
  push Not at hn
  have hSub : S ⊆ succ b := fun x hx ↦ by
    have : IsOrdinal x := hκ.1.of_mem (hS.2.1 x hx)
    have : IsOrdinal b := hκ.1.of_mem hb
    rcases IsOrdinal.mem_trichotomy b x with hm | he | hm
    · exact (hn x hx hm).elim
    · exact mem_succ_iff.mpr (Or.inl he.symm)
    · exact mem_succ_iff.mpr (Or.inr hm)
  exact (nonstationary_iff_not_stationary hκ.1 hS.2.1).mp
    (bounded_nonstationary hκ hω hb hSub) hS

theorem IsClubInOrdinal.stationary {C κ : V} (hC : IsClubInOrdinal C κ)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) : IsStationaryInOrdinal C κ :=
  ⟨hκ.1, hC.1.2.1, fun D hD ↦
    ⟨nextClubPoint (C ∩ D) (ω : V), ((hC.inter hD hκ hreg hω).2.next_spec hω).1⟩⟩

theorem IsUnboundedInOrdinal.exists_bijective {G κ : V} (hG : IsUnboundedInOrdinal G κ)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) : ∃ e, Bijective e κ G := by
  have : IsOrdinal κ := hκ.1
  have hwo := wellOrderOn_memRelOn_subset (α := κ) hG.2.1
  let α := wellOrderTypeVal (memRelOn G) G hwo
  obtain ⟨hαord, e, heIso⟩ := wellOrderTypeVal_spec (memRelOn G) G hwo
  have hακ : α ⊆ κ := wellOrderTypeVal_memRelOn_subset_subset hG.2.1
  have hκα : κ ⊆ α := hreg ▸ cofinality_subset_of_mem_function_of_isCofinal
    (isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω))
    (mem_function_of_mem_function_of_subset heIso.1 hG.2.1) (heIso.2.2.1.symm ▸ hG.2)
  exact ⟨e, subset_antisymm hακ hκα ▸ heIso.bijective⟩

/-- Closure points of an internal self-map of a regular uncountable cardinal form a club. -/
theorem ordinalFunctionClosurePoints_club (hAC : HasChoice V) {f κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) (hf : f ∈ κ ^ κ) :
    IsClubInOrdinal (ordinalFunctionClosurePoints f κ) κ := by
  have hval (i : V) (hi : i ∈ κ) : f ‘ i ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hi)
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ κ \ succ (f ‘ i)) := by definability
  let D := graphOfDefinable κ (℘ κ) (fun i ↦ κ \ succ (f ‘ i)) hDef
  have hD : D ∈ (℘ κ) ^ κ := graphOfDefinable_mem_function hDef fun _ _ ↦
    mem_power_iff.mpr fun _ hx ↦ (mem_sdiff_iff.mp hx).1
  have hv (i : V) (hi : i ∈ κ) : D ‘ i = κ \ succ (f ‘ i) :=
    value_graphOfDefinable hDef
      (fun _ _ ↦ mem_power_iff.mpr fun _ hx ↦ (mem_sdiff_iff.mp hx).1) hi
  have hdF := diagonalIntersection_mem_clubFilter hAC hκ hreg hω fun i hi ↦
    (hv i hi).symm ▸ (mem_nonstationaryIdeal.mp
      (bounded_nonstationary hκ hω (hval i hi) (subset_refl (succ (f ‘ i))))).2
  have he : diagonalIntersection D κ = ordinalFunctionClosurePoints f κ := mem_ext fun α ↦ by
    constructor
    · intro hα
      obtain ⟨hα, hall⟩ := mem_diagonalIntersection.mp hα
      refine mem_ordinalFunctionClosurePoints.mpr ⟨hα, fun i hi ↦ ?_⟩
      have hiκ := hκ.1.transitive α hα i hi
      have hh := hall i hi
      rw [hv i hiκ] at hh
      exact (ordinal_not_mem_succ_iff (hκ.1.of_mem hα)
        (hκ.1.of_mem (hval i hiκ))).mp (mem_sdiff_iff.mp hh).2
    · intro hα
      obtain ⟨hα, hall⟩ := mem_ordinalFunctionClosurePoints.mp hα
      refine mem_diagonalIntersection.mpr ⟨hα, fun i hi ↦ ?_⟩
      have hiκ := hκ.1.transitive α hα i hi
      rw [hv i hiκ]
      exact mem_sdiff_iff.mpr ⟨hα, (ordinal_not_mem_succ_iff (hκ.1.of_mem hα)
        (hκ.1.of_mem (hval i hiκ))).mpr (hall i hi)⟩
  obtain ⟨_, C, hC, hSub⟩ := mem_clubFilter.mp (he ▸ hdF)
  exact (ordinalFunctionClosurePoints_closed (f := f) hκ.1).club_of_contains_club hC hSub

/-- Regularity forces the inherited order type of a club to be the whole cardinal. -/
theorem IsClubInOrdinal.exists_normal_enumeration {C κ : V} (hC : IsClubInOrdinal C κ)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ⊆ κ) :
    ∃ f : V, IsNormalOnCardinal f κ ∧
      IsOrderIso (memRelOn κ) κ (memRelOn C) C f := by
  have : IsOrdinal κ := hκ.1
  have hwo := wellOrderOn_memRelOn_subset (α := κ) hC.1.2.1
  let α := wellOrderTypeVal (memRelOn C) C hwo
  obtain ⟨hαord, f, hf⟩ := wellOrderTypeVal_spec (memRelOn C) C hwo
  have hακ : α ⊆ κ := wellOrderTypeVal_memRelOn_subset_subset hC.1.2.1
  have hκα : κ ⊆ α := hreg ▸ cofinality_subset_of_mem_function_of_isCofinal
    (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω)
    (mem_function_of_mem_function_of_subset hf.1 hC.1.2.1) (hf.2.2.1.symm ▸ hC.2.2)
  have hfκ : IsOrderIso (memRelOn κ) κ (memRelOn C) C f := subset_antisymm hακ hκα ▸ hf
  exact ⟨f, ⟨hκ, hfκ.normal_of_closed hκ.1 hC.1⟩, hfκ⟩

theorem IsStrictIncreasingFunction.index_subset_value {f α β : V}
    (hf : IsStrictIncreasingFunction f α β) (hα : IsOrdinal α) (hβ : IsOrdinal β)
    {i : V} (hi : i ∈ α) : i ⊆ f ‘ i := by
  have hall : ∀ i : Ordinal V, i.val ∈ α → i.val ⊆ f ‘ i.val := by
    apply transfinite_induction (P := fun i ↦ i ∈ α → i ⊆ f ‘ i) (by definability)
    intro i ih hi j hji
    have hj := hα.transitive i.val hi j hji
    have hjord : IsOrdinal j := hα.of_mem hj
    have hjSub := ih ⟨j, hjord⟩ (Ordinal.lt_def.mpr hji) hj
    have hfjfi := hf.2 j hj i.val hi hji
    have hfiord := hβ.of_mem (range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hi))
    have : IsOrdinal (f ‘ j) :=
      hβ.of_mem (range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hj))
    rcases IsOrdinal.subset_iff.mp hjSub with he | hm
    · change j = f ‘ j at he
      exact he.symm ▸ hfjfi
    · exact hfiord.transitive _ hfjfi j hm
  exact hall ⟨i, hα.of_mem hi⟩ hi

theorem IsStrictIncreasingFunction.cofinal_self {f κ : V}
    (hf : IsStrictIncreasingFunction f κ κ) (hκ : IsLimitOrdinal κ) : IsCofinal (range f) κ :=
  ⟨range_subset_of_mem_function hf.1, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact hκ.isOrdinal.transitive y (range_subset_of_mem_function hf.1 y hy) x hxy)
    (fun x hx ↦ by
      have hs := hκ.succ_mem hx
      exact mem_sUnion_iff.mpr ⟨f ‘ (succ x), value_mem_range hf.1 hs,
        hf.index_subset_value hκ.isOrdinal hκ.isOrdinal hs x (mem_succ_self x)⟩)⟩

/-- A continuous increasing cofinal ordinal map has closed range. -/
theorem IsNormalOrdinalFunction.closed_range {f α κ : V}
    (h : IsNormalOrdinalFunction f α κ) (hCof : IsCofinal (range f) κ) :
    IsClosedInOrdinal (range f) κ := by
  obtain ⟨hα, hκ, hf, hcont⟩ := h
  have hval (i : V) (hi : i ∈ α) : f ‘ i ∈ κ :=
    range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 hi)
  refine ⟨hκ, hCof.1, fun δ hδ hlim ↦ ?_⟩
  let I := sep α (fun i ↦ δ ⊆ f ‘ i) (by definability)
  have : IsNonempty I := by
    obtain ⟨y, hy, hδy⟩ := mem_sUnion_iff.mp (hCof.2.symm ▸ hδ)
    obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
    have hi := (mem_of_mem_functions hf.1 hiy).1
    exact ⟨i, mem_sep_iff.mpr ⟨hi,
      (hκ.of_mem (hval i hi)).transitive δ ((value_eq_of_kpair_mem hf.1 hiy).symm ▸ hδy)⟩⟩
  let b := ⋂ˢ I
  have hbI : b ∈ I := IsOrdinal.sInter_mem (X := I) fun i hi ↦ hα.of_mem (mem_sep_iff.mp hi).1
  have hb := (mem_sep_iff.mp hbI).1
  have hδfb := (mem_sep_iff.mp hbI).2
  have hbefore (i : V) (hib : i ∈ b) : f ‘ i ∈ δ := by
    have hi := hα.transitive b hb i hib
    have hn : ¬ δ ⊆ f ‘ i := fun hh ↦
      mem_irrefl i (sInter_subset_of_mem_of_nonempty (mem_sep_iff.mpr ⟨hi, hh⟩) i hib)
    have : IsOrdinal (f ‘ i) := hκ.of_mem (hval i hi)
    have : IsOrdinal δ := hlim.1
    rcases IsOrdinal.mem_trichotomy (f ‘ i) δ with hm | he | hm
    · exact hm
    · exact (hn (he.symm ▸ subset_refl δ)).elim
    · exact (hn ((hκ.of_mem (hval i hi)).transitive δ hm)).elim
  have himage : (f “ b) = range f ∩ δ := mem_ext fun y ↦ by
    constructor
    · intro hy
      obtain ⟨i, hib, hiy⟩ := mem_image_iff.mp hy
      exact mem_inter_iff.mpr ⟨mem_range_iff.mpr ⟨i, hiy⟩,
        value_eq_of_kpair_mem hf.1 hiy ▸ hbefore i hib⟩
    · intro hy
      obtain ⟨hyr, hyδ⟩ := mem_inter_iff.mp hy
      obtain ⟨i, hiy⟩ := mem_range_iff.mp hyr
      have hi := (mem_of_mem_functions hf.1 hiy).1
      have he := value_eq_of_kpair_mem hf.1 hiy
      have : IsOrdinal i := hα.of_mem hi
      have : IsOrdinal b := hα.of_mem hb
      have hib : i ∈ b := by
        rcases IsOrdinal.mem_trichotomy i b with hm | rfl | hm
        · exact hm
        · exact (mem_irrefl y (he ▸ hδfb y hyδ)).elim
        · exact (mem_irrefl y (he ▸ (hκ.of_mem (hval i hi)).transitive _
            (hf.2 b hb i hi hm) y (hδfb y hyδ))).elim
      exact mem_image_iff.mpr ⟨i, hib, hiy⟩
  have hsup : ⋃ˢ (f “ b) = δ := by rw [himage]; exact hlim.2.2
  have hbLim : IsLimitOrdinal b := by
    have hbord : IsOrdinal b := hα.of_mem hb
    refine ⟨hbord, fun he ↦ ?_, fun j hjb ↦ ?_⟩
    · have hEmpty : (f “ b) = ∅ := mem_ext fun y ↦
        ⟨fun hy ↦ by obtain ⟨i, hi, _⟩ := mem_image_iff.mp hy; simp [he] at hi,
         fun hy ↦ (not_mem_empty hy).elim⟩
      exact hlim.2.1 (by simpa [hEmpty, zero_def] using hsup.symm)
    · have hjord : IsOrdinal j := hbord.of_mem hjb
      rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hjb) with he | hm
      · exfalso
        have hj := hα.transitive b hb j hjb
        have hbound : ⋃ˢ (f “ b) ⊆ f ‘ j := fun x hx ↦ by
          obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
          obtain ⟨i, hib, hiy⟩ := mem_image_iff.mp hy
          have hi := hα.transitive b hb i hib
          have hvaleq := value_eq_of_kpair_mem hf.1 hiy
          rw [← he] at hib
          rcases mem_succ_iff.mp hib with rfl | hij
          · exact hvaleq ▸ hxy
          · exact (hκ.of_mem (hval j hj)).transitive _ (hvaleq ▸ hf.2 i hi j hj hij) x hxy
        exact mem_irrefl (f ‘ j) (hbound _ (hsup.symm ▸ hbefore j hjb))
      · exact hm
  exact ((hcont b hb hbLim).trans hsup) ▸ value_mem_range hf.1 hb

theorem IsNormalOnCardinal.range_club {f κ : V} (h : IsNormalOnCardinal f κ)
    (hω : (ω : V) ⊆ κ) : IsClubInOrdinal (range f) κ := by
  have hCof := h.2.2.2.1.cofinal_self (isLimitOrdinal_of_isCardinal_of_ω_subset h.1 hω)
  exact ⟨h.2.closed_range hCof, h.1.1, hCof⟩

theorem club_iff_range_normal {C κ : V} (hκ : IsCardinal κ) (hreg : IsRegular κ)
    (hω : (ω : V) ⊆ κ) :
    IsClubInOrdinal C κ ↔ ∃ f : V, IsNormalOnCardinal f κ ∧ range f = C :=
  ⟨fun hC ↦ by
    obtain ⟨f, hf, hiso⟩ := hC.exists_normal_enumeration hκ hreg hω
    exact ⟨f, hf, hiso.2.2.1⟩,
   fun ⟨_, hf, he⟩ ↦ he ▸ hf.range_club hω⟩

theorem IsNormalFilterOn.dual_isNormalIdeal {F α : V} (hF : IsNormalFilterOn F α) :
    IsNormalIdealOn (dualSetIdeal F α) α := by
  refine ⟨hF.1, hF.2.1.dual_isIdeal, fun D hD ↦ ?_⟩
  have hv (i : V) (hi : i ∈ α) : α \ (D ‘ i) ∈ F :=
    (mem_dualSetIdeal.mp (range_subset_of_mem_function hD _ (value_mem_range hD hi))).2
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ α \ (D ‘ i)) := by definability
  let E := graphOfDefinable α F (fun i ↦ α \ (D ‘ i)) hDef
  have hE : E ∈ F ^ α := graphOfDefinable_mem_function hDef hv
  have he (i : V) (hi : i ∈ α) : E ‘ i = α \ (D ‘ i) := value_graphOfDefinable hDef hv hi
  exact mem_dualSetIdeal.mpr ⟨fun _ hx ↦ (mem_diagonalUnion.mp hx).1,
    (compl_diagonalUnion hF.1 he).symm ▸ hF.2.2 E hE⟩

theorem clubFilter_isNormal (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsNormalFilterOn (clubFilter κ) κ :=
  ⟨hκ.1, clubFilter_isFilter hκ hreg hω, fun _ hD ↦
    diagonalIntersection_mem_clubFilter hAC hκ hreg hω fun _ hi ↦
      range_subset_of_mem_function hD _ (value_mem_range hD hi)⟩

theorem nonstationaryIdeal_isNormal (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsNormalIdealOn (nonstationaryIdeal κ) κ :=
  (clubFilter_isNormal hAC hκ hreg hω).dual_isNormalIdeal

theorem clubFilter_containsFinalSegments {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) : ContainsFinalSegments (clubFilter κ) κ :=
  fun _ hi ↦ (mem_nonstationaryIdeal.mp (bounded_nonstationary hκ hω hi (subset_refl _))).2

theorem IsNormalFilterOn.limitOrdinals_mem {F κ : V} (hF : IsNormalFilterOn F κ)
    (ht : ContainsFinalSegments F κ) (hκ : IsLimitOrdinal κ) :
    limitOrdinalsBelow κ ∈ F := by
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ κ \ succ (succ i)) := by definability
  let D := graphOfDefinable κ F (fun i ↦ κ \ succ (succ i)) hDef
  have hD : D ∈ F ^ κ := graphOfDefinable_mem_function hDef fun _ hi ↦ ht _ (hκ.succ_mem hi)
  have he (i : V) (hi : i ∈ κ) : D ‘ i = κ \ succ (succ i) :=
    value_graphOfDefinable hDef (fun _ hj ↦ ht _ (hκ.succ_mem hj)) hi
  have h0 : (0 : V) ∈ κ := by
    have : IsOrdinal κ := hκ.isOrdinal
    simpa [zero_def] using IsOrdinal.empty_mem_iff_nonempty.mpr
      (ne_empty_iff_isNonempty.mp hκ.ne_empty)
  rw [← diagonalIntersection_successor_tails hκ.isOrdinal he]
  exact (hF.2.1.sdiff_mem_iff (fun _ hx ↦ (mem_diagonalIntersection.mp hx).1) (ht 0 h0)).mpr
    (hF.2.2 D hD)

/-- Every normal filter containing the final segments extends the club filter (choice-free). -/
theorem IsNormalFilterOn.club_mem {F C κ : V} (hF : IsNormalFilterOn F κ)
    (ht : ContainsFinalSegments F κ) (hκ : IsCardinal κ) (hreg : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hC : IsClubInOrdinal C κ) : C ∈ F := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  obtain ⟨f, hn, hiso⟩ := hC.exists_normal_enumeration hκ hreg (hκ.1.transitive _ hω)
  have hf := hn.2.2.2.1.1
  have hfv (i : V) (hi : i ∈ κ) : f ‘ i ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hi)
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ κ \ succ (f ‘ i)) := by definability
  let D := graphOfDefinable κ F (fun i ↦ κ \ succ (f ‘ i)) hDef
  have hD : D ∈ F ^ κ := graphOfDefinable_mem_function hDef fun i hi ↦ ht _ (hfv i hi)
  have he (i : V) (hi : i ∈ κ) : D ‘ i = κ \ succ (f ‘ i) :=
    value_graphOfDefinable hDef (fun i hi ↦ ht _ (hfv i hi)) hi
  refine hF.2.1.upward _
    (hF.2.1.inter_mem _ (hF.limitOrdinals_mem ht hlim) _ (hF.2.2 D hD)) C (fun δ hδ ↦ ?_) hC.1.2.1
  obtain ⟨hl, hd⟩ := mem_inter_iff.mp hδ
  obtain ⟨hδκ, hl⟩ := mem_limitOrdinalsBelow.mp hl
  have hbound : f ‘ δ ⊆ δ := by
    rw [hn.2.2.2.2 δ hδκ hl]
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hiδ, hiy⟩ := mem_image_iff.mp hy
    have hiκ := hκ.1.transitive δ hδκ i hiδ
    have hh := (mem_diagonalIntersection.mp hd).2 i hiδ
    rw [he i hiκ] at hh
    have hfiδ := (ordinal_not_mem_succ_iff hl.isOrdinal (hκ.1.of_mem (hfv i hiκ))).mp
      (mem_sdiff_iff.mp hh).2
    exact hl.isOrdinal.transitive (f ‘ i) hfiδ x ((value_eq_of_kpair_mem hf hiy).symm ▸ hxy)
  have heq : f ‘ δ = δ := subset_antisymm hbound
    (hn.2.2.2.1.index_subset_value hκ.1 hκ.1 hδκ)
  exact heq ▸ range_subset_of_mem_function hiso.1 _ (value_mem_range hiso.1 hδκ)

theorem IsNormalFilterOn.clubFilter_subset {F κ : V} (hF : IsNormalFilterOn F κ)
    (ht : ContainsFinalSegments F κ) (hκ : IsCardinal κ) (hreg : IsRegular κ)
    (hω : (ω : V) ∈ κ) : clubFilter κ ⊆ F := fun A hA ↦ by
  obtain ⟨hAκ, C, hC, hCA⟩ := mem_clubFilter.mp hA
  exact hF.2.1.upward C (hF.club_mem ht hκ hreg hω hC) A hCA hAκ

/-! ### Cardinal clubs and Mahlo cardinals -/

noncomputable def cardinalsBelow (κ : V) : V := sep κ IsCardinal (by definability)
noncomputable def strongLimitsBelow (κ : V) : V := sep κ IsStrongLimitCardinal (by definability)
noncomputable def limitCardinalsBelow (κ : V) : V := sep κ IsLimitCardinal (by definability)

@[simp] theorem mem_cardinalsBelow {κ α : V} :
    α ∈ cardinalsBelow κ ↔ α ∈ κ ∧ IsCardinal α := mem_sep_iff
@[simp] theorem mem_strongLimitsBelow {κ α : V} :
    α ∈ strongLimitsBelow κ ↔ α ∈ κ ∧ IsStrongLimitCardinal α := mem_sep_iff
@[simp] theorem mem_limitCardinalsBelow {κ α : V} :
    α ∈ limitCardinalsBelow κ ↔ α ∈ κ ∧ IsLimitCardinal α := mem_sep_iff

instance cardinalsBelow.definable : ℒₛₑₜ-function₁[V] cardinalsBelow := by
  have hd : ℒₛₑₜ-relation[V] (fun S κ ↦ ∀ α, α ∈ S ↔ α ∈ κ ∧ IsCardinal α) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = cardinalsBelow (v 1) ↔ _
  simp only [mem_ext_iff, mem_cardinalsBelow]

instance strongLimitsBelow.definable : ℒₛₑₜ-function₁[V] strongLimitsBelow := by
  have hd : ℒₛₑₜ-relation[V] (fun S κ ↦
      ∀ α, α ∈ S ↔ α ∈ κ ∧ IsStrongLimitCardinal α) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = strongLimitsBelow (v 1) ↔ _
  simp only [mem_ext_iff, mem_strongLimitsBelow]

instance limitCardinalsBelow.definable : ℒₛₑₜ-function₁[V] limitCardinalsBelow := by
  have hd : ℒₛₑₜ-relation[V] (fun S κ ↦
      ∀ α, α ∈ S ↔ α ∈ κ ∧ IsLimitCardinal α) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = limitCardinalsBelow (v 1) ↔ _
  simp only [mem_ext_iff, mem_limitCardinalsBelow]

theorem cardinalsBelow_closed {κ : V} (hκ : IsOrdinal κ) :
    IsClosedInOrdinal (cardinalsBelow κ) κ :=
  ⟨hκ, sep_subset, fun _ hα hp ↦ mem_cardinalsBelow.mpr ⟨hα,
    hp.2.2 ▸ isCardinal_sUnion fun _ hμ ↦ (mem_cardinalsBelow.mp (mem_inter_iff.mp hμ).1).2⟩⟩

/-- The cardinals below a limit cardinal form a club (in `ZF`). -/
theorem IsLimitCardinal.cardinalsBelow_club {κ : V} (hκ : IsLimitCardinal κ) :
    IsClubInOrdinal (cardinalsBelow κ) κ :=
  ⟨cardinalsBelow_closed hκ.1.1, hκ.1.1, sep_subset, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨μ, hμ, hxμ⟩ := mem_sUnion_iff.mp hx
      exact hκ.1.1.transitive μ (mem_cardinalsBelow.mp hμ).1 x hxμ)
    (fun x hx ↦ mem_sUnion_iff.mpr ⟨hartogs x,
      mem_cardinalsBelow.mpr ⟨hκ.hartogs_mem hx, hartogs_isCardinal x⟩,
      self_mem_hartogs_of_isOrdinal (hκ.1.1.of_mem hx)⟩)⟩

/-- Positive limit points of cardinals above `ω` are limit cardinals. -/
theorem cardinal_limitPoint_isLimitCardinal (hAC : HasChoice V) {κ α : V}
    (hp : IsOrdinalLimitPoint (cardinalsBelow κ) α) (hω : (ω : V) ⊆ α) :
    IsLimitCardinal α := by
  have hc : IsCardinal α := hp.2.2 ▸ isCardinal_sUnion
    fun _ hμ ↦ (mem_cardinalsBelow.mp (mem_inter_iff.mp hμ).1).2
  refine ⟨hc, hω, fun ⟨X, he⟩ ↦ ?_⟩
  let ν := card X
  have hν := (hAC.card_spec X).1
  have he' : α = hartogs ν := he.trans (hAC.card_spec X).2.hartogs_eq.symm
  have hn : ν ∈ α := he'.symm ▸ self_mem_hartogs_of_isOrdinal hν.1
  obtain ⟨μ, hμ, hnμ⟩ := mem_sUnion_iff.mp (hp.2.2.symm ▸ hn)
  obtain ⟨hμC, hμα⟩ := mem_inter_iff.mp hμ
  exact mem_irrefl μ
    (hartogs_least_cardinal_above hν (mem_cardinalsBelow.mp hμC).2 hnμ μ (he' ▸ hμα))

theorem limitCardinalsBelow_closed (hAC : HasChoice V) {κ : V} (hκ : IsOrdinal κ) :
    IsClosedInOrdinal (limitCardinalsBelow κ) κ := by
  refine ⟨hκ, sep_subset, fun α hα hp ↦ mem_limitCardinalsBelow.mpr ⟨hα, ?_⟩⟩
  refine cardinal_limitPoint_isLimitCardinal hAC
    (hp.mono fun _ hμ ↦ mem_cardinalsBelow.mpr
      ⟨(mem_limitCardinalsBelow.mp hμ).1, (mem_limitCardinalsBelow.mp hμ).2.1⟩) ?_
  by_contra hn
  have hempty : limitCardinalsBelow κ ∩ α = ∅ := mem_ext fun _ ↦
    ⟨fun hμ ↦ by
      obtain ⟨hμL, hμα⟩ := mem_inter_iff.mp hμ
      exact (hn (subset_trans (mem_limitCardinalsBelow.mp hμL).2.2.1
        (hp.1.transitive _ hμα))).elim,
     fun h ↦ (not_mem_empty h).elim⟩
  exact hp.2.1 (by simpa [hempty, zero_def] using hp.2.2.symm)

/-- Limit cardinals form a club below a regular uncountable limit cardinal. -/
theorem IsLimitCardinal.limitCardinalsBelow_club {κ : V} (hκ : IsLimitCardinal κ)
    (hAC : HasChoice V) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsClubInOrdinal (limitCardinalsBelow κ) κ := by
  have hC := hκ.cardinalsBelow_club.2.limitPoints_club hκ.1 hreg hω
  obtain ⟨_, D, hD, hd⟩ := mem_nonstationaryIdeal_iff.mp
    (bounded_nonstationary hκ.1 hω hω (subset_refl (succ (ω : V))))
  refine (limitCardinalsBelow_closed hAC hκ.1.1).club_of_contains_club
    (hC.inter hD hκ.1 hreg hω) fun α hα ↦ ?_
  obtain ⟨hp, hαD⟩ := mem_inter_iff.mp hα
  obtain ⟨hακ, hp⟩ := mem_ordinalLimitPoints.mp hp
  have hωα := (ordinal_not_mem_succ_iff hp.1 isCardinal_ω.1).mp
    fun h ↦ not_mem_empty (hd ▸ mem_inter_iff.mpr ⟨hαD, h⟩)
  exact mem_limitCardinalsBelow.mpr ⟨hακ,
    cardinal_limitPoint_isLimitCardinal hAC hp (hp.1.transitive _ hωα)⟩

theorem strongLimitsBelow_closed {κ : V} (hκ : IsOrdinal κ) :
    IsClosedInOrdinal (strongLimitsBelow κ) κ := by
  refine ⟨hκ, sep_subset, fun α hα hp ↦ mem_strongLimitsBelow.mpr ⟨hα, ?_⟩⟩
  have hc : IsCardinal α := hp.2.2 ▸ isCardinal_sUnion
    fun _ hμ ↦ (mem_strongLimitsBelow.mp (mem_inter_iff.mp hμ).1).2.1
  have hαe : α ≠ ∅ := by simpa [zero_def] using hp.2.1
  obtain ⟨x, hx⟩ := ne_empty_iff_isNonempty.mp hαe
  obtain ⟨μ, hμ, _⟩ := mem_sUnion_iff.mp (hp.2.2.symm ▸ hx)
  obtain ⟨hμS, hμα⟩ := mem_inter_iff.mp hμ
  refine ⟨hc, subset_trans (mem_strongLimitsBelow.mp hμS).2.2.1 (hp.1.transitive _ hμα),
    fun ν hν hνC ↦ ?_⟩
  obtain ⟨ρ, hρ, hνρ⟩ := mem_sUnion_iff.mp (hp.2.2.symm ▸ hν)
  obtain ⟨hρS, hρα⟩ := mem_inter_iff.mp hρ
  have hs := (mem_strongLimitsBelow.mp hρS).2.2.2 ν hνρ hνC
  have hle := cardLE_of_subset (hp.1.transitive _ hρα)
  exact ⟨hs.1.trans hle, fun h ↦ hs.2 (hle.trans h)⟩

/-- In a regular uncountable strong limit, the smaller strong limits form a club. -/
theorem HasChoice.strongLimitsBelow_club (hAC : HasChoice V) {κ : V}
    (hκ : IsStrongLimitCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsClubInOrdinal (strongLimitsBelow κ) κ := by
  have hl := hAC.strongLimit_isLimitCardinal hκ
  have hv (i : V) (hi : i ∈ κ) : card ((2 : V) ^ hartogs i) ∈ κ :=
    (cardLT_iff_mem_of_isCardinal (hAC.card_spec _).1 hκ.1).mp
      ⟨(hAC.card_spec _).2.le.trans (hκ.2.2 _ (hl.hartogs_mem hi) (hartogs_isCardinal i)).1,
       fun h ↦ (hκ.2.2 _ (hl.hartogs_mem hi) (hartogs_isCardinal i)).2
         (h.trans (hAC.card_spec _).2.le)⟩
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ card ((2 : V) ^ hartogs i)) := by definability
  let f := graphOfDefinable κ κ (fun i ↦ card ((2 : V) ^ hartogs i)) hDef
  have hf : f ∈ κ ^ κ := graphOfDefinable_mem_function hDef hv
  have he (i : V) (hi : i ∈ κ) : f ‘ i = card ((2 : V) ^ hartogs i) :=
    value_graphOfDefinable hDef hv hi
  have hC := (ordinalFunctionClosurePoints_club hAC hκ.1 hreg hω hf).inter
    hl.cardinalsBelow_club hκ.1 hreg hω
  obtain ⟨_, D, hD, hDsub⟩ := mem_nonstationaryIdeal_iff.mp
    (bounded_nonstationary hκ.1 hω hω (subset_refl (succ (ω : V))))
  refine (strongLimitsBelow_closed hκ.1.1).club_of_contains_club
    (hC.inter hD hκ.1 hreg hω) fun α hα ↦ ?_
  obtain ⟨hαC, hαD⟩ := mem_inter_iff.mp hα
  obtain ⟨hαF, hαCard⟩ := mem_inter_iff.mp hαC
  obtain ⟨hακ, hCard⟩ := mem_cardinalsBelow.mp hαCard
  have hωα : (ω : V) ∈ α := (ordinal_not_mem_succ_iff hCard.1 isCardinal_ω.1).mp
    fun h ↦ not_mem_empty (hDsub ▸ mem_inter_iff.mpr ⟨hαD, h⟩)
  refine mem_strongLimitsBelow.mpr ⟨hακ, hCard, hCard.1.transitive _ hωα, fun μ hμα hμ ↦ ?_⟩
  have hμκ := hκ.1.1.transitive α hακ μ hμα
  have hb := (mem_ordinalFunctionClosurePoints.mp hαF).2 μ hμα
  rw [he μ hμκ] at hb
  have hlt := (cardLT_iff_mem_of_isCardinal (hAC.card_spec _).1 hCard).mpr hb
  have hle : (2 : V) ^ μ ≤# card ((2 : V) ^ hartogs μ) :=
    (function_cardLE_of_domain_subset (show IsNonempty (2 : V) from ⟨0, by simp⟩)
      ((hartogs_isOrdinal μ).transitive _ (self_mem_hartogs_of_isOrdinal hμ.1))).trans
      (hAC.card_spec _).2.ge
  exact ⟨hle.trans hlt.1, fun h ↦ hlt.2 (h.trans hle)⟩

noncomputable def regularCardinalsBelow (κ : V) : V :=
  sep κ (fun α ↦ IsCardinal α ∧ IsRegular α) (by definability)
noncomputable def inaccessiblesBelow (κ : V) : V := sep κ IsInaccessible (by definability)
noncomputable def weaklyInaccessiblesBelow (κ : V) : V :=
  sep κ IsWeaklyInaccessible (by definability)

@[simp] theorem mem_regularCardinalsBelow {κ α : V} :
    α ∈ regularCardinalsBelow κ ↔ α ∈ κ ∧ IsCardinal α ∧ IsRegular α := mem_sep_iff
@[simp] theorem mem_inaccessiblesBelow {κ α : V} :
    α ∈ inaccessiblesBelow κ ↔ α ∈ κ ∧ IsInaccessible α := mem_sep_iff
@[simp] theorem mem_weaklyInaccessiblesBelow {κ α : V} :
    α ∈ weaklyInaccessiblesBelow κ ↔ α ∈ κ ∧ IsWeaklyInaccessible α := mem_sep_iff

instance regularCardinalsBelow.definable : ℒₛₑₜ-function₁[V] regularCardinalsBelow := by
  have hd : ℒₛₑₜ-relation[V] (fun S κ ↦
      ∀ α, α ∈ S ↔ α ∈ κ ∧ IsCardinal α ∧ IsRegular α) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = regularCardinalsBelow (v 1) ↔ _
  simp only [mem_ext_iff, mem_regularCardinalsBelow]

instance inaccessiblesBelow.definable : ℒₛₑₜ-function₁[V] inaccessiblesBelow := by
  have hd : ℒₛₑₜ-relation[V] (fun S κ ↦ ∀ α, α ∈ S ↔ α ∈ κ ∧ IsInaccessible α) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = inaccessiblesBelow (v 1) ↔ _
  simp only [mem_ext_iff, mem_inaccessiblesBelow]

instance weaklyInaccessiblesBelow.definable : ℒₛₑₜ-function₁[V] weaklyInaccessiblesBelow := by
  have hd : ℒₛₑₜ-relation[V] (fun S κ ↦
      ∀ α, α ∈ S ↔ α ∈ κ ∧ IsWeaklyInaccessible α) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = weaklyInaccessiblesBelow (v 1) ↔ _
  simp only [mem_ext_iff, mem_weaklyInaccessiblesBelow]

/-- A regular uncountable cardinal with stationarily many regular cardinals below it. -/
def IsWeaklyMahlo (κ : V) : Prop :=
  IsCardinal κ ∧ IsRegular κ ∧ (ω : V) ∈ κ ∧
    IsStationaryInOrdinal (regularCardinalsBelow κ) κ

/-- A strong limit cardinal which is weakly Mahlo. -/
def IsMahlo (κ : V) : Prop := IsStrongLimitCardinal κ ∧ IsWeaklyMahlo κ

instance IsWeaklyMahlo.definable : ℒₛₑₜ-predicate[V] IsWeaklyMahlo := by
  unfold IsWeaklyMahlo; definability

instance IsMahlo.definable : ℒₛₑₜ-predicate[V] IsMahlo := by
  unfold IsMahlo; definability

theorem IsMahlo.isWeaklyMahlo {κ : V} (hκ : IsMahlo κ) : IsWeaklyMahlo κ := hκ.2

theorem IsMahlo.isInaccessible {κ : V} (hκ : IsMahlo κ) : IsInaccessible κ :=
  ⟨hκ.1, hκ.2.2.1, fun he ↦ mem_irrefl (ω : V) (he ▸ hκ.2.2.2.1)⟩

theorem IsStationaryInOrdinal.unbounded {S κ : V} (hS : IsStationaryInOrdinal S κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) : IsUnboundedInOrdinal S κ :=
  ⟨hκ.1, hS.2.1, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact hκ.1.transitive y (hS.2.1 y hy) x hxy)
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := hS.exists_above hκ hω hx
      exact mem_sUnion_iff.mpr ⟨y, hy, hxy⟩)⟩

theorem IsStationaryInOrdinal.cardEQ {S κ : V} (hS : IsStationaryInOrdinal S κ)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) : S ≋ κ := by
  obtain ⟨f, hf⟩ := (hS.unbounded hκ hω).exists_bijective hκ hreg hω
  exact (CardEQ.of_bijective hf).symm

theorem IsWeaklyMahlo.isLimitCardinal {κ : V} (hκ : IsWeaklyMahlo κ)
    (hAC : HasChoice V) : IsLimitCardinal κ := by
  refine cardinal_limitPoint_isLimitCardinal hAC (κ := κ)
    ⟨hκ.1.1, fun he ↦ by have h := hκ.2.2.1; simp [he, zero_def] at h,
      subset_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
    (hκ.1.1.transitive _ hκ.2.2.1)
  · obtain ⟨μ, hμ, hxμ⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.1.transitive μ (mem_inter_iff.mp hμ).2 x hxμ
  · obtain ⟨μ, hμ, hxμ⟩ := hκ.2.2.2.exists_above hκ.1 hκ.2.2.1 hx
    obtain ⟨hμκ, hμC, _⟩ := mem_regularCardinalsBelow.mp hμ
    exact mem_sUnion_iff.mpr ⟨μ, mem_inter_iff.mpr ⟨mem_cardinalsBelow.mpr ⟨hμκ, hμC⟩, hμκ⟩, hxμ⟩

theorem IsWeaklyMahlo.isWeaklyInaccessible {κ : V} (hκ : IsWeaklyMahlo κ)
    (hAC : HasChoice V) : IsWeaklyInaccessible κ :=
  ⟨hκ.isLimitCardinal hAC, hκ.2.1, fun he ↦ mem_irrefl (ω : V) (he ▸ hκ.2.2.1)⟩

/-- Strongly inaccessible cardinals below a Mahlo cardinal form a stationary set. -/
theorem IsMahlo.inaccessiblesBelow_stationary {κ : V} (hκ : IsMahlo κ)
    (hAC : HasChoice V) : IsStationaryInOrdinal (inaccessiblesBelow κ) κ := by
  have hS := (hκ.2.2.2.2.inter_club
    (hAC.strongLimitsBelow_club hκ.1 hκ.2.2.1 hκ.2.2.2.1)
    hκ.2.1 hκ.2.2.1 hκ.2.2.2.1).above hκ.2.1 hκ.2.2.1 hκ.2.2.2.1 hκ.2.2.2.1
  refine hS.mono (fun α hα ↦ ?_) sep_subset
  obtain ⟨hα, hn⟩ := mem_sdiff_iff.mp hα
  obtain ⟨hr, hs⟩ := mem_inter_iff.mp hα
  obtain ⟨hακ, _, hreg⟩ := mem_regularCardinalsBelow.mp hr
  exact mem_inaccessiblesBelow.mpr ⟨hακ, (mem_strongLimitsBelow.mp hs).2, hreg,
    fun he ↦ hn (he.symm ▸ mem_succ_self (ω : V))⟩

theorem IsMahlo.inaccessiblesBelow_cardEQ {κ : V} (hκ : IsMahlo κ)
    (hAC : HasChoice V) : inaccessiblesBelow κ ≋ κ :=
  (hκ.inaccessiblesBelow_stationary hAC).cardEQ hκ.2.1 hκ.2.2.1 hκ.2.2.2.1

theorem IsWeaklyMahlo.weaklyInaccessiblesBelow_stationary {κ : V} (hκ : IsWeaklyMahlo κ)
    (hAC : HasChoice V) : IsStationaryInOrdinal (weaklyInaccessiblesBelow κ) κ := by
  have hC := (hκ.isLimitCardinal hAC).limitCardinalsBelow_club hAC hκ.2.1 hκ.2.2.1
  have hS := (hκ.2.2.2.inter_club hC hκ.1 hκ.2.1 hκ.2.2.1).above
    hκ.1 hκ.2.1 hκ.2.2.1 hκ.2.2.1
  refine hS.mono (fun α hα ↦ ?_) sep_subset
  obtain ⟨hα, hn⟩ := mem_sdiff_iff.mp hα
  obtain ⟨hr, hp⟩ := mem_inter_iff.mp hα
  obtain ⟨hακ, hc, hreg⟩ := mem_regularCardinalsBelow.mp hr
  have hωα := (ordinal_not_mem_succ_iff hc.1 isCardinal_ω.1).mp hn
  exact mem_weaklyInaccessiblesBelow.mpr ⟨hακ, (mem_limitCardinalsBelow.mp hp).2, hreg,
    fun he ↦ mem_irrefl (ω : V) (he ▸ hωα)⟩

theorem IsWeaklyMahlo.weaklyInaccessiblesBelow_cardEQ {κ : V} (hκ : IsWeaklyMahlo κ)
    (hAC : HasChoice V) : weaklyInaccessiblesBelow κ ≋ κ :=
  (hκ.weaklyInaccessiblesBelow_stationary hAC).cardEQ hκ.1 hκ.2.1 hκ.2.2.1

end NormalZF

end FFL.FirstOrder.SetTheory
