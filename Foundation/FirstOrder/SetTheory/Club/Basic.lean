module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Distributivity
import Foundation.FirstOrder.SetTheory.Recursion

/-!
# Closed unbounded sets, the club filter, the nonstationary ideal, and Fodor's lemma

This file develops the basic theory of closed unbounded (club) sets, stationary sets, diagonal
intersections/unions, the nonstationary ideal and its quotient Boolean algebra, and Fodor's
pressing-down lemma on regular uncountable cardinals:
- Power-set Boolean algebras (`IsPowerSetBooleanAlgebraOn`) and choice-free surjection extraction
  (`exists_surjection_of_cardLE`),
- Ordinal limit points (`IsOrdinalLimitPoint`), closed, unbounded, club, and stationary subsets
  of an ordinal (`IsClosedInOrdinal`, `IsUnboundedInOrdinal`, `IsClubInOrdinal`,
  `IsStationaryInOrdinal`), and characterization of closure via short increasing suprema
  (`closedInOrdinal_iff_shortIncreasingSuprema`),
- Bounded `ω`-iteration (`exists_bounded_omega_iteration`), club intersections of `< κ`-many clubs
  (`club_small_intersection`), the club filter (`clubFilter`) and its `κ`-completeness
  (`clubFilter_isCardinalComplete`),
- Diagonal intersections and unions (`diagonalIntersection`, `diagonalUnion`), normality of the
  club family (`diagonalIntersection_club`) and club filter (`diagonalIntersection_mem_clubFilter`),
- The dual set ideal (`dualSetIdeal`) and nonstationary ideal (`nonstationaryIdeal`),
  `κ`-completeness (`nonstationaryIdeal_isCardinalComplete`), closure under diagonal unions
  (`diagonalUnion_nonstationary`), and `κ⁺`-completeness of the quotient algebra
  `℘ κ / NS_κ` (`nonstationaryQuotient_exists`),
- Regressive functions (`IsRegressiveOn`) and **Fodor's pressing-down lemma**
  (`pressingDown_stationary_level`, `pressingDown`).

## References

- [Sch14, Chapter 2]
- [Jec03, Chapter 8]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Power-set Boolean algebras -/

section PowerSetAlgebra

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A power-set Boolean algebra `(℘ X, j, m, c, ∅, X)` with its literal set operations. -/
structure IsPowerSetBooleanAlgebraOn (X j m c : V) : Prop where
  algebra : IsBooleanAlgebraOn (℘ X) j m c ∅ X
  join_eq : ∀ a ∈ ℘ X, ∀ b ∈ ℘ X, j ‘ ⟨a, b⟩ₖ = a ∪ b
  meet_eq : ∀ a ∈ ℘ X, ∀ b ∈ ℘ X, m ‘ ⟨a, b⟩ₖ = a ∩ b
  compl_eq : ∀ a ∈ ℘ X, c ‘ a = X \ a

theorem exists_powerSetBooleanAlgebra {X : V} (hX : IsNonempty X) :
    ∃ j m c, IsPowerSetBooleanAlgebraOn X j m c := by
  obtain ⟨j, m, c, h, hj, hm, hc⟩ := (powerSet_isAlgebraOfSubsets X).exists_booleanAlgebra hX
  exact ⟨j, m, c, h, hj, hm, hc⟩

namespace IsPowerSetBooleanAlgebraOn

variable {X j m c : V} (h : IsPowerSetBooleanAlgebraOn X j m c)
include h

theorem difference_eq {a b : V} (ha : a ∈ ℘ X) (hb : b ∈ ℘ X) :
    booleanDifference m c a b = a \ b := by
  unfold booleanDifference
  rw [h.meet_eq a ha _ (h.algebra.compl_mem hb), h.compl_eq b hb]
  ext x
  have hx := mem_power_iff.mp ha x
  simp only [mem_inter_iff, mem_sdiff_iff]
  tauto

theorem ideal {I : V} (hI : IsIdealOn I X) : IsBooleanIdealOn I (℘ X) j m c ∅ X := by
  have hiB : I ⊆ ℘ X := fun a ha ↦ mem_power_iff.mpr (hI.subset_space a ha)
  refine ⟨hiB, hI.empty_mem, hI.space_not_mem, fun a ha b hb ↦ ?_, fun a ha b hb hba ↦ ?_⟩
  · rw [h.join_eq a (hiB a ha) b (hiB b hb)]; exact hI.union_mem a ha b hb
  · exact hI.downward a ha b ((h.algebra.set_order_iff_subset h.meet_eq hb (hiB a ha)).mp hba)

theorem complete : IsCompleteBooleanAlgebraOn (℘ X) j m c ∅ X :=
  h.algebra.complete_of_complete_sets (powerSet_isCompleteAlgebraOfSubsets X) h.meet_eq

theorem cardinalCompleteIdeal {I κ : V} (hI : IsCardinalCompleteIdealOn I X κ) :
    IsCardinalCompleteBooleanIdealOn I (℘ X) j m c ∅ X κ := by
  refine ⟨h.ideal hI.1, fun H hH hSmall b hb ↦ ?_⟩
  have hHB : H ⊆ ℘ X := fun a ha ↦ mem_power_iff.mpr (hI.1.subset_space a (hH a ha))
  have he := h.algebra.booleanJoin_unique hb
    (h.algebra.set_union_isJoin (powerSet_isCompleteAlgebraOfSubsets X) h.meet_eq hHB)
  exact he.symm ▸ hI.2 H hH hSmall

theorem quotient_order_iff {π Q J M C Z O I a b : V}
    (hπ : IsBooleanHomomorphism π (℘ X) Q j m c ∅ X J M C Z O)
    (hKer : booleanKernel π (℘ X) Z = I) (ha : a ∈ ℘ X) (hb : b ∈ ℘ X) :
    ⟨π ‘ a, π ‘ b⟩ₖ ∈ booleanOrder Q M C Z ↔ a \ b ∈ I := by
  rw [← hπ.difference_mem_kernel_iff h.algebra ha hb, hKer, h.difference_eq ha hb]

end IsPowerSetBooleanAlgebraOn

/-- A nonempty set injecting into `X` is a surjective image of `X`, choice-free. -/
theorem exists_surjection_of_cardLE {A X : V} (hA : IsNonempty A) (hle : A ≤# X) :
    ∃ f ∈ A ^ X, range f = A := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨g, hg, hinj⟩ := hle
  have hi := inverse_mem_function hg hinj
  let F : V → V := fun x ↦ if x ∈ range g then (inverse g) ‘ x else a
  have hFd : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun y x ↦
        (x ∈ range g ∧ y = (inverse g) ‘ x) ∨ (x ∉ range g ∧ y = a)) := by zdef
    refine hd.of_iff fun v ↦ ?_
    change v 0 = (if v 1 ∈ range g then (inverse g) ‘ (v 1) else a) ↔ _
    split_ifs with hv <;> simp [hv]
  have hFa : ∀ x ∈ X, F x ∈ A := fun x _ ↦ by
    dsimp [F]
    split_ifs with hxg
    · exact range_subset_of_mem_function hi _ (value_mem_range hi hxg)
    · exact ha
  let f := graphOfDefinable X A F hFd
  have hf : f ∈ A ^ X := graphOfDefinable_mem_function hFd hFa
  have hv (x : V) (hx : x ∈ X) : f ‘ x = F x :=
    value_eq_of_kpair_mem hf (kpair_mem_graphOfDefinable_iff.mpr ⟨hx, hFa x hx, rfl⟩)
  refine ⟨f, hf, subset_antisymm (range_subset_of_mem_function hf) fun b hb ↦ ?_⟩
  obtain ⟨x, hx, _⟩ := exists_unique_of_mem_function hg b hb
  have hxX := (mem_of_mem_functions hg hx).2
  have hxg : x ∈ range g := mem_range_iff.mpr ⟨b, hx⟩
  have he : F x = b := by
    simp only [F, hxg, ↓reduceIte]
    exact value_eq_of_kpair_mem hi (kpair_mem_inverse_iff.mpr hx)
  exact ((hv x hxX).trans he) ▸ value_mem_range hf hxX

end PowerSetAlgebra

/-! ### Ordinal clubs, stationary sets, and diagonal operations over `Z` -/

section ClubZ

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- `δ` is a nonzero ordinal limit point of `A`. -/
def IsOrdinalLimitPoint (A δ : V) : Prop :=
  IsOrdinal δ ∧ δ ≠ 0 ∧ ⋃ˢ (A ∩ δ) = δ

/-- `A ⊆ α` is closed in the ordinal `α`. -/
def IsClosedInOrdinal (A α : V) : Prop :=
  IsOrdinal α ∧ A ⊆ α ∧ ∀ δ ∈ α, IsOrdinalLimitPoint A δ → δ ∈ A

/-- `A` is unbounded (cofinal) in the ordinal `α`. -/
def IsUnboundedInOrdinal (A α : V) : Prop := IsOrdinal α ∧ IsCofinal A α

/-- `A` is closed unbounded (club) in `α`. -/
def IsClubInOrdinal (A α : V) : Prop := IsClosedInOrdinal A α ∧ IsUnboundedInOrdinal A α

/-- `S ⊆ α` is stationary in `α`: it meets every club in `α`. -/
def IsStationaryInOrdinal (S α : V) : Prop :=
  IsOrdinal α ∧ S ⊆ α ∧ ∀ C : V, IsClubInOrdinal C α → IsNonempty (S ∩ C)

instance IsOrdinalLimitPoint.definable : ℒₛₑₜ-relation[V] IsOrdinalLimitPoint := by
  unfold IsOrdinalLimitPoint; zdef

instance IsClosedInOrdinal.definable : ℒₛₑₜ-relation[V] IsClosedInOrdinal := by
  unfold IsClosedInOrdinal; zdef

instance IsUnboundedInOrdinal.definable : ℒₛₑₜ-relation[V] IsUnboundedInOrdinal := by
  unfold IsUnboundedInOrdinal; zdef

instance IsClubInOrdinal.definable : ℒₛₑₜ-relation[V] IsClubInOrdinal := by
  unfold IsClubInOrdinal; zdef

instance IsStationaryInOrdinal.definable : ℒₛₑₜ-relation[V] IsStationaryInOrdinal := by
  unfold IsStationaryInOrdinal; zdef

theorem IsOrdinalLimitPoint.mono {A B δ : V} (h : IsOrdinalLimitPoint A δ) (hAB : A ⊆ B) :
    IsOrdinalLimitPoint B δ :=
  ⟨h.1, h.2.1, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact h.1.transitive y (mem_inter_iff.mp hy).2 x hxy)
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp (h.2.2.symm ▸ hx)
      exact mem_sUnion_iff.mpr ⟨y, mem_inter_iff.mpr
        ⟨hAB y (mem_inter_iff.mp hy).1, (mem_inter_iff.mp hy).2⟩, hxy⟩)⟩

theorem IsOrdinalLimitPoint.of_eventually_subset {A B δ i : V}
    (h : IsOrdinalLimitPoint A δ) (hi : i ∈ δ)
    (hAB : ∀ y ∈ A, y ∈ δ → i ∈ y → y ∈ B) : IsOrdinalLimitPoint B δ := by
  refine ⟨h.1, h.2.1, subset_antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)⟩
  · obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
    exact h.1.transitive y (mem_inter_iff.mp hy).2 z hzy
  · have hw (t : V) (ht : t ∈ δ) : ∃ y ∈ A, y ∈ δ ∧ t ∈ y := by
      obtain ⟨y, hy, hty⟩ := mem_sUnion_iff.mp (h.2.2.symm ▸ ht)
      exact ⟨y, (mem_inter_iff.mp hy).1, (mem_inter_iff.mp hy).2, hty⟩
    have : IsOrdinal i := h.1.of_mem hi
    have : IsOrdinal z := h.1.of_mem hz
    rcases IsOrdinal.subset_or_supset i z with hs | hs
    · obtain ⟨y, hy, hyδ, hzy⟩ := hw z hz
      have hiy : i ∈ y := (IsOrdinal.subset_iff.mp hs).elim (fun he ↦ he.symm ▸ hzy)
        fun hm ↦ (h.1.of_mem hyδ).transitive z hzy i hm
      exact mem_sUnion_iff.mpr ⟨y, mem_inter_iff.mpr ⟨hAB y hy hyδ hiy, hyδ⟩, hzy⟩
    · obtain ⟨y, hy, hyδ, hiy⟩ := hw i hi
      have hzy : z ∈ y := (IsOrdinal.subset_iff.mp hs).elim (fun he ↦ he.symm ▸ hiy)
        fun hm ↦ (h.1.of_mem hyδ).transitive i hiy z hm
      exact mem_sUnion_iff.mpr ⟨y, mem_inter_iff.mpr ⟨hAB y hy hyδ hiy, hyδ⟩, hzy⟩

theorem IsClosedInOrdinal.inter {A B α : V} (hA : IsClosedInOrdinal A α)
    (hB : IsClosedInOrdinal B α) : IsClosedInOrdinal (A ∩ B) α :=
  ⟨hA.1, fun x hx ↦ hA.2.1 x (mem_inter_iff.mp hx).1, fun δ hδ hlim ↦ mem_inter_iff.mpr
    ⟨hA.2.2 δ hδ (hlim.mono fun _ hx ↦ (mem_inter_iff.mp hx).1),
     hB.2.2 δ hδ (hlim.mono fun _ hx ↦ (mem_inter_iff.mp hx).2)⟩⟩

theorem IsOrdinal.closed_self {α : V} (hα : IsOrdinal α) : IsClosedInOrdinal α α :=
  ⟨hα, subset_refl α, fun _ hδ _ ↦ hδ⟩

theorem IsLimitOrdinal.club_self {α : V} (hα : IsLimitOrdinal α) : IsClubInOrdinal α α :=
  ⟨hα.1.closed_self, hα.1, subset_refl α, hα.sUnion_eq⟩

theorem IsClosedInOrdinal.sup_mem {A α H : V} (hA : IsClosedInOrdinal A α)
    (hH : H ⊆ A) (hne : IsNonempty H) (hSup : ⋃ˢ H ∈ α) : ⋃ˢ H ∈ A := by
  by_contra hn
  let δ := ⋃ˢ H
  have hδ : IsOrdinal δ := hA.1.of_mem hSup
  have hHδ : H ⊆ δ := fun y hy ↦ by
    have : IsOrdinal y := hA.1.of_mem (hA.2.1 y (hH y hy))
    rcases IsOrdinal.subset_iff.mp (subset_sUnion_of_mem hy) with he | hyδ
    · exact (hn (he ▸ hH y hy)).elim
    · exact hyδ
  have hδne : δ ≠ 0 := fun he ↦ by
    obtain ⟨y, hy⟩ := hne
    have hy0 := hHδ y hy
    simp [he, zero_def] at hy0
  refine hn (hA.2.2 δ hSup ⟨hδ, hδne, subset_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩)
  · obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hδ.transitive y (mem_inter_iff.mp hy).2 x hxy
  · obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact mem_sUnion_iff.mpr ⟨y, mem_inter_iff.mpr ⟨hH y hy, hHδ y hy⟩, hxy⟩

theorem closedInOrdinal_intersectionWithin {H κ : V} (hκ : IsOrdinal κ)
    (hH : ∀ C ∈ H, IsClosedInOrdinal C κ) : IsClosedInOrdinal (intersectionWithin κ H) κ :=
  ⟨hκ, fun _ hx ↦ (mem_intersectionWithin.mp hx).1, fun δ hδ hlim ↦
    mem_intersectionWithin.mpr ⟨hδ, fun C hC ↦
      (hH C hC).2.2 δ hδ (hlim.mono fun _ hx ↦ (mem_intersectionWithin.mp hx).2 C hC)⟩⟩

/-- Closure under suprema of nonempty strictly increasing sequences of length `< κ`. -/
def IsClosedUnderShortIncreasingSuprema (A κ : V) : Prop :=
  A ⊆ κ ∧ ∀ β ∈ κ, β ≠ 0 → ∀ f : V, IsStrictIncreasingFunction f β A → ⋃ˢ range f ∈ A

instance IsClosedUnderShortIncreasingSuprema.definable :
    ℒₛₑₜ-relation[V] IsClosedUnderShortIncreasingSuprema := by
  unfold IsClosedUnderShortIncreasingSuprema; zdef

noncomputable def clubPointsAbove (C x : V) : V := sep C (fun y ↦ x ∈ y) (by zdef)

instance clubPointsAbove.definable : ℒₛₑₜ-function₂[V] clubPointsAbove := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H C x : V ↦ ∀ y, y ∈ H ↔ y ∈ C ∧ x ∈ y) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = clubPointsAbove (v 1) (v 2) ↔ _
  simp only [clubPointsAbove, mem_ext_iff, mem_sep_iff]

/-- The least element of `C` strictly above `x`. -/
noncomputable def nextClubPoint (C x : V) : V := ⋂ˢ clubPointsAbove C x

instance nextClubPoint.definable : ℒₛₑₜ-function₂[V] nextClubPoint := by
  unfold nextClubPoint
  exact Language.DefinableFunction₁.comp (F := sInter)
    (Language.DefinableFunction₂.comp (F := clubPointsAbove) (by zdef) (by zdef))

theorem IsUnboundedInOrdinal.next_spec {C κ x : V} (hC : IsUnboundedInOrdinal C κ) (hx : x ∈ κ) :
    nextClubPoint C x ∈ C ∧ x ∈ nextClubPoint C x := by
  have : IsNonempty (clubPointsAbove C x) := by
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp (hC.2.2.symm ▸ hx)
    exact ⟨y, mem_sep_iff.mpr ⟨hy, hxy⟩⟩
  exact mem_sep_iff.mp (IsOrdinal.sInter_mem (X := clubPointsAbove C x) fun y hy ↦
    hC.1.of_mem (hC.2.1 y (mem_sep_iff.mp hy).1))

noncomputable def clubAlternatingStep (C D x : V) : V := nextClubPoint D (nextClubPoint C x)

instance clubAlternatingStep.definable : ℒₛₑₜ-function₃[V] clubAlternatingStep := by
  unfold clubAlternatingStep
  exact Language.DefinableFunction₂.comp (F := nextClubPoint) (by zdef)
    (Language.DefinableFunction₂.comp (F := nextClubPoint) (by zdef) (by zdef))

noncomputable def ordinalClubs (κ : V) : V :=
  sep (℘ κ) (fun C ↦ IsClubInOrdinal C κ) (by zdef)

@[simp] theorem mem_ordinalClubs {C κ : V} : C ∈ ordinalClubs κ ↔ IsClubInOrdinal C κ := by
  simp only [ordinalClubs, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun h ↦ ⟨h.1.2.1, h⟩⟩

instance ordinalClubs.definable : ℒₛₑₜ-function₁[V] ordinalClubs := by
  have hd : ℒₛₑₜ-relation[V] (fun H κ ↦ ∀ C, C ∈ H ↔ IsClubInOrdinal C κ) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = ordinalClubs (v 1) ↔ _
  simp only [mem_ext_iff, mem_ordinalClubs]

/-- The club filter on `κ`: subsets of `κ` containing a club. -/
noncomputable def clubFilter (κ : V) : V :=
  sep (℘ κ) (fun A ↦ ∃ C : V, IsClubInOrdinal C κ ∧ C ⊆ A) (by zdef)

@[simp] theorem mem_clubFilter {A κ : V} :
    A ∈ clubFilter κ ↔ A ⊆ κ ∧ ∃ C : V, IsClubInOrdinal C κ ∧ C ⊆ A := by
  simp only [clubFilter, mem_sep_iff, mem_power_iff]

instance clubFilter.definable : ℒₛₑₜ-function₁[V] clubFilter := by
  have hd : ℒₛₑₜ-relation[V] (fun F κ ↦ ∀ A, A ∈ F ↔
      A ⊆ κ ∧ ∃ C : V, IsClubInOrdinal C κ ∧ C ⊆ A) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = clubFilter (v 1) ↔ _
  simp only [mem_ext_iff, mem_clubFilter]

theorem IsClubInOrdinal.mem_clubFilter {C κ : V} (hC : IsClubInOrdinal C κ) : C ∈ clubFilter κ :=
  FFL.FirstOrder.SetTheory.mem_clubFilter.mpr ⟨hC.1.2.1, C, hC, subset_refl C⟩

theorem clubFilter_least {F κ : V} (hF : IsFilterOn F κ)
    (hClubs : ∀ C : V, IsClubInOrdinal C κ → C ∈ F) : clubFilter κ ⊆ F := fun A hA ↦ by
  obtain ⟨hAκ, C, hC, hCA⟩ := mem_clubFilter.mp hA
  exact hF.upward C (hClubs C hC) A hCA hAκ

theorem stationary_iff_meets_clubFilter {S κ : V} (hκ : IsOrdinal κ) (hS : S ⊆ κ) :
    IsStationaryInOrdinal S κ ↔ ∀ A ∈ clubFilter κ, IsNonempty (S ∩ A) :=
  ⟨fun hStat _ hA ↦ by
      obtain ⟨_, C, hC, hCA⟩ := mem_clubFilter.mp hA
      obtain ⟨x, hx⟩ := hStat.2.2 C hC
      exact ⟨x, mem_inter_iff.mpr ⟨(mem_inter_iff.mp hx).1, hCA x (mem_inter_iff.mp hx).2⟩⟩,
   fun h ↦ ⟨hκ, hS, fun C hC ↦ h C hC.mem_clubFilter⟩⟩

noncomputable def clubsWithin (A κ : V) : V :=
  sep (℘ κ) (fun C ↦ IsClubInOrdinal C κ ∧ C ⊆ A) (by zdef)

@[simp] theorem mem_clubsWithin {C A κ : V} :
    C ∈ clubsWithin A κ ↔ IsClubInOrdinal C κ ∧ C ⊆ A := by
  simp only [clubsWithin, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun h ↦ ⟨h.1.1.2.1, h⟩⟩

instance clubsWithin.definable : ℒₛₑₜ-function₂[V] clubsWithin := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H A κ ↦ ∀ C, C ∈ H ↔ IsClubInOrdinal C κ ∧ C ⊆ A) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = clubsWithin (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_clubsWithin]

/-- Diagonal intersection `Δ_{i < α} D(i) = {x ∈ α | ∀ i ∈ x, x ∈ D(i)}`. -/
noncomputable def diagonalIntersection (D α : V) : V :=
  sep α (fun x ↦ ∀ i ∈ x, x ∈ D ‘ i) (by zdef)

@[simp] theorem mem_diagonalIntersection {D α x : V} :
    x ∈ diagonalIntersection D α ↔ x ∈ α ∧ ∀ i ∈ x, x ∈ D ‘ i := mem_sep_iff

instance diagonalIntersection.definable : ℒₛₑₜ-function₂[V] diagonalIntersection := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S D α ↦ ∀ x, x ∈ S ↔ x ∈ α ∧ ∀ i ∈ x, x ∈ D ‘ i) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = diagonalIntersection (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_diagonalIntersection]

/-- Cumulative intersection `⋂_{j ≤ i} D(j)` inside `α`. -/
noncomputable def cumulativeIntersection (D α i : V) : V :=
  sep α (fun x ↦ ∀ j ∈ succ i, x ∈ D ‘ j) (by zdef)

@[simp] theorem mem_cumulativeIntersection {D α i x : V} :
    x ∈ cumulativeIntersection D α i ↔ x ∈ α ∧ ∀ j ∈ succ i, x ∈ D ‘ j := mem_sep_iff

instance cumulativeIntersection.definable : ℒₛₑₜ-function₃[V] cumulativeIntersection := by
  have hd : ℒₛₑₜ-relation₄[V] (fun S D α i ↦
      ∀ x, x ∈ S ↔ x ∈ α ∧ ∀ j ∈ succ i, x ∈ D ‘ j) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = cumulativeIntersection (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_cumulativeIntersection]

theorem diagonalIntersection_congr_above {D E α : V} (hα : IsOrdinal α)
    (h : ∀ i ∈ α, ∀ x ∈ α, i ∈ x → (x ∈ D ‘ i ↔ x ∈ E ‘ i)) :
    diagonalIntersection D α = diagonalIntersection E α := mem_ext fun x ↦ by
  simp only [mem_diagonalIntersection]
  exact ⟨fun hx ↦ ⟨hx.1, fun i hi ↦ (h i (hα.transitive x hx.1 i hi) x hx.1 hi).mp (hx.2 i hi)⟩,
    fun hx ↦ ⟨hx.1, fun i hi ↦ (h i (hα.transitive x hx.1 i hi) x hx.1 hi).mpr (hx.2 i hi)⟩⟩

theorem diagonalIntersection_trim {D E α : V} (hα : IsOrdinal α)
    (hE : ∀ i ∈ α, E ‘ i = (D ‘ i) \ succ i) :
    diagonalIntersection E α = diagonalIntersection D α :=
  diagonalIntersection_congr_above hα fun i hi x hx hix ↦ by
    rw [hE i hi, mem_sdiff_iff]
    refine and_iff_left fun hm ↦ ?_
    rcases mem_succ_iff.mp hm with rfl | hm
    · exact mem_irrefl x hix
    · exact mem_irrefl x ((hα.of_mem hx).transitive i hix x hm)

theorem diagonalIntersection_iff_padded {D α x : V} (hα : IsOrdinal α) :
    x ∈ diagonalIntersection D α ↔ x ∈ α ∧ ∀ i ∈ α, x ∈ (D ‘ i) ∪ succ i := by
  constructor
  · intro hx
    obtain ⟨hx, hall⟩ := mem_diagonalIntersection.mp hx
    refine ⟨hx, fun i hi ↦ ?_⟩
    have : IsOrdinal x := hα.of_mem hx
    have : IsOrdinal i := hα.of_mem hi
    rcases IsOrdinal.mem_trichotomy i x with h | h | h
    · exact mem_union_iff.mpr (Or.inl (hall i h))
    · exact mem_union_iff.mpr (Or.inr (mem_succ_iff.mpr (Or.inl h.symm)))
    · exact mem_union_iff.mpr (Or.inr (mem_succ_iff.mpr (Or.inr h)))
  · rintro ⟨hx, hall⟩
    refine mem_diagonalIntersection.mpr ⟨hx, fun i hi ↦ ?_⟩
    rcases mem_union_iff.mp (hall i (hα.transitive x hx i hi)) with hm | hm
    · exact hm
    · rcases mem_succ_iff.mp hm with rfl | hm
      · exact (mem_irrefl x hi).elim
      · exact (mem_irrefl x ((hα.of_mem hx).transitive i hi x hm)).elim

theorem diagonalIntersection_eq_padded_intersection {D E α : V} (hα : IsOrdinal α)
    (hE : E ∈ (℘ α) ^ α) (hVal : ∀ i ∈ α, E ‘ i = (D ‘ i) ∪ succ i) :
    diagonalIntersection D α = intersectionWithin α (range E) := mem_ext fun x ↦ by
  rw [diagonalIntersection_iff_padded hα, mem_intersectionWithin]
  refine ⟨fun ⟨hx, hall⟩ ↦ ⟨hx, fun _ hC ↦ ?_⟩,
    fun ⟨hx, hall⟩ ↦ ⟨hx, fun i hi ↦ hVal i hi ▸ hall _ (value_mem_range hE hi)⟩⟩
  obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
  have hi := (mem_of_mem_functions hE hiC).1
  exact ((hVal i hi).symm.trans (value_eq_of_kpair_mem hE hiC)) ▸ hall i hi

theorem diagonalIntersection_cumulative {D E α : V} (hα : IsOrdinal α)
    (hE : ∀ i ∈ α, E ‘ i = cumulativeIntersection D α i) :
    diagonalIntersection E α = diagonalIntersection D α := mem_ext fun x ↦ by
  constructor
  · intro hx
    obtain ⟨hx, hall⟩ := mem_diagonalIntersection.mp hx
    refine mem_diagonalIntersection.mpr ⟨hx, fun i hi ↦ ?_⟩
    have hm := hall i hi
    rw [hE i (hα.transitive x hx i hi)] at hm
    exact (mem_cumulativeIntersection.mp hm).2 i (mem_succ_self i)
  · intro hx
    obtain ⟨hx, hall⟩ := mem_diagonalIntersection.mp hx
    refine mem_diagonalIntersection.mpr ⟨hx, fun i hi ↦ ?_⟩
    rw [hE i (hα.transitive x hx i hi)]
    refine mem_cumulativeIntersection.mpr ⟨hx, fun j hj ↦ hall j ?_⟩
    exact (mem_succ_iff.mp hj).elim (fun he ↦ he ▸ hi) ((hα.of_mem hx).transitive i hi j)

theorem diagonalIntersection_closed {D α : V} (hα : IsOrdinal α)
    (hD : ∀ i ∈ α, IsClosedInOrdinal (D ‘ i) α) :
    IsClosedInOrdinal (diagonalIntersection D α) α :=
  ⟨hα, fun _ hx ↦ (mem_diagonalIntersection.mp hx).1, fun δ hδ hlim ↦
    mem_diagonalIntersection.mpr ⟨hδ, fun i hi ↦
      (hD i (hα.transitive δ hδ i hi)).2.2 δ hδ
        (hlim.of_eventually_subset hi fun _ hy _ hiy ↦ (mem_diagonalIntersection.mp hy).2 i hiy)⟩⟩

/-- Dual ideal `{A ⊆ X | X \ A ∈ F}` of a filter `F` on `X`. -/
noncomputable def dualSetIdeal (F X : V) : V :=
  sep (℘ X) (fun A ↦ X \ A ∈ F) (by zdef)

@[simp] theorem mem_dualSetIdeal {A F X : V} :
    A ∈ dualSetIdeal F X ↔ A ⊆ X ∧ X \ A ∈ F := by
  simp only [dualSetIdeal, mem_sep_iff, mem_power_iff]

instance dualSetIdeal.definable : ℒₛₑₜ-function₂[V] dualSetIdeal := by
  have hd : ℒₛₑₜ-relation₃[V] (fun I F X ↦ ∀ A, A ∈ I ↔ A ⊆ X ∧ X \ A ∈ F) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = dualSetIdeal (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_dualSetIdeal]

theorem IsFilterOn.dual_isIdeal {F X : V} (hF : IsFilterOn F X) :
    IsIdealOn (dualSetIdeal F X) X := by
  refine ⟨fun _ hA ↦ (mem_dualSetIdeal.mp hA).1,
    mem_dualSetIdeal.mpr (by simpa using And.intro (show (∅ : V) ⊆ X by simp) hF.space_mem),
    fun h ↦ hF.empty_not_mem ?_, fun A hA B hB ↦ ?_, fun _ hA B hBA ↦ ?_⟩
  · have he : X \ X = ∅ := by ext x; simp only [mem_sdiff_iff, not_mem_empty]; tauto
    exact he ▸ (mem_dualSetIdeal.mp h).2
  · obtain ⟨hA, hAc⟩ := mem_dualSetIdeal.mp hA
    obtain ⟨hB, hBc⟩ := mem_dualSetIdeal.mp hB
    have he : X \ (A ∪ B) = (X \ A) ∩ (X \ B) := by
      ext x; simp only [mem_sdiff_iff, mem_union_iff, mem_inter_iff]; tauto
    exact mem_dualSetIdeal.mpr ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hA x) (hB x),
      he.symm ▸ hF.inter_mem _ hAc _ hBc⟩
  · obtain ⟨hA, hAc⟩ := mem_dualSetIdeal.mp hA
    exact mem_dualSetIdeal.mpr ⟨subset_trans hBA hA, hF.upward _ hAc _
      (fun x hx ↦ mem_sdiff_iff.mpr ⟨(mem_sdiff_iff.mp hx).1, fun hb ↦
        (mem_sdiff_iff.mp hx).2 (hBA x hb)⟩)
      fun _ hx ↦ (mem_sdiff_iff.mp hx).1⟩

/-- The nonstationary ideal `NS_κ` dual to the club filter on `κ`. -/
noncomputable def nonstationaryIdeal (κ : V) : V := dualSetIdeal (clubFilter κ) κ

instance nonstationaryIdeal.definable : ℒₛₑₜ-function₁[V] nonstationaryIdeal := by
  unfold nonstationaryIdeal; zdef

@[simp] theorem mem_nonstationaryIdeal {A κ : V} :
    A ∈ nonstationaryIdeal κ ↔ A ⊆ κ ∧ κ \ A ∈ clubFilter κ := mem_dualSetIdeal

theorem mem_nonstationaryIdeal_iff {A κ : V} :
    A ∈ nonstationaryIdeal κ ↔ A ⊆ κ ∧ ∃ C, IsClubInOrdinal C κ ∧ C ∩ A = ∅ := by
  rw [mem_nonstationaryIdeal]
  constructor
  · rintro ⟨hA, h⟩
    obtain ⟨_, C, hC, hCA⟩ := mem_clubFilter.mp h
    refine ⟨hA, C, hC, ?_⟩
    ext x; simp only [not_mem_empty, iff_false]
    exact fun hx ↦ (mem_sdiff_iff.mp (hCA x (mem_inter_iff.mp hx).1)).2 (mem_inter_iff.mp hx).2
  · rintro ⟨hA, C, hC, hDis⟩
    refine ⟨hA, mem_clubFilter.mpr ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, C, hC, fun x hx ↦
      mem_sdiff_iff.mpr ⟨hC.1.2.1 x hx, fun hxa ↦
        not_mem_empty (hDis ▸ mem_inter_iff.mpr ⟨hx, hxa⟩)⟩⟩⟩

theorem nonstationary_iff_not_stationary {A κ : V} (hκ : IsOrdinal κ) (hA : A ⊆ κ) :
    A ∈ nonstationaryIdeal κ ↔ ¬ IsStationaryInOrdinal A κ := by
  rw [mem_nonstationaryIdeal_iff]
  constructor
  · rintro ⟨_, C, hC, hd⟩ hs
    obtain ⟨x, hx⟩ := hs.2.2 C hC
    exact not_mem_empty (hd ▸ mem_inter_iff.mpr ⟨(mem_inter_iff.mp hx).2, (mem_inter_iff.mp hx).1⟩)
  · intro hn
    have he : ∃ C, IsClubInOrdinal C κ ∧ ¬ IsNonempty (A ∩ C) := by
      by_contra h; push Not at h; exact hn ⟨hκ, hA, h⟩
    obtain ⟨C, hC, he⟩ := he
    refine ⟨hA, C, hC, ?_⟩
    ext x; simp only [not_mem_empty, iff_false]
    exact fun hx ↦ he ⟨x, mem_inter_iff.mpr ⟨(mem_inter_iff.mp hx).2, (mem_inter_iff.mp hx).1⟩⟩

/-- Diagonal union `∇_{i < α} D(i) = {x ∈ α | ∃ i ∈ x, x ∈ D(i)}`. -/
noncomputable def diagonalUnion (D α : V) : V :=
  sep α (fun x ↦ ∃ i ∈ x, x ∈ D ‘ i) (by zdef)

@[simp] theorem mem_diagonalUnion {D α x : V} :
    x ∈ diagonalUnion D α ↔ x ∈ α ∧ ∃ i ∈ x, x ∈ D ‘ i := mem_sep_iff

instance diagonalUnion.definable : ℒₛₑₜ-function₂[V] diagonalUnion := by
  have hd : ℒₛₑₜ-relation₃[V] (fun U D α ↦ ∀ x, x ∈ U ↔ x ∈ α ∧ ∃ i ∈ x, x ∈ D ‘ i) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = diagonalUnion (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_diagonalUnion]

theorem compl_diagonalUnion {D E α : V} (hα : IsOrdinal α)
    (hE : ∀ i ∈ α, E ‘ i = α \ (D ‘ i)) :
    α \ diagonalUnion D α = diagonalIntersection E α := by
  ext x
  simp only [mem_sdiff_iff, mem_diagonalUnion, mem_diagonalIntersection]
  refine ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, fun i hi ↦ ?_⟩, fun ⟨hx, hall⟩ ↦ ⟨hx, fun ⟨_, i, hi, hm⟩ ↦ ?_⟩⟩
  · rw [hE i (hα.transitive x hx i hi)]
    exact mem_sdiff_iff.mpr ⟨hx, fun hm ↦ hn ⟨hx, i, hi, hm⟩⟩
  · have hh := hall i hi
    rw [hE i (hα.transitive x hx i hi)] at hh
    exact (mem_sdiff_iff.mp hh).2 hm

/-- `f : S → κ` is regressive (`f(x) < x` for all `x ∈ S`). -/
def IsRegressiveOn (f S κ : V) : Prop :=
  f ∈ κ ^ S ∧ ∀ x ∈ S, f ‘ x ∈ x

instance IsRegressiveOn.definable : ℒₛₑₜ-relation₃[V] IsRegressiveOn := by
  unfold IsRegressiveOn; zdef

/-- Level set `{x ∈ S | f(x) = β}`. -/
noncomputable def functionLevelSet (f S β : V) : V :=
  sep S (fun x ↦ f ‘ x = β) (by zdef)

@[simp] theorem mem_functionLevelSet {f S β x : V} :
    x ∈ functionLevelSet f S β ↔ x ∈ S ∧ f ‘ x = β := mem_sep_iff

instance functionLevelSet.definable : ℒₛₑₜ-function₃[V] functionLevelSet := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A f S β ↦ ∀ x, x ∈ A ↔ x ∈ S ∧ f ‘ x = β) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = functionLevelSet (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_functionLevelSet]

theorem IsRegressiveOn.zero_not_mem {f S κ : V} (hf : IsRegressiveOn f S κ) : (0 : V) ∉ S :=
  fun h0 ↦ by
    have h := hf.2 0 h0
    simp [zero_def] at h

end ClubZ

/-! ### Club intersections, completeness, normality, quotient, and Fodor's lemma over `ZF` -/

section ClubZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Regularity bounds every internally indexed family of length `< κ` (in `ZF`). -/
theorem IsRegular.sup_range_mem {κ β f : V} (hreg : IsRegular κ) (hκ : IsCardinal κ)
    (hω : (ω : V) ⊆ κ) (hβ : β ∈ κ) (hf : f ∈ κ ^ β) : ⋃ˢ range f ∈ κ := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  have hSub : ⋃ˢ range f ⊆ κ := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive y (range_subset_of_mem_function hf y hy) x hxy
  have : IsOrdinal κ := hκ.1
  have : IsOrdinal (⋃ˢ range f) :=
    IsOrdinal.sUnion fun y hy ↦ hκ.1.of_mem (range_subset_of_mem_function hf y hy)
  rcases IsOrdinal.subset_iff.mp hSub with he | hm
  · exact (not_isCofinal_range_of_mem_cofinality hlim
      (show β ∈ cofinality κ from hreg.symm ▸ hβ) hf ⟨range_subset_of_mem_function hf, he⟩).elim
  · exact hm

theorem IsClosedInOrdinal.shortIncreasingSuprema {A κ : V} (hA : IsClosedInOrdinal A κ)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ⊆ κ) :
    IsClosedUnderShortIncreasingSuprema A κ := by
  refine ⟨hA.2.1, fun β hβ hβne f hf ↦ ?_⟩
  have hfκ := mem_function_of_mem_function_of_subset hf.1 hA.2.1
  refine hA.sup_mem (range_subset_of_mem_function hf.1) ?_ (hreg.sup_range_mem hκ hω hβ hfκ)
  have hβe : β ≠ ∅ := by simpa [zero_def] using hβne
  obtain ⟨i, hi⟩ := ne_empty_iff_isNonempty.mp hβe
  exact ⟨f ‘ i, value_mem_range hf.1 hi⟩

theorem IsClosedUnderShortIncreasingSuprema.closed {A κ : V}
    (hA : IsClosedUnderShortIncreasingSuprema A κ) (hκ : IsOrdinal κ) :
    IsClosedInOrdinal A κ := by
  refine ⟨hκ, hA.1, fun δ hδ hLim ↦ ?_⟩
  let H := A ∩ δ
  have hHδ : H ⊆ δ := fun _ hx ↦ (mem_inter_iff.mp hx).2
  have hHA : H ⊆ A := fun _ hx ↦ (mem_inter_iff.mp hx).1
  have : IsOrdinal δ := hLim.1
  have hwo : IsWellOrderOn (memRelOn H) H := wellOrderOn_memRelOn_subset hHδ
  let β := wellOrderTypeVal (memRelOn H) H hwo
  obtain ⟨hβord, f, hf⟩ := wellOrderTypeVal_spec (memRelOn H) H hwo
  have hβδ : β ⊆ δ := wellOrderTypeVal_memRelOn_subset_subset hHδ
  have hβκ : β ∈ κ :=
    (IsOrdinal.subset_iff.mp hβδ).elim (fun he ↦ he.symm ▸ hδ) (hκ.transitive δ hδ β)
  have hβne : β ≠ 0 := fun he ↦ by
    have hRange : range f = ∅ := mem_ext fun y ↦
      ⟨fun hy ↦ by
        obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
        have hi : i ∈ β := (mem_of_mem_functions hf.1 hiy).1
        simp [he, zero_def] at hi,
       fun hy ↦ (not_mem_empty hy).elim⟩
    have hHempty : H = ∅ := hf.2.2.1.symm.trans hRange
    exact hLim.2.1 (by simpa [H, hHempty, zero_def] using hLim.2.2.symm)
  have hfInc : IsStrictIncreasingFunction f β A :=
    ⟨mem_function_of_mem_function_of_subset hf.1 hHA, fun i hi j hj hij ↦
      (kpair_mem_memRelOn_iff.mp ((hf.2.2.2 i hi j hj).mp
        (kpair_mem_memRelOn_iff.mpr ⟨hi, hj, hij⟩))).2.2⟩
  have hRangeEq : ⋃ˢ range f = δ := hf.2.2.1.symm ▸ hLim.2.2
  exact hRangeEq ▸ hA.2 β hβκ hβne f hfInc

theorem closedInOrdinal_iff_shortIncreasingSuprema {A κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ⊆ κ) :
    IsClosedInOrdinal A κ ↔ IsClosedUnderShortIncreasingSuprema A κ :=
  ⟨fun hA ↦ hA.shortIncreasingSuprema hκ hreg hω, fun hA ↦ hA.closed hκ.1⟩

/-- Bounded definable `ω`-iteration constructed by ordinal recursion. -/
theorem exists_bounded_omega_iteration (F : V → V) (hDef : ℒₛₑₜ-function₁[V] F)
    {X x : V} (hx : x ∈ X) (hF : ∀ y ∈ X, F y ∈ X) :
    ∃ f ∈ X ^ (ω : V), f ‘ 0 = x ∧ ∀ n ∈ (ω : V), f ‘ (succ n) = F (f ‘ n) := by
  classical
  have : ℒₛₑₜ-function₁[V] F := hDef
  let step : V → V := fun r ↦ if domain r = ∅ then x else F (r ‘ (⋃ˢ domain r))
  have hStepDef : ℒₛₑₜ-function₁[V] step := by
    have hd : ℒₛₑₜ-relation[V] (fun y r ↦
        (domain r = ∅ ∧ y = x) ∨ (domain r ≠ ∅ ∧ y = F (r ‘ (⋃ˢ domain r)))) := by zdef
    refine hd.of_iff fun v ↦ ?_
    change v 0 = step (v 1) ↔ _
    by_cases h0 : domain (v 1) = ∅ <;> simp [step, h0]
  let T : V → V := Replacement.transfiniteRec step hStepDef
  have hTdef : ℒₛₑₜ-function₁[V] T := Replacement.transfiniteRec_definable hStepDef
  have hPairDef : ℒₛₑₜ-function₁[V] (fun β ↦ ⟨β, T β⟩ₖ) := by zdef
  have hDomRepl : ∀ α : V, domain (repl (fun β ↦ ⟨β, T β⟩ₖ) hPairDef α) = α := fun α ↦ by
    ext a
    simp only [mem_domain_iff, repl_spec]
    exact ⟨fun ⟨_, _, hβα, hEq⟩ ↦ (kpair_inj hEq).1 ▸ hβα, fun ha ↦ ⟨T a, a, ha, rfl⟩⟩
  have hT0 : T 0 = x := by
    have hspec := Replacement.transfiniteRec_spec step hStepDef ⟨(0 : V), IsOrdinal.zero⟩
    change T 0 = step (repl (fun β ↦ ⟨β, T β⟩ₖ) hPairDef (0 : V)) at hspec
    rw [hspec]
    have h0 : domain (repl (fun β ↦ ⟨β, T β⟩ₖ) hPairDef (0 : V)) = ∅ := by rw [hDomRepl, zero_def]
    simp [step, h0]
  have hTS (n : V) (hn : n ∈ (ω : V)) : T (succ n) = F (T n) := by
    have hOrd : IsOrdinal n := IsOrdinal.of_mem hn
    have hspec := Replacement.transfiniteRec_spec step hStepDef ⟨succ n, IsOrdinal.succ⟩
    change T (succ n) = step (repl (fun β ↦ ⟨β, T β⟩ₖ) hPairDef (succ n)) at hspec
    rw [hspec]
    let r := repl (fun β ↦ ⟨β, T β⟩ₖ) hPairDef (succ n)
    have hDom : domain r = succ n := hDomRepl (succ n)
    have hNe : domain r ≠ ∅ := by
      rw [hDom]; exact ne_empty_iff_isNonempty.mpr ⟨n, mem_succ_self n⟩
    have hSUnion : ⋃ˢ domain r = n := by
      rw [hDom]; ext a; simp only [mem_sUnion_iff, mem_succ_iff]
      exact ⟨fun ⟨y, hy, hay⟩ ↦ hy.elim (fun he ↦ he ▸ hay) (fun hyn ↦ hOrd.transitive y hyn a hay),
        fun ha ↦ ⟨n, Or.inl rfl, ha⟩⟩
    have hrMem : r ∈ (range r) ^ (succ n) := mem_function.intro
      (fun p hp ↦ by
        obtain ⟨β, hβ, rfl⟩ := (repl_spec hPairDef).mp hp
        exact kpair_mem_iff.mpr ⟨hβ, mem_range_iff.mpr ⟨β, hp⟩⟩)
      (fun β hβ ↦ ⟨T β, (repl_spec hPairDef).mpr ⟨β, hβ, rfl⟩, fun _ hw ↦ by
        obtain ⟨_, _, hEq⟩ := (repl_spec hPairDef).mp hw
        obtain ⟨rfl, rfl⟩ := kpair_inj hEq; rfl⟩)
    have hVal : r ‘ n = T n :=
      value_eq_of_kpair_mem hrMem ((repl_spec hPairDef).mpr ⟨n, mem_succ_self n, rfl⟩)
    simp [step, r, hNe, hSUnion, hVal]
  have hInv : ∀ n ∈ (ω : V), T n ∈ X := naturalNumber_induction (P := fun n ↦ T n ∈ X) (by zdef)
    (hT0.symm ▸ hx) fun n hn ih ↦ (hTS n hn).symm ▸ hF _ ih
  let f := graphOfDefinable (ω : V) X T hTdef
  have hf : f ∈ X ^ (ω : V) := graphOfDefinable_mem_function hTdef hInv
  have hv (n : V) (hn : n ∈ (ω : V)) : f ‘ n = T n :=
    value_eq_of_kpair_mem hf (kpair_mem_graphOfDefinable_iff.mpr ⟨hn, hInv n hn, rfl⟩)
  exact ⟨f, hf, (hv 0 zero_mem_ω).trans hT0, fun n hn ↦
    (hv (succ n) (ω_succ_closed hn)).trans ((hTS n hn).trans (congrArg F (hv n hn).symm))⟩

theorem exists_clubAlternatingSequence {C D κ x : V}
    (hC : IsUnboundedInOrdinal C κ) (hD : IsUnboundedInOrdinal D κ) (hx : x ∈ κ) :
    ∃ f ∈ κ ^ (ω : V), f ‘ 0 = x ∧ ∀ n ∈ (ω : V),
      f ‘ (succ n) = clubAlternatingStep C D (f ‘ n) :=
  exists_bounded_omega_iteration (clubAlternatingStep C D) (by zdef) hx fun _ hy ↦
    hD.2.1 _ (hD.next_spec (hC.2.1 _ (hC.next_spec hy).1)).1

theorem IsClubInOrdinal.inter_above {C D κ x : V} (hC : IsClubInOrdinal C κ)
    (hD : IsClubInOrdinal D κ) (hκ : IsCardinal κ) (hreg : IsRegular κ)
    (hω : (ω : V) ∈ κ) (hx : x ∈ κ) : ∃ δ ∈ C ∩ D, x ∈ δ := by
  obtain ⟨f, hf, hf0, hfs⟩ := exists_clubAlternatingSequence hC.2 hD.2 hx
  let δ := ⋃ˢ range f
  have hδκ : δ ∈ κ := hreg.sup_range_mem hκ (hκ.1.transitive _ hω) hω hf
  have hδord := hκ.1.of_mem hδκ
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hcn (n : V) (hn : n ∈ (ω : V)) := hC.2.next_spec (hfn n hn)
  have hdn (n : V) (hn : n ∈ (ω : V)) := hD.2.next_spec (hC.1.2.1 _ (hcn n hn).1)
  have hcs (n : V) (hn : n ∈ (ω : V)) : nextClubPoint C (f ‘ n) ∈ f ‘ (succ n) := by
    rw [hfs n hn]; exact (hdn n hn).2
  have hGrow (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ f ‘ (succ n) :=
    (hκ.1.of_mem (hfn (succ n) (ω_succ_closed hn))).transitive _ (hcs n hn) _ (hcn n hn).2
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
          (hκ.1.of_mem (hC.1.2.1 _ (hcn n hn).1)).transitive _ (hcn n hn).2 z hzy⟩)⟩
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
          (hκ.1.of_mem (hfn (succ n) (ω_succ_closed hn))).transitive _ (hGrow n hn) z hzy⟩)⟩
  exact ⟨δ, mem_inter_iff.mpr ⟨hC.1.2.2 δ hδκ hLimC, hD.1.2.2 δ hδκ hLimD⟩, hxδ⟩

theorem IsClubInOrdinal.inter {C D κ : V} (hC : IsClubInOrdinal C κ)
    (hD : IsClubInOrdinal D κ) (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsClubInOrdinal (C ∩ D) κ :=
  ⟨hC.1.inter hD.1, hκ.1, (hC.1.inter hD.1).2.1, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact hκ.1.transitive y (hC.1.2.1 y (mem_inter_iff.mp hy).1) x hxy)
    (fun x hx ↦ by
      obtain ⟨δ, hδ, hxδ⟩ := hC.inter_above hD hκ hreg hω hx
      exact mem_sUnion_iff.mpr ⟨δ, hδ, hxδ⟩)⟩

theorem clubFilter_isFilter {κ : V} (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsFilterOn (clubFilter κ) κ := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  refine ⟨fun _ hA ↦ (mem_clubFilter.mp hA).1, hlim.club_self.mem_clubFilter, fun he ↦ ?_,
    fun _ hA _ hB ↦ ?_, fun _ hA _ hAB hBκ ↦ ?_⟩
  · obtain ⟨_, C, hC, hCE⟩ := mem_clubFilter.mp he
    obtain ⟨y, hy, _⟩ := mem_sUnion_iff.mp (hC.2.2.2.symm ▸ hω)
    exact not_mem_empty (hCE y hy)
  · obtain ⟨hAκ, C, hC, hCA⟩ := mem_clubFilter.mp hA
    obtain ⟨_, D, hD, hDB⟩ := mem_clubFilter.mp hB
    exact mem_clubFilter.mpr ⟨fun x hx ↦ hAκ x (mem_inter_iff.mp hx).1,
      C ∩ D, hC.inter hD hκ hreg hω, fun x hx ↦
        mem_inter_iff.mpr ⟨hCA x (mem_inter_iff.mp hx).1, hDB x (mem_inter_iff.mp hx).2⟩⟩
  · obtain ⟨_, C, hC, hCA⟩ := mem_clubFilter.mp hA
    exact mem_clubFilter.mpr ⟨hBκ, C, hC, subset_trans hCA hAB⟩

theorem ordinalClubs_finiteIntersectionProperty {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    HasFiniteIntersectionProperty (ordinalClubs κ) := fun H hH hFin hNe ↦
  (clubFilter_isFilter hκ hreg hω).finiteIntersectionProperty H
    (fun C hC ↦ (mem_ordinalClubs.mp (hH C hC)).mem_clubFilter) hFin hNe

theorem clubFilter_eq_generatedFilter {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    clubFilter κ = generatedFilter (ordinalClubs κ) κ := by
  have hSub : ∀ C ∈ ordinalClubs κ, C ⊆ κ := fun _ hC ↦ (mem_ordinalClubs.mp hC).1.2.1
  have hGen := generatedFilter_isFilterOn (S := ordinalClubs κ) ⟨ω, hω⟩ hSub
    (ordinalClubs_finiteIntersectionProperty hκ hreg hω)
  exact subset_antisymm
    (clubFilter_least hGen fun C hC ↦ subset_generatedFilter hSub C (mem_ordinalClubs.mpr hC))
    (generatedFilter_minimal (clubFilter_isFilter hκ hreg hω)
      fun _ hC ↦ (mem_ordinalClubs.mp hC).mem_clubFilter)

theorem exists_small_ordinal_enumeration {H κ : V} (hκ : IsOrdinal κ) (hSmall : H <# κ) :
    ∃ α ∈ κ, ∃ e : V, Bijective e α H := by
  obtain ⟨g, hg, hgInj⟩ := hSmall.1
  let Y := range g
  have hY : Y ⊆ κ := range_subset_of_mem_function hg
  have : IsOrdinal κ := hκ
  have hwo := wellOrderOn_memRelOn_subset hY
  let α := wellOrderTypeVal (memRelOn Y) Y hwo
  obtain ⟨hαord, f, hf⟩ := wellOrderTypeVal_spec (memRelOn Y) Y hwo
  have hακ : α ⊆ κ := wellOrderTypeVal_memRelOn_subset_subset hY
  have hαH : α ≋ H := (CardEQ.of_bijective hf.bijective).trans
    (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hg, hgInj, rfl⟩).symm
  have hαmem : α ∈ κ := by
    have : IsOrdinal α := hαord
    rcases IsOrdinal.subset_iff.mp hακ with he | hm
    · exact (hSmall.2 (he ▸ hαH.le)).elim
    · exact hm
  obtain ⟨e, he⟩ := hαH.exists_bijective
  exact ⟨α, hαmem, e, he⟩

noncomputable def clubFamilyNextValues (D α κ x : V) : V :=
  sep κ (fun y ↦ ∃ i ∈ α, y = nextClubPoint (D ‘ i) x) (by zdef)

@[simp] theorem mem_clubFamilyNextValues {D α κ x y : V} :
    y ∈ clubFamilyNextValues D α κ x ↔ y ∈ κ ∧ ∃ i ∈ α, y = nextClubPoint (D ‘ i) x := mem_sep_iff

instance clubFamilyNextValues.definable : ℒₛₑₜ-function₄[V] clubFamilyNextValues := by
  have hd : ℒₛₑₜ-relation₅[V] (fun H D α κ x ↦
      ∀ y, y ∈ H ↔ y ∈ κ ∧ ∃ i ∈ α, y = nextClubPoint (D ‘ i) x) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = clubFamilyNextValues (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_clubFamilyNextValues]

noncomputable def clubFamilyStep (D α κ x : V) : V :=
  succ (⋃ˢ (insert x (clubFamilyNextValues D α κ x)))

instance clubFamilyStep.definable : ℒₛₑₜ-function₄[V] clubFamilyStep := by
  unfold clubFamilyStep
  exact Language.DefinableFunction₁.comp (F := succ)
    (Language.DefinableFunction₁.comp (F := sUnion)
      (Language.DefinableFunction₂.comp (F := insert) (by zdef)
        (Language.DefinableFunction₄.comp (F := clubFamilyNextValues)
          (by zdef) (by zdef) (by zdef) (by zdef))))

theorem clubFamilyStep_spec {D α κ x : V} (hκ : IsCardinal κ) (hreg : IsRegular κ)
    (hω : (ω : V) ⊆ κ) (hα : α ∈ κ) (hx : x ∈ κ)
    (hD : ∀ i ∈ α, IsUnboundedInOrdinal (D ‘ i) κ) :
    clubFamilyStep D α κ x ∈ κ ∧ x ∈ clubFamilyStep D α κ x ∧
      ∀ i ∈ α, nextClubPoint (D ‘ i) x ∈ clubFamilyStep D α κ x := by
  have hNext (i : V) (hi : i ∈ α) : nextClubPoint (D ‘ i) x ∈ κ :=
    (hD i hi).2.1 _ ((hD i hi).next_spec hx).1
  have hgDef : ℒₛₑₜ-function₁[V] (fun i ↦ nextClubPoint (D ‘ i) x) := by zdef
  let g := graphOfDefinable α κ (fun i ↦ nextClubPoint (D ‘ i) x) hgDef
  have hg : g ∈ κ ^ α := graphOfDefinable_mem_function hgDef hNext
  have hv (i : V) (hi : i ∈ α) : g ‘ i = nextClubPoint (D ‘ i) x :=
    value_eq_of_kpair_mem hg (kpair_mem_graphOfDefinable_iff.mpr ⟨hi, hNext i hi, rfl⟩)
  have hr : range g = clubFamilyNextValues D α κ x := mem_ext fun y ↦
    ⟨fun hy ↦ by
      obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
      have hi := (mem_of_mem_functions hg hiy).1
      exact mem_clubFamilyNextValues.mpr ⟨range_subset_of_mem_function hg y hy,
        i, hi, (value_eq_of_kpair_mem hg hiy).symm.trans (hv i hi)⟩,
     fun hy ↦ by
      obtain ⟨_, i, hi, he⟩ := mem_clubFamilyNextValues.mp hy
      exact ((hv i hi).trans he.symm) ▸ value_mem_range hg hi⟩
  have hSup : ⋃ˢ clubFamilyNextValues D α κ x ∈ κ := hr ▸ hreg.sup_range_mem hκ hω hα hg
  have hU : ⋃ˢ insert x (clubFamilyNextValues D α κ x) ∈ κ := by
    have he : ⋃ˢ insert x (clubFamilyNextValues D α κ x) = x ∪ ⋃ˢ clubFamilyNextValues D α κ x := by
      ext y; simp only [mem_sUnion_iff, mem_insert, mem_union_iff]; aesop
    have : IsOrdinal x := hκ.1.of_mem hx
    have : IsOrdinal (⋃ˢ clubFamilyNextValues D α κ x) := hκ.1.of_mem hSup
    rw [he]
    rcases IsOrdinal.subset_or_supset x (⋃ˢ clubFamilyNextValues D α κ x) with hs | hs
    · exact (union_eq_iff_left.mpr hs).symm ▸ hSup
    · exact (union_eq_iff_right.mpr hs).symm ▸ hx
  have hUord : IsOrdinal (⋃ˢ insert x (clubFamilyNextValues D α κ x)) := hκ.1.of_mem hU
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  refine ⟨hlim.succ_mem hU, ?_, fun i hi ↦ ?_⟩
  · have : IsOrdinal x := hκ.1.of_mem hx
    exact (IsOrdinal.subset_iff.mp (subset_sUnion_of_mem (mem_insert.mpr (Or.inl rfl)))).elim
      (fun he ↦ mem_succ_iff.mpr (Or.inl he)) (fun hm ↦ mem_succ_iff.mpr (Or.inr hm))
  · have hm : nextClubPoint (D ‘ i) x ∈ insert x (clubFamilyNextValues D α κ x) :=
      mem_insert.mpr (Or.inr (mem_clubFamilyNextValues.mpr ⟨hNext i hi, i, hi, rfl⟩))
    have : IsOrdinal (nextClubPoint (D ‘ i) x) := hκ.1.of_mem (hNext i hi)
    exact (IsOrdinal.subset_iff.mp (subset_sUnion_of_mem hm)).elim
      (fun he ↦ mem_succ_iff.mpr (Or.inl he)) (fun hm' ↦ mem_succ_iff.mpr (Or.inr hm'))

theorem club_indexed_intersection_above {D α κ x : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) (hα : α ∈ κ)
    (hD : D ∈ (℘ κ) ^ α) (hClubs : ∀ i ∈ α, IsClubInOrdinal (D ‘ i) κ) (hx : x ∈ κ) :
    ∃ δ ∈ intersectionWithin κ (range D), x ∈ δ := by
  have hStep (y : V) (hy : y ∈ κ) := clubFamilyStep_spec hκ hreg (hκ.1.transitive _ hω)
    hα hy fun i hi ↦ (hClubs i hi).2
  obtain ⟨f, hf, hf0, hfs⟩ := exists_bounded_omega_iteration (clubFamilyStep D α κ)
    (Language.DefinableFunction₄.comp (F := clubFamilyStep)
      (by zdef) (by zdef) (by zdef) (by zdef)) hx fun y hy ↦ (hStep y hy).1
  let δ := ⋃ˢ range f
  have hδκ : δ ∈ κ := hreg.sup_range_mem hκ (hκ.1.transitive _ hω) hω hf
  have hδord := hκ.1.of_mem hδκ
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
          (hκ.1.of_mem ((hClubs i hi).1.2.1 _ hc.1)).transitive _ hc.2 z hzy⟩)⟩
  refine ⟨δ, mem_intersectionWithin.mpr ⟨hδκ, fun C hC ↦ ?_⟩, hxδ⟩
  obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
  exact value_eq_of_kpair_mem hD hiC ▸ hIn i (mem_of_mem_functions hD hiC).1

theorem club_indexed_intersection {D α κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) (hα : α ∈ κ)
    (hD : D ∈ (℘ κ) ^ α) (hClubs : ∀ i ∈ α, IsClubInOrdinal (D ‘ i) κ) :
    IsClubInOrdinal (intersectionWithin κ (range D)) κ := by
  have hClosed := closedInOrdinal_intersectionWithin hκ.1 (H := range D) fun C hC ↦ by
    obtain ⟨i, hiC⟩ := mem_range_iff.mp hC
    exact value_eq_of_kpair_mem hD hiC ▸ (hClubs i (mem_of_mem_functions hD hiC).1).1
  exact ⟨hClosed, hκ.1, hClosed.2.1, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨δ, hδ, hxδ⟩ := mem_sUnion_iff.mp hx
      exact hκ.1.transitive δ (mem_intersectionWithin.mp hδ).1 x hxδ)
    (fun x hx ↦ by
      obtain ⟨δ, hδ, hxδ⟩ := club_indexed_intersection_above hκ hreg hω hα hD hClubs hx
      exact mem_sUnion_iff.mpr ⟨δ, hδ, hxδ⟩)⟩

/-- Any `< κ`-sized family of clubs in a regular uncountable `κ` has club intersection (in `ZF`). -/
theorem club_small_intersection {H κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hH : ∀ C ∈ H, IsClubInOrdinal C κ) (hSmall : H <# κ) :
    IsClubInOrdinal (intersectionWithin κ H) κ := by
  obtain ⟨α, hα, e, he⟩ := exists_small_ordinal_enumeration hκ.1 hSmall
  have hef : e ∈ (℘ κ) ^ α :=
    mem_function_of_mem_function_of_subset he.1 fun C hC ↦ mem_power_iff.mpr (hH C hC).1.2.1
  have hClubs : ∀ i ∈ α, IsClubInOrdinal (e ‘ i) κ := fun _ hi ↦
    hH _ (range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi))
  have hh := club_indexed_intersection hκ hreg hω hα hef hClubs
  rwa [he.2.2] at hh

theorem clubFilter_isCardinalComplete (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsCardinalCompleteFilterOn (clubFilter κ) κ κ := by
  refine ⟨clubFilter_isFilter hκ hreg hω, fun H hH hSmall ↦ ?_⟩
  obtain ⟨q, _, hChoose⟩ := hAC.exists_power_choiceFunction (℘ κ)
  have hChosen (A : V) (hA : A ∈ H) :
      IsClubInOrdinal (q ‘ (clubsWithin A κ)) κ ∧ (q ‘ (clubsWithin A κ)) ⊆ A := by
    obtain ⟨_, C, hC, hCA⟩ := mem_clubFilter.mp (hH A hA)
    exact mem_clubsWithin.mp (hChoose _
      (fun _ hD ↦ mem_power_iff.mpr (mem_clubsWithin.mp hD).1.1.2.1)
      ⟨C, mem_clubsWithin.mpr ⟨hC, hCA⟩⟩)
  have hgDef : ℒₛₑₜ-function₁[V] (fun A ↦ q ‘ (clubsWithin A κ)) := by zdef
  let g := graphOfDefinable H (℘ κ) (fun A ↦ q ‘ (clubsWithin A κ)) hgDef
  have hg : g ∈ (℘ κ) ^ H :=
    graphOfDefinable_mem_function hgDef fun A hA ↦ mem_power_iff.mpr (hChosen A hA).1.1.2.1
  have hgVal (A : V) (hA : A ∈ H) : g ‘ A = q ‘ (clubsWithin A κ) :=
    value_eq_of_kpair_mem hg
      (kpair_mem_graphOfDefinable_iff.mpr ⟨hA, mem_power_iff.mpr (hChosen A hA).1.1.2.1, rfl⟩)
  have hClubs : ∀ C ∈ range g, IsClubInOrdinal C κ := fun _ hC ↦ by
    obtain ⟨A, hAC'⟩ := mem_range_iff.mp hC
    have hA := (mem_of_mem_functions hg hAC').1
    exact ((value_eq_of_kpair_mem hg hAC').symm.trans (hgVal A hA)).symm ▸ (hChosen A hA).1
  have hle : range g ≤# H := hAC.range_cardLE hg
  have hClub := club_small_intersection hκ hreg hω hClubs
    ⟨hle.trans hSmall.1, fun hback ↦ hSmall.2 (hback.trans hle)⟩
  refine mem_clubFilter.mpr ⟨fun _ hx ↦ (mem_intersectionWithin.mp hx).1,
    intersectionWithin κ (range g), hClub, fun x hx ↦ ?_⟩
  obtain ⟨hxκ, hxAll⟩ := mem_intersectionWithin.mp hx
  refine mem_intersectionWithin.mpr ⟨hxκ, fun A hA ↦ ?_⟩
  have hxg := hxAll (g ‘ A) (value_mem_range hg hA)
  rw [hgVal A hA] at hxg
  exact (hChosen A hA).2 x hxg

theorem cumulativeIntersection_club {D κ i : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : ∀ j ∈ κ, IsClubInOrdinal (D ‘ j) κ) (hi : i ∈ κ) :
    IsClubInOrdinal (cumulativeIntersection D κ i) κ := by
  have hsi := (isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)).succ_mem hi
  have heDef : ℒₛₑₜ-function₁[V] (fun j ↦ D ‘ j) := by zdef
  let e := graphOfDefinable (succ i) (℘ κ) (fun j ↦ D ‘ j) heDef
  have he : e ∈ (℘ κ) ^ (succ i) := graphOfDefinable_mem_function heDef fun j hj ↦
    mem_power_iff.mpr (hD j (hκ.1.transitive _ hsi j hj)).1.2.1
  have heVal (j : V) (hj : j ∈ succ i) : e ‘ j = D ‘ j :=
    value_eq_of_kpair_mem he (kpair_mem_graphOfDefinable_iff.mpr
      ⟨hj, mem_power_iff.mpr (hD j (hκ.1.transitive _ hsi j hj)).1.2.1, rfl⟩)
  have hClub := club_indexed_intersection hκ hreg hω hsi he fun j hj ↦
    (heVal j hj).symm ▸ hD j (hκ.1.transitive _ hsi j hj)
  have hEq : intersectionWithin κ (range e) = cumulativeIntersection D κ i := mem_ext fun x ↦
    ⟨fun hx ↦ by
      obtain ⟨hx, hall⟩ := mem_intersectionWithin.mp hx
      exact mem_cumulativeIntersection.mpr
        ⟨hx, fun j hj ↦ heVal j hj ▸ hall _ (value_mem_range he hj)⟩,
     fun hx ↦ by
      obtain ⟨hx, hall⟩ := mem_cumulativeIntersection.mp hx
      refine mem_intersectionWithin.mpr ⟨hx, fun _ hC ↦ ?_⟩
      obtain ⟨j, hjC⟩ := mem_range_iff.mp hC
      have hj := (mem_of_mem_functions he hjC).1
      exact ((heVal j hj).symm.trans (value_eq_of_kpair_mem he hjC)) ▸ hall j hj⟩
  exact hEq ▸ hClub

noncomputable def diagonalClubStep (D κ x : V) : V :=
  nextClubPoint (cumulativeIntersection D κ x) x

instance diagonalClubStep.definable : ℒₛₑₜ-function₃[V] diagonalClubStep := by
  unfold diagonalClubStep; zdef

theorem diagonalIntersection_club_above {D κ x : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : ∀ i ∈ κ, IsClubInOrdinal (D ‘ i) κ) (hx : x ∈ κ) :
    ∃ δ ∈ diagonalIntersection D κ, x ∈ δ := by
  have hStep (y : V) (hy : y ∈ κ) := (cumulativeIntersection_club hκ hreg hω hD hy).2.next_spec hy
  have hStepκ (y : V) (hy : y ∈ κ) : diagonalClubStep D κ y ∈ κ :=
    (mem_cumulativeIntersection.mp (hStep y hy).1).1
  obtain ⟨f, hf, hf0, hfs⟩ := exists_bounded_omega_iteration (diagonalClubStep D κ)
    (by zdef) hx hStepκ
  let δ := ⋃ˢ range f
  have hδκ : δ ∈ κ := hreg.sup_range_mem hκ (hκ.1.transitive _ hω) hω hf
  have hδord := hκ.1.of_mem hδκ
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hGrow (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ f ‘ (succ n) :=
    (hfs n hn).symm ▸ (hStep _ (hfn n hn)).2
  have hfδ (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ δ :=
    mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hf (ω_succ_closed hn), hGrow n hn⟩
  have hxδ : x ∈ δ := hf0 ▸ hfδ 0 zero_mem_ω
  have hδne : δ ≠ 0 := fun he ↦ by simp [he, zero_def] at hxδ
  have hWitness (t : V) (ht : t ∈ δ) : ∃ n ∈ (ω : V), t ∈ f ‘ n := by
    obtain ⟨y, hy, hty⟩ := mem_sUnion_iff.mp ht
    obtain ⟨n, hny⟩ := mem_range_iff.mp hy
    exact ⟨n, (mem_of_mem_functions hf hny).1, (value_eq_of_kpair_mem hf hny).symm ▸ hty⟩
  refine ⟨δ, mem_diagonalIntersection.mpr ⟨hδκ, fun i hi ↦ ?_⟩, hxδ⟩
  refine (hD i (hκ.1.transitive δ hδκ i hi)).1.2.2 δ hδκ
    ⟨hδord, hδne, subset_antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)⟩
  · obtain ⟨y, hy, hzy⟩ := mem_sUnion_iff.mp hz
    exact hδord.transitive y (mem_inter_iff.mp hy).2 z hzy
  · have hw (t : V) (ht : t ∈ δ) (hit : i ⊆ t) (hzt : z ⊆ t) : z ∈ ⋃ˢ ((D ‘ i) ∩ δ) := by
      obtain ⟨n, hn, htn⟩ := hWitness t ht
      have htnord := hκ.1.of_mem (hfn n hn)
      have : IsOrdinal i := hδord.of_mem hi
      have : IsOrdinal z := hδord.of_mem hz
      have : IsOrdinal t := hδord.of_mem ht
      have hin : i ∈ f ‘ n := (IsOrdinal.subset_iff.mp hit).elim (fun he ↦ he.symm ▸ htn)
        (htnord.transitive t htn i)
      have hzn : z ∈ f ‘ n := (IsOrdinal.subset_iff.mp hzt).elim (fun he ↦ he.symm ▸ htn)
        (htnord.transitive t htn z)
      have hMember : f ‘ (succ n) ∈ D ‘ i := by
        rw [hfs n hn]
        exact (mem_cumulativeIntersection.mp (hStep _ (hfn n hn)).1).2 i
          (mem_succ_iff.mpr (Or.inr hin))
      exact mem_sUnion_iff.mpr ⟨f ‘ (succ n), mem_inter_iff.mpr ⟨hMember, hfδ _ (ω_succ_closed hn)⟩,
        (hκ.1.of_mem (hfn _ (ω_succ_closed hn))).transitive _ (hGrow n hn) z hzn⟩
    have : IsOrdinal i := hδord.of_mem hi
    have : IsOrdinal z := hδord.of_mem hz
    rcases IsOrdinal.subset_or_supset i z with hs | hs
    · exact hw z hz hs (subset_refl z)
    · exact hw i hi (subset_refl i) hs

/-- Diagonal intersections of `κ`-many clubs in a regular uncountable `κ` are club (in `ZF`). -/
theorem diagonalIntersection_club {D κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : ∀ i ∈ κ, IsClubInOrdinal (D ‘ i) κ) :
    IsClubInOrdinal (diagonalIntersection D κ) κ := by
  have hClosed := diagonalIntersection_closed hκ.1 fun i hi ↦ (hD i hi).1
  exact ⟨hClosed, hκ.1, hClosed.2.1, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨δ, hδ, hxδ⟩ := mem_sUnion_iff.mp hx
      exact hκ.1.transitive δ (hClosed.2.1 δ hδ) x hxδ)
    (fun x hx ↦ by
      obtain ⟨δ, hδ, hxδ⟩ := diagonalIntersection_club_above hκ hreg hω hD hx
      exact mem_sUnion_iff.mpr ⟨δ, hδ, hxδ⟩)⟩

theorem IsCardinalCompleteFilterOn.dual_isCardinalComplete (hAC : HasChoice V)
    {F X κ : V} (hF : IsCardinalCompleteFilterOn F X κ) :
    IsCardinalCompleteIdealOn (dualSetIdeal F X) X κ := by
  refine ⟨hF.1.dual_isIdeal, fun H hH hSmall ↦ ?_⟩
  have hgDef : ℒₛₑₜ-function₁[V] (fun A ↦ X \ A) := by zdef
  let g := graphOfDefinable H F (fun A ↦ X \ A) hgDef
  have hg : g ∈ F ^ H := graphOfDefinable_mem_function hgDef fun A hA ↦
    (mem_dualSetIdeal.mp (hH A hA)).2
  have hv (A : V) (hA : A ∈ H) : g ‘ A = X \ A :=
    value_eq_of_kpair_mem hg
      (kpair_mem_graphOfDefinable_iff.mpr ⟨hA, (mem_dualSetIdeal.mp (hH A hA)).2, rfl⟩)
  have hle := hAC.range_cardLE hg
  have hc := hF.2 (range g) (range_subset_of_mem_function hg)
    ⟨hle.trans hSmall.1, fun hb ↦ hSmall.2 (hb.trans hle)⟩
  have he : X \ ⋃ˢ H = intersectionWithin X (range g) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx, hn⟩ := mem_sdiff_iff.mp hx
      refine mem_intersectionWithin.mpr ⟨hx, fun _ hC ↦ ?_⟩
      obtain ⟨A, hAC'⟩ := mem_range_iff.mp hC
      have hA := (mem_of_mem_functions hg hAC').1
      have eq := (hv A hA).symm.trans (value_eq_of_kpair_mem hg hAC')
      exact eq ▸ mem_sdiff_iff.mpr ⟨hx, fun ha ↦ hn (mem_sUnion_iff.mpr ⟨A, hA, ha⟩)⟩
    · intro hx
      obtain ⟨hx, hall⟩ := mem_intersectionWithin.mp hx
      refine mem_sdiff_iff.mpr ⟨hx, fun hu ↦ ?_⟩
      obtain ⟨A, hA, hxa⟩ := mem_sUnion_iff.mp hu
      have hh := hall _ (value_mem_range hg hA)
      rw [hv A hA] at hh
      exact (mem_sdiff_iff.mp hh).2 hxa
  exact mem_dualSetIdeal.mpr ⟨fun x hx ↦ by
    obtain ⟨A, hA, hxa⟩ := mem_sUnion_iff.mp hx; exact (mem_dualSetIdeal.mp (hH A hA)).1 x hxa,
    he.symm ▸ hc⟩

theorem nonstationaryIdeal_isIdeal {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsIdealOn (nonstationaryIdeal κ) κ := (clubFilter_isFilter hκ hreg hω).dual_isIdeal

theorem nonstationaryIdeal_isCardinalComplete (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsCardinalCompleteIdealOn (nonstationaryIdeal κ) κ κ :=
  (clubFilter_isCardinalComplete hAC hκ hreg hω).dual_isCardinalComplete hAC

theorem diagonalIntersection_mem_clubFilter (hAC : HasChoice V) {D κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : ∀ i ∈ κ, D ‘ i ∈ clubFilter κ) : diagonalIntersection D κ ∈ clubFilter κ := by
  obtain ⟨q, _, hq⟩ := hAC.exists_power_choiceFunction (℘ κ)
  have hc (i : V) (hi : i ∈ κ) :
      IsClubInOrdinal (q ‘ (clubsWithin (D ‘ i) κ)) κ ∧ (q ‘ (clubsWithin (D ‘ i) κ)) ⊆ D ‘ i := by
    obtain ⟨_, C, hC, hCD⟩ := mem_clubFilter.mp (hD i hi)
    exact mem_clubsWithin.mp (hq _
      (fun _ hC' ↦ mem_power_iff.mpr (mem_clubsWithin.mp hC').1.1.2.1)
      ⟨C, mem_clubsWithin.mpr ⟨hC, hCD⟩⟩)
  have heDef : ℒₛₑₜ-function₁[V] (fun i ↦ q ‘ (clubsWithin (D ‘ i) κ)) := by zdef
  let e := graphOfDefinable κ (℘ κ) (fun i ↦ q ‘ (clubsWithin (D ‘ i) κ)) heDef
  have he : e ∈ (℘ κ) ^ κ :=
    graphOfDefinable_mem_function heDef fun i hi ↦ mem_power_iff.mpr (hc i hi).1.1.2.1
  have hv (i : V) (hi : i ∈ κ) : e ‘ i = q ‘ (clubsWithin (D ‘ i) κ) :=
    value_eq_of_kpair_mem he
      (kpair_mem_graphOfDefinable_iff.mpr ⟨hi, mem_power_iff.mpr (hc i hi).1.1.2.1, rfl⟩)
  have hClub := diagonalIntersection_club hκ hreg hω fun i hi ↦ (hv i hi).symm ▸ (hc i hi).1
  refine mem_clubFilter.mpr ⟨fun _ hx ↦ (mem_diagonalIntersection.mp hx).1,
    diagonalIntersection e κ, hClub, fun x hx ↦ ?_⟩
  obtain ⟨hx, hall⟩ := mem_diagonalIntersection.mp hx
  refine mem_diagonalIntersection.mpr ⟨hx, fun i hi ↦ ?_⟩
  have hiκ := hκ.1.transitive x hx i hi
  exact (hc i hiκ).2 x (hv i hiκ ▸ hall i hi)

theorem diagonalUnion_nonstationary (hAC : HasChoice V) {D κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : ∀ i ∈ κ, D ‘ i ∈ nonstationaryIdeal κ) :
    diagonalUnion D κ ∈ nonstationaryIdeal κ := by
  have heDef : ℒₛₑₜ-function₁[V] (fun i ↦ κ \ (D ‘ i)) := by zdef
  let e := graphOfDefinable κ (℘ κ) (fun i ↦ κ \ (D ‘ i)) heDef
  have he : e ∈ (℘ κ) ^ κ := graphOfDefinable_mem_function heDef fun _ _ ↦
    mem_power_iff.mpr fun _ hx ↦ (mem_sdiff_iff.mp hx).1
  have hv (i : V) (hi : i ∈ κ) : e ‘ i = κ \ (D ‘ i) :=
    value_eq_of_kpair_mem he (kpair_mem_graphOfDefinable_iff.mpr
      ⟨hi, mem_power_iff.mpr fun _ hx ↦ (mem_sdiff_iff.mp hx).1, rfl⟩)
  have hClub := diagonalIntersection_mem_clubFilter hAC hκ hreg hω fun i hi ↦
    (hv i hi).symm ▸ (mem_nonstationaryIdeal.mp (hD i hi)).2
  exact mem_nonstationaryIdeal.mpr ⟨fun _ hx ↦ (mem_diagonalUnion.mp hx).1,
    (compl_diagonalUnion hκ.1 hv).symm ▸ hClub⟩

/-- Every bounded subset of a cardinal `κ > ω` is nonstationary. -/
theorem bounded_nonstationary {A κ b : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hb : b ∈ κ) (hA : A ⊆ succ b) :
    A ∈ nonstationaryIdeal κ := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  have hsi := hlim.succ_mem hb
  let C := κ \ succ b
  have hClosed : IsClosedInOrdinal C κ :=
    ⟨hκ.1, fun _ hx ↦ (mem_sdiff_iff.mp hx).1, fun δ hδ hd ↦ mem_sdiff_iff.mpr ⟨hδ, fun hs ↦ by
      have he : C ∩ δ = ∅ := by
        ext x; simp only [not_mem_empty, iff_false]; intro hx
        exact (mem_sdiff_iff.mp (mem_inter_iff.mp hx).1).2
          ((hκ.1.of_mem hsi).transitive δ hs x (mem_inter_iff.mp hx).2)
      exact hd.2.1 (by simpa [he, zero_def] using hd.2.2.symm)⟩⟩
  have hC : IsClubInOrdinal C κ := ⟨hClosed, hκ.1, hClosed.2.1, subset_antisymm
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact hκ.1.transitive y (hClosed.2.1 y hy) x hxy)
    (fun x hx ↦ by
      have : IsOrdinal x := hκ.1.of_mem hx
      have : IsOrdinal b := hκ.1.of_mem hb
      have hw (t : V) (ht : t ∈ κ) (hbt : b ⊆ t) (hxt : x ⊆ t) : x ∈ ⋃ˢ C := by
        have hst := hlim.succ_mem ht
        have : IsOrdinal t := hκ.1.of_mem ht
        have hbts : b ∈ succ t := (IsOrdinal.subset_iff.mp hbt).elim
          (fun he ↦ he.symm ▸ mem_succ_self t) fun hm ↦ mem_succ_iff.mpr (Or.inr hm)
        have hn : succ t ∉ succ b := fun hh ↦ mem_irrefl (succ t) <|
          (mem_succ_iff.mp hh).elim (fun he ↦ he ▸ hbts) ((hκ.1.of_mem hst).transitive b hbts _)
        have hxs : x ∈ succ t := (IsOrdinal.subset_iff.mp hxt).elim
          (fun he ↦ he.symm ▸ mem_succ_self t) fun hm ↦ mem_succ_iff.mpr (Or.inr hm)
        exact mem_sUnion_iff.mpr ⟨succ t, mem_sdiff_iff.mpr ⟨hst, hn⟩, hxs⟩
      rcases IsOrdinal.subset_or_supset b x with hs | hs
      · exact hw x hx hs (subset_refl x)
      · exact hw b hb (subset_refl b) hs)⟩
  refine mem_nonstationaryIdeal_iff.mpr ⟨subset_trans hA (hκ.1.transitive _ hsi), C, hC, ?_⟩
  ext x; simp only [not_mem_empty, iff_false]
  exact fun hx ↦ (mem_sdiff_iff.mp (mem_inter_iff.mp hx).1).2 (hA x (mem_inter_iff.mp hx).2)

theorem diagonalUnion_upper_mod_nonstationary {D κ i : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hi : i ∈ κ) (hD : D ‘ i ⊆ κ) :
    (D ‘ i) \ diagonalUnion D κ ∈ nonstationaryIdeal κ :=
  bounded_nonstationary hκ hω hi fun x hx ↦ by
    obtain ⟨hxD, hn⟩ := mem_sdiff_iff.mp hx
    have : IsOrdinal i := hκ.1.of_mem hi
    have : IsOrdinal x := hκ.1.of_mem (hD x hxD)
    rcases IsOrdinal.mem_trichotomy i x with hh | hh | hh
    · exact (hn (mem_diagonalUnion.mpr ⟨hD x hxD, i, hh, hxD⟩)).elim
    · exact mem_succ_iff.mpr (Or.inl hh.symm)
    · exact mem_succ_iff.mpr (Or.inr hh)

theorem diagonalIntersection_lower_mod_nonstationary {D κ i : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ) (hi : i ∈ κ) :
    diagonalIntersection D κ \ (D ‘ i) ∈ nonstationaryIdeal κ :=
  bounded_nonstationary hκ hω hi fun x hx ↦ by
    obtain ⟨hxD, hn⟩ := mem_sdiff_iff.mp hx
    obtain ⟨hxκ, hall⟩ := mem_diagonalIntersection.mp hxD
    have : IsOrdinal i := hκ.1.of_mem hi
    have : IsOrdinal x := hκ.1.of_mem hxκ
    rcases IsOrdinal.mem_trichotomy i x with hh | hh | hh
    · exact (hn (hall i hh)).elim
    · exact mem_succ_iff.mpr (Or.inl hh.symm)
    · exact mem_succ_iff.mpr (Or.inr hh)

theorem diagonalUnion_least_mod_nonstationary (hAC : HasChoice V) {D κ B : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hD : ∀ i ∈ κ, (D ‘ i) \ B ∈ nonstationaryIdeal κ) :
    diagonalUnion D κ \ B ∈ nonstationaryIdeal κ := by
  have heDef : ℒₛₑₜ-function₁[V] (fun i ↦ (D ‘ i) \ B) := by zdef
  let e := graphOfDefinable κ (℘ κ) (fun i ↦ (D ‘ i) \ B) heDef
  have he : e ∈ (℘ κ) ^ κ := graphOfDefinable_mem_function heDef fun i hi ↦
    mem_power_iff.mpr (mem_nonstationaryIdeal.mp (hD i hi)).1
  have hv (i : V) (hi : i ∈ κ) : e ‘ i = (D ‘ i) \ B :=
    value_eq_of_kpair_mem he (kpair_mem_graphOfDefinable_iff.mpr
      ⟨hi, mem_power_iff.mpr (mem_nonstationaryIdeal.mp (hD i hi)).1, rfl⟩)
  have hNS := diagonalUnion_nonstationary hAC hκ hreg hω fun i hi ↦ (hv i hi).symm ▸ hD i hi
  refine (nonstationaryIdeal_isIdeal hκ hreg hω).downward _ hNS _ fun x hx ↦ ?_
  obtain ⟨hxD, hn⟩ := mem_sdiff_iff.mp hx
  obtain ⟨hxκ, i, hi, hxi⟩ := mem_diagonalUnion.mp hxD
  exact mem_diagonalUnion.mpr ⟨hxκ, i, hi,
    (hv i (hκ.1.transitive x hxκ i hi)).symm ▸ mem_sdiff_iff.mpr ⟨hxi, hn⟩⟩

theorem diagonalIntersection_greatest_mod_nonstationary (hAC : HasChoice V) {D κ B : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) (hB : B ⊆ κ)
    (hD : ∀ i ∈ κ, B \ (D ‘ i) ∈ nonstationaryIdeal κ) :
    B \ diagonalIntersection D κ ∈ nonstationaryIdeal κ := by
  have heDef : ℒₛₑₜ-function₁[V] (fun i ↦ B \ (D ‘ i)) := by zdef
  let e := graphOfDefinable κ (℘ κ) (fun i ↦ B \ (D ‘ i)) heDef
  have he : e ∈ (℘ κ) ^ κ := graphOfDefinable_mem_function heDef fun _ _ ↦
    mem_power_iff.mpr fun x hx ↦ hB x (mem_sdiff_iff.mp hx).1
  have hv (i : V) (hi : i ∈ κ) : e ‘ i = B \ (D ‘ i) :=
    value_eq_of_kpair_mem he (kpair_mem_graphOfDefinable_iff.mpr
      ⟨hi, mem_power_iff.mpr fun x hx ↦ hB x (mem_sdiff_iff.mp hx).1, rfl⟩)
  have hNS := diagonalUnion_nonstationary hAC hκ hreg hω fun i hi ↦ (hv i hi).symm ▸ hD i hi
  refine (nonstationaryIdeal_isIdeal hκ hreg hω).downward _ hNS _ fun x hx ↦ ?_
  obtain ⟨hxB, hn⟩ := mem_sdiff_iff.mp hx
  have hex : ∃ i ∈ x, x ∉ D ‘ i := by
    by_contra h; push Not at h; exact hn (mem_diagonalIntersection.mpr ⟨hB x hxB, h⟩)
  obtain ⟨i, hi, hxi⟩ := hex
  exact mem_diagonalUnion.mpr ⟨hB x hxB, i, hi,
    (hv i (hκ.1.transitive x (hB x hxB) i hi)).symm ▸ mem_sdiff_iff.mpr ⟨hxB, hxi⟩⟩

namespace IsPowerSetBooleanAlgebraOn

variable {κ j m c π Q J M C Z O : V}
variable (h : IsPowerSetBooleanAlgebraOn κ j m c)
  (hπ : IsBooleanHomomorphism π (℘ κ) Q j m c ∅ κ J M C Z O)
  (hQ : IsBooleanAlgebraOn Q J M C Z O) (hOnto : range π = Q)
  (hKer : booleanKernel π (℘ κ) Z = nonstationaryIdeal κ)
include h hπ hOnto hKer

theorem nonstationary_diagonal_bounds (hAC : HasChoice V)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    {D : V} (hD : D ∈ (℘ κ) ^ κ) :
    IsBooleanJoin Q M C Z (π “ (range D)) (π ‘ (diagonalUnion D κ)) ∧
    IsBooleanMeet Q M C Z (π “ (range D)) (π ‘ (diagonalIntersection D κ)) := by
  have hd (i : V) (hi : i ∈ κ) : D ‘ i ∈ ℘ κ :=
    range_subset_of_mem_function hD _ (value_mem_range hD hi)
  have hu : diagonalUnion D κ ∈ ℘ κ := mem_power_iff.mpr fun _ hx ↦ (mem_diagonalUnion.mp hx).1
  have hm : diagonalIntersection D κ ∈ ℘ κ :=
    mem_power_iff.mpr fun _ hx ↦ (mem_diagonalIntersection.mp hx).1
  have hImage (i : V) (hi : i ∈ κ) : π ‘ (D ‘ i) ∈ π “ (range D) := by
    obtain ⟨_, hy, _⟩ := exists_unique_of_mem_function hπ.mem_function _ (hd i hi)
    exact mem_image_iff.mpr ⟨D ‘ i, value_mem_range hD hi,
      (value_eq_of_kpair_mem hπ.mem_function hy).symm ▸ hy⟩
  refine ⟨⟨⟨hπ.value_mem hu, fun y hy ↦ ?_⟩, fun y hy ↦ ?_⟩,
    ⟨⟨hπ.value_mem hm, fun y hy ↦ ?_⟩, fun y hy ↦ ?_⟩⟩
  · obtain ⟨a, ha, hay⟩ := mem_image_iff.mp hy
    obtain ⟨i, hi, he⟩ := function_range_preimage hD ha
    rw [← value_eq_of_kpair_mem hπ.mem_function hay, ← he]
    exact (h.quotient_order_iff hπ hKer (hd i hi) hu).mpr
      (diagonalUnion_upper_mod_nonstationary hκ hω hi (mem_power_iff.mp (hd i hi)))
  · obtain ⟨b, hb, he⟩ := function_range_preimage hπ.mem_function (hOnto.symm ▸ hy.1)
    rw [← he]
    exact (h.quotient_order_iff hπ hKer hu hb).mpr <|
      diagonalUnion_least_mod_nonstationary hAC hκ hreg hω fun i hi ↦
        (h.quotient_order_iff hπ hKer (hd i hi) hb).mp (he ▸ hy.2 _ (hImage i hi))
  · obtain ⟨a, ha, hay⟩ := mem_image_iff.mp hy
    obtain ⟨i, hi, he⟩ := function_range_preimage hD ha
    rw [← value_eq_of_kpair_mem hπ.mem_function hay, ← he]
    exact (h.quotient_order_iff hπ hKer hm (hd i hi)).mpr
      (diagonalIntersection_lower_mod_nonstationary hκ hω hi)
  · obtain ⟨b, hb, he⟩ := function_range_preimage hπ.mem_function (hOnto.symm ▸ hy.1)
    rw [← he]
    exact (h.quotient_order_iff hπ hKer hb hm).mpr <|
      diagonalIntersection_greatest_mod_nonstationary hAC hκ hreg hω (mem_power_iff.mp hb)
        fun i hi ↦ (h.quotient_order_iff hπ hKer hb (hd i hi)).mp (he ▸ hy.2 _ (hImage i hi))

include hQ in
theorem nonstationary_quotient_successorComplete (hAC : HasChoice V)
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    IsCardinalCompleteBooleanAlgebraOn Q J M C Z O (hartogs κ) := by
  refine ⟨hQ, fun H hH hSmall ↦ ?_⟩
  obtain ⟨A, hA, hAsmall, hImage⟩ := hAC.exists_small_preimage hπ.mem_function hOnto hH hSmall
  by_cases he : A = ∅
  · have hHe : H = ∅ := mem_ext fun y ↦
      ⟨fun hy ↦ by
        obtain ⟨a, ha, _⟩ := mem_image_iff.mp (hImage.symm ▸ hy)
        exact (not_mem_empty (he ▸ ha)).elim,
       fun hy ↦ (not_mem_empty hy).elim⟩
    rw [hHe]
    exact ⟨⟨Z, hQ.booleanJoin_empty⟩, ⟨O, hQ.booleanMeet_empty⟩⟩
  · obtain ⟨D, hD, hRange⟩ := exists_surjection_of_cardLE (ne_empty_iff_isNonempty.mp he)
      ((cardLT_hartogs_iff_cardLE_of_isCardinal hκ).mp hAsmall)
    have hd := mem_function_of_mem_function_of_subset hD hA
    obtain ⟨hu, hm⟩ := h.nonstationary_diagonal_bounds hπ hOnto hKer hAC hκ hreg hω hd
    rw [hRange, hImage] at hu hm
    exact ⟨⟨_, hu⟩, ⟨_, hm⟩⟩

end IsPowerSetBooleanAlgebraOn

/-- The quotient Boolean algebra `℘ κ / NS_κ` is `κ⁺`-complete, with `< κ`-bounds represented by
literal unions/intersections and `κ`-bounds represented by diagonal unions/intersections. -/
theorem nonstationaryQuotient_exists (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ) :
    ∃ j m c, IsPowerSetBooleanAlgebraOn κ j m c ∧
      let I := nonstationaryIdeal κ
      let R := booleanIdealRelation I (℘ κ) j m c
      let Q := booleanQuotient I (℘ κ) j m c
      ∃ J M C π,
        IsCardinalCompleteBooleanAlgebraOn Q J M C
          (eqClass R (℘ κ) ∅) (eqClass R (℘ κ) κ) (hartogs κ) ∧
        IsBooleanHomomorphism π (℘ κ) Q j m c ∅ κ J M C
          (eqClass R (℘ κ) ∅) (eqClass R (℘ κ) κ) ∧
        range π = Q ∧ (∀ A ∈ ℘ κ, π ‘ A = eqClass R (℘ κ) A) ∧
        booleanKernel π (℘ κ) (eqClass R (℘ κ) ∅) = I ∧
        ∀ H, H ⊆ ℘ κ → H <# κ →
          IsBooleanJoin Q M C (eqClass R (℘ κ) ∅) (π “ H) (π ‘ (⋃ˢ H)) ∧
          IsBooleanMeet Q M C (eqClass R (℘ κ) ∅) (π “ H) (π ‘ (intersectionWithin κ H)) := by
  obtain ⟨j, m, c, h⟩ := exists_powerSetBooleanAlgebra ⟨(ω : V), hω⟩
  have hBI := h.cardinalCompleteIdeal (nonstationaryIdeal_isCardinalComplete hAC hκ hreg hω)
  obtain ⟨J, M, C, π, hQ, hπ, hOnto, hVal, hKer⟩ := h.algebra.quotient_exists hBI.1
  exact ⟨j, m, c, h, J, M, C, π,
    h.nonstationary_quotient_successorComplete hπ hQ hOnto hKer hAC hκ hreg hω,
    hπ, hOnto, hVal, hKer, fun _ hH hSmall ↦
      ⟨hπ.preserves_small_join h.algebra hQ hOnto hκ (hKer.symm ▸ hBI) hH hSmall
          (h.algebra.set_union_isJoin (powerSet_isCompleteAlgebraOfSubsets κ) h.meet_eq hH),
       hπ.preserves_small_meet h.algebra hQ hOnto hκ (hKer.symm ▸ hBI) hH hSmall
          (h.algebra.set_intersection_isMeet (powerSet_isCompleteAlgebraOfSubsets κ)
            h.meet_eq hH)⟩⟩

/-- **Fodor's pressing-down lemma** (level-set form): every regressive function on a stationary
subset of a regular uncountable cardinal has a stationary level set. -/
theorem pressingDown_stationary_level (hAC : HasChoice V) {f S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInOrdinal S κ) (hf : IsRegressiveOn f S κ) :
    ∃ β ∈ κ, IsStationaryInOrdinal (functionLevelSet f S β) κ := by
  by_contra hn
  push Not at hn
  have hLevel (β : V) : functionLevelSet f S β ⊆ κ :=
    fun x hx ↦ hS.2.1 x (mem_functionLevelSet.mp hx).1
  have hNS (β : V) (hβ : β ∈ κ) : functionLevelSet f S β ∈ nonstationaryIdeal κ :=
    (nonstationary_iff_not_stationary hκ.1 (hLevel β)).mpr (hn β hβ)
  have hDdef : ℒₛₑₜ-function₁[V] (functionLevelSet f S) := by zdef
  let D := graphOfDefinable κ (℘ κ) (functionLevelSet f S) hDdef
  have hD : D ∈ (℘ κ) ^ κ := graphOfDefinable_mem_function hDdef fun β _ ↦
    mem_power_iff.mpr (hLevel β)
  have hv (β : V) (hβ : β ∈ κ) : D ‘ β = functionLevelSet f S β :=
    value_eq_of_kpair_mem hD
      (kpair_mem_graphOfDefinable_iff.mpr ⟨hβ, mem_power_iff.mpr (hLevel β), rfl⟩)
  have hDiag := diagonalUnion_nonstationary hAC hκ hreg hω fun β hβ ↦ (hv β hβ).symm ▸ hNS β hβ
  have hSub : S ⊆ diagonalUnion D κ := fun x hx ↦ by
    have hfx : f ‘ x ∈ κ := hκ.1.transitive x (hS.2.1 x hx) _ (hf.2 x hx)
    exact mem_diagonalUnion.mpr ⟨hS.2.1 x hx, f ‘ x, hf.2 x hx,
      (hv _ hfx).symm ▸ mem_functionLevelSet.mpr ⟨hx, rfl⟩⟩
  exact (nonstationary_iff_not_stationary hκ.1 hS.2.1).mp
    ((nonstationaryIdeal_isIdeal hκ hreg hω).downward _ hDiag S hSub) hS

/-- **Fodor's pressing-down lemma**: every regressive function on a stationary subset of a regular
uncountable cardinal is constant on a stationary subset. -/
theorem pressingDown (hAC : HasChoice V) {f S κ : V}
    (hκ : IsCardinal κ) (hreg : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hS : IsStationaryInOrdinal S κ) (hf : IsRegressiveOn f S κ) :
    ∃ β ∈ κ, ∃ T, T ⊆ S ∧ IsStationaryInOrdinal T κ ∧ ∀ x ∈ T, f ‘ x = β := by
  obtain ⟨β, hβ, hStat⟩ := pressingDown_stationary_level hAC hκ hreg hω hS hf
  exact ⟨β, hβ, functionLevelSet f S β, fun _ hx ↦ (mem_functionLevelSet.mp hx).1,
    hStat, fun _ hx ↦ (mem_functionLevelSet.mp hx).2⟩

end ClubZF

end FFL.FirstOrder.SetTheory
