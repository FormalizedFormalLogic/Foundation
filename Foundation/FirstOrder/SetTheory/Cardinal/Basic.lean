module

public import Foundation.FirstOrder.SetTheory.Order.Operations

/-!
# Cardinality, Cantor–Bernstein, initial ordinals, and Hartogs' theorem

This file develops the foundations of cardinality in `Z` and `ZF`:
- the Cantor–Bernstein theorem in pure `Z` (via the Knaster–Tarski fixed point),
- cardinal arithmetic combinators (`CardEQ` for products and disjoint sums),
- finite pigeonhole and Hilbert's hotel for infinite ordinals,
- initial ordinals (`IsCardinal`) and the cardinality function `card`,
- Hartogs' theorem and Hartogs' ordinal `hartogs` in `ZF`.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 3]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

section Z

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-! ### Image helpers -/

@[simp] lemma mem_image_iff {R A y : V} : y ∈ image R A ↔ ∃ x ∈ A, ⟨x, y⟩ₖ ∈ R := by
  simp only [image, mem_range_iff, kpair_mem_restrict_iff]
  exact ⟨fun ⟨x, hxy, hx⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hxy, hx⟩⟩

lemma mem_image_of_kpair_mem {R A x y : V} (hx : x ∈ A) (hxy : ⟨x, y⟩ₖ ∈ R) : y ∈ image R A :=
  mem_image_iff.mpr ⟨x, hx, hxy⟩

lemma image_subset_of_mem_function {f X Y A : V} (hf : f ∈ Y ^ X) : image f A ⊆ Y := by
  intro y hy
  obtain ⟨_, _, hxy⟩ := mem_image_iff.mp hy
  exact range_subset_of_mem_function hf y (mem_range_of_kpair_mem hxy)

lemma image_mono {R A B : V} (hAB : A ⊆ B) : image R A ⊆ image R B := by
  intro y hy
  obtain ⟨x, hxA, hxy⟩ := mem_image_iff.mp hy
  exact mem_image_iff.mpr ⟨x, hAB x hxA, hxy⟩

/-! ### Cantor–Bernstein theorem -/

lemma CardEQ.of_bijective {f X Y : V} (h : Bijective f X Y) : X ≋ Y :=
  ⟨⟨f, h.1, h.2.1⟩, ⟨inverse f, h.symm.1, h.symm.2.1⟩⟩

/-- Nested form of the **Cantor–Bernstein theorem** in pure `Z`, proved via the Knaster–Tarski
least fixed point of `S ↦ (Y \ X) ∪ image g S`. -/
theorem cantorBernstein_nested {X Y g : V} (hXY : X ⊆ Y) (hg : g ∈ X ^ Y) (hgInj : Injective g) :
    ∃ h, Bijective h Y X := by
  let ℱ : V := {S ∈ ℘ Y ; (Y \ X) ⊆ S ∧ image g S ⊆ S}
  have hYℱ : Y ∈ ℱ := mem_sep_iff.mpr ⟨mem_power_iff.mpr (subset_refl Y),
    fun _ hy ↦ (mem_sdiff_iff.mp hy).1, subset_trans (image_subset_of_mem_function hg) hXY⟩
  have hℱne : IsNonempty ℱ := ⟨Y, hYℱ⟩
  let C : V := ⋂ˢ ℱ
  have hCY : C ⊆ Y := sInter_subset_of_mem_of_nonempty hYℱ
  have hCmem : ∀ z, z ∈ C ↔ ∀ S ∈ ℱ, z ∈ S := fun z ↦ mem_sInter_iff_of_nonempty
  have hDiffC : Y \ X ⊆ C := fun z hz ↦ (hCmem z).mpr fun S hS ↦ (mem_sep_iff.mp hS).2.1 z hz
  have hgCC : image g C ⊆ C := fun z hz ↦ (hCmem z).mpr fun S hS ↦
    (mem_sep_iff.mp hS).2.2 z (image_mono (sInter_subset_of_mem_of_nonempty hS) z hz)
  have hCeq : C = (Y \ X) ∪ image g C := by
    apply subset_antisymm
    · have hRHS : (Y \ X) ∪ image g C ∈ ℱ := by
        refine mem_sep_iff.mpr ⟨mem_power_iff.mpr fun z hz ↦ ?_,
          fun z hz ↦ mem_union_iff.mpr (Or.inl hz), fun z hz ↦ ?_⟩
        · rcases mem_union_iff.mp hz with h | h
          · exact (mem_sdiff_iff.mp h).1
          · exact hXY z (image_subset_of_mem_function hg z h)
        · have hsub : (Y \ X) ∪ image g C ⊆ C := fun w hw ↦ by
            rcases mem_union_iff.mp hw with h | h
            · exact hDiffC w h
            · exact hgCC w h
          exact mem_union_iff.mpr (Or.inr (image_mono hsub z hz))
      exact sInter_subset_of_mem_of_nonempty hRHS
    · intro z hz
      rcases mem_union_iff.mp hz with h | h
      · exact hDiffC z h
      · exact hgCC z h
  let h : V := (g ↾ C) ∪ identity (Y \ C)
  have hmem : h ∈ X ^ Y := by
    apply mem_function.intro
    · intro p hp
      rcases mem_union_iff.mp hp with hpg | hpi
      · obtain ⟨hpg', x, hxC, y, rfl⟩ := mem_restrict_iff.mp hpg
        exact kpair_mem_iff.mpr ⟨hCY x hxC,
          range_subset_of_mem_function hg y (mem_range_of_kpair_mem hpg')⟩
      · obtain ⟨x, hx, rfl⟩ := mem_identity_iff.mp hpi
        obtain ⟨hxY, hxC⟩ := mem_sdiff_iff.mp hx
        have hxX : x ∈ X := by
          by_contra hxX
          exact hxC (hDiffC x (mem_sdiff_iff.mpr ⟨hxY, hxX⟩))
        exact kpair_mem_iff.mpr ⟨hxY, hxX⟩
    · intro y hyY
      by_cases hyC : y ∈ C
      · obtain ⟨x, _, hyx⟩ := exists_of_mem_function hg y hyY
        refine ExistsUnique.intro x (mem_union_iff.mpr (Or.inl
          (kpair_mem_restrict_iff.mpr ⟨hyx, hyC⟩))) fun x' hx' ↦ ?_
        rcases mem_union_iff.mp hx' with h' | h'
        · have : IsFunction g := IsFunction.of_mem hg
          exact IsFunction.unique (kpair_mem_restrict_iff.mp h').1 hyx
        · exact ((mem_sdiff_iff.mp (kpair_mem_identity_iff.mp h').1).2 hyC).elim
      · refine ExistsUnique.intro y (mem_union_iff.mpr (Or.inr
          (kpair_mem_identity_iff.mpr ⟨mem_sdiff_iff.mpr ⟨hyY, hyC⟩, rfl⟩))) fun x' hx' ↦ ?_
        rcases mem_union_iff.mp hx' with h' | h'
        · exact (hyC (kpair_mem_restrict_iff.mp h').2).elim
        · exact (kpair_mem_identity_iff.mp h').2.symm
  have hinj : Injective h := by
    intro y₁ y₂ x h₁ h₂
    rcases mem_union_iff.mp h₁ with h₁g | h₁i <;> rcases mem_union_iff.mp h₂ with h₂g | h₂i
    · exact hgInj y₁ y₂ x (kpair_mem_restrict_iff.mp h₁g).1 (kpair_mem_restrict_iff.mp h₂g).1
    · obtain ⟨h₁', hy₁C⟩ := kpair_mem_restrict_iff.mp h₁g
      obtain ⟨hy₂, rfl⟩ := kpair_mem_identity_iff.mp h₂i
      exact ((mem_sdiff_iff.mp hy₂).2 (hgCC y₂ (mem_image_of_kpair_mem hy₁C h₁'))).elim
    · obtain ⟨hy₁, rfl⟩ := kpair_mem_identity_iff.mp h₁i
      obtain ⟨h₂', hy₂C⟩ := kpair_mem_restrict_iff.mp h₂g
      exact ((mem_sdiff_iff.mp hy₁).2 (hgCC y₁ (mem_image_of_kpair_mem hy₂C h₂'))).elim
    · exact (kpair_mem_identity_iff.mp h₁i).2.trans (kpair_mem_identity_iff.mp h₂i).2.symm
  have hran : range h = X := by
    ext x
    constructor
    · exact range_subset_of_mem_function hmem x
    · intro hxX
      by_cases hxC : x ∈ C
      · rw [hCeq] at hxC
        rcases mem_union_iff.mp hxC with hDiff | hImg
        · exact ((mem_sdiff_iff.mp hDiff).2 hxX).elim
        · obtain ⟨y, hyC, hyx⟩ := mem_image_iff.mp hImg
          exact mem_range_iff.mpr ⟨y, mem_union_iff.mpr
            (Or.inl (kpair_mem_restrict_iff.mpr ⟨hyx, hyC⟩))⟩
      · exact mem_range_iff.mpr ⟨x, mem_union_iff.mpr (Or.inr
          (kpair_mem_identity_iff.mpr ⟨mem_sdiff_iff.mpr ⟨hXY x hxX, hxC⟩, rfl⟩))⟩
  exact ⟨h, hmem, hinj, hran⟩

/-- **Cantor–Bernstein theorem**: `X ≋ Y` iff there is a bijection from `X` onto `Y`. -/
theorem CardEQ.exists_bijective {X Y : V} (h : X ≋ Y) : ∃ f, Bijective f X Y := by
  obtain ⟨f, hf, hfInj⟩ := h.1
  obtain ⟨g, hg, hgInj⟩ := h.2
  have hrfY : range f ⊆ Y := range_subset_of_mem_function hf
  have hcomp : compose g f ∈ range f ^ Y := by
    apply mem_function.intro
    · intro p hp
      obtain ⟨y, _, z, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function
        (compose_function hg hf) p hp)
      obtain ⟨x, _, hxz⟩ := kpair_mem_compose_iff.mp hp
      exact kpair_mem_iff.mpr
        ⟨domain_eq_of_mem_function (compose_function hg hf) ▸ mem_domain_of_kpair_mem hp,
         mem_range_of_kpair_mem hxz⟩
    · intro y hy
      obtain ⟨x, hx, hyx⟩ := exists_of_mem_function hg y hy
      obtain ⟨z, _, hxz⟩ := exists_of_mem_function hf x hx
      refine ExistsUnique.intro z (kpair_mem_compose_iff.mpr ⟨x, hyx, hxz⟩) fun z' hz' ↦ ?_
      have : IsFunction (compose g f) := IsFunction.of_mem (compose_function hg hf)
      exact IsFunction.unique hz' (kpair_mem_compose_iff.mpr ⟨x, hyx, hxz⟩)
  obtain ⟨k, hk⟩ := cantorBernstein_nested hrfY hcomp (compose_injective hgInj hfInj)
  have hfRan : Bijective f X (range f) :=
    ⟨by
      apply mem_function.intro
      · intro p hp
        obtain ⟨x, hx, y, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf p hp)
        exact kpair_mem_iff.mpr ⟨hx, mem_range_of_kpair_mem hp⟩
      · intro x hx
        obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf x hx
        have : IsFunction f := IsFunction.of_mem hf
        exact ExistsUnique.intro y hxy fun y' hy' ↦ IsFunction.unique hy' hxy,
      hfInj, rfl⟩
  exact ⟨_, (hk.comp hfRan.symm).symm⟩

theorem cardEQ_iff_exists_bijective {X Y : V} : X ≋ Y ↔ ∃ f, Bijective f X Y :=
  ⟨CardEQ.exists_bijective, fun ⟨_, hf⟩ ↦ CardEQ.of_bijective hf⟩

/-! ### Equinumerosity combinators -/

lemma Bijective.prod {f g X₁ Y₁ X₂ Y₂ : V} (hf : Bijective f X₁ Y₁) (hg : Bijective g X₂ Y₂) :
    ∃ h, Bijective h (X₁ ×ˢ X₂) (Y₁ ×ˢ Y₂) := by
  let F : V → V := fun p ↦ ⟨f ‘ (kpair.π₁ p), g ‘ (kpair.π₂ p)⟩ₖ
  have hF : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  have hmap : ∀ p ∈ X₁ ×ˢ X₂, F p ∈ Y₁ ×ˢ Y₂ := by
    intro p hp
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := mem_prod_iff.mp hp
    simpa [F] using kpair_mem_iff.mpr
      ⟨value_mem_of_mem_function hf.1 hx₁, value_mem_of_mem_function hg.1 hx₂⟩
  refine ⟨graphOfDefinable (X₁ ×ˢ X₂) (Y₁ ×ˢ Y₂) F hF,
    graphOfDefinable_mem_function hF hmap, ?_, ?_⟩
  · intro p₁ p₂ q h₁ h₂
    obtain ⟨hp₁, _, hq₁⟩ := kpair_mem_graphOfDefinable_iff.mp h₁
    obtain ⟨hp₂, _, hq₂⟩ := kpair_mem_graphOfDefinable_iff.mp h₂
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_prod_iff.mp hp₁
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_prod_iff.mp hp₂
    have hEq : f ‘ a₁ = f ‘ a₂ ∧ g ‘ b₁ = g ‘ b₂ := by
      simpa [F] using hq₁.symm.trans hq₂
    obtain ⟨y₁, _, hfa₁⟩ := exists_of_mem_function hf.1 a₁ ha₁
    obtain ⟨y₁', _, hfa₂⟩ := exists_of_mem_function hf.1 a₂ ha₂
    obtain ⟨y₂, _, hgb₁⟩ := exists_of_mem_function hg.1 b₁ hb₁
    obtain ⟨y₂', _, hgb₂⟩ := exists_of_mem_function hg.1 b₂ hb₂
    have hy₁ : y₁ = y₁' := (value_eq_of_kpair_mem hf.1 hfa₁).symm.trans
      (hEq.1.trans (value_eq_of_kpair_mem hf.1 hfa₂))
    have hy₂ : y₂ = y₂' := (value_eq_of_kpair_mem hg.1 hgb₁).symm.trans
      (hEq.2.trans (value_eq_of_kpair_mem hg.1 hgb₂))
    rw [hf.2.1 a₁ a₂ y₁ hfa₁ (hy₁ ▸ hfa₂), hg.2.1 b₁ b₂ y₂ hgb₁ (hy₂ ▸ hgb₂)]
  · ext q
    simp only [mem_range_iff, kpair_mem_graphOfDefinable_iff]
    constructor
    · rintro ⟨_, _, hq, _⟩; exact hq
    · intro hq
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := mem_prod_iff.mp hq
      obtain ⟨x₁, hx₁y₁⟩ := mem_range_iff.mp (hf.range_eq.symm ▸ hy₁)
      obtain ⟨x₂, hx₂y₂⟩ := mem_range_iff.mp (hg.range_eq.symm ▸ hy₂)
      have hx₁ : x₁ ∈ X₁ := hf.domain_eq ▸ mem_domain_of_kpair_mem hx₁y₁
      have hx₂ : x₂ ∈ X₂ := hg.domain_eq ▸ mem_domain_of_kpair_mem hx₂y₂
      refine ⟨⟨x₁, x₂⟩ₖ, kpair_mem_iff.mpr ⟨hx₁, hx₂⟩, kpair_mem_iff.mpr ⟨hy₁, hy₂⟩, ?_⟩
      simp [F, value_eq_of_kpair_mem hf.1 hx₁y₁, value_eq_of_kpair_mem hg.1 hx₂y₂]

lemma CardEQ.prod {X₁ Y₁ X₂ Y₂ : V} (h₁ : X₁ ≋ Y₁) (h₂ : X₂ ≋ Y₂) :
    (X₁ ×ˢ X₂) ≋ (Y₁ ×ˢ Y₂) := by
  obtain ⟨f, hf⟩ := h₁.exists_bijective
  obtain ⟨g, hg⟩ := h₂.exists_bijective
  obtain ⟨h, hh⟩ := hf.prod hg
  exact CardEQ.of_bijective hh

lemma CardEQ.tagProd (X i : V) : X ≋ (X ×ˢ {i}) := by
  obtain ⟨f, hf⟩ := taggedRel_isOrderIso ∅ X i
  exact CardEQ.of_bijective hf.bijective

lemma CardEQ.orderedUnion {X₁ Y₁ X₂ Y₂ : V} (hd₁ : X₁ ∩ X₂ = ∅) (hd₂ : Y₁ ∩ Y₂ = ∅)
    (h₁ : X₁ ≋ Y₁) (h₂ : X₂ ≋ Y₂) : (X₁ ∪ X₂) ≋ (Y₁ ∪ Y₂) := by
  obtain ⟨f, hf⟩ := h₁.exists_bijective
  obtain ⟨g, hg⟩ := h₂.exists_bijective
  have hfIso : IsOrderIso ∅ X₁ ∅ Y₁ f := ⟨hf.1, hf.2.1, hf.2.2, by simp⟩
  have hgIso : IsOrderIso ∅ X₂ ∅ Y₂ g := ⟨hg.1, hg.2.1, hg.2.2, by simp⟩
  exact CardEQ.of_bijective
    (orderedUnionRel_isOrderIso_of_componentIsos hd₁ hd₂ hfIso hgIso).bijective

lemma CardEQ.orderSumCarrier {X₁ Y₁ X₂ Y₂ : V} (h₁ : X₁ ≋ Y₁) (h₂ : X₂ ≋ Y₂) :
    SetTheory.orderSumCarrier X₁ X₂ ≋ SetTheory.orderSumCarrier Y₁ Y₂ := by
  unfold SetTheory.orderSumCarrier
  exact CardEQ.orderedUnion (disjoint_tagged_zero_one X₁ X₂) (disjoint_tagged_zero_one Y₁ Y₂)
    ((CardEQ.tagProd X₁ 0).symm.trans (h₁.trans (CardEQ.tagProd Y₁ 0)))
    ((CardEQ.tagProd X₂ 1).symm.trans (h₂.trans (CardEQ.tagProd Y₂ 1)))

lemma prod_cardEQ_comm (X Y : V) : (X ×ˢ Y) ≋ (Y ×ˢ X) := by
  have swap (A B : V) : (A ×ˢ B) ≤# (B ×ˢ A) := by
    let F : V → V := fun p ↦ ⟨kpair.π₂ p, kpair.π₁ p⟩ₖ
    have hF : ℒₛₑₜ-function₁[V] F := by unfold F; definability
    have hmap : ∀ p ∈ A ×ˢ B, F p ∈ B ×ˢ A := fun p hp ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
      simpa [F] using kpair_mem_iff.mpr ⟨hb, ha⟩
    refine ⟨graphOfDefinable (A ×ˢ B) (B ×ˢ A) F hF,
      graphOfDefinable_mem_function hF hmap, fun p₁ p₂ q h₁ h₂ ↦ ?_⟩
    obtain ⟨hp₁, _, hq₁⟩ := kpair_mem_graphOfDefinable_iff.mp h₁
    obtain ⟨hp₂, _, hq₂⟩ := kpair_mem_graphOfDefinable_iff.mp h₂
    obtain ⟨a₁, _, b₁, _, rfl⟩ := mem_prod_iff.mp hp₁
    obtain ⟨a₂, _, b₂, _, rfl⟩ := mem_prod_iff.mp hp₂
    have hEq : b₁ = b₂ ∧ a₁ = a₂ := by simpa [F] using hq₁.symm.trans hq₂
    rw [hEq.1, hEq.2]
  exact ⟨swap X Y, swap Y X⟩

lemma orderSumCarrier_cardEQ_comm (X Y : V) :
    orderSumCarrier X Y ≋ orderSumCarrier Y X := by
  unfold orderSumCarrier
  rw [union_comm (X ×ˢ {(0 : V)}) (Y ×ˢ {(1 : V)})]
  have hd : (Y ×ˢ {(1 : V)}) ∩ (X ×ˢ {(0 : V)}) = ∅ := by
    rw [inter_comm]; exact disjoint_tagged_zero_one X Y
  exact CardEQ.orderedUnion hd (disjoint_tagged_zero_one Y X)
    ((CardEQ.tagProd Y 1).symm.trans (CardEQ.tagProd Y 0))
    ((CardEQ.tagProd X 0).symm.trans (CardEQ.tagProd X 1))

/-! ### Finite pigeonhole and infinite ordinal absorption -/

lemma mem_ω_eq_zero_or_eq_succ {n : V} (hn : n ∈ (ω : V)) :
    n = 0 ∨ ∃ m ∈ (ω : V), n = succ m := by
  have hP : ℒₛₑₜ-predicate[V] (fun x ↦ x = 0 ∨ ∃ m ∈ (ω : V), x = succ m) := by definability
  refine naturalNumber_induction (P := fun x ↦ x = 0 ∨ ∃ m ∈ (ω : V), x = succ m) hP
    (Or.inl rfl) (fun m hm _ ↦ Or.inr ⟨m, hm, rfl⟩) n hn

private lemma succ_sdiff_singleton_cardEQ {n a : V} (ha : a ∈ succ n) :
    succ n \ {a} ≋ n := by
  by_cases haEq : a = n
  · rw [haEq]
    have hEq : succ n \ {n} = n := by
      ext x
      simp only [mem_sdiff_iff, mem_succ_iff, mem_singleton_iff]
      exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne, fun hx ↦ ⟨Or.inr hx, ne_of_mem hx⟩⟩
    rw [hEq]
  · have han : a ∈ n := (mem_succ_iff.mp ha).resolve_left haEq
    let X₁ := n \ {a}
    have hd₁ : X₁ ∩ {n} = ∅ := by
      ext x
      simp only [X₁, mem_inter_iff, mem_sdiff_iff, mem_singleton_iff, not_mem_empty, iff_false]
      rintro ⟨⟨hxn, _⟩, hEq⟩
      exact mem_irrefl n (hEq ▸ hxn)
    have hd₂ : X₁ ∩ {a} = ∅ := by
      ext x
      simp only [X₁, mem_inter_iff, mem_sdiff_iff, mem_singleton_iff, not_mem_empty, iff_false]
      tauto
    have hu₁ : succ n \ {a} = X₁ ∪ {n} := by
      ext x
      simp only [X₁, mem_sdiff_iff, mem_succ_iff, mem_union_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | hxn, hne⟩
        · exact Or.inr rfl
        · exact Or.inl ⟨hxn, hne⟩
      · rintro (⟨hxn, hne⟩ | rfl)
        · exact ⟨Or.inr hxn, hne⟩
        · exact ⟨Or.inl rfl, Ne.symm haEq⟩
    have hu₂ : n = X₁ ∪ {a} := by
      ext x
      simp only [X₁, mem_union_iff, mem_sdiff_iff, mem_singleton_iff]
      constructor
      · intro hx
        by_cases h : x = a
        · exact Or.inr h
        · exact Or.inl ⟨hx, h⟩
      · rintro (⟨hx, _⟩ | rfl)
        · exact hx
        · exact han
    have hsing : ({n} : V) ≋ ({a} : V) := by
      let f : V := {⟨n, a⟩ₖ}
      have hf : Bijective f {n} {a} := by
        refine ⟨mem_function.intro (fun p hp ↦ by rw [mem_singleton_iff.mp hp]; simp)
          (fun x hx ↦ by
            have hxEq : x = n := mem_singleton_iff.mp hx
            exact ExistsUnique.intro a (by simp [f, hxEq])
              fun y hy ↦ (kpair_iff.mp (mem_singleton_iff.mp hy)).2),
          fun x₁ x₂ y h₁ h₂ ↦ (kpair_iff.mp (mem_singleton_iff.mp h₁)).1.trans
            (kpair_iff.mp (mem_singleton_iff.mp h₂)).1.symm,
          by ext y; simp [f, mem_range_iff]⟩
      exact CardEQ.of_bijective hf
    rw [hu₁]
    conv_rhs => rw [hu₂]
    exact CardEQ.orderedUnion hd₁ hd₂ (CardEQ.refl X₁) hsing

/-- **Finite pigeonhole principle**: no finite ordinal `n ∈ ω` accepts an injection from
`succ n`. -/
theorem not_cardLE_succ_of_mem_ω {n : V} (hn : n ∈ (ω : V)) : ¬ succ n ≤# n := by
  have hP : ℒₛₑₜ-predicate[V] (fun x ↦ ¬ succ x ≤# x) := by definability
  refine naturalNumber_induction (P := fun x ↦ ¬ succ x ≤# x) hP ?_ ?_ n hn
  · rintro ⟨f, hf, _⟩
    obtain ⟨y, hy, _⟩ := exists_of_mem_function hf 0 (by simp [zero_def])
    exact not_mem_empty (zero_def (V := V) ▸ hy)
  · intro m _ ih ⟨f, hf, hfInj⟩
    obtain ⟨a, ha, hma⟩ := exists_of_mem_function hf (succ m) (mem_succ_self (succ m))
    have hres : f ↾ (succ m) ∈ (succ m \ {a}) ^ (succ m) := by
      apply mem_function.intro
      · intro p hp
        obtain ⟨hpf, x, hx, y, rfl⟩ := mem_restrict_iff.mp hp
        have hy : y ∈ succ m := range_subset_of_mem_function hf y (mem_range_of_kpair_mem hpf)
        have hne : y ≠ a := fun hEq ↦ by
          have hxEq := hfInj x (succ m) a (hEq ▸ hpf) hma
          exact mem_irrefl (succ m) (hxEq ▸ hx)
        exact kpair_mem_iff.mpr ⟨hx, mem_sdiff_iff.mpr ⟨hy, mem_singleton_iff.not.mpr hne⟩⟩
      · intro x hx
        have hx' : x ∈ succ (succ m) := mem_succ_iff.mpr (Or.inr hx)
        obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf x hx'
        have : IsFunction f := IsFunction.of_mem hf
        exact ExistsUnique.intro y (kpair_mem_restrict_iff.mpr ⟨hxy, hx⟩)
          fun y' hy' ↦ IsFunction.unique (kpair_mem_restrict_iff.mp hy').1 hxy
    have hInj' : Injective (f ↾ (succ m)) := fun x₁ x₂ y h₁ h₂ ↦
      hfInj x₁ x₂ y (kpair_mem_restrict_iff.mp h₁).1 (kpair_mem_restrict_iff.mp h₂).1
    exact ih (CardLE.trans ⟨f ↾ (succ m), hres, hInj'⟩ (succ_sdiff_singleton_cardEQ ha).le)

/-- **Hilbert's hotel**: every infinite ordinal `α` (with `ω ⊆ α`) satisfies `succ α ≋ α`. -/
theorem succ_cardEQ_self_of_ω_subset {α : V} [IsOrdinal α] (hω : (ω : V) ⊆ α) :
    succ α ≋ α := by
  refine ⟨?_, cardLE_of_subset (fun x hx ↦ mem_succ_iff.mpr (Or.inr hx))⟩
  let f : V := {p ∈ succ α ×ˢ α ;
    p = ⟨α, 0⟩ₖ ∨ (∃ n ∈ (ω : V), p = ⟨n, succ n⟩ₖ) ∨ (∃ x ∈ α, x ∉ (ω : V) ∧ p = ⟨x, x⟩ₖ)}
  have hmem : f ∈ α ^ succ α := by
    apply mem_function.intro sep_subset
    intro x hx
    rcases mem_succ_iff.mp hx with hEq | hxα
    · rw [hEq]
      refine ExistsUnique.intro 0 (mem_sep_iff.mpr
        ⟨kpair_mem_iff.mpr ⟨mem_succ_self α, hω 0 (by simp)⟩, Or.inl rfl⟩) fun y hy ↦ ?_
      rcases (mem_sep_iff.mp hy).2 with h0 | ⟨n, hn, h1⟩ | ⟨z, hz, _, h2⟩
      · exact (kpair_iff.mp h0).2
      · exact (mem_irrefl α ((kpair_iff.mp h1).1 ▸ hω n hn)).elim
      · exact (mem_irrefl α ((kpair_iff.mp h2).1 ▸ hz)).elim
    · by_cases hxω : x ∈ (ω : V)
      · refine ExistsUnique.intro (succ x) (mem_sep_iff.mpr
          ⟨kpair_mem_iff.mpr ⟨hx, hω (succ x) (ω_succ_closed hxω)⟩,
            Or.inr (Or.inl ⟨x, hxω, rfl⟩)⟩) fun y hy ↦ ?_
        rcases (mem_sep_iff.mp hy).2 with h0 | ⟨n, _, h1⟩ | ⟨_, _, hzω, h2⟩
        · exact (mem_irrefl α ((kpair_iff.mp h0).1 ▸ hxα)).elim
        · have hxn := (kpair_iff.mp h1).1
          exact (kpair_iff.mp h1).2.trans (hxn ▸ rfl)
        · exact (hzω ((kpair_iff.mp h2).1 ▸ hxω)).elim
      · refine ExistsUnique.intro x (mem_sep_iff.mpr
          ⟨kpair_mem_iff.mpr ⟨hx, hxα⟩, Or.inr (Or.inr ⟨x, hxα, hxω, rfl⟩)⟩) fun y hy ↦ ?_
        rcases (mem_sep_iff.mp hy).2 with h0 | ⟨n, hn, h1⟩ | ⟨z, _, _, h2⟩
        · exact (mem_irrefl α ((kpair_iff.mp h0).1 ▸ hxα)).elim
        · exact (hxω ((kpair_iff.mp h1).1.symm ▸ hn)).elim
        · exact (kpair_iff.mp h2).2.trans (kpair_iff.mp h2).1.symm
  have hinj : Injective f := by
    intro x₁ x₂ y h₁ h₂
    rcases (mem_sep_iff.mp h₁).2 with h₁0 | ⟨n₁, hn₁, h₁s⟩ | ⟨z₁, _, hz₁ω, h₁i⟩ <;>
    rcases (mem_sep_iff.mp h₂).2 with h₂0 | ⟨n₂, hn₂, h₂s⟩ | ⟨z₂, _, hz₂ω, h₂i⟩
    · exact (kpair_iff.mp h₁0).1.trans (kpair_iff.mp h₂0).1.symm
    · exact (not_mem_empty (((kpair_iff.mp h₂s).2.symm.trans (kpair_iff.mp h₁0).2).trans zero_def
        ▸ mem_succ_self n₂)).elim
    · exact (hz₂ω ((kpair_iff.mp h₂i).2.symm.trans (kpair_iff.mp h₁0).2 ▸ zero_mem_ω)).elim
    · exact (not_mem_empty (((kpair_iff.mp h₁s).2.symm.trans (kpair_iff.mp h₂0).2).trans zero_def
        ▸ mem_succ_self n₁)).elim
    · have hEq := succ_inj.mp ((kpair_iff.mp h₁s).2.symm.trans (kpair_iff.mp h₂s).2)
      exact (kpair_iff.mp h₁s).1.trans (hEq ▸ (kpair_iff.mp h₂s).1.symm)
    · exact (hz₂ω ((kpair_iff.mp h₂i).2.symm.trans (kpair_iff.mp h₁s).2 ▸
        ω_succ_closed hn₁)).elim
    · exact (hz₁ω ((kpair_iff.mp h₁i).2.symm.trans (kpair_iff.mp h₂0).2 ▸ zero_mem_ω)).elim
    · exact (hz₁ω ((kpair_iff.mp h₁i).2.symm.trans (kpair_iff.mp h₂s).2 ▸
        ω_succ_closed hn₂)).elim
    · exact (kpair_iff.mp h₁i).1.trans ((kpair_iff.mp h₁i).2.symm.trans
        ((kpair_iff.mp h₂i).2.trans (kpair_iff.mp h₂i).1.symm))
  exact ⟨f, hmem, hinj⟩

/-! ### Initial ordinals (cardinals) -/

/-- `κ` is a cardinal (initial ordinal): an ordinal not equinumerous to any smaller ordinal. -/
def IsCardinal (κ : V) : Prop :=
  IsOrdinal κ ∧ ∀ α ∈ κ, ¬ α ≋ κ

instance IsCardinal.definable : ℒₛₑₜ-predicate[V] IsCardinal := by
  unfold IsCardinal; definability

namespace IsCardinal

lemma isOrdinal {κ : V} (h : IsCardinal κ) : IsOrdinal κ := h.1

lemma not_cardEQ_of_mem {κ α : V} (h : IsCardinal κ) (hα : α ∈ κ) : ¬ α ≋ κ := h.2 α hα

lemma eq_of_cardEQ {κ μ : V} (hκ : IsCardinal κ) (hμ : IsCardinal μ) (heq : κ ≋ μ) : κ = μ := by
  have : IsOrdinal κ := hκ.1
  have : IsOrdinal μ := hμ.1
  rcases IsOrdinal.mem_trichotomy κ μ with hlt | hEq | hgt
  · exact (hμ.2 κ hlt heq).elim
  · exact hEq
  · exact (hκ.2 μ hgt heq.symm).elim

lemma subset_of_cardEQ_of_isOrdinal {κ α : V} (hκ : IsCardinal κ) (hα : IsOrdinal α)
    (heq : κ ≋ α) : κ ⊆ α := by
  have : IsOrdinal κ := hκ.1
  rcases IsOrdinal.mem_trichotomy α κ with hlt | hEq | hgt
  · exact (hκ.2 α hlt heq.symm).elim
  · rw [hEq]
  · exact hα.transitive κ hgt

lemma subset_of_cardLE_of_isCardinal {κ μ : V} (hκ : IsCardinal κ) (hμ : IsCardinal μ)
    (hle : κ ≤# μ) : κ ⊆ μ := by
  have : IsOrdinal κ := hκ.1
  have : IsOrdinal μ := hμ.1
  rcases IsOrdinal.mem_trichotomy μ κ with hlt | hEq | hgt
  · exact (hκ.2 μ hlt ⟨cardLE_of_subset (hκ.1.transitive μ hlt), hle⟩).elim
  · rw [hEq]
  · exact hμ.1.transitive κ hgt

end IsCardinal

lemma not_isCardinal_succ_of_ω_subset {α : V} [IsOrdinal α] (hω : (ω : V) ⊆ α) :
    ¬ IsCardinal (succ α) :=
  fun h ↦ h.2 α (mem_succ_self α) (succ_cardEQ_self_of_ω_subset hω).symm

lemma isCardinal_of_mem_ω {n : V} (hn : n ∈ (ω : V)) : IsCardinal n := by
  refine ⟨IsOrdinal.nat hn, fun α hα heq ↦ ?_⟩
  have hαω : α ∈ (ω : V) := IsTransitive.ω.transitive n hn α hα
  have hsucc : succ α ⊆ n := fun x hx ↦ by
    rcases mem_succ_iff.mp hx with rfl | hxα
    · exact hα
    · exact (IsOrdinal.nat hn).transitive α hα x hxα
  exact not_cardLE_succ_of_mem_ω hαω (CardLE.trans (cardLE_of_subset hsucc) heq.ge)

lemma isCardinal_ω : IsCardinal (ω : V) := by
  refine ⟨IsOrdinal.ω, fun n hn heq ↦ ?_⟩
  have hsucc : succ n ⊆ (ω : V) := IsTransitive.ω.transitive (succ n) (ω_succ_closed hn)
  exact not_cardLE_succ_of_mem_ω hn (CardLE.trans (cardLE_of_subset hsucc) heq.ge)

lemma isLimitOrdinal_of_isCardinal_of_ω_subset {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    IsLimitOrdinal κ := by
  have : IsOrdinal κ := hκ.1
  rcases IsOrdinal.zero_or_succ_or_limit (α := κ) with h0 | ⟨α, hαord, hsucc⟩ | hlim
  · exact (not_mem_empty (h0 ▸ hω 0 zero_mem_ω)).elim
  · exfalso
    have hωα : (ω : V) ⊆ α := fun n hn ↦ by
      rcases mem_succ_iff.mp (hsucc ▸ hω (succ n) (ω_succ_closed hn)) with hEq | hmem
      · exact hEq ▸ mem_succ_self n
      · exact hαord.transitive (succ n) hmem n (mem_succ_self n)
    exact not_isCardinal_succ_of_ω_subset hωα (hsucc ▸ hκ)
  · exact hlim

/-- Every ordinal is equinumerous to a unique cardinal. -/
lemma exists_isCardinal_cardEQ_of_isOrdinal {α : V} (hα : IsOrdinal α) :
    ∃ κ, IsCardinal κ ∧ κ ≋ α := by
  have hP : ℒₛₑₜ-predicate[V] (fun ξ ↦ ξ ≋ α) := by definability
  obtain ⟨κ, hκeq, hleast⟩ := exists_minimal _ hP ⟨⟨α, hα⟩, CardEQ.refl α⟩
  refine ⟨κ.val, ⟨κ.ordinal, fun β hβ hβκ ↦ ?_⟩, hκeq⟩
  have hle : κ ≤ ⟨β, IsOrdinal.of_mem (h := κ.ordinal) hβ⟩ :=
    hleast ⟨β, IsOrdinal.of_mem (h := κ.ordinal) hβ⟩ (hβκ.trans hκeq)
  exact not_lt_of_ge hle hβ

/-- The union of a set of cardinals is a cardinal. -/
lemma isCardinal_sUnion {C : V} (hC : ∀ κ ∈ C, IsCardinal κ) : IsCardinal (⋃ˢ C) := by
  have hord : IsOrdinal (⋃ˢ C) := IsOrdinal.sUnion fun κ hκ ↦ (hC κ hκ).1
  refine ⟨hord, fun α hα heq ↦ ?_⟩
  obtain ⟨κ, hκC, hακ⟩ := mem_sUnion_iff.mp hα
  have hκsub : κ ⊆ ⋃ˢ C := subset_sUnion_of_mem hκC
  have hκα : κ ≋ α := ⟨CardLE.trans (cardLE_of_subset hκsub) heq.ge,
    cardLE_of_subset ((hC κ hκC).1.transitive α hακ)⟩
  exact (hC κ hκC).2 α hακ hκα.symm

/-! ### Cardinality of well-orderable sets -/

lemma existsUnique_isCardinal_cardEQ (X : V) (hX : ∃ κ, IsCardinal κ ∧ κ ≋ X) :
    ∃! κ : V, IsCardinal κ ∧ κ ≋ X := by
  obtain ⟨κ, hκ, hκX⟩ := hX
  exact ExistsUnique.intro κ ⟨hκ, hκX⟩ fun μ ⟨hμ, hμX⟩ ↦ hμ.eq_of_cardEQ hκ (hμX.trans hκX.symm)

/-- The cardinality of `X`: the unique cardinal equinumerous to `X` if `X` is well-orderable, and
`∅` otherwise. -/
noncomputable def card (X : V) : V := by
  classical
  exact if hX : ∃ κ, IsCardinal κ ∧ κ ≋ X then
    Classical.choose! (existsUnique_isCardinal_cardEQ X hX)
  else ∅

lemma card_spec {X : V} (hX : ∃ κ, IsCardinal κ ∧ κ ≋ X) :
    IsCardinal (card X) ∧ card X ≋ X := by
  simp only [card, hX, ↓reduceDIte]
  exact Classical.choose!_spec (existsUnique_isCardinal_cardEQ X hX)

lemma card_isCardinal {X : V} (hX : ∃ κ, IsCardinal κ ∧ κ ≋ X) : IsCardinal (card X) :=
  (card_spec hX).1

lemma card_cardEQ {X : V} (hX : ∃ κ, IsCardinal κ ∧ κ ≋ X) : card X ≋ X :=
  (card_spec hX).2

lemma card_eq_iff {X κ : V} (hX : ∃ μ, IsCardinal μ ∧ μ ≋ X) :
    κ = card X ↔ IsCardinal κ ∧ κ ≋ X := by
  simp only [card, hX, ↓reduceDIte]
  exact Classical.choose!_eq_iff_right (existsUnique_isCardinal_cardEQ X hX)

lemma card_eq_self_of_isCardinal {κ : V} (hκ : IsCardinal κ) : card κ = κ :=
  ((card_eq_iff ⟨κ, hκ, CardEQ.refl κ⟩).mpr ⟨hκ, CardEQ.refl κ⟩).symm

lemma card_isCardinal_of_isOrdinal {α : V} (hα : IsOrdinal α) : IsCardinal (card α) :=
  card_isCardinal (exists_isCardinal_cardEQ_of_isOrdinal hα)

lemma card_cardEQ_of_isOrdinal {α : V} (hα : IsOrdinal α) : card α ≋ α :=
  card_cardEQ (exists_isCardinal_cardEQ_of_isOrdinal hα)

lemma card_subset_of_isOrdinal {α : V} (hα : IsOrdinal α) : card α ⊆ α :=
  (card_isCardinal_of_isOrdinal hα).subset_of_cardEQ_of_isOrdinal hα (card_cardEQ_of_isOrdinal hα)

lemma cardLE_iff_card_subset_card {X Y : V} (hX : ∃ κ, IsCardinal κ ∧ κ ≋ X)
    (hY : ∃ μ, IsCardinal μ ∧ μ ≋ Y) : X ≤# Y ↔ card X ⊆ card Y := by
  constructor
  · intro hle
    exact (card_isCardinal hX).subset_of_cardLE_of_isCardinal (card_isCardinal hY)
      ((card_cardEQ hX).le.trans (hle.trans (card_cardEQ hY).ge))
  · intro hsub
    exact (card_cardEQ hX).ge.trans ((cardLE_of_subset hsub).trans (card_cardEQ hY).le)

lemma cardLE_iff_subset_of_isCardinal {κ μ : V} (hκ : IsCardinal κ) (hμ : IsCardinal μ) :
    κ ≤# μ ↔ κ ⊆ μ := by
  rw [cardLE_iff_card_subset_card ⟨κ, hκ, CardEQ.refl κ⟩ ⟨μ, hμ, CardEQ.refl μ⟩,
    card_eq_self_of_isCardinal hκ, card_eq_self_of_isCardinal hμ]

lemma card_eq_total_iff (X κ : V) :
    κ = card X ↔ (IsCardinal κ ∧ κ ≋ X) ∨ ((¬ ∃ μ, IsCardinal μ ∧ μ ≋ X) ∧ κ = ∅) := by
  by_cases hX : ∃ μ, IsCardinal μ ∧ μ ≋ X
  · simp [hX, card_eq_iff hX]
  · simp only [card, hX, ↓reduceDIte, not_false_eq_true, true_and]
    exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ (hX ⟨κ, h1, h2⟩).elim) id⟩

instance card.definable : ℒₛₑₜ-function₁[V] card := by
  have h : (fun κ X : V ↦ κ = card X) =
      fun κ X ↦ (IsCardinal κ ∧ κ ≋ X) ∨ ((¬ ∃ μ, IsCardinal μ ∧ μ ≋ X) ∧ κ = ∅) := by
    funext κ X; exact propext (card_eq_total_iff X κ)
  change ℒₛₑₜ-relation[V] (fun κ X ↦ κ = card X)
  rw [h]; definability

end Z

section ZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Hartogs' theorem -/

/-- Every set `X` admits an ordinal `α` with `¬ α ≤# X`. -/
theorem exists_ordinal_not_cardLE (X : V) : ∃ α : V, IsOrdinal α ∧ ¬ α ≤# X := by
  let F : V → V := fun p ↦ wellOrderTypeValTotal (kpair.π₁ p) (kpair.π₂ p)
  have hF : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  let H : V := repl F hF (℘ (X ×ˢ X) ×ˢ ℘ X)
  have hHord : ∀ α ∈ H, IsOrdinal α := by
    intro α hα
    obtain ⟨p, _, rfl⟩ := (repl_spec hF).mp hα
    by_cases hwo : IsWellOrderOn (kpair.π₁ p) (kpair.π₂ p)
    · simpa [F, hwo] using wellOrderTypeVal_isOrdinal _ _ hwo
    · simp [F, hwo]
  have hUord : IsOrdinal (⋃ˢ H) := IsOrdinal.sUnion hHord
  refine ⟨succ (⋃ˢ H), inferInstance, fun ⟨f, hf, hfInj⟩ ↦ ?_⟩
  let Y := range f
  have hYX : Y ⊆ X := range_subset_of_mem_function hf
  let S : V := {q ∈ Y ×ˢ Y ; ∃ a ∈ succ (⋃ˢ H), ∃ b ∈ succ (⋃ˢ H),
    a ∈ b ∧ q = ⟨f ‘ a, f ‘ b⟩ₖ}
  have hfIso : IsOrderIso (memRelOn (succ (⋃ˢ H))) (succ (⋃ˢ H)) S Y f := by
    have hmem : f ∈ Y ^ succ (⋃ˢ H) := by
      apply mem_function.intro
      · intro p hp
        obtain ⟨x, hx, y, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf p hp)
        exact kpair_mem_iff.mpr ⟨hx, mem_range_of_kpair_mem hp⟩
      · intro x hx
        obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf x hx
        have : IsFunction f := IsFunction.of_mem hf
        exact ExistsUnique.intro y hxy fun y' hy' ↦ IsFunction.unique hy' hxy
    refine ⟨hmem, hfInj, rfl, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    simp only [S, kpair_mem_memRelOn_iff, mem_sep_iff, kpair_mem_iff,
      value_mem_of_mem_function hmem hx₁, value_mem_of_mem_function hmem hx₂, true_and]
    constructor
    · rintro ⟨_, _, hlt⟩; exact ⟨x₁, hx₁, x₂, hx₂, hlt, rfl⟩
    · rintro ⟨a, ha, b, hb, hab, hEq⟩
      obtain ⟨h1, h2⟩ := kpair_iff.mp hEq
      have haEq : a = x₁ := by
        obtain ⟨y₁, _, hfa⟩ := exists_of_mem_function hf a ha
        obtain ⟨y₁', _, hfx₁⟩ := exists_of_mem_function hf x₁ hx₁
        have hy := (value_eq_of_kpair_mem hf hfa).symm.trans
          (h1.symm.trans (value_eq_of_kpair_mem hf hfx₁))
        exact hfInj a x₁ y₁ hfa (hy ▸ hfx₁)
      have hbEq : b = x₂ := by
        obtain ⟨y₂, _, hfb⟩ := exists_of_mem_function hf b hb
        obtain ⟨y₂', _, hfx₂⟩ := exists_of_mem_function hf x₂ hx₂
        have hy := (value_eq_of_kpair_mem hf hfb).symm.trans
          (h2.symm.trans (value_eq_of_kpair_mem hf hfx₂))
        exact hfInj b x₂ y₂ hfb (hy ▸ hfx₂)
      exact ⟨hx₁, hx₂, haEq ▸ hbEq ▸ hab⟩
  have hSwo : IsWellOrderOn S Y := wellOrderOn_memRelOn.of_isOrderIso sep_subset hfIso
  have hSpow : S ∈ ℘ (X ×ˢ X) := mem_power_iff.mpr fun p hp ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (sep_subset p hp)
    exact kpair_mem_iff.mpr ⟨hYX x hx, hYX y hy⟩
  have hYpow : Y ∈ ℘ X := mem_power_iff.mpr hYX
  have hEq : succ (⋃ˢ H) = F ⟨S, Y⟩ₖ := by
    simp only [F, kpair.π₁_kpair, kpair.π₂_kpair, wellOrderTypeValTotal_of_wellOrderOn hSwo]
    exact (wellOrderTypeVal_eq_iff_isOrderIso hSwo).mpr ⟨inferInstance, f, hfIso⟩
  have hMemH : succ (⋃ˢ H) ∈ H :=
    (repl_spec hF).mpr ⟨⟨S, Y⟩ₖ, kpair_mem_iff.mpr ⟨hSpow, hYpow⟩, hEq⟩
  exact mem_irrefl (⋃ˢ H) (mem_sUnion_iff.mpr ⟨succ (⋃ˢ H), hMemH, mem_succ_self (⋃ˢ H)⟩)

lemma existsUnique_hartogs (X : V) :
    ∃! α : V, IsOrdinal α ∧ ¬ α ≤# X ∧ ∀ ξ : V, IsOrdinal ξ → ¬ ξ ≤# X → α ⊆ ξ := by
  have hP : ℒₛₑₜ-predicate[V] (fun α ↦ ¬ α ≤# X) := by definability
  obtain ⟨α, hαord, hαX⟩ := exists_ordinal_not_cardLE X
  obtain ⟨β, hβX, hleast⟩ := exists_minimal _ hP ⟨⟨α, hαord⟩, hαX⟩
  refine ExistsUnique.intro β.val ⟨β.ordinal, hβX, fun ξ hξord hξX ↦
    Ordinal.le_def.mp (hleast ⟨ξ, hξord⟩ hξX)⟩ fun γ ⟨hγord, hγX, hγleast⟩ ↦ ?_
  exact subset_antisymm (hγleast β.val β.ordinal hβX) (Ordinal.le_def.mp (hleast ⟨γ, hγord⟩ hγX))

/-- **Hartogs' ordinal** `hartogs X`: the least ordinal not injecting into `X`. -/
noncomputable def hartogs (X : V) : V :=
  Classical.choose! (existsUnique_hartogs X)

lemma hartogs_spec (X : V) :
    IsOrdinal (hartogs X) ∧ ¬ hartogs X ≤# X ∧
    ∀ ξ : V, IsOrdinal ξ → ¬ ξ ≤# X → hartogs X ⊆ ξ :=
  Classical.choose!_spec (existsUnique_hartogs X)

lemma hartogs_isOrdinal (X : V) : IsOrdinal (hartogs X) := (hartogs_spec X).1

lemma hartogs_not_cardLE (X : V) : ¬ hartogs X ≤# X := (hartogs_spec X).2.1

lemma hartogs_least (X ξ : V) (hξ : IsOrdinal ξ) (hξX : ¬ ξ ≤# X) : hartogs X ⊆ ξ :=
  (hartogs_spec X).2.2 ξ hξ hξX

lemma hartogs_eq_iff (X α : V) :
    α = hartogs X ↔ IsOrdinal α ∧ ¬ α ≤# X ∧ ∀ ξ : V, IsOrdinal ξ → ¬ ξ ≤# X → α ⊆ ξ :=
  Classical.choose!_eq_iff_right (existsUnique_hartogs X)

def hartogs.dfn : SetTheorySemisentence 2 :=
  f“α X. !IsOrdinal.dfn α ∧ ¬!CardLE.dfn α X ∧ ∀ ξ, !IsOrdinal.dfn ξ → ¬!CardLE.dfn ξ X → α ⊆ ξ”

instance hartogs.defined : ℒₛₑₜ-function₁[V] hartogs via hartogs.dfn :=
  ⟨fun v ↦ by simp [hartogs.dfn, hartogs_eq_iff]⟩

instance hartogs.definable : ℒₛₑₜ-function₁[V] hartogs := hartogs.defined.to_definable

lemma hartogs_isCardinal (X : V) : IsCardinal (hartogs X) := by
  refine ⟨hartogs_isOrdinal X, fun α hα heq ↦ ?_⟩
  have hαord : IsOrdinal α := IsOrdinal.of_mem (h := hartogs_isOrdinal X) hα
  have hnot : ¬ α ≤# X := fun hle ↦ hartogs_not_cardLE X (heq.ge.trans hle)
  exact mem_irrefl α (hartogs_least X α hαord hnot α hα)

lemma mem_hartogs_of_isOrdinal {X α : V} (hα : IsOrdinal α) (hle : α ≤# X) : α ∈ hartogs X := by
  have : IsOrdinal (hartogs X) := hartogs_isOrdinal X
  rcases IsOrdinal.mem_trichotomy α (hartogs X) with hlt | hEq | hgt
  · exact hlt
  · exact (hartogs_not_cardLE X (hEq ▸ hle)).elim
  · exact (hartogs_not_cardLE X ((cardLE_of_subset (hα.transitive _ hgt)).trans hle)).elim

lemma self_mem_hartogs_of_isOrdinal {α : V} (hα : IsOrdinal α) : α ∈ hartogs α :=
  mem_hartogs_of_isOrdinal hα (CardLE.refl α)

lemma hartogs_least_cardinal_above {κ μ : V} (hκ : IsCardinal κ) (hμ : IsCardinal μ)
    (hlt : κ ∈ μ) : hartogs κ ⊆ μ := by
  apply hartogs_least κ μ hμ.1
  intro hle
  have hsub := hμ.subset_of_cardLE_of_isCardinal hκ hle
  exact mem_irrefl κ (hsub κ hlt)

end ZF

end FFL.FirstOrder.SetTheory
