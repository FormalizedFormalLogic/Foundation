module

public import Foundation.FirstOrder.SetTheory.Order.OrderType
public import Foundation.FirstOrder.SetTheory.Ordinal.Arithmetic

/-!
# Order sums, order products, and ordinal arithmetic

This file defines ordered disjoint unions (`orderedUnionRel`), tagged copies (`taggedRel`),
order sums (`orderSumCarrier`, `orderSumRel`), and anti-lexicographic order products
(`orderProdRel`) in `Z`, proves that sums and products of well-orders are well-orders, and proves
in `ZF` that the order types of the sum and product of two ordinals agree with ordinal addition
`ordAdd` and ordinal multiplication `ordMul`.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 2]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

section Z

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-! ### Transport of well-orders along order isomorphisms -/

lemma IsStrictLinearOrderOn.of_isOrderIso {R X S Y f : V} (hR : IsStrictLinearOrderOn R X)
    (hSsub : S ⊆ Y ×ˢ Y) (hf : IsOrderIso R X S Y f) : IsStrictLinearOrderOn S Y := by
  have inv_mem {y : V} (hy : y ∈ Y) : (inverse f) ‘ y ∈ X :=
    value_mem_of_mem_function hf.symm.1 hy
  refine ⟨hSsub, fun y hy hyy ↦ hR.irrefl (inv_mem hy) ((hf.symm.rel_iff hy hy).mp hyy),
    fun y₁ hy₁ y₂ hy₂ y₃ hy₃ h₁₂ h₂₃ ↦
      (hf.symm.rel_iff hy₁ hy₃).mpr (hR.trans (inv_mem hy₁) (inv_mem hy₂) (inv_mem hy₃)
        ((hf.symm.rel_iff hy₁ hy₂).mp h₁₂) ((hf.symm.rel_iff hy₂ hy₃).mp h₂₃)),
    fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  rcases hR.trichotomy (inv_mem hy₁) (inv_mem hy₂) with hlt | hEq | hgt
  · exact Or.inl ((hf.symm.rel_iff hy₁ hy₂).mpr hlt)
  · right; left
    obtain ⟨x₁, hx₁y₁⟩ := mem_range_iff.mp (hf.range_eq.symm ▸ hy₁)
    obtain ⟨x₂, hx₂y₂⟩ := mem_range_iff.mp (hf.range_eq.symm ▸ hy₂)
    have hxEq : x₁ = x₂ := by
      rw [value_inverse_eq hf.1 hf.2.1 hx₁y₁, value_inverse_eq hf.1 hf.2.1 hx₂y₂] at hEq
      exact hEq
    exact (value_eq_of_kpair_mem hf.1 hx₁y₁).symm.trans (hxEq ▸ value_eq_of_kpair_mem hf.1 hx₂y₂)
  · exact Or.inr (Or.inr ((hf.symm.rel_iff hy₂ hy₁).mpr hgt))

lemma IsWellOrderOn.of_isOrderIso {R X S Y f : V} (hR : IsWellOrderOn R X)
    (hSsub : S ⊆ Y ×ˢ Y) (hf : IsOrderIso R X S Y f) : IsWellOrderOn S Y := by
  refine ⟨hR.1.of_isOrderIso hSsub hf, fun A hAY hAne ↦ ?_⟩
  let B : V := {x ∈ X ; f ‘ x ∈ A}
  obtain ⟨y₀, hy₀A⟩ := hAne.nonempty
  obtain ⟨x₀, hx₀y₀⟩ := mem_range_iff.mp (hf.range_eq.symm ▸ hAY y₀ hy₀A)
  have hBne : IsNonempty B :=
    ⟨x₀, mem_sep_iff.mpr ⟨hf.domain_eq ▸ mem_domain_of_kpair_mem hx₀y₀,
      (value_eq_of_kpair_mem hf.1 hx₀y₀).symm ▸ hy₀A⟩⟩
  obtain ⟨m, hmB, hmin⟩ := hR.2 B sep_subset hBne
  obtain ⟨hmX, hfmA⟩ := mem_sep_iff.mp hmB
  refine ⟨f ‘ m, hfmA, fun a haA ↦ ?_⟩
  obtain ⟨x, hxa⟩ := mem_range_iff.mp (hf.range_eq.symm ▸ hAY a haA)
  have hxX : x ∈ X := hf.domain_eq ▸ mem_domain_of_kpair_mem hxa
  have hfx : f ‘ x = a := value_eq_of_kpair_mem hf.1 hxa
  rcases hmin x (mem_sep_iff.mpr ⟨hxX, hfx.symm ▸ haA⟩) with rfl | hlt
  · exact Or.inl hfx.symm
  · exact Or.inr (hfx ▸ (hf.rel_iff hmX hxX).mp hlt)

/-! ### Ordered disjoint union -/

/-- Ordered union relation placing all of `(X, R)` strictly before `(Y, S)` on `X ∪ Y`. -/
noncomputable def orderedUnionRel (R X S Y : V) : V :=
  {p ∈ (X ∪ Y) ×ˢ (X ∪ Y) ;
    ∃ x₁ x₂, p = ⟨x₁, x₂⟩ₖ ∧
      ((x₁ ∈ X ∧ x₂ ∈ X ∧ ⟨x₁, x₂⟩ₖ ∈ R) ∨
       (x₁ ∈ X ∧ x₂ ∈ Y) ∨
       (x₁ ∈ Y ∧ x₂ ∈ Y ∧ ⟨x₁, x₂⟩ₖ ∈ S))}

def orderedUnionRel.dfn : SetTheorySemisentence 5 :=
  f“T R X S Y.
    ∀ p, p ∈ T ↔
      p ∈ !prod.dfn (!union.dfn X Y) (!union.dfn X Y) ∧
      ∃ x₁ x₂, p = !kpair.dfn x₁ x₂ ∧
        ((x₁ ∈ X ∧ x₂ ∈ X ∧ !kpair.dfn x₁ x₂ ∈ R) ∨
         (x₁ ∈ X ∧ x₂ ∈ Y) ∨
         (x₁ ∈ Y ∧ x₂ ∈ Y ∧ !kpair.dfn x₁ x₂ ∈ S))”

instance orderedUnionRel.defined :
    ℒₛₑₜ-function₄[V] orderedUnionRel via orderedUnionRel.dfn :=
  ⟨fun v ↦ by simp [orderedUnionRel.dfn, orderedUnionRel]; simp only [mem_ext_iff, mem_sep_iff]⟩

instance orderedUnionRel.definable : ℒₛₑₜ-function₄[V] orderedUnionRel :=
  orderedUnionRel.defined.to_definable

lemma orderedUnionRel_subset_prod (R X S Y : V) :
    orderedUnionRel R X S Y ⊆ (X ∪ Y) ×ˢ (X ∪ Y) := sep_subset

@[simp] lemma kpair_mem_orderedUnionRel_iff {R X S Y a b : V} :
    ⟨a, b⟩ₖ ∈ orderedUnionRel R X S Y ↔
      (a ∈ X ∧ b ∈ X ∧ ⟨a, b⟩ₖ ∈ R) ∨ (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Y ∧ b ∈ Y ∧ ⟨a, b⟩ₖ ∈ S) := by
  simp [orderedUnionRel]; tauto

lemma orderedUnion_isStrictLinearOrderOn {R X S Y : V} (hdisj : X ∩ Y = ∅)
    (hR : IsStrictLinearOrderOn R X) (hS : IsStrictLinearOrderOn S Y) :
    IsStrictLinearOrderOn (orderedUnionRel R X S Y) (X ∪ Y) := by
  have not_both {z : V} (hzX : z ∈ X) (hzY : z ∈ Y) : False :=
    not_mem_empty (hdisj ▸ mem_inter_iff.mpr ⟨hzX, hzY⟩)
  refine ⟨orderedUnionRel_subset_prod R X S Y, ?_, ?_, ?_⟩
  · intro x hx hxx
    rcases kpair_mem_orderedUnionRel_iff.mp hxx with ⟨hxX, _, hRxx⟩ | ⟨hxX, hxY⟩ | ⟨hxY, _, hSxx⟩
    · exact hR.irrefl hxX hRxx
    · exact not_both hxX hxY
    · exact hS.irrefl hxY hSxx
  · intro x _ y _ z _ hxy hyz
    rcases kpair_mem_orderedUnionRel_iff.mp hxy with
      ⟨hxX, hyX, hRxy⟩ | ⟨hxX, hyY⟩ | ⟨hxY, hyY, hSxy⟩
    · rcases kpair_mem_orderedUnionRel_iff.mp hyz with
        ⟨_, hzX, hRyz⟩ | ⟨_, hzY⟩ | ⟨hyY, _, _⟩
      · exact kpair_mem_orderedUnionRel_iff.mpr
          (Or.inl ⟨hxX, hzX, hR.trans hxX hyX hzX hRxy hRyz⟩)
      · exact kpair_mem_orderedUnionRel_iff.mpr (Or.inr (Or.inl ⟨hxX, hzY⟩))
      · exact (not_both hyX hyY).elim
    · rcases kpair_mem_orderedUnionRel_iff.mp hyz with
        ⟨hyX, _, _⟩ | ⟨hyX, _⟩ | ⟨_, hzY, _⟩
      · exact (not_both hyX hyY).elim
      · exact (not_both hyX hyY).elim
      · exact kpair_mem_orderedUnionRel_iff.mpr (Or.inr (Or.inl ⟨hxX, hzY⟩))
    · rcases kpair_mem_orderedUnionRel_iff.mp hyz with
        ⟨hyX, _, _⟩ | ⟨hyX, _⟩ | ⟨_, hzY, hSyz⟩
      · exact (not_both hyX hyY).elim
      · exact (not_both hyX hyY).elim
      · exact kpair_mem_orderedUnionRel_iff.mpr
          (Or.inr (Or.inr ⟨hxY, hzY, hS.trans hxY hyY hzY hSxy hSyz⟩))
  · intro x hx y hy
    rcases mem_union_iff.mp hx with hxX | hxY
    · rcases mem_union_iff.mp hy with hyX | hyY
      · rcases hR.trichotomy hxX hyX with hlt | hEq | hgt
        · exact Or.inl (kpair_mem_orderedUnionRel_iff.mpr (Or.inl ⟨hxX, hyX, hlt⟩))
        · exact Or.inr (Or.inl hEq)
        · exact Or.inr (Or.inr (kpair_mem_orderedUnionRel_iff.mpr (Or.inl ⟨hyX, hxX, hgt⟩)))
      · exact Or.inl (kpair_mem_orderedUnionRel_iff.mpr (Or.inr (Or.inl ⟨hxX, hyY⟩)))
    · rcases mem_union_iff.mp hy with hyX | hyY
      · exact Or.inr (Or.inr (kpair_mem_orderedUnionRel_iff.mpr (Or.inr (Or.inl ⟨hyX, hxY⟩))))
      · rcases hS.trichotomy hxY hyY with hlt | hEq | hgt
        · exact Or.inl (kpair_mem_orderedUnionRel_iff.mpr (Or.inr (Or.inr ⟨hxY, hyY, hlt⟩)))
        · exact Or.inr (Or.inl hEq)
        · exact Or.inr (Or.inr (kpair_mem_orderedUnionRel_iff.mpr
            (Or.inr (Or.inr ⟨hyY, hxY, hgt⟩))))

lemma orderedUnion_isWellOrderOn {R X S Y : V} (hdisj : X ∩ Y = ∅)
    (hR : IsWellOrderOn R X) (hS : IsWellOrderOn S Y) :
    IsWellOrderOn (orderedUnionRel R X S Y) (X ∪ Y) := by
  refine ⟨orderedUnion_isStrictLinearOrderOn hdisj hR.1 hS.1, fun A hA hAne ↦ ?_⟩
  by_cases hAX : IsNonempty (A ∩ X)
  · obtain ⟨m, hmAX, hmin⟩ := hR.2 (A ∩ X) (fun _ h ↦ (mem_inter_iff.mp h).2) hAX
    obtain ⟨hmA, hmX⟩ := mem_inter_iff.mp hmAX
    refine ⟨m, hmA, fun a haA ↦ ?_⟩
    rcases mem_union_iff.mp (hA a haA) with haX | haY
    · rcases hmin a (mem_inter_iff.mpr ⟨haA, haX⟩) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (kpair_mem_orderedUnionRel_iff.mpr (Or.inl ⟨hmX, haX, hlt⟩))
    · exact Or.inr (kpair_mem_orderedUnionRel_iff.mpr (Or.inr (Or.inl ⟨hmX, haY⟩)))
  · have hAY : A ⊆ Y := fun a haA ↦ by
      rcases mem_union_iff.mp (hA a haA) with haX | haY
      · exact (hAX ⟨a, mem_inter_iff.mpr ⟨haA, haX⟩⟩).elim
      · exact haY
    obtain ⟨m, hmA, hmin⟩ := hS.2 A hAY hAne
    refine ⟨m, hmA, fun a haA ↦ ?_⟩
    rcases hmin a haA with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (kpair_mem_orderedUnionRel_iff.mpr (Or.inr (Or.inr ⟨hAY m hmA, hAY a haA, hlt⟩)))

lemma orderedUnionRel_isOrderIso_of_componentIsos {R X S Y R' X' S' Y' f g : V}
    (hdisj : X ∩ Y = ∅) (hdisj' : X' ∩ Y' = ∅)
    (hf : IsOrderIso R X R' X' f) (hg : IsOrderIso S Y S' Y' g) :
    IsOrderIso (orderedUnionRel R X S Y) (X ∪ Y) (orderedUnionRel R' X' S' Y') (X' ∪ Y')
      (f ∪ g) := by
  have not_both {z : V} (hzX : z ∈ X) (hzY : z ∈ Y) : False :=
    not_mem_empty (hdisj ▸ mem_inter_iff.mpr ⟨hzX, hzY⟩)
  have not_both' {z : V} (hzX' : z ∈ X') (hzY' : z ∈ Y') : False :=
    not_mem_empty (hdisj' ▸ mem_inter_iff.mpr ⟨hzX', hzY'⟩)
  have hmem : f ∪ g ∈ (X' ∪ Y') ^ (X ∪ Y) := by
    apply mem_function.intro
    · intro p hp
      rcases mem_union_iff.mp hp with hpf | hpg
      · obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf.1 p hpf)
        exact kpair_mem_iff.mpr ⟨mem_union_iff.mpr (Or.inl hx), mem_union_iff.mpr (Or.inl hy)⟩
      · obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hg.1 p hpg)
        exact kpair_mem_iff.mpr ⟨mem_union_iff.mpr (Or.inr hx), mem_union_iff.mpr (Or.inr hy)⟩
    · intro x hx
      rcases mem_union_iff.mp hx with hxX | hxY
      · obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf.1 x hxX
        refine ExistsUnique.intro y (mem_union_iff.mpr (Or.inl hxy)) fun y' hy' ↦ ?_
        rcases mem_union_iff.mp hy' with h' | h'
        · have : IsFunction f := IsFunction.of_mem hf.1
          exact IsFunction.unique h' hxy
        · exact (not_both hxX (hg.domain_eq ▸ mem_domain_of_kpair_mem h')).elim
      · obtain ⟨y, _, hxy⟩ := exists_of_mem_function hg.1 x hxY
        refine ExistsUnique.intro y (mem_union_iff.mpr (Or.inr hxy)) fun y' hy' ↦ ?_
        rcases mem_union_iff.mp hy' with h' | h'
        · exact (not_both (hf.domain_eq ▸ mem_domain_of_kpair_mem h') hxY).elim
        · have : IsFunction g := IsFunction.of_mem hg.1
          exact IsFunction.unique h' hxy
  have hinj : Injective (f ∪ g) := by
    intro x₁ x₂ y h₁ h₂
    rcases mem_union_iff.mp h₁ with h₁f | h₁g <;> rcases mem_union_iff.mp h₂ with h₂f | h₂g
    · exact hf.2.1 x₁ x₂ y h₁f h₂f
    · exact (not_both' (hf.range_eq ▸ mem_range_of_kpair_mem h₁f)
        (hg.range_eq ▸ mem_range_of_kpair_mem h₂g)).elim
    · exact (not_both' (hf.range_eq ▸ mem_range_of_kpair_mem h₂f)
        (hg.range_eq ▸ mem_range_of_kpair_mem h₁g)).elim
    · exact hg.2.1 x₁ x₂ y h₁g h₂g
  have hran : range (f ∪ g) = X' ∪ Y' := by
    ext y
    simp only [mem_range_iff, mem_union_iff]
    constructor
    · rintro ⟨x, hxf | hxg⟩
      · exact Or.inl (hf.range_eq ▸ mem_range_of_kpair_mem hxf)
      · exact Or.inr (hg.range_eq ▸ mem_range_of_kpair_mem hxg)
    · rintro (hyX' | hyY')
      · obtain ⟨x, hxy⟩ := mem_range_iff.mp (hf.range_eq.symm ▸ hyX')
        exact ⟨x, Or.inl hxy⟩
      · obtain ⟨x, hxy⟩ := mem_range_iff.mp (hg.range_eq.symm ▸ hyY')
        exact ⟨x, Or.inr hxy⟩
  have hvalX {x : V} (hx : x ∈ X) : (f ∪ g) ‘ x = f ‘ x := by
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf.1 x hx
    exact (value_eq_of_kpair_mem hmem (mem_union_iff.mpr (Or.inl hxy))).trans
      (value_eq_of_kpair_mem hf.1 hxy).symm
  have hvalY {x : V} (hx : x ∈ Y) : (f ∪ g) ‘ x = g ‘ x := by
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function hg.1 x hx
    exact (value_eq_of_kpair_mem hmem (mem_union_iff.mpr (Or.inr hxy))).trans
      (value_eq_of_kpair_mem hg.1 hxy).symm
  refine ⟨hmem, hinj, hran, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rcases mem_union_iff.mp hx₁ with hx₁X | hx₁Y <;> rcases mem_union_iff.mp hx₂ with hx₂X | hx₂Y
  · have hv₁ := value_mem_of_mem_function hf.1 hx₁X
    have hv₂ := value_mem_of_mem_function hf.1 hx₂X
    rw [hvalX hx₁X, hvalX hx₂X]
    simp only [kpair_mem_orderedUnionRel_iff]
    constructor
    · rintro (⟨_, _, hR⟩ | ⟨_, hY⟩ | ⟨hY, _, _⟩)
      · exact Or.inl ⟨hv₁, hv₂, (hf.rel_iff hx₁X hx₂X).mp hR⟩
      · exact (not_both hx₂X hY).elim
      · exact (not_both hx₁X hY).elim
    · rintro (⟨_, _, hR'⟩ | ⟨_, hY'⟩ | ⟨hY', _, _⟩)
      · exact Or.inl ⟨hx₁X, hx₂X, (hf.rel_iff hx₁X hx₂X).mpr hR'⟩
      · exact (not_both' hv₂ hY').elim
      · exact (not_both' hv₁ hY').elim
  · rw [hvalX hx₁X, hvalY hx₂Y]
    simp only [kpair_mem_orderedUnionRel_iff]
    exact ⟨fun _ ↦ Or.inr (Or.inl ⟨value_mem_of_mem_function hf.1 hx₁X,
      value_mem_of_mem_function hg.1 hx₂Y⟩), fun _ ↦ Or.inr (Or.inl ⟨hx₁X, hx₂Y⟩)⟩
  · have hv₁ := value_mem_of_mem_function hg.1 hx₁Y
    have hv₂ := value_mem_of_mem_function hf.1 hx₂X
    rw [hvalY hx₁Y, hvalX hx₂X]
    simp only [kpair_mem_orderedUnionRel_iff]
    constructor
    · rintro (⟨hX, _, _⟩ | ⟨hX, _⟩ | ⟨_, hY, _⟩)
      · exact (not_both hX hx₁Y).elim
      · exact (not_both hX hx₁Y).elim
      · exact (not_both hx₂X hY).elim
    · rintro (⟨hX', _, _⟩ | ⟨hX', _⟩ | ⟨_, hY', _⟩)
      · exact (not_both' hX' hv₁).elim
      · exact (not_both' hX' hv₁).elim
      · exact (not_both' hv₂ hY').elim
  · have hv₁ := value_mem_of_mem_function hg.1 hx₁Y
    have hv₂ := value_mem_of_mem_function hg.1 hx₂Y
    rw [hvalY hx₁Y, hvalY hx₂Y]
    simp only [kpair_mem_orderedUnionRel_iff]
    constructor
    · rintro (⟨hX, _, _⟩ | ⟨hX, _⟩ | ⟨_, _, hS⟩)
      · exact (not_both hX hx₁Y).elim
      · exact (not_both hX hx₁Y).elim
      · exact Or.inr (Or.inr ⟨hv₁, hv₂, (hg.rel_iff hx₁Y hx₂Y).mp hS⟩)
    · rintro (⟨hX', _, _⟩ | ⟨hX', _⟩ | ⟨_, _, hS'⟩)
      · exact (not_both' hX' hv₁).elim
      · exact (not_both' hX' hv₁).elim
      · exact Or.inr (Or.inr ⟨hx₁Y, hx₂Y, (hg.rel_iff hx₁Y hx₂Y).mpr hS'⟩)

/-! ### Tagged copies and disjoint order sum -/

/-- Copy of relation `R` on `X ×ˢ {i}`. -/
noncomputable def taggedRel (R X i : V) : V :=
  {p ∈ (X ×ˢ {i}) ×ˢ (X ×ˢ {i}) ;
    ∃ x₁ x₂, p = ⟨⟨x₁, i⟩ₖ, ⟨x₂, i⟩ₖ⟩ₖ ∧ ⟨x₁, x₂⟩ₖ ∈ R}

def taggedRel.dfn : SetTheorySemisentence 4 :=
  f“T R X i.
    ∀ p, p ∈ T ↔
      p ∈ !prod.dfn (!prod.dfn X (!singleton.dfn i)) (!prod.dfn X (!singleton.dfn i)) ∧
      ∃ x₁ x₂, p = !kpair.dfn (!kpair.dfn x₁ i) (!kpair.dfn x₂ i) ∧ !kpair.dfn x₁ x₂ ∈ R”

instance taggedRel.defined : ℒₛₑₜ-function₃[V] taggedRel via taggedRel.dfn :=
  ⟨fun v ↦ by simp [taggedRel.dfn, taggedRel]; simp only [mem_ext_iff, mem_sep_iff]⟩

instance taggedRel.definable : ℒₛₑₜ-function₃[V] taggedRel := taggedRel.defined.to_definable

@[simp] lemma kpair_mem_taggedRel_iff {R X i x₁ x₂ : V} :
    ⟨⟨x₁, i⟩ₖ, ⟨x₂, i⟩ₖ⟩ₖ ∈ taggedRel R X i ↔ x₁ ∈ X ∧ x₂ ∈ X ∧ ⟨x₁, x₂⟩ₖ ∈ R := by
  simp [taggedRel, and_assoc]

lemma taggedRel_isOrderIso (R X i : V) :
    ∃ f, IsOrderIso R X (taggedRel R X i) (X ×ˢ {i}) f := by
  let F : V → V := fun x ↦ ⟨x, i⟩ₖ
  have hF : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  have hmap : ∀ x ∈ X, F x ∈ X ×ˢ {i} := fun x hx ↦ kpair_mem_iff.mpr ⟨hx, by simp⟩
  refine ⟨graphOfDefinable X (X ×ˢ {i}) F hF, graphOfDefinable_mem_function hF hmap, ?_, ?_, ?_⟩
  · intro x₁ x₂ y h₁ h₂
    obtain ⟨_, _, hy₁⟩ := kpair_mem_graphOfDefinable_iff.mp h₁
    obtain ⟨_, _, hy₂⟩ := kpair_mem_graphOfDefinable_iff.mp h₂
    exact (kpair_iff.mp (hy₁.symm.trans hy₂)).1
  · ext p
    simp only [mem_range_iff, kpair_mem_graphOfDefinable_iff]
    constructor
    · rintro ⟨x, hx, hp, _⟩; exact hp
    · intro hp
      obtain ⟨x, hx, j, hj, rfl⟩ := mem_prod_iff.mp hp
      have hjEq : j = i := mem_singleton_iff.mp hj
      exact ⟨x, hx, kpair_mem_iff.mpr ⟨hx, hj⟩, hjEq ▸ rfl⟩
  · intro x₁ hx₁ x₂ hx₂
    rw [value_graphOfDefinable hF hmap hx₁, value_graphOfDefinable hF hmap hx₂]
    simp [F, hx₁, hx₂]

/-- Disjoint sum carrier `(X ×ˢ {0}) ∪ (Y ×ˢ {1})`. -/
noncomputable def orderSumCarrier (X Y : V) : V := (X ×ˢ {0}) ∪ (Y ×ˢ {1})

def orderSumCarrier.dfn : SetTheorySemisentence 3 :=
  f“C X Y.
    ∃ z o, !isEmpty z ∧ !succ.dfn o z ∧
      C = !union.dfn (!prod.dfn X (!singleton.dfn z)) (!prod.dfn Y (!singleton.dfn o))”

instance orderSumCarrier.defined :
    ℒₛₑₜ-function₂[V] orderSumCarrier via orderSumCarrier.dfn :=
  ⟨fun v ↦ by simp [orderSumCarrier.dfn, orderSumCarrier, zero_def, one_def, succ]⟩

instance orderSumCarrier.definable : ℒₛₑₜ-function₂[V] orderSumCarrier :=
  orderSumCarrier.defined.to_definable

lemma disjoint_tagged_zero_one (X Y : V) : (X ×ˢ {(0 : V)}) ∩ (Y ×ˢ {(1 : V)}) = ∅ := by
  ext p
  simp only [mem_inter_iff, not_mem_empty, iff_false]
  rintro ⟨h0, h1⟩
  obtain ⟨x, _, i, hi0, rfl⟩ := mem_prod_iff.mp h0
  have hEq0 : i = 0 := mem_singleton_iff.mp hi0
  have hEq1 : i = 1 := mem_singleton_iff.mp (kpair_mem_iff.mp h1).2
  exact zero_ne_one (hEq0.symm.trans hEq1)

/-- Strict order sum relation on `orderSumCarrier X Y`. -/
noncomputable def orderSumRel (R X S Y : V) : V :=
  orderedUnionRel (taggedRel R X 0) (X ×ˢ {0}) (taggedRel S Y 1) (Y ×ˢ {1})

def orderSumRel.dfn : SetTheorySemisentence 5 :=
  f“T R X S Y.
    ∃ z o, !isEmpty z ∧ !succ.dfn o z ∧
      T = !orderedUnionRel.dfn
        (!taggedRel.dfn R X z) (!prod.dfn X (!singleton.dfn z))
        (!taggedRel.dfn S Y o) (!prod.dfn Y (!singleton.dfn o))”

instance orderSumRel.defined : ℒₛₑₜ-function₄[V] orderSumRel via orderSumRel.dfn :=
  ⟨fun v ↦ by simp [orderSumRel.dfn, orderSumRel, zero_def, one_def, succ]⟩

instance orderSumRel.definable : ℒₛₑₜ-function₄[V] orderSumRel :=
  orderSumRel.defined.to_definable

@[simp] lemma kpair_mem_orderSumRel_left_left_iff {R X S Y x₁ x₂ : V} :
    ⟨⟨x₁, 0⟩ₖ, ⟨x₂, 0⟩ₖ⟩ₖ ∈ orderSumRel R X S Y ↔ x₁ ∈ X ∧ x₂ ∈ X ∧ ⟨x₁, x₂⟩ₖ ∈ R := by
  simp [orderSumRel, zero_ne_one]; tauto

@[simp] lemma kpair_mem_orderSumRel_left_right_iff {R X S Y x y : V} :
    ⟨⟨x, 0⟩ₖ, ⟨y, 1⟩ₖ⟩ₖ ∈ orderSumRel R X S Y ↔ x ∈ X ∧ y ∈ Y := by
  simp [orderSumRel, zero_ne_one, zero_ne_one.symm]

@[simp] lemma kpair_mem_orderSumRel_right_right_iff {R X S Y y₁ y₂ : V} :
    ⟨⟨y₁, 1⟩ₖ, ⟨y₂, 1⟩ₖ⟩ₖ ∈ orderSumRel R X S Y ↔ y₁ ∈ Y ∧ y₂ ∈ Y ∧ ⟨y₁, y₂⟩ₖ ∈ S := by
  simp [orderSumRel, zero_ne_one.symm]; tauto

@[simp] lemma kpair_mem_orderSumRel_right_left_iff {R X S Y y x : V} :
    ⟨⟨y, 1⟩ₖ, ⟨x, 0⟩ₖ⟩ₖ ∈ orderSumRel R X S Y ↔ False := by
  simp [orderSumRel, zero_ne_one, zero_ne_one.symm]

lemma orderSum_isStrictLinearOrderOn {R X S Y : V}
    (hR : IsStrictLinearOrderOn R X) (hS : IsStrictLinearOrderOn S Y) :
    IsStrictLinearOrderOn (orderSumRel R X S Y) (orderSumCarrier X Y) := by
  obtain ⟨f, hf⟩ := taggedRel_isOrderIso R X 0
  obtain ⟨g, hg⟩ := taggedRel_isOrderIso S Y 1
  exact orderedUnion_isStrictLinearOrderOn (disjoint_tagged_zero_one X Y)
    (hR.of_isOrderIso sep_subset hf) (hS.of_isOrderIso sep_subset hg)

lemma orderSum_isWellOrderOn {R X S Y : V}
    (hR : IsWellOrderOn R X) (hS : IsWellOrderOn S Y) :
    IsWellOrderOn (orderSumRel R X S Y) (orderSumCarrier X Y) := by
  obtain ⟨f, hf⟩ := taggedRel_isOrderIso R X 0
  obtain ⟨g, hg⟩ := taggedRel_isOrderIso S Y 1
  exact orderedUnion_isWellOrderOn (disjoint_tagged_zero_one X Y)
    (hR.of_isOrderIso sep_subset hf) (hS.of_isOrderIso sep_subset hg)

lemma orderSum_isOrderIso_orderedUnion {R X S Y : V} (hdisj : X ∩ Y = ∅) :
    ∃ f, IsOrderIso (orderSumRel R X S Y) (orderSumCarrier X Y)
      (orderedUnionRel R X S Y) (X ∪ Y) f := by
  obtain ⟨f, hf⟩ := taggedRel_isOrderIso R X 0
  obtain ⟨g, hg⟩ := taggedRel_isOrderIso S Y 1
  exact ⟨_, orderedUnionRel_isOrderIso_of_componentIsos (disjoint_tagged_zero_one X Y) hdisj
    hf.symm hg.symm⟩

/-! ### Anti-lexicographic order product -/

/-- Anti-lexicographic product relation on `X ×ˢ Y` (comparing second coordinates first, so
`(α, ∈) ×ₗ (β, ∈)` has order type `α * β`). -/
noncomputable def orderProdRel (R X S Y : V) : V :=
  {p ∈ (X ×ˢ Y) ×ˢ (X ×ˢ Y) ;
    ∃ x₁ y₁ x₂ y₂, p = ⟨⟨x₁, y₁⟩ₖ, ⟨x₂, y₂⟩ₖ⟩ₖ ∧
      (⟨y₁, y₂⟩ₖ ∈ S ∨ (y₁ = y₂ ∧ ⟨x₁, x₂⟩ₖ ∈ R))}

def orderProdRel.dfn : SetTheorySemisentence 5 :=
  f“T R X S Y.
    ∀ p, p ∈ T ↔
      p ∈ !prod.dfn (!prod.dfn X Y) (!prod.dfn X Y) ∧
      ∃ x₁ y₁ x₂ y₂, p = !kpair.dfn (!kpair.dfn x₁ y₁) (!kpair.dfn x₂ y₂) ∧
        (!kpair.dfn y₁ y₂ ∈ S ∨ (y₁ = y₂ ∧ !kpair.dfn x₁ x₂ ∈ R))”

instance orderProdRel.defined : ℒₛₑₜ-function₄[V] orderProdRel via orderProdRel.dfn :=
  ⟨fun v ↦ by simp [orderProdRel.dfn, orderProdRel]; simp only [mem_ext_iff, mem_sep_iff]⟩

instance orderProdRel.definable : ℒₛₑₜ-function₄[V] orderProdRel :=
  orderProdRel.defined.to_definable

lemma orderProdRel_subset_prod (R X S Y : V) :
    orderProdRel R X S Y ⊆ (X ×ˢ Y) ×ˢ (X ×ˢ Y) := sep_subset

@[simp] lemma kpair_mem_orderProdRel_iff {R X S Y x₁ y₁ x₂ y₂ : V} :
    ⟨⟨x₁, y₁⟩ₖ, ⟨x₂, y₂⟩ₖ⟩ₖ ∈ orderProdRel R X S Y ↔
      x₁ ∈ X ∧ y₁ ∈ Y ∧ x₂ ∈ X ∧ y₂ ∈ Y ∧
      (⟨y₁, y₂⟩ₖ ∈ S ∨ (y₁ = y₂ ∧ ⟨x₁, x₂⟩ₖ ∈ R)) := by
  simp [orderProdRel, and_assoc]

lemma orderProd_isStrictLinearOrderOn {R X S Y : V}
    (hR : IsStrictLinearOrderOn R X) (hS : IsStrictLinearOrderOn S Y) :
    IsStrictLinearOrderOn (orderProdRel R X S Y) (X ×ˢ Y) := by
  refine ⟨orderProdRel_subset_prod R X S Y, ?_, ?_, ?_⟩
  · intro p hp hpp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    rcases (kpair_mem_orderProdRel_iff.mp hpp).2.2.2.2 with hSy | ⟨_, hRx⟩
    · exact hS.irrefl hy hSy
    · exact hR.irrefl hx hRx
  · intro p hp q hq r hr hpq hqr
    obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := mem_prod_iff.mp hq
    obtain ⟨x₃, hx₃, y₃, hy₃, rfl⟩ := mem_prod_iff.mp hr
    refine kpair_mem_orderProdRel_iff.mpr ⟨hx₁, hy₁, hx₃, hy₃, ?_⟩
    rcases (kpair_mem_orderProdRel_iff.mp hpq).2.2.2.2 with h₁₂ | ⟨rfl, hx₁₂⟩ <;>
    rcases (kpair_mem_orderProdRel_iff.mp hqr).2.2.2.2 with h₂₃ | ⟨rfl, hx₂₃⟩
    · exact Or.inl (hS.trans hy₁ hy₂ hy₃ h₁₂ h₂₃)
    · exact Or.inl h₁₂
    · exact Or.inl h₂₃
    · exact Or.inr ⟨rfl, hR.trans hx₁ hx₂ hx₃ hx₁₂ hx₂₃⟩
  · intro p hp q hq
    obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := mem_prod_iff.mp hq
    rcases hS.trichotomy hy₁ hy₂ with hlt | rfl | hgt
    · exact Or.inl (kpair_mem_orderProdRel_iff.mpr ⟨hx₁, hy₁, hx₂, hy₂, Or.inl hlt⟩)
    · rcases hR.trichotomy hx₁ hx₂ with hlt | rfl | hgt
      · exact Or.inl (kpair_mem_orderProdRel_iff.mpr ⟨hx₁, hy₁, hx₂, hy₁, Or.inr ⟨rfl, hlt⟩⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr
          (kpair_mem_orderProdRel_iff.mpr ⟨hx₂, hy₁, hx₁, hy₁, Or.inr ⟨rfl, hgt⟩⟩))
    · exact Or.inr (Or.inr (kpair_mem_orderProdRel_iff.mpr ⟨hx₂, hy₂, hx₁, hy₁, Or.inl hgt⟩))

lemma orderProd_isWellOrderOn {R X S Y : V}
    (hR : IsWellOrderOn R X) (hS : IsWellOrderOn S Y) :
    IsWellOrderOn (orderProdRel R X S Y) (X ×ˢ Y) := by
  refine ⟨orderProd_isStrictLinearOrderOn hR.1 hS.1, fun A hA hAne ↦ ?_⟩
  let AY : V := {y ∈ Y ; ∃ x ∈ X, ⟨x, y⟩ₖ ∈ A}
  obtain ⟨p₀, hp₀A⟩ := hAne.nonempty
  obtain ⟨x₀, hx₀, y₀, hy₀, rfl⟩ := mem_prod_iff.mp (hA p₀ hp₀A)
  have hAYne : IsNonempty AY := ⟨y₀, mem_sep_iff.mpr ⟨hy₀, x₀, hx₀, hp₀A⟩⟩
  obtain ⟨ym, hymAY, hminY⟩ := hS.2 AY sep_subset hAYne
  obtain ⟨hymY, x₁, hx₁X, hx₁mA⟩ := mem_sep_iff.mp hymAY
  let AX : V := {x ∈ X ; ⟨x, ym⟩ₖ ∈ A}
  have hAXne : IsNonempty AX := ⟨x₁, mem_sep_iff.mpr ⟨hx₁X, hx₁mA⟩⟩
  obtain ⟨xm, hxmAX, hminX⟩ := hR.2 AX sep_subset hAXne
  obtain ⟨hxmX, hmA⟩ := mem_sep_iff.mp hxmAX
  refine ⟨⟨xm, ym⟩ₖ, hmA, fun a haA ↦ ?_⟩
  obtain ⟨x, hxX, y, hyY, rfl⟩ := mem_prod_iff.mp (hA a haA)
  rcases hminY y (mem_sep_iff.mpr ⟨hyY, x, hxX, haA⟩) with rfl | hylt
  · rcases hminX x (mem_sep_iff.mpr ⟨hxX, haA⟩) with rfl | hxlt
    · exact Or.inl rfl
    · exact Or.inr (kpair_mem_orderProdRel_iff.mpr ⟨hxmX, hymY, hxX, hymY, Or.inr ⟨rfl, hxlt⟩⟩)
  · exact Or.inr (kpair_mem_orderProdRel_iff.mpr ⟨hxmX, hymY, hxX, hyY, Or.inl hylt⟩)

end Z

section ZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Order types of ordinal sums and products -/

/-- The order sum of `(α, ∈)` and `(β, ∈)` is order-isomorphic to `(ordAdd α β, ∈)`. -/
theorem ordAdd_isOrderIso_orderSum {α β : V} [hα : IsOrdinal α] [hβ : IsOrdinal β] :
    ∃ f, IsOrderIso (orderSumRel (memRelOn α) α (memRelOn β) β) (orderSumCarrier α β)
      (memRelOn (ordAdd α β)) (ordAdd α β) f := by
  let S := ordAdd α β \ α
  have hdisj : α ∩ S = ∅ := by
    ext x; simp only [S, mem_inter_iff, mem_sdiff_iff, not_mem_empty, iff_false]; tauto
  have hunion : α ∪ S = ordAdd α β := by
    ext x
    simp only [S, mem_union_iff, mem_sdiff_iff]
    refine ⟨fun h ↦ h.elim (subset_ordAdd_left α β x) And.left, fun hx ↦ ?_⟩
    by_cases hxa : x ∈ α
    · exact Or.inl hxa
    · exact Or.inr ⟨hx, hxa⟩
  have hrelEq : orderedUnionRel (memRelOn α) α (memRelOn S) S = memRelOn (ordAdd α β) := by
    ext p
    constructor
    · intro hp
      obtain ⟨_, x₁, x₂, rfl, hcase⟩ := mem_sep_iff.mp hp
      have hp' : ⟨x₁, x₂⟩ₖ ∈ (ordAdd α β) ×ˢ (ordAdd α β) := by
        rw [← hunion]; exact (mem_sep_iff.mp hp).1
      obtain ⟨hx₁, hx₂⟩ := kpair_mem_iff.mp hp'
      refine kpair_mem_memRelOn_iff.mpr ⟨hx₁, hx₂, ?_⟩
      rcases hcase with ⟨_, _, h⟩ | ⟨hx₁α, hx₂S⟩ | ⟨_, _, h⟩
      · exact (kpair_mem_memRelOn_iff.mp h).2.2
      · have : IsOrdinal x₁ := IsOrdinal.of_mem hx₁α
        have : IsOrdinal x₂ := IsOrdinal.of_mem (mem_sdiff_iff.mp hx₂S).1
        rcases IsOrdinal.mem_trichotomy x₁ x₂ with hlt | rfl | hgt
        · exact hlt
        · exact ((mem_sdiff_iff.mp hx₂S).2 hx₁α).elim
        · exact ((mem_sdiff_iff.mp hx₂S).2 (hα.transitive x₁ hx₁α x₂ hgt)).elim
      · exact (kpair_mem_memRelOn_iff.mp h).2.2
    · intro hp
      obtain ⟨hp', x₁, x₂, rfl, hlt⟩ := mem_sep_iff.mp hp
      obtain ⟨hx₁, hx₂⟩ := kpair_mem_iff.mp hp'
      refine kpair_mem_orderedUnionRel_iff.mpr ?_
      by_cases h₁ : x₁ ∈ α <;> by_cases h₂ : x₂ ∈ α
      · exact Or.inl ⟨h₁, h₂, kpair_mem_memRelOn_iff.mpr ⟨h₁, h₂, hlt⟩⟩
      · exact Or.inr (Or.inl ⟨h₁, mem_sdiff_iff.mpr ⟨hx₂, h₂⟩⟩)
      · exact (h₁ (hα.transitive x₂ h₂ x₁ hlt)).elim
      · have hs₁ : x₁ ∈ S := mem_sdiff_iff.mpr ⟨hx₁, h₁⟩
        have hs₂ : x₂ ∈ S := mem_sdiff_iff.mpr ⟨hx₂, h₂⟩
        exact Or.inr (Or.inr ⟨hs₁, hs₂, kpair_mem_memRelOn_iff.mpr ⟨hs₁, hs₂, hlt⟩⟩)
  have hF : ℒₛₑₜ-function₁[V] (ordAdd α) := by definability
  have hmap : ∀ ξ ∈ β, ordAdd α ξ ∈ S := by
    intro ξ hξ
    have : IsOrdinal ξ := IsOrdinal.of_mem hξ
    refine mem_sdiff_iff.mpr ⟨ordAdd_strictMono_right α hξ, fun hmem ↦ ?_⟩
    exact mem_irrefl (ordAdd α ξ) (subset_ordAdd_left α ξ _ hmem)
  have hg : IsOrderIso (memRelOn β) β (memRelOn S) S (graphOfDefinable β S (ordAdd α) hF) := by
    refine ⟨graphOfDefinable_mem_function hF hmap, ?_, ?_, ?_⟩
    · intro x₁ x₂ y h₁ h₂
      obtain ⟨hx₁, _, hy₁⟩ := kpair_mem_graphOfDefinable_iff.mp h₁
      obtain ⟨hx₂, _, hy₂⟩ := kpair_mem_graphOfDefinable_iff.mp h₂
      have : IsOrdinal x₁ := IsOrdinal.of_mem hx₁
      have : IsOrdinal x₂ := IsOrdinal.of_mem hx₂
      exact ordAdd_inj_right α (hy₁.symm.trans hy₂)
    · ext z
      simp only [mem_range_iff, kpair_mem_graphOfDefinable_iff]
      constructor
      · rintro ⟨_, _, hzS, _⟩; exact hzS
      · intro hzS
        obtain ⟨hz, hzα⟩ := mem_sdiff_iff.mp hzS
        have hzord : IsOrdinal z := IsOrdinal.of_mem hz
        have hαsub : α ⊆ z := by
          rcases IsOrdinal.mem_trichotomy α z with hlt | rfl | hgt
          · exact hzord.transitive α hlt
          · exact subset_refl α
          · exact (hzα hgt).elim
        obtain ⟨δ, hδEq, _⟩ := existsUnique_ordAdd_eq_of_subset hαsub
        have hδβ : δ.val ∈ β :=
          (ordAdd_lt_iff_right α (β := δ.val) (γ := β)).mp (hδEq.symm ▸ hz)
        exact ⟨δ.val, hδβ, hzS, hδEq.symm⟩
    · intro x₁ hx₁ x₂ hx₂
      have : IsOrdinal x₁ := IsOrdinal.of_mem hx₁
      have : IsOrdinal x₂ := IsOrdinal.of_mem hx₂
      rw [value_graphOfDefinable hF hmap hx₁, value_graphOfDefinable hF hmap hx₂]
      simp [hx₁, hx₂, hmap x₁ hx₁, hmap x₂ hx₂, ordAdd_lt_iff_right]
  obtain ⟨t₁, ht₁⟩ := taggedRel_isOrderIso (memRelOn α) α 0
  obtain ⟨t₂, ht₂⟩ := taggedRel_isOrderIso (memRelOn β) β 1
  have hsum : IsOrderIso (orderSumRel (memRelOn α) α (memRelOn β) β) (orderSumCarrier α β)
      (orderedUnionRel (memRelOn α) α (memRelOn S) S) (α ∪ S) (inverse t₁ ∪ compose (inverse t₂)
        (graphOfDefinable β S (ordAdd α) hF)) :=
    orderedUnionRel_isOrderIso_of_componentIsos (disjoint_tagged_zero_one α β) hdisj
      ht₁.symm (ht₂.symm.comp hg)
  rw [hrelEq, hunion] at hsum
  exact ⟨_, hsum⟩

/-- Ordinal addition equals the order type of the disjoint order sum. -/
theorem ordAdd_eq_wellOrderTypeVal_orderSum {α β : V} [hα : IsOrdinal α] [hβ : IsOrdinal β] :
    ordAdd α β = wellOrderTypeVal (orderSumRel (memRelOn α) α (memRelOn β) β)
      (orderSumCarrier α β) (orderSum_isWellOrderOn wellOrderOn_memRelOn wellOrderOn_memRelOn) := by
  obtain ⟨f, hf⟩ := ordAdd_isOrderIso_orderSum (α := α) (β := β)
  exact (wellOrderTypeVal_eq_iff_isOrderIso _).mpr ⟨inferInstance, _, hf.symm⟩

/-- The anti-lexicographic product of `(α, ∈)` and `(β, ∈)` is order-isomorphic to
`(ordMul α β, ∈)`. -/
theorem ordMul_isOrderIso_orderProd {α β : V} [hα : IsOrdinal α] [hβ : IsOrdinal β] :
    ∃ f, IsOrderIso (orderProdRel (memRelOn α) α (memRelOn β) β) (α ×ˢ β)
      (memRelOn (ordMul α β)) (ordMul α β) f := by
  by_cases hα0 : α = ∅
  · subst hα0
    have hp : (∅ : V) ×ˢ β = ∅ := by ext p; simp
    have hm : ordMul (∅ : V) β = ∅ := by
      rw [← zero_def, ordMul_zero_left β, zero_def]
    rw [hp, hm]
    exact ⟨identity ∅, identity_mem_function ∅, identity_injective ∅,
      by ext y; simp [mem_range_iff], by simp⟩
  · have h0α : (0 : V) ∈ α := by
      rcases IsOrdinal.mem_trichotomy (0 : V) α with h | h | h
      · exact h
      · rw [zero_def] at h; exact (hα0 h.symm).elim
      · rw [zero_def] at h; exact (not_mem_empty h).elim
    let F : V → V := fun p ↦ ordAdd (ordMul α (kpair.π₂ p)) (kpair.π₁ p)
    have hF : ℒₛₑₜ-function₁[V] F := by unfold F; definability
    have hmap : ∀ p ∈ α ×ˢ β, F p ∈ ordMul α β := by
      intro p hp
      obtain ⟨r, hr, q, hq, rfl⟩ := mem_prod_iff.mp hp
      have : IsOrdinal r := IsOrdinal.of_mem hr
      have : IsOrdinal q := IsOrdinal.of_mem hq
      have h1 : ordAdd (ordMul α q) r ∈ ordMul α (succ q) := by
        rw [ordMul_succ]; exact ordAdd_strictMono_right _ hr
      have h2 : succ q ⊆ β := fun z hz ↦ by
        rcases mem_succ_iff.mp hz with rfl | hzq
        · exact hq
        · exact hβ.transitive q hq z hzq
      simpa [F] using ordMul_mono_right α h2 _ h1
    have hmono : ∀ p₁ ∈ α ×ˢ β, ∀ p₂ ∈ α ×ˢ β,
        ⟨p₁, p₂⟩ₖ ∈ orderProdRel (memRelOn α) α (memRelOn β) β → F p₁ ∈ F p₂ := by
      intro p₁ hp₁ p₂ hp₂ hlt
      obtain ⟨r₁, hr₁, q₁, hq₁, rfl⟩ := mem_prod_iff.mp hp₁
      obtain ⟨r₂, hr₂, q₂, hq₂, rfl⟩ := mem_prod_iff.mp hp₂
      have : IsOrdinal r₁ := IsOrdinal.of_mem hr₁
      have : IsOrdinal r₂ := IsOrdinal.of_mem hr₂
      have : IsOrdinal q₁ := IsOrdinal.of_mem hq₁
      have : IsOrdinal q₂ := IsOrdinal.of_mem hq₂
      simp only [F, kpair.π₁_kpair, kpair.π₂_kpair]
      rcases (kpair_mem_orderProdRel_iff.mp hlt).2.2.2.2 with hqlt | ⟨rfl, hrlt⟩
      · have hq₁₂ : q₁ ∈ q₂ := (kpair_mem_memRelOn_iff.mp hqlt).2.2
        have hsucc : succ q₁ ⊆ q₂ := fun z hz ↦ by
          rcases mem_succ_iff.mp hz with rfl | hzq
          · exact hq₁₂
          · exact IsTransitive.mem_trans IsOrdinal.toIsTransitive hzq hq₁₂
        have h1 : ordAdd (ordMul α q₁) r₁ ∈ ordMul α (succ q₁) := by
          rw [ordMul_succ]; exact ordAdd_strictMono_right _ hr₁
        exact subset_ordAdd_left _ _ _ (ordMul_mono_right α hsucc _ h1)
      · exact ordAdd_strictMono_right _ (kpair_mem_memRelOn_iff.mp hrlt).2.2
    have hlin : IsStrictLinearOrderOn (orderProdRel (memRelOn α) α (memRelOn β) β) (α ×ˢ β) :=
      orderProd_isStrictLinearOrderOn strictLinearOrderOn_memRelOn strictLinearOrderOn_memRelOn
    refine ⟨graphOfDefinable (α ×ˢ β) (ordMul α β) F hF,
      graphOfDefinable_mem_function hF hmap, ?_, ?_, ?_⟩
    · intro p₁ p₂ y h₁ h₂
      obtain ⟨hp₁, _, hy₁⟩ := kpair_mem_graphOfDefinable_iff.mp h₁
      obtain ⟨hp₂, _, hy₂⟩ := kpair_mem_graphOfDefinable_iff.mp h₂
      have hEq : F p₁ = F p₂ := hy₁.symm.trans hy₂
      rcases hlin.trichotomy hp₁ hp₂ with hlt | hpEq | hgt
      · exact (mem_irrefl (F p₂) (hEq ▸ hmono p₁ hp₁ p₂ hp₂ hlt)).elim
      · exact hpEq
      · exact (mem_irrefl (F p₁) (hEq.symm ▸ hmono p₂ hp₂ p₁ hp₁ hgt)).elim
    · ext z
      simp only [mem_range_iff, kpair_mem_graphOfDefinable_iff]
      constructor
      · rintro ⟨_, _, hz, _⟩; exact hz
      · intro hz
        have : IsOrdinal z := IsOrdinal.of_mem hz
        obtain ⟨⟨q, r⟩, ⟨hrα, hEq⟩, _⟩ := existsUnique_ordMul_add_eq (α := α) (γ := z) h0α
        have hqβ : q.val ∈ β := by
          rcases IsOrdinal.mem_trichotomy q.val β with hlt | hqEq | hgt
          · exact hlt
          · exfalso
            have hsub : ordMul α β ⊆ z := hEq ▸ hqEq ▸ subset_ordAdd_left _ _
            exact mem_irrefl z (hsub z hz)
          · exfalso
            have hsub : ordMul α β ⊆ z :=
              hEq ▸ subset_trans (ordMul_mono_right α (q.ordinal.transitive β hgt))
                (subset_ordAdd_left _ _)
            exact mem_irrefl z (hsub z hz)
        exact ⟨⟨r.val, q.val⟩ₖ, kpair_mem_iff.mpr ⟨hrα, hqβ⟩, hz, by simpa [F] using hEq.symm⟩
    · intro p₁ hp₁ p₂ hp₂
      rw [value_graphOfDefinable hF hmap hp₁, value_graphOfDefinable hF hmap hp₂]
      simp only [kpair_mem_memRelOn_iff, hmap p₁ hp₁, hmap p₂ hp₂, true_and]
      refine ⟨hmono p₁ hp₁ p₂ hp₂, fun hFlt ↦ ?_⟩
      rcases hlin.trichotomy hp₁ hp₂ with hlt | rfl | hgt
      · exact hlt
      · exact (mem_irrefl _ hFlt).elim
      · exact (mem_asymm hFlt (hmono p₂ hp₂ p₁ hp₁ hgt)).elim

/-- Ordinal multiplication equals the order type of the anti-lexicographic order product. -/
theorem ordMul_eq_wellOrderTypeVal_orderProd {α β : V} [hα : IsOrdinal α] [hβ : IsOrdinal β] :
    ordMul α β = wellOrderTypeVal (orderProdRel (memRelOn α) α (memRelOn β) β) (α ×ˢ β)
      (orderProd_isWellOrderOn wellOrderOn_memRelOn wellOrderOn_memRelOn) := by
  obtain ⟨f, hf⟩ := ordMul_isOrderIso_orderProd (α := α) (β := β)
  exact (wellOrderTypeVal_eq_iff_isOrderIso _).mpr ⟨inferInstance, _, hf.symm⟩

end ZF

end FFL.FirstOrder.SetTheory
