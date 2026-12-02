module

public import Foundation.FirstOrder.SetTheory.Cardinal.Arithmetic

/-!
# Finite and countable sets

This file defines finiteness (`IsFinite`) and proves basic closure properties of finite sets
(subsets, set differences, finite unions) and countable sets (`≤# ω`, power-set monotonicity
`CardLE.power`, countable images of functions from countable domains).

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 3]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

section Z

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-! ### Power-set monotonicity for `CardLE` -/

lemma CardLE.power {X Y : V} (h : X ≤# Y) : ℘ X ≤# ℘ Y := by
  obtain ⟨f, hf, hfInj⟩ := h
  let F : V → V := fun A ↦ image f A
  have hF : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  have hmap : ∀ A ∈ ℘ X, F A ∈ ℘ Y := fun A _ ↦
    mem_power_iff.mpr (image_subset_of_mem_function hf)
  refine ⟨graphOfDefinable (℘ X) (℘ Y) F hF, graphOfDefinable_mem_function hF hmap, ?_⟩
  intro A₁ A₂ B h₁ h₂
  obtain ⟨hA₁, _, hB₁⟩ := kpair_mem_graphOfDefinable_iff.mp h₁
  obtain ⟨hA₂, _, hB₂⟩ := kpair_mem_graphOfDefinable_iff.mp h₂
  have hEq : image f A₁ = image f A₂ := hB₁.symm.trans hB₂
  have hA₁X : A₁ ⊆ X := mem_power_iff.mp hA₁
  have hA₂X : A₂ ⊆ X := mem_power_iff.mp hA₂
  ext x
  constructor
  · intro hx
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf x (hA₁X x hx)
    have hy : y ∈ image f A₂ := hEq ▸ mem_image_of_kpair_mem hx hxy
    obtain ⟨x', hx', hx'y⟩ := mem_image_iff.mp hy
    exact (hfInj x x' y hxy hx'y).symm ▸ hx'
  · intro hx
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf x (hA₂X x hx)
    have hy : y ∈ image f A₁ := hEq.symm ▸ mem_image_of_kpair_mem hx hxy
    obtain ⟨x', hx', hx'y⟩ := mem_image_iff.mp hy
    exact (hfInj x x' y hxy hx'y).symm ▸ hx'

lemma CardEQ.power {X Y : V} (h : X ≋ Y) : ℘ X ≋ ℘ Y := ⟨h.le.power, h.ge.power⟩

/-! ### Countable images (without Choice) -/

private lemma definable_kpair_rel {R : V → V → Prop} [ℒₛₑₜ-relation[V] R] :
    ℒₛₑₜ-predicate[V] (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) := by definability

/-- The range of any function whose domain injects into `ω` injects into `ω` (without AC, by
sending each value to the least index in `ω`). -/
theorem range_cardLE_omega_of_mem_function_of_cardLE_omega {f A B : V}
    (hf : f ∈ B ^ A) (hA : A ≤# (ω : V)) : range f ≤# (ω : V) := by
  obtain ⟨e, heFun, heInj⟩ := hA
  let R : V → V → Prop := fun y n ↦
    n ∈ (ω : V) ∧ (∃ a ∈ A, ⟨a, n⟩ₖ ∈ e ∧ ⟨a, y⟩ₖ ∈ f) ∧
    ∀ m ∈ (ω : V), (∃ a ∈ A, ⟨a, m⟩ₖ ∈ e ∧ ⟨a, y⟩ₖ ∈ f) → n ⊆ m
  have hR : ℒₛₑₜ-relation[V] R := by unfold R; definability
  let g : V := sep (range f ×ˢ (ω : V)) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p))
    (@definable_kpair_rel V _ _ _ R hR)
  have hgFun : g ∈ (ω : V) ^ range f := by
    apply mem_function.intro sep_subset
    intro y hyRan
    obtain ⟨a₀, ha₀y⟩ := mem_range_iff.mp hyRan
    have ha₀A : a₀ ∈ A := domain_eq_of_mem_function hf ▸ mem_domain_of_kpair_mem ha₀y
    obtain ⟨n₀, hn₀ω, ha₀n₀⟩ := exists_of_mem_function heFun a₀ ha₀A
    have hP : ℒₛₑₜ-predicate[V] (fun n ↦ n ∈ (ω : V) ∧ ∃ a ∈ A, ⟨a, n⟩ₖ ∈ e ∧ ⟨a, y⟩ₖ ∈ f) := by
      definability
    obtain ⟨n, ⟨hnω, hex⟩, hmin⟩ := exists_minimal _ hP
      ⟨⟨n₀, IsOrdinal.nat hn₀ω⟩, hn₀ω, a₀, ha₀A, ha₀n₀, ha₀y⟩
    refine ExistsUnique.intro n.val (by
      simp only [mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, R]
      exact ⟨⟨hyRan, hnω⟩, hnω, hex, fun m hm hex' ↦
        Ordinal.le_def.mp (hmin ⟨m, IsOrdinal.nat hm⟩ ⟨hm, hex'⟩)⟩) fun m hm ↦ ?_
    simp only [mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair, R] at hm
    obtain ⟨_, hmω, hex', hmin'⟩ := hm
    exact subset_antisymm (hmin' n.val hnω hex)
      (Ordinal.le_def.mp (hmin ⟨m, IsOrdinal.nat hmω⟩ ⟨hmω, hex'⟩))
  have hgInj : Injective g := by
    intro y₁ y₂ n h₁ h₂
    simp only [g, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair, R] at h₁ h₂
    obtain ⟨_, _, ⟨a₁, _, han₁, haf₁⟩, _⟩ := h₁
    obtain ⟨_, _, ⟨a₂, _, han₂, haf₂⟩, _⟩ := h₂
    have haEq : a₁ = a₂ := heInj a₁ a₂ n han₁ han₂
    have : IsFunction f := IsFunction.of_mem hf
    exact IsFunction.unique haf₁ (haEq ▸ haf₂)
  exact ⟨g, hgFun, hgInj⟩

/-! ### Finite sets -/

/-- `X` is finite if it is equinumerous to some `n ∈ ω`. -/
def IsFinite (X : V) : Prop := ∃ n ∈ (ω : V), X ≋ n

instance IsFinite.definable : ℒₛₑₜ-predicate[V] IsFinite := by
  unfold IsFinite; definability

namespace IsFinite

lemma of_mem_ω {n : V} (hn : n ∈ (ω : V)) : IsFinite n := ⟨n, hn, CardEQ.refl n⟩

lemma empty : IsFinite (∅ : V) := of_mem_ω empty_mem_ω

lemma card_eq {X : V} (hX : IsFinite X) : ∃ n ∈ (ω : V), card X = n := by
  obtain ⟨n, hn, heq⟩ := hX
  exact ⟨n, hn, ((card_eq_iff ⟨n, isCardinal_of_mem_ω hn, heq.symm⟩).mpr
    ⟨isCardinal_of_mem_ω hn, heq.symm⟩).symm⟩

lemma of_cardEQ {X Y : V} (hX : IsFinite X) (h : X ≋ Y) : IsFinite Y := by
  obtain ⟨n, hn, heq⟩ := hX
  exact ⟨n, hn, h.symm.trans heq⟩

end IsFinite

end Z

section ZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma IsFinite.of_cardLE_mem_ω {X n : V} (hn : n ∈ (ω : V)) (hle : X ≤# n) : IsFinite X := by
  obtain ⟨f, hf, hfInj⟩ := hle
  let Y := range f
  have hYn : Y ⊆ n := range_subset_of_mem_function hf
  have hXY : X ≋ Y := by
    have hbij : Bijective f X Y := ⟨by
      apply mem_function.intro
      · intro p hp
        obtain ⟨x, hx, _, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf p hp)
        exact kpair_mem_iff.mpr ⟨hx, mem_range_of_kpair_mem hp⟩
      · intro x hx
        obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf x hx
        have : IsFunction f := IsFunction.of_mem hf
        exact ExistsUnique.intro y hxy fun y' hy' ↦ IsFunction.unique hy' hxy, hfInj, rfl⟩
    exact CardEQ.of_bijective hbij
  have : IsOrdinal n := IsOrdinal.nat hn
  have hwo : IsWellOrderOn (memRelOn n ∩ (Y ×ˢ Y)) Y := wellOrderOn_memRelOn.restrict_subset hYn
  let m := wellOrderTypeVal (memRelOn n ∩ (Y ×ˢ Y)) Y hwo
  obtain ⟨hmord, g, hg⟩ := wellOrderTypeVal_spec (memRelOn n ∩ (Y ×ˢ Y)) Y hwo
  have hmn : m ⊆ n := by
    have hmeq : m ≋ Y := CardEQ.of_bijective hg.bijective
    have hmle : m ≤# n := hmeq.le.trans (cardLE_of_subset hYn)
    have : IsOrdinal m := hmord
    rcases IsOrdinal.mem_trichotomy n m with hlt | hEq | hgt
    · exfalso
      have hsucc : succ n ⊆ m := fun x hx ↦ by
        rcases mem_succ_iff.mp hx with rfl | hxn
        · exact hlt
        · exact hmord.transitive n hlt x hxn
      exact not_cardLE_succ_of_mem_ω hn ((cardLE_of_subset hsucc).trans hmle)
    · rw [hEq]
    · exact (IsOrdinal.nat hn).transitive m hgt
  have hmω : m ∈ (ω : V) := by
    rcases IsOrdinal.subset_iff.mp hmn with hEq | hlt
    · exact hEq ▸ hn
    · exact IsTransitive.ω.transitive n hn m hlt
  exact ⟨m, hmω, hXY.trans (CardEQ.of_bijective hg.bijective).symm⟩

lemma IsFinite.of_subset {X Y : V} (hY : IsFinite Y) (hsub : X ⊆ Y) : IsFinite X := by
  obtain ⟨n, hn, heq⟩ := hY
  exact IsFinite.of_cardLE_mem_ω hn ((cardLE_of_subset hsub).trans heq.le)

lemma IsFinite.sdiff {X Y : V} (hX : IsFinite X) : IsFinite (X \ Y) :=
  hX.of_subset fun _ h ↦ (mem_sdiff_iff.mp h).1

lemma IsFinite.union {X Y : V} (hX : IsFinite X) (hY : IsFinite Y) : IsFinite (X ∪ Y) := by
  obtain ⟨m, hm, hmEq⟩ := hX
  obtain ⟨n, hn, hnEq⟩ := hY
  have : IsOrdinal m := IsOrdinal.nat hm
  have : IsOrdinal n := IsOrdinal.nat hn
  have h1 : (X ∪ Y) = X ∪ (Y \ X) := by
    ext z; simp only [mem_union_iff, mem_sdiff_iff]; tauto
  have hdisj : X ∩ (Y \ X) = ∅ := by
    ext z; simp only [mem_inter_iff, mem_sdiff_iff, not_mem_empty, iff_false]; tauto
  have hle : (X ∪ Y) ≤# orderSumCarrier X Y := by
    rw [h1]
    have h2 : (X ∪ (Y \ X)) ≤# orderSumCarrier X (Y \ X) := by
      obtain ⟨f, hf⟩ := orderSum_isOrderIso_orderedUnion (R := ∅) (S := ∅) hdisj
      exact (CardEQ.of_bijective hf.bijective).ge
    exact h2.trans (cardLE_of_subset fun p hp ↦ by
      rcases mem_union_iff.mp hp with hL | hR
      · exact mem_union_iff.mpr (Or.inl hL)
      · obtain ⟨y, hy, i, hi, rfl⟩ := mem_prod_iff.mp hR
        exact mem_union_iff.mpr (Or.inr (kpair_mem_iff.mpr ⟨(mem_sdiff_iff.mp hy).1, hi⟩)))
  obtain ⟨g, hg⟩ := ordAdd_isOrderIso_orderSum (α := m) (β := n)
  exact IsFinite.of_cardLE_mem_ω (ordAdd_mem_ω hm hn)
    (hle.trans ((CardEQ.orderSumCarrier hmEq hnEq).le.trans (CardEQ.of_bijective hg.bijective).le))

lemma IsFinite.prod {X Y : V} (hX : IsFinite X) (hY : IsFinite Y) : IsFinite (X ×ˢ Y) := by
  obtain ⟨m, hm, hmEq⟩ := hX
  obtain ⟨n, hn, hnEq⟩ := hY
  have : IsOrdinal m := IsOrdinal.nat hm
  have : IsOrdinal n := IsOrdinal.nat hn
  obtain ⟨g, hg⟩ := ordMul_isOrderIso_orderProd (α := m) (β := n)
  exact IsFinite.of_cardLE_mem_ω (ordMul_mem_ω hm hn)
    ((CardEQ.prod hmEq hnEq).le.trans (CardEQ.of_bijective hg.bijective).le)

end ZF

end FFL.FirstOrder.SetTheory
