module

public import Foundation.FirstOrder.SetTheory.FunctionSet

/-!
# Strict linear orders, well-orders, and order isomorphisms

This file defines strict linear orders (`IsStrictLinearOrderOn`), well-orders (`IsWellOrderOn`),
initial segments (`initialSegment`), and order isomorphisms (`IsOrderIso`) in Zermelo set theory
`Z`, and establishes rigidity, uniqueness of well-order isomorphisms, and comparability of
well-orders.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 2]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-! ### Strict linear orders and well-orders -/

/-- A strict total order relation `R` on a set `X`. -/
def IsStrictLinearOrderOn (R X : V) : Prop :=
  R ⊆ X ×ˢ X ∧
  (∀ x ∈ X, ⟨x, x⟩ₖ ∉ R) ∧
  (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ⟨x, y⟩ₖ ∈ R → ⟨y, z⟩ₖ ∈ R → ⟨x, z⟩ₖ ∈ R) ∧
  (∀ x ∈ X, ∀ y ∈ X, ⟨x, y⟩ₖ ∈ R ∨ x = y ∨ ⟨y, x⟩ₖ ∈ R)

namespace IsStrictLinearOrderOn

variable {R X x y z : V}

lemma subset_prod (h : IsStrictLinearOrderOn R X) : R ⊆ X ×ˢ X := h.1

lemma irrefl (h : IsStrictLinearOrderOn R X) (hx : x ∈ X) : ⟨x, x⟩ₖ ∉ R := h.2.1 x hx

lemma trans (h : IsStrictLinearOrderOn R X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hxy : ⟨x, y⟩ₖ ∈ R) (hyz : ⟨y, z⟩ₖ ∈ R) : ⟨x, z⟩ₖ ∈ R :=
  h.2.2.1 x hx y hy z hz hxy hyz

lemma trichotomy (h : IsStrictLinearOrderOn R X) (hx : x ∈ X) (hy : y ∈ X) :
    ⟨x, y⟩ₖ ∈ R ∨ x = y ∨ ⟨y, x⟩ₖ ∈ R :=
  h.2.2.2 x hx y hy

lemma asymm (h : IsStrictLinearOrderOn R X) (hx : x ∈ X) (hy : y ∈ X)
    (hxy : ⟨x, y⟩ₖ ∈ R) (hyx : ⟨y, x⟩ₖ ∈ R) : False :=
  h.irrefl hx (h.trans hx hy hx hxy hyx)

lemma restrict_subset (h : IsStrictLinearOrderOn R X) {H : V} (hH : H ⊆ X) :
    IsStrictLinearOrderOn (R ∩ (H ×ˢ H)) H := by
  refine ⟨fun _ hp ↦ (mem_inter_iff.mp hp).2,
    fun x hx hxx ↦ h.irrefl (hH x hx) (mem_inter_iff.mp hxx).1,
    fun x hx y hy z hz hxy hyz ↦ mem_inter_iff.mpr
      ⟨h.trans (hH x hx) (hH y hy) (hH z hz) (mem_inter_iff.mp hxy).1 (mem_inter_iff.mp hyz).1,
       kpair_mem_iff.mpr ⟨hx, hz⟩⟩,
    fun x hx y hy ↦ ?_⟩
  rcases h.trichotomy (hH x hx) (hH y hy) with hlt | rfl | hgt
  · exact Or.inl (mem_inter_iff.mpr ⟨hlt, kpair_mem_iff.mpr ⟨hx, hy⟩⟩)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (mem_inter_iff.mpr ⟨hgt, kpair_mem_iff.mpr ⟨hy, hx⟩⟩))

end IsStrictLinearOrderOn

/-- `m` is the least element of `A` with respect to strict order `R`. -/
def IsLeastOf (R A m : V) : Prop :=
  m ∈ A ∧ ∀ a ∈ A, a = m ∨ ⟨m, a⟩ₖ ∈ R

lemma IsLeastOf.unique {R X A m₁ m₂ : V} (h : IsStrictLinearOrderOn R X) (hA : A ⊆ X)
    (h₁ : IsLeastOf R A m₁) (h₂ : IsLeastOf R A m₂) : m₁ = m₂ := by
  rcases h₁.2 m₂ h₂.1 with hEq | hlt
  · exact hEq.symm
  rcases h₂.2 m₁ h₁.1 with hEq | hgt
  · exact hEq
  · exact (h.asymm (hA _ h₁.1) (hA _ h₂.1) hlt hgt).elim

/-- `R` is a strict well-order on `X`. -/
def IsWellOrderOn (R X : V) : Prop :=
  IsStrictLinearOrderOn R X ∧ ∀ A, A ⊆ X → IsNonempty A → ∃ m, IsLeastOf R A m

def IsWellOrderOn.dfn : SetTheorySemisentence 2 :=
  f“R X.
    (R ⊆ !prod.dfn X X ∧
      (∀ x ∈ X, !kpair.dfn x x ∉ R) ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, !kpair.dfn x y ∈ R → !kpair.dfn y z ∈ R → !kpair.dfn x z ∈ R) ∧
      (∀ x ∈ X, ∀ y ∈ X, !kpair.dfn x y ∈ R ∨ x = y ∨ !kpair.dfn y x ∈ R)) ∧
    ∀ A, A ⊆ X → !isNonempty A → ∃ m ∈ A, ∀ a ∈ A, a = m ∨ !kpair.dfn m a ∈ R”

instance IsWellOrderOn.defined : ℒₛₑₜ-relation[V] IsWellOrderOn via IsWellOrderOn.dfn :=
  ⟨fun v ↦ by simp [IsWellOrderOn.dfn, IsWellOrderOn, IsStrictLinearOrderOn, IsLeastOf]⟩

instance IsWellOrderOn.definable : ℒₛₑₜ-relation[V] IsWellOrderOn :=
  IsWellOrderOn.defined.to_definable

lemma IsWellOrderOn.restrict_subset {R X H : V} (h : IsWellOrderOn R X) (hH : H ⊆ X) :
    IsWellOrderOn (R ∩ (H ×ˢ H)) H := by
  refine ⟨h.1.restrict_subset hH, fun A hAH hAne ↦ ?_⟩
  obtain ⟨m, hmA, hmin⟩ := h.2 A (subset_trans hAH hH) hAne
  refine ⟨m, hmA, fun a haA ↦ ?_⟩
  rcases hmin a haA with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (mem_inter_iff.mpr ⟨hlt, kpair_mem_iff.mpr ⟨hAH m hmA, hAH a haA⟩⟩)

/-! ### Initial segments -/

/-- The initial segment `{x ∈ X | ⟨x, a⟩ₖ ∈ R}` of `(X, R)` strictly below `a`. -/
noncomputable def initialSegment (R X a : V) : V := {x ∈ X ; ⟨x, a⟩ₖ ∈ R}

def initialSegment.dfn : SetTheorySemisentence 4 :=
  f“I R X a. ∀ x, x ∈ I ↔ x ∈ X ∧ !kpair.dfn x a ∈ R”

instance initialSegment.defined :
    ℒₛₑₜ-function₃[V] initialSegment via initialSegment.dfn :=
  ⟨fun v ↦ by simp [initialSegment.dfn, initialSegment]; simp only [mem_ext_iff, mem_sep_iff]⟩

instance initialSegment.definable : ℒₛₑₜ-function₃[V] initialSegment :=
  initialSegment.defined.to_definable

@[simp] lemma mem_initialSegment_iff {R X a x : V} :
    x ∈ initialSegment R X a ↔ x ∈ X ∧ ⟨x, a⟩ₖ ∈ R := by
  simp [initialSegment]

lemma initialSegment_subset (R X a : V) : initialSegment R X a ⊆ X := sep_subset

lemma initialSegment_of_initialSegment {R X a b : V} (h : IsStrictLinearOrderOn R X)
    (ha : a ∈ X) (hb : b ∈ initialSegment R X a) :
    initialSegment R (initialSegment R X a) b = initialSegment R X b := by
  obtain ⟨hbX, hba⟩ := mem_initialSegment_iff.mp hb
  ext x
  simp only [mem_initialSegment_iff]
  exact ⟨fun ⟨⟨hxX, _⟩, hxb⟩ ↦ ⟨hxX, hxb⟩,
    fun ⟨hxX, hxb⟩ ↦ ⟨⟨hxX, h.trans hxX hbX ha hxb hba⟩, hxb⟩⟩

/-! ### Order isomorphisms -/

/-- `f` is an order isomorphism from `(X, R)` onto `(Y, S)`. -/
def IsOrderIso (R X S Y f : V) : Prop :=
  f ∈ Y ^ X ∧ Injective f ∧ range f = Y ∧
  ∀ x₁ ∈ X, ∀ x₂ ∈ X, ⟨x₁, x₂⟩ₖ ∈ R ↔ ⟨f ‘ x₁, f ‘ x₂⟩ₖ ∈ S

instance IsOrderIso.definable : ℒₛₑₜ-relation₅[V] IsOrderIso := by
  unfold IsOrderIso; definability

namespace IsOrderIso

variable {R X S Y T Z f g : V}

lemma mem_function (h : IsOrderIso R X S Y f) : f ∈ Y ^ X := h.1

lemma injective (h : IsOrderIso R X S Y f) : Injective f := h.2.1

lemma range_eq (h : IsOrderIso R X S Y f) : range f = Y := h.2.2.1

lemma domain_eq (h : IsOrderIso R X S Y f) : domain f = X := domain_eq_of_mem_function h.1

lemma bijective (h : IsOrderIso R X S Y f) : Bijective f X Y := ⟨h.1, h.2.1, h.2.2.1⟩

lemma rel_iff (h : IsOrderIso R X S Y f) {x₁ x₂ : V} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) :
    ⟨x₁, x₂⟩ₖ ∈ R ↔ ⟨f ‘ x₁, f ‘ x₂⟩ₖ ∈ S :=
  h.2.2.2 x₁ hx₁ x₂ hx₂

lemma rel_of_pairs (h : IsOrderIso R X S Y f) {x₁ x₂ y₁ y₂ : V}
    (h₁ : ⟨x₁, y₁⟩ₖ ∈ f) (h₂ : ⟨x₂, y₂⟩ₖ ∈ f) :
    ⟨x₁, x₂⟩ₖ ∈ R ↔ ⟨y₁, y₂⟩ₖ ∈ S := by
  have hx₁ : x₁ ∈ X := h.domain_eq ▸ mem_domain_of_kpair_mem h₁
  have hx₂ : x₂ ∈ X := h.domain_eq ▸ mem_domain_of_kpair_mem h₂
  rw [← value_eq_of_kpair_mem h.1 h₁, ← value_eq_of_kpair_mem h.1 h₂]
  exact h.rel_iff hx₁ hx₂

lemma refl (R X : V) : IsOrderIso R X R X (identity X) :=
  ⟨identity_mem_function X, identity_injective X, by ext y; simp [mem_range_iff],
   fun x₁ hx₁ x₂ hx₂ ↦ by
     have h₁ : (identity X) ‘ x₁ = x₁ :=
       value_eq_of_kpair_mem (identity_mem_function X) (by simp [hx₁])
     have h₂ : (identity X) ‘ x₂ = x₂ :=
       value_eq_of_kpair_mem (identity_mem_function X) (by simp [hx₂])
     rw [h₁, h₂]⟩

lemma symm (h : IsOrderIso R X S Y f) : IsOrderIso S Y R X (inverse f) := by
  have hbij := h.bijective.symm
  refine ⟨hbij.1, hbij.2.1, hbij.2.2, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  obtain ⟨x₁, hx₁y₁⟩ := mem_range_iff.mp (h.range_eq.symm ▸ hy₁)
  obtain ⟨x₂, hx₂y₂⟩ := mem_range_iff.mp (h.range_eq.symm ▸ hy₂)
  rw [value_inverse_eq h.1 h.2.1 hx₁y₁, value_inverse_eq h.1 h.2.1 hx₂y₂]
  exact (h.rel_of_pairs hx₁y₁ hx₂y₂).symm

lemma comp (hf : IsOrderIso R X S Y f) (hg : IsOrderIso S Y T Z g) :
    IsOrderIso R X T Z (compose f g) := by
  have hbij := hf.bijective.comp hg.bijective
  refine ⟨hbij.1, hbij.2.1, hbij.2.2, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [value_compose_eq hf.1 hg.1 hx₁, value_compose_eq hf.1 hg.1 hx₂]
  exact (hf.rel_iff hx₁ hx₂).trans
    (hg.rel_iff (value_mem_of_mem_function hf.1 hx₁) (value_mem_of_mem_function hf.1 hx₂))

lemma restrict_initialSegment (h : IsOrderIso R X S Y f) {a b : V} (hab : ⟨a, b⟩ₖ ∈ f) :
    IsOrderIso R (initialSegment R X a) S (initialSegment S Y b)
      (f ↾ (initialSegment R X a)) := by
  have : IsFunction f := IsFunction.of_mem h.1
  have hmem : f ↾ (initialSegment R X a) ∈ initialSegment S Y b ^ initialSegment R X a := by
    apply mem_function.intro
    · intro p hp
      obtain ⟨hpf, x, hx, y, rfl⟩ := mem_restrict_iff.mp hp
      have hxa : ⟨x, a⟩ₖ ∈ R := (mem_initialSegment_iff.mp hx).2
      have hyY : y ∈ Y := range_subset_of_mem_function h.1 y (mem_range_of_kpair_mem hpf)
      have hyb : ⟨y, b⟩ₖ ∈ S := (h.rel_of_pairs hpf hab).mp hxa
      exact kpair_mem_iff.mpr ⟨hx, mem_initialSegment_iff.mpr ⟨hyY, hyb⟩⟩
    · intro x hx
      obtain ⟨y, _, hxy⟩ := exists_of_mem_function h.1 x (initialSegment_subset R X a x hx)
      exact ExistsUnique.intro y (kpair_mem_restrict_iff.mpr ⟨hxy, hx⟩)
        fun y' hy' ↦ IsFunction.unique (kpair_mem_restrict_iff.mp hy').1 hxy
  have hinj : Injective (f ↾ (initialSegment R X a)) := fun x₁ x₂ y h₁ h₂ ↦
    h.2.1 x₁ x₂ y (kpair_mem_restrict_iff.mp h₁).1 (kpair_mem_restrict_iff.mp h₂).1
  have hran : range (f ↾ (initialSegment R X a)) = initialSegment S Y b := by
    ext y
    simp only [mem_range_iff, kpair_mem_restrict_iff, mem_initialSegment_iff]
    constructor
    · rintro ⟨x, hxy, _, hxa⟩
      exact ⟨range_subset_of_mem_function h.1 y (mem_range_of_kpair_mem hxy),
        (h.rel_of_pairs hxy hab).mp hxa⟩
    · rintro ⟨hyY, hyb⟩
      obtain ⟨x, hxy⟩ := mem_range_iff.mp (h.range_eq.symm ▸ hyY)
      have hxX : x ∈ X := h.domain_eq ▸ mem_domain_of_kpair_mem hxy
      exact ⟨x, hxy, hxX, (h.rel_of_pairs hxy hab).mpr hyb⟩
  refine ⟨hmem, hinj, hran, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hval {x : V} (hx : x ∈ initialSegment R X a) :
      (f ↾ (initialSegment R X a)) ‘ x = f ‘ x := by
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function h.1 x (mem_initialSegment_iff.mp hx).1
    exact (value_eq_of_kpair_mem hmem (kpair_mem_restrict_iff.mpr ⟨hxy, hx⟩)).trans
      (value_eq_of_kpair_mem h.1 hxy).symm
  rw [hval hx₁, hval hx₂]
  exact h.rel_iff (mem_initialSegment_iff.mp hx₁).1 (mem_initialSegment_iff.mp hx₂).1

/-! ### Rigidity and uniqueness of well-order isomorphisms -/

/-- An order-preserving map from a well-order into itself never moves an element downward. -/
lemma not_lt_of_wellOrder {R X f : V} (hwo : IsWellOrderOn R X) (hf : f ∈ X ^ X)
    (hmono : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ⟨x₁, x₂⟩ₖ ∈ R → ⟨f ‘ x₁, f ‘ x₂⟩ₖ ∈ R) :
    ∀ x ∈ X, ⟨f ‘ x, x⟩ₖ ∉ R := by
  intro x hx hlt
  let A : V := {a ∈ X ; ⟨f ‘ a, a⟩ₖ ∈ R}
  have hAne : IsNonempty A := ⟨x, mem_sep_iff.mpr ⟨hx, hlt⟩⟩
  obtain ⟨m, hmA, hmin⟩ := hwo.2 A sep_subset hAne
  obtain ⟨hmX, hfm⟩ := mem_sep_iff.mp hmA
  have hfmX : f ‘ m ∈ X := value_mem_of_mem_function hf hmX
  have hffm : ⟨f ‘ (f ‘ m), f ‘ m⟩ₖ ∈ R := hmono (f ‘ m) hfmX m hmX hfm
  have hfmA : f ‘ m ∈ A := mem_sep_iff.mpr ⟨hfmX, hffm⟩
  rcases hmin (f ‘ m) hfmA with hEq | hmfm
  · rw [hEq] at hfm; exact hwo.1.irrefl hmX hfm
  · exact hwo.1.asymm hfmX hmX hfm hmfm

/-- The only order-automorphism of a well-order is the identity. -/
theorem eq_identity_of_wellOrder {R X f : V} (hwo : IsWellOrderOn R X)
    (hf : IsOrderIso R X R X f) : f = identity X := by
  have h1 := not_lt_of_wellOrder hwo hf.1 fun x₁ hx₁ x₂ hx₂ ↦ (hf.rel_iff hx₁ hx₂).mp
  have h2 := not_lt_of_wellOrder hwo hf.symm.1 fun x₁ hx₁ x₂ hx₂ ↦ (hf.symm.rel_iff hx₁ hx₂).mp
  have hfix : ∀ x ∈ X, f ‘ x = x := by
    intro x hx
    have hfxX : f ‘ x ∈ X := value_mem_of_mem_function hf.1 hx
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf.1 x hx
    have hval : f ‘ x = y := value_eq_of_kpair_mem hf.1 hxy
    have hinv : (inverse f) ‘ (f ‘ x) = x := hval ▸ value_inverse_eq hf.1 hf.2.1 hxy
    rcases hwo.1.trichotomy hfxX hx with hlt | hEq | hgt
    · exact (h1 x hx hlt).elim
    · exact hEq
    · exact (h2 (f ‘ x) hfxX (hinv.symm ▸ hgt)).elim
  ext p
  constructor
  · intro hp
    have : IsFunction f := IsFunction.of_mem hf.1
    obtain ⟨x, y, rfl⟩ := IsFunction.mem_eq_kpair hp
    have hx : x ∈ X := hf.domain_eq ▸ mem_domain_of_kpair_mem hp
    have hy : y = x := (value_eq_of_kpair_mem hf.1 hp).symm.trans (hfix x hx)
    rw [hy]
    exact kpair_mem_identity_iff.mpr ⟨hx, rfl⟩
  · intro hp
    obtain ⟨x, hx, rfl⟩ := mem_identity_iff.mp hp
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf.1 x hx
    have hy : y = x := (value_eq_of_kpair_mem hf.1 hxy).symm.trans (hfix x hx)
    exact hy ▸ hxy

/-- No well-order is order-isomorphic to a proper initial segment of itself. -/
theorem not_iso_initialSegment {R X a f : V} (hwo : IsWellOrderOn R X) (ha : a ∈ X)
    (hf : IsOrderIso R X R (initialSegment R X a) f) : False := by
  have hfXX : f ∈ X ^ X := mem_function_of_mem_function_of_subset hf.1 (initialSegment_subset R X a)
  have hfa : f ‘ a ∈ initialSegment R X a :=
    hf.range_eq ▸ value_mem_range hf.1 ha
  exact not_lt_of_wellOrder hwo hfXX (fun x₁ hx₁ x₂ hx₂ ↦ (hf.rel_iff hx₁ hx₂).mp)
    a ha (mem_initialSegment_iff.mp hfa).2

/-- Any two order isomorphisms between the same two well-orders are equal. -/
theorem unique_of_wellOrder {R X S Y f g : V} (hR : IsWellOrderOn R X)
    (hf : IsOrderIso R X S Y f) (hg : IsOrderIso R X S Y g) : f = g := by
  have hId : compose f (inverse g) = identity X :=
    eq_identity_of_wellOrder hR (hf.comp hg.symm)
  have hval : ∀ x ∈ X, f ‘ x = g ‘ x := by
    intro x hx
    have h1 : (compose f (inverse g)) ‘ x = x :=
      hId ▸ value_eq_of_kpair_mem (identity_mem_function X) (by simp [hx])
    rw [value_compose_eq hf.1 hg.symm.1 hx] at h1
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf.1 x hx
    have hfy : f ‘ x = y := value_eq_of_kpair_mem hf.1 hxy
    have hyY : y ∈ Y := range_subset_of_mem_function hf.1 y (mem_range_of_kpair_mem hxy)
    obtain ⟨x', hx'y⟩ := mem_range_iff.mp (hg.range_eq.symm ▸ hyY)
    have hinv : (inverse g) ‘ y = x' := value_inverse_eq hg.1 hg.2.1 hx'y
    have hxEq : x' = x := hinv.symm.trans (hfy ▸ h1)
    exact hfy.trans (value_eq_of_kpair_mem hg.1 (hxEq ▸ hx'y)).symm
  ext p
  have : IsFunction f := IsFunction.of_mem hf.1
  have : IsFunction g := IsFunction.of_mem hg.1
  constructor
  · intro hp
    obtain ⟨x, y, rfl⟩ := IsFunction.mem_eq_kpair hp
    have hx : x ∈ X := hf.domain_eq ▸ mem_domain_of_kpair_mem hp
    have hy : g ‘ x = y := (hval x hx).symm.trans (value_eq_of_kpair_mem hf.1 hp)
    exact (IsFunction.value_eq_iff_kpair_mem (hg.domain_eq.symm ▸ hx)).mp hy
  · intro hp
    obtain ⟨x, y, rfl⟩ := IsFunction.mem_eq_kpair hp
    have hx : x ∈ X := hg.domain_eq ▸ mem_domain_of_kpair_mem hp
    have hy : f ‘ x = y := (hval x hx).trans (value_eq_of_kpair_mem hg.1 hp)
    exact (IsFunction.value_eq_iff_kpair_mem (hf.domain_eq.symm ▸ hx)).mp hy

end IsOrderIso

/-! ### Comparability of well-orders -/

/-- Every downward-closed subset of a well-order is either the whole set or a proper initial
segment. -/
lemma IsWellOrderOn.eq_or_eq_initialSegment_of_downwardClosed {R X D : V} (hwo : IsWellOrderOn R X)
    (hDsub : D ⊆ X) (hdown : ∀ a₁ ∈ X, ∀ a₂ ∈ D, ⟨a₁, a₂⟩ₖ ∈ R → a₁ ∈ D) :
    D = X ∨ ∃ a ∈ X, D = initialSegment R X a := by
  by_cases hEq : D = X
  · exact Or.inl hEq
  · right
    have hne : IsNonempty (X \ D) := by
      by_contra hEmp
      apply hEq; ext x
      exact ⟨hDsub x, fun hx ↦ by
        by_contra hxD; exact hEmp ⟨x, mem_sdiff_iff.mpr ⟨hx, hxD⟩⟩⟩
    obtain ⟨a₀, ha₀, hmin⟩ := hwo.2 (X \ D) (fun _ hx ↦ (mem_sdiff_iff.mp hx).1) hne
    obtain ⟨ha₀X, ha₀D⟩ := mem_sdiff_iff.mp ha₀
    refine ⟨a₀, ha₀X, ?_⟩
    ext x
    rw [mem_initialSegment_iff]
    constructor
    · intro hxD
      rcases hwo.1.trichotomy (hDsub x hxD) ha₀X with hlt | rfl | hgt
      · exact ⟨hDsub x hxD, hlt⟩
      · exact (ha₀D hxD).elim
      · exact (ha₀D (hdown a₀ ha₀X x hxD hgt)).elim
    · rintro ⟨hxX, hxa₀⟩
      by_contra hxD
      rcases hmin x (mem_sdiff_iff.mpr ⟨hxX, hxD⟩) with rfl | ha₀x
      · exact hwo.1.irrefl ha₀X hxa₀
      · exact hwo.1.asymm hxX ha₀X hxa₀ ha₀x

/-- `a ∈ X` and `b ∈ Y` have isomorphic initial segments in `(X, R)` and `(Y, S)`. -/
def InitSegIso (R X S Y a b : V) : Prop :=
  a ∈ X ∧ b ∈ Y ∧ ∃ f, IsOrderIso R (initialSegment R X a) S (initialSegment S Y b) f

instance InitSegIso.definable (R X S Y : V) : ℒₛₑₜ-relation[V] (InitSegIso R X S Y) := by
  unfold InitSegIso; definability

/-- Set of all pairs `⟨a, b⟩ₖ ∈ X ×ˢ Y` whose initial segments are order-isomorphic. -/
noncomputable def initSegIsoRel (R X S Y : V) : V :=
  sep (X ×ˢ Y) (fun p ↦ InitSegIso R X S Y (kpair.π₁ p) (kpair.π₂ p)) (by definability)

@[simp] lemma kpair_mem_initSegIsoRel_iff {R X S Y a b : V} :
    ⟨a, b⟩ₖ ∈ initSegIsoRel R X S Y ↔ InitSegIso R X S Y a b := by
  simp only [initSegIsoRel, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨And.right, fun h ↦ ⟨⟨h.1, h.2.1⟩, h⟩⟩

private lemma not_iso_initialSegment_of_lt {R X a₁ a₂ f : V} (hwo : IsWellOrderOn R X)
    (ha₁ : a₁ ∈ X) (ha₂ : a₂ ∈ X) (hlt : ⟨a₁, a₂⟩ₖ ∈ R)
    (hf : IsOrderIso R (initialSegment R X a₁) R (initialSegment R X a₂) f) : False := by
  let I₂ := initialSegment R X a₂
  let R₂ := R ∩ (I₂ ×ˢ I₂)
  have hwo₂ : IsWellOrderOn R₂ I₂ := hwo.restrict_subset (initialSegment_subset R X a₂)
  have ha₁seg : a₁ ∈ I₂ := mem_initialSegment_iff.mpr ⟨ha₁, hlt⟩
  have hsegEq : initialSegment R₂ I₂ a₁ = initialSegment R X a₁ := by
    ext x
    simp only [R₂, I₂, mem_initialSegment_iff, mem_inter_iff, kpair_mem_iff]
    exact ⟨fun ⟨⟨hxX, _⟩, ⟨hxa₁, _⟩⟩ ↦ ⟨hxX, hxa₁⟩,
      fun ⟨hxX, hxa₁⟩ ↦
        have hxa₂ := hwo.1.trans hxX ha₁ ha₂ hxa₁ hlt
        ⟨⟨hxX, hxa₂⟩, hxa₁, ⟨hxX, hxa₂⟩, ha₁, hlt⟩⟩
  have hv {x : V} (hx : x ∈ I₂) : (inverse f) ‘ x ∈ I₂ := by
    obtain ⟨hvX, hva₁⟩ := mem_initialSegment_iff.mp (value_mem_of_mem_function hf.symm.1 hx)
    exact mem_initialSegment_iff.mpr ⟨hvX, hwo.1.trans hvX ha₁ ha₂ hva₁ hlt⟩
  have hiso : IsOrderIso R₂ I₂ R₂ (initialSegment R₂ I₂ a₁) (inverse f) := by
    rw [hsegEq]
    refine ⟨hf.symm.1, hf.symm.2.1, hf.symm.2.2.1, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    simp only [R₂, mem_inter_iff, kpair_mem_iff, hx₁, hx₂, hv hx₁, hv hx₂, and_true]
    exact hf.symm.rel_iff hx₁ hx₂
  exact IsOrderIso.not_iso_initialSegment hwo₂ ha₁seg hiso

private lemma initialSegment_unique_of_wellOrder {R X a₁ a₂ f : V} (hwo : IsWellOrderOn R X)
    (ha₁ : a₁ ∈ X) (ha₂ : a₂ ∈ X)
    (hf : IsOrderIso R (initialSegment R X a₁) R (initialSegment R X a₂) f) : a₁ = a₂ := by
  rcases hwo.1.trichotomy ha₁ ha₂ with hlt | hEq | hgt
  · exact (not_iso_initialSegment_of_lt hwo ha₁ ha₂ hlt hf).elim
  · exact hEq
  · exact (not_iso_initialSegment_of_lt hwo ha₂ ha₁ hgt hf.symm).elim

private lemma initSegIsoRel_order_dir {R X S Y x₁ x₂ y₁ y₂ g₁ g₂ : V}
    (hR : IsWellOrderOn R X) (hS : IsWellOrderOn S Y)
    (hx₁X : x₁ ∈ X) (hx₂X : x₂ ∈ X) (hy₁Y : y₁ ∈ Y) (hy₂Y : y₂ ∈ Y)
    (hg₁ : IsOrderIso R (initialSegment R X x₁) S (initialSegment S Y y₁) g₁)
    (hg₂ : IsOrderIso R (initialSegment R X x₂) S (initialSegment S Y y₂) g₂)
    (hlt : ⟨x₁, x₂⟩ₖ ∈ R) : ⟨y₁, y₂⟩ₖ ∈ S := by
  have hx₁seg : x₁ ∈ initialSegment R X x₂ := mem_initialSegment_iff.mpr ⟨hx₁X, hlt⟩
  obtain ⟨z, hzseg, hx₁z⟩ := exists_of_mem_function hg₂.1 x₁ hx₁seg
  have hres := hg₂.restrict_initialSegment hx₁z
  rw [initialSegment_of_initialSegment hR.1 hx₂X hx₁seg,
    initialSegment_of_initialSegment hS.1 hy₂Y hzseg] at hres
  have hzy : y₁ = z := initialSegment_unique_of_wellOrder hS hy₁Y
    (mem_initialSegment_iff.mp hzseg).1 (hg₁.symm.comp hres)
  exact hzy ▸ (mem_initialSegment_iff.mp hzseg).2

/-- **Comparability of well-orders**: for any two well-orders `(X, R)` and `(Y, S)`, the canonical
relation `initSegIsoRel R X S Y` is an order isomorphism between `(X, R)` and `(Y, S)`, or between
a proper initial segment of one and the whole of the other. -/
theorem wellOrder_comparable {R X S Y : V} (hR : IsWellOrderOn R X) (hS : IsWellOrderOn S Y) :
    IsOrderIso R X S Y (initSegIsoRel R X S Y) ∨
    (∃ a ∈ X, IsOrderIso R (initialSegment R X a) S Y (initSegIsoRel R X S Y)) ∨
    (∃ b ∈ Y, IsOrderIso R X S (initialSegment S Y b) (initSegIsoRel R X S Y)) := by
  let F := initSegIsoRel R X S Y
  let D := domain F
  let E := range F
  have hFsub : F ⊆ X ×ˢ Y := sep_subset
  have huniqR : ∀ a b₁ b₂, ⟨a, b₁⟩ₖ ∈ F → ⟨a, b₂⟩ₖ ∈ F → b₁ = b₂ := by
    intro a b₁ b₂ h₁ h₂
    obtain ⟨_, hb₁, _, hf₁⟩ := kpair_mem_initSegIsoRel_iff.mp h₁
    obtain ⟨_, hb₂, _, hf₂⟩ := kpair_mem_initSegIsoRel_iff.mp h₂
    exact initialSegment_unique_of_wellOrder hS hb₁ hb₂ (hf₁.symm.comp hf₂)
  have huniqL : ∀ a₁ a₂ b, ⟨a₁, b⟩ₖ ∈ F → ⟨a₂, b⟩ₖ ∈ F → a₁ = a₂ := by
    intro a₁ a₂ b h₁ h₂
    obtain ⟨ha₁, _, _, hf₁⟩ := kpair_mem_initSegIsoRel_iff.mp h₁
    obtain ⟨ha₂, _, _, hf₂⟩ := kpair_mem_initSegIsoRel_iff.mp h₂
    exact initialSegment_unique_of_wellOrder hR ha₁ ha₂ (hf₁.comp hf₂.symm)
  have hFfun : F ∈ E ^ D := by
    apply mem_function.intro
    · intro p hp
      obtain ⟨_, _, _, _, rfl⟩ := mem_prod_iff.mp (hFsub p hp)
      exact kpair_mem_iff.mpr ⟨mem_domain_of_kpair_mem hp, mem_range_of_kpair_mem hp⟩
    · intro a ha
      obtain ⟨b, hab⟩ := mem_domain_iff.mp ha
      exact ExistsUnique.intro b hab fun b' hb' ↦ huniqR a b' b hb' hab
  have hFiso : IsOrderIso R D S E F := by
    refine ⟨hFfun, huniqL, rfl, fun a₁ ha₁ a₂ ha₂ ↦ ?_⟩
    obtain ⟨b₁, hb₁⟩ := mem_domain_iff.mp ha₁
    obtain ⟨b₂, hb₂⟩ := mem_domain_iff.mp ha₂
    rw [value_eq_of_kpair_mem hFfun hb₁, value_eq_of_kpair_mem hFfun hb₂]
    obtain ⟨ha₁X, hb₁Y, _, hf₁⟩ := kpair_mem_initSegIsoRel_iff.mp hb₁
    obtain ⟨ha₂X, hb₂Y, _, hf₂⟩ := kpair_mem_initSegIsoRel_iff.mp hb₂
    refine ⟨initSegIsoRel_order_dir hR hS ha₁X ha₂X hb₁Y hb₂Y hf₁ hf₂, fun hlt ↦ ?_⟩
    rcases hR.1.trichotomy ha₁X ha₂X with h | rfl | h
    · exact h
    · exact (hS.1.irrefl hb₁Y (huniqR a₁ b₁ b₂ hb₁ hb₂ ▸ hlt)).elim
    · exact (hS.1.asymm hb₁Y hb₂Y hlt
        (initSegIsoRel_order_dir hR hS ha₂X ha₁X hb₂Y hb₁Y hf₂ hf₁ h)).elim
  have hDcases : D = X ∨ ∃ a ∈ X, D = initialSegment R X a := by
    refine hR.eq_or_eq_initialSegment_of_downwardClosed (domain_subset_of_subset_prod hFsub) ?_
    intro a₁ ha₁X a₂ ha₂D hlt
    obtain ⟨b₂, hab₂⟩ := mem_domain_iff.mp ha₂D
    obtain ⟨ha₂X, hb₂Y, _, hf₂⟩ := kpair_mem_initSegIsoRel_iff.mp hab₂
    have ha₁seg : a₁ ∈ initialSegment R X a₂ := mem_initialSegment_iff.mpr ⟨ha₁X, hlt⟩
    obtain ⟨b₁, hb₁seg, ha₁b₁⟩ := exists_of_mem_function hf₂.1 a₁ ha₁seg
    have hres := hf₂.restrict_initialSegment ha₁b₁
    rw [initialSegment_of_initialSegment hR.1 ha₂X ha₁seg,
      initialSegment_of_initialSegment hS.1 hb₂Y hb₁seg] at hres
    exact mem_domain_of_kpair_mem (kpair_mem_initSegIsoRel_iff.mpr
      ⟨ha₁X, (mem_initialSegment_iff.mp hb₁seg).1, _, hres⟩)
  have hEcases : E = Y ∨ ∃ b ∈ Y, E = initialSegment S Y b := by
    refine hS.eq_or_eq_initialSegment_of_downwardClosed (range_subset_of_subset_prod hFsub) ?_
    intro b₁ hb₁Y b₂ hb₂E hlt
    obtain ⟨a₂, hab₂⟩ := mem_range_iff.mp hb₂E
    obtain ⟨ha₂X, hb₂Y, _, hf₂⟩ := kpair_mem_initSegIsoRel_iff.mp hab₂
    have hb₁seg : b₁ ∈ initialSegment S Y b₂ := mem_initialSegment_iff.mpr ⟨hb₁Y, hlt⟩
    obtain ⟨a₁, ha₁seg, hb₁a₁⟩ := exists_of_mem_function hf₂.symm.1 b₁ hb₁seg
    have hres := hf₂.symm.restrict_initialSegment hb₁a₁
    rw [initialSegment_of_initialSegment hS.1 hb₂Y hb₁seg,
      initialSegment_of_initialSegment hR.1 ha₂X ha₁seg] at hres
    exact mem_range_of_kpair_mem (kpair_mem_initSegIsoRel_iff.mpr
      ⟨(mem_initialSegment_iff.mp ha₁seg).1, hb₁Y, _, hres.symm⟩)
  rcases hDcases with hDX | ⟨a₀, ha₀X, hDa₀⟩
  · rcases hEcases with hEY | ⟨b₀, hb₀Y, hEb₀⟩
    · left; change IsOrderIso R X S Y F; rw [← hDX, ← hEY]; exact hFiso
    · right; right; refine ⟨b₀, hb₀Y, ?_⟩
      change IsOrderIso R X S (initialSegment S Y b₀) F; rw [← hDX, ← hEb₀]; exact hFiso
  · rcases hEcases with hEY | ⟨b₀, hb₀Y, hEb₀⟩
    · right; left; refine ⟨a₀, ha₀X, ?_⟩
      change IsOrderIso R (initialSegment R X a₀) S Y F; rw [← hDa₀, ← hEY]; exact hFiso
    · exfalso
      have hiso₀ : IsOrderIso R (initialSegment R X a₀) S (initialSegment S Y b₀) F := by
        rw [← hDa₀, ← hEb₀]; exact hFiso
      have hInF : ⟨a₀, b₀⟩ₖ ∈ F :=
        kpair_mem_initSegIsoRel_iff.mpr ⟨ha₀X, hb₀Y, F, hiso₀⟩
      have ha₀D : a₀ ∈ D := mem_domain_of_kpair_mem hInF
      rw [hDa₀, mem_initialSegment_iff] at ha₀D
      exact hR.1.irrefl ha₀X ha₀D.2

end FFL.FirstOrder.SetTheory
