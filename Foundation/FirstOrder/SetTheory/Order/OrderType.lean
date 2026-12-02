module

public import Foundation.FirstOrder.SetTheory.Order.Basic
public import Foundation.FirstOrder.SetTheory.Ordinal
public import Foundation.FirstOrder.SetTheory.ZF.ZF

/-!
# Well-order types and the Burali–Forti paradox

This file proves the Burali–Forti paradox in `Z`, introduces the membership relation `memRelOn` on
a set (which well-orders every ordinal), and proves in `ZF` the representation theorem for
well-orders: every well-ordered set `(Y, S)` is uniquely order-isomorphic to a unique ordinal
`wellOrderType S Y hS`.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 2]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

section Z

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-! ### Burali–Forti paradox -/

/-- There is no set of all ordinals. -/
theorem not_exists_set_of_all_ordinals : ¬ ∃ X : V, ∀ x, x ∈ X ↔ IsOrdinal x := by
  rintro ⟨X, hX⟩
  have hord : IsOrdinal X :=
    IsOrdinal.of_transitive_of_isOrdinal
      ⟨fun α hα β hβα ↦ (hX β).mpr (have : IsOrdinal α := (hX α).mp hα; IsOrdinal.of_mem hβα)⟩
      fun α hα ↦ (hX α).mp hα
  exact mem_irrefl X ((hX X).mpr hord)

/-- No set contains every ordinal. -/
theorem not_exists_set_containing_all_ordinals : ¬ ∃ X : V, ∀ x, IsOrdinal x → x ∈ X := by
  rintro ⟨X, hX⟩
  exact not_exists_set_of_all_ordinals ⟨{x ∈ X ; IsOrdinal x}, fun x ↦ by
    simp only [mem_sep_iff]
    exact ⟨And.right, fun h ↦ ⟨hX x h, h⟩⟩⟩

/-! ### Membership relation on a set -/

/-- The strict membership relation `{(x, y) ∈ X ×ˢ X | x ∈ y}` on a set `X`. -/
noncomputable def memRelOn (X : V) : V :=
  {p ∈ X ×ˢ X ; ∃ x y, p = ⟨x, y⟩ₖ ∧ x ∈ y}

def memRelOn.dfn : SetTheorySemisentence 2 :=
  f“R X. ∀ p, p ∈ R ↔ p ∈ !prod.dfn X X ∧ ∃ x y, p = !kpair.dfn x y ∧ x ∈ y”

instance memRelOn.defined : ℒₛₑₜ-function₁[V] memRelOn via memRelOn.dfn :=
  ⟨fun v ↦ by simp [memRelOn.dfn, memRelOn]; simp only [mem_ext_iff, mem_sep_iff]⟩

instance memRelOn.definable : ℒₛₑₜ-function₁[V] memRelOn := memRelOn.defined.to_definable

@[simp] lemma kpair_mem_memRelOn_iff {X a b : V} :
    ⟨a, b⟩ₖ ∈ memRelOn X ↔ a ∈ X ∧ b ∈ X ∧ a ∈ b := by
  simp [memRelOn, and_assoc]

lemma strictLinearOrderOn_memRelOn {α : V} [hα : IsOrdinal α] :
    IsStrictLinearOrderOn (memRelOn α) α := by
  refine ⟨sep_subset, fun x _ hxx ↦ mem_irrefl x (kpair_mem_memRelOn_iff.mp hxx).2.2,
    fun x hx y hy z hz hxy hyz ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have : IsOrdinal z := IsOrdinal.of_mem hz
    exact kpair_mem_memRelOn_iff.mpr ⟨hx, hz,
      IsTransitive.mem_trans this.toIsTransitive
        (kpair_mem_memRelOn_iff.mp hxy).2.2 (kpair_mem_memRelOn_iff.mp hyz).2.2⟩
  · rcases hα.trichotomy x hx y hy with hlt | hEq | hgt
    · exact Or.inl (kpair_mem_memRelOn_iff.mpr ⟨hx, hy, hlt⟩)
    · exact Or.inr (Or.inl hEq)
    · exact Or.inr (Or.inr (kpair_mem_memRelOn_iff.mpr ⟨hy, hx, hgt⟩))

lemma wellOrderOn_memRelOn {α : V} [hα : IsOrdinal α] : IsWellOrderOn (memRelOn α) α := by
  refine ⟨strictLinearOrderOn_memRelOn, fun A hA hAne ↦ ?_⟩
  obtain ⟨m, hmA, hmin⟩ := foundation A
  refine ⟨m, hmA, fun a haA ↦ ?_⟩
  rcases hα.trichotomy m (hA m hmA) a (hA a haA) with hma | hEq | ham
  · exact Or.inr (kpair_mem_memRelOn_iff.mpr ⟨hA m hmA, hA a haA, hma⟩)
  · exact Or.inl hEq.symm
  · exact (hmin a haA ham).elim

lemma initialSegment_memRelOn_eq {α a : V} [hα : IsOrdinal α] (ha : a ∈ α) :
    initialSegment (memRelOn α) α a = a := by
  ext x
  simp only [mem_initialSegment_iff, kpair_mem_memRelOn_iff]
  exact ⟨fun h ↦ h.2.2.2, fun hxa ↦ ⟨hα.transitive a ha x hxa, hα.transitive a ha x hxa, ha, hxa⟩⟩

lemma IsOrderIso.memRelOn_of_mem_left {S Y α a f : V} [hα : IsOrdinal α] (ha : a ∈ α)
    (h : IsOrderIso (memRelOn α) a S Y f) : IsOrderIso (memRelOn a) a S Y f := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hx₁α : x₁ ∈ α := hα.transitive a ha x₁ hx₁
  have hx₂α : x₂ ∈ α := hα.transitive a ha x₂ hx₂
  simp only [kpair_mem_memRelOn_iff, hx₁, hx₂, true_and]
  simpa [kpair_mem_memRelOn_iff, hx₁α, hx₂α] using h.rel_iff hx₁ hx₂

lemma IsOrderIso.memRelOn_of_mem_right {R X α a f : V} [hα : IsOrdinal α] (ha : a ∈ α)
    (h : IsOrderIso R X (memRelOn α) a f) : IsOrderIso R X (memRelOn a) a f := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hv₁ : f ‘ x₁ ∈ a := value_mem_of_mem_function h.1 hx₁
  have hv₂ : f ‘ x₂ ∈ a := value_mem_of_mem_function h.1 hx₂
  have hv₁α : f ‘ x₁ ∈ α := hα.transitive a ha _ hv₁
  have hv₂α : f ‘ x₂ ∈ α := hα.transitive a ha _ hv₂
  simpa [kpair_mem_memRelOn_iff, hv₁, hv₂, hv₁α, hv₂α] using h.rel_iff hx₁ hx₂

lemma IsOrderIso.restrict_memRelOn {S Y α a y f : V} [hα : IsOrdinal α]
    (hf : IsOrderIso (memRelOn α) α S Y f) (ha : a ∈ α) (hay : ⟨a, y⟩ₖ ∈ f) :
    IsOrderIso (memRelOn a) a S (initialSegment S Y y) (f ↾ a) := by
  have hres := hf.restrict_initialSegment hay
  rw [initialSegment_memRelOn_eq ha] at hres
  exact hres.memRelOn_of_mem_left ha

/-- Two order-isomorphic ordinals are equal. -/
theorem IsOrdinal.eq_of_isOrderIso {α β f : V} [hα : IsOrdinal α] [hβ : IsOrdinal β]
    (hf : IsOrderIso (memRelOn α) α (memRelOn β) β f) : α = β := by
  have not_lt {γ δ g : V} [IsOrdinal γ] [IsOrdinal δ]
      (hg : IsOrderIso (memRelOn γ) γ (memRelOn δ) δ g) (hγδ : γ ∈ δ) : False := by
    have hiso : IsOrderIso (memRelOn δ) δ (memRelOn δ) (initialSegment (memRelOn δ) δ γ)
        (inverse g) := by
      rw [initialSegment_memRelOn_eq hγδ]
      refine ⟨hg.symm.1, hg.symm.2.1, hg.symm.2.2.1, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
      have hv₁ : (inverse g) ‘ x₁ ∈ γ := value_mem_of_mem_function hg.symm.1 hx₁
      have hv₂ : (inverse g) ‘ x₂ ∈ γ := value_mem_of_mem_function hg.symm.1 hx₂
      have hv₁δ : (inverse g) ‘ x₁ ∈ δ := IsTransitive.mem_trans inferInstance hv₁ hγδ
      have hv₂δ : (inverse g) ‘ x₂ ∈ δ := IsTransitive.mem_trans inferInstance hv₂ hγδ
      simpa [kpair_mem_memRelOn_iff, hv₁, hv₂, hv₁δ, hv₂δ] using hg.symm.rel_iff hx₁ hx₂
    exact IsOrderIso.not_iso_initialSegment wellOrderOn_memRelOn hγδ hiso
  rcases IsOrdinal.mem_trichotomy α β with hlt | hEq | hgt
  · exact (not_lt hf hlt).elim
  · exact hEq
  · exact (not_lt hf.symm hgt).elim

end Z

section ZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Order-type representation theorem -/

/-- **Representation theorem for well-orders**: every well-order `(Y, S)` is order-isomorphic to a
unique ordinal. -/
theorem existsUnique_ordinal_isOrderIso_of_wellOrderOn {S Y : V} (hS : IsWellOrderOn S Y) :
    ∃! α : V, IsOrdinal α ∧ ∃ f, IsOrderIso (memRelOn α) α S Y f := by
  let R : V → V → Prop := fun y α ↦
    IsOrdinal α ∧ ∃ f, IsOrderIso (memRelOn α) α S (initialSegment S Y y) f
  have hRdef : ℒₛₑₜ-relation[V] R := by unfold R; definability
  let Y₀ : V := sep Y (fun y ↦ ∃ α, R y α) (by have := hRdef; definability)
  have hRuniq : ∀ y ∈ Y₀, ∃! α, R y α := by
    intro y hy
    obtain ⟨α, hαord, f, hf⟩ := (mem_sep_iff.mp hy).2
    refine ExistsUnique.intro α ⟨hαord, f, hf⟩ fun β ⟨hβord, g, hg⟩ ↦ ?_
    exact IsOrdinal.eq_of_isOrderIso (hg.comp hf.symm)
  let A : V := replRelOverSet Y₀ R hRuniq hRdef
  have hAord : IsOrdinal A := by
    refine IsOrdinal.of_transitive_of_isOrdinal ⟨fun α hα β hβα ↦ ?_⟩ fun α hα ↦ ?_
    · obtain ⟨y, hy₀, hαord, f, hf⟩ := (replRelOverSet_spec hRdef).mp hα
      have hyY : y ∈ Y := (mem_sep_iff.mp hy₀).1
      obtain ⟨z, hzseg, hβz⟩ := exists_of_mem_function hf.1 β hβα
      have hres := hf.restrict_memRelOn hβα hβz
      rw [initialSegment_of_initialSegment hS.1 hyY hzseg] at hres
      have hzY : z ∈ Y := (mem_initialSegment_iff.mp hzseg).1
      have hβord : IsOrdinal β := IsOrdinal.of_mem hβα
      have hzY₀ : z ∈ Y₀ := mem_sep_iff.mpr ⟨hzY, β, hβord, _, hres⟩
      exact (replRelOverSet_spec hRdef).mpr ⟨z, hzY₀, hβord, _, hres⟩
    · obtain ⟨_, _, hαord, _⟩ := (replRelOverSet_spec hRdef).mp hα
      exact hαord
  have hex : ∃ f, IsOrderIso (memRelOn A) A S Y f := by
    rcases wellOrder_comparable (wellOrderOn_memRelOn (α := A)) hS with
      hiso | ⟨α, hαA, hiso⟩ | ⟨b, hbY, hiso⟩
    · exact ⟨_, hiso⟩
    · exfalso
      rw [initialSegment_memRelOn_eq hαA] at hiso
      have hαiso : IsOrderIso (memRelOn α) α S Y (initSegIsoRel (memRelOn A) A S Y) :=
        hiso.memRelOn_of_mem_left hαA
      obtain ⟨y, hy₀, _, g, hg⟩ := (replRelOverSet_spec hRdef).mp hαA
      have hyY : y ∈ Y := (mem_sep_iff.mp hy₀).1
      exact IsOrderIso.not_iso_initialSegment hS hyY (hαiso.symm.comp hg)
    · exfalso
      have hbY₀ : b ∈ Y₀ := mem_sep_iff.mpr ⟨hbY, A, hAord, _, hiso⟩
      exact mem_irrefl A ((replRelOverSet_spec hRdef).mpr ⟨b, hbY₀, hAord, _, hiso⟩)
  obtain ⟨f, hf⟩ := hex
  exact ExistsUnique.intro A ⟨hAord, f, hf⟩ fun β ⟨hβord, g, hg⟩ ↦
    IsOrdinal.eq_of_isOrderIso (hg.comp hf.symm)

/-- The unique ordinal order-isomorphic to a well-order `(Y, S)`, as an element of `V`. -/
noncomputable def wellOrderTypeVal (S Y : V) (hS : IsWellOrderOn S Y) : V :=
  Classical.choose! (existsUnique_ordinal_isOrderIso_of_wellOrderOn hS)

lemma wellOrderTypeVal_spec (S Y : V) (hS : IsWellOrderOn S Y) :
    IsOrdinal (wellOrderTypeVal S Y hS) ∧
    ∃ f, IsOrderIso (memRelOn (wellOrderTypeVal S Y hS)) (wellOrderTypeVal S Y hS) S Y f :=
  Classical.choose!_spec (existsUnique_ordinal_isOrderIso_of_wellOrderOn hS)

lemma wellOrderTypeVal_isOrdinal (S Y : V) (hS : IsWellOrderOn S Y) :
    IsOrdinal (wellOrderTypeVal S Y hS) :=
  (wellOrderTypeVal_spec S Y hS).1

/-- The order type of a well-order `(Y, S)` as a bundled `Ordinal V`. -/
noncomputable def wellOrderType (S Y : V) (hS : IsWellOrderOn S Y) : Ordinal V where
  val := wellOrderTypeVal S Y hS
  ordinal := wellOrderTypeVal_isOrdinal S Y hS

lemma wellOrderType_isOrderIso (S Y : V) (hS : IsWellOrderOn S Y) :
    ∃ f, IsOrderIso (memRelOn (wellOrderType S Y hS).val) (wellOrderType S Y hS).val S Y f :=
  (wellOrderTypeVal_spec S Y hS).2

lemma wellOrderTypeVal_eq_iff_isOrderIso {S Y α : V} (hS : IsWellOrderOn S Y) :
    α = wellOrderTypeVal S Y hS ↔
    IsOrdinal α ∧ ∃ f, IsOrderIso (memRelOn α) α S Y f :=
  Classical.choose!_eq_iff_right (existsUnique_ordinal_isOrderIso_of_wellOrderOn hS)

lemma wellOrderTypeVal_memRelOn {α : V} [hα : IsOrdinal α] :
    wellOrderTypeVal (memRelOn α) α wellOrderOn_memRelOn = α :=
  ((wellOrderTypeVal_eq_iff_isOrderIso wellOrderOn_memRelOn).mpr
    ⟨hα, identity α, IsOrderIso.refl (memRelOn α) α⟩).symm

lemma wellOrderTypeVal_eq_of_isOrderIso {R X S Y f : V} (hR : IsWellOrderOn R X)
    (hS : IsWellOrderOn S Y) (hf : IsOrderIso R X S Y f) :
    wellOrderTypeVal R X hR = wellOrderTypeVal S Y hS := by
  obtain ⟨hord, g, hg⟩ := wellOrderTypeVal_spec R X hR
  exact (wellOrderTypeVal_eq_iff_isOrderIso hS).mpr ⟨hord, _, hg.comp hf⟩

/-- Totalized order-type function returning `wellOrderTypeVal S Y hS` when `(Y, S)` is a well-order
and `∅` otherwise. -/
noncomputable def wellOrderTypeValTotal (S Y : V) : V := by
  classical
  exact if hS : IsWellOrderOn S Y then wellOrderTypeVal S Y hS else ∅

@[simp] lemma wellOrderTypeValTotal_of_wellOrderOn {S Y : V} (hS : IsWellOrderOn S Y) :
    wellOrderTypeValTotal S Y = wellOrderTypeVal S Y hS := by
  simp [wellOrderTypeValTotal, hS]

@[simp] lemma wellOrderTypeValTotal_of_not_wellOrderOn {S Y : V} (hS : ¬ IsWellOrderOn S Y) :
    wellOrderTypeValTotal S Y = ∅ := by
  simp [wellOrderTypeValTotal, hS]

lemma wellOrderTypeValTotal_eq_iff {S Y α : V} :
    α = wellOrderTypeValTotal S Y ↔
    (IsWellOrderOn S Y ∧ IsOrdinal α ∧ ∃ f, IsOrderIso (memRelOn α) α S Y f) ∨
    (¬ IsWellOrderOn S Y ∧ α = ∅) := by
  by_cases hS : IsWellOrderOn S Y
  · simp [hS, wellOrderTypeVal_eq_iff_isOrderIso hS]
  · simp [hS]

instance wellOrderTypeValTotal.definable : ℒₛₑₜ-function₂[V] wellOrderTypeValTotal := by
  have h : (fun α S Y : V ↦ α = wellOrderTypeValTotal S Y) =
      fun α S Y ↦ (IsWellOrderOn S Y ∧ IsOrdinal α ∧
        ∃ f, IsOrderIso (memRelOn α) α S Y f) ∨ (¬ IsWellOrderOn S Y ∧ α = ∅) := by
    funext α S Y
    exact propext wellOrderTypeValTotal_eq_iff
  change ℒₛₑₜ-relation₃[V] (fun α S Y ↦ α = wellOrderTypeValTotal S Y)
  rw [h]
  definability

end ZF

end FFL.FirstOrder.SetTheory
