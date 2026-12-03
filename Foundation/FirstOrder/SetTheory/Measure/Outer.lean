module

public import Foundation.FirstOrder.SetTheory.Measure.Basic
public import Foundation.FirstOrder.SetTheory.Measure.Extended
public import Foundation.FirstOrder.SetTheory.Measure.Measurable
public import Foundation.FirstOrder.SetTheory.Measure.RealProducts

/-!
# Outer Measures, Carathéodory Measurability, and Extended Measures

This file develops finite-valued and `[0, ∞]`-valued outer measures, Carathéodory's
measurability criterion, and induced countably additive measures in `ZF`:

- finite outer measures (`IsFiniteOuterMeasureOn`, `IsCaratheodoryMeasurable`,
  `caratheodoryMeasurableSets`), disjoint countable additivity, partial-union continuity,
  closure under countable unions, and induced finite measures
  (`IsFiniteOuterMeasureOn.exists_inducedMeasure`);
- extended `[0, ∞]`-valued outer measures (`IsOuterMeasureOn`, `IsOuterMeasureMeasurable`,
  `outerMeasureMeasurableSets`), image pullback and bijective transport of measurability
  and measurable envelopes (`IsOuterMeasureOn.exists_imagePullback`,
  `IsOuterMeasureOn.exists_measurableEnvelope_of_bijective_image`);
- localization to arbitrary finite-mass test sets (`IsOuterMeasureOn.exists_localization`),
  the finite-to-extended Carathéodory bridge (`IsOuterMeasureOn.measurableSets_isSigmaAlgebra`),
  continuity from below (`IsOuterMeasureOn.increasingUnion_isSupremum`), and finite cover
  and split bounds (`IsOuterMeasureOn.partialUnion_split_le_partialSum`);
- extended measures (`IsExtendedMeasureOn`, `IsExtendedFinitelyAdditiveOn`, `IsSigmaFiniteOn`),
  Carathéodory's induced extended measure (`IsOuterMeasureOn.exists_inducedExtendedMeasure`),
  null completion (`sigmaNullCompletion`), and sub-`σ`-algebra restriction.

## References

- [Jec03] Thomas Jech, *Set Theory*, Chapter 11 (Borel and Analytic Sets).
-/

@[expose] public section
namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

attribute [local aesop 5 (rule_sets := [Definability]) safe] Language.DefinableFunction₄.comp
attribute [local aesop 6 (rule_sets := [Definability]) safe] Language.DefinableRel₅.comp

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Finite outer measures and Carathéodory measurability -/

/-- Countable subadditivity for finite-valued set functions. -/
def IsSigmaSubadditiveOn (μ B : V) : Prop :=
  ∀ f, f ∈ B ^ (ω : V) → ∀ a s,
    a ∈ (reals : V) ^ (ω : V) →
    (∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) →
    HasNonnegativeRealSum a s → realLE (μ ‘ (⋃ˢ (range f))) s

instance IsSigmaSubadditiveOn.definable : ℒₛₑₜ-relation[V] IsSigmaSubadditiveOn := by
  unfold IsSigmaSubadditiveOn; zdef

/-- Finite-valued outer measures on `℘ X`. -/
def IsFiniteOuterMeasureOn (μ X : V) : Prop :=
  μ ∈ (reals : V) ^ (℘ X) ∧ μ ‘ (∅ : V) = realZero ∧
  (∀ A ⊆ X, ∀ C ⊆ X, A ⊆ C → realLE (μ ‘ A) (μ ‘ C)) ∧
  (∀ A ⊆ X, ∀ C ⊆ X, realLE (μ ‘ (A ∪ C)) (realAdd (μ ‘ A) (μ ‘ C))) ∧
  IsSigmaSubadditiveOn μ (℘ X)

instance IsFiniteOuterMeasureOn.definable : ℒₛₑₜ-relation[V] IsFiniteOuterMeasureOn := by
  unfold IsFiniteOuterMeasureOn realZero; zdef

/-- Carathéodory's splitting condition for a finite outer measure. -/
def IsCaratheodoryMeasurable (μ X A : V) : Prop :=
  A ⊆ X ∧ ∀ E ⊆ X, μ ‘ E = realAdd (μ ‘ (E ∩ A)) (μ ‘ (E \ A))

instance IsCaratheodoryMeasurable.definable :
    ℒₛₑₜ-relation₃[V] IsCaratheodoryMeasurable := by
  unfold IsCaratheodoryMeasurable; zdef

noncomputable def caratheodoryMeasurableSets (μ X : V) : V :=
  sep (℘ X) (fun A ↦ IsCaratheodoryMeasurable μ X A) (by zdef)

@[simp] theorem mem_caratheodoryMeasurableSets {μ X A : V} :
    A ∈ caratheodoryMeasurableSets μ X ↔ IsCaratheodoryMeasurable μ X A := by
  simp only [caratheodoryMeasurableSets, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

theorem IsFiniteOuterMeasureOn.value_real {μ X A : V}
    (h : IsFiniteOuterMeasureOn μ X) (hA : A ⊆ X) : μ ‘ A ∈ (reals : V) :=
  range_subset_of_mem_function h.1 _ (value_mem_range h.1 (mem_power_iff.mpr hA))

theorem IsFiniteOuterMeasureOn.nonneg {μ X A : V}
    (h : IsFiniteOuterMeasureOn μ X) (hA : A ⊆ X) : realLE realZero (μ ‘ A) := by
  simpa only [h.2.1] using h.2.2.1 ∅ (empty_subset X) A hA (empty_subset A)

theorem IsFiniteOuterMeasureOn.empty_measurable {μ X : V}
    (h : IsFiniteOuterMeasureOn μ X) : IsCaratheodoryMeasurable μ X ∅ :=
  ⟨empty_subset X, fun _ hE ↦ by
    simp only [inter_empty, sdiff_empty, h.2.1, realAdd_zero_left (h.value_real hE)]⟩

theorem IsCaratheodoryMeasurable.complement {μ X A : V}
    (hμ : IsFiniteOuterMeasureOn μ X) (hA : IsCaratheodoryMeasurable μ X A) :
    IsCaratheodoryMeasurable μ X (X \ A) := by
  refine ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, fun E hE ↦ ?_⟩
  have hFirst : E ∩ (X \ A) = E \ A := by
    ext x; simp only [mem_inter_iff, mem_sdiff_iff]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hE x h.1, h.2⟩⟩
  have hSecond : E \ (X \ A) = E ∩ A := by
    classical
    ext x; simp only [mem_inter_iff, mem_sdiff_iff]
    exact ⟨fun hx ↦ ⟨hx.1, by by_contra hn; exact hx.2 ⟨hE x hx.1, hn⟩⟩,
      fun hx ↦ ⟨hx.1, fun hn ↦ hn.2 hx.2⟩⟩
  rw [hFirst, hSecond, realAdd_comm
    (hμ.value_real (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1))
    (hμ.value_real (fun x hx ↦ hE x (mem_inter_iff.mp hx).1))]
  exact hA.2 E hE

theorem IsCaratheodoryMeasurable.add_disjoint {μ X A C : V}
    (hA : IsCaratheodoryMeasurable μ X A) (hC : C ⊆ X) (hDisjoint : A ∩ C = ∅) :
    μ ‘ (A ∪ C) = realAdd (μ ‘ A) (μ ‘ C) := by
  have hUnion : A ∪ C ⊆ X := fun x hx ↦ (mem_union_iff.mp hx).elim (hA.1 x) (hC x)
  have hInter : (A ∪ C) ∩ A = A := by ext x; simp
  have hDiff : (A ∪ C) \ A = C := by
    ext x; simp only [mem_sdiff_iff, mem_union_iff]
    refine ⟨fun hx ↦ hx.1.resolve_left hx.2, fun hx ↦ ⟨Or.inr hx, fun hxA ↦ ?_⟩⟩
    have hh : x ∈ A ∩ C := mem_inter_iff.mpr ⟨hxA, hx⟩
    rw [hDisjoint] at hh
    exact not_mem_empty hh
  simpa only [hInter, hDiff] using hA.2 (A ∪ C) hUnion

theorem IsFiniteOuterMeasureOn.measurable_of_split_le {μ X A : V}
    (hμ : IsFiniteOuterMeasureOn μ X) (hA : A ⊆ X)
    (hSplit : ∀ E ⊆ X, realLE (realAdd (μ ‘ (E ∩ A)) (μ ‘ (E \ A))) (μ ‘ E)) :
    IsCaratheodoryMeasurable μ X A := by
  refine ⟨hA, fun E hE ↦ ?_⟩
  have hUnion : (E ∩ A) ∪ (E \ A) = E := by
    ext x; simp only [mem_union_iff, mem_inter_iff, mem_sdiff_iff]; tauto
  apply realLE_antisymm _ (hSplit E hE)
  simpa only [hUnion] using hμ.2.2.2.1 (E ∩ A) (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
    (E \ A) (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1)

theorem IsCaratheodoryMeasurable.inter {μ X A C : V}
    (hμ : IsFiniteOuterMeasureOn μ X) (hA : IsCaratheodoryMeasurable μ X A)
    (hC : IsCaratheodoryMeasurable μ X C) : IsCaratheodoryMeasurable μ X (A ∩ C) := by
  apply hμ.measurable_of_split_le (fun x hx ↦ hA.1 x (mem_inter_iff.mp hx).1)
  intro E hE
  have hEA : E ∩ A ⊆ X := fun x hx ↦ hE x (mem_inter_iff.mp hx).1
  have hD : (E ∩ A) \ C ⊆ X := fun x hx ↦ hEA x (mem_sdiff_iff.mp hx).1
  have hF : E \ A ⊆ X := fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1
  have hI : (E ∩ A) ∩ C = E ∩ (A ∩ C) := by ext x; simp only [mem_inter_iff]; tauto
  have hUnion : ((E ∩ A) \ C) ∪ (E \ A) = E \ (A ∩ C) := by
    ext x; simp only [mem_union_iff, mem_inter_iff, mem_sdiff_iff]; tauto
  have hBound := hμ.2.2.2.1 ((E ∩ A) \ C) hD (E \ A) hF
  rw [hUnion] at hBound
  have hIR : μ ‘ (E ∩ (A ∩ C)) ∈ (reals : V) :=
    hμ.value_real (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
  have hTotal : μ ‘ E = realAdd (μ ‘ (E ∩ (A ∩ C)))
      (realAdd (μ ‘ ((E ∩ A) \ C)) (μ ‘ (E \ A))) := by
    rw [hA.2 E hE, hC.2 (E ∩ A) hEA, hI]
    exact realAdd_assoc hIR (hμ.value_real hD) (hμ.value_real hF)
  rw [hTotal]
  exact realLE_add_left hIR hBound

theorem IsFiniteOuterMeasureOn.space_measurable {μ X : V}
    (hμ : IsFiniteOuterMeasureOn μ X) : IsCaratheodoryMeasurable μ X X := by
  simpa only [sdiff_empty] using hμ.empty_measurable.complement hμ

theorem IsCaratheodoryMeasurable.union {μ X A C : V}
    (hμ : IsFiniteOuterMeasureOn μ X) (hA : IsCaratheodoryMeasurable μ X A)
    (hC : IsCaratheodoryMeasurable μ X C) : IsCaratheodoryMeasurable μ X (A ∪ C) := by
  classical
  have h := ((hA.complement hμ).inter hμ (hC.complement hμ)).complement hμ
  have he : X \ ((X \ A) ∩ (X \ C)) = A ∪ C := by
    ext x; simp only [mem_sdiff_iff, mem_inter_iff, mem_union_iff]
    constructor
    · intro hx; by_contra hn
      exact hx.2 ⟨⟨hx.1, fun ha ↦ hn (Or.inl ha)⟩, ⟨hx.1, fun hc ↦ hn (Or.inr hc)⟩⟩
    · rintro (hx | hx)
      · exact ⟨hA.1 x hx, fun hh ↦ hh.1.2 hx⟩
      · exact ⟨hC.1 x hx, fun hh ↦ hh.2.2 hx⟩
  rwa [he] at h

theorem IsFiniteOuterMeasureOn.measurableSets_isAlgebra {μ X : V}
    (hμ : IsFiniteOuterMeasureOn μ X) :
    IsAlgebraOfSubsetsOn (caratheodoryMeasurableSets μ X) X where
  subset_space := fun _ hA ↦ (mem_caratheodoryMeasurableSets.mp hA).1
  empty_mem := mem_caratheodoryMeasurableSets.mpr hμ.empty_measurable
  space_mem := mem_caratheodoryMeasurableSets.mpr hμ.space_measurable
  union_mem := fun _ hA _ hC ↦ mem_caratheodoryMeasurableSets.mpr
    ((mem_caratheodoryMeasurableSets.mp hA).union hμ (mem_caratheodoryMeasurableSets.mp hC))
  inter_mem := fun _ hA _ hC ↦ mem_caratheodoryMeasurableSets.mpr
    ((mem_caratheodoryMeasurableSets.mp hA).inter hμ (mem_caratheodoryMeasurableSets.mp hC))
  compl_mem := fun _ hA ↦ mem_caratheodoryMeasurableSets.mpr
    ((mem_caratheodoryMeasurableSets.mp hA).complement hμ)

/-! ### Extended outer measures and Carathéodory algebra -/

/-- Countable subadditivity for `[0, ∞]`-valued set functions. -/
def IsExtendedSigmaSubadditiveOn (μ B : V) : Prop :=
  ∀ f, f ∈ B ^ (ω : V) → ∀ a s,
    a ∈ (extendedNonnegativeReals : V) ^ (ω : V) →
    (∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) →
    HasExtendedNonnegativeSum a s → extendedNonnegativeRealLE (μ ‘ (⋃ˢ (range f))) s

instance IsExtendedSigmaSubadditiveOn.definable :
    ℒₛₑₜ-relation[V] IsExtendedSigmaSubadditiveOn := by
  unfold IsExtendedSigmaSubadditiveOn; zdef

/-- General `[0, ∞]`-valued outer measures on `℘ X`. -/
def IsOuterMeasureOn (μ X : V) : Prop :=
  μ ∈ (extendedNonnegativeReals : V) ^ (℘ X) ∧ μ ‘ (∅ : V) = realZero ∧
  (∀ A ⊆ X, ∀ C ⊆ X, A ⊆ C → extendedNonnegativeRealLE (μ ‘ A) (μ ‘ C)) ∧
  (∀ A ⊆ X, ∀ C ⊆ X,
    extendedNonnegativeRealLE (μ ‘ (A ∪ C)) (extendedNonnegativeRealAdd (μ ‘ A) (μ ‘ C))) ∧
  IsExtendedSigmaSubadditiveOn μ (℘ X)

instance IsOuterMeasureOn.definable : ℒₛₑₜ-relation[V] IsOuterMeasureOn := by
  unfold IsOuterMeasureOn realZero; zdef

/-- Carathéodory measurability for `[0, ∞]`-valued outer measures. -/
def IsOuterMeasureMeasurable (μ X A : V) : Prop :=
  A ⊆ X ∧ ∀ E ⊆ X, μ ‘ E = extendedNonnegativeRealAdd (μ ‘ (E ∩ A)) (μ ‘ (E \ A))

instance IsOuterMeasureMeasurable.definable :
    ℒₛₑₜ-relation₃[V] IsOuterMeasureMeasurable := by
  unfold IsOuterMeasureMeasurable; zdef

noncomputable def outerMeasureMeasurableSets (μ X : V) : V :=
  sep (℘ X) (fun A ↦ IsOuterMeasureMeasurable μ X A) (by zdef)

@[simp] theorem mem_outerMeasureMeasurableSets {μ X A : V} :
    A ∈ outerMeasureMeasurableSets μ X ↔ IsOuterMeasureMeasurable μ X A := by
  simp only [outerMeasureMeasurableSets, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

theorem IsOuterMeasureOn.value_mem {μ X A : V}
    (hμ : IsOuterMeasureOn μ X) (hA : A ⊆ X) : μ ‘ A ∈ (extendedNonnegativeReals : V) :=
  range_subset_of_mem_function hμ.1 _ (value_mem_range hμ.1 (mem_power_iff.mpr hA))

theorem IsOuterMeasureOn.empty_measurable {μ X : V}
    (hμ : IsOuterMeasureOn μ X) : IsOuterMeasureMeasurable μ X ∅ :=
  ⟨empty_subset X, fun _ hE ↦ by
    simp only [inter_empty, sdiff_empty, hμ.2.1]
    rw [extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals (hμ.value_mem hE),
      extendedNonnegativeRealAdd_zero_right (hμ.value_mem hE)]⟩

theorem IsOuterMeasureMeasurable.complement {μ X A : V}
    (hμ : IsOuterMeasureOn μ X) (hA : IsOuterMeasureMeasurable μ X A) :
    IsOuterMeasureMeasurable μ X (X \ A) := by
  refine ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, fun E hE ↦ ?_⟩
  have hFirst : E ∩ (X \ A) = E \ A := by
    ext x; simp only [mem_inter_iff, mem_sdiff_iff]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hE x h.1, h.2⟩⟩
  have hSecond : E \ (X \ A) = E ∩ A := by
    classical
    ext x; simp only [mem_inter_iff, mem_sdiff_iff]
    exact ⟨fun hx ↦ ⟨hx.1, by by_contra hn; exact hx.2 ⟨hE x hx.1, hn⟩⟩,
      fun hx ↦ ⟨hx.1, fun hn ↦ hn.2 hx.2⟩⟩
  rw [hFirst, hSecond, extendedNonnegativeRealAdd_comm
    (hμ.value_mem (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1))
    (hμ.value_mem (fun x hx ↦ hE x (mem_inter_iff.mp hx).1))]
  exact hA.2 E hE

theorem IsOuterMeasureOn.space_measurable {μ X : V} (hμ : IsOuterMeasureOn μ X) :
    IsOuterMeasureMeasurable μ X X := by
  simpa only [sdiff_empty] using hμ.empty_measurable.complement hμ

theorem IsOuterMeasureMeasurable.add_disjoint {μ X A C : V}
    (hA : IsOuterMeasureMeasurable μ X A) (hC : C ⊆ X) (hDisjoint : A ∩ C = ∅) :
    μ ‘ (A ∪ C) = extendedNonnegativeRealAdd (μ ‘ A) (μ ‘ C) := by
  have hUnion : A ∪ C ⊆ X := fun x hx ↦ (mem_union_iff.mp hx).elim (hA.1 x) (hC x)
  have hInter : (A ∪ C) ∩ A = A := by ext x; simp
  have hDiff : (A ∪ C) \ A = C := by
    ext x; simp only [mem_sdiff_iff, mem_union_iff]
    refine ⟨fun hx ↦ hx.1.resolve_left hx.2, fun hx ↦ ⟨Or.inr hx, fun hxA ↦ ?_⟩⟩
    have hh : x ∈ A ∩ C := mem_inter_iff.mpr ⟨hxA, hx⟩
    rw [hDisjoint] at hh
    exact not_mem_empty hh
  simpa only [hInter, hDiff] using hA.2 (A ∪ C) hUnion

theorem IsOuterMeasureOn.measurable_of_split_le {μ X A : V}
    (hμ : IsOuterMeasureOn μ X) (hA : A ⊆ X)
    (hSplit : ∀ E ⊆ X, extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (μ ‘ (E ∩ A)) (μ ‘ (E \ A))) (μ ‘ E)) :
    IsOuterMeasureMeasurable μ X A := by
  refine ⟨hA, fun E hE ↦ ?_⟩
  have hUnion : (E ∩ A) ∪ (E \ A) = E := by
    ext x; simp only [mem_union_iff, mem_inter_iff, mem_sdiff_iff]; tauto
  apply extendedNonnegativeRealLE_antisymm _ (hSplit E hE)
  simpa only [hUnion] using hμ.2.2.2.1 (E ∩ A) (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
    (E \ A) (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1)

theorem IsOuterMeasureMeasurable.inter {μ X A C : V}
    (hμ : IsOuterMeasureOn μ X) (hA : IsOuterMeasureMeasurable μ X A)
    (hC : IsOuterMeasureMeasurable μ X C) : IsOuterMeasureMeasurable μ X (A ∩ C) := by
  apply hμ.measurable_of_split_le (fun x hx ↦ hA.1 x (mem_inter_iff.mp hx).1)
  intro E hE
  have hEA : E ∩ A ⊆ X := fun x hx ↦ hE x (mem_inter_iff.mp hx).1
  have hD : (E ∩ A) \ C ⊆ X := fun x hx ↦ hEA x (mem_sdiff_iff.mp hx).1
  have hF : E \ A ⊆ X := fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1
  have hI : (E ∩ A) ∩ C = E ∩ (A ∩ C) := by ext x; simp only [mem_inter_iff]; tauto
  have hUnion : ((E ∩ A) \ C) ∪ (E \ A) = E \ (A ∩ C) := by
    ext x; simp only [mem_union_iff, mem_inter_iff, mem_sdiff_iff]; tauto
  have hBound := hμ.2.2.2.1 ((E ∩ A) \ C) hD (E \ A) hF
  rw [hUnion] at hBound
  have hIR := hμ.value_mem (fun x hx ↦ hE x (mem_inter_iff.mp hx).1 : E ∩ (A ∩ C) ⊆ X)
  have hTotal : μ ‘ E = extendedNonnegativeRealAdd (μ ‘ (E ∩ (A ∩ C)))
      (extendedNonnegativeRealAdd (μ ‘ ((E ∩ A) \ C)) (μ ‘ (E \ A))) := by
    rw [hA.2 E hE, hC.2 (E ∩ A) hEA, hI]
    exact extendedNonnegativeRealAdd_assoc hIR (hμ.value_mem hD) (hμ.value_mem hF)
  rw [hTotal]
  exact extendedNonnegativeRealLE_add_left hIR hBound

theorem IsOuterMeasureMeasurable.union {μ X A C : V}
    (hμ : IsOuterMeasureOn μ X) (hA : IsOuterMeasureMeasurable μ X A)
    (hC : IsOuterMeasureMeasurable μ X C) : IsOuterMeasureMeasurable μ X (A ∪ C) := by
  classical
  have h := ((hA.complement hμ).inter hμ (hC.complement hμ)).complement hμ
  have he : X \ ((X \ A) ∩ (X \ C)) = A ∪ C := by
    ext x; simp only [mem_sdiff_iff, mem_inter_iff, mem_union_iff]
    constructor
    · intro hx; by_contra hn
      exact hx.2 ⟨⟨hx.1, fun ha ↦ hn (Or.inl ha)⟩, ⟨hx.1, fun hc ↦ hn (Or.inr hc)⟩⟩
    · rintro (hx | hx)
      · exact ⟨hA.1 x hx, fun hh ↦ hh.1.2 hx⟩
      · exact ⟨hC.1 x hx, fun hh ↦ hh.2.2 hx⟩
  rwa [he] at h

theorem IsOuterMeasureOn.measurableSets_isAlgebra {μ X : V} (hμ : IsOuterMeasureOn μ X) :
    IsAlgebraOfSubsetsOn (outerMeasureMeasurableSets μ X) X where
  subset_space := fun _ hA ↦ (mem_outerMeasureMeasurableSets.mp hA).1
  empty_mem := mem_outerMeasureMeasurableSets.mpr hμ.empty_measurable
  space_mem := mem_outerMeasureMeasurableSets.mpr hμ.space_measurable
  union_mem := fun _ hA _ hC ↦ mem_outerMeasureMeasurableSets.mpr
    ((mem_outerMeasureMeasurableSets.mp hA).union hμ (mem_outerMeasureMeasurableSets.mp hC))
  inter_mem := fun _ hA _ hC ↦ mem_outerMeasureMeasurableSets.mpr
    ((mem_outerMeasureMeasurableSets.mp hA).inter hμ (mem_outerMeasureMeasurableSets.mp hC))
  compl_mem := fun _ hA ↦ mem_outerMeasureMeasurableSets.mpr
    ((mem_outerMeasureMeasurableSets.mp hA).complement hμ)

/-! ### Image pullback and bijective transport -/

theorem image_union_eq (e A C : V) : (e “ (A ∪ C)) = (e “ A) ∪ (e “ C) := by
  ext y
  simp only [mem_image_iff, mem_union_iff]
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact hx.elim (fun hx ↦ Or.inl ⟨x, hx, hxy⟩) (fun hx ↦ Or.inr ⟨x, hx, hxy⟩)
  · rintro (⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩) <;> exact ⟨x, by tauto, hxy⟩

theorem image_inter_eq_of_injective {e A C : V} (he : Injective e) :
    (e “ (A ∩ C)) = (e “ A) ∩ (e “ C) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    exact mem_inter_iff.mpr ⟨mem_image_iff.mpr ⟨x, (mem_inter_iff.mp hx).1, hxy⟩,
      mem_image_iff.mpr ⟨x, (mem_inter_iff.mp hx).2, hxy⟩⟩
  · intro hy
    obtain ⟨ha, hc⟩ := mem_inter_iff.mp hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp ha
    obtain ⟨z, hz, hzy⟩ := mem_image_iff.mp hc
    exact mem_image_iff.mpr ⟨x, mem_inter_iff.mpr ⟨hx, (he x z y hxy hzy).symm ▸ hz⟩, hxy⟩

theorem image_sdiff_eq_of_injective {e A C : V} (he : Injective e) :
    (e “ (A \ C)) = (e “ A) \ (e “ C) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    obtain ⟨hxA, hxNot⟩ := mem_sdiff_iff.mp hx
    refine mem_sdiff_iff.mpr ⟨mem_image_iff.mpr ⟨x, hxA, hxy⟩, fun hyC ↦ ?_⟩
    obtain ⟨z, hz, hzy⟩ := mem_image_iff.mp hyC
    exact hxNot ((he x z y hxy hzy).symm ▸ hz)
  · intro hy
    obtain ⟨hyA, hyNot⟩ := mem_sdiff_iff.mp hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hyA
    exact mem_image_iff.mpr ⟨x, mem_sdiff_iff.mpr ⟨hx,
      fun hxC ↦ hyNot (mem_image_iff.mpr ⟨x, hxC, hxy⟩)⟩, hxy⟩

theorem IsOuterMeasureOn.exists_imagePullback {ν Y e X : V}
    (hν : IsOuterMeasureOn ν Y) (he : e ∈ Y ^ X) :
    ∃ ρ, IsOuterMeasureOn ρ X ∧ ∀ A ⊆ X, ρ ‘ A = ν ‘ (e “ A) := by
  have hρDef : ℒₛₑₜ-function₁[V] (fun A ↦ ν ‘ (e “ A)) := by zdef
  have hρMap : ∀ A ∈ ℘ X, ν ‘ (e “ A) ∈ (extendedNonnegativeReals : V) :=
    fun _ _ ↦ hν.value_mem (image_subset_of_mem_function he)
  let ρ := graphOfDefinable (℘ X) extendedNonnegativeReals (fun A ↦ ν ‘ (e “ A)) hρDef
  have hρ : ρ ∈ (extendedNonnegativeReals : V) ^ (℘ X) :=
    graphOfDefinable_mem_function hρDef hρMap
  have hVal : ∀ A ⊆ X, ρ ‘ A = ν ‘ (e “ A) := fun _ hA ↦
    value_graphOfDefinable hρDef hρMap (mem_power_iff.mpr hA)
  refine ⟨ρ, ⟨hρ, ?_, ?_, ?_, ?_⟩, hVal⟩
  · rw [hVal ∅ (empty_subset X)]
    have hz : (e “ (∅ : V)) = ∅ := by ext y; simp only [mem_image_iff, not_mem_empty]; tauto
    rw [hz]; exact hν.2.1
  · intro A hA C hC hAC
    rw [hVal A hA, hVal C hC]
    exact hν.2.2.1 _ (image_subset_of_mem_function he) _
      (image_subset_of_mem_function he) (image_mono hAC)
  · intro A hA C hC
    rw [hVal (A ∪ C) (fun x hx ↦ (mem_union_iff.mp hx).elim (hA x) (hC x)),
      hVal A hA, hVal C hC, image_union_eq]
    exact hν.2.2.2.1 _ (image_subset_of_mem_function he) _ (image_subset_of_mem_function he)
  · intro f hf a s ha hTerms hSum
    have hgDef : ℒₛₑₜ-function₁[V] (fun n ↦ e “ (f ‘ n)) := by zdef
    have hgMap : ∀ n ∈ (ω : V), e “ (f ‘ n) ∈ ℘ Y :=
      fun _ _ ↦ mem_power_iff.mpr (image_subset_of_mem_function he)
    let g := graphOfDefinable (ω : V) (℘ Y) (fun n ↦ e “ (f ‘ n)) hgDef
    have hg : g ∈ (℘ Y) ^ (ω : V) := graphOfDefinable_mem_function hgDef hgMap
    have hgVal : ∀ n ∈ (ω : V), g ‘ n = e “ (f ‘ n) :=
      fun _ hn ↦ value_graphOfDefinable hgDef hgMap hn
    have hUnionX : ⋃ˢ range f ⊆ X := fun x hx ↦ by
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      exact mem_power_iff.mp (range_subset_of_mem_function hf A hA) x hxA
    have hUnion : (e “ (⋃ˢ range f)) = ⋃ˢ range g := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
        obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
        obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
        have hn := (mem_of_mem_functions hf hnA).1
        refine mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn, ?_⟩
        rw [hgVal n hn]
        exact mem_image_iff.mpr ⟨x, (value_eq_of_kpair_mem hf hnA).symm ▸ hxA, hxy⟩
      · intro hy
        obtain ⟨D, hD, hyD⟩ := mem_sUnion_iff.mp hy
        obtain ⟨n, hnD⟩ := mem_range_iff.mp hD
        have hn := (mem_of_mem_functions hg hnD).1
        have hyImage : y ∈ e “ (f ‘ n) := by
          simpa only [(value_eq_of_kpair_mem hg hnD).symm, hgVal n hn] using hyD
        obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hyImage
        exact mem_image_iff.mpr ⟨x, mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, hx⟩, hxy⟩
    rw [hVal _ hUnionX, hUnion]
    refine hν.2.2.2.2 g hg a s ha (fun n hn ↦ ?_) hSum
    rw [hgVal n hn, ← hVal _ (mem_power_iff.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hn)))]
    exact hTerms n hn

theorem IsOuterMeasureOn.measurable_of_injective_image {ν ρ Y X e A : V}
    (_hρ : IsOuterMeasureOn ρ X) (he : e ∈ Y ^ X) (hInj : Injective e)
    (hVal : ∀ C ⊆ X, ρ ‘ C = ν ‘ (e “ C)) (hA : A ⊆ X)
    (hImage : IsOuterMeasureMeasurable ν Y (e “ A)) :
    IsOuterMeasureMeasurable ρ X A := by
  refine ⟨hA, fun E hE ↦ ?_⟩
  rw [hVal E hE, hVal (E ∩ A) (fun x hx ↦ hE x (mem_inter_iff.mp hx).1),
    hVal (E \ A) (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1),
    image_inter_eq_of_injective hInj, image_sdiff_eq_of_injective hInj]
  exact hImage.2 _ (image_subset_of_mem_function he)

theorem image_filterPreimage_eq_of_range_eq {e X Y A : V}
    (he : e ∈ Y ^ X) (hOnto : range e = Y) (hA : A ⊆ Y) :
    (e “ (filterPreimage e X A)) = A := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    have hxA := (mem_sep_iff.mp hx).2
    rwa [value_eq_of_kpair_mem he hxy] at hxA
  · intro hy
    have hyRange : y ∈ range e := hOnto.symm ▸ hA y hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp hyRange
    exact mem_image_iff.mpr ⟨x, mem_sep_iff.mpr
      ⟨(mem_of_mem_functions he hxy).1, (value_eq_of_kpair_mem he hxy).symm ▸ hy⟩, hxy⟩

theorem IsOuterMeasureOn.measurable_bijective_image {ν ρ X Y e A : V}
    (_hρ : IsOuterMeasureOn ρ X) (he : Bijective e X Y)
    (hVal : ∀ C ⊆ X, ρ ‘ C = ν ‘ (e “ C))
    (hA : IsOuterMeasureMeasurable ρ X A) :
    IsOuterMeasureMeasurable ν Y (e “ A) := by
  refine ⟨image_subset_of_mem_function he.1, fun E hE ↦ ?_⟩
  have hPre : filterPreimage e X E ⊆ X := fun _ hx ↦ (mem_sep_iff.mp hx).1
  have hImage := image_filterPreimage_eq_of_range_eq he.1 he.2.2 hE
  have hSplit := hA.2 (filterPreimage e X E) hPre
  rwa [hVal _ hPre, hVal _ (fun x hx ↦ hPre x (mem_inter_iff.mp hx).1),
    hVal _ (fun x hx ↦ hPre x (mem_sdiff_iff.mp hx).1),
    image_inter_eq_of_injective he.2.1, image_sdiff_eq_of_injective he.2.1, hImage] at hSplit

theorem IsOuterMeasureOn.exists_measurableEnvelope_of_bijective_image
    {ν ρ X Y e A : V} (hρ : IsOuterMeasureOn ρ X) (he : Bijective e X Y)
    (hVal : ∀ C ⊆ X, ρ ‘ C = ν ‘ (e “ C))
    (hEnvelope : ∀ C ⊆ Y, ∃ U, C ⊆ U ∧ IsOuterMeasureMeasurable ν Y U ∧
      ∀ D, IsOuterMeasureMeasurable ν Y D → D ⊆ U \ C → ν ‘ D = realZero)
    (hA : A ⊆ X) :
    ∃ U, A ⊆ U ∧ IsOuterMeasureMeasurable ρ X U ∧
      ∀ D, IsOuterMeasureMeasurable ρ X D → D ⊆ U \ A → ρ ‘ D = realZero := by
  obtain ⟨U, hAU, hUMeas, hGap⟩ := hEnvelope (e “ A) (image_subset_of_mem_function he.1)
  let W := filterPreimage e X U
  have hWX : W ⊆ X := fun _ hx ↦ (mem_sep_iff.mp hx).1
  have hImage : (e “ W) = U := image_filterPreimage_eq_of_range_eq he.1 he.2.2 hUMeas.1
  have hWMeas : IsOuterMeasureMeasurable ρ X W :=
    hρ.measurable_of_injective_image he.1 he.2.1 hVal hWX (hImage.symm ▸ hUMeas)
  refine ⟨W, fun x hx ↦ ?_, hWMeas, fun D hD hDP ↦ ?_⟩
  · obtain ⟨y, _, hxy⟩ := exists_of_mem_function he.1 x (hA x hx)
    exact mem_sep_iff.mpr ⟨hA x hx,
      (value_eq_of_kpair_mem he.1 hxy).symm ▸ hAU y (mem_image_iff.mpr ⟨x, hx, hxy⟩)⟩
  · rw [hVal D hD.1]
    apply hGap (e “ D) (hρ.measurable_bijective_image he hVal hD)
    have hImageSub : (e “ D) ⊆ (e “ (W \ A)) := image_mono hDP
    rwa [image_sdiff_eq_of_injective he.2.1, hImage] at hImageSub

/-! ### Partial unions, disjoint countable additivity, and finite σ-algebra -/

/-- The finite initial union of a sequence of subsets of `X`. -/
noncomputable def subsetSequencePartialUnion (X f n : V) : V :=
  sep X (fun x ↦ ∃ i ∈ n, x ∈ f ‘ i) (by zdef)

@[simp] theorem mem_subsetSequencePartialUnion {X f n x : V} :
    x ∈ subsetSequencePartialUnion X f n ↔ x ∈ X ∧ ∃ i ∈ n, x ∈ f ‘ i := mem_sep_iff

instance subsetSequencePartialUnion.definable :
    ℒₛₑₜ-function₃[V] subsetSequencePartialUnion := by
  have h : ℒₛₑₜ-relation₄[V] (fun U X f n ↦ ∀ x,
      x ∈ U ↔ x ∈ X ∧ ∃ i ∈ n, x ∈ f ‘ i) := by zdef
  apply h.of_iff
  intro v
  change v 0 = subsetSequencePartialUnion (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_subsetSequencePartialUnion]

@[simp] theorem subsetSequencePartialUnion_zero (X f : V) :
    subsetSequencePartialUnion X f 0 = ∅ := by
  ext x; simp [mem_subsetSequencePartialUnion, zero_def]

theorem subsetSequencePartialUnion_succ {X f n : V} (hfn : f ‘ n ⊆ X) :
    subsetSequencePartialUnion X f (succ n) = subsetSequencePartialUnion X f n ∪ f ‘ n := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxX, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hx
    rcases mem_succ_iff.mp hi with rfl | hi
    · exact mem_union_iff.mpr (Or.inr hxi)
    · exact mem_union_iff.mpr (Or.inl (mem_subsetSequencePartialUnion.mpr ⟨hxX, i, hi, hxi⟩))
  · intro hx
    rcases mem_union_iff.mp hx with hx | hx
    · obtain ⟨hxX, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hx
      exact mem_subsetSequencePartialUnion.mpr ⟨hxX, i, mem_succ_iff.mpr (Or.inr hi), hxi⟩
    · exact mem_subsetSequencePartialUnion.mpr ⟨hfn x hx, n, mem_succ_self n, hx⟩

theorem IsFiniteOuterMeasureOn.partialUnion_measurable {μ X f : V}
    (hμ : IsFiniteOuterMeasureOn μ X)
    (hM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (f ‘ n)) :
    ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (subsetSequencePartialUnion X f n) := by
  apply naturalNumber_induction (fun n ↦
    IsCaratheodoryMeasurable μ X (subsetSequencePartialUnion X f n)) (by zdef)
  · simpa only [subsetSequencePartialUnion_zero] using hμ.empty_measurable
  · intro n hn ih
    rw [subsetSequencePartialUnion_succ (hM n hn).1]
    exact ih.union hμ (hM n hn)

theorem IsFiniteOuterMeasureOn.partialUnion_split_bound {μ X f E : V}
    (hμ : IsFiniteOuterMeasureOn μ X)
    (hM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (f ‘ n))
    (hf : f ∈ (℘ X) ^ (ω : V)) (hE : E ⊆ X) {n : V} (hn : n ∈ (ω : V)) :
    realLE (realAdd (μ ‘ (E ∩ subsetSequencePartialUnion X f n))
      (μ ‘ (E \ ⋃ˢ (range f)))) (μ ‘ E) := by
  have hU := hμ.partialUnion_measurable hM n hn
  have hSmall : E \ ⋃ˢ (range f) ⊆ E \ subsetSequencePartialUnion X f n := fun x hx ↦ by
    obtain ⟨hxE, hxNot⟩ := mem_sdiff_iff.mp hx
    refine mem_sdiff_iff.mpr ⟨hxE, fun hxU ↦ ?_⟩
    obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hxU
    exact hxNot (mem_sUnion_iff.mpr ⟨f ‘ i,
      value_mem_range hf (IsOrdinal.ω.transitive n hn i hi), hxi⟩)
  have hBound := hμ.2.2.1 (E \ ⋃ˢ (range f))
    (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1)
    (E \ subsetSequencePartialUnion X f n)
    (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1) hSmall
  rw [hU.2 E hE]
  exact realLE_add_left (hμ.value_real (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)) hBound

theorem IsFiniteOuterMeasureOn.partialSum_eq_partialUnion {μ X f a p : V}
    (hμ : IsFiniteOuterMeasureOn μ X)
    (hM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (f ‘ n))
    (hD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hp : IsRealPartialSumSequence a p)
    (ha : ∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) :
    ∀ n ∈ (ω : V), p ‘ n = μ ‘ (subsetSequencePartialUnion X f n) := by
  apply naturalNumber_induction (fun n ↦
    p ‘ n = μ ‘ (subsetSequencePartialUnion X f n)) (by zdef)
  · rw [subsetSequencePartialUnion_zero]; exact hp.2.2.1.trans hμ.2.1.symm
  · intro n hn ih
    have hDis : subsetSequencePartialUnion X f n ∩ f ‘ n = ∅ := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ (not_mem_empty hx).elim⟩
      obtain ⟨hxU, hxn⟩ := mem_inter_iff.mp hx
      obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hxU
      have hiω := IsOrdinal.ω.transitive n hn i hi
      have hine : i ≠ n := fun he ↦ mem_irrefl n (he ▸ hi)
      have hz := mem_inter_iff.mpr ⟨hxi, hxn⟩
      rw [hD i hiω n hn hine] at hz
      exact (not_mem_empty hz).elim
    rw [hp.2.2.2 n hn, ih, ha n hn, subsetSequencePartialUnion_succ (hM n hn).1]
    exact ((hμ.partialUnion_measurable hM n hn).add_disjoint (hM n hn).1 hDis).symm

theorem IsFiniteOuterMeasureOn.sum_disjoint_measurable {μ X f : V}
    (hμ : IsFiniteOuterMeasureOn μ X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (f ‘ n))
    (hD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    ∃ a ∈ (reals : V) ^ (ω : V),
      (∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) ∧
      HasNonnegativeRealSum a (μ ‘ (⋃ˢ (range f))) := by
  have haDef : ℒₛₑₜ-function₁[V] (fun n ↦ μ ‘ (f ‘ n)) := by zdef
  have haMap : ∀ n ∈ (ω : V), μ ‘ (f ‘ n) ∈ (reals : V) :=
    fun n hn ↦ hμ.value_real (hM n hn).1
  let a := graphOfDefinable (ω : V) reals (fun n ↦ μ ‘ (f ‘ n)) haDef
  have ha : a ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function haDef haMap
  have hVal : ∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n) :=
    fun _ hn ↦ value_graphOfDefinable haDef haMap hn
  obtain ⟨p, hp⟩ := exists_realPartialSumSequence ha
  have hPartial := hμ.partialSum_eq_partialUnion hM hD hp hVal
  let W := ⋃ˢ (range f)
  have hWX : W ⊆ X := fun x hx ↦ by
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC
  have hUpper : IsUpperBound (range p) (μ ‘ W) := ⟨hμ.value_real hWX, fun v hv ↦ by
    obtain ⟨n, hnv⟩ := mem_range_iff.mp hv
    have hn := (mem_of_mem_functions hp.2.1 hnv).1
    rw [← value_eq_of_kpair_mem hp.2.1 hnv, hPartial n hn]
    exact hμ.2.2.1 _ (hμ.partialUnion_measurable hM n hn).1 W hWX fun x hx ↦ by
      obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hx
      exact mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf (IsOrdinal.ω.transitive n hn i hi), hxi⟩⟩
  have hNonneg : ∀ n ∈ (ω : V), realLE realZero (a ‘ n) := fun n hn ↦ by
    rw [hVal n hn]; exact hμ.nonneg (hM n hn).1
  obtain ⟨s, hs⟩ := exists_nonnegativeRealSum_of_bounded hp hNonneg ⟨μ ‘ W, hUpper⟩
  have hsLE : realLE s (μ ‘ W) := by
    obtain ⟨q, hq, hqs⟩ := hs.2
    rw [← hp.unique hq] at hqs
    exact hqs.2 _ hUpper
  have hWS : realLE (μ ‘ W) s := hμ.2.2.2.2 f hf a s ha hVal hs
  exact ⟨a, ha, hVal, (realLE_antisymm hsLE hWS) ▸ hs⟩

theorem IsFiniteOuterMeasureOn.partialUnion_mass_supremum {μ X f : V}
    (hμ : IsFiniteOuterMeasureOn μ X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (f ‘ n))
    (hD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    ∃ p ∈ (reals : V) ^ (ω : V),
      (∀ n ∈ (ω : V), p ‘ n = μ ‘ (subsetSequencePartialUnion X f n)) ∧
      IsLeastUpperBound (range p) (μ ‘ (⋃ˢ (range f))) := by
  obtain ⟨_, _, hVal, hSum⟩ := hμ.sum_disjoint_measurable hf hM hD
  obtain ⟨p, hp, hSup⟩ := hSum.2
  exact ⟨p, hp.2.1, hμ.partialSum_eq_partialUnion hM hD hp hVal, hSup⟩

theorem IsFiniteOuterMeasureOn.disjointUnion_measurable {μ X f : V}
    (hμ : IsFiniteOuterMeasureOn μ X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (f ‘ n))
    (hD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    IsCaratheodoryMeasurable μ X (⋃ˢ (range f)) := by
  classical
  let W := ⋃ˢ (range f)
  have hWX : W ⊆ X := fun x hx ↦ by
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC
  apply hμ.measurable_of_split_le hWX
  intro E hE
  let I := μ ‘ (E ∩ W)
  let R := μ ‘ (E \ W)
  have hIR : I ∈ (reals : V) := hμ.value_real (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
  have hRR : R ∈ (reals : V) := hμ.value_real (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1)
  have hER := hμ.value_real hE
  have hWR := hμ.value_real hWX
  obtain ⟨p, hp, hVal, hSup⟩ := hμ.partialUnion_mass_supremum hf hM hD
  have hBound : ∀ n ∈ (ω : V),
      realLE (realAdd (realAdd I R) (p ‘ n)) (realAdd (μ ‘ E) (μ ‘ W)) := fun n hn ↦ by
    let U := subsetSequencePartialUnion X f n
    have hUX : U ⊆ X := fun _ hx ↦ (mem_subsetSequencePartialUnion.mp hx).1
    have hUW : U ⊆ W := fun x hx ↦ by
      obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hx
      exact mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf (IsOrdinal.ω.transitive n hn i hi), hxi⟩
    let J := μ ‘ (E ∩ U)
    let Q := μ ‘ (W \ U)
    have hJR : J ∈ (reals : V) := hμ.value_real (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
    have hQR : Q ∈ (reals : V) := hμ.value_real (fun x hx ↦ hWX x (mem_sdiff_iff.mp hx).1)
    have hUR := hμ.value_real hUX
    have hCover : E ∩ W ⊆ (E ∩ U) ∪ (W \ U) := fun x hx ↦ by
      obtain ⟨hxE, hxW⟩ := mem_inter_iff.mp hx
      by_cases hxU : x ∈ U
      · exact mem_union_iff.mpr (Or.inl (mem_inter_iff.mpr ⟨hxE, hxU⟩))
      · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hxW, hxU⟩))
    have hCX : (E ∩ U) ∪ (W \ U) ⊆ X := fun x hx ↦
      (mem_union_iff.mp hx).elim (fun h ↦ hE x (mem_inter_iff.mp h).1)
        (fun h ↦ hWX x (mem_sdiff_iff.mp h).1)
    have hIJ : realLE I (realAdd J Q) := realLE_trans
      (hμ.2.2.1 _ (fun x hx ↦ hE x (mem_inter_iff.mp hx).1) _ hCX hCover)
      (hμ.2.2.2.1 _ (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
        _ (fun x hx ↦ hWX x (mem_sdiff_iff.mp hx).1))
    have hSplit : realLE (realAdd J R) (μ ‘ E) := hμ.partialUnion_split_bound hM hf hE hn
    have hKR : realLE (realAdd I R) (realAdd (μ ‘ E) Q) := by
      have hh := realLE_add_right hIJ hRR
      rw [realAdd_assoc hJR hQR hRR, realAdd_comm hQR hRR, ← realAdd_assoc hJR hRR hQR] at hh
      exact realLE_trans hh (realLE_add_right hSplit hQR)
    have hUn : μ ‘ W = realAdd (μ ‘ U) Q := by
      have hh := (hμ.partialUnion_measurable hM n hn).2 W hWX
      change μ ‘ W = realAdd (μ ‘ (W ∩ U)) Q at hh
      have he : W ∩ U = U := by
        ext x; exact ⟨fun hx ↦ (mem_inter_iff.mp hx).2, fun hx ↦ mem_inter_iff.mpr ⟨hUW x hx, hx⟩⟩
      rwa [he] at hh
    rw [hVal n hn]
    have hh := realLE_add_right hKR hUR
    rwa [realAdd_assoc hER hQR hUR, realAdd_comm hQR hUR, ← hUn] at hh
  have hh := hSup.add_le_of_forall (realAdd_mem_reals hIR hRR) (realAdd_mem_reals hER hWR)
    fun v hv ↦ by
      obtain ⟨n, hnv⟩ := mem_range_iff.mp hv
      have hn := (mem_of_mem_functions hp hnv).1
      rw [← value_eq_of_kpair_mem hp hnv,
        realAdd_comm (range_subset_of_mem_function hp _ (value_mem_range hp hn))
          (realAdd_mem_reals hIR hRR)]
      exact hBound n hn
  rw [realAdd_comm hWR (realAdd_mem_reals hIR hRR)] at hh
  exact realLE_of_add_right_le (realAdd_mem_reals hIR hRR) hER hWR hh

theorem IsFiniteOuterMeasureOn.sequenceUnion_measurable {μ X f : V}
    (hμ : IsFiniteOuterMeasureOn μ X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (f ‘ n)) :
    IsCaratheodoryMeasurable μ X (⋃ˢ (range f)) := by
  let D : V → V := fun n ↦ (f ‘ n) \ subsetSequencePartialUnion X f n
  have hDDef : ℒₛₑₜ-function₁[V] D := by unfold D; zdef
  have hDX : ∀ n ∈ (ω : V), D n ⊆ X := fun n hn x hx ↦ (hM n hn).1 x (mem_sdiff_iff.mp hx).1
  let g := graphOfDefinable (ω : V) (℘ X) D hDDef
  have hg : g ∈ (℘ X) ^ (ω : V) :=
    graphOfDefinable_mem_function hDDef fun n hn ↦ mem_power_iff.mpr (hDX n hn)
  have hVal : ∀ n ∈ (ω : V), g ‘ n = D n :=
    fun _ hn ↦ value_graphOfDefinable hDDef (fun n hn ↦ mem_power_iff.mpr (hDX n hn)) hn
  have hGM : ∀ n ∈ (ω : V), IsCaratheodoryMeasurable μ X (g ‘ n) := fun n hn ↦ by
    rw [hVal n hn]
    exact mem_caratheodoryMeasurableSets.mp (hμ.measurableSets_isAlgebra.diff_mem
      (mem_caratheodoryMeasurableSets.mpr (hM n hn))
      (mem_caratheodoryMeasurableSets.mpr (hμ.partialUnion_measurable hM n hn)))
  have hGD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅ := fun i hi j hj hij ↦ by
    have hLess : ∀ u ∈ (ω : V), ∀ v ∈ (ω : V), u ∈ v → D u ∩ D v = ∅ := fun u hu _ _ huv ↦ by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ (not_mem_empty hx).elim⟩
      obtain ⟨hxu, hxv⟩ := mem_inter_iff.mp hx
      exact ((mem_sdiff_iff.mp hxv).2 (mem_subsetSequencePartialUnion.mpr
        ⟨(hM u hu).1 x (mem_sdiff_iff.mp hxu).1, u, huv, (mem_sdiff_iff.mp hxu).1⟩)).elim
    rw [hVal i hi, hVal j hj]
    have : IsOrdinal i := IsOrdinal.nat hi
    have : IsOrdinal j := IsOrdinal.nat hj
    rcases IsOrdinal.mem_trichotomy i j with h | h | h
    · exact hLess i hi j hj h
    · exact (hij h).elim
    · rw [inter_comm]; exact hLess j hj i hi h
  have hFinite : ∀ n ∈ (ω : V),
      subsetSequencePartialUnion X f n = subsetSequencePartialUnion X g n := by
    apply naturalNumber_induction (fun n ↦
      subsetSequencePartialUnion X f n = subsetSequencePartialUnion X g n) (by zdef)
    · simp only [subsetSequencePartialUnion_zero]
    · intro n hn ih
      rw [subsetSequencePartialUnion_succ (hM n hn).1,
        subsetSequencePartialUnion_succ (hGM n hn).1, hVal n hn, ← ih]
      ext x; simp only [D, mem_union_iff, mem_sdiff_iff]; tauto
  have hUnion : ⋃ˢ (range f) = ⋃ˢ (range g) := by
    ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
      have hn := (mem_of_mem_functions hf hnA).1
      have hxn : x ∈ f ‘ n := (value_eq_of_kpair_mem hf hnA).symm ▸ hxA
      have hxU := mem_subsetSequencePartialUnion.mpr ⟨(hM n hn).1 x hxn, n, mem_succ_self n, hxn⟩
      rw [hFinite _ (ω_succ_closed hn)] at hxU
      obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hxU
      exact mem_sUnion_iff.mpr ⟨g ‘ i,
        value_mem_range hg (IsOrdinal.ω.transitive _ (ω_succ_closed hn) _ hi), hxi⟩
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
      have hn := (mem_of_mem_functions hg hnA).1
      have hxn : x ∈ g ‘ n := (value_eq_of_kpair_mem hg hnA).symm ▸ hxA
      rw [hVal n hn] at hxn
      exact mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, (mem_sdiff_iff.mp hxn).1⟩
  rw [hUnion]
  exact hμ.disjointUnion_measurable hg hGM hGD

theorem IsFiniteOuterMeasureOn.measurableSets_isSigmaAlgebra {μ X : V}
    (hμ : IsFiniteOuterMeasureOn μ X) :
    IsSigmaAlgebraOfSubsetsOn (caratheodoryMeasurableSets μ X) X := by
  classical
  refine ⟨hμ.measurableSets_isAlgebra, fun H hH hCount ↦ ?_⟩
  obtain ⟨e, he, hei⟩ := hCount
  let F : V → V := fun n ↦ ⋃ˢ sep H (fun A ↦ e ‘ A = n) (by zdef)
  have hFDef : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun z n ↦ ∀ x, x ∈ z ↔ ∃ A ∈ H, e ‘ A = n ∧ x ∈ A) := by zdef
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    simp only [F, mem_ext_iff, mem_sUnion_iff, mem_sep_iff]
    constructor
    · intro h x; rw [h]; exact ⟨fun ⟨A, ⟨hA, hn⟩, hx⟩ ↦ ⟨A, hA, hn, hx⟩,
        fun ⟨A, hA, hn, hx⟩ ↦ ⟨A, ⟨hA, hn⟩, hx⟩⟩
    · intro h x
      exact ⟨fun hx ↦ by obtain ⟨A, hA, hn, hxA⟩ := (h x).mp hx; exact ⟨A, ⟨hA, hn⟩, hxA⟩,
        fun ⟨A, ⟨hA, hn⟩, hx⟩ ↦ (h x).mpr ⟨A, hA, hn, hx⟩⟩
  have hFX : ∀ n, F n ⊆ X := fun _ x hx ↦ by
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (mem_caratheodoryMeasurableSets.mp (hH A (mem_sep_iff.mp hA).1)).1 x hxA
  have hFM : ∀ n, IsCaratheodoryMeasurable μ X (F n) := fun n ↦ by
    by_cases hExists : ∃ A ∈ H, e ‘ A = n
    · obtain ⟨A, hA, hAn⟩ := hExists
      have hEq : F n = A := by
        ext x
        constructor
        · intro hx
          obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
          obtain ⟨hCH, hCn⟩ := mem_sep_iff.mp hC
          exact (function_injective_value he hei hCH hA (hCn.trans hAn.symm)) ▸ hxC
        · intro hx; exact mem_sUnion_iff.mpr ⟨A, mem_sep_iff.mpr ⟨hA, hAn⟩, hx⟩
      rw [hEq]; exact mem_caratheodoryMeasurableSets.mp (hH A hA)
    · have hEq : F n = ∅ := by
        ext x
        exact ⟨fun hx ↦ by
          obtain ⟨A, hA, _⟩ := mem_sUnion_iff.mp hx
          exact (hExists ⟨A, (mem_sep_iff.mp hA).1, (mem_sep_iff.mp hA).2⟩).elim,
          fun hx ↦ (not_mem_empty hx).elim⟩
      rw [hEq]; exact hμ.empty_measurable
  let f := graphOfDefinable (ω : V) (℘ X) F hFDef
  have hf : f ∈ (℘ X) ^ (ω : V) :=
    graphOfDefinable_mem_function hFDef fun n _ ↦ mem_power_iff.mpr (hFX n)
  have hVal : ∀ n ∈ (ω : V), f ‘ n = F n :=
    fun _ hn ↦ value_graphOfDefinable hFDef (fun n _ ↦ mem_power_iff.mpr (hFX n)) hn
  have hUnion : ⋃ˢ (range f) = ⋃ˢ H := by
    ext x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
      have hn := (mem_of_mem_functions hf hnC).1
      rw [← value_eq_of_kpair_mem hf hnC, hVal n hn] at hxC
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxC
      exact mem_sUnion_iff.mpr ⟨A, (mem_sep_iff.mp hA).1, hxA⟩
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      have hn := range_subset_of_mem_function he _ (value_mem_range he hA)
      refine mem_sUnion_iff.mpr ⟨f ‘ (e ‘ A), value_mem_range hf hn, ?_⟩
      rw [hVal _ hn]
      exact mem_sUnion_iff.mpr ⟨A, mem_sep_iff.mpr ⟨hA, rfl⟩, hxA⟩
  apply mem_caratheodoryMeasurableSets.mpr
  rw [← hUnion]
  exact hμ.sequenceUnion_measurable hf (fun n hn ↦ by rw [hVal n hn]; exact hFM n)

theorem IsFiniteOuterMeasureOn.exists_inducedMeasure {μ X : V}
    (hμ : IsFiniteOuterMeasureOn μ X) :
    ∃ ν, IsMeasureOn ν (caratheodoryMeasurableSets μ X) X ∧
      ∀ A ∈ caratheodoryMeasurableSets μ X, ν ‘ A = μ ‘ A := by
  let B := caratheodoryMeasurableSets μ X
  have hB := hμ.measurableSets_isSigmaAlgebra
  have hνDef : ℒₛₑₜ-function₁[V] (fun A ↦ μ ‘ A) := by zdef
  have hνMap : ∀ A ∈ B, μ ‘ A ∈ (reals : V) :=
    fun A hA ↦ hμ.value_real (hB.1.subset_space A hA)
  let ν := graphOfDefinable B reals (fun A ↦ μ ‘ A) hνDef
  have hν : ν ∈ (reals : V) ^ B := graphOfDefinable_mem_function hνDef hνMap
  have hVal : ∀ A ∈ B, ν ‘ A = μ ‘ A := fun _ hA ↦ value_graphOfDefinable hνDef hνMap hA
  refine ⟨ν, ⟨hB, hν, (hVal ∅ hB.1.empty_mem).trans hμ.2.1, fun A hA C hC hAC ↦ by
    rw [hVal A hA, hVal C hC]
    exact hμ.2.2.1 A (hB.1.subset_space A hA) C (hB.1.subset_space C hC) hAC,
    fun f hf hDisjoint ↦ ?_⟩, hVal⟩
  have hBP : B ⊆ ℘ X := fun A hA ↦ mem_power_iff.mpr (hB.1.subset_space A hA)
  have hfP := mem_function_of_mem_function_of_subset hf hBP
  obtain ⟨a, ha, hA, hSum⟩ := hμ.sum_disjoint_measurable hfP
    (fun n hn ↦ mem_caratheodoryMeasurableSets.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hn))) hDisjoint
  have hUnion : ⋃ˢ (range f) ∈ B := hB.2 (range f)
    (range_subset_of_mem_function hf)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hf (CardLE.refl _))
  exact ⟨a, ha, fun n hn ↦ by
    rw [hVal _ (range_subset_of_mem_function hf _ (value_mem_range hf hn))]; exact hA n hn,
    by rwa [hVal _ hUnion]⟩

/-! ### Localization, continuity from below, and extended Carathéodory σ-algebra -/

theorem IsOuterMeasureOn.exists_localization {μ X E : V}
    (hμ : IsOuterMeasureOn μ X) (hE : E ⊆ X) :
    ∃ ν, IsOuterMeasureOn ν X ∧ (∀ A ⊆ X, ν ‘ A = μ ‘ (E ∩ A)) ∧
      ∀ A, IsOuterMeasureMeasurable μ X A → IsOuterMeasureMeasurable ν X A := by
  have hνDef : ℒₛₑₜ-function₁[V] (fun A ↦ μ ‘ (E ∩ A)) := by zdef
  have hνMap : ∀ A ∈ ℘ X, μ ‘ (E ∩ A) ∈ (extendedNonnegativeReals : V) :=
    fun _ _ ↦ hμ.value_mem (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
  let ν := graphOfDefinable (℘ X) extendedNonnegativeReals (fun A ↦ μ ‘ (E ∩ A)) hνDef
  have hν : ν ∈ (extendedNonnegativeReals : V) ^ (℘ X) :=
    graphOfDefinable_mem_function hνDef hνMap
  have hVal : ∀ A ⊆ X, ν ‘ A = μ ‘ (E ∩ A) := fun _ hA ↦
    value_graphOfDefinable hνDef hνMap (mem_power_iff.mpr hA)
  have hOuter : IsOuterMeasureOn ν X := by
    refine ⟨hν, by rw [hVal ∅ (empty_subset X), inter_empty]; exact hμ.2.1, ?_, ?_, ?_⟩
    · intro A hA C hC hAC
      rw [hVal A hA, hVal C hC]
      exact hμ.2.2.1 _ (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
        _ (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
        fun x hx ↦ mem_inter_iff.mpr ⟨(mem_inter_iff.mp hx).1, hAC x (mem_inter_iff.mp hx).2⟩
    · intro A hA C hC
      have hAC : A ∪ C ⊆ X := fun x hx ↦ (mem_union_iff.mp hx).elim (hA x) (hC x)
      rw [hVal _ hAC, hVal A hA, hVal C hC]
      have he : E ∩ (A ∪ C) = (E ∩ A) ∪ (E ∩ C) := by
        ext x; simp only [mem_inter_iff, mem_union_iff]; tauto
      rw [he]
      exact hμ.2.2.2.1 _ (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
        _ (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
    · intro f hf a s ha hA hSum
      have hgDef : ℒₛₑₜ-function₁[V] (fun n ↦ E ∩ (f ‘ n)) := by zdef
      have hgMap : ∀ n ∈ (ω : V), E ∩ (f ‘ n) ∈ ℘ X :=
        fun _ _ ↦ mem_power_iff.mpr (fun x hx ↦ hE x (mem_inter_iff.mp hx).1)
      let g := graphOfDefinable (ω : V) (℘ X) (fun n ↦ E ∩ (f ‘ n)) hgDef
      have hg : g ∈ (℘ X) ^ (ω : V) := graphOfDefinable_mem_function hgDef hgMap
      have hgVal : ∀ n ∈ (ω : V), g ‘ n = E ∩ (f ‘ n) :=
        fun _ hn ↦ value_graphOfDefinable hgDef hgMap hn
      have hUnion : ⋃ˢ (range g) = E ∩ ⋃ˢ (range f) := by
        ext x
        constructor
        · intro hx
          obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
          obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
          have hn := (mem_of_mem_functions hg hnC).1
          rw [← value_eq_of_kpair_mem hg hnC, hgVal n hn] at hxC
          obtain ⟨hxE, hxn⟩ := mem_inter_iff.mp hxC
          exact mem_inter_iff.mpr ⟨hxE, mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, hxn⟩⟩
        · intro hx
          obtain ⟨hxE, hxU⟩ := mem_inter_iff.mp hx
          obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxU
          obtain ⟨n, hnC⟩ := mem_range_iff.mp hC
          have hn := (mem_of_mem_functions hf hnC).1
          refine mem_sUnion_iff.mpr ⟨g ‘ n, value_mem_range hg hn, ?_⟩
          rw [hgVal n hn]
          exact mem_inter_iff.mpr ⟨hxE, (value_eq_of_kpair_mem hf hnC).symm ▸ hxC⟩
      have hTerms : ∀ n ∈ (ω : V), a ‘ n = μ ‘ (g ‘ n) := fun n hn ↦ by
        rw [hA n hn, hgVal n hn, hVal _
          (mem_power_iff.mp (range_subset_of_mem_function hf _ (value_mem_range hf hn)))]
      have hh := hμ.2.2.2.2 g hg a s ha hTerms hSum
      rw [hUnion] at hh
      rw [hVal _ fun x hx ↦ by
        obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
        exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC]
      exact hh
  refine ⟨ν, hOuter, hVal, fun A hA ↦ ⟨hA.1, fun D hD ↦ ?_⟩⟩
  have hED : E ∩ D ⊆ X := fun x hx ↦ hE x (mem_inter_iff.mp hx).1
  rw [hVal D hD, hVal (D ∩ A) (fun x hx ↦ hD x (mem_inter_iff.mp hx).1),
    hVal (D \ A) (fun x hx ↦ hD x (mem_sdiff_iff.mp hx).1)]
  have hFirst : E ∩ (D ∩ A) = (E ∩ D) ∩ A := by ext x; simp only [mem_inter_iff]; tauto
  have hSecond : E ∩ (D \ A) = (E ∩ D) \ A := by
    ext x; simp only [mem_inter_iff, mem_sdiff_iff]; tauto
  rw [hFirst, hSecond]
  exact hA.2 (E ∩ D) hED

theorem IsOuterMeasureOn.value_real_of_subset_finite {μ X E A : V}
    (hμ : IsOuterMeasureOn μ X) (hE : E ⊆ X) (hA : A ⊆ E)
    (hFinite : μ ‘ E ∈ (reals : V)) : μ ‘ A ∈ (reals : V) :=
  (hμ.2.2.1 A (subset_trans hA hE) E hE hA).finite_of_right_real hFinite

theorem IsOuterMeasureOn.partialUnion_measurable {μ X f : V}
    (hμ : IsOuterMeasureOn μ X)
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable μ X (f ‘ n)) :
    ∀ n ∈ (ω : V), IsOuterMeasureMeasurable μ X (subsetSequencePartialUnion X f n) := by
  apply naturalNumber_induction (fun n ↦
    IsOuterMeasureMeasurable μ X (subsetSequencePartialUnion X f n)) (by zdef)
  · simpa only [subsetSequencePartialUnion_zero] using hμ.empty_measurable
  · intro n hn ih
    rw [subsetSequencePartialUnion_succ (hM n hn).1]
    exact ih.union hμ (hM n hn)

theorem IsOuterMeasureOn.partialSum_eq_partialUnion {μ X f a p : V}
    (hμ : IsOuterMeasureOn μ X)
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable μ X (f ‘ n))
    (hD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅)
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (ha : ∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) :
    ∀ n ∈ (ω : V), p ‘ n = μ ‘ (subsetSequencePartialUnion X f n) := by
  apply naturalNumber_induction (fun n ↦
    p ‘ n = μ ‘ (subsetSequencePartialUnion X f n)) (by zdef)
  · rw [subsetSequencePartialUnion_zero]; exact hp.2.2.1.trans hμ.2.1.symm
  · intro n hn ih
    have hDis : subsetSequencePartialUnion X f n ∩ f ‘ n = ∅ := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ (not_mem_empty hx).elim⟩
      obtain ⟨hxU, hxn⟩ := mem_inter_iff.mp hx
      obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hxU
      have hiω := IsOrdinal.ω.transitive n hn i hi
      have hine : i ≠ n := fun he ↦ mem_irrefl n (he ▸ hi)
      have hz := mem_inter_iff.mpr ⟨hxi, hxn⟩
      rw [hD i hiω n hn hine] at hz
      exact (not_mem_empty hz).elim
    rw [hp.2.2.2 n hn, ih, ha n hn, subsetSequencePartialUnion_succ (hM n hn).1]
    exact ((hμ.partialUnion_measurable hM n hn).add_disjoint (hM n hn).1 hDis).symm

theorem IsOuterMeasureOn.sum_disjoint_measurable {μ X f : V}
    (hμ : IsOuterMeasureOn μ X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable μ X (f ‘ n))
    (hD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) :
    ∃ a ∈ (extendedNonnegativeReals : V) ^ (ω : V),
      (∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) ∧
      HasExtendedNonnegativeSum a (μ ‘ (⋃ˢ (range f))) := by
  have haDef : ℒₛₑₜ-function₁[V] (fun n ↦ μ ‘ (f ‘ n)) := by zdef
  have haMap : ∀ n ∈ (ω : V), μ ‘ (f ‘ n) ∈ (extendedNonnegativeReals : V) :=
    fun n hn ↦ hμ.value_mem (hM n hn).1
  let a := graphOfDefinable (ω : V) extendedNonnegativeReals (fun n ↦ μ ‘ (f ‘ n)) haDef
  have ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function haDef haMap
  have hVal : ∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n) :=
    fun _ hn ↦ value_graphOfDefinable haDef haMap hn
  obtain ⟨s, p, hp, hSup⟩ := exists_extendedNonnegativeSum ha
  let W := ⋃ˢ (range f)
  have hWX : W ⊆ X := fun x hx ↦ by
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) x hxC
  have hUpper : IsExtendedNonnegativeUpperBound (range p) (μ ‘ W) :=
    ⟨hμ.value_mem hWX, fun v hv ↦ by
    obtain ⟨n, hnv⟩ := mem_range_iff.mp hv
    have hn := (mem_of_mem_functions hp.2.1 hnv).1
    rw [← value_eq_of_kpair_mem hp.2.1 hnv, hμ.partialSum_eq_partialUnion hM hD hp hVal n hn]
    exact hμ.2.2.1 _ (hμ.partialUnion_measurable hM n hn).1 W hWX fun x hx ↦ by
      obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hx
      exact mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf (IsOrdinal.ω.transitive n hn i hi), hxi⟩⟩
  have he : s = μ ‘ W := extendedNonnegativeRealLE_antisymm (hSup.2 _ hUpper)
    (hμ.2.2.2.2 f hf a s ha hVal ⟨p, hp, hSup⟩)
  exact ⟨a, ha, hVal, he ▸ (show HasExtendedNonnegativeSum a s from ⟨p, hp, hSup⟩)⟩

theorem IsOuterMeasureOn.partialUnion_le_partialSum {ν X f a p : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hVal : ∀ n ∈ (ω : V), a ‘ n = ν ‘ (f ‘ n)) :
    ∀ n ∈ (ω : V), extendedNonnegativeRealLE (ν ‘ (subsetSequencePartialUnion X f n)) (p ‘ n) := by
  apply naturalNumber_induction (fun n ↦ extendedNonnegativeRealLE
    (ν ‘ (subsetSequencePartialUnion X f n)) (p ‘ n)) (by zdef)
  · rw [subsetSequencePartialUnion_zero, hν.2.1, hp.2.2.1]
    exact extendedNonnegativeRealLE_refl zero_mem_extendedNonnegativeReals
  · intro n hn ih
    have hfn : f ‘ n ⊆ X := mem_power_iff.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hn))
    have hU : subsetSequencePartialUnion X f n ⊆ X :=
      fun _ hx ↦ (mem_subsetSequencePartialUnion.mp hx).1
    rw [subsetSequencePartialUnion_succ hfn, hp.2.2.2 n hn, hVal n hn]
    exact extendedNonnegativeRealLE_trans (hν.2.2.2.1 _ hU _ hfn)
      (extendedNonnegativeRealLE_add_right ih (hν.value_mem hfn))

theorem IsOuterMeasureOn.finite_cover_le_partialSum {ν X f a p E n : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hVal : ∀ i ∈ (ω : V), a ‘ i = ν ‘ (f ‘ i)) (hn : n ∈ (ω : V))
    (hCover : E ⊆ subsetSequencePartialUnion X f n) :
    extendedNonnegativeRealLE (ν ‘ E) (p ‘ n) := by
  have hU : subsetSequencePartialUnion X f n ⊆ X :=
    fun _ hx ↦ (mem_subsetSequencePartialUnion.mp hx).1
  exact extendedNonnegativeRealLE_trans (hν.2.2.1 E (subset_trans hCover hU) _ hU hCover)
    (hν.partialUnion_le_partialSum hf hp hVal n hn)

theorem IsOuterMeasureOn.exists_disjoint_measurable_refinement_sequence {ν X f : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable ν X (f ‘ n)) :
    ∃ g ∈ (℘ X) ^ (ω : V),
      (∀ n ∈ (ω : V), IsOuterMeasureMeasurable ν X (g ‘ n)) ∧
      (∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅) ∧
      (∀ n ∈ (ω : V), subsetSequencePartialUnion X f n = subsetSequencePartialUnion X g n) ∧
      ⋃ˢ (range f) = ⋃ˢ (range g) := by
  let D : V → V := fun n ↦ (f ‘ n) \ subsetSequencePartialUnion X f n
  have hDDef : ℒₛₑₜ-function₁[V] D := by unfold D; zdef
  have hDX : ∀ n ∈ (ω : V), D n ⊆ X := fun n hn x hx ↦ (hM n hn).1 x (mem_sdiff_iff.mp hx).1
  let g := graphOfDefinable (ω : V) (℘ X) D hDDef
  have hg : g ∈ (℘ X) ^ (ω : V) :=
    graphOfDefinable_mem_function hDDef fun n hn ↦ mem_power_iff.mpr (hDX n hn)
  have hVal : ∀ n ∈ (ω : V), g ‘ n = D n :=
    fun _ hn ↦ value_graphOfDefinable hDDef (fun n hn ↦ mem_power_iff.mpr (hDX n hn)) hn
  have hGM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable ν X (g ‘ n) := fun n hn ↦ by
    rw [hVal n hn]
    exact mem_outerMeasureMeasurableSets.mp (hν.measurableSets_isAlgebra.diff_mem
      (mem_outerMeasureMeasurableSets.mpr (hM n hn))
      (mem_outerMeasureMeasurableSets.mpr (hν.partialUnion_measurable hM n hn)))
  have hLess : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ∈ j → D i ∩ D j = ∅ := fun i hi _ _ hij ↦ by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ (not_mem_empty hx).elim⟩
    obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
    exact ((mem_sdiff_iff.mp hxj).2 (mem_subsetSequencePartialUnion.mpr
      ⟨(hM i hi).1 x (mem_sdiff_iff.mp hxi).1, i, hij, (mem_sdiff_iff.mp hxi).1⟩)).elim
  have hGD : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (g ‘ i) ∩ (g ‘ j) = ∅ := fun i hi j hj hij ↦ by
    rw [hVal i hi, hVal j hj]
    have : IsOrdinal i := IsOrdinal.nat hi
    have : IsOrdinal j := IsOrdinal.nat hj
    rcases IsOrdinal.mem_trichotomy i j with h | h | h
    · exact hLess i hi j hj h
    · exact (hij h).elim
    · rw [inter_comm]; exact hLess j hj i hi h
  have hPrefix : ∀ n ∈ (ω : V),
      subsetSequencePartialUnion X f n = subsetSequencePartialUnion X g n := by
    apply naturalNumber_induction (fun n ↦
      subsetSequencePartialUnion X f n = subsetSequencePartialUnion X g n) (by zdef)
    · simp only [subsetSequencePartialUnion_zero]
    · intro n hn ih
      rw [subsetSequencePartialUnion_succ (hM n hn).1,
        subsetSequencePartialUnion_succ (hGM n hn).1, hVal n hn, ← ih]
      ext x; simp only [D, mem_union_iff, mem_sdiff_iff]; tauto
  refine ⟨g, hg, hGM, hGD, hPrefix, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
    have hn := (mem_of_mem_functions hf hnA).1
    have hxn : x ∈ f ‘ n := (value_eq_of_kpair_mem hf hnA).symm ▸ hxA
    have hxU := mem_subsetSequencePartialUnion.mpr ⟨(hM n hn).1 x hxn, n, mem_succ_self n, hxn⟩
    rw [hPrefix _ (ω_succ_closed hn)] at hxU
    obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hxU
    exact mem_sUnion_iff.mpr ⟨g ‘ i,
      value_mem_range hg (IsOrdinal.ω.transitive _ (ω_succ_closed hn) _ hi), hxi⟩
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
    have hn := (mem_of_mem_functions hg hnA).1
    have hxn : x ∈ g ‘ n := (value_eq_of_kpair_mem hg hnA).symm ▸ hxA
    rw [hVal n hn] at hxn
    exact mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, (mem_sdiff_iff.mp hxn).1⟩

theorem IsOuterMeasureOn.increasingUnion_le_of_upper_bound {ν X f u : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable ν X (f ‘ n))
    (hIncreasing : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → f ‘ n ⊆ f ‘ m)
    (hu : u ∈ (extendedNonnegativeReals : V))
    (hBound : ∀ n ∈ (ω : V), extendedNonnegativeRealLE (ν ‘ (f ‘ n)) u) :
    extendedNonnegativeRealLE (ν ‘ (⋃ˢ (range f))) u := by
  obtain ⟨g, hg, hGM, hGD, hPrefix, hUnion⟩ :=
    hν.exists_disjoint_measurable_refinement_sequence hf hM
  obtain ⟨_, _, hMass, p, hp, hSup⟩ := hν.sum_disjoint_measurable hg hGM hGD
  have hPartial := hν.partialSum_eq_partialUnion hGM hGD hp hMass
  have hTotal := hSup.2 u ⟨hu, fun v hv ↦ by
    obtain ⟨n, hnv⟩ := mem_range_iff.mp hv
    have hn := (mem_of_mem_functions hp.2.1 hnv).1
    rw [← value_eq_of_kpair_mem hp.2.1 hnv, hPartial n hn, ← hPrefix n hn]
    have hSub : subsetSequencePartialUnion X f n ⊆ f ‘ n := fun x hx ↦ by
      obtain ⟨_, i, hi, hxi⟩ := mem_subsetSequencePartialUnion.mp hx
      exact hIncreasing i (IsOrdinal.ω.transitive n hn i hi) n hn hi x hxi
    exact extendedNonnegativeRealLE_trans
      (hν.2.2.1 _ (hν.partialUnion_measurable hM n hn).1 _ (hM n hn).1 hSub) (hBound n hn)⟩
  rwa [← hUnion] at hTotal

theorem IsOuterMeasureOn.increasingUnion_isSupremum {ν X f c : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable ν X (f ‘ n))
    (hIncreasing : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → f ‘ n ⊆ f ‘ m)
    (hc : c ∈ (extendedNonnegativeReals : V) ^ (ω : V))
    (hMass : ∀ n ∈ (ω : V), c ‘ n = ν ‘ (f ‘ n)) :
    IsExtendedNonnegativeSupremum (range c) (ν ‘ (⋃ˢ (range f))) := by
  have hUnionX : ⋃ˢ (range f) ⊆ X := fun x hx ↦ by
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact mem_power_iff.mp (range_subset_of_mem_function hf A hA) x hxA
  refine ⟨⟨hν.value_mem hUnionX, fun v hv ↦ ?_⟩, fun u hu ↦
    hν.increasingUnion_le_of_upper_bound hf hM hIncreasing hu.1 fun n hn ↦ by
      rw [← hMass n hn]; exact hu.2 _ (value_mem_range hc hn)⟩
  obtain ⟨n, hnv⟩ := mem_range_iff.mp hv
  have hn := (mem_of_mem_functions hc hnv).1
  rw [← value_eq_of_kpair_mem hc hnv, hMass n hn]
  exact hν.2.2.1 _ (hM n hn).1 _ hUnionX
    (fun _ hx ↦ mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn, hx⟩)

theorem IsOuterMeasureOn.increasingUnion_mass_supremum {ν X f : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable ν X (f ‘ n))
    (hIncreasing : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → f ‘ n ⊆ f ‘ m) :
    ∃ c ∈ (extendedNonnegativeReals : V) ^ (ω : V),
      (∀ n ∈ (ω : V), c ‘ n = ν ‘ (f ‘ n)) ∧
      IsExtendedNonnegativeSupremum (range c) (ν ‘ (⋃ˢ (range f))) := by
  have hcDef : ℒₛₑₜ-function₁[V] (fun n ↦ ν ‘ (f ‘ n)) := by zdef
  have hcMap : ∀ n ∈ (ω : V), ν ‘ (f ‘ n) ∈ (extendedNonnegativeReals : V) :=
    fun n hn ↦ hν.value_mem (hM n hn).1
  let c := graphOfDefinable (ω : V) extendedNonnegativeReals (fun n ↦ ν ‘ (f ‘ n)) hcDef
  have hc : c ∈ (extendedNonnegativeReals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function hcDef hcMap
  have hMass : ∀ n ∈ (ω : V), c ‘ n = ν ‘ (f ‘ n) :=
    fun _ hn ↦ value_graphOfDefinable hcDef hcMap hn
  exact ⟨c, hc, hMass, hν.increasingUnion_isSupremum hf hM hIncreasing hc hMass⟩

theorem IsOuterMeasureOn.increasingUnion_mass_eq_supremum {ν X f c : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hM : ∀ n ∈ (ω : V), IsOuterMeasureMeasurable ν X (f ‘ n))
    (hIncreasing : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ∈ m → f ‘ n ⊆ f ‘ m)
    (hc : c ∈ (extendedNonnegativeReals : V) ^ (ω : V))
    (hMass : ∀ n ∈ (ω : V), c ‘ n = ν ‘ (f ‘ n)) :
    ν ‘ (⋃ˢ (range f)) = extendedNonnegativeSupremum (range c) :=
  (hν.increasingUnion_isSupremum hf hM hIncreasing hc hMass).unique
    (extendedNonnegativeSupremum_spec (range_subset_of_mem_function hc))

theorem IsOuterMeasureOn.split_mass_eq_of_one_side {ν X A D : V}
    (hν : IsOuterMeasureOn ν X) (hD : D ⊆ X) (hSide : D ⊆ A ∨ ∀ x ∈ D, x ∉ A) :
    extendedNonnegativeRealAdd (ν ‘ (D ∩ A)) (ν ‘ (D \ A)) = ν ‘ D := by
  rcases hSide with hIn | hOut
  · have hI : D ∩ A = D := by
      ext x; simp only [mem_inter_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hIn x h⟩⟩
    have hE : D \ A = ∅ := by
      ext x; exact ⟨fun h ↦ ((mem_sdiff_iff.mp h).2 (hIn x (mem_sdiff_iff.mp h).1)).elim,
        fun h ↦ (not_mem_empty h).elim⟩
    rw [hI, hE, hν.2.1, extendedNonnegativeRealAdd_zero_right (hν.value_mem hD)]
  · have hI : D ∩ A = ∅ := by
      ext x; exact ⟨fun h ↦ (hOut x (mem_inter_iff.mp h).1 (mem_inter_iff.mp h).2).elim,
        fun h ↦ (not_mem_empty h).elim⟩
    have hE : D \ A = D := by
      ext x; simp only [mem_sdiff_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hOut x h⟩⟩
    rw [hI, hE, hν.2.1,
      extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals (hν.value_mem hD),
      extendedNonnegativeRealAdd_zero_right (hν.value_mem hD)]

theorem IsOuterMeasureOn.partialUnion_split_le_partialSum {ν X A f a p : V}
    (hν : IsOuterMeasureOn ν X) (hf : f ∈ (℘ X) ^ (ω : V))
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hLocal : ∀ n ∈ (ω : V), extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ ((f ‘ n) ∩ A)) (ν ‘ ((f ‘ n) \ A))) (a ‘ n)) :
    ∀ n ∈ (ω : V), extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd
        (ν ‘ ((subsetSequencePartialUnion X f n) ∩ A))
        (ν ‘ ((subsetSequencePartialUnion X f n) \ A))) (p ‘ n) := by
  have hSubset (n : V) : subsetSequencePartialUnion X f n ⊆ X :=
    fun _ hx ↦ (mem_subsetSequencePartialUnion.mp hx).1
  have hInter {D : V} (hD : D ⊆ X) : D ∩ A ⊆ X := fun x hx ↦ hD x (mem_inter_iff.mp hx).1
  have hDiff {D : V} (hD : D ⊆ X) : D \ A ⊆ X := fun x hx ↦ hD x (mem_sdiff_iff.mp hx).1
  apply naturalNumber_induction (fun n ↦ extendedNonnegativeRealLE
    (extendedNonnegativeRealAdd
      (ν ‘ ((subsetSequencePartialUnion X f n) ∩ A))
      (ν ‘ ((subsetSequencePartialUnion X f n) \ A))) (p ‘ n)) (by zdef)
  · simp only [subsetSequencePartialUnion_zero, empty_inter, empty_sdiff,
      hν.2.1, hp.2.2.1, extendedNonnegativeRealAdd_zero_right zero_mem_extendedNonnegativeReals]
    exact extendedNonnegativeRealLE_refl zero_mem_extendedNonnegativeReals
  · intro n hn ih
    have hfn : f ‘ n ⊆ X := mem_power_iff.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hn))
    let U := subsetSequencePartialUnion X f n
    have hI : (U ∪ f ‘ n) ∩ A = (U ∩ A) ∪ ((f ‘ n) ∩ A) := by
      ext x; simp only [mem_inter_iff, mem_union_iff]; tauto
    have hD : (U ∪ f ‘ n) \ A = (U \ A) ∪ ((f ‘ n) \ A) := by
      ext x; simp only [mem_sdiff_iff, mem_union_iff]; tauto
    have hL := hν.2.2.2.1 _ (hInter (hSubset n)) _ (hInter hfn)
    have hR := hν.2.2.2.1 _ (hDiff (hSubset n)) _ (hDiff hfn)
    rw [subsetSequencePartialUnion_succ hfn, hp.2.2.2 n hn]
    change extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (ν ‘ ((U ∪ f ‘ n) ∩ A)) (ν ‘ ((U ∪ f ‘ n) \ A)))
      (extendedNonnegativeRealAdd (p ‘ n) (a ‘ n))
    rw [hI, hD]
    have hStep := extendedNonnegativeRealLE_trans
      (extendedNonnegativeRealLE_add_right hL hR.1)
      (extendedNonnegativeRealLE_add_left hL.2.1 hR)
    rw [extendedNonnegativeRealAdd_shuffle
      (hν.value_mem (hInter (hSubset n))) (hν.value_mem (hInter hfn))
      (hν.value_mem (hDiff (hSubset n))) (hν.value_mem (hDiff hfn))] at hStep
    exact extendedNonnegativeRealLE_trans hStep
      (extendedNonnegativeRealLE_trans
        (extendedNonnegativeRealLE_add_right ih (hLocal n hn).1)
        (extendedNonnegativeRealLE_add_left ih.2.1 (hLocal n hn)))

theorem IsOuterMeasureOn.to_finite_of_total_real {μ X : V}
    (hμ : IsOuterMeasureOn μ X) (hFinite : μ ‘ X ∈ (reals : V)) : IsFiniteOuterMeasureOn μ X := by
  have hReal : ∀ A ⊆ X, μ ‘ A ∈ (reals : V) :=
    fun _ hA ↦ hμ.value_real_of_subset_finite (subset_refl X) hA hFinite
  have hFun : μ ∈ (reals : V) ^ (℘ X) := by
    apply mem_function.intro _ (exists_unique_of_mem_function hμ.1)
    intro z hz
    obtain ⟨A, hA, _, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hμ.1 z hz)
    exact kpair_mem_iff.mpr ⟨hA, (value_eq_of_kpair_mem hμ.1 hz) ▸ hReal A (mem_power_iff.mp hA)⟩
  refine ⟨hFun, hμ.2.1, fun A hA C hC hAC ↦ (hμ.2.2.1 A hA C hC hAC).to_realLE (hReal C hC),
    fun A hA C hC ↦ ?_, fun f hf a s ha hVal hSum ↦
      (hμ.2.2.2.2 f hf a s (mem_extendedSequence_of_nonnegative ha hSum.1)
        hVal hSum.to_extended).to_realLE hSum.mem_reals⟩
  have hh := hμ.2.2.2.1 A hA C hC
  rw [extendedNonnegativeRealAdd_eq_realAdd (hReal A hA) (hReal C hC)] at hh
  exact hh.to_realLE (realAdd_mem_reals (hReal A hA) (hReal C hC))

theorem IsOuterMeasureOn.measurable_iff_finite_of_total_real {μ X A : V}
    (hμ : IsOuterMeasureOn μ X) (hFinite : μ ‘ X ∈ (reals : V)) :
    IsOuterMeasureMeasurable μ X A ↔ IsCaratheodoryMeasurable μ X A := by
  have hReal : ∀ D ⊆ X, μ ‘ D ∈ (reals : V) :=
    fun _ hD ↦ hμ.value_real_of_subset_finite (subset_refl X) hD hFinite
  have hEq : ∀ E ⊆ X,
      extendedNonnegativeRealAdd (μ ‘ (E ∩ A)) (μ ‘ (E \ A)) =
        realAdd (μ ‘ (E ∩ A)) (μ ‘ (E \ A)) := fun E hE ↦
    extendedNonnegativeRealAdd_eq_realAdd
      (hReal _ (fun x hx ↦ hE x (mem_inter_iff.mp hx).1))
      (hReal _ (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1))
  exact ⟨fun h ↦ ⟨h.1, fun E hE ↦ (h.2 E hE).trans (hEq E hE)⟩,
    fun h ↦ ⟨h.1, fun E hE ↦ (h.2 E hE).trans (hEq E hE).symm⟩⟩

theorem IsOuterMeasureOn.measurable_of_finite_localizations {μ X A : V}
    (hμ : IsOuterMeasureOn μ X) (hA : A ⊆ X)
    (hLocal : ∀ E ⊆ X, μ ‘ E ∈ (reals : V) → ∀ ν,
      IsOuterMeasureOn ν X → (∀ D ⊆ X, ν ‘ D = μ ‘ (E ∩ D)) →
      (∀ D, IsOuterMeasureMeasurable μ X D → IsOuterMeasureMeasurable ν X D) →
      IsCaratheodoryMeasurable ν X A) : IsOuterMeasureMeasurable μ X A := by
  apply hμ.measurable_of_split_le hA
  intro E hE
  rcases mem_extendedNonnegativeReals.mp (hμ.value_mem hE) with hTop | hFinite
  · rw [hTop]
    exact extendedNonnegativeRealLE_infinity (extendedNonnegativeRealAdd_mem
      (hμ.value_mem (fun x hx ↦ hE x (mem_inter_iff.mp hx).1))
      (hμ.value_mem (fun x hx ↦ hE x (mem_sdiff_iff.mp hx).1)))
  · obtain ⟨ν, hν, hVal, hTransfer⟩ := hμ.exists_localization hE
    have hMeas := hLocal E hE hFinite.2.1 ν hν hVal hTransfer
    have hEX : E ∩ X = E := by
      ext x; exact ⟨fun hx ↦ (mem_inter_iff.mp hx).1, fun hx ↦ mem_inter_iff.mpr ⟨hx, hE x hx⟩⟩
    have hDiff : E ∩ (X \ A) = E \ A := by
      ext x; simp only [mem_inter_iff, mem_sdiff_iff]
      exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, hE x hx.1, hx.2⟩⟩
    have hh := hMeas.2 X (subset_refl X)
    rw [hVal X (subset_refl X), hEX, hVal (X ∩ A) (fun _ hx ↦ (mem_inter_iff.mp hx).1),
      hVal (X \ A) (fun _ hx ↦ (mem_sdiff_iff.mp hx).1), ← inter_assoc, hEX, hDiff] at hh
    rw [extendedNonnegativeRealAdd_eq_realAdd
      (hμ.value_real_of_subset_finite hE (fun _ hx ↦ (mem_inter_iff.mp hx).1) hFinite.2.1)
      (hμ.value_real_of_subset_finite hE (fun _ hx ↦ (mem_sdiff_iff.mp hx).1) hFinite.2.1), ← hh]
    exact extendedNonnegativeRealLE_refl (hμ.value_mem hE)

/-- Carathéodory's theorem: the measurable sets of any `[0, ∞]`-valued outer measure form
a `σ`-algebra. -/
theorem IsOuterMeasureOn.measurableSets_isSigmaAlgebra {μ X : V}
    (hμ : IsOuterMeasureOn μ X) :
    IsSigmaAlgebraOfSubsetsOn (outerMeasureMeasurableSets μ X) X := by
  refine ⟨hμ.measurableSets_isAlgebra, fun H hH hCount ↦ mem_outerMeasureMeasurableSets.mpr ?_⟩
  have hHX : ⋃ˢ H ⊆ X := fun x hx ↦ by
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (mem_outerMeasureMeasurableSets.mp (hH A hA)).1 x hxA
  apply hμ.measurable_of_finite_localizations hHX
  intro E hE hFinite ν hν hVal hTransfer
  have hEX : E ∩ X = E := by
    ext x; exact ⟨fun hx ↦ (mem_inter_iff.mp hx).1, fun hx ↦ mem_inter_iff.mpr ⟨hx, hE x hx⟩⟩
  have hνFinite : ν ‘ X ∈ (reals : V) := by rw [hVal X (subset_refl X), hEX]; exact hFinite
  have hB := (hν.to_finite_of_total_real hνFinite).measurableSets_isSigmaAlgebra
  exact mem_caratheodoryMeasurableSets.mp (hB.2 H (fun A hA ↦ mem_caratheodoryMeasurableSets.mpr
    ((hν.measurable_iff_finite_of_total_real hνFinite).mp
      (hTransfer A (mem_outerMeasureMeasurableSets.mp (hH A hA))))) hCount)

/-! ### Extended measures, null completion, and restriction -/

/-- Extended `[0, ∞]`-valued countably additive measures. -/
def IsExtendedMeasureOn (μ B X : V) : Prop :=
  IsSigmaAlgebraOfSubsetsOn B X ∧ μ ∈ (extendedNonnegativeReals : V) ^ B ∧
  μ ‘ (∅ : V) = realZero ∧
  (∀ A ∈ B, ∀ C ∈ B, A ⊆ C → extendedNonnegativeRealLE (μ ‘ A) (μ ‘ C)) ∧
  ∀ f, f ∈ B ^ (ω : V) →
    (∀ i ∈ (ω : V), ∀ j ∈ (ω : V), i ≠ j → (f ‘ i) ∩ (f ‘ j) = ∅) →
    ∃ a, a ∈ (extendedNonnegativeReals : V) ^ (ω : V) ∧
      (∀ n ∈ (ω : V), a ‘ n = μ ‘ (f ‘ n)) ∧
      HasExtendedNonnegativeSum a (μ ‘ (⋃ˢ (range f)))

instance IsExtendedMeasureOn.definable : ℒₛₑₜ-relation₃[V] IsExtendedMeasureOn := by
  unfold IsExtendedMeasureOn realZero; zdef

def IsExtendedFinitelyAdditiveOn (μ B : V) : Prop :=
  μ ‘ (∅ : V) = realZero ∧ ∀ A ∈ B, ∀ C ∈ B, A ∩ C = ∅ →
    μ ‘ (A ∪ C) = extendedNonnegativeRealAdd (μ ‘ A) (μ ‘ C)

instance IsExtendedFinitelyAdditiveOn.definable :
    ℒₛₑₜ-relation[V] IsExtendedFinitelyAdditiveOn := by
  unfold IsExtendedFinitelyAdditiveOn realZero; zdef

def IsSigmaFiniteOn (μ B X : V) : Prop :=
  ∃ f, f ∈ B ^ (ω : V) ∧ X = ⋃ˢ (range f) ∧ ∀ n ∈ (ω : V), μ ‘ (f ‘ n) ∈ (reals : V)

instance IsSigmaFiniteOn.definable : ℒₛₑₜ-relation₃[V] IsSigmaFiniteOn := by
  unfold IsSigmaFiniteOn; zdef

/-- Carathéodory's induced extended measure on the measurable `σ`-algebra. -/
theorem IsOuterMeasureOn.exists_inducedExtendedMeasure {μ X : V}
    (hμ : IsOuterMeasureOn μ X) :
    ∃ ν, IsExtendedMeasureOn ν (outerMeasureMeasurableSets μ X) X ∧
      IsExtendedFinitelyAdditiveOn ν (outerMeasureMeasurableSets μ X) ∧
      ∀ A ∈ outerMeasureMeasurableSets μ X, ν ‘ A = μ ‘ A := by
  let B := outerMeasureMeasurableSets μ X
  have hB := hμ.measurableSets_isSigmaAlgebra
  have hνDef : ℒₛₑₜ-function₁[V] (fun A ↦ μ ‘ A) := by zdef
  have hνMap : ∀ A ∈ B, μ ‘ A ∈ (extendedNonnegativeReals : V) :=
    fun A hA ↦ hμ.value_mem (hB.1.subset_space A hA)
  let ν := graphOfDefinable B extendedNonnegativeReals (fun A ↦ μ ‘ A) hνDef
  have hν : ν ∈ (extendedNonnegativeReals : V) ^ B := graphOfDefinable_mem_function hνDef hνMap
  have hVal : ∀ A ∈ B, ν ‘ A = μ ‘ A := fun _ hA ↦ value_graphOfDefinable hνDef hνMap hA
  have hz : ν ‘ (∅ : V) = realZero := (hVal ∅ hB.1.empty_mem).trans hμ.2.1
  refine ⟨ν, ⟨hB, hν, hz, fun A hA C hC hAC ↦ by
    rw [hVal A hA, hVal C hC]
    exact hμ.2.2.1 A (hB.1.subset_space A hA) C (hB.1.subset_space C hC) hAC,
    fun f hf hDisjoint ↦ ?_⟩, ⟨hz, fun A hA C hC hDisjoint ↦ by
      rw [hVal _ (hB.1.union_mem A hA C hC), hVal A hA, hVal C hC]
      exact (mem_outerMeasureMeasurableSets.mp hA).add_disjoint
        (hB.1.subset_space C hC) hDisjoint⟩, hVal⟩
  have hBP : B ⊆ ℘ X := fun A hA ↦ mem_power_iff.mpr (hB.1.subset_space A hA)
  have hfP := mem_function_of_mem_function_of_subset hf hBP
  obtain ⟨a, ha, hA, hSum⟩ := hμ.sum_disjoint_measurable hfP
    (fun n hn ↦ mem_outerMeasureMeasurableSets.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hn))) hDisjoint
  have hUnion : ⋃ˢ (range f) ∈ B := hB.2 (range f) (range_subset_of_mem_function hf)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hf (CardLE.refl _))
  exact ⟨a, ha, fun n hn ↦ by
    rw [hVal _ (range_subset_of_mem_function hf _ (value_mem_range hf hn))]; exact hA n hn,
    by rwa [hVal _ hUnion]⟩

theorem IsOuterMeasureOn.value_zero_of_subset_null {ν X N A : V}
    (hν : IsOuterMeasureOn ν X) (hN : N ⊆ X) (hAN : A ⊆ N) (hNull : ν ‘ N = realZero) :
    ν ‘ A = realZero := by
  have hAX : A ⊆ X := subset_trans hAN hN
  have hLE := hν.2.2.1 A hAX N hN hAN
  rw [hNull] at hLE
  exact extendedNonnegativeRealLE_antisymm hLE (zero_extendedNonnegativeRealLE (hν.value_mem hAX))

theorem IsOuterMeasureOn.measurable_of_value_zero {ν X A : V}
    (hν : IsOuterMeasureOn ν X) (hA : A ⊆ X) (hNull : ν ‘ A = realZero) :
    IsOuterMeasureMeasurable ν X A := by
  apply hν.measurable_of_split_le hA
  intro E hE
  have hInterNull : ν ‘ (E ∩ A) = realZero :=
    hν.value_zero_of_subset_null hA (fun _ hx ↦ (mem_inter_iff.mp hx).2) hNull
  have hDiffE : E \ A ⊆ E := fun _ hx ↦ (mem_sdiff_iff.mp hx).1
  have hDiffX : E \ A ⊆ X := subset_trans hDiffE hE
  rw [hInterNull, extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals
    (hν.value_mem hDiffX), extendedNonnegativeRealAdd_zero_right (hν.value_mem hDiffX)]
  exact hν.2.2.1 _ hDiffX E hE hDiffE

theorem IsOuterMeasureOn.measurable_of_subset_null {ν X N A : V}
    (hν : IsOuterMeasureOn ν X) (hN : N ⊆ X) (hAN : A ⊆ N) (hNull : ν ‘ N = realZero) :
    IsOuterMeasureMeasurable ν X A :=
  hν.measurable_of_value_zero (subset_trans hAN hN) (hν.value_zero_of_subset_null hN hAN hNull)

theorem IsOuterMeasureOn.measurable_of_null_sandwich {ν X L U A : V}
    (hν : IsOuterMeasureOn ν X) (hL : IsOuterMeasureMeasurable ν X L)
    (hU : U ⊆ X) (hLA : L ⊆ A) (hAU : A ⊆ U) (hNull : ν ‘ (U \ L) = realZero) :
    IsOuterMeasureMeasurable ν X A := by
  classical
  have hGapX : U \ L ⊆ X := fun x hx ↦ hU x (mem_sdiff_iff.mp hx).1
  have hDiffGap : A \ L ⊆ U \ L := fun x hx ↦
    mem_sdiff_iff.mpr ⟨hAU x (mem_sdiff_iff.mp hx).1, (mem_sdiff_iff.mp hx).2⟩
  have hDiff := hν.measurable_of_subset_null hGapX hDiffGap hNull
  have he : L ∪ (A \ L) = A := by
    ext x; simp only [mem_union_iff, mem_sdiff_iff]
    exact ⟨fun hx ↦ hx.elim (hLA x) And.left,
      fun hx ↦ if hxL : x ∈ L then Or.inl hxL else Or.inr ⟨hx, hxL⟩⟩
  simpa only [he] using hL.union hν hDiff

theorem IsOuterMeasureOn.measurable_iff_sigma_null_sandwich {ν X S A : V}
    (hν : IsOuterMeasureOn ν X) (hS : IsSigmaAlgebraOfSubsetsOn S X)
    (hInside : S ⊆ outerMeasureMeasurableSets ν X)
    (hSandwich : ∀ D, IsOuterMeasureMeasurable ν X D →
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ D ∧ D ⊆ U ∧ ν ‘ (U \ L) = realZero) :
    IsOuterMeasureMeasurable ν X A ↔
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero :=
  ⟨hSandwich A, fun ⟨L, hL, U, hU, hLA, hAU, hNull⟩ ↦
    hν.measurable_of_null_sandwich (mem_outerMeasureMeasurableSets.mp (hInside L hL))
      (hS.1.subset_space U hU) hLA hAU hNull⟩

/-- Completion described by lower and upper source-`σ`-algebra sets with outer-null gap. -/
noncomputable def sigmaNullCompletion (ν S X : V) : V :=
  sep (℘ X) (fun A ↦ ∃ L ∈ S, ∃ U ∈ S, L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero)
    (by unfold realZero; zdef)

@[simp] theorem mem_sigmaNullCompletion {ν S X A : V} :
    A ∈ sigmaNullCompletion ν S X ↔ A ⊆ X ∧
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero := by
  simp only [sigmaNullCompletion, mem_sep_iff, mem_power_iff]

instance sigmaNullCompletion.definable : ℒₛₑₜ-function₃[V] sigmaNullCompletion := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H ν S X ↦ ∀ A,
      A ∈ H ↔ A ⊆ X ∧ ∃ L ∈ S, ∃ U ∈ S, L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero) := by
    unfold realZero; zdef
  apply hd.of_iff
  intro v
  change v 0 = sigmaNullCompletion (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_sigmaNullCompletion]

theorem IsOuterMeasureOn.sigmaNullCompletion_eq_measurableSets {ν X S : V}
    (hν : IsOuterMeasureOn ν X) (hS : IsSigmaAlgebraOfSubsetsOn S X)
    (hInside : S ⊆ outerMeasureMeasurableSets ν X)
    (hSandwich : ∀ A, IsOuterMeasureMeasurable ν X A →
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero) :
    sigmaNullCompletion ν S X = outerMeasureMeasurableSets ν X := by
  ext A
  simp only [mem_sigmaNullCompletion, mem_outerMeasureMeasurableSets]
  exact ⟨fun h ↦ (hν.measurable_iff_sigma_null_sandwich hS hInside hSandwich).mpr h.2,
    fun h ↦ ⟨h.1, (hν.measurable_iff_sigma_null_sandwich hS hInside hSandwich).mp h⟩⟩

theorem IsOuterMeasureOn.sigmaNullCompletion_isSigmaAlgebra {ν X S : V}
    (hν : IsOuterMeasureOn ν X) (hS : IsSigmaAlgebraOfSubsetsOn S X)
    (hInside : S ⊆ outerMeasureMeasurableSets ν X)
    (hSandwich : ∀ A, IsOuterMeasureMeasurable ν X A →
      ∃ L ∈ S, ∃ U ∈ S, L ⊆ A ∧ A ⊆ U ∧ ν ‘ (U \ L) = realZero) :
    IsSigmaAlgebraOfSubsetsOn (sigmaNullCompletion ν S X) X := by
  rw [hν.sigmaNullCompletion_eq_measurableSets hS hInside hSandwich]
  exact hν.measurableSets_isSigmaAlgebra

theorem IsExtendedMeasureOn.of_agreement_on_subalgebra {μ ν B C X : V}
    (hμ : IsExtendedMeasureOn μ B X) (hC : IsSigmaAlgebraOfSubsetsOn C X)
    (hCB : C ⊆ B) (hν : ν ∈ (extendedNonnegativeReals : V) ^ C)
    (hVal : ∀ A ∈ C, ν ‘ A = μ ‘ A) : IsExtendedMeasureOn ν C X := by
  refine ⟨hC, hν, (hVal _ hC.1.empty_mem).trans hμ.2.2.1, fun A hA D hD hAD ↦ by
    rw [hVal A hA, hVal D hD]
    exact hμ.2.2.2.1 A (hCB A hA) D (hCB D hD) hAD, fun f hf hDis ↦ ?_⟩
  obtain ⟨a, ha, hMass, hSum⟩ := hμ.2.2.2.2 f
    (mem_function_of_mem_function_of_subset hf hCB) hDis
  have hUnion : ⋃ˢ (range f) ∈ C := hC.2 _ (range_subset_of_mem_function hf)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hf (CardLE.refl _))
  exact ⟨a, ha, fun n hn ↦ by
    rw [hVal _ (range_subset_of_mem_function hf _ (value_mem_range hf hn))]; exact hMass n hn,
    by rwa [hVal _ hUnion]⟩

theorem IsExtendedMeasureOn.exists_restriction {μ B C X : V}
    (hμ : IsExtendedMeasureOn μ B X) (hC : IsSigmaAlgebraOfSubsetsOn C X) (hCB : C ⊆ B) :
    ∃ ν, IsExtendedMeasureOn ν C X ∧ ∀ A ∈ C, ν ‘ A = μ ‘ A := by
  have hνDef : ℒₛₑₜ-function₁[V] (fun A ↦ μ ‘ A) := by zdef
  have hνMap : ∀ A ∈ C, μ ‘ A ∈ (extendedNonnegativeReals : V) := fun A hA ↦
    range_subset_of_mem_function hμ.2.1 _ (value_mem_range hμ.2.1 (hCB A hA))
  let ν := graphOfDefinable C extendedNonnegativeReals (fun A ↦ μ ‘ A) hνDef
  have hν : ν ∈ (extendedNonnegativeReals : V) ^ C := graphOfDefinable_mem_function hνDef hνMap
  have hVal : ∀ A ∈ C, ν ‘ A = μ ‘ A := fun _ hA ↦ value_graphOfDefinable hνDef hνMap hA
  exact ⟨ν, hμ.of_agreement_on_subalgebra hC hCB hν hVal, hVal⟩

theorem IsSigmaFiniteOn.mono_of_agreement {μ ν B C X : V}
    (hSigma : IsSigmaFiniteOn μ B X) (hBC : B ⊆ C) (hVal : ∀ A ∈ B, ν ‘ A = μ ‘ A) :
    IsSigmaFiniteOn ν C X := by
  obtain ⟨f, hf, hUnion, hFinite⟩ := hSigma
  exact ⟨f, mem_function_of_mem_function_of_subset hf hBC, hUnion, fun n hn ↦ by
    rw [hVal _ (range_subset_of_mem_function hf _ (value_mem_range hf hn))]; exact hFinite n hn⟩

end FFL.FirstOrder.SetTheory
