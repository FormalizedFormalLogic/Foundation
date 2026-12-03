module

public import Foundation.FirstOrder.SetTheory.Filter.Basic

/-!
# Filter completeness, independent families, and uniform ultrafilters

This file develops completeness of filters and ideals, Hausdorff's theorem on independent families,
and the cardinality of uniform ultrafilters over internal `Z` / `ZF` / `ZFC`:
- `IsSigmaCompleteFilterOn`, `IsSigmaCompleteIdealOn`, `IsCardinalCompleteFilterOn`,
  `IsCardinalCompleteIdealOn`, and equivalence of `σ`-completeness with `ℵ₁`-completeness
  (`isSigmaCompleteFilterOn_iff_cardinalComplete_omega_one`),
- Uniform families (`IsUniformFamilyOn`), uniform ultrafilters (`IsUniformUltrafilterOn`), and
  independent families (`IsIndependentFamilyOn`),
- Finite-trace coding (`independentCarrier`, `independentGenerators`), bijective transport
  (`IsIndependentFamilyOn.pullback`), and Hausdorff's existence theorem
  (`exists_independentFamily_of_infinite_cardinal`),
- The co-small filter (`coSmallFilter`) and Pospíšil's theorem that every infinite cardinal `κ`
  carries `2 ^ (2 ^ κ)` uniform ultrafilters (`uniformUltrafilters_cardEQ_doublePower`,
  `uniformUltrafilters_cardEQ_two_pow_two_pow`).

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 7]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Completeness of filters and ideals -/

section CompletenessZ

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Closure under at most countable intersections relative to `X`. -/
def IsSigmaCompleteFilterOn (F X : V) : Prop :=
  IsFilterOn F X ∧ ∀ H : V, H ⊆ F → H ≤# (ω : V) → intersectionWithin X H ∈ F

/-- Closure under at most countable unions. -/
def IsSigmaCompleteIdealOn (I X : V) : Prop :=
  IsIdealOn I X ∧ ∀ H : V, H ⊆ I → H ≤# (ω : V) → ⋃ˢ H ∈ I

/-- Closure under intersections of strictly fewer than `κ` members. -/
def IsCardinalCompleteFilterOn (F X κ : V) : Prop :=
  IsFilterOn F X ∧ ∀ H : V, H ⊆ F → H <# κ → intersectionWithin X H ∈ F

/-- Closure under unions of strictly fewer than `κ` members. -/
def IsCardinalCompleteIdealOn (I X κ : V) : Prop :=
  IsIdealOn I X ∧ ∀ H : V, H ⊆ I → H <# κ → ⋃ˢ H ∈ I

instance IsSigmaCompleteFilterOn.definable : ℒₛₑₜ-relation[V] IsSigmaCompleteFilterOn := by
  unfold IsSigmaCompleteFilterOn; zdef

instance IsSigmaCompleteIdealOn.definable : ℒₛₑₜ-relation[V] IsSigmaCompleteIdealOn := by
  unfold IsSigmaCompleteIdealOn; zdef

instance IsCardinalCompleteFilterOn.definable : ℒₛₑₜ-relation₃[V] IsCardinalCompleteFilterOn := by
  unfold IsCardinalCompleteFilterOn; zdef

instance IsCardinalCompleteIdealOn.definable : ℒₛₑₜ-relation₃[V] IsCardinalCompleteIdealOn := by
  unfold IsCardinalCompleteIdealOn; zdef

theorem IsSigmaCompleteFilterOn.isFilter {F X : V} (h : IsSigmaCompleteFilterOn F X) :
    IsFilterOn F X := h.1

theorem IsSigmaCompleteIdealOn.isIdeal {I X : V} (h : IsSigmaCompleteIdealOn I X) :
    IsIdealOn I X := h.1

theorem IsCardinalCompleteFilterOn.isFilter {F X κ : V} (h : IsCardinalCompleteFilterOn F X κ) :
    IsFilterOn F X := h.1

theorem IsCardinalCompleteIdealOn.isIdeal {I X κ : V} (h : IsCardinalCompleteIdealOn I X κ) :
    IsIdealOn I X := h.1

theorem IsCardinalCompleteFilterOn.mono {F X κ ξ : V}
    (h : IsCardinalCompleteFilterOn F X κ) (hle : ξ ≤# κ) :
    IsCardinalCompleteFilterOn F X ξ :=
  ⟨h.1, fun H hH hSmall ↦ h.2 H hH ⟨hSmall.1.trans hle, fun hBack ↦ hSmall.2 (hle.trans hBack)⟩⟩

theorem IsCardinalCompleteIdealOn.mono {I X κ ξ : V}
    (h : IsCardinalCompleteIdealOn I X κ) (hle : ξ ≤# κ) :
    IsCardinalCompleteIdealOn I X ξ :=
  ⟨h.1, fun H hH hSmall ↦ h.2 H hH ⟨hSmall.1.trans hle, fun hBack ↦ hSmall.2 (hle.trans hBack)⟩⟩

theorem principalFilter_intersectionWithin_mem {A X H : V}
    (hAX : A ⊆ X) (hH : H ⊆ principalFilter A X) :
    intersectionWithin X H ∈ principalFilter A X :=
  mem_principalFilter.mpr ⟨fun _ hx ↦ (mem_intersectionWithin.mp hx).1, fun x hx ↦
    mem_intersectionWithin.mpr ⟨hAX x hx, fun B hB ↦ (mem_principalFilter.mp (hH B hB)).2 x hx⟩⟩

theorem principalFilter_isSigmaComplete {A X : V} (hAX : A ⊆ X) (hA : IsNonempty A) :
    IsSigmaCompleteFilterOn (principalFilter A X) X :=
  ⟨principalFilter_isFilter hAX hA, fun _ hH _ ↦ principalFilter_intersectionWithin_mem hAX hH⟩

theorem principalFilter_isCardinalComplete {A X : V} (hAX : A ⊆ X) (hA : IsNonempty A) (κ : V) :
    IsCardinalCompleteFilterOn (principalFilter A X) X κ :=
  ⟨principalFilter_isFilter hAX hA, fun _ hH _ ↦ principalFilter_intersectionWithin_mem hAX hH⟩

end CompletenessZ

section CompletenessZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem cardLT_hartogs_iff_cardLE_of_isCardinal {A κ : V} (hκ : IsCardinal κ) :
    A <# hartogs κ ↔ A ≤# κ := by
  constructor
  · intro hSmall
    obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal (hartogs_isOrdinal κ) hSmall.1
    obtain ⟨ν, hν, hνA⟩ := exists_isCardinal_cardEQ_of_wellOrderOn hR
    by_contra hNo
    have hSub := hartogs_least κ ν hν.1 fun h ↦ hNo (hνA.ge.trans h)
    exact hSmall.2 ((cardLE_of_subset hSub).trans hνA.le)
  · intro hle
    have hSub : κ ⊆ hartogs κ :=
      (hartogs_isOrdinal κ).transitive _ (self_mem_hartogs_of_isOrdinal hκ.1)
    exact ⟨hle.trans (cardLE_of_subset hSub), fun hBack ↦ hartogs_not_cardLE κ (hBack.trans hle)⟩

theorem isSigmaCompleteFilterOn_iff_cardinalComplete_omega_one {F X : V} :
    IsSigmaCompleteFilterOn F X ↔ IsCardinalCompleteFilterOn F X (hartogs (ω : V)) := by
  simp only [IsSigmaCompleteFilterOn, IsCardinalCompleteFilterOn,
    cardLT_hartogs_iff_cardLE_of_isCardinal isCardinal_ω]

theorem isSigmaCompleteIdealOn_iff_cardinalComplete_omega_one {I X : V} :
    IsSigmaCompleteIdealOn I X ↔ IsCardinalCompleteIdealOn I X (hartogs (ω : V)) := by
  simp only [IsSigmaCompleteIdealOn, IsCardinalCompleteIdealOn,
    cardLT_hartogs_iff_cardLE_of_isCardinal isCardinal_ω]

end CompletenessZF

/-! ### Uniform families and independent families -/

section IndependentZ

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- A family of subsets of `X` all having cardinality `X`. -/
def IsUniformFamilyOn (S X : V) : Prop := ∀ A ∈ S, A ⊆ X ∧ A ≋ X

/-- A uniform ultrafilter on `X`. -/
def IsUniformUltrafilterOn (U X : V) : Prop := IsUltrafilterOn U X ∧ IsUniformFamilyOn U X

instance IsUniformFamilyOn.definable : ℒₛₑₜ-relation[V] IsUniformFamilyOn := by
  unfold IsUniformFamilyOn; zdef

instance IsUniformUltrafilterOn.definable : ℒₛₑₜ-relation[V] IsUniformUltrafilterOn := by
  unfold IsUniformUltrafilterOn; zdef

/-- The Boolean cell cut out inside `X` by positive sets `P` and negative sets `N`. -/
noncomputable def independentCell (X P N : V) : V := intersectionWithin X P \ ⋃ˢ N

@[simp] lemma mem_independentCell {X P N x : V} :
    x ∈ independentCell X P N ↔ x ∈ X ∧ (∀ A ∈ P, x ∈ A) ∧ ∀ B ∈ N, x ∉ B := by
  simp only [independentCell, mem_sdiff_iff, mem_intersectionWithin, mem_sUnion_iff]
  grind

instance independentCell.definable : ℒₛₑₜ-function₃[V] independentCell := by
  unfold independentCell; zdef

/-- Full-size independence: every finite disjoint positive/negative Boolean combination has size
`X`. -/
def IsIndependentFamilyOn (S X : V) : Prop :=
  (∀ A ∈ S, A ⊆ X) ∧ ∀ P N : V, P ⊆ S → N ⊆ S → IsFinite P → IsFinite N →
    P ∩ N = ∅ → independentCell X P N ≋ X

instance IsIndependentFamilyOn.definable : ℒₛₑₜ-relation[V] IsIndependentFamilyOn := by
  unfold IsIndependentFamilyOn; zdef

/-- The set of all uniform ultrafilters on `X`. -/
noncomputable def uniformUltrafilters (X : V) : V :=
  {U ∈ ℘ (℘ X) ; IsUniformUltrafilterOn U X}

lemma mem_uniformUltrafilters {X U : V} :
    U ∈ uniformUltrafilters X ↔ IsUniformUltrafilterOn U X := by
  simp only [uniformUltrafilters, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun A hA ↦ mem_power_iff.mpr (h.1.1.subset_space A hA), h⟩⟩

theorem uniformUltrafilters_cardLE_doublePower (X : V) : uniformUltrafilters X ≤# ℘ (℘ X) :=
  cardLE_of_subset sep_subset

instance uniformUltrafilters.definable : ℒₛₑₜ-function₁[V] uniformUltrafilters := by
  have hd : ℒₛₑₜ-relation[V] (fun Y X ↦ ∀ U, U ∈ Y ↔ IsUniformUltrafilterOn U X) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = uniformUltrafilters (v 1) ↔ _
  simp only [mem_ext_iff, mem_uniformUltrafilters]

/-- The finite-trace carrier `{(s, h) | s ⊆ X finite, h ⊆ ℘ s}`. -/
noncomputable def independentCarrier (X : V) : V :=
  {p ∈ (℘ X) ×ˢ (℘ (℘ X)) ; IsFinite (kpair.π₁ p) ∧ kpair.π₂ p ⊆ ℘ (kpair.π₁ p)}

instance independentCarrier.definable : ℒₛₑₜ-function₁[V] independentCarrier := by
  have hd : ℒₛₑₜ-relation[V] (fun Y X ↦ ∀ p, p ∈ Y ↔
      p ∈ (℘ X) ×ˢ (℘ (℘ X)) ∧ IsFinite (kpair.π₁ p) ∧ kpair.π₂ p ⊆ ℘ (kpair.π₁ p)) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = independentCarrier (v 1) ↔ _
  simp only [mem_ext_iff, independentCarrier, mem_sep_iff]

@[simp] lemma kpair_mem_independentCarrier {X s h : V} :
    ⟨s, h⟩ₖ ∈ independentCarrier X ↔ s ⊆ X ∧ IsFinite s ∧ h ⊆ ℘ s := by
  simp only [independentCarrier, mem_sep_iff, kpair_mem_iff, mem_power_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hs, hfin, hh⟩ ↦
    ⟨⟨hs, fun a ha ↦ mem_power_iff.mpr (subset_trans (mem_power_iff.mp (hh a ha)) hs)⟩, hfin, hh⟩⟩

noncomputable def independentGenerator (X A : V) : V :=
  {p ∈ independentCarrier X ; kpair.π₁ p ∩ A ∈ kpair.π₂ p}

instance independentGenerator.definable : ℒₛₑₜ-function₂[V] independentGenerator := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Y X A ↦ ∀ p, p ∈ Y ↔
      p ∈ independentCarrier X ∧ kpair.π₁ p ∩ A ∈ kpair.π₂ p) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = independentGenerator (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, independentGenerator, mem_sep_iff]

@[simp] lemma kpair_mem_independentGenerator {X A s h : V} :
    ⟨s, h⟩ₖ ∈ independentGenerator X A ↔ s ⊆ X ∧ IsFinite s ∧ h ⊆ ℘ s ∧ s ∩ A ∈ h := by
  simp only [independentGenerator, mem_sep_iff, kpair_mem_independentCarrier,
    kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

lemma independentGenerator_subset (X A : V) : independentGenerator X A ⊆ independentCarrier X :=
  sep_subset

/-- All finite-trace generators as a family of subsets of `independentCarrier X`. -/
noncomputable def independentGenerators (X : V) : V :=
  {B ∈ ℘ (independentCarrier X) ; ∃ A ∈ ℘ X, B = independentGenerator X A}

@[simp] lemma mem_independentGenerators {X B : V} :
    B ∈ independentGenerators X ↔ ∃ A ∈ ℘ X, B = independentGenerator X A := by
  simp only [independentGenerators, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun ⟨A, hA, heq⟩ ↦ ⟨heq ▸ independentGenerator_subset X A, A, hA, heq⟩⟩

instance independentGenerators.definable : ℒₛₑₜ-function₁[V] independentGenerators := by
  have hd : ℒₛₑₜ-relation[V] (fun Y X ↦ ∀ B, B ∈ Y ↔
      ∃ A ∈ ℘ X, B = independentGenerator X A) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = independentGenerators (v 1) ↔ _
  simp only [mem_ext_iff, mem_independentGenerators]

/-- The positive traces `{s ∩ A | A ∈ P}` inside `℘ s`. -/
noncomputable def positiveTraces (s P : V) : V := {t ∈ ℘ s ; ∃ A ∈ P, t = s ∩ A}

instance positiveTraces.definable : ℒₛₑₜ-function₂[V] positiveTraces := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Y s P ↦ ∀ t, t ∈ Y ↔
      t ∈ ℘ s ∧ ∃ A ∈ P, t = s ∩ A) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = positiveTraces (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, positiveTraces, mem_sep_iff]

lemma mem_positiveTraces {s P t : V} : t ∈ positiveTraces s P ↔ ∃ A ∈ P, t = s ∩ A := by
  simp only [positiveTraces, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun ⟨A, hA, heq⟩ ↦ ⟨heq ▸ fun _ hx ↦ (mem_inter_iff.mp hx).1, A, hA, heq⟩⟩

theorem positiveTraces_realize_pattern {X s P N : V} (hs : s ⊆ X) (hFin : IsFinite s)
    (hSep : ∀ A ∈ P, ∀ B ∈ N, s ∩ A ≠ s ∩ B) :
    (∀ A ∈ P, ⟨s, positiveTraces s P⟩ₖ ∈ independentGenerator X A) ∧
    (∀ B ∈ N, ⟨s, positiveTraces s P⟩ₖ ∉ independentGenerator X B) := by
  refine ⟨fun A hA ↦ kpair_mem_independentGenerator.mpr
      ⟨hs, hFin, sep_subset, mem_positiveTraces.mpr ⟨A, hA, rfl⟩⟩, fun B hB hmem ↦ ?_⟩
  obtain ⟨A, hA, heq⟩ := mem_positiveTraces.mp (kpair_mem_independentGenerator.mp hmem).2.2.2
  exact hSep A hA B hB heq.symm

lemma traces_separated_of_subset {s t P N : V} (hst : s ⊆ t)
    (hSep : ∀ A ∈ P, ∀ B ∈ N, s ∩ A ≠ s ∩ B) : ∀ A ∈ P, ∀ B ∈ N, t ∩ A ≠ t ∩ B := by
  intro A hA B hB hEq
  apply hSep A hA B hB
  ext x
  simp only [mem_inter_iff]
  exact ⟨fun ⟨hxs, hxA⟩ ↦ ⟨hxs, (mem_inter_iff.mp (hEq ▸ mem_inter_iff.mpr ⟨hst x hxs, hxA⟩)).2⟩,
    fun ⟨hxs, hxB⟩ ↦ ⟨hxs, (mem_inter_iff.mp (hEq.symm ▸ mem_inter_iff.mpr ⟨hst x hxs, hxB⟩)).2⟩⟩

noncomputable def setPullback (f X A : V) : V := {x ∈ X ; f ‘ x ∈ A}

@[simp] lemma mem_setPullback {f X A x : V} : x ∈ setPullback f X A ↔ x ∈ X ∧ f ‘ x ∈ A := by
  simp only [setPullback, mem_sep_iff]

instance setPullback.definable : ℒₛₑₜ-function₃[V] setPullback := by
  have hd : ℒₛₑₜ-relation₄[V] (fun B f X A ↦ ∀ x, x ∈ B ↔ x ∈ X ∧ f ‘ x ∈ A) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = setPullback (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_setPullback]

lemma setPullback_injective {f X Y A B : V} (hf : Bijective f X Y) (hA : A ⊆ Y) (hB : B ⊆ Y)
    (heq : setPullback f X A = setPullback f X B) : A = B := by
  have hSub : ∀ C D : V, C ⊆ Y → setPullback f X C = setPullback f X D → C ⊆ D := by
    intro C D hC hEq y hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp (hf.2.2.symm ▸ hC y hy)
    have hxX := (mem_of_mem_functions hf.1 hxy).1
    have hv := value_eq_of_kpair_mem hf.1 hxy
    have hxC : x ∈ setPullback f X C := mem_setPullback.mpr ⟨hxX, hv.symm ▸ hy⟩
    exact hv ▸ (mem_setPullback.mp (hEq ▸ hxC)).2
  exact subset_antisymm (hSub A B hA heq) (hSub B A hB heq.symm)

lemma setPullback_cardEQ {f X Y A : V} (hf : Bijective f X Y) (hA : A ⊆ Y) :
    setPullback f X A ≋ A := by
  have hFdef : ℒₛₑₜ-function₁[V] (fun x : V ↦ f ‘ x) := by zdef
  let g := graphOfDefinable (setPullback f X A) A (fun x ↦ f ‘ x) hFdef
  have hg : g ∈ A ^ (setPullback f X A) :=
    graphOfDefinable_mem_function hFdef fun _ hx ↦ (mem_setPullback.mp hx).2
  have hInj : Injective g := fun x y z hx hy ↦ by
    have hx' := kpair_mem_graphOfDefinable_iff.mp hx
    have hy' := kpair_mem_graphOfDefinable_iff.mp hy
    obtain ⟨u, _, hxu⟩ := exists_of_mem_function hf.1 x (mem_setPullback.mp hx'.1).1
    obtain ⟨v, _, hyv⟩ := exists_of_mem_function hf.1 y (mem_setPullback.mp hy'.1).1
    have heq : u = v := by
      rw [← value_eq_of_kpair_mem hf.1 hxu, ← value_eq_of_kpair_mem hf.1 hyv]
      exact hx'.2.2.symm.trans hy'.2.2
    exact hf.2.1 x y u hxu (heq.symm ▸ hyv)
  have hRange : range g = A := subset_antisymm (range_subset_of_mem_function hg) fun y hy ↦ by
    obtain ⟨x, hxy⟩ := mem_range_iff.mp (hf.2.2.symm ▸ hA y hy)
    have hv := value_eq_of_kpair_mem hf.1 hxy
    have hx : x ∈ setPullback f X A :=
      mem_setPullback.mpr ⟨(mem_of_mem_functions hf.1 hxy).1, hv.symm ▸ hy⟩
    exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hx, hy, hv.symm⟩)
  exact CardEQ.of_bijective ⟨hg, hInj, hRange⟩

noncomputable def pullbackFamily (f X S : V) : V :=
  {B ∈ ℘ X ; ∃ A ∈ S, B = setPullback f X A}

@[simp] lemma mem_pullbackFamily {f X S B : V} :
    B ∈ pullbackFamily f X S ↔ ∃ A ∈ S, B = setPullback f X A := by
  simp only [pullbackFamily, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun ⟨A, hA, heq⟩ ↦ ⟨heq ▸ sep_subset, A, hA, heq⟩⟩

lemma pullbackFamily_cardEQ {f X Y S : V} (hf : Bijective f X Y) (hS : ∀ A ∈ S, A ⊆ Y) :
    pullbackFamily f X S ≋ S := by
  have hFdef : ℒₛₑₜ-function₁[V] (setPullback f X) := by zdef
  let g := graphOfDefinable S (pullbackFamily f X S) (setPullback f X) hFdef
  have hg : g ∈ (pullbackFamily f X S) ^ S :=
    graphOfDefinable_mem_function hFdef fun A hA ↦ mem_pullbackFamily.mpr ⟨A, hA, rfl⟩
  have hInj : Injective g := fun A B C hAC hBC ↦ by
    have hA := kpair_mem_graphOfDefinable_iff.mp hAC
    have hB := kpair_mem_graphOfDefinable_iff.mp hBC
    exact setPullback_injective hf (hS A hA.1) (hS B hB.1) (hA.2.2.symm.trans hB.2.2)
  have hRange : range g = pullbackFamily f X S :=
    subset_antisymm (range_subset_of_mem_function hg) fun B hB ↦ by
      obtain ⟨A, hA, rfl⟩ := mem_pullbackFamily.mp hB
      exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hA, hB, rfl⟩)
  exact (CardEQ.of_bijective ⟨hg, hInj, hRange⟩).symm

noncomputable def codedPattern (X P N : V) : V :=
  {p ∈ independentCarrier X ; (∀ A ∈ P, p ∈ independentGenerator X A) ∧
    ∀ B ∈ N, p ∉ independentGenerator X B}

@[simp] lemma mem_codedPattern {X P N p : V} : p ∈ codedPattern X P N ↔
    p ∈ independentCarrier X ∧ (∀ A ∈ P, p ∈ independentGenerator X A) ∧
      ∀ B ∈ N, p ∉ independentGenerator X B := by
  simp only [codedPattern, mem_sep_iff]

noncomputable def generatorPreimage (X P : V) : V :=
  {A ∈ ℘ X ; independentGenerator X A ∈ P}

@[simp] lemma mem_generatorPreimage {X P A : V} :
    A ∈ generatorPreimage X P ↔ A ⊆ X ∧ independentGenerator X A ∈ P := by
  simp only [generatorPreimage, mem_sep_iff, mem_power_iff]

lemma relative_complement_complement {X A : V} (hA : A ⊆ X) : X \ (X \ A) = A := by
  ext x
  simp only [mem_sdiff_iff]
  exact ⟨fun h ↦ by tauto, fun hx ↦ ⟨hA x hx, by tauto⟩⟩

/-- The filter of subsets of `κ` whose complement has cardinality `< κ`. -/
noncomputable def coSmallFilter (κ : V) : V := {A ∈ ℘ κ ; κ \ A <# κ}

@[simp] lemma mem_coSmallFilter {κ A : V} : A ∈ coSmallFilter κ ↔ A ⊆ κ ∧ κ \ A <# κ := by
  simp only [coSmallFilter, mem_sep_iff, mem_power_iff]

instance coSmallFilter.definable : ℒₛₑₜ-function₁[V] coSmallFilter := by
  have hd : ℒₛₑₜ-relation[V] (fun F κ ↦ ∀ A, A ∈ F ↔ A ⊆ κ ∧ κ \ A <# κ) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = coSmallFilter (v 1) ↔ _
  simp only [mem_ext_iff, mem_coSmallFilter]

noncomputable def signedFilterBase (κ S T : V) : V :=
  {A ∈ ℘ κ ; κ \ A <# κ ∨ A ∈ T ∨ ∃ B ∈ S \ T, A = κ \ B}

@[simp] lemma mem_signedFilterBase {κ S T A : V} : A ∈ signedFilterBase κ S T ↔
    A ⊆ κ ∧ (κ \ A <# κ ∨ A ∈ T ∨ ∃ B ∈ S \ T, A = κ \ B) := by
  simp only [signedFilterBase, mem_sep_iff, mem_power_iff]

instance signedFilterBase.definable : ℒₛₑₜ-function₃[V] signedFilterBase := by
  have hd : ℒₛₑₜ-relation₄[V] (fun F κ S T ↦ ∀ A, A ∈ F ↔ A ⊆ κ ∧
      (κ \ A <# κ ∨ A ∈ T ∨ ∃ B ∈ S \ T, A = κ \ B)) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = signedFilterBase (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_signedFilterBase]

/-- A proper filter containing every co-small set is uniform. -/
theorem IsFilterOn.uniform_of_coSmall {F κ : V} (hF : IsFilterOn F κ)
    (hCo : coSmallFilter κ ⊆ F) : IsUniformFamilyOn F κ := by
  intro A hA
  have hAκ := hF.subset_space A hA
  have hle := cardLE_of_subset hAκ
  refine ⟨hAκ, hle, ?_⟩
  by_contra hNo
  refine hF.complement_not_mem hA (hCo _ (mem_coSmallFilter.mpr
    ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩))
  rw [relative_complement_complement hAκ]
  exact ⟨hle, hNo⟩

noncomputable def signingUltrafilterCandidates (κ S T : V) : V :=
  {U ∈ uniformUltrafilters κ ; (∀ A ∈ T, A ∈ U) ∧ ∀ A ∈ S \ T, κ \ A ∈ U}

lemma mem_signingUltrafilterCandidates {κ S T U : V} :
    U ∈ signingUltrafilterCandidates κ S T ↔ IsUniformUltrafilterOn U κ ∧
      (∀ A ∈ T, A ∈ U) ∧ ∀ A ∈ S \ T, κ \ A ∈ U := by
  simp only [signingUltrafilterCandidates, mem_sep_iff, mem_uniformUltrafilters]

instance signingUltrafilterCandidates.definable :
    ℒₛₑₜ-function₃[V] signingUltrafilterCandidates := by
  have hd : ℒₛₑₜ-relation₄[V] (fun C κ S T ↦ ∀ U, U ∈ C ↔ IsUniformUltrafilterOn U κ ∧
      (∀ A ∈ T, A ∈ U) ∧ ∀ A ∈ S \ T, κ \ A ∈ U) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = signingUltrafilterCandidates (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_signingUltrafilterCandidates]

end IndependentZ

/-! ### Independent-family existence and `2 ^ (2 ^ κ)` uniform ultrafilters -/

section IndependentZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma singleton_mem_independentGenerator {X A x : V} (hx : x ∈ X) :
    ⟨{x}, {{x}}⟩ₖ ∈ independentGenerator X A ↔ x ∈ A := by
  rw [kpair_mem_independentGenerator]
  have hs : ({x} : V) ⊆ X := fun _ hy ↦ (mem_singleton_iff.mp hy) ▸ hx
  have hh : ({{x}} : V) ⊆ ℘ ({x} : V) := fun _ hy ↦ by
    rw [mem_singleton_iff.mp hy]; exact mem_power_iff.mpr (subset_refl _)
  simp only [hs, IsFinite.singleton, hh, true_and, mem_singleton_iff]
  refine ⟨fun heq ↦ (mem_inter_iff.mp (heq.symm ▸ (by simp : x ∈ ({x} : V)))).2, fun hxA ↦ ?_⟩
  ext y
  simp only [mem_inter_iff, mem_singleton_iff]
  exact ⟨And.left, fun h ↦ ⟨h, h ▸ hxA⟩⟩

lemma independentGenerator_injective {X A B : V} (hA : A ⊆ X) (hB : B ⊆ X)
    (h : independentGenerator X A = independentGenerator X B) : A = B := by
  apply subset_antisymm
  · exact fun x hx ↦ (singleton_mem_independentGenerator (hA x hx)).mp
      (h ▸ (singleton_mem_independentGenerator (hA x hx)).mpr hx)
  · exact fun x hx ↦ (singleton_mem_independentGenerator (hB x hx)).mp
      (h.symm ▸ (singleton_mem_independentGenerator (hB x hx)).mpr hx)

theorem independentGenerators_cardEQ_power (X : V) : independentGenerators X ≋ ℘ X := by
  have hFdef : ℒₛₑₜ-function₁[V] (independentGenerator X) := by zdef
  let f := graphOfDefinable (℘ X) (independentGenerators X) (independentGenerator X) hFdef
  have hf : f ∈ (independentGenerators X) ^ (℘ X) :=
    graphOfDefinable_mem_function hFdef fun A hA ↦ mem_independentGenerators.mpr ⟨A, hA, rfl⟩
  have hInj : Injective f := fun A B C hAC hBC ↦ by
    have hA := kpair_mem_graphOfDefinable_iff.mp hAC
    have hB := kpair_mem_graphOfDefinable_iff.mp hBC
    exact independentGenerator_injective (mem_power_iff.mp hA.1) (mem_power_iff.mp hB.1)
      (hA.2.2.symm.trans hB.2.2)
  have hRange : range f = independentGenerators X :=
    subset_antisymm (range_subset_of_mem_function hf) fun B hB ↦ by
      obtain ⟨A, hA, rfl⟩ := mem_independentGenerators.mp hB
      exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hA, hB, rfl⟩)
  exact (CardEQ.of_bijective ⟨hf, hInj, hRange⟩).symm

/-- Finitely many disjoint positive and negative subsets admit a finite separating support. -/
theorem exists_finite_separating_support {X P N : V}
    (hPX : ∀ A ∈ P, A ⊆ X) (hNX : ∀ B ∈ N, B ⊆ X)
    (hP : IsFinite P) (hN : IsFinite N) (hDisjoint : P ∩ N = ∅) :
    ∃ s : V, s ⊆ X ∧ IsFinite s ∧ ∀ A ∈ P, ∀ B ∈ N, s ∩ A ≠ s ∩ B := by
  let R : V → V → Prop := fun p x ↦ ¬ (x ∈ kpair.π₁ p ↔ x ∈ kpair.π₂ p)
  have hR : ℒₛₑₜ-relation[V] R := by zdef
  have hExists : ∀ p ∈ P ×ˢ N, ∃ x ∈ X, R p x := by
    intro p hp
    obtain ⟨A, hA, B, hB, rfl⟩ := mem_prod_iff.mp hp
    have hAB : A ≠ B := fun heq ↦
      not_mem_empty (hDisjoint ▸ mem_inter_iff.mpr ⟨hA, heq.symm ▸ hB⟩)
    have hDiff : ∃ x, ¬ (x ∈ A ↔ x ∈ B) := by
      by_contra h
      exact hAB (by ext x; exact Classical.not_not.mp fun hx ↦ h ⟨x, hx⟩)
    obtain ⟨x, hx⟩ := hDiff
    have hxX : x ∈ X := by
      by_cases hxA : x ∈ A
      · exact hPX A hA x hxA
      · exact hNX B hB x (by tauto)
    exact ⟨x, hxX, by simpa [R] using hx⟩
  obtain ⟨s, hsX, hsFin, hs⟩ := exists_finite_witness_set hR (hP.prod hN) hExists
  refine ⟨s, hsX, hsFin, fun A hA B hB hEq ↦ ?_⟩
  obtain ⟨x, hxs, hx⟩ := hs ⟨A, B⟩ₖ (kpair_mem_iff.mpr ⟨hA, hB⟩)
  have hNot : ¬ (x ∈ A ↔ x ∈ B) := by simpa [R] using hx
  have hm : x ∈ s ∩ A ↔ x ∈ s ∩ B := by rw [hEq]
  exact hNot (by simpa only [mem_inter_iff, hxs, true_and] using hm)

theorem exists_independent_pattern {X P N : V}
    (hPX : ∀ A ∈ P, A ⊆ X) (hNX : ∀ B ∈ N, B ⊆ X)
    (hP : IsFinite P) (hN : IsFinite N) (hDisjoint : P ∩ N = ∅) :
    ∃ p ∈ independentCarrier X,
      (∀ A ∈ P, p ∈ independentGenerator X A) ∧
      (∀ B ∈ N, p ∉ independentGenerator X B) := by
  obtain ⟨s, hsX, hsFin, hs⟩ := exists_finite_separating_support hPX hNX hP hN hDisjoint
  exact ⟨⟨s, positiveTraces s P⟩ₖ, kpair_mem_independentCarrier.mpr ⟨hsX, hsFin, sep_subset⟩,
    positiveTraces_realize_pattern hsX hsFin hs⟩

lemma independentCarrier_subset_finiteSubsets (X : V) :
    independentCarrier X ⊆ finiteSubsets X ×ˢ finiteSubsets (finiteSubsets X) := by
  intro p hp
  obtain ⟨s, _, h, _, rfl⟩ := mem_prod_iff.mp (sep_subset p hp)
  obtain ⟨hsX, hsFin, hh⟩ := kpair_mem_independentCarrier.mp hp
  refine kpair_mem_iff.mpr ⟨mem_finiteSubsets.mpr ⟨hsX, hsFin⟩,
    mem_finiteSubsets.mpr ⟨fun t ht ↦ ?_, hsFin.power.of_subset hh⟩⟩
  have hts := mem_power_iff.mp (hh t ht)
  exact mem_finiteSubsets.mpr ⟨subset_trans hts hsX, hsFin.of_subset hts⟩

theorem HasChoice.independentCarrier_cardEQ (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) : independentCarrier κ ≋ κ := by
  have hOne := hAC.finiteSubsets_cardEQ hκ hωκ
  have hTwo := hAC.finiteSubsets_cardEQ_of_cardEQ hκ hωκ hOne
  refine ⟨(cardLE_of_subset (independentCarrier_subset_finiteSubsets κ)).trans
    ((hOne.le.prod hTwo.le).trans (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).le), ?_⟩
  have hFdef : ℒₛₑₜ-function₁[V] (fun x : V ↦ ⟨({x} : V), (∅ : V)⟩ₖ) := by zdef
  have hMap : ∀ x ∈ κ, ⟨({x} : V), (∅ : V)⟩ₖ ∈ independentCarrier κ := fun x hx ↦
    kpair_mem_independentCarrier.mpr
      ⟨fun _ hy ↦ (mem_singleton_iff.mp hy) ▸ hx, IsFinite.singleton x, by simp⟩
  refine ⟨graphOfDefinable κ (independentCarrier κ) (fun x ↦ ⟨{x}, ∅⟩ₖ) hFdef,
    graphOfDefinable_mem_function hFdef hMap, fun x y z hx hy ↦ ?_⟩
  have hx' := kpair_mem_graphOfDefinable_iff.mp hx
  have hy' := kpair_mem_graphOfDefinable_iff.mp hy
  have hEq := (kpair_inj (hx'.2.2.symm.trans hy'.2.2)).1
  exact mem_singleton_iff.mp (hEq ▸ (by simp : x ∈ ({x} : V)))

/-- Bijective transport preserves independence and full cell cardinality. -/
theorem IsIndependentFamilyOn.pullback {f X Y S : V} (hS : IsIndependentFamilyOn S Y)
    (hf : Bijective f X Y) : IsIndependentFamilyOn (pullbackFamily f X S) X := by
  refine ⟨fun B hB ↦ by obtain ⟨_, _, rfl⟩ := mem_pullbackFamily.mp hB; exact sep_subset,
    fun P N hP hN hPF hNF hDisj ↦ ?_⟩
  let pre : V → V := fun H ↦ {A ∈ S ; setPullback f X A ∈ H}
  have hPre : ∀ A H : V, A ∈ pre H ↔ A ∈ S ∧ setPullback f X A ∈ H := fun _ _ ↦ mem_sep_iff
  have hPreLE : ∀ H : V, pre H ≤# H := fun H ↦ by
    have hFdef : ℒₛₑₜ-function₁[V] (setPullback f X) := by zdef
    refine ⟨graphOfDefinable (pre H) H (setPullback f X) hFdef,
      graphOfDefinable_mem_function hFdef fun A hA ↦ ((hPre A H).mp hA).2, fun A B C hAC hBC ↦ ?_⟩
    have hA := kpair_mem_graphOfDefinable_iff.mp hAC
    have hB := kpair_mem_graphOfDefinable_iff.mp hBC
    exact setPullback_injective hf (hS.1 A ((hPre A H).mp hA.1).1)
      (hS.1 B ((hPre B H).mp hB.1).1) (hA.2.2.symm.trans hB.2.2)
  have hpreDisj : pre P ∩ pre N = ∅ := subset_empty_iff_eq_empty.mp fun A hA ↦ by
    obtain ⟨hAP, hAN⟩ := mem_inter_iff.mp hA
    exact (not_mem_empty (hDisj ▸
      mem_inter_iff.mpr ⟨((hPre A P).mp hAP).2, ((hPre A N).mp hAN).2⟩)).elim
  have hCell := hS.2 (pre P) (pre N) sep_subset sep_subset
    (hPF.of_cardLE (hPreLE P)) (hNF.of_cardLE (hPreLE N)) hpreDisj
  have heq : independentCell X P N = setPullback f X (independentCell Y (pre P) (pre N)) := by
    ext x
    simp only [mem_independentCell, mem_setPullback]
    constructor
    · rintro ⟨hxX, hpos, hneg⟩
      have hvY : f ‘ x ∈ Y := hf.2.2 ▸ value_mem_range hf.1 hxX
      exact ⟨hxX, hvY, fun A hA ↦ (mem_setPullback.mp (hpos _ ((hPre A P).mp hA).2)).2,
        fun A hA hxA ↦ hneg _ ((hPre A N).mp hA).2 (mem_setPullback.mpr ⟨hxX, hxA⟩)⟩
    · rintro ⟨hxX, _, hpos, hneg⟩
      refine ⟨hxX, fun B hB ↦ ?_, fun B hB hxB ↦ ?_⟩
      · obtain ⟨A, hA, rfl⟩ := mem_pullbackFamily.mp (hP B hB)
        exact mem_setPullback.mpr ⟨hxX, hpos A ((hPre A P).mpr ⟨hA, hB⟩)⟩
      · obtain ⟨A, hA, rfl⟩ := mem_pullbackFamily.mp (hN B hB)
        exact hneg A ((hPre A N).mpr ⟨hA, hB⟩) (mem_setPullback.mp hxB).2
  rw [heq]
  exact (setPullback_cardEQ hf fun _ hx ↦ (mem_independentCell.mp hx).1).trans
    (hCell.trans (CardEQ.of_bijective hf).symm)

lemma generatorPreimage_cardLE (X P : V) : generatorPreimage X P ≤# P := by
  have hFdef : ℒₛₑₜ-function₁[V] (independentGenerator X) := by zdef
  refine ⟨graphOfDefinable (generatorPreimage X P) P (independentGenerator X) hFdef,
    graphOfDefinable_mem_function hFdef fun _ hA ↦ (mem_generatorPreimage.mp hA).2,
    fun A B C hAC hBC ↦ ?_⟩
  have hA := kpair_mem_graphOfDefinable_iff.mp hAC
  have hB := kpair_mem_graphOfDefinable_iff.mp hBC
  exact independentGenerator_injective (mem_generatorPreimage.mp hA.1).1
    (mem_generatorPreimage.mp hB.1).1 (hA.2.2.symm.trans hB.2.2)

theorem HasChoice.codedPattern_cardEQ (hAC : HasChoice V) {κ P N : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hPX : ∀ A ∈ P, A ⊆ κ) (hNX : ∀ B ∈ N, B ⊆ κ)
    (hP : IsFinite P) (hN : IsFinite N) (hDisjoint : P ∩ N = ∅) :
    codedPattern κ P N ≋ κ := by
  obtain ⟨s, hsκ, hsFin, hsSep⟩ := exists_finite_separating_support hPX hNX hP hN hDisjoint
  have hsSmall : s <# κ := ⟨hsFin.cardLE_of_omega_subset hωκ, hsFin.not_cardLE_of_omega_subset hωκ⟩
  have hRest := hAC.sdiff_cardEQ_of_small hωκ (CardEQ.refl κ) hsSmall
  let w : V → V := fun x ↦ ⟨s ∪ {x}, positiveTraces (s ∪ {x}) P⟩ₖ
  have hwDef : ℒₛₑₜ-function₁[V] w := by zdef
  have hVal : ∀ x ∈ κ \ s, w x ∈ codedPattern κ P N := fun x hx ↦ by
    have htκ : s ∪ ({x} : V) ⊆ κ := fun y hy ↦
      (mem_union_iff.mp hy).elim (hsκ y) fun h ↦ (mem_singleton_iff.mp h) ▸ (mem_sdiff_iff.mp hx).1
    have htFin : IsFinite (s ∪ ({x} : V)) := hsFin.union (IsFinite.singleton x)
    exact mem_codedPattern.mpr ⟨kpair_mem_independentCarrier.mpr ⟨htκ, htFin, sep_subset⟩,
      positiveTraces_realize_pattern htκ htFin
        (traces_separated_of_subset (fun _ hy ↦ mem_union_iff.mpr (Or.inl hy)) hsSep)⟩
  let f := graphOfDefinable (κ \ s) (codedPattern κ P N) w hwDef
  have hf : f ∈ (codedPattern κ P N) ^ (κ \ s) := graphOfDefinable_mem_function hwDef hVal
  have hInj : Injective f := fun x y z hx hy ↦ by
    have hx' := kpair_mem_graphOfDefinable_iff.mp hx
    have hy' := kpair_mem_graphOfDefinable_iff.mp hy
    have he := (kpair_inj (hx'.2.2.symm.trans hy'.2.2)).1
    have hxT : x ∈ s ∪ ({y} : V) := he ▸ (mem_union_iff.mpr (Or.inr (by simp)) : x ∈ s ∪ ({x} : V))
    rcases mem_union_iff.mp hxT with hxS | hxy
    · exact ((mem_sdiff_iff.mp hx'.1).2 hxS).elim
    · exact mem_singleton_iff.mp hxy
  exact ⟨(cardLE_of_subset sep_subset).trans (hAC.independentCarrier_cardEQ hκ hωκ).le,
    hRest.ge.trans ⟨f, hf, hInj⟩⟩

theorem HasChoice.independentGenerators_isIndependent (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    IsIndependentFamilyOn (independentGenerators κ) (independentCarrier κ) := by
  refine ⟨fun A hA ↦ by
    obtain ⟨B, _, rfl⟩ := mem_independentGenerators.mp hA
    exact independentGenerator_subset κ B, fun P N hP hN hPFin hNFin hDisj ↦ ?_⟩
  let P' := generatorPreimage κ P
  let N' := generatorPreimage κ N
  have hP' : IsFinite P' := hPFin.of_cardLE (generatorPreimage_cardLE κ P)
  have hN' : IsFinite N' := hNFin.of_cardLE (generatorPreimage_cardLE κ N)
  have hDisj' : P' ∩ N' = ∅ := subset_empty_iff_eq_empty.mp fun A hA ↦ by
    have hm := mem_inter_iff.mp hA
    exact (not_mem_empty (hDisj ▸ mem_inter_iff.mpr
      ⟨(mem_generatorPreimage.mp hm.1).2, (mem_generatorPreimage.mp hm.2).2⟩)).elim
  have heq : independentCell (independentCarrier κ) P N = codedPattern κ P' N' := by
    ext p
    simp only [mem_independentCell, mem_codedPattern]
    refine ⟨fun ⟨hp, hpos, hneg⟩ ↦ ⟨hp, fun A hA ↦ hpos _ (mem_generatorPreimage.mp hA).2,
        fun B hB ↦ hneg _ (mem_generatorPreimage.mp hB).2⟩,
      fun ⟨hp, hpos, hneg⟩ ↦ ⟨hp, fun A hA ↦ ?_, fun A hA ↦ ?_⟩⟩
    · obtain ⟨B, hB, rfl⟩ := mem_independentGenerators.mp (hP A hA)
      exact hpos B (mem_generatorPreimage.mpr ⟨mem_power_iff.mp hB, hA⟩)
    · obtain ⟨B, hB, rfl⟩ := mem_independentGenerators.mp (hN A hA)
      exact hneg B (mem_generatorPreimage.mpr ⟨mem_power_iff.mp hB, hA⟩)
  rw [heq]
  exact (hAC.codedPattern_cardEQ hκ hωκ (fun A hA ↦ (mem_generatorPreimage.mp hA).1)
    (fun A hA ↦ (mem_generatorPreimage.mp hA).1) hP' hN' hDisj').trans
    (hAC.independentCarrier_cardEQ hκ hωκ).symm

/-- **Hausdorff's theorem**: every infinite cardinal `κ` carries an independent family of size
`2 ^ κ`. -/
theorem HasChoice.exists_independentFamily_of_infinite_cardinal (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    ∃ S : V, IsIndependentFamilyOn S κ ∧ S ≋ ℘ κ := by
  obtain ⟨f, hf⟩ := (hAC.independentCarrier_cardEQ hκ hωκ).symm.exists_bijective
  have hS := hAC.independentGenerators_isIndependent hκ hωκ
  exact ⟨pullbackFamily f κ (independentGenerators κ), hS.pullback hf,
    (pullbackFamily_cardEQ hf hS.1).trans (independentGenerators_cardEQ_power κ)⟩

theorem exists_independentFamily_of_infinite_cardinal [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖] {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    ∃ S : V, IsIndependentFamilyOn S κ ∧ S ≋ ℘ κ :=
  hasChoice_of_models_ac.exists_independentFamily_of_infinite_cardinal hκ hωκ

lemma CardEQ.nonempty_of_omega_subset {A κ : V} (hA : A ≋ κ) (hωκ : (ω : V) ⊆ κ) :
    IsNonempty A :=
  ne_empty_iff_isNonempty.mp fun he ↦
    (he ▸ IsFinite.empty).not_cardLE_of_omega_subset hωκ hA.ge

lemma HasChoice.coSmallFilter_isFilter (hAC : HasChoice V) {κ : V} (hωκ : (ω : V) ⊆ κ) :
    IsFilterOn (coSmallFilter κ) κ where
  subset_space _ hA := (mem_coSmallFilter.mp hA).1
  space_mem := mem_coSmallFilter.mpr ⟨subset_refl _, by
    have he : κ \ κ = ∅ := by ext x; simp
    rw [he]
    exact ⟨IsFinite.empty.cardLE_of_omega_subset hωκ,
      IsFinite.empty.not_cardLE_of_omega_subset hωκ⟩⟩
  empty_not_mem h := by
    have hh := (mem_coSmallFilter.mp h).2
    have he : κ \ (∅ : V) = κ := by ext x; simp
    rw [he] at hh
    exact hh.2 (CardLE.refl κ)
  inter_mem A hA B hB := by
    have ha := mem_coSmallFilter.mp hA
    have hb := mem_coSmallFilter.mp hB
    refine mem_coSmallFilter.mpr ⟨fun x hx ↦ ha.1 x (mem_inter_iff.mp hx).1, ?_⟩
    have he : κ \ (A ∩ B) = (κ \ A) ∪ (κ \ B) := by
      ext x; simp only [mem_sdiff_iff, mem_inter_iff, mem_union_iff]; tauto
    rw [he]
    exact hAC.union_cardLT hωκ ha.2 hb.2
  upward A hA B hAB hBκ := by
    have ha := (mem_coSmallFilter.mp hA).2
    have hle : κ \ B ≤# κ \ A := cardLE_of_subset fun x hx ↦
      mem_sdiff_iff.mpr ⟨(mem_sdiff_iff.mp hx).1, fun hxA ↦ (mem_sdiff_iff.mp hx).2 (hAB x hxA)⟩
    exact mem_coSmallFilter.mpr ⟨hBκ, hle.trans ha.1, fun h ↦ ha.2 (h.trans hle)⟩

theorem HasChoice.signedFilterBase_fip (hAC : HasChoice V) {κ S T : V}
    (hωκ : (ω : V) ⊆ κ) (hS : IsIndependentFamilyOn S κ) (hTS : T ⊆ S) :
    HasFiniteIntersectionProperty (signedFilterBase κ S T) := by
  intro H hH hHF hHne
  let C : V := {A ∈ H ; κ \ A <# κ}
  let P : V := {A ∈ H ; A ∈ T}
  let N : V := {B ∈ S \ T ; κ \ B ∈ H}
  have hC : C ⊆ coSmallFilter κ := fun A hA ↦ by
    obtain ⟨hAH, hSmall⟩ := mem_sep_iff.mp hA
    exact mem_coSmallFilter.mpr ⟨(mem_signedFilterBase.mp (hH A hAH)).1, hSmall⟩
  obtain ⟨U, hU, hUC⟩ :=
    (hAC.coSmallFilter_isFilter hωκ).finite_lower_bound hC (hHF.of_subset sep_subset)
  have hP : P ⊆ S := fun A hA ↦ hTS A (mem_sep_iff.mp hA).2
  have hN : N ⊆ S := fun B hB ↦ (mem_sdiff_iff.mp (mem_sep_iff.mp hB).1).1
  have hNF : IsFinite N := by
    have hFdef : ℒₛₑₜ-function₁[V] (fun B : V ↦ κ \ B) := by zdef
    apply hHF.of_cardLE
    refine ⟨graphOfDefinable N H (fun B ↦ κ \ B) hFdef,
      graphOfDefinable_mem_function hFdef fun _ hB ↦ (mem_sep_iff.mp hB).2, fun A B D hAD hBD ↦ ?_⟩
    have hA := kpair_mem_graphOfDefinable_iff.mp hAD
    have hB := kpair_mem_graphOfDefinable_iff.mp hBD
    have he' : κ \ (κ \ A) = κ \ (κ \ B) := congrArg (fun Z ↦ κ \ Z) (hA.2.2.symm.trans hB.2.2)
    simpa only [relative_complement_complement (hS.1 A (hN A hA.1)),
      relative_complement_complement (hS.1 B (hN B hB.1))] using he'
  have hDisj : P ∩ N = ∅ := subset_empty_iff_eq_empty.mp fun A hA ↦ by
    obtain ⟨hAP, hAN⟩ := mem_inter_iff.mp hA
    exact ((mem_sdiff_iff.mp (mem_sep_iff.mp hAN).1).2 (mem_sep_iff.mp hAP).2).elim
  have hCell := hS.2 P N hP hN (hHF.of_subset sep_subset) hNF hDisj
  have hRest := hAC.sdiff_cardEQ_of_small hωκ hCell (mem_coSmallFilter.mp hU).2
  obtain ⟨x, hx⟩ := hRest.nonempty_of_omega_subset hωκ
  obtain ⟨hxCell, hxNot⟩ := mem_sdiff_iff.mp hx
  obtain ⟨hxκ, hxP, hxN⟩ := mem_independentCell.mp hxCell
  have hxU : x ∈ U := by by_contra h; exact hxNot (mem_sdiff_iff.mpr ⟨hxκ, h⟩)
  refine ⟨x, mem_sInter_iff_of_nonempty.mpr fun A hAH ↦ ?_⟩
  rcases (mem_signedFilterBase.mp (hH A hAH)).2 with hSmall | hPos | ⟨B, hB, rfl⟩
  · exact hUC A (mem_sep_iff.mpr ⟨hAH, hSmall⟩) x hxU
  · exact hxP A (mem_sep_iff.mpr ⟨hAH, hPos⟩)
  · exact mem_sdiff_iff.mpr ⟨hxκ, hxN B (mem_sep_iff.mpr ⟨hB, hAH⟩)⟩

theorem HasChoice.exists_uniformUltrafilter_for_signing (hAC : HasChoice V) {κ S T : V}
    (hωκ : (ω : V) ⊆ κ) (hS : IsIndependentFamilyOn S κ) (hTS : T ⊆ S) :
    ∃ U : V, IsUniformUltrafilterOn U κ ∧ (∀ A ∈ T, A ∈ U) ∧ ∀ A ∈ S \ T, κ \ A ∈ U := by
  have hNe : IsNonempty κ := ⟨0, hωκ 0 zero_mem_ω⟩
  obtain ⟨U, hU, hSub⟩ := hAC.exists_ultrafilter_of_finiteIntersectionProperty hNe
    (fun _ hA ↦ (mem_signedFilterBase.mp hA).1) (hAC.signedFilterBase_fip hωκ hS hTS)
  have hCo : coSmallFilter κ ⊆ U := fun A hA ↦ hSub A (mem_signedFilterBase.mpr
    ⟨(mem_coSmallFilter.mp hA).1, Or.inl (mem_coSmallFilter.mp hA).2⟩)
  exact ⟨U, ⟨hU, hU.1.uniform_of_coSmall hCo⟩,
    fun A hA ↦ hSub A (mem_signedFilterBase.mpr ⟨hS.1 A (hTS A hA), Or.inr (Or.inl hA)⟩),
    fun A hA ↦ hSub _ (mem_signedFilterBase.mpr
      ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, Or.inr (Or.inr ⟨A, hA, rfl⟩)⟩)⟩

theorem HasChoice.power_independentFamily_cardLE_uniformUltrafilters (hAC : HasChoice V) {κ S : V}
    (hωκ : (ω : V) ⊆ κ) (hS : IsIndependentFamilyOn S κ) :
    ℘ S ≤# uniformUltrafilters κ := by
  obtain ⟨c, _, hc⟩ := hAC.exists_power_choiceFunction (℘ (℘ κ))
  let U : V → V := fun T ↦ c ‘ (signingUltrafilterCandidates κ S T)
  have hUdef : ℒₛₑₜ-function₁[V] U := by zdef
  have hChosen : ∀ T ∈ ℘ S, IsUniformUltrafilterOn (U T) κ ∧
      (∀ A ∈ T, A ∈ U T) ∧ ∀ A ∈ S \ T, κ \ A ∈ U T := fun T hT ↦ by
    have hSub : signingUltrafilterCandidates κ S T ⊆ ℘ (℘ κ) := fun _ hF ↦
      mem_power_iff.mpr fun A hA ↦
        mem_power_iff.mpr ((mem_signingUltrafilterCandidates.mp hF).1.1.1.subset_space A hA)
    obtain ⟨F, hF⟩ := hAC.exists_uniformUltrafilter_for_signing hωκ hS (mem_power_iff.mp hT)
    exact mem_signingUltrafilterCandidates.mp
      (hc _ hSub ⟨F, mem_signingUltrafilterCandidates.mpr hF⟩)
  refine ⟨graphOfDefinable (℘ S) (uniformUltrafilters κ) U hUdef,
    graphOfDefinable_mem_function hUdef fun T hT ↦ mem_uniformUltrafilters.mpr (hChosen T hT).1,
    fun T R F hTF hRF ↦ ?_⟩
  have hT := kpair_mem_graphOfDefinable_iff.mp hTF
  have hR := kpair_mem_graphOfDefinable_iff.mp hRF
  have he : U T = U R := hT.2.2.symm.trans hR.2.2
  have hSub : ∀ P Q : V, P ∈ ℘ S → Q ∈ ℘ S → U P = U Q → P ⊆ Q := fun P Q hP hQ hEq A hAP ↦ by
    by_contra hAQ
    exact (hChosen Q hQ).1.1.1.complement_not_mem (hEq ▸ (hChosen P hP).2.1 A hAP)
      ((hChosen Q hQ).2.2 A (mem_sdiff_iff.mpr ⟨mem_power_iff.mp hP A hAP, hAQ⟩))
  exact subset_antisymm (hSub T R hT.1 hR.1 he) (hSub R T hR.1 hT.1 he.symm)

/-- **Pospíšil's theorem**: every infinite cardinal `κ` carries `|℘ (℘ κ)|` uniform ultrafilters. -/
theorem HasChoice.uniformUltrafilters_cardEQ_doublePower (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) : uniformUltrafilters κ ≋ ℘ (℘ κ) := by
  obtain ⟨S, hS, hSize⟩ := hAC.exists_independentFamily_of_infinite_cardinal hκ hωκ
  exact ⟨uniformUltrafilters_cardLE_doublePower κ,
    hSize.ge.power.trans (hAC.power_independentFamily_cardLE_uniformUltrafilters hωκ hS)⟩

theorem uniformUltrafilters_cardEQ_doublePower [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖] {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) : uniformUltrafilters κ ≋ ℘ (℘ κ) :=
  hasChoice_of_models_ac.uniformUltrafilters_cardEQ_doublePower hκ hωκ

theorem uniformUltrafilters_cardEQ_two_pow_two_pow [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖] {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    uniformUltrafilters κ ≋ (2 : V) ^ ((2 : V) ^ κ) := by
  have h := two_pow_cardEQ_power κ
  exact (uniformUltrafilters_cardEQ_doublePower hκ hωκ).trans
    (h.symm.power.trans (two_pow_cardEQ_power ((2 : V) ^ κ)).symm)

end IndependentZF

end FFL.FirstOrder.SetTheory
