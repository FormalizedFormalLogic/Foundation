module

public import Foundation.FirstOrder.SetTheory.Cardinal.Basic

/-!
# Choice principles, the well-ordering theorem, and Zorn's lemma

This file formalizes the axiom of choice and its principal equivalents and weakenings in internal
`Z` / `ZF`:
- Countable choice (`𝗔𝗖ω`) and pointed dependent choice (`𝗗𝗖`) as single sentences in `ℒₛₑₜ`,
- The well-ordering principle (`𝗪𝗢`) and its equivalence with `𝗔𝗖` over `𝗭𝗙`,
- Partial orders (`IsPartialOrderOn`), chains (`IsChainOn`), maximal elements (`IsMaximalOn`),
  Zorn's lemma (`𝗭𝗟`), and the equivalences `𝗔𝗖 ↔ 𝗭𝗟 ↔ 𝗪𝗢` over `𝗭𝗙`.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 5]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Helper lemmas for transfinite recursion -/

section RecursionHelpers

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma transfiniteRec_eq_of_isOrdinal (F : V → V) (hF : ℒₛₑₜ-function₁ F)
    {α : V} (hα : IsOrdinal α) :
    Replacement.transfiniteRec F hF α = F (Replacement.replAttemptOrEmpty F hF α) := by
  simp [Replacement.transfiniteRec, hα]

lemma replAttemptOrEmpty_spec (F : V → V) (hF : ℒₛₑₜ-function₁ F)
    {α : V} (hα : IsOrdinal α) :
    IsFunction (Replacement.replAttemptOrEmpty F hF α) ∧
    domain (Replacement.replAttemptOrEmpty F hF α) = α ∧
    ∀ β ∈ α, ∀ y : V,
      ⟨β, y⟩ₖ ∈ Replacement.replAttemptOrEmpty F hF α ↔
        y = Replacement.transfiniteRec F hF β := by
  let αo : Ordinal V := ⟨α, hα⟩
  refine ⟨Replacement.isFunction_replAttemptOrEmpty F hF αo,
    Replacement.domain_replAttemptOrEmpty_eq F hF αo, fun β hβ y ↦ ?_⟩
  have hβOrd : IsOrdinal β := hα.of_mem hβ
  have hmem := Replacement.kpair_mem_replAttemptOrEmpty_iff F hF (α := αo) (β := β) (y := y)
  simp only [αo, hβ, kpair_eq_pairValueAttempt_iff, true_and] at hmem
  rw [hmem, transfiniteRec_eq_of_isOrdinal F hF hβOrd,
    Replacement.attemptOrEmpty_eq_replAttemptOrEmpty F hF ⟨β, hβOrd⟩]

end RecursionHelpers

/-! ### Countable and dependent choice -/

namespace Axiom

/-- Countable choice: every `ω`-indexed family of nonempty sets has a choice function. -/
def countableChoice : SetTheorySentence := f“∀ A,
  !IsFunction.dfn A ∧ !domain.dfn A = !isω ∧
    (∀ n ∈ !isω, !isNonempty (!value.dfn A n)) →
  ∃ f ∈ !function.dfn (!sUnion.dfn (!range.dfn A)) (!isω),
    ∀ n ∈ !isω, !value.dfn f n ∈ !value.dfn A n”

/-- Pointed dependent choice: every serial relation on a set has an `ω`-long chain starting at any
prescribed point of that set. -/
def dependentChoice : SetTheorySentence := f“∀ z, !isEmpty z → ∀ X R,
  R ⊆ !prod.dfn X X ∧ (∀ x ∈ X, ∃ y ∈ X, !kpair.dfn x y ∈ R) →
  ∀ a ∈ X, ∃ f ∈ !function.dfn X (!isω),
    !value.dfn f z = a ∧
      ∀ n ∈ !isω, !kpair.dfn (!value.dfn f n) (!value.dfn f (!succ.dfn n)) ∈ R”

end Axiom

/-- The singleton theory asserting countable choice. -/
def AxiomOfCountableChoice : SetTheory := {Axiom.countableChoice}

notation "𝗔𝗖ω" => AxiomOfCountableChoice

/-- The singleton theory asserting dependent choice. -/
def AxiomOfDependentChoice : SetTheory := {Axiom.dependentChoice}

notation "𝗗𝗖" => AxiomOfDependentChoice

abbrev ZermeloCountableChoice : SetTheory := 𝗭 ∪ 𝗔𝗖ω
abbrev ZermeloDependentChoice : SetTheory := 𝗭 ∪ 𝗗𝗖
abbrev ZermeloFraenkelCountableChoice : SetTheory := 𝗭𝗙 ∪ 𝗔𝗖ω
abbrev ZermeloFraenkelDependentChoice : SetTheory := 𝗭𝗙 ∪ 𝗗𝗖

notation "𝗭𝗔𝗖ω" => ZermeloCountableChoice
notation "𝗭𝗗𝗖" => ZermeloDependentChoice
notation "𝗭𝗙𝗔𝗖ω" => ZermeloFraenkelCountableChoice
notation "𝗭𝗙𝗗𝗖" => ZermeloFraenkelDependentChoice

instance : 𝗭 ⪯ 𝗭𝗔𝗖ω := inferInstance
instance : 𝗭 ⪯ 𝗭𝗗𝗖 := inferInstance
instance : 𝗭𝗙 ⪯ 𝗭𝗙𝗔𝗖ω := inferInstance
instance : 𝗭𝗙 ⪯ 𝗭𝗙𝗗𝗖 := inferInstance
instance : 𝗔𝗖ω ⪯ 𝗭𝗔𝗖ω := inferInstance
instance : 𝗗𝗖 ⪯ 𝗭𝗗𝗖 := inferInstance
instance : 𝗔𝗖ω ⪯ 𝗭𝗙𝗔𝗖ω := inferInstance
instance : 𝗗𝗖 ⪯ 𝗭𝗙𝗗𝗖 := inferInstance

instance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗔𝗖ω :=
  let : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭 := inferInstance
  Entailment.WeakerThan.trans this inferInstance
instance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗗𝗖 :=
  let : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭 := inferInstance
  Entailment.WeakerThan.trans this inferInstance
instance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙𝗔𝗖ω :=
  let : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙 := inferInstance
  Entailment.WeakerThan.trans this inferInstance
instance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙𝗗𝗖 :=
  let : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙 := inferInstance
  Entailment.WeakerThan.trans this inferInstance

lemma zacω_subset_zfacω : 𝗭𝗔𝗖ω ⊆ 𝗭𝗙𝗔𝗖ω := Set.union_subset_union_left _ z_subset_zf
lemma zdc_subset_zfdc : 𝗭𝗗𝗖 ⊆ 𝗭𝗙𝗗𝗖 := Set.union_subset_union_left _ z_subset_zf

instance : 𝗭𝗔𝗖ω ⪯ 𝗭𝗙𝗔𝗖ω := Entailment.WeakerThan.ofSubset zacω_subset_zfacω
instance : 𝗭𝗗𝗖 ⪯ 𝗭𝗙𝗗𝗖 := Entailment.WeakerThan.ofSubset zdc_subset_zfdc

section WeakChoiceSemantics

variable (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- The semantic form of countable choice in a model of `Z`. -/
def HasCountableChoice : Prop :=
  ∀ A : V, IsFunction A ∧ domain A = (ω : V) ∧
    (∀ n ∈ (ω : V), IsNonempty (A ‘ n)) →
    ∃ f ∈ (⋃ˢ range A) ^ (ω : V), ∀ n ∈ (ω : V), f ‘ n ∈ A ‘ n

/-- The semantic form of pointed dependent choice in a model of `Z`. -/
def HasDependentChoice : Prop :=
  ∀ X R : V, R ⊆ X ×ˢ X ∧ (∀ x ∈ X, ∃ y ∈ X, ⟨x, y⟩ₖ ∈ R) →
    ∀ a ∈ X, ∃ f ∈ X ^ (ω : V), f ‘ 0 = a ∧
      ∀ n ∈ (ω : V), ⟨f ‘ n, f ‘ (succ n)⟩ₖ ∈ R

@[simp] lemma models_countableChoice_iff :
    V↓[ℒₛₑₜ] ⊧ Axiom.countableChoice ↔ HasCountableChoice V := by
  simp [models_iff, Axiom.countableChoice, HasCountableChoice]

@[simp] lemma models_dependentChoice_iff :
    V↓[ℒₛₑₜ] ⊧ Axiom.dependentChoice ↔ HasDependentChoice V := by
  simp [models_iff, Axiom.dependentChoice, HasDependentChoice, zero_def]

@[simp] lemma models_axiomOfCountableChoice_iff :
    V↓[ℒₛₑₜ] ⊧* 𝗔𝗖ω ↔ HasCountableChoice V := by
  simp [AxiomOfCountableChoice]

@[simp] lemma models_axiomOfDependentChoice_iff :
    V↓[ℒₛₑₜ] ⊧* 𝗗𝗖 ↔ HasDependentChoice V := by
  simp [AxiomOfDependentChoice]

lemma models_zfacω_iff : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗔𝗖ω ↔ V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 ∧ HasCountableChoice V := by
  simp [ZermeloFraenkelCountableChoice]

lemma models_zfdc_iff : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗗𝗖 ↔ V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 ∧ HasDependentChoice V := by
  simp [ZermeloFraenkelDependentChoice]

variable {V}

lemma countable_choice [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖ω] {A : V}
    (hA : IsFunction A) (hDom : domain A = (ω : V))
    (hNonempty : ∀ n ∈ (ω : V), IsNonempty (A ‘ n)) :
    ∃ f ∈ (⋃ˢ range A) ^ (ω : V), ∀ n ∈ (ω : V), f ‘ n ∈ A ‘ n :=
  (models_axiomOfCountableChoice_iff V).mp inferInstance A ⟨hA, hDom, hNonempty⟩

lemma dependent_choice [V↓[ℒₛₑₜ] ⊧* 𝗗𝗖] {X R a : V}
    (hR : R ⊆ X ×ˢ X) (hSerial : ∀ x ∈ X, ∃ y ∈ X, ⟨x, y⟩ₖ ∈ R) (ha : a ∈ X) :
    ∃ f ∈ X ^ (ω : V), f ‘ 0 = a ∧ ∀ n ∈ (ω : V), ⟨f ‘ n, f ‘ (succ n)⟩ₖ ∈ R :=
  (models_axiomOfDependentChoice_iff V).mp inferInstance X R ⟨hR, hSerial⟩ a ha

end WeakChoiceSemantics

/-! ### Well-ordering principle -/

section WellOrdering

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- A set is well-orderable if it carries a set-coded strict well-order. -/
def IsWellOrderable (X : V) : Prop := ∃ R : V, IsWellOrderOn R X

def IsWellOrderable.dfn : SetTheorySemisentence 1 := “X. ∃ R, !IsWellOrderOn.dfn R X”

instance IsWellOrderable.defined :
    ℒₛₑₜ-predicate[V] IsWellOrderable via IsWellOrderable.dfn :=
  ⟨fun v ↦ by simp [IsWellOrderable.dfn, IsWellOrderable]⟩

instance IsWellOrderable.definable : ℒₛₑₜ-predicate[V] IsWellOrderable :=
  IsWellOrderable.defined.to_definable

/-- The well-ordering principle sentence in `ℒₛₑₜ`. -/
def Axiom.wellOrdering : SetTheorySentence := “∀ X, !IsWellOrderable.dfn X”

def WellOrderingPrinciple : SetTheory := {Axiom.wellOrdering}

notation "𝗪𝗢" => WellOrderingPrinciple

abbrev ZermeloFraenkelWellOrdering : SetTheory := 𝗭𝗙 ∪ 𝗪𝗢

notation "𝗭𝗙𝗪𝗢" => ZermeloFraenkelWellOrdering

instance : 𝗭𝗙 ⪯ 𝗭𝗙𝗪𝗢 := inferInstance
instance : 𝗪𝗢 ⪯ 𝗭𝗙𝗪𝗢 := inferInstance
instance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙𝗪𝗢 :=
  let : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙 := inferInstance
  Entailment.WeakerThan.trans this inferInstance

/-- Semantic form of the well-ordering principle in a model of `Z`. -/
def HasWellOrdering (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] : Prop :=
  ∀ X : V, IsWellOrderable X

/-- Semantic form of the axiom of choice (disjoint-family form) in a model of `Z`. -/
def HasChoice (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] : Prop :=
  ∀ H : V, (∀ A ∈ H, IsNonempty A) ∧
    (∀ A ∈ H, ∀ B ∈ H, (∃ x : V, x ∈ A ∧ x ∈ B) → A = B) →
    ∃ C : V, ∀ A ∈ H, ∃! x : V, x ∈ C ∧ x ∈ A

@[simp] lemma models_wellOrdering_iff :
    V↓[ℒₛₑₜ] ⊧ Axiom.wellOrdering ↔ HasWellOrdering V := by
  simp [models_iff, Axiom.wellOrdering, HasWellOrdering]

@[simp] lemma models_choice_iff : V↓[ℒₛₑₜ] ⊧ Axiom.choice ↔ HasChoice V := by
  simp [models_iff, Axiom.choice, HasChoice]

@[simp] lemma models_WO_iff : V↓[ℒₛₑₜ] ⊧* 𝗪𝗢 ↔ HasWellOrdering V := by
  simp [WellOrderingPrinciple]

@[simp] lemma models_AC_iff : V↓[ℒₛₑₜ] ⊧* 𝗔𝗖 ↔ HasChoice V := by
  simp [AxiomOfChoice]

lemma hasChoice_of_models_ac [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖] : HasChoice V :=
  models_AC_iff.mp inferInstance

/-- Well-order `⋃ˢ H` and select the least element of each member of `H`. -/
lemma HasWellOrdering.hasChoice (hWO : HasWellOrdering V) : HasChoice V := by
  intro H hH
  obtain ⟨R, hR⟩ := hWO (⋃ˢ H)
  let C : V := sep (⋃ˢ H) (fun x ↦ ∃ A ∈ H, IsLeastOf R A x) (by
    change ℒₛₑₜ-predicate[V] (fun x ↦ ∃ A ∈ H, x ∈ A ∧ ∀ a ∈ A, a = x ∨ ⟨x, a⟩ₖ ∈ R)
    zdef)
  refine ⟨C, fun A hA ↦ ?_⟩
  have hAS : A ⊆ ⋃ˢ H := fun x hx ↦ mem_sUnion_iff.mpr ⟨A, hA, hx⟩
  obtain ⟨x, hx⟩ := hR.2 A hAS (hH.1 A hA)
  refine ⟨x, ⟨mem_sep_iff.mpr ⟨hAS x hx.1, A, hA, hx⟩, hx.1⟩, fun y hy ↦ ?_⟩
  obtain ⟨B, hB, hyLeast⟩ := (mem_sep_iff.mp hy.1).2
  have hBA : B = A := hH.2 B hB A hA ⟨y, hyLeast.1, hy.2⟩
  exact IsLeastOf.unique hR.1 hAS (hBA ▸ hyLeast) hx

/-- The set of nonempty subsets of `X`. -/
noncomputable def nonemptySubsets (X : V) : V :=
  sep (℘ X) (fun A ↦ IsNonempty A) (by zdef)

/-- Disjoint-family AC yields a choice function on all nonempty subsets of `X` via tagged copies. -/
lemma HasChoice.exists_power_choiceFunction (hAC : HasChoice V) (X : V) :
    ∃ c ∈ X ^ nonemptySubsets X, ∀ A : V, A ⊆ X → IsNonempty A → c ‘ A ∈ A := by
  let H : V := nonemptySubsets X
  let T : V := sep (℘ (H ×ˢ X)) (fun Z ↦ ∃ A ∈ H, Z = ({A} : V) ×ˢ A) (by zdef)
  have hTag : ∀ A ∈ H, ({A} : V) ×ˢ A ∈ T := fun A hA ↦ by
    refine mem_sep_iff.mpr ⟨mem_power_iff.mpr fun p hp ↦ ?_, A, hA, rfl⟩
    obtain ⟨B, hB, x, hx, rfl⟩ := mem_prod_iff.mp hp
    rw [mem_singleton_iff.mp hB]
    exact kpair_mem_iff.mpr ⟨hA, mem_power_iff.mp (mem_sep_iff.mp hA).1 x hx⟩
  have hNonempty : ∀ Z ∈ T, IsNonempty Z := fun Z hZ ↦ by
    obtain ⟨A, hA, rfl⟩ := (mem_sep_iff.mp hZ).2
    obtain ⟨x, hx⟩ := (mem_sep_iff.mp hA).2
    exact ⟨⟨A, x⟩ₖ, kpair_mem_iff.mpr ⟨mem_singleton_iff.mpr rfl, hx⟩⟩
  have hDisjoint : ∀ Z ∈ T, ∀ W ∈ T, (∃ p : V, p ∈ Z ∧ p ∈ W) → Z = W := by
    intro Z hZ W hW ⟨p, hpA, hpB⟩
    obtain ⟨A, _, rfl⟩ := (mem_sep_iff.mp hZ).2
    obtain ⟨B, _, rfl⟩ := (mem_sep_iff.mp hW).2
    obtain ⟨a, ha, x, _, rfl⟩ := mem_prod_iff.mp hpA
    have haA := mem_singleton_iff.mp ha
    have haB := mem_singleton_iff.mp (kpair_mem_iff.mp hpB).1
    rw [← haA, ← haB]
  obtain ⟨C, hC⟩ := hAC T ⟨hNonempty, hDisjoint⟩
  have hcDef : ℒₛₑₜ-predicate[V] (fun p ↦ p ∈ C ∧ kpair.π₂ p ∈ kpair.π₁ p) := by
    clear hTag hNonempty hDisjoint hC T H; zdef
  let c : V := sep (H ×ˢ X) (fun p ↦ p ∈ C ∧ kpair.π₂ p ∈ kpair.π₁ p) hcDef
  have hPair : ∀ A x : V, ⟨A, x⟩ₖ ∈ c ↔ A ∈ H ∧ ⟨A, x⟩ₖ ∈ C ∧ x ∈ A := fun A x ↦ by
    simp only [c, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨fun ⟨⟨hA, _⟩, hpC, hxA⟩ ↦ ⟨hA, hpC, hxA⟩,
      fun ⟨hA, hpC, hxA⟩ ↦ ⟨⟨hA, mem_power_iff.mp (mem_sep_iff.mp hA).1 x hxA⟩, hpC, hxA⟩⟩
  have hc : c ∈ X ^ H := by
    apply mem_function.intro sep_subset
    intro A hA
    obtain ⟨p, hp, hUnique⟩ := hC _ (hTag A hA)
    obtain ⟨B, hB, x, hxA, rfl⟩ := mem_prod_iff.mp hp.2
    have hBA := mem_singleton_iff.mp hB
    subst B
    refine ⟨x, (hPair A x).mpr ⟨hA, hp.1, hxA⟩, fun y hy ↦ ?_⟩
    obtain ⟨_, hBy, hyA⟩ := (hPair A y).mp hy
    exact (kpair_inj (hUnique ⟨A, y⟩ₖ ⟨hBy, kpair_mem_iff.mpr
      ⟨mem_singleton_iff.mpr rfl, hyA⟩⟩)).2
  refine ⟨c, hc, fun A hAX hAne ↦ ?_⟩
  have hA : A ∈ H := mem_sep_iff.mpr ⟨mem_power_iff.mpr hAX, hAne⟩
  obtain ⟨x, _, hAx⟩ := exists_of_mem_function hc A hA
  rw [value_eq_of_kpair_mem hc hAx]
  exact ((hPair A x).mp hAx).2.2

/-- Pulling `∈` back along an injection `X ↪ α` into an ordinal well-orders `X`. -/
lemma isWellOrderable_of_cardLE_ordinal {X α : V} (hα : IsOrdinal α) (h : X ≤# α) :
    IsWellOrderable X := by
  obtain ⟨e, he, heInj⟩ := h
  let R : V := sep (X ×ˢ X) (fun p ↦ e ‘ (kpair.π₁ p) ∈ e ‘ (kpair.π₂ p)) (by zdef)
  have hR : ∀ x y : V, ⟨x, y⟩ₖ ∈ R ↔ x ∈ X ∧ y ∈ X ∧ e ‘ x ∈ e ‘ y := fun x y ↦ by
    simp [R, and_assoc]
  have hVal : ∀ x ∈ X, e ‘ x ∈ α :=
    fun x hx ↦ range_subset_of_mem_function he _ (value_mem_range he hx)
  have hInj : ∀ x ∈ X, ∀ y ∈ X, e ‘ x = e ‘ y → x = y := fun x hx y hy heq ↦ by
    obtain ⟨a, _, hxa⟩ := exists_of_mem_function he x hx
    obtain ⟨b, _, hyb⟩ := exists_of_mem_function he y hy
    have hab : a = b :=
      (value_eq_of_kpair_mem he hxa).symm.trans (heq.trans (value_eq_of_kpair_mem he hyb))
    exact heInj x y a hxa (hab ▸ hyb)
  refine ⟨R, ⟨sep_subset, fun x _ hxx ↦ mem_irrefl _ ((hR x x).mp hxx).2.2,
    fun x hx y _ z hz hxy hyz ↦ (hR x z).mpr ⟨hx, hz,
      (hα.of_mem (hVal z hz)).transitive _ ((hR y z).mp hyz).2.2 _ ((hR x y).mp hxy).2.2⟩,
    fun x hx y hy ↦ ?_⟩, fun A hAX hAne ↦ ?_⟩
  · rcases hα.trichotomy _ (hVal x hx) _ (hVal y hy) with hxy | heq | hyx
    · exact Or.inl ((hR x y).mpr ⟨hx, hy, hxy⟩)
    · exact Or.inr (Or.inl (hInj x hx y hy heq))
    · exact Or.inr (Or.inr ((hR y x).mpr ⟨hy, hx, hyx⟩))
  · let B : V := image e A
    have hBα : B ⊆ α := image_subset_of_mem_function he
    have hBne : IsNonempty B := by
      obtain ⟨x, hx⟩ := hAne
      obtain ⟨y, _, hxy⟩ := exists_of_mem_function he x (hAX x hx)
      exact ⟨y, mem_image_iff.mpr ⟨x, hx, hxy⟩⟩
    have : IsOrdinal α := hα
    obtain ⟨m, hm⟩ := (wellOrderOn_memRelOn (α := α)).2 B hBα hBne
    obtain ⟨x, hx, hxm⟩ := mem_image_iff.mp hm.1
    have hxmVal := value_eq_of_kpair_mem he hxm
    refine ⟨x, hx, fun y hy ↦ ?_⟩
    obtain ⟨z, _, hyz⟩ := exists_of_mem_function he y (hAX y hy)
    have hyzVal := value_eq_of_kpair_mem he hyz
    rcases hm.2 z (mem_image_iff.mpr ⟨y, hy, hyz⟩) with hzm | hmz
    · exact Or.inl (hInj y (hAX y hy) x (hAX x hx) (hyzVal.trans (hzm.trans hxmVal.symm)))
    · exact Or.inr ((hR x y).mpr ⟨hAX x hx, hAX y hy, by
        rw [hxmVal, hyzVal]; exact (kpair_mem_memRelOn_iff.mp hmz).2.2⟩)

section TransfiniteChoice

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Choose the next element of `X` not yet in the range of the partial enumeration `r`. -/
noncomputable def choiceEnumerationStep (c X r : V) : V := c ‘ (X \ range r)

instance choiceEnumerationStep.definable (c X : V) :
    ℒₛₑₜ-function₁[V] (choiceEnumerationStep c X) := by
  unfold choiceEnumerationStep; zdef

private lemma choiceEnumeration_fresh {c X α : V} (hα : IsOrdinal α)
    (hChoice : ∀ A : V, A ⊆ X → IsNonempty A → c ‘ A ∈ A)
    (hNot : ¬ X ⊆ range (Replacement.replAttemptOrEmpty
      (choiceEnumerationStep c X) (choiceEnumerationStep.definable c X) α)) :
    let F := choiceEnumerationStep c X
    let hF := choiceEnumerationStep.definable c X
    Replacement.transfiniteRec F hF α ∈ X ∧
      Replacement.transfiniteRec F hF α ∉ range (Replacement.replAttemptOrEmpty F hF α) := by
  dsimp only
  rw [transfiniteRec_eq_of_isOrdinal _ _ hα]
  have hne : IsNonempty (X \ range (Replacement.replAttemptOrEmpty
      (choiceEnumerationStep c X) (choiceEnumerationStep.definable c X) α)) := by
    by_contra hEmpty
    apply hNot
    intro x hx
    by_contra hxNot
    exact hEmpty ⟨x, mem_sdiff_iff.mpr ⟨hx, hxNot⟩⟩
  exact mem_sdiff_iff.mp (hChoice _ (fun _ hx ↦ (mem_sdiff_iff.mp hx).1) hne)

private lemma choiceEnumeration_injective_before {c X α : V} (hα : IsOrdinal α)
    (hChoice : ∀ A : V, A ⊆ X → IsNonempty A → c ‘ A ∈ A)
    (hBefore : ∀ β ∈ α, ¬ X ⊆ range (Replacement.replAttemptOrEmpty
      (choiceEnumerationStep c X) (choiceEnumerationStep.definable c X) β)) :
    let F := choiceEnumerationStep c X
    let hF := choiceEnumerationStep.definable c X
    ∀ β ∈ α, ∀ γ ∈ α,
      Replacement.transfiniteRec F hF β = Replacement.transfiniteRec F hF γ → β = γ := by
  dsimp only
  let F := choiceEnumerationStep c X
  let hF := choiceEnumerationStep.definable c X
  intro β hβ γ hγ heq
  have hLess : ∀ δ ε : V, δ ∈ α → ε ∈ α → δ ∈ ε →
      Replacement.transfiniteRec F hF δ = Replacement.transfiniteRec F hF ε → False := by
    intro δ ε _ hε hδε hEq
    have hεOrd : IsOrdinal ε := hα.of_mem hε
    have hPair := ((replAttemptOrEmpty_spec F hF hεOrd).2.2 δ hδε
      (Replacement.transfiniteRec F hF δ)).mpr rfl
    exact (choiceEnumeration_fresh hεOrd hChoice (hBefore ε hε)).2
      (hEq ▸ mem_range_of_kpair_mem hPair)
  have : IsOrdinal β := hα.of_mem hβ
  have : IsOrdinal γ := hα.of_mem hγ
  rcases IsOrdinal.mem_trichotomy β γ with hlt | rfl | hgt
  · exact (hLess β γ hβ hγ hlt heq).elim
  · rfl
  · exact (hLess γ β hγ hβ hgt heq.symm).elim

/-- Hartogs' ordinal bounds the transfinite choice enumeration, yielding a bijection `α ≃ X`. -/
lemma exists_ordinal_bijection_of_power_choiceFunction {c X : V}
    (hChoice : ∀ A : V, A ⊆ X → IsNonempty A → c ‘ A ∈ A) :
    ∃ α : V, IsOrdinal α ∧ ∃ f : V, Bijective f α X := by
  let F := choiceEnumerationStep c X
  let hF := choiceEnumerationStep.definable c X
  have hHistDef : ℒₛₑₜ-function₁[V] (Replacement.replAttemptOrEmpty F hF) := by
    unfold Replacement.replAttemptOrEmpty; zdef
  have hExhaust : ∃ θ ∈ hartogs X, X ⊆ range (Replacement.replAttemptOrEmpty F hF θ) := by
    by_contra hNo
    have hBefore : ∀ α ∈ hartogs X, ¬ X ⊆ range (Replacement.replAttemptOrEmpty F hF α) :=
      fun α hα hSub ↦ hNo ⟨α, hα, hSub⟩
    have hVal : ∀ α ∈ hartogs X, Replacement.transfiniteRec F hF α ∈ X := fun α hα ↦
      (choiceEnumeration_fresh ((hartogs_isOrdinal X).of_mem hα) hChoice (hBefore α hα)).1
    let g := graphOfDefinable (hartogs X) X (Replacement.transfiniteRec F hF)
      (Replacement.transfiniteRec_definable hF)
    apply hartogs_not_cardLE X
    refine ⟨g, graphOfDefinable_mem_function _ hVal, fun α β y hαy hβy ↦ ?_⟩
    obtain ⟨hα, _, hEqα⟩ := kpair_mem_graphOfDefinable_iff.mp hαy
    obtain ⟨hβ, _, hEqβ⟩ := kpair_mem_graphOfDefinable_iff.mp hβy
    exact choiceEnumeration_injective_before (hartogs_isOrdinal X) hChoice hBefore
      α hα β hβ (hEqα.symm.trans hEqβ)
  obtain ⟨θ, hθ, hθEx⟩ := hExhaust
  have hP : ℒₛₑₜ-predicate[V] (fun α ↦ X ⊆ range (Replacement.replAttemptOrEmpty F hF α)) := by
    zdef
  obtain ⟨αo, hEx, hLeast⟩ :=
    exists_minimal _ hP ⟨⟨θ, (hartogs_isOrdinal X).of_mem hθ⟩, hθEx⟩
  have hα : IsOrdinal αo.val := αo.ordinal
  have hBefore : ∀ β ∈ αo.val, ¬ X ⊆ range (Replacement.replAttemptOrEmpty F hF β) := by
    intro β hβ hβEx
    have hle : αo ≤ ⟨β, hα.of_mem hβ⟩ := hLeast ⟨β, hα.of_mem hβ⟩ hβEx
    exact mem_irrefl β (Ordinal.le_def.mp hle β hβ)
  let f := Replacement.replAttemptOrEmpty F hF αo.val
  have hSpec := replAttemptOrEmpty_spec F hF hα
  have : IsFunction f := hSpec.1
  have hRange : range f = X := by
    apply subset_antisymm _ hEx
    intro y hy
    obtain ⟨β, hβy⟩ := mem_range_iff.mp hy
    have hβ : β ∈ αo.val := hSpec.2.1 ▸ mem_domain_of_kpair_mem hβy
    rw [(hSpec.2.2 β hβ y).mp hβy]
    exact (choiceEnumeration_fresh (hα.of_mem hβ) hChoice (hBefore β hβ)).1
  have hf : f ∈ X ^ αo.val := by rw [← hRange, ← hSpec.2.1]; exact IsFunction.mem_function f
  refine ⟨αo.val, hα, f, hf, fun β γ y hβy hγy ↦ ?_, hRange⟩
  have hβ := (mem_of_mem_functions hf hβy).1
  have hγ := (mem_of_mem_functions hf hγy).1
  exact choiceEnumeration_injective_before hα hChoice hBefore β hβ γ hγ
    (((hSpec.2.2 β hβ y).mp hβy).symm.trans ((hSpec.2.2 γ hγ y).mp hγy))

/-- **Well-ordering theorem**: over `ZF`, AC implies every set is well-orderable. -/
lemma HasChoice.hasWellOrdering (hAC : HasChoice V) : HasWellOrdering V := fun X ↦ by
  obtain ⟨c, _, hc⟩ := hAC.exists_power_choiceFunction X
  obtain ⟨α, hα, f, hf⟩ := exists_ordinal_bijection_of_power_choiceFunction hc
  exact isWellOrderable_of_cardLE_ordinal hα ⟨inverse f, hf.symm.1, hf.symm.2.1⟩

theorem hasChoice_iff_hasWellOrdering : HasChoice V ↔ HasWellOrdering V :=
  ⟨HasChoice.hasWellOrdering, HasWellOrdering.hasChoice⟩

theorem models_choice_iff_wellOrdering :
    V↓[ℒₛₑₜ] ⊧ Axiom.choice ↔ V↓[ℒₛₑₜ] ⊧ Axiom.wellOrdering := by
  rw [models_choice_iff, models_wellOrdering_iff]
  exact hasChoice_iff_hasWellOrdering

lemma wellOrderable_of_choice [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖] (X : V) : IsWellOrderable X :=
  hasChoice_of_models_ac.hasWellOrdering X

end TransfiniteChoice

theorem models_zfc_iff_zfwo : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 ↔ V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗪𝗢 := by
  rw [ZermeloFraenkelChoice, ZermeloFraenkelWellOrdering,
    Semantics.ModelsSet.union_iff (T := 𝗭𝗙) (U := 𝗔𝗖),
    Semantics.ModelsSet.union_iff (T := 𝗭𝗙) (U := 𝗪𝗢), models_AC_iff, models_WO_iff]
  constructor
  · rintro ⟨hZF, hAC⟩
    have : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hZF
    exact ⟨hZF, hAC.hasWellOrdering⟩
  · rintro ⟨hZF, hWO⟩
    exact ⟨hZF, hWO.hasChoice⟩

end WellOrdering

/-! ### Partial orders and Zorn's lemma -/

section Zorn

/-- A set-coded reflexive partial order `R` on a carrier `X`. -/
def IsPartialOrderOn.dfn : SetTheorySemisentence 2 := f“R X.
  R ⊆ !prod.dfn X X ∧
  (∀ x ∈ X, !kpair.dfn x x ∈ R) ∧
  (∀ x ∈ X, ∀ y ∈ X, !kpair.dfn x y ∈ R → !kpair.dfn y x ∈ R → x = y) ∧
  (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X,
    !kpair.dfn x y ∈ R → !kpair.dfn y z ∈ R → !kpair.dfn x z ∈ R)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

def IsPartialOrderOn (R X : V) : Prop :=
  R ⊆ X ×ˢ X ∧ (∀ x ∈ X, ⟨x, x⟩ₖ ∈ R) ∧
    (∀ x ∈ X, ∀ y ∈ X, ⟨x, y⟩ₖ ∈ R → ⟨y, x⟩ₖ ∈ R → x = y) ∧
    (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ⟨x, y⟩ₖ ∈ R → ⟨y, z⟩ₖ ∈ R → ⟨x, z⟩ₖ ∈ R)

instance IsPartialOrderOn.defined :
    ℒₛₑₜ-relation[V] IsPartialOrderOn via IsPartialOrderOn.dfn :=
  ⟨fun v ↦ by simp [IsPartialOrderOn.dfn, IsPartialOrderOn]⟩

instance IsPartialOrderOn.definable : ℒₛₑₜ-relation[V] IsPartialOrderOn :=
  IsPartialOrderOn.defined.to_definable

/-- `C` is a chain (totally ordered subset) in `(X, R)`. -/
def IsChainOn (R X C : V) : Prop :=
  C ⊆ X ∧ ∀ x ∈ C, ∀ y ∈ C, ⟨x, y⟩ₖ ∈ R ∨ ⟨y, x⟩ₖ ∈ R

def IsChainOn.dfn : SetTheorySemisentence 3 := f“R X C.
  C ⊆ X ∧ ∀ x ∈ C, ∀ y ∈ C, !kpair.dfn x y ∈ R ∨ !kpair.dfn y x ∈ R”

instance IsChainOn.defined : ℒₛₑₜ-relation₃[V] IsChainOn via IsChainOn.dfn :=
  ⟨fun v ↦ by simp [IsChainOn.dfn, IsChainOn]⟩

instance IsChainOn.definable : ℒₛₑₜ-relation₃[V] IsChainOn := IsChainOn.defined.to_definable

/-- `m` is a maximal element of `(X, R)`. -/
def IsMaximalOn (R X m : V) : Prop := m ∈ X ∧ ∀ x ∈ X, ⟨m, x⟩ₖ ∈ R → x = m

def IsMaximalOn.dfn : SetTheorySemisentence 3 := f“R X m.
  m ∈ X ∧ ∀ x ∈ X, !kpair.dfn m x ∈ R → x = m”

instance IsMaximalOn.defined : ℒₛₑₜ-relation₃[V] IsMaximalOn via IsMaximalOn.dfn :=
  ⟨fun v ↦ by simp [IsMaximalOn.dfn, IsMaximalOn]⟩

instance IsMaximalOn.definable : ℒₛₑₜ-relation₃[V] IsMaximalOn :=
  IsMaximalOn.defined.to_definable

/-- Zorn's lemma sentence in `ℒₛₑₜ`. Including the empty chain ensures the carrier is nonempty. -/
def Axiom.zorn : SetTheorySentence := f“∀ X, ∀ R, !IsPartialOrderOn.dfn R X →
  (∀ C, !IsChainOn.dfn R X C → ∃ u ∈ X, ∀ x ∈ C, !kpair.dfn x u ∈ R) →
  ∃ m, !IsMaximalOn.dfn R X m”

def ZornPrinciple : SetTheory := {Axiom.zorn}

notation "𝗭𝗟" => ZornPrinciple

abbrev ZermeloFraenkelZorn : SetTheory := 𝗭𝗙 ∪ 𝗭𝗟

notation "𝗭𝗙𝗭𝗟" => ZermeloFraenkelZorn

instance : 𝗭𝗙 ⪯ 𝗭𝗙𝗭𝗟 := inferInstance
instance : 𝗭𝗟 ⪯ 𝗭𝗙𝗭𝗟 := inferInstance
instance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙𝗭𝗟 :=
  let : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙 := inferInstance
  Entailment.WeakerThan.trans this inferInstance

/-- Semantic form of Zorn's lemma in a model of `Z`. -/
def HasZorn (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] : Prop :=
  ∀ X R : V, IsPartialOrderOn R X →
    (∀ C : V, IsChainOn R X C → ∃ u ∈ X, ∀ x ∈ C, ⟨x, u⟩ₖ ∈ R) →
    ∃ m : V, IsMaximalOn R X m

@[simp] lemma models_zorn_iff : V↓[ℒₛₑₜ] ⊧ Axiom.zorn ↔ HasZorn V := by
  simp [models_iff, Axiom.zorn, HasZorn]

@[simp] lemma models_ZL_iff : V↓[ℒₛₑₜ] ⊧* 𝗭𝗟 ↔ HasZorn V := by
  simp [ZornPrinciple]

/-- Points in `X` strictly above every element of `C`. -/
noncomputable def strictUpperBounds (R X C : V) : V :=
  sep X (fun u ↦ ∀ x ∈ C, ⟨x, u⟩ₖ ∈ R ∧ x ≠ u) (by zdef)

def strictUpperBounds.dfn : SetTheorySemisentence 4 := f“U R X C.
  ∀ u, u ∈ U ↔ u ∈ X ∧ ∀ x ∈ C, !kpair.dfn x u ∈ R ∧ x ≠ u”

instance strictUpperBounds.defined :
    ℒₛₑₜ-function₃[V] strictUpperBounds via strictUpperBounds.dfn :=
  ⟨fun v ↦ by simp [strictUpperBounds.dfn, strictUpperBounds]; simp only [mem_ext_iff, mem_sep_iff]⟩

instance strictUpperBounds.definable : ℒₛₑₜ-function₃[V] strictUpperBounds :=
  strictUpperBounds.defined.to_definable

lemma strictUpperBounds_nonempty {R X C : V} (hR : IsPartialOrderOn R X)
    (hBound : ∀ D : V, IsChainOn R X D → ∃ u ∈ X, ∀ x ∈ D, ⟨x, u⟩ₖ ∈ R)
    (hNo : ¬ ∃ m : V, IsMaximalOn R X m) (hC : IsChainOn R X C) :
    IsNonempty (strictUpperBounds R X C) := by
  obtain ⟨u, hu, hUpper⟩ := hBound C hC
  have hNext : ∃ v ∈ X, ⟨u, v⟩ₖ ∈ R ∧ v ≠ u := by
    by_contra hn
    apply hNo
    refine ⟨u, hu, fun v hv huv ↦ ?_⟩
    by_contra hne
    exact hn ⟨v, hv, huv, hne⟩
  obtain ⟨v, hv, huv, hne⟩ := hNext
  refine ⟨v, mem_sep_iff.mpr ⟨hv, fun x hx ↦
    ⟨hR.2.2.2 x (hC.1 x hx) u hu v hv (hUpper x hx) huv,
     fun heq ↦ hne (hR.2.2.1 v hv u hu (heq ▸ hUpper x hx) huv)⟩⟩⟩

section ZornProof

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Choose a strict upper bound of the range of the partial chain `r`. -/
noncomputable def zornStep (c R X r : V) : V := c ‘ (strictUpperBounds R X (range r))

instance zornStep.definable (c R X : V) : ℒₛₑₜ-function₁[V] (zornStep c R X) := by
  unfold zornStep; zdef

private lemma zornValue_strictlyIncreasing {c R X : V}
    (hc : ∀ A : V, A ⊆ X → IsNonempty A → c ‘ A ∈ A)
    (hR : IsPartialOrderOn R X)
    (hBound : ∀ C : V, IsChainOn R X C → ∃ u ∈ X, ∀ x ∈ C, ⟨x, u⟩ₖ ∈ R)
    (hNo : ¬ ∃ m : V, IsMaximalOn R X m) :
    let F := zornStep c R X
    let hF := zornStep.definable c R X
    ∀ α : Ordinal V, Replacement.transfiniteRec F hF α.val ∈ X ∧
      ∀ β ∈ α.val, ⟨Replacement.transfiniteRec F hF β, Replacement.transfiniteRec F hF α.val⟩ₖ ∈ R ∧
        Replacement.transfiniteRec F hF β ≠ Replacement.transfiniteRec F hF α.val := by
  dsimp only
  let F := zornStep c R X
  let hF := zornStep.definable c R X
  have hRecDef : ℒₛₑₜ-function₁[V] (Replacement.transfiniteRec F hF) :=
    Replacement.transfiniteRec_definable hF
  apply transfinite_induction (P := fun α ↦ Replacement.transfiniteRec F hF α ∈ X ∧
    ∀ β ∈ α, ⟨Replacement.transfiniteRec F hF β, Replacement.transfiniteRec F hF α⟩ₖ ∈ R ∧
      Replacement.transfiniteRec F hF β ≠ Replacement.transfiniteRec F hF α) (by zdef)
  intro α ih
  have hSpec := replAttemptOrEmpty_spec F hF α.ordinal
  have hRange : ∀ y ∈ range (Replacement.replAttemptOrEmpty F hF α.val),
      ∃ β ∈ α.val, y = Replacement.transfiniteRec F hF β := fun y hy ↦ by
    obtain ⟨β, hβy⟩ := mem_range_iff.mp hy
    have hβ : β ∈ α.val := hSpec.2.1 ▸ mem_domain_of_kpair_mem hβy
    exact ⟨β, hβ, (hSpec.2.2 β hβ y).mp hβy⟩
  have hPrev : ∀ β ∈ α.val, Replacement.transfiniteRec F hF β ∈ X ∧
      ∀ γ ∈ β, ⟨Replacement.transfiniteRec F hF γ, Replacement.transfiniteRec F hF β⟩ₖ ∈ R ∧
        Replacement.transfiniteRec F hF γ ≠ Replacement.transfiniteRec F hF β :=
    fun β hβ ↦ ih ⟨β, α.ordinal.of_mem hβ⟩ (Ordinal.lt_def.mpr hβ)
  have hChain : IsChainOn R X (range (Replacement.replAttemptOrEmpty F hF α.val)) := by
    refine ⟨fun y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
    · obtain ⟨β, hβ, rfl⟩ := hRange y hy; exact (hPrev β hβ).1
    · obtain ⟨β, hβ, rfl⟩ := hRange x hx
      obtain ⟨γ, hγ, rfl⟩ := hRange y hy
      rcases α.ordinal.trichotomy β hβ γ hγ with hlt | rfl | hgt
      · exact Or.inl ((hPrev γ hγ).2 β hlt).1
      · exact Or.inl (hR.2.1 _ (hPrev β hβ).1)
      · exact Or.inr ((hPrev β hβ).2 γ hgt).1
  rw [transfiniteRec_eq_of_isOrdinal F hF α.ordinal]
  have hChosen := mem_sep_iff.mp
    (hc _ sep_subset (strictUpperBounds_nonempty hR hBound hNo hChain))
  exact ⟨hChosen.1, fun β hβ ↦
    hChosen.2 _ (mem_range_of_kpair_mem ((hSpec.2.2 β hβ _).mpr rfl))⟩

/-- **Zorn's lemma** from the axiom of choice in `ZF`. -/
theorem HasChoice.hasZorn (hAC : HasChoice V) : HasZorn V := fun X R hR hBound ↦ by
  by_contra hNo
  obtain ⟨c, _, hc⟩ := hAC.exists_power_choiceFunction X
  let F := zornStep c R X
  let hF := zornStep.definable c R X
  have hInc := zornValue_strictlyIncreasing hc hR hBound hNo
  have hVal : ∀ α ∈ hartogs X, Replacement.transfiniteRec F hF α ∈ X := fun α hα ↦
    (hInc ⟨α, (hartogs_isOrdinal X).of_mem hα⟩).1
  let f := graphOfDefinable (hartogs X) X (Replacement.transfiniteRec F hF)
    (Replacement.transfiniteRec_definable hF)
  apply hartogs_not_cardLE X
  refine ⟨f, graphOfDefinable_mem_function _ hVal, fun α β y hαy hβy ↦ ?_⟩
  obtain ⟨hα, _, hEqα⟩ := kpair_mem_graphOfDefinable_iff.mp hαy
  obtain ⟨hβ, _, hEqβ⟩ := kpair_mem_graphOfDefinable_iff.mp hβy
  have heq := hEqα.symm.trans hEqβ
  rcases (hartogs_isOrdinal X).trichotomy α hα β hβ with hlt | rfl | hgt
  · exact ((hInc ⟨β, (hartogs_isOrdinal X).of_mem hβ⟩).2 α hlt).2 heq |>.elim
  · rfl
  · exact ((hInc ⟨α, (hartogs_isOrdinal X).of_mem hα⟩).2 β hgt).2 heq.symm |>.elim

end ZornProof

/-- The inclusion partial order on a set `P`. -/
noncomputable def inclusionOrder (P : V) : V :=
  sep (P ×ˢ P) (fun p ↦ kpair.π₁ p ⊆ kpair.π₂ p) (by zdef)

@[simp] lemma mem_inclusionOrder {P f g : V} :
    ⟨f, g⟩ₖ ∈ inclusionOrder P ↔ f ∈ P ∧ g ∈ P ∧ f ⊆ g := by
  simp [inclusionOrder, and_assoc]

lemma inclusionOrder_isPartialOrderOn (P : V) : IsPartialOrderOn (inclusionOrder P) P :=
  ⟨sep_subset, fun _ hf ↦ mem_inclusionOrder.mpr ⟨hf, hf, subset_refl _⟩,
   fun _ _ _ _ hfg hgf ↦
     subset_antisymm (mem_inclusionOrder.mp hfg).2.2 (mem_inclusionOrder.mp hgf).2.2,
   fun _ hf _ _ _ hk hfg hgk ↦ mem_inclusionOrder.mpr ⟨hf, hk,
     subset_trans (mem_inclusionOrder.mp hfg).2.2 (mem_inclusionOrder.mp hgk).2.2⟩⟩

section PartialInjections

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The set of all injections from ordinals below `hartogs X` into `X`. -/
noncomputable def partialOrdinalInjections (X : V) : V :=
  sep (℘ (hartogs X ×ˢ X)) (fun f ↦ IsFunction f ∧ Injective f ∧ IsOrdinal (domain f)) (by zdef)

@[simp] lemma mem_partialOrdinalInjections {X f : V} :
    f ∈ partialOrdinalInjections X ↔
      f ⊆ hartogs X ×ˢ X ∧ IsFunction f ∧ Injective f ∧ IsOrdinal (domain f) := by
  simp [partialOrdinalInjections]

lemma partialOrdinalInjections_mem_function {X f : V} (hf : f ∈ partialOrdinalInjections X) :
    f ∈ X ^ domain f := by
  obtain ⟨hSub, hFun, _⟩ := mem_partialOrdinalInjections.mp hf
  have := hFun
  exact mem_function_of_mem_function_of_subset (IsFunction.mem_function f)
    (range_subset_of_subset_prod hSub)

lemma partialOrdinalInjections_domain_lt {X f : V} (hf : f ∈ partialOrdinalInjections X) :
    domain f ∈ hartogs X := by
  have h := mem_partialOrdinalInjections.mp hf
  have : IsOrdinal (domain f) := h.2.2.2
  have : IsOrdinal (hartogs X) := hartogs_isOrdinal X
  rcases IsOrdinal.subset_iff.mp (domain_subset_of_subset_prod h.1) with heq | hlt
  · exact (hartogs_not_cardLE X
      (heq ▸ ⟨f, partialOrdinalInjections_mem_function hf, h.2.2.1⟩)).elim
  · exact hlt

lemma partialOrdinalInjections_sUnion {X C : V}
    (hC : IsChainOn (inclusionOrder (partialOrdinalInjections X))
      (partialOrdinalInjections X) C) :
    ⋃ˢ C ∈ partialOrdinalInjections X := by
  have hEach := fun f hf ↦ mem_partialOrdinalInjections.mp (hC.1 f hf)
  have hCompare : ∀ f ∈ C, ∀ g ∈ C, f ⊆ g ∨ g ⊆ f := fun f hf g hg ↦
    (hC.2 f hf g hg).imp (fun h ↦ (mem_inclusionOrder.mp h).2.2)
      (fun h ↦ (mem_inclusionOrder.mp h).2.2)
  have hSub : ⋃ˢ C ⊆ hartogs X ×ˢ X := fun p hp ↦ by
    obtain ⟨f, hf, hpf⟩ := mem_sUnion_iff.mp hp
    exact (hEach f hf).1 p hpf
  have hFun : IsFunction (⋃ˢ C) := by
    apply IsFunction.sUnion_of_coherent (fun f hf ↦ (hEach f hf).2.1)
    intro f hf g hg x y z hxy hxz
    rcases hCompare f hf g hg with hfg | hgf
    · have := (hEach g hg).2.1; exact IsFunction.unique (hfg _ hxy) hxz
    · have := (hEach f hf).2.1; exact IsFunction.unique hxy (hgf _ hxz)
  have hInj : Injective (⋃ˢ C) := fun x y z hxz hyz ↦ by
    obtain ⟨f, hf, hxf⟩ := mem_sUnion_iff.mp hxz
    obtain ⟨g, hg, hyg⟩ := mem_sUnion_iff.mp hyz
    rcases hCompare f hf g hg with hfg | hgf
    · exact (hEach g hg).2.2.1 x y z (hfg _ hxf) hyg
    · exact (hEach f hf).2.2.1 x y z hxf (hgf _ hyg)
  have hOrd : IsOrdinal (domain (⋃ˢ C)) :=
    { transitive := fun β hβ γ hγ ↦ by
        obtain ⟨y, hβy⟩ := mem_domain_iff.mp hβ
        obtain ⟨f, hf, hβf⟩ := mem_sUnion_iff.mp hβy
        have hγf := (hEach f hf).2.2.2.transitive β (mem_domain_of_kpair_mem hβf) γ hγ
        obtain ⟨z, hγz⟩ := mem_domain_iff.mp hγf
        exact mem_domain_of_kpair_mem (mem_sUnion_iff.mpr ⟨f, hf, hγz⟩)
      trichotomy := fun β hβ γ hγ ↦
        (hartogs_isOrdinal X).trichotomy β (domain_subset_of_subset_prod hSub β hβ)
          γ (domain_subset_of_subset_prod hSub γ hγ) }
  exact mem_partialOrdinalInjections.mpr ⟨hSub, hFun, hInj, hOrd⟩

lemma partialOrdinalInjections_extend {X f x : V} (hf : f ∈ partialOrdinalInjections X)
    (hx : x ∈ X) (hxNot : x ∉ range f) :
    insert ⟨domain f, x⟩ₖ f ∈ partialOrdinalInjections X := by
  have h := mem_partialOrdinalInjections.mp hf
  have : IsFunction f := h.2.1
  have : IsOrdinal (domain f) := h.2.2.2
  refine mem_partialOrdinalInjections.mpr
    ⟨fun p hp ↦ ?_, IsFunction.insert f (domain f) x (mem_irrefl _), fun a b y hay hby ↦ ?_, ?_⟩
  · rcases mem_insert.mp hp with rfl | hp
    · exact kpair_mem_iff.mpr ⟨partialOrdinalInjections_domain_lt hf, hx⟩
    · exact h.1 p hp
  · rcases mem_insert.mp hay with he | hayOld
    · rcases kpair_inj he with ⟨rfl, rfl⟩
      rcases mem_insert.mp hby with he | hby
      · exact (kpair_inj he).1.symm
      · exact (hxNot (mem_range_of_kpair_mem hby)).elim
    · rcases mem_insert.mp hby with he | hbyOld
      · rcases kpair_inj he with ⟨rfl, rfl⟩
        exact (hxNot (mem_range_of_kpair_mem hayOld)).elim
      · exact h.2.2.1 a b y hayOld hbyOld
  · simpa [domain_insert, succ] using (inferInstanceAs (IsOrdinal (succ (domain f))))

/-- Zorn's lemma implies the well-ordering principle via maximal partial ordinal injections. -/
theorem HasZorn.hasWellOrdering (hZ : HasZorn V) : HasWellOrdering V := fun X ↦ by
  let P := partialOrdinalInjections X
  obtain ⟨f, hf, hMax⟩ := hZ P (inclusionOrder P) (inclusionOrder_isPartialOrderOn P) fun C hC ↦
    ⟨⋃ˢ C, partialOrdinalInjections_sUnion hC, fun g hg ↦
      mem_inclusionOrder.mpr ⟨hC.1 g hg, partialOrdinalInjections_sUnion hC,
        subset_sUnion_of_mem hg⟩⟩
  have hRange : range f = X := by
    apply subset_antisymm (range_subset_of_subset_prod (mem_partialOrdinalInjections.mp hf).1)
    intro x hx
    by_contra hxNot
    have hg := partialOrdinalInjections_extend hf hx hxNot
    have heq := hMax _ hg (mem_inclusionOrder.mpr ⟨hf, hg, by simp⟩)
    have hp : ⟨domain f, x⟩ₖ ∈ insert ⟨domain f, x⟩ₖ f := mem_insert.mpr (Or.inl rfl)
    rw [heq] at hp
    exact hxNot (mem_range_of_kpair_mem hp)
  have hBij : Bijective f (domain f) X :=
    ⟨partialOrdinalInjections_mem_function hf, (mem_partialOrdinalInjections.mp hf).2.2.1, hRange⟩
  exact isWellOrderable_of_cardLE_ordinal (mem_partialOrdinalInjections.mp hf).2.2.2
    ⟨inverse f, hBij.symm.1, hBij.symm.2.1⟩

theorem hasChoice_iff_hasZorn : HasChoice V ↔ HasZorn V :=
  ⟨HasChoice.hasZorn, fun h ↦ h.hasWellOrdering.hasChoice⟩

theorem hasZorn_iff_hasWellOrdering : HasZorn V ↔ HasWellOrdering V :=
  ⟨HasZorn.hasWellOrdering, fun h ↦ h.hasChoice.hasZorn⟩

theorem models_choice_iff_zorn : V↓[ℒₛₑₜ] ⊧ Axiom.choice ↔ V↓[ℒₛₑₜ] ⊧ Axiom.zorn := by
  rw [models_choice_iff, models_zorn_iff]
  exact hasChoice_iff_hasZorn

theorem models_zorn_iff_wellOrdering :
    V↓[ℒₛₑₜ] ⊧ Axiom.zorn ↔ V↓[ℒₛₑₜ] ⊧ Axiom.wellOrdering := by
  rw [models_zorn_iff, models_wellOrdering_iff]
  exact hasZorn_iff_hasWellOrdering

lemma zorn_of_choice [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖] {X R : V} (hR : IsPartialOrderOn R X)
    (hBound : ∀ C : V, IsChainOn R X C → ∃ u ∈ X, ∀ x ∈ C, ⟨x, u⟩ₖ ∈ R) :
    ∃ m : V, IsMaximalOn R X m :=
  hasChoice_of_models_ac.hasZorn X R hR hBound

lemma wellOrderable_of_zorn [V↓[ℒₛₑₜ] ⊧* 𝗭𝗟] (X : V) : IsWellOrderable X :=
  (models_ZL_iff.mp inferInstance).hasWellOrdering X

end PartialInjections

theorem models_zfc_iff_zfzl : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 ↔ V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗭𝗟 := by
  rw [ZermeloFraenkelChoice, ZermeloFraenkelZorn,
    Semantics.ModelsSet.union_iff (T := 𝗭𝗙) (U := 𝗔𝗖),
    Semantics.ModelsSet.union_iff (T := 𝗭𝗙) (U := 𝗭𝗟), models_AC_iff, models_ZL_iff]
  constructor
  · rintro ⟨hZF, hAC⟩
    have : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hZF
    exact ⟨hZF, hAC.hasZorn⟩
  · rintro ⟨hZF, hZ⟩
    have : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hZF
    exact ⟨hZF, hZ.hasWellOrdering.hasChoice⟩

end Zorn

end FFL.FirstOrder.SetTheory
