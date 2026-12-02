module

public import Foundation.FirstOrder.SetTheory.Choice.Basic
public import Foundation.FirstOrder.SetTheory.Cardinal.Aleph
public import Foundation.FirstOrder.SetTheory.Cardinal.Cofinality
public import Foundation.FirstOrder.SetTheory.Cardinal.Finite

/-!
# Cardinal arithmetic under choice, indexed sums and products, and König's theorem

This file develops cardinal arithmetic with and without the axiom of choice:
- surjections from well-orderable sets, uniform union bounds, and regularity of infinite successor
  cardinals (`hartogs κ` and `aleph (succ α)`) under choice,
- choice-free cardinal exponentiation comparisons (`CardLE.function_base`,
  `function_power_cardLE_power_prod`, `cardinal_function_cardEQ_two_pow_of_le`),
- subsets of prescribed cardinality (`subsetsOfCardinality`, `[X]^K ≋ X^K`),
- indexed cardinal sums (`indexedDisjointUnion`, `indexedCardinalSum`, `sum_eq_cardMul_sup`),
- indexed cardinal products (`indexedProduct`, `indexedCardinalProduct`, `product_cardEQ_power`,
  `indexedProduct_power_cardLE`),
- König's inequality (`konig_inequality`, `HasChoice.indexedCardinalSum_cardLT_product`).

## References

- [Jec03, Chapter 5]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Surjections, well-orderable cardinality, and union bounds -/

section Surjections

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- A surjection from a well-ordered set has an injective right inverse picking the `R`-least
element of each fiber. -/
lemma IsWellOrderOn.cardLE_of_surjective {R f X Y : V} (hR : IsWellOrderOn R X)
    (hf : f ∈ Y ^ X) (hOnto : range f = Y) : Y ≤# X := by
  let g : V := sep (Y ×ˢ X) (fun p ↦ ⟨kpair.π₂ p, kpair.π₁ p⟩ₖ ∈ f ∧
    ∀ z ∈ X, ⟨z, kpair.π₁ p⟩ₖ ∈ f → z = kpair.π₂ p ∨ ⟨kpair.π₂ p, z⟩ₖ ∈ R) (by zdef)
  have hPair : ∀ y x : V, ⟨y, x⟩ₖ ∈ g ↔ y ∈ Y ∧ x ∈ X ∧ ⟨x, y⟩ₖ ∈ f ∧
      ∀ z ∈ X, ⟨z, y⟩ₖ ∈ f → z = x ∨ ⟨x, z⟩ₖ ∈ R := fun y x ↦ by
    simp [g, and_assoc]
  have hg : g ∈ X ^ Y := by
    apply mem_function.intro sep_subset
    intro y hy
    let A : V := sep X (fun x ↦ ⟨x, y⟩ₖ ∈ f) (by zdef)
    have hA : IsNonempty A := by
      obtain ⟨x, hxy⟩ := mem_range_iff.mp (hOnto.symm ▸ hy)
      exact ⟨x, mem_sep_iff.mpr ⟨(mem_of_mem_functions hf hxy).1, hxy⟩⟩
    obtain ⟨x, hx⟩ := hR.2 A sep_subset hA
    have hxSpec := mem_sep_iff.mp hx.1
    refine ⟨x, (hPair y x).mpr ⟨hy, hxSpec.1, hxSpec.2,
      fun z hz hzy ↦ hx.2 z (mem_sep_iff.mpr ⟨hz, hzy⟩)⟩, fun z hz ↦ ?_⟩
    have hzSpec := (hPair y z).mp hz
    exact IsLeastOf.unique hR.1 (show A ⊆ X from sep_subset)
      ⟨mem_sep_iff.mpr ⟨hzSpec.2.1, hzSpec.2.2.1⟩,
       fun a ha ↦ hzSpec.2.2.2 a (mem_sep_iff.mp ha).1 (mem_sep_iff.mp ha).2⟩ hx
  refine ⟨g, hg, fun y z x hyx hzx ↦ ?_⟩
  have : IsFunction f := IsFunction.of_mem hf
  exact IsFunction.unique ((hPair y x).mp hyx).2.2.1 ((hPair z x).mp hzx).2.2.1

lemma HasWellOrdering.cardLE_of_surjective (hWO : HasWellOrdering V)
    {f X Y : V} (hf : f ∈ Y ^ X) (hOnto : range f = Y) : Y ≤# X := by
  obtain ⟨R, hR⟩ := hWO X
  exact hR.cardLE_of_surjective hf hOnto

lemma CardLE.prod {X X' Y Y' : V} (hX : X ≤# X') (hY : Y ≤# Y') :
    X ×ˢ Y ≤# X' ×ˢ Y' := by
  obtain ⟨f, hf, hfInj⟩ := hX
  obtain ⟨g, hg, hgInj⟩ := hY
  have hXE : X ≋ range f := CardEQ.of_bijective
    ⟨mem_function_range_of_mem_function hf, hfInj, rfl⟩
  have hYE : Y ≋ range g := CardEQ.of_bijective
    ⟨mem_function_range_of_mem_function hg, hgInj, rfl⟩
  exact (hXE.prod hYE).le.trans (cardLE_of_subset (prod_subset_prod_of_subset
    (range_subset_of_mem_function hf) (range_subset_of_mem_function hg)))

lemma cardLT_iff_mem_of_isCardinal {κ μ : V} (hκ : IsCardinal κ) (hμ : IsCardinal μ) :
    κ <# μ ↔ κ ∈ μ := by
  constructor
  · intro h
    have hSub := (cardLE_iff_subset_of_isCardinal hκ hμ).mp h.1
    have : IsOrdinal κ := hκ.1
    have : IsOrdinal μ := hμ.1
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hMem
    · exact (h.2 (hEq ▸ CardLE.refl κ)).elim
    · exact hMem
  · intro hMem
    have hSub := cardLE_of_subset (hμ.1.transitive _ hMem)
    exact ⟨hSub, fun hBack ↦ hμ.2 κ hMem ⟨hSub, hBack⟩⟩

/-- The set of all injections from `A` into `K`. -/
noncomputable def injectionCandidates (K A : V) : V :=
  sep (K ^ A) (fun f ↦ Injective f) (by zdef)

def injectionCandidates.dfn : SetTheorySemisentence 3 :=
  f“C K A. ∀ f, f ∈ C ↔ f ∈ !function.dfn K A ∧ !Injective.dfn f”

instance injectionCandidates.defined :
    ℒₛₑₜ-function₂[V] injectionCandidates via injectionCandidates.dfn :=
  ⟨fun v ↦ by
    simp [injectionCandidates.dfn, injectionCandidates]
    simp only [mem_ext_iff, mem_sep_iff]⟩

instance injectionCandidates.definable : ℒₛₑₜ-function₂[V] injectionCandidates :=
  injectionCandidates.defined.to_definable

/-- One choice function simultaneously selects injections `A ↪ K` for every `A ∈ H`. -/
lemma HasChoice.exists_uniform_injections (hAC : HasChoice V) {H K : V}
    (hBound : ∀ A ∈ H, A ≤# K) :
    ∃ c : V, ∀ A ∈ H, c ‘ (injectionCandidates K A) ∈ K ^ A ∧
      Injective (c ‘ (injectionCandidates K A)) := by
  obtain ⟨c, _, hc⟩ := hAC.exists_power_choiceFunction (℘ ((⋃ˢ H) ×ˢ K))
  refine ⟨c, fun A hA ↦ ?_⟩
  have hSub : injectionCandidates K A ⊆ ℘ ((⋃ˢ H) ×ˢ K) := fun f hf ↦
    mem_power_iff.mpr (subset_trans (subset_prod_of_mem_function (mem_sep_iff.mp hf).1)
      (prod_subset_prod_of_subset (subset_sUnion_of_mem hA) (subset_refl K)))
  have hNe : IsNonempty (injectionCandidates K A) := by
    obtain ⟨f, hf, hInj⟩ := hBound A hA
    exact ⟨f, mem_sep_iff.mpr ⟨hf, hInj⟩⟩
  exact mem_sep_iff.mp (hc _ hSub hNe)

/-- Enumerate `A ∈ H` by inverting its chosen injection `A ↪ K`, padding unused indices by `x₀`. -/
noncomputable def unionEnumerationValue (c K x₀ p : V) : V := by
  classical
  let e := c ‘ (injectionCandidates K (kpair.π₁ p))
  exact if kpair.π₂ p ∈ range e then (inverse e) ‘ (kpair.π₂ p) else x₀

instance unionEnumerationValue.definable (c K x₀ : V) :
    ℒₛₑₜ-function₁[V] (unionEnumerationValue c K x₀) := by
  classical
  change ℒₛₑₜ-relation[V] (fun y p ↦ y = unionEnumerationValue c K x₀ p)
  have hEq : (fun y p ↦ y = unionEnumerationValue c K x₀ p) =
      (fun y p ↦
        (kpair.π₂ p ∈ range (c ‘ (injectionCandidates K (kpair.π₁ p))) ∧
          y = (inverse (c ‘ (injectionCandidates K (kpair.π₁ p)))) ‘ (kpair.π₂ p)) ∨
        (kpair.π₂ p ∉ range (c ‘ (injectionCandidates K (kpair.π₁ p))) ∧ y = x₀)) := by
    funext y p; apply propext; dsimp [unionEnumerationValue]; split <;> simp_all
  rw [hEq]; zdef

lemma HasChoice.exists_union_surjection (hAC : HasChoice V) {H K : V}
    (hBound : ∀ A ∈ H, A ≤# K) (hNe : IsNonempty (⋃ˢ H)) :
    ∃ f ∈ (⋃ˢ H) ^ (H ×ˢ K), range f = ⋃ˢ H := by
  obtain ⟨c, hc⟩ := hAC.exists_uniform_injections hBound
  obtain ⟨x₀, hx₀⟩ := hNe
  let F := unionEnumerationValue c K x₀
  have hValues : ∀ p ∈ H ×ˢ K, F p ∈ ⋃ˢ H := fun p hp ↦ by
    obtain ⟨A, hA, i, _, rfl⟩ := mem_prod_iff.mp hp
    have he := hc A hA
    have hInv := inverse_mem_function he.1 he.2
    by_cases hiR : i ∈ range (c ‘ (injectionCandidates K A))
    · have hv := range_subset_of_mem_function hInv _ (value_mem_range hInv hiR)
      simpa [F, unionEnumerationValue, hiR] using mem_sUnion_iff.mpr ⟨A, hA, hv⟩
    · simpa [F, unionEnumerationValue, hiR] using hx₀
  let f := graphOfDefinable (H ×ˢ K) (⋃ˢ H) F (unionEnumerationValue.definable c K x₀)
  have hf : f ∈ (⋃ˢ H) ^ (H ×ˢ K) := graphOfDefinable_mem_function _ hValues
  refine ⟨f, hf, subset_antisymm (range_subset_of_mem_function hf) fun x hx ↦ ?_⟩
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
  have he := hc A hA
  obtain ⟨i, hi, hxi⟩ := exists_of_mem_function he.1 x hxA
  have hiR := mem_range_of_kpair_mem hxi
  have hInv := inverse_mem_function he.1 he.2
  have hVal := value_eq_of_kpair_mem hInv (kpair_mem_inverse_iff.mpr hxi)
  have hF : F ⟨A, i⟩ₖ = x := by simp [F, unionEnumerationValue, hiR, hVal]
  exact mem_range_of_kpair_mem
    (kpair_mem_graphOfDefinable_iff.mpr ⟨kpair_mem_iff.mpr ⟨hA, hi⟩, hx, hF.symm⟩)

section ZF

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma exists_isCardinal_cardEQ_of_wellOrderOn {R X : V} (hR : IsWellOrderOn R X) :
    ∃ κ, IsCardinal κ ∧ κ ≋ X := by
  obtain ⟨hOrd, f, hfIso⟩ := wellOrderTypeVal_spec R X hR
  obtain ⟨κ, hκ, hκα⟩ := exists_isCardinal_cardEQ_of_isOrdinal hOrd
  exact ⟨κ, hκ, hκα.trans (CardEQ.of_bijective ⟨hfIso.1, hfIso.2.1, hfIso.2.2.1⟩)⟩

lemma exists_isCardinal_cardEQ_of_cardLE {X Y : V} (hXY : X ≤# Y)
    (hY : ∃ κ, IsCardinal κ ∧ κ ≋ Y) : ∃ κ, IsCardinal κ ∧ κ ≋ X := by
  obtain ⟨κ, hκ, hκY⟩ := hY
  obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal hκ.1 (hXY.trans hκY.ge)
  exact exists_isCardinal_cardEQ_of_wellOrderOn hR

lemma HasChoice.cardLE_of_surjective (hAC : HasChoice V)
    {f X Y : V} (hf : f ∈ Y ^ X) (hOnto : range f = Y) : Y ≤# X :=
  hAC.hasWellOrdering.cardLE_of_surjective hf hOnto

lemma HasChoice.range_cardLE (hAC : HasChoice V) {f X Y : V} (hf : f ∈ Y ^ X) :
    range f ≤# X := hAC.cardLE_of_surjective (mem_function_range_of_mem_function hf) rfl

lemma HasChoice.exists_isCardinal_cardEQ (hAC : HasChoice V) (X : V) :
    ∃ κ, IsCardinal κ ∧ κ ≋ X := by
  obtain ⟨R, hR⟩ := hAC.hasWellOrdering X
  exact exists_isCardinal_cardEQ_of_wellOrderOn hR

lemma HasChoice.card_spec (hAC : HasChoice V) (X : V) : IsCardinal (card X) ∧ card X ≋ X :=
  SetTheory.card_spec (hAC.exists_isCardinal_cardEQ X)

lemma HasChoice.card_mono (hAC : HasChoice V) {A B : V} (hAB : A ≤# B) : card A ⊆ card B :=
  (cardLE_iff_card_subset_card (hAC.exists_isCardinal_cardEQ A)
    (hAC.exists_isCardinal_cardEQ B)).mp hAB

lemma HasChoice.card_eq_of_cardEQ (hAC : HasChoice V) {A B : V} (hAB : A ≋ B) :
    card A = card B :=
  subset_antisymm (hAC.card_mono hAB.le) (hAC.card_mono hAB.ge)

lemma HasChoice.sUnion_cardLE_prod (hAC : HasChoice V) {H K : V}
    (hBound : ∀ A ∈ H, A ≤# K) : ⋃ˢ H ≤# H ×ˢ K := by
  by_cases hNe : IsNonempty (⋃ˢ H)
  · obtain ⟨f, hf, hOnto⟩ := hAC.exists_union_surjection hBound hNe
    exact hAC.cardLE_of_surjective hf hOnto
  · have hEmpty : ⋃ˢ H = ∅ := by
      by_contra hn; exact hNe (ne_empty_iff_isNonempty.mp hn)
    rw [hEmpty]; exact cardLE_empty _

lemma HasChoice.sUnion_cardLE_of_bound (hAC : HasChoice V) {H κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hH : H ≤# κ) (hBound : ∀ A ∈ H, A ≤# κ) : ⋃ˢ H ≤# κ :=
  (hAC.sUnion_cardLE_prod hBound).trans ((hH.prod (CardLE.refl κ)).trans
    (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).le)

lemma HasChoice.card_sUnion_subset_cardMul (hAC : HasChoice V) {H κ : V}
    (hκ : IsCardinal κ) (hBound : ∀ A ∈ H, card A ⊆ κ) :
    card (⋃ˢ H) ⊆ cardMul (card H) κ := by
  have hU := hAC.card_spec (⋃ˢ H)
  have hH := hAC.card_spec H
  have : IsOrdinal (card H) := hH.1.1
  have : IsOrdinal κ := hκ.1
  have hM := cardMul_spec_of_isOrdinal (α := card H) (β := κ)
  exact (cardLE_iff_subset_of_isCardinal hU.1 hM.1).mp
    (hU.2.le.trans ((hAC.sUnion_cardLE_prod (K := κ) fun A hA ↦
      (hAC.card_spec A).2.ge.trans (cardLE_of_subset (hBound A hA))).trans
      ((hH.2.ge.prod (CardLE.refl κ)).trans hM.2.ge)))

lemma cardLE_of_mem_hartogs {α X : V} (hα : α ∈ hartogs X) : α ≤# X := by
  by_contra hNo
  exact mem_irrefl α (hartogs_least X α ((hartogs_isOrdinal X).of_mem hα) hNo α hα)

lemma HasChoice.cardLE_of_cardLT_hartogs (hAC : HasChoice V) {A κ : V}
    (hSmall : A <# hartogs κ) : A ≤# κ := by
  have hA := hAC.card_spec A
  by_contra hNo
  have hCardNo : ¬ card A ≤# κ := fun h ↦ hNo (hA.2.ge.trans h)
  exact hSmall.2 ((cardLE_of_subset (hartogs_least κ (card A) hA.1.1 hCardNo)).trans hA.2.le)

lemma HasChoice.not_sUnion_eq_hartogs (hAC : HasChoice V) {H κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hH : H ≤# κ) (hBound : ∀ A ∈ H, A ≤# κ) : ⋃ˢ H ≠ hartogs κ := fun hEq ↦
  hartogs_not_cardLE κ (hEq ▸ hAC.sUnion_cardLE_of_bound hκ hωκ hH hBound)

/-- Every successor of an infinite cardinal is regular under AC. -/
theorem HasChoice.hartogs_isRegular (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) : IsRegular (hartogs κ) := by
  have hθ : IsCardinal (hartogs κ) := hartogs_isCardinal κ
  have hκθ : κ ∈ hartogs κ := self_mem_hartogs_of_isOrdinal hκ.1
  have hωθ : (ω : V) ⊆ hartogs κ := subset_trans hωκ (hθ.1.transitive κ hκθ)
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hθ hωθ
  have hHas := hasSmallCoveringFunction_of_isCardinal_of_ω_subset hθ hωθ
  have hCovEq := coveringNumber_eq_cofinality_of_isCardinal_of_ω_subset hθ hωθ
  have hSub : coveringNumber (hartogs κ) ⊆ hartogs κ := by
    rw [hCovEq]
    exact cofinality_subset hLim
  have : IsOrdinal (hartogs κ) := hθ.1
  have : IsOrdinal (coveringNumber (hartogs κ)) := (coveringNumber_spec hHas).1
  change cofinality (hartogs κ) = hartogs κ
  rw [← hCovEq]
  rcases IsOrdinal.subset_iff.mp hSub with heq | hlt
  · exact heq
  · obtain ⟨f, hf⟩ := (coveringNumber_spec hHas).2.1
    exact (hAC.not_sUnion_eq_hartogs hκ hωκ
      ((hAC.range_cardLE hf.1).trans (cardLE_of_mem_hartogs hlt))
      (fun A hA ↦ hAC.cardLE_of_cardLT_hartogs (hf.2.1 A hA)) hf.2.2).elim

lemma omega_subset_aleph {α : V} (hα : IsOrdinal α) : (ω : V) ⊆ aleph α := by
  have : IsOrdinal α := hα
  rcases IsOrdinal.mem_trichotomy (0 : V) α with hPos | hZero | hNeg
  · have hω : (ω : V) ∈ aleph α := by simpa using aleph_strictMono hPos
    exact aleph_isOrdinal.transitive _ hω
  · rw [← hZero, aleph_zero]
  · rw [zero_def] at hNeg; exact (not_mem_empty hNeg).elim

section ZFC

variable [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖]

lemma cardLE_of_surjective_of_choice {f X Y : V} (hf : f ∈ Y ^ X) (hOnto : range f = Y) :
    Y ≤# X := hasChoice_of_models_ac.cardLE_of_surjective hf hOnto

lemma sUnion_cardLE_prod_of_choice {H K : V} (hBound : ∀ A ∈ H, A ≤# K) :
    ⋃ˢ H ≤# H ×ˢ K := hasChoice_of_models_ac.sUnion_cardLE_prod hBound

theorem isRegular_hartogs_of_choice {κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    IsRegular (hartogs κ) := hasChoice_of_models_ac.hartogs_isRegular hκ hωκ

theorem isRegular_aleph_succ_of_choice {α : V} [hα : IsOrdinal α] :
    IsRegular (aleph (succ α)) := by
  rw [aleph_succ]
  exact isRegular_hartogs_of_choice aleph_isCardinal (omega_subset_aleph hα)

end ZFC

end ZF

end Surjections

/-! ### Choice-free cardinal exponentiation comparisons -/

section Exponentiation

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

def compose.dfn : SetTheorySemisentence 3 :=
  f“C R S. ∀ p, p ∈ C ↔ ∃ x y z, !kpair.dfn x y ∈ R ∧ !kpair.dfn y z ∈ S ∧ p = !kpair.dfn x z”

instance compose.defined : ℒₛₑₜ-function₂[V] compose via compose.dfn :=
  ⟨fun v ↦ by simp [compose.dfn]; simp only [mem_ext_iff, mem_compose_iff, exists_and_left]⟩

instance compose.definable : ℒₛₑₜ-function₂[V] compose := compose.defined.to_definable

/-- Exponentiation is monotone in the base along any injection. -/
lemma CardLE.function_base {A B : V} (h : A ≤# B) (X : V) : A ^ X ≤# B ^ X := by
  obtain ⟨e, he, heInj⟩ := h
  let F := graphOfDefinable (A ^ X) (B ^ X) (fun f ↦ compose f e) (by zdef)
  refine ⟨F, graphOfDefinable_mem_function _ (fun _ hf ↦ compose_function hf he),
    fun f g v hfv hgv ↦ ?_⟩
  obtain ⟨hf, _, hEqf⟩ := kpair_mem_graphOfDefinable_iff.mp hfv
  obtain ⟨hg, _, hEqg⟩ := kpair_mem_graphOfDefinable_iff.mp hgv
  have hEq : compose f e = compose g e := hEqf.symm.trans hEqg
  apply function_ext hf hg
  intro x hx y hy hxy
  obtain ⟨z, _, hyz⟩ := exists_of_mem_function he y hy
  have hxz : ⟨x, z⟩ₖ ∈ compose g e := hEq ▸ kpair_mem_compose_iff.mpr ⟨y, hxy, hyz⟩
  obtain ⟨y', hxy', hy'z⟩ := kpair_mem_compose_iff.mp hxz
  exact (heInj y y' z hyz hy'z).symm ▸ hxy'

/-- Encode a subset-valued function `f : Y → ℘ X` by its membership relation in `Y × X`. -/
noncomputable def membershipCode (X Y f : V) : V :=
  sep (Y ×ˢ X) (fun p ↦ kpair.π₂ p ∈ f ‘ (kpair.π₁ p)) (by zdef)

def membershipCode.dfn : SetTheorySemisentence 4 :=
  f“C X Y f. ∀ p, p ∈ C ↔ p ∈ !prod.dfn Y X ∧ !kpair.π₂.dfn p ∈ !value.dfn f (!kpair.π₁.dfn p)”

instance membershipCode.defined : ℒₛₑₜ-function₃[V] membershipCode via membershipCode.dfn :=
  ⟨fun v ↦ by simp [membershipCode.dfn, membershipCode]; simp only [mem_ext_iff, mem_sep_iff]⟩

instance membershipCode.definable : ℒₛₑₜ-function₃[V] membershipCode :=
  membershipCode.defined.to_definable

@[simp] lemma mem_membershipCode {X Y f y x : V} :
    ⟨y, x⟩ₖ ∈ membershipCode X Y f ↔ y ∈ Y ∧ x ∈ X ∧ x ∈ f ‘ y := by
  simp [membershipCode, and_assoc]

/-- Choice-free currying bound `(℘ X)^Y ≤# ℘ (Y × X)`. -/
lemma function_power_cardLE_power_prod (X Y : V) : (℘ X) ^ Y ≤# ℘ (Y ×ˢ X) := by
  let F := graphOfDefinable ((℘ X) ^ Y) (℘ (Y ×ˢ X)) (membershipCode X Y) (by zdef)
  refine ⟨F, graphOfDefinable_mem_function _ (fun _ _ ↦ mem_power_iff.mpr sep_subset),
    fun f g v hfv hgv ↦ ?_⟩
  obtain ⟨hf, _, hEqf⟩ := kpair_mem_graphOfDefinable_iff.mp hfv
  obtain ⟨hg, _, hEqg⟩ := kpair_mem_graphOfDefinable_iff.mp hgv
  have hEq : membershipCode X Y f = membershipCode X Y g := hEqf.symm.trans hEqg
  have hVal : ∀ y ∈ Y, f ‘ y = g ‘ y := fun y hy ↦ by
    have hfX := mem_power_iff.mp (range_subset_of_mem_function hf _ (value_mem_range hf hy))
    have hgX := mem_power_iff.mp (range_subset_of_mem_function hg _ (value_mem_range hg hy))
    ext x
    exact ⟨fun hx ↦ (mem_membershipCode.mp (hEq ▸ mem_membershipCode.mpr ⟨hy, hfX x hx, hx⟩)).2.2,
      fun hx ↦ (mem_membershipCode.mp (hEq.symm ▸ mem_membershipCode.mpr ⟨hy, hgX x hx, hx⟩)).2.2⟩
  apply function_ext hf hg
  intro y hy A _ hyA
  obtain ⟨B, _, hyB⟩ := exists_of_mem_function hg y hy
  have hAB : A = B := (value_eq_of_kpair_mem hf hyA).symm.trans
    ((hVal y hy).trans (value_eq_of_kpair_mem hg hyB))
  exact hAB.symm ▸ hyB

lemma binary_power_function_cardLE (X Y : V) : ((2 : V) ^ X) ^ Y ≤# (2 : V) ^ (Y ×ˢ X) :=
  ((two_pow_cardEQ_power X).le.function_base Y).trans
    ((function_power_cardLE_power_prod X Y).trans (two_pow_cardEQ_power (Y ×ˢ X)).ge)

lemma function_insert_cardLE_prod (A X x : V) : A ^ insert x X ≤# (A ^ X) ×ˢ A := by
  have hRes : ∀ f ∈ A ^ insert x X, f ↾ X ∈ A ^ X := fun f hf ↦ by
    have : IsFunction f := IsFunction.of_mem hf
    have : IsFunction (f ↾ X) := IsFunction.restrict f X
    have hDom : domain (f ↾ X) = X := by
      rw [domain_restrict_eq, domain_eq_of_mem_function hf]
      ext z; simp only [mem_inter_iff, mem_insert]
      exact ⟨fun h ↦ h.2, fun hz ↦ ⟨Or.inr hz, hz⟩⟩
    have hFun : f ↾ X ∈ range (f ↾ X) ^ X := by
      have h := IsFunction.mem_function (f ↾ X)
      rwa [hDom] at h
    exact mem_function_of_mem_function_of_subset hFun
      (range_subset_of_subset_prod (subset_trans (restrict_subset f X)
        (subset_prod_of_mem_function hf)))
  let F := graphOfDefinable (A ^ insert x X) ((A ^ X) ×ˢ A) (fun f ↦ ⟨f ↾ X, f ‘ x⟩ₖ) (by zdef)
  refine ⟨F, graphOfDefinable_mem_function _ (fun f hf ↦ kpair_mem_iff.mpr
    ⟨hRes f hf, range_subset_of_mem_function hf _ (value_mem_range hf (by simp))⟩),
    fun f g v hfv hgv ↦ ?_⟩
  obtain ⟨hf, _, hEqf⟩ := kpair_mem_graphOfDefinable_iff.mp hfv
  obtain ⟨hg, _, hEqg⟩ := kpair_mem_graphOfDefinable_iff.mp hgv
  have hEq := kpair_inj (hEqf.symm.trans hEqg)
  apply function_ext hf hg
  intro y hy z _ hyz
  rcases mem_insert.mp hy with rfl | hyX
  · obtain ⟨w, _, hyw⟩ := exists_of_mem_function hg y (by simp)
    have hzw := (value_eq_of_kpair_mem hf hyz).symm.trans
      (hEq.2.trans (value_eq_of_kpair_mem hg hyw))
    exact hzw.symm ▸ hyw
  · exact (kpair_mem_restrict_iff.mp (hEq.1 ▸ (kpair_mem_restrict_iff.mpr ⟨hyz, hyX⟩))).1

lemma IsFinite.not_cardLE_of_omega_subset {X κ : V} (hX : IsFinite X)
    (hωκ : (ω : V) ⊆ κ) : ¬ κ ≤# X := by
  obtain ⟨n, hn, hXn⟩ := hX
  have : IsOrdinal n := IsOrdinal.of_mem hn
  intro hκX
  have hSucc : succ n ≤# κ := cardLE_of_subset
    (subset_trans (Ordinal.subset_succ_iff.mpr hn) hωκ)
  exact not_cardLE_succ_of_mem_ω hn ((hSucc.trans hκX).trans hXn.le)

section ZF

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma IsFinite.of_cardLE {X Y : V} (hY : IsFinite Y) (hXY : X ≤# Y) : IsFinite X := by
  obtain ⟨n, hn, hYn⟩ := hY
  exact IsFinite.of_cardLE_mem_ω hn (hXY.trans hYn.le)

/-- Finite powers of a finite base are finite in `ZF`. -/
lemma IsFinite.function_nat {A n : V} (hA : IsFinite A) (hn : n ∈ (ω : V)) :
    IsFinite (A ^ n) := by
  apply naturalNumber_induction (P := fun n ↦ IsFinite (A ^ n)) (by zdef) ?_ ?_ n hn
  · have hZero : A ^ (0 : V) = (1 : V) := by
      ext f
      simp only [mem_function_iff, zero_def, empty_prod, subset_empty_iff_eq_empty,
        not_mem_empty, false_implies, forall_const, and_true, one_def', mem_singleton_iff]
    rw [hZero]
    exact ⟨1, one_mem_ω, CardEQ.refl _⟩
  · intro k _ ih
    exact (ih.prod hA).of_cardLE (function_insert_cardLE_prod A k k)

lemma function_cardLE_two_pow_of_subsets {A B κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hA : A ⊆ κ) (hB : B ⊆ κ) :
    A ^ B ≤# (2 : V) ^ κ :=
  (cardLE_of_subset (function_subset_power_prod B A)).trans
    (((cardLE_of_subset (prod_subset_prod_of_subset hB hA)).trans
      (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).le).power.trans
        (two_pow_cardEQ_power κ).ge)

theorem function_cardEQ_two_pow_of_subset {A κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (h2 : (2 : V) ⊆ A) (hA : A ⊆ κ) :
    A ^ κ ≋ (2 : V) ^ κ :=
  ⟨function_cardLE_two_pow_of_subsets hκ hωκ hA (subset_refl κ),
    cardLE_of_subset (function_subset_function_of_subset h2 κ)⟩

theorem function_cardEQ_two_pow_of_cardLE {A κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (h2 : (2 : V) ≤# A) (hA : A ≤# (2 : V) ^ κ) :
    A ^ κ ≋ (2 : V) ^ κ :=
  ⟨(hA.function_base κ).trans ((binary_power_function_cardLE κ κ).trans
    ((two_pow_cardEQ_power (κ ×ˢ κ)).le.trans
      ((prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).le.power.trans
        (two_pow_cardEQ_power κ).ge))), h2.function_base κ⟩

theorem function_cardLE_two_pow_base {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμκ : μ ⊆ κ) :
    κ ^ μ ≤# (2 : V) ^ κ :=
  function_cardLE_two_pow_of_subsets hκ hωκ (subset_refl κ) hμκ

theorem cardinal_function_cardEQ_two_pow_of_le {κ μ : V}
    (_hκ : IsCardinal κ) (hμ : IsCardinal μ) (h2κ : (2 : V) ⊆ κ) (hκμ : κ ⊆ μ)
    (hInf : (ω : V) ⊆ κ ∨ (ω : V) ⊆ μ) : κ ^ μ ≋ (2 : V) ^ μ :=
  function_cardEQ_two_pow_of_subset hμ (hInf.elim (fun h ↦ subset_trans h hκμ) id) h2κ hκμ

theorem cardinal_function_cardEQ_two_pow_of_le_binary_power {κ μ : V}
    (hκ : IsCardinal κ) (_hμ : IsCardinal μ) (h2κ : (2 : V) ⊆ κ) (hκμ : κ ⊆ μ)
    (hInf : (ω : V) ⊆ κ ∨ (ω : V) ⊆ μ) (hPower : μ ≤# (2 : V) ^ κ) :
    μ ^ κ ≋ (2 : V) ^ κ := by
  have hωμ := hInf.elim (fun h ↦ subset_trans h hκμ) id
  have hωκ : (ω : V) ⊆ κ := by
    have : IsOrdinal κ := hκ.1
    rcases IsOrdinal.mem_trichotomy κ (ω : V) with hFin | hEq | hInf'
    · have h2Fin : IsFinite (2 : V) := ⟨2, two_mem_ω, CardEQ.refl _⟩
      exact ((h2Fin.function_nat hFin).not_cardLE_of_omega_subset hωμ hPower).elim
    · rw [hEq]
    · exact hκ.1.transitive _ hInf'
  exact function_cardEQ_two_pow_of_cardLE hκ hωκ
    (cardLE_of_subset (subset_trans h2κ hκμ)) hPower

theorem cardinal_function_cardLE_two_pow_union {κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ)
    (hInf : (ω : V) ⊆ κ ∨ (ω : V) ⊆ μ) :
    κ ^ μ ≤# (2 : V) ^ (κ ∪ μ) := by
  have : IsOrdinal κ := hκ.1
  have : IsOrdinal μ := hμ.1
  rcases IsOrdinal.subset_or_supset (α := κ) (β := μ) with hκμ | hμκ
  · have hMax : κ ∪ μ = μ := subset_antisymm
      (fun x hx ↦ (mem_union_iff.mp hx).elim (hκμ x) id) (fun _ hx ↦ mem_union_iff.mpr (Or.inr hx))
    rw [hMax]
    exact function_cardLE_two_pow_of_subsets hμ
      (hInf.elim (fun h ↦ subset_trans h hκμ) id) hκμ (subset_refl μ)
  · have hMax : κ ∪ μ = κ := subset_antisymm
      (fun x hx ↦ (mem_union_iff.mp hx).elim id (hμκ x)) (fun _ hx ↦ mem_union_iff.mpr (Or.inl hx))
    rw [hMax]
    exact function_cardLE_two_pow_base hκ
      (hInf.elim id (fun h ↦ subset_trans h hμκ)) hμκ

end ZF

end Exponentiation

/-! ### Subsets of prescribed cardinality `[X]^K` -/

section SizedSubsets

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- The family `[X]^K` of subsets of `X` equinumerous to `K`. -/
noncomputable def subsetsOfCardinality (X K : V) : V :=
  sep (℘ X) (fun A ↦ A ≋ K) (by zdef)

def subsetsOfCardinality.dfn : SetTheorySemisentence 3 :=
  f“S X K. ∀ A, A ∈ S ↔ A ⊆ X ∧ !CardEQ.dfn A K”

instance subsetsOfCardinality.defined :
    ℒₛₑₜ-function₂[V] subsetsOfCardinality via subsetsOfCardinality.dfn :=
  ⟨fun v ↦ by
    simp [subsetsOfCardinality.dfn, subsetsOfCardinality]
    simp only [mem_ext_iff, mem_sep_iff, mem_power_iff]⟩

instance subsetsOfCardinality.definable : ℒₛₑₜ-function₂[V] subsetsOfCardinality :=
  subsetsOfCardinality.defined.to_definable

@[simp] lemma mem_subsetsOfCardinality {X K A : V} :
    A ∈ subsetsOfCardinality X K ↔ A ⊆ X ∧ A ≋ K := by simp [subsetsOfCardinality]

lemma subsetsOfCardinality_subset_power (X K : V) : subsetsOfCardinality X K ⊆ ℘ X := sep_subset

@[simp] lemma subsetsOfCardinality_empty (X : V) : subsetsOfCardinality X ∅ = {∅} := by
  ext A
  simp only [mem_subsetsOfCardinality, mem_singleton_iff]
  constructor
  · rintro ⟨_, hA⟩
    obtain ⟨f, hf, _⟩ := hA.le
    apply subset_empty_iff_eq_empty.mp
    intro a ha
    obtain ⟨y, hy, _⟩ := exists_of_mem_function hf a ha
    exact (not_mem_empty hy).elim
  · rintro rfl; exact ⟨by simp, CardEQ.refl _⟩

lemma isNonempty_subsetsOfCardinality_iff {X K : V} :
    IsNonempty (subsetsOfCardinality X K) ↔ K ≤# X := by
  constructor
  · rintro ⟨A, hA⟩
    have h := mem_subsetsOfCardinality.mp hA
    exact h.2.ge.trans (cardLE_of_subset h.1)
  · rintro ⟨f, hf, hInj⟩
    exact ⟨range f, mem_subsetsOfCardinality.mpr ⟨range_subset_of_mem_function hf,
      (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hf, hInj, rfl⟩).symm⟩⟩

lemma graph_cardEQ_domain_of_mem_function {f K X : V} (hf : f ∈ X ^ K) : f ≋ K := by
  have hValues : ∀ x ∈ K, ⟨x, f ‘ x⟩ₖ ∈ f := fun x hx ↦ by
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf x hx
    simpa [value_eq_of_kpair_mem hf hxy] using hxy
  let g := graphOfDefinable K f (fun x ↦ ⟨x, f ‘ x⟩ₖ) (by zdef)
  have hg : g ∈ f ^ K := graphOfDefinable_mem_function _ hValues
  have hInj : Injective g := fun x y p hxp hyp ↦ by
    obtain ⟨_, _, hEqx⟩ := kpair_mem_graphOfDefinable_iff.mp hxp
    obtain ⟨_, _, hEqy⟩ := kpair_mem_graphOfDefinable_iff.mp hyp
    exact (kpair_inj (hEqx.symm.trans hEqy)).1
  have hRange : range g = f := by
    apply subset_antisymm (range_subset_of_mem_function hg)
    intro p hp
    obtain ⟨x, hx, y, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf p hp)
    exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr
      ⟨hx, hp, by rw [value_eq_of_kpair_mem hf hp]⟩)
  exact (CardEQ.of_bijective ⟨hg, hInj, hRange⟩).symm

lemma function_subset_subsetsOfCardinality (X K : V) :
    X ^ K ⊆ subsetsOfCardinality (K ×ˢ X) K := fun _ hf ↦
  mem_subsetsOfCardinality.mpr ⟨subset_prod_of_mem_function hf,
    graph_cardEQ_domain_of_mem_function hf⟩

lemma image_cardEQ_of_injective {e X Y A : V} (he : e ∈ Y ^ X) (heInj : Injective e)
    (hA : A ⊆ X) : image e A ≋ A := by
  let r := e ↾ A
  have : IsFunction e := IsFunction.of_mem he
  have : IsFunction r := IsFunction.restrict e A
  have hDom : domain r = A := by
    rw [domain_restrict_eq, domain_eq_of_mem_function he]
    ext z; simp only [mem_inter_iff]
    exact ⟨fun h ↦ h.2, fun hz ↦ ⟨hA z hz, hz⟩⟩
  have hRange : range r = image e A := rfl
  have hr : r ∈ image e A ^ A := by
    have h := IsFunction.mem_function r
    rwa [hDom, hRange] at h
  have hInj : Injective r := fun x y z hx hy ↦
    heInj x y z (restrict_subset e A _ hx) (restrict_subset e A _ hy)
  exact (CardEQ.of_bijective ⟨hr, hInj, hRange⟩).symm

lemma CardLE.sizedSubsets {X Y : V} (hXY : X ≤# Y) (K : V) :
    subsetsOfCardinality X K ≤# subsetsOfCardinality Y K := by
  obtain ⟨e, he, heInj⟩ := hXY
  have hValues : ∀ A ∈ subsetsOfCardinality X K, image e A ∈ subsetsOfCardinality Y K :=
    fun A hA ↦ by
      have hAS := mem_subsetsOfCardinality.mp hA
      exact mem_subsetsOfCardinality.mpr ⟨image_subset_of_mem_function he,
        (image_cardEQ_of_injective he heInj hAS.1).trans hAS.2⟩
  let F := graphOfDefinable (subsetsOfCardinality X K) (subsetsOfCardinality Y K)
    (fun A ↦ image e A) (by zdef)
  refine ⟨F, graphOfDefinable_mem_function _ hValues, fun A B C hAC hBC ↦ ?_⟩
  obtain ⟨hA, _, hEqA⟩ := kpair_mem_graphOfDefinable_iff.mp hAC
  obtain ⟨hB, _, hEqB⟩ := kpair_mem_graphOfDefinable_iff.mp hBC
  have hEq : image e A = image e B := hEqA.symm.trans hEqB
  have hSub : ∀ S T : V, S ⊆ X → image e S = image e T → S ⊆ T := fun S T hSX hST x hx ↦ by
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function he x (hSX x hx)
    obtain ⟨z, hz, hzy⟩ := mem_image_iff.mp (hST ▸ mem_image_iff.mpr ⟨x, hx, hxy⟩)
    exact (heInj x z y hxy hzy).symm ▸ hz
  exact subset_antisymm (hSub A B (mem_subsetsOfCardinality.mp hA).1 hEq)
    (hSub B A (mem_subsetsOfCardinality.mp hB).1 hEq.symm)

lemma function_cardLE_subsetsOfCardinality {X K : V} (hProd : K ×ˢ X ≤# X) :
    X ^ K ≤# subsetsOfCardinality X K :=
  (cardLE_of_subset (function_subset_subsetsOfCardinality X K)).trans (hProd.sizedSubsets K)

def Bijective.dfn : SetTheorySemisentence 3 :=
  f“f X Y. f ∈ !function.dfn Y X ∧ !Injective.dfn f ∧ !range.dfn f = Y”

instance Bijective.defined : ℒₛₑₜ-relation₃[V] Bijective via Bijective.dfn :=
  ⟨fun v ↦ by simp [Bijective.dfn, Bijective]⟩

instance Bijective.definable : ℒₛₑₜ-relation₃[V] Bijective := Bijective.defined.to_definable

/-- All bijections from `K` onto `A`, viewed inside `X ^ K`. -/
noncomputable def subsetEnumerations (X K A : V) : V :=
  sep (X ^ K) (fun f ↦ Bijective f K A) (by zdef)

def subsetEnumerations.dfn : SetTheorySemisentence 4 :=
  f“E X K A. ∀ f, f ∈ E ↔ f ∈ !function.dfn X K ∧ !Bijective.dfn f K A”

instance subsetEnumerations.defined :
    ℒₛₑₜ-function₃[V] subsetEnumerations via subsetEnumerations.dfn :=
  ⟨fun v ↦ by
    simp [subsetEnumerations.dfn, subsetEnumerations]
    simp only [mem_ext_iff, mem_sep_iff]⟩

instance subsetEnumerations.definable : ℒₛₑₜ-function₃[V] subsetEnumerations :=
  subsetEnumerations.defined.to_definable

lemma HasChoice.subsetsOfCardinality_cardLE_function (hAC : HasChoice V) (X K : V) :
    subsetsOfCardinality X K ≤# X ^ K := by
  obtain ⟨c, _, hc⟩ := hAC.exists_power_choiceFunction (X ^ K)
  have hChosen : ∀ A ∈ subsetsOfCardinality X K,
      c ‘ (subsetEnumerations X K A) ∈ X ^ K ∧ Bijective (c ‘ (subsetEnumerations X K A)) K A :=
    fun A hA ↦ by
      have hAS := mem_subsetsOfCardinality.mp hA
      have hNe : IsNonempty (subsetEnumerations X K A) := by
        obtain ⟨f, hf⟩ := hAS.2.symm.exists_bijective
        exact ⟨f, mem_sep_iff.mpr ⟨mem_function_of_mem_function_of_subset hf.1 hAS.1, hf⟩⟩
      exact mem_sep_iff.mp (hc _ sep_subset hNe)
  let F := graphOfDefinable (subsetsOfCardinality X K) (X ^ K)
    (fun A ↦ c ‘ (subsetEnumerations X K A)) (by zdef)
  refine ⟨F, graphOfDefinable_mem_function _ (fun A hA ↦ (hChosen A hA).1),
    fun A B f hAf hBf ↦ ?_⟩
  obtain ⟨hA, _, hEqA⟩ := kpair_mem_graphOfDefinable_iff.mp hAf
  obtain ⟨hB, _, hEqB⟩ := kpair_mem_graphOfDefinable_iff.mp hBf
  have hEq := hEqA.symm.trans hEqB
  exact (hChosen A hA).2.2.2.symm.trans ((congrArg range hEq).trans (hChosen B hB).2.2.2)

theorem HasChoice.subsetsOfCardinality_cardEQ_function_of_prod (hAC : HasChoice V)
    {X K : V} (hProd : K ×ˢ X ≤# X) : subsetsOfCardinality X K ≋ X ^ K :=
  ⟨hAC.subsetsOfCardinality_cardLE_function X K, function_cardLE_subsetsOfCardinality hProd⟩

section ZF

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma HasChoice.prod_self_cardEQ_of_infinite (hAC : HasChoice V) {X : V} (hInf : ¬ IsFinite X) :
    (X ×ˢ X) ≋ X := by
  have hCard := hAC.card_spec X
  have : IsOrdinal (card X) := hCard.1.1
  have hω : (ω : V) ⊆ card X := by
    rcases IsOrdinal.mem_trichotomy (card X) (ω : V) with hFin | hEq | hPos
    · exact (hInf ⟨card X, hFin, hCard.2.symm⟩).elim
    · rw [hEq]
    · exact hCard.1.1.transitive _ hPos
  exact (hCard.2.symm.prod hCard.2.symm).trans
    ((prod_cardEQ_self_of_isCardinal_of_ω_subset hCard.1 hω).trans hCard.2)

theorem HasChoice.subsetsOfCardinality_cardEQ_function (hAC : HasChoice V) {X K : V}
    (hInf : ¬ IsFinite X) (hKX : K ≤# X) : subsetsOfCardinality X K ≋ X ^ K :=
  hAC.subsetsOfCardinality_cardEQ_function_of_prod
    ((hKX.prod (CardLE.refl X)).trans (hAC.prod_self_cardEQ_of_infinite hInf).le)

theorem HasChoice.subsetsOfCardinality_cardEQ_function_of_infinite_index (hAC : HasChoice V)
    {X K : V} (hωK : (ω : V) ⊆ K) (hKX : K ≤# X) :
    subsetsOfCardinality X K ≋ X ^ K :=
  hAC.subsetsOfCardinality_cardEQ_function
    (fun hFinite ↦ hFinite.not_cardLE_of_omega_subset hωK hKX) hKX

section ZFC

variable [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖]

theorem subsetsOfCardinality_cardEQ_function_of_choice {X K : V}
    (hInf : ¬ IsFinite X) (hKX : K ≤# X) : subsetsOfCardinality X K ≋ X ^ K :=
  hasChoice_of_models_ac.subsetsOfCardinality_cardEQ_function hInf hKX

theorem subsetsOfCardinality_cardEQ_function_of_infinite_index {X K : V}
    (hωK : (ω : V) ⊆ K) (hKX : K ≤# X) : subsetsOfCardinality X K ≋ X ^ K :=
  hasChoice_of_models_ac.subsetsOfCardinality_cardEQ_function_of_infinite_index hωK hKX

end ZFC

end ZF

end SizedSubsets

/-! ### Indexed cardinal sums -/

section IndexedSums

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- The tagged disjoint union `∑_{i ∈ I} F(i)`. -/
noncomputable def indexedDisjointUnion (F I : V) : V :=
  sep (I ×ˢ (⋃ˢ range F)) (fun p ↦ kpair.π₂ p ∈ F ‘ (kpair.π₁ p)) (by zdef)

def indexedDisjointUnion.dfn : SetTheorySemisentence 3 :=
  f“D F I. ∀ p, p ∈ D ↔ p ∈ !prod.dfn I (!sUnion.dfn (!range.dfn F)) ∧
    !kpair.π₂.dfn p ∈ !value.dfn F (!kpair.π₁.dfn p)”

instance indexedDisjointUnion.defined :
    ℒₛₑₜ-function₂[V] indexedDisjointUnion via indexedDisjointUnion.dfn :=
  ⟨fun v ↦ by
    simp [indexedDisjointUnion.dfn, indexedDisjointUnion]
    simp only [mem_ext_iff, mem_sep_iff]⟩

instance indexedDisjointUnion.definable : ℒₛₑₜ-function₂[V] indexedDisjointUnion :=
  indexedDisjointUnion.defined.to_definable

/-- Cardinal representative of `indexedDisjointUnion F I`. -/
noncomputable def indexedCardinalSum (F I : V) : V := card (indexedDisjointUnion F I)

instance indexedCardinalSum.definable : ℒₛₑₜ-function₂[V] indexedCardinalSum := by
  unfold indexedCardinalSum; zdef

/-- Supremum `⋃ˢ range F` of a family of cardinals. -/
noncomputable def indexedCardinalSup (F : V) : V := ⋃ˢ range F

instance indexedCardinalSup.definable : ℒₛₑₜ-function₁[V] indexedCardinalSup := by
  unfold indexedCardinalSup; zdef

/-- `F` is a function on `I` whose values are all cardinals. -/
def IsCardinalFamilyOn (F I : V) : Prop :=
  IsFunction F ∧ domain F = I ∧ ∀ i ∈ I, IsCardinal (F ‘ i)

instance IsCardinalFamilyOn.definable : ℒₛₑₜ-relation[V] IsCardinalFamilyOn := by
  unfold IsCardinalFamilyOn; zdef

lemma family_mem_function {F I : V} (hF : IsFunction F) (hDom : domain F = I) :
    F ∈ range F ^ I := by
  have := hF
  rw [← hDom]; exact IsFunction.mem_function F

lemma family_value_mem_range {F I i : V} (hF : IsFunction F) (hDom : domain F = I)
    (hi : i ∈ I) : F ‘ i ∈ range F := value_mem_range (family_mem_function hF hDom) hi

lemma mem_indexedDisjointUnion {F I i x : V} (hF : IsFunction F) (hDom : domain F = I) :
    ⟨i, x⟩ₖ ∈ indexedDisjointUnion F I ↔ i ∈ I ∧ x ∈ F ‘ i := by
  simp only [indexedDisjointUnion, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨fun ⟨⟨hi, _⟩, hxF⟩ ↦ ⟨hi, hxF⟩,
    fun ⟨hi, hxF⟩ ↦ ⟨⟨hi, mem_sUnion_iff.mpr ⟨F ‘ i, family_value_mem_range hF hDom hi, hxF⟩⟩, hxF⟩⟩

lemma indexedDisjointUnion_subset_prod (F I : V) :
    indexedDisjointUnion F I ⊆ I ×ˢ indexedCardinalSup F := sep_subset

lemma indexedDisjointUnion_mono {F G I : V}
    (hF : IsFunction F) (hFd : domain F = I) (hG : IsFunction G) (hGd : domain G = I)
    (hSub : ∀ i ∈ I, F ‘ i ⊆ G ‘ i) : indexedDisjointUnion F I ⊆ indexedDisjointUnion G I := by
  intro p hp
  obtain ⟨i, hi, x, _, rfl⟩ := mem_prod_iff.mp (indexedDisjointUnion_subset_prod F I p hp)
  exact (mem_indexedDisjointUnion hG hGd).mpr
    ⟨hi, hSub i hi x ((mem_indexedDisjointUnion hF hFd).mp hp).2⟩

lemma indexedDisjointUnion_eq_prod_of_constant {F I A : V}
    (hF : IsFunction F) (hDom : domain F = I) (hConst : ∀ i ∈ I, F ‘ i = A) :
    indexedDisjointUnion F I = I ×ˢ A := by
  apply subset_antisymm
  · intro p hp
    obtain ⟨i, hi, x, _, rfl⟩ := mem_prod_iff.mp (indexedDisjointUnion_subset_prod F I p hp)
    exact kpair_mem_iff.mpr ⟨hi, hConst i hi ▸ ((mem_indexedDisjointUnion hF hDom).mp hp).2⟩
  · intro p hp
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_prod_iff.mp hp
    exact (mem_indexedDisjointUnion hF hDom).mpr ⟨hi, (hConst i hi).symm ▸ hx⟩

lemma summand_cardLE_indexedDisjointUnion {F I i : V}
    (hF : IsFunction F) (hDom : domain F = I) (hi : i ∈ I) :
    F ‘ i ≤# indexedDisjointUnion F I := by
  let e := graphOfDefinable (F ‘ i) (indexedDisjointUnion F I) (fun x ↦ ⟨i, x⟩ₖ) (by zdef)
  refine ⟨e, graphOfDefinable_mem_function _
    (fun x hx ↦ (mem_indexedDisjointUnion hF hDom).mpr ⟨hi, hx⟩), fun x y p hxp hyp ↦ ?_⟩
  obtain ⟨_, _, hEqx⟩ := kpair_mem_graphOfDefinable_iff.mp hxp
  obtain ⟨_, _, hEqy⟩ := kpair_mem_graphOfDefinable_iff.mp hyp
  exact (kpair_inj (hEqx.symm.trans hEqy)).2

lemma index_cardLE_indexedDisjointUnion {F I a : V}
    (hF : IsFunction F) (hDom : domain F = I) (ha : ∀ i ∈ I, a ∈ F ‘ i) :
    I ≤# indexedDisjointUnion F I := by
  let e := graphOfDefinable I (indexedDisjointUnion F I) (fun i ↦ ⟨i, a⟩ₖ) (by zdef)
  refine ⟨e, graphOfDefinable_mem_function _
    (fun i hi ↦ (mem_indexedDisjointUnion hF hDom).mpr ⟨hi, ha i hi⟩), fun i j p hip hjp ↦ ?_⟩
  obtain ⟨_, _, hEqi⟩ := kpair_mem_graphOfDefinable_iff.mp hip
  obtain ⟨_, _, hEqj⟩ := kpair_mem_graphOfDefinable_iff.mp hjp
  exact (kpair_inj (hEqi.symm.trans hEqj)).1

lemma indexedCardinalSum_spec {F I : V}
    (h : ∃ κ, IsCardinal κ ∧ κ ≋ indexedDisjointUnion F I) :
    IsCardinal (indexedCardinalSum F I) ∧ indexedCardinalSum F I ≋ indexedDisjointUnion F I :=
  card_spec h

lemma IsCardinalFamilyOn.range_isCardinal {F I A : V} (hF : IsCardinalFamilyOn F I)
    (hA : A ∈ range F) : IsCardinal A := by
  obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
  have hi : i ∈ I := hF.2.1 ▸ mem_domain_of_kpair_mem hiA
  rw [← value_eq_of_kpair_mem (family_mem_function hF.1 hF.2.1) hiA]
  exact hF.2.2 i hi

lemma IsCardinalFamilyOn.sup_isCardinal {F I : V} (hF : IsCardinalFamilyOn F I) :
    IsCardinal (indexedCardinalSup F) := isCardinal_sUnion (fun _ hA ↦ hF.range_isCardinal hA)

lemma IsCardinalFamilyOn.value_subset_sup {F I i : V} (hF : IsCardinalFamilyOn F I)
    (hi : i ∈ I) : F ‘ i ⊆ indexedCardinalSup F :=
  subset_sUnion_of_mem (family_value_mem_range hF.1 hF.2.1 hi)

lemma IsCardinalFamilyOn.sup_subset {F I B : V} (hF : IsCardinalFamilyOn F I)
    (hB : ∀ i ∈ I, F ‘ i ⊆ B) : indexedCardinalSup F ⊆ B := fun x hx ↦ by
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
  obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
  have hi : i ∈ I := hF.2.1 ▸ mem_domain_of_kpair_mem hiA
  exact hB i hi x ((value_eq_of_kpair_mem (family_mem_function hF.1 hF.2.1) hiA).symm ▸ hxA)

section ZF

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma indexedCardinalSum_eq_cardMul_of_constant {F I A : V}
    (hF : IsFunction F) (hDom : domain F = I) (hConst : ∀ i ∈ I, F ‘ i = A) :
    indexedCardinalSum F I = cardMul I A := by
  unfold indexedCardinalSum cardMul
  rw [indexedDisjointUnion_eq_prod_of_constant hF hDom hConst]

lemma IsCardinalFamilyOn.sum_spec {F I : V} (hF : IsCardinalFamilyOn F I) (hI : IsOrdinal I) :
    IsCardinal (indexedCardinalSum F I) ∧ indexedCardinalSum F I ≋ indexedDisjointUnion F I := by
  have : IsOrdinal I := hI
  have : IsOrdinal (indexedCardinalSup F) := hF.sup_isCardinal.1
  exact indexedCardinalSum_spec (exists_isCardinal_cardEQ_of_cardLE
    (cardLE_of_subset (indexedDisjointUnion_subset_prod F I)) exists_isCardinal_cardEQ_prod)

lemma IsCardinalFamilyOn.sum_cardLE_product {F I : V} (hF : IsCardinalFamilyOn F I)
    (hI : IsOrdinal I) : indexedCardinalSum F I ≤# I ×ˢ indexedCardinalSup F :=
  (hF.sum_spec hI).2.le.trans (cardLE_of_subset (indexedDisjointUnion_subset_prod F I))

lemma IsCardinalFamilyOn.sup_subset_sum {F I : V} (hF : IsCardinalFamilyOn F I)
    (hI : IsOrdinal I) : indexedCardinalSup F ⊆ indexedCardinalSum F I := by
  have hSum := hF.sum_spec hI
  exact hF.sup_subset fun i hi ↦ (cardLE_iff_subset_of_isCardinal (hF.2.2 i hi) hSum.1).mp
    ((summand_cardLE_indexedDisjointUnion hF.1 hF.2.1 hi).trans hSum.2.ge)

lemma IsCardinalFamilyOn.index_subset_sum {F I : V} (hF : IsCardinalFamilyOn F I)
    (hI : IsCardinal I) (hNe : ∀ i ∈ I, IsNonempty (F ‘ i)) : I ⊆ indexedCardinalSum F I := by
  have hSum := hF.sum_spec hI.1
  refine (cardLE_iff_subset_of_isCardinal hI hSum.1).mp
    ((index_cardLE_indexedDisjointUnion hF.1 hF.2.1 (a := (0 : V)) fun i hi ↦ ?_).trans hSum.2.ge)
  have : IsOrdinal (F ‘ i) := (hF.2.2 i hi).1
  rw [zero_def]; exact IsOrdinal.empty_mem_iff_nonempty.mpr (hNe i hi)

/-- Infinite indexed-sum formula `∑_{i ∈ I} F(i) = |I| · sup_i F(i)` in `ZF`. -/
theorem IsCardinalFamilyOn.sum_eq_cardMul_sup {F I : V} (hF : IsCardinalFamilyOn F I)
    (hI : IsCardinal I) (hωI : (ω : V) ⊆ I) (hNe : ∀ i ∈ I, IsNonempty (F ‘ i)) :
    indexedCardinalSum F I = cardMul I (indexedCardinalSup F) := by
  have hSum := hF.sum_spec hI.1
  have hSup := hF.sup_isCardinal
  have : IsOrdinal I := hI.1
  have : IsOrdinal (indexedCardinalSup F) := hSup.1
  have hMul := cardMul_spec_of_isOrdinal (α := I) (β := indexedCardinalSup F)
  have hIS := hF.index_subset_sum hI hNe
  have hUS := hF.sup_subset_sum hI.1
  exact hSum.1.eq_of_cardEQ hMul.1
    ⟨(hF.sum_cardLE_product hI.1).trans hMul.2.ge,
     hMul.2.le.trans ((cardLE_of_subset (prod_subset_prod_of_subset hIS hUS)).trans
       (prod_cardEQ_self_of_isCardinal_of_ω_subset hSum.1 (subset_trans hωI hIS)).le)⟩

end ZF

end IndexedSums

/-! ### Indexed cardinal products -/

section IndexedProducts

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- The Cartesian product `∏_{i ∈ I} F(i)` of an indexed family of sets. -/
noncomputable def indexedProduct (F I : V) : V :=
  sep ((indexedCardinalSup F) ^ I) (fun f ↦ ∀ i ∈ I, f ‘ i ∈ F ‘ i) (by zdef)

instance indexedProduct.definable : ℒₛₑₜ-function₂[V] indexedProduct := by
  change ℒₛₑₜ-relation₃[V] (fun P F I ↦ P = indexedProduct F I)
  have hEq : (fun P F I : V ↦ P = indexedProduct F I) =
      (fun P F I ↦ ∀ f, f ∈ P ↔ f ∈ (indexedCardinalSup F) ^ I ∧ ∀ i ∈ I, f ‘ i ∈ F ‘ i) := by
    funext P F I; apply propext; simp only [indexedProduct, mem_ext_iff, mem_sep_iff]
  rw [hEq]; zdef

@[simp] lemma mem_indexedProduct {F I f : V} :
    f ∈ indexedProduct F I ↔ f ∈ (indexedCardinalSup F) ^ I ∧ ∀ i ∈ I, f ‘ i ∈ F ‘ i := by
  simp [indexedProduct]

lemma indexedProduct_subset_power (F I : V) :
    indexedProduct F I ⊆ (indexedCardinalSup F) ^ I := sep_subset

lemma indexedProduct_cardLE_power (F I : V) :
    indexedProduct F I ≤# (indexedCardinalSup F) ^ I :=
  cardLE_of_subset (indexedProduct_subset_power F I)

/-- Cardinal representative of `indexedProduct F I`. -/
noncomputable def indexedCardinalProduct (F I : V) : V := card (indexedProduct F I)

instance indexedCardinalProduct.definable : ℒₛₑₜ-function₂[V] indexedCardinalProduct := by
  unfold indexedCardinalProduct; zdef

lemma indexedCardinalProduct_spec {F I : V}
    (h : ∃ κ, IsCardinal κ ∧ κ ≋ indexedProduct F I) :
    IsCardinal (indexedCardinalProduct F I) ∧ indexedCardinalProduct F I ≋ indexedProduct F I :=
  card_spec h

/-- A family `F` on `I` is nondecreasing with respect to inclusion. -/
def IsNondecreasingFamilyOn (F I : V) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ⊆ j → F ‘ i ⊆ F ‘ j

instance IsNondecreasingFamilyOn.definable : ℒₛₑₜ-relation[V] IsNondecreasingFamilyOn := by
  unfold IsNondecreasingFamilyOn; zdef

lemma indexedProduct_eq_power_of_constant {F I A : V}
    (hF : IsFunction F) (hDom : domain F = I) (hConst : ∀ i ∈ I, F ‘ i = A) :
    indexedProduct F I = A ^ I := by
  ext f
  constructor
  · intro hf
    have h := mem_indexedProduct.mp hf
    apply mem_function.intro _ (exists_unique_of_mem_function h.1)
    intro p hp
    obtain ⟨i, hi, x, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function h.1 p hp)
    have hx := h.2 i hi
    rw [value_eq_of_kpair_mem h.1 hp, hConst i hi] at hx
    exact kpair_mem_iff.mpr ⟨hi, hx⟩
  · intro hf
    have hValues : ∀ i ∈ I, f ‘ i ∈ F ‘ i := fun i hi ↦ by
      rw [hConst i hi]; exact range_subset_of_mem_function hf _ (value_mem_range hf hi)
    refine mem_indexedProduct.mpr ⟨mem_function.intro (fun p hp ↦ ?_)
      (exists_unique_of_mem_function hf), hValues⟩
    obtain ⟨i, hi, x, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf p hp)
    have hx := hValues i hi
    rw [value_eq_of_kpair_mem hf hp] at hx
    exact kpair_mem_iff.mpr ⟨hi, mem_sUnion_iff.mpr
      ⟨F ‘ i, family_value_mem_range hF hDom hi, hx⟩⟩

@[simp] lemma indexedProduct_empty (F : V) : indexedProduct F ∅ = {∅} := by
  ext f; simp [mem_indexedProduct, mem_function_iff, subset_empty_iff_eq_empty]

lemma indexedProduct_eq_empty_of_empty_factor {F I i : V} (hi : i ∈ I) (hEmpty : F ‘ i = ∅) :
    indexedProduct F I = ∅ := by
  ext f
  simp only [not_mem_empty, iff_false]
  intro hf
  have h := (mem_indexedProduct.mp hf).2 i hi
  rw [hEmpty] at h
  exact not_mem_empty h

/-- Canonical padding by `0` outside `A`. -/
noncomputable def productClamp (A x : V) : V := by
  classical exact if x ∈ A then x else 0

instance productClamp.definable : ℒₛₑₜ-function₂[V] productClamp := by
  classical
  change ℒₛₑₜ-relation₃[V] (fun y A x ↦ y = productClamp A x)
  have hEq : (fun y A x : V ↦ y = productClamp A x) =
      (fun y A x ↦ (x ∈ A ∧ y = x) ∨ (x ∉ A ∧ y = 0)) := by
    funext y A x; apply propext; dsimp [productClamp]; split <;> simp_all
  rw [hEq]; zdef

lemma productClamp_mem {A x : V} (hZero : (0 : V) ∈ A) : productClamp A x ∈ A := by
  classical unfold productClamp; split <;> assumption

@[simp] lemma productClamp_of_mem {A x : V} (hx : x ∈ A) : productClamp A x = x := by
  simp [productClamp, hx]

/-- Clamped row encoding of `g : I → sup F` into `∏_{i ∈ I} F(i)` along `b : I × I ≃ I`. -/
noncomputable def indexedProductCode (F I b g : V) : V :=
  sep (I ×ˢ indexedCardinalSup F)
    (fun p ↦ kpair.π₂ p = productClamp (F ‘ (kpair.π₁ p))
      (g ‘ (kpair.π₁ ((inverse b) ‘ (kpair.π₁ p))))) (by zdef)

instance indexedProductCode.definable (F I b : V) :
    ℒₛₑₜ-function₁[V] (indexedProductCode F I b) := by
  change ℒₛₑₜ-relation[V] (fun C g ↦ C = indexedProductCode F I b g)
  have hEq : (fun C g : V ↦ C = indexedProductCode F I b g) =
      (fun C g : V ↦ ∀ p : V, p ∈ C ↔ p ∈ (I ×ˢ indexedCardinalSup F) ∧
        kpair.π₂ p = productClamp (F ‘ (kpair.π₁ p))
          (g ‘ (kpair.π₁ ((inverse b) ‘ (kpair.π₁ p))))) := by
    funext C g; apply propext; simp only [indexedProductCode, mem_ext_iff, mem_sep_iff]
  rw [hEq]; zdef

@[simp] lemma kpair_mem_indexedProductCode {F I b g i x : V} :
    ⟨i, x⟩ₖ ∈ indexedProductCode F I b g ↔ i ∈ I ∧ x ∈ indexedCardinalSup F ∧
      x = productClamp (F ‘ i) (g ‘ (kpair.π₁ ((inverse b) ‘ i))) := by
  simp [indexedProductCode, and_assoc]

lemma indexedProductCode_mem {F I b g : V} (hF : IsCardinalFamilyOn F I)
    (hZero : ∀ i ∈ I, (0 : V) ∈ F ‘ i) : indexedProductCode F I b g ∈ indexedProduct F I := by
  have hValues : ∀ i ∈ I,
      productClamp (F ‘ i) (g ‘ (kpair.π₁ ((inverse b) ‘ i))) ∈ F ‘ i :=
    fun i hi ↦ productClamp_mem (hZero i hi)
  have hf : indexedProductCode F I b g ∈ (indexedCardinalSup F) ^ I :=
    mem_function.intro sep_subset fun i hi ↦
      ⟨productClamp (F ‘ i) (g ‘ (kpair.π₁ ((inverse b) ‘ i))),
       kpair_mem_indexedProductCode.mpr ⟨hi, hF.value_subset_sup hi _ (hValues i hi), rfl⟩,
       fun _ hy ↦ (kpair_mem_indexedProductCode.mp hy).2.2⟩
  refine mem_indexedProduct.mpr ⟨hf, fun i hi ↦ ?_⟩
  obtain ⟨x, _, hix⟩ := exists_of_mem_function hf i hi
  rw [value_eq_of_kpair_mem hf hix, (kpair_mem_indexedProductCode.mp hix).2.2]
  exact hValues i hi

lemma IsCardinalFamilyOn.product_isNonempty {F I : V} (hF : IsCardinalFamilyOn F I)
    (hNe : ∀ i ∈ I, IsNonempty (F ‘ i)) : IsNonempty (indexedProduct F I) := by
  refine ⟨indexedProductCode F I ∅ ∅, indexedProductCode_mem hF fun i hi ↦ ?_⟩
  have : IsOrdinal (F ‘ i) := (hF.2.2 i hi).1
  rw [zero_def]; exact IsOrdinal.empty_mem_iff_nonempty.mpr (hNe i hi)

lemma cardinal_pairing_row_cofinal {I b i a : V} (hI : IsCardinal I)
    (hb : b ∈ I ^ (I ×ˢ I)) (hInj : Injective b) (hi : i ∈ I) (ha : a ∈ I) :
    ∃ j ∈ I, a ⊆ b ‘ ⟨i, j⟩ₖ := by
  by_contra hNo
  have hSmall : ∀ j ∈ I, b ‘ ⟨i, j⟩ₖ ∈ a := fun j hj ↦ by
    have hv := range_subset_of_mem_function hb _ (value_mem_range hb (kpair_mem_iff.mpr ⟨hi, hj⟩))
    have : IsOrdinal a := hI.1.of_mem ha
    have : IsOrdinal (b ‘ ⟨i, j⟩ₖ) := hI.1.of_mem hv
    rcases IsOrdinal.mem_trichotomy a (b ‘ ⟨i, j⟩ₖ) with hlt | heq | hgt
    · exact (hNo ⟨j, hj, (hI.1.of_mem hv).transitive _ hlt⟩).elim
    · exact (hNo ⟨j, hj, heq ▸ subset_refl a⟩).elim
    · exact hgt
  let e := graphOfDefinable I a (fun j ↦ b ‘ ⟨i, j⟩ₖ) (by zdef)
  have hIa : I ≤# a := by
    refine ⟨e, graphOfDefinable_mem_function _ hSmall, fun j k x hjx hkx ↦ ?_⟩
    obtain ⟨hj, _, hEqj⟩ := kpair_mem_graphOfDefinable_iff.mp hjx
    obtain ⟨hk, _, hEqk⟩ := kpair_mem_graphOfDefinable_iff.mp hkx
    have hEq := hEqj.symm.trans hEqk
    obtain ⟨y, _, hjy⟩ := exists_of_mem_function hb ⟨i, j⟩ₖ (kpair_mem_iff.mpr ⟨hi, hj⟩)
    obtain ⟨z, _, hkz⟩ := exists_of_mem_function hb ⟨i, k⟩ₖ (kpair_mem_iff.mpr ⟨hi, hk⟩)
    have hyz : y = z := (value_eq_of_kpair_mem hb hjy).symm.trans
      (hEq.trans (value_eq_of_kpair_mem hb hkz))
    exact (kpair_inj (hInj _ _ y hjy (hyz.symm ▸ hkz))).2
  exact hI.2 a ha ⟨cardLE_of_subset (hI.1.transitive _ ha), hIa⟩

lemma IsCardinalFamilyOn.exists_row_factor_containing {F I b i x y : V}
    (hF : IsCardinalFamilyOn F I) (hMono : IsNondecreasingFamilyOn F I) (hI : IsCardinal I)
    (hb : b ∈ I ^ (I ×ˢ I)) (hInj : Injective b) (hi : i ∈ I)
    (hx : x ∈ indexedCardinalSup F) (hy : y ∈ indexedCardinalSup F) :
    ∃ j ∈ I, x ∈ F ‘ (b ‘ ⟨i, j⟩ₖ) ∧ y ∈ F ‘ (b ‘ ⟨i, j⟩ₖ) := by
  have hSupport : ∀ z ∈ indexedCardinalSup F, ∃ a ∈ I, z ∈ F ‘ a := fun z hz ↦ by
    obtain ⟨A, hA, hzA⟩ := mem_sUnion_iff.mp hz
    obtain ⟨a, haA⟩ := mem_range_iff.mp hA
    have ha : a ∈ I := hF.2.1 ▸ mem_domain_of_kpair_mem haA
    exact ⟨a, ha, (value_eq_of_kpair_mem (family_mem_function hF.1 hF.2.1) haA).symm ▸ hzA⟩
  obtain ⟨a, ha, hxa⟩ := hSupport x hx
  obtain ⟨c, hc, hyc⟩ := hSupport y hy
  have hCommon : ∃ d ∈ I, x ∈ F ‘ d ∧ y ∈ F ‘ d := by
    have : IsOrdinal a := hI.1.of_mem ha
    have : IsOrdinal c := hI.1.of_mem hc
    rcases IsOrdinal.subset_or_supset (α := a) (β := c) with hac | hca
    · exact ⟨c, hc, hMono a ha c hc hac x hxa, hyc⟩
    · exact ⟨a, ha, hxa, hMono c hc a ha hca y hyc⟩
  obtain ⟨d, hd, hxd, hyd⟩ := hCommon
  obtain ⟨j, hj, hdj⟩ := cardinal_pairing_row_cofinal hI hb hInj hi hd
  have hp := range_subset_of_mem_function hb _ (value_mem_range hb (kpair_mem_iff.mpr ⟨hi, hj⟩))
  exact ⟨j, hj, hMono d hd _ hp hdj x hxd, hMono d hd _ hp hdj y hyd⟩

lemma Bijective.inverse_value_value {b X Y p : V} (hb : Bijective b X Y) (hp : p ∈ X) :
    (inverse b) ‘ (b ‘ p) = p := by
  obtain ⟨y, _, hpy⟩ := exists_of_mem_function hb.1 p hp
  rw [value_eq_of_kpair_mem hb.1 hpy]
  exact value_eq_of_kpair_mem hb.symm.1 (kpair_mem_inverse_iff.mpr hpy)

lemma indexedProductCode_injective {F I b g h : V}
    (hF : IsCardinalFamilyOn F I) (hMono : IsNondecreasingFamilyOn F I) (hI : IsCardinal I)
    (hb : Bijective b (I ×ˢ I) I)
    (hg : g ∈ (indexedCardinalSup F) ^ I) (hh : h ∈ (indexedCardinalSup F) ^ I)
    (hEq : indexedProductCode F I b g = indexedProductCode F I b h) : g = h := by
  apply function_ext hg hh
  intro i hi x hx hix
  obtain ⟨y, hy, hiy⟩ := exists_of_mem_function hh i hi
  obtain ⟨j, hj, hxF, hyF⟩ := hF.exists_row_factor_containing hMono hI hb.1 hb.2.1 hi hx hy
  have hp := range_subset_of_mem_function hb.1 _ (value_mem_range hb.1 (kpair_mem_iff.mpr ⟨hi, hj⟩))
  have hInv := hb.inverse_value_value (kpair_mem_iff.mpr ⟨hi, hj⟩)
  have hxCode : ⟨b ‘ ⟨i, j⟩ₖ, x⟩ₖ ∈ indexedProductCode F I b g :=
    kpair_mem_indexedProductCode.mpr ⟨hp, hx, by
      rw [hInv, kpair.π₁_kpair, value_eq_of_kpair_mem hg hix, productClamp_of_mem hxF]⟩
  have hxy := (kpair_mem_indexedProductCode.mp (hEq ▸ hxCode)).2.2
  rw [hInv, kpair.π₁_kpair, value_eq_of_kpair_mem hh hiy, productClamp_of_mem hyF] at hxy
  exact hxy.symm ▸ hiy

/-- The `i`-th coordinate projection of `f : μ → ∏_{i ∈ I} F(i)`. -/
noncomputable def productPowerCoordinate (F μ f i : V) : V :=
  sep (μ ×ˢ (F ‘ i)) (fun p ↦ kpair.π₂ p = (f ‘ (kpair.π₁ p)) ‘ i) (by zdef)

instance productPowerCoordinate.definable (F μ : V) :
    ℒₛₑₜ-function₂[V] (productPowerCoordinate F μ) := by
  change ℒₛₑₜ-relation₃[V] (fun C f i ↦ C = productPowerCoordinate F μ f i)
  have he : (fun C f i : V ↦ C = productPowerCoordinate F μ f i) =
      (fun C f i : V ↦ ∀ p : V, p ∈ C ↔ p ∈ (μ ×ˢ (F ‘ i)) ∧
        kpair.π₂ p = (f ‘ (kpair.π₁ p)) ‘ i) := by
    funext C f i; apply propext; simp only [productPowerCoordinate, mem_ext_iff, mem_sep_iff]
  rw [he]; zdef

@[simp] lemma kpair_mem_productPowerCoordinate {F μ f i a x : V} :
    ⟨a, x⟩ₖ ∈ productPowerCoordinate F μ f i ↔ a ∈ μ ∧ x ∈ F ‘ i ∧ x = (f ‘ a) ‘ i := by
  simp [productPowerCoordinate, and_assoc]

lemma productPowerCoordinate_mem {F I μ f i : V}
    (hf : f ∈ (indexedProduct F I) ^ μ) (hi : i ∈ I) :
    productPowerCoordinate F μ f i ∈ (F ‘ i) ^ μ :=
  mem_function.intro sep_subset fun a ha ↦
    ⟨(f ‘ a) ‘ i, kpair_mem_productPowerCoordinate.mpr ⟨ha,
      (mem_indexedProduct.mp (range_subset_of_mem_function hf _ (value_mem_range hf ha))).2 i hi,
      rfl⟩, fun _ hx ↦ (kpair_mem_productPowerCoordinate.mp hx).2.2⟩

noncomputable def productPowerCode (F I μ S c f : V) : V :=
  sep (I ×ˢ S) (fun p ↦ kpair.π₂ p =
    (c ‘ (injectionCandidates S ((F ‘ (kpair.π₁ p)) ^ μ))) ‘
      (productPowerCoordinate F μ f (kpair.π₁ p))) (by zdef)

instance productPowerCode.definable (F I μ S c : V) :
    ℒₛₑₜ-function₁[V] (productPowerCode F I μ S c) := by
  change ℒₛₑₜ-relation[V] (fun C f ↦ C = productPowerCode F I μ S c f)
  have he : (fun C f : V ↦ C = productPowerCode F I μ S c f) =
      (fun C f : V ↦ ∀ p : V, p ∈ C ↔ p ∈ (I ×ˢ S) ∧
        kpair.π₂ p = (c ‘ (injectionCandidates S ((F ‘ (kpair.π₁ p)) ^ μ))) ‘
          (productPowerCoordinate F μ f (kpair.π₁ p))) := by
    funext C f; apply propext; simp only [productPowerCode, mem_ext_iff, mem_sep_iff]
  rw [he]; zdef

@[simp] lemma kpair_mem_productPowerCode {F I μ S c f i y : V} :
    ⟨i, y⟩ₖ ∈ productPowerCode F I μ S c f ↔ i ∈ I ∧ y ∈ S ∧
      y = (c ‘ (injectionCandidates S ((F ‘ i) ^ μ))) ‘ (productPowerCoordinate F μ f i) := by
  simp [productPowerCode, and_assoc]

section ZF

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Product formula `∏_{i ∈ I} F(i) ≋ (sup_i F(i))^I` for nondecreasing cardinal families. -/
theorem IsCardinalFamilyOn.product_cardEQ_power {F I : V}
    (hF : IsCardinalFamilyOn F I) (hMono : IsNondecreasingFamilyOn F I)
    (hI : IsCardinal I) (hωI : (ω : V) ⊆ I) (hNe : ∀ i ∈ I, IsNonempty (F ‘ i)) :
    indexedProduct F I ≋ (indexedCardinalSup F) ^ I := by
  refine ⟨indexedProduct_cardLE_power F I, ?_⟩
  obtain ⟨b, hb⟩ := (prod_cardEQ_self_of_isCardinal_of_ω_subset hI hωI).exists_bijective
  have hZero : ∀ i ∈ I, (0 : V) ∈ F ‘ i := fun i hi ↦ by
    have : IsOrdinal (F ‘ i) := (hF.2.2 i hi).1
    rw [zero_def]; exact IsOrdinal.empty_mem_iff_nonempty.mpr (hNe i hi)
  let e := graphOfDefinable ((indexedCardinalSup F) ^ I) (indexedProduct F I)
    (indexedProductCode F I b) (indexedProductCode.definable F I b)
  refine ⟨e, graphOfDefinable_mem_function _ (fun _ _ ↦ indexedProductCode_mem hF hZero),
    fun g h p hgp hhp ↦ ?_⟩
  obtain ⟨hg, _, hEqg⟩ := kpair_mem_graphOfDefinable_iff.mp hgp
  obtain ⟨hh, _, hEqh⟩ := kpair_mem_graphOfDefinable_iff.mp hhp
  exact indexedProductCode_injective hF hMono hI hb hg hh (hEqg.symm.trans hEqh)

lemma HasChoice.indexedCardinalProduct_subset_power_card (hAC : HasChoice V) (F I : V) :
    indexedCardinalProduct F I ⊆ card ((indexedCardinalSup F) ^ I) :=
  hAC.card_mono (indexedProduct_cardLE_power F I)

theorem HasChoice.indexedCardinalProduct_eq_power_card (hAC : HasChoice V) {F I : V}
    (hF : IsCardinalFamilyOn F I) (hMono : IsNondecreasingFamilyOn F I)
    (hI : IsCardinal I) (hωI : (ω : V) ⊆ I) (hNe : ∀ i ∈ I, IsNonempty (F ‘ i)) :
    indexedCardinalProduct F I = card ((indexedCardinalSup F) ^ I) :=
  hAC.card_eq_of_cardEQ (hF.product_cardEQ_power hMono hI hωI hNe)

theorem indexedCardinalProduct_eq_power_card_of_choice [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖] {F I : V}
    (hF : IsCardinalFamilyOn F I) (hMono : IsNondecreasingFamilyOn F I)
    (hI : IsCardinal I) (hωI : (ω : V) ⊆ I) (hNe : ∀ i ∈ I, IsNonempty (F ‘ i)) :
    indexedCardinalProduct F I = card ((indexedCardinalSup F) ^ I) :=
  hasChoice_of_models_ac.indexedCardinalProduct_eq_power_card hF hMono hI hωI hNe

/-- Powering an indexed product is bounded coordinatewise under AC:
`(∏_{i ∈ I} F(i))^μ ≤# S^I` whenever `F(i)^μ ≤# S` for all `i ∈ I`. -/
theorem HasChoice.indexedProduct_power_cardLE (hAC : HasChoice V) {F I μ S : V}
    (hBound : ∀ i ∈ I, (F ‘ i) ^ μ ≤# S) :
    (indexedProduct F I) ^ μ ≤# S ^ I := by
  have hFdef : ℒₛₑₜ-function₁[V] (fun i ↦ (F ‘ i) ^ μ) := by zdef
  let H := repl (fun i ↦ (F ‘ i) ^ μ) hFdef I
  obtain ⟨c, hc⟩ := hAC.exists_uniform_injections (H := H) (K := S) fun Y hY ↦ by
    obtain ⟨i, hi, rfl⟩ := (repl_spec hFdef).mp hY
    exact hBound i hi
  have he : ∀ i ∈ I, c ‘ (injectionCandidates S ((F ‘ i) ^ μ)) ∈ S ^ ((F ‘ i) ^ μ) ∧
      Injective (c ‘ (injectionCandidates S ((F ‘ i) ^ μ))) :=
    fun i hi ↦ hc _ ((repl_spec hFdef).mpr ⟨i, hi, rfl⟩)
  have hCode : ∀ f ∈ (indexedProduct F I) ^ μ, productPowerCode F I μ S c f ∈ S ^ I :=
    fun f hf ↦ mem_function.intro sep_subset fun i hi ↦
      ⟨_, kpair_mem_productPowerCode.mpr ⟨hi, range_subset_of_mem_function (he i hi).1 _
        (value_mem_range (he i hi).1 (productPowerCoordinate_mem hf hi)), rfl⟩,
       fun _ hy ↦ (kpair_mem_productPowerCode.mp hy).2.2⟩
  let C := graphOfDefinable ((indexedProduct F I) ^ μ) (S ^ I)
    (productPowerCode F I μ S c) (productPowerCode.definable F I μ S c)
  refine ⟨C, graphOfDefinable_mem_function _ hCode, fun f g p hfp hgp ↦ ?_⟩
  obtain ⟨hf, _, hEqf⟩ := kpair_mem_graphOfDefinable_iff.mp hfp
  obtain ⟨hg, _, hEqg⟩ := kpair_mem_graphOfDefinable_iff.mp hgp
  have hEq := hEqf.symm.trans hEqg
  have hCoordEq : ∀ i ∈ I, productPowerCoordinate F μ f i = productPowerCoordinate F μ g i := by
    intro i hi
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function (hCode f hf) i hi
    have hvf := (kpair_mem_productPowerCode.mp hiy).2.2
    have hvg := (kpair_mem_productPowerCode.mp (hEq ▸ hiy)).2.2
    obtain ⟨z₁, _, hz₁⟩ := exists_of_mem_function (he i hi).1 _ (productPowerCoordinate_mem hf hi)
    obtain ⟨z₂, _, hz₂⟩ := exists_of_mem_function (he i hi).1 _ (productPowerCoordinate_mem hg hi)
    rw [value_eq_of_kpair_mem (he i hi).1 hz₁] at hvf
    rw [value_eq_of_kpair_mem (he i hi).1 hz₂] at hvg
    exact (he i hi).2 _ _ _ (hvf.symm ▸ hz₁) (hvg.symm ▸ hz₂)
  apply function_ext hf hg
  intro a ha u hu hau
  obtain ⟨v, hv, hav⟩ := exists_of_mem_function hg a ha
  have huP := mem_indexedProduct.mp hu
  have hvP := mem_indexedProduct.mp hv
  have huv : u = v := by
    apply function_ext huP.1 hvP.1
    intro i hi x _ hix
    have hxf : ⟨a, x⟩ₖ ∈ productPowerCoordinate F μ f i := by
      apply kpair_mem_productPowerCoordinate.mpr
      rw [value_eq_of_kpair_mem hf hau, value_eq_of_kpair_mem huP.1 hix]
      exact ⟨ha, by simpa [value_eq_of_kpair_mem huP.1 hix] using huP.2 i hi, rfl⟩
    have hxg := (kpair_mem_productPowerCoordinate.mp (hCoordEq i hi ▸ hxf)).2.2
    rw [value_eq_of_kpair_mem hg hav] at hxg
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function hvP.1 i hi
    rw [value_eq_of_kpair_mem hvP.1 hiy] at hxg
    exact hxg.symm ▸ hiy
  exact huv.symm ▸ hav

end ZF

end IndexedProducts

/-! ### König's theorem -/

section Konig

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Encode a tagged element `⟨i, x⟩ₖ` into `∏ B` by placing `x` at `i` and `A(j)` elsewhere. -/
noncomputable def konigSpike (A B I p : V) : V :=
  sep (I ×ˢ indexedCardinalSup B) (fun q ↦
    (kpair.π₁ q = kpair.π₁ p ∧ kpair.π₂ q = kpair.π₂ p) ∨
    (kpair.π₁ q ≠ kpair.π₁ p ∧ kpair.π₂ q = A ‘ (kpair.π₁ q))) (by zdef)

instance konigSpike.definable (A B I : V) : ℒₛₑₜ-function₁[V] (konigSpike A B I) := by
  change ℒₛₑₜ-relation[V] (fun S p ↦ S = konigSpike A B I p)
  have hEq : (fun S p : V ↦ S = konigSpike A B I p) =
      (fun S p : V ↦ ∀ q : V, q ∈ S ↔ q ∈ (I ×ˢ indexedCardinalSup B) ∧
        ((kpair.π₁ q = kpair.π₁ p ∧ kpair.π₂ q = kpair.π₂ p) ∨
        (kpair.π₁ q ≠ kpair.π₁ p ∧ kpair.π₂ q = A ‘ (kpair.π₁ q)))) := by
    funext S p; apply propext; simp only [konigSpike, mem_ext_iff, mem_sep_iff]
  rw [hEq]; zdef

@[simp] lemma kpair_mem_konigSpike {A B I i x j y : V} :
    ⟨j, y⟩ₖ ∈ konigSpike A B I ⟨i, x⟩ₖ ↔ j ∈ I ∧ y ∈ indexedCardinalSup B ∧
      ((j = i ∧ y = x) ∨ (j ≠ i ∧ y = A ‘ j)) := by
  simp [konigSpike, and_assoc]

lemma konigSpike_mem_product {A B I p : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hAB : ∀ i ∈ I, A ‘ i ∈ B ‘ i) (hp : p ∈ indexedDisjointUnion A I) :
    konigSpike A B I p ∈ indexedProduct B I := by
  obtain ⟨i, hi, x, _, rfl⟩ := mem_prod_iff.mp (indexedDisjointUnion_subset_prod A I p hp)
  have hx := ((mem_indexedDisjointUnion hA.1 hA.2.1).mp hp).2
  have hxB := (hB.2.2 i hi).1.transitive _ (hAB i hi) x hx
  have hFun : konigSpike A B I ⟨i, x⟩ₖ ∈ (indexedCardinalSup B) ^ I := by
    apply mem_function.intro sep_subset
    intro j hj
    by_cases hji : j = i
    · subst j
      exact ⟨x, kpair_mem_konigSpike.mpr ⟨hi, hB.value_subset_sup hi x hxB, Or.inl ⟨rfl, rfl⟩⟩,
        fun _ hy ↦ (kpair_mem_konigSpike.mp hy).2.2.elim (·.2) fun h ↦ (h.1 rfl).elim⟩
    · exact ⟨A ‘ j, kpair_mem_konigSpike.mpr
        ⟨hj, hB.value_subset_sup hj _ (hAB j hj), Or.inr ⟨hji, rfl⟩⟩,
        fun _ hy ↦ (kpair_mem_konigSpike.mp hy).2.2.elim (fun h ↦ (hji h.1).elim) (·.2)⟩
  refine mem_indexedProduct.mpr ⟨hFun, fun j hj ↦ ?_⟩
  obtain ⟨y, _, hjy⟩ := exists_of_mem_function hFun j hj
  rw [value_eq_of_kpair_mem hFun hjy]
  rcases (kpair_mem_konigSpike.mp hjy).2.2 with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
  · exact hxB
  · exact hAB j hj

lemma indexedDisjointUnion_cardLE_indexedProduct {A B I : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hAB : ∀ i ∈ I, A ‘ i ∈ B ‘ i) :
    indexedDisjointUnion A I ≤# indexedProduct B I := by
  let e := graphOfDefinable (indexedDisjointUnion A I) (indexedProduct B I)
    (konigSpike A B I) (konigSpike.definable A B I)
  refine ⟨e, graphOfDefinable_mem_function _ (fun _ hp ↦ konigSpike_mem_product hA hB hAB hp),
    fun p q f hpf hqf ↦ ?_⟩
  obtain ⟨hp, _, hEqp⟩ := kpair_mem_graphOfDefinable_iff.mp hpf
  obtain ⟨hq, _, hEqq⟩ := kpair_mem_graphOfDefinable_iff.mp hqf
  have hEq := hEqp.symm.trans hEqq
  obtain ⟨i, hi, x, _, rfl⟩ := mem_prod_iff.mp (indexedDisjointUnion_subset_prod A I p hp)
  obtain ⟨j, _, y, _, rfl⟩ := mem_prod_iff.mp (indexedDisjointUnion_subset_prod A I q hq)
  have hx := ((mem_indexedDisjointUnion hA.1 hA.2.1).mp hp).2
  have hxB := (hB.2.2 i hi).1.transitive _ (hAB i hi) x hx
  have hxCode : ⟨i, x⟩ₖ ∈ konigSpike A B I ⟨i, x⟩ₖ :=
    kpair_mem_konigSpike.mpr ⟨hi, hB.value_subset_sup hi x hxB, Or.inl ⟨rfl, rfl⟩⟩
  rcases (kpair_mem_konigSpike.mp (hEq ▸ hxCode)).2.2 with ⟨hij, hxy⟩ | ⟨_, hxEq⟩
  · rw [hij, hxy]
  · exact (mem_irrefl (A ‘ i) (hxEq ▸ hx)).elim

/-- Projection to coordinate `i` of the image of the `i`-th summand under `e`. -/
noncomputable def konigRowProjection (A B e i : V) : V :=
  sep ((A ‘ i) ×ˢ (B ‘ i)) (fun p ↦ kpair.π₂ p = (e ‘ ⟨i, kpair.π₁ p⟩ₖ) ‘ i) (by zdef)

instance konigRowProjection.definable (A B e : V) :
    ℒₛₑₜ-function₁[V] (konigRowProjection A B e) := by
  change ℒₛₑₜ-relation[V] (fun R i ↦ R = konigRowProjection A B e i)
  have hEq : (fun R i : V ↦ R = konigRowProjection A B e i) =
      (fun R i : V ↦ ∀ p : V, p ∈ R ↔ p ∈ ((A ‘ i) ×ˢ (B ‘ i)) ∧
        kpair.π₂ p = (e ‘ ⟨i, kpair.π₁ p⟩ₖ) ‘ i) := by
    funext R i; apply propext; simp only [konigRowProjection, mem_ext_iff, mem_sep_iff]
  rw [hEq]; zdef

@[simp] lemma kpair_mem_konigRowProjection {A B e i x y : V} :
    ⟨x, y⟩ₖ ∈ konigRowProjection A B e i ↔
      x ∈ A ‘ i ∧ y ∈ B ‘ i ∧ y = (e ‘ ⟨i, x⟩ₖ) ‘ i := by
  simp [konigRowProjection, and_assoc]

lemma konigRowProjection_mem_function {A B I e i : V}
    (hA : IsCardinalFamilyOn A I) (he : e ∈ (indexedProduct B I) ^ (indexedDisjointUnion A I))
    (hi : i ∈ I) : konigRowProjection A B e i ∈ (B ‘ i) ^ (A ‘ i) :=
  mem_function.intro sep_subset fun x hx ↦
    ⟨(e ‘ ⟨i, x⟩ₖ) ‘ i, kpair_mem_konigRowProjection.mpr ⟨hx,
      (mem_indexedProduct.mp (range_subset_of_mem_function he _
        (value_mem_range he ((mem_indexedDisjointUnion hA.1 hA.2.1).mpr ⟨hi, hx⟩)))).2 i hi,
      rfl⟩, fun _ hy ↦ (kpair_mem_konigRowProjection.mp hy).2.2⟩

/-- The least ordinal in `B(i)` omitted by `konigRowProjection A B e i`. -/
noncomputable def konigDiagonalValue (A B e i : V) : V :=
  ⋂ˢ ((B ‘ i) \ range (konigRowProjection A B e i))

instance konigDiagonalValue.definable (A B e : V) :
    ℒₛₑₜ-function₁[V] (konigDiagonalValue A B e) := by
  unfold konigDiagonalValue; zdef

lemma konigDiagonalValue_spec {A B I e i : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hAB : ∀ i ∈ I, A ‘ i ∈ B ‘ i)
    (he : e ∈ (indexedProduct B I) ^ (indexedDisjointUnion A I)) (hi : i ∈ I) :
    konigDiagonalValue A B e i ∈ B ‘ i ∧
      konigDiagonalValue A B e i ∉ range (konigRowProjection A B e i) := by
  have hRow := konigRowProjection_mem_function hA he hi
  have hNe : IsNonempty ((B ‘ i) \ range (konigRowProjection A B e i)) := by
    by_contra hNo
    have hOnto : range (konigRowProjection A B e i) = B ‘ i := by
      apply subset_antisymm (range_subset_of_mem_function hRow)
      intro y hy
      by_contra hyNo
      exact hNo ⟨y, mem_sdiff_iff.mpr ⟨hy, hyNo⟩⟩
    obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal (hA.2.2 i hi).1 (CardLE.refl (A ‘ i))
    have hBA := hR.cardLE_of_surjective hRow hOnto
    exact (hB.2.2 i hi).2 (A ‘ i) (hAB i hi)
      ⟨cardLE_of_subset ((hB.2.2 i hi).1.transitive _ (hAB i hi)), hBA⟩
  have := hNe
  exact mem_sdiff_iff.mp (IsOrdinal.sInter_mem fun x hx ↦
    (hB.2.2 i hi).1.of_mem (mem_sdiff_iff.mp hx).1)

theorem konig_diagonal_outside_range {A B I e : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hAB : ∀ i ∈ I, A ‘ i ∈ B ‘ i)
    (he : e ∈ (indexedProduct B I) ^ (indexedDisjointUnion A I)) :
    ∃ g ∈ indexedProduct B I, g ∉ range e := by
  have hVal := fun i hi ↦ konigDiagonalValue_spec hA hB hAB he (i := i) hi
  have hMap : ∀ i ∈ I, konigDiagonalValue A B e i ∈ indexedCardinalSup B :=
    fun i hi ↦ hB.value_subset_sup hi _ (hVal i hi).1
  let g := graphOfDefinable I (indexedCardinalSup B)
    (konigDiagonalValue A B e) (konigDiagonalValue.definable A B e)
  have hg : g ∈ (indexedCardinalSup B) ^ I := graphOfDefinable_mem_function _ hMap
  have hValue : ∀ i ∈ I, g ‘ i = konigDiagonalValue A B e i :=
    fun i hi ↦ value_graphOfDefinable _ hMap hi
  have hgP : g ∈ indexedProduct B I := mem_indexedProduct.mpr
    ⟨hg, fun i hi ↦ (hValue i hi).symm ▸ (hVal i hi).1⟩
  refine ⟨g, hgP, fun hgR ↦ ?_⟩
  obtain ⟨p, hpg⟩ := mem_range_iff.mp hgR
  have hp := (mem_of_mem_functions he hpg).1
  obtain ⟨i, hi, x, _, rfl⟩ := mem_prod_iff.mp (indexedDisjointUnion_subset_prod A I p hp)
  have hx := ((mem_indexedDisjointUnion hA.1 hA.2.1).mp hp).2
  have hRowPair : ⟨x, g ‘ i⟩ₖ ∈ konigRowProjection A B e i :=
    kpair_mem_konigRowProjection.mpr ⟨hx, (mem_indexedProduct.mp hgP).2 i hi,
      by rw [value_eq_of_kpair_mem he hpg]⟩
  exact (hVal i hi).2 (hValue i hi ▸ mem_range_of_kpair_mem hRowPair)

/-- **König's theorem** (membership form) in `Z`: if `A(i) < B(i)` for every `i ∈ I`, then
`∑_{i ∈ I} A(i) <# ∏_{i ∈ I} B(i)`. -/
theorem konig_inequality_of_mem {A B I : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hAB : ∀ i ∈ I, A ‘ i ∈ B ‘ i) :
    indexedDisjointUnion A I <# indexedProduct B I := by
  have hLE := indexedDisjointUnion_cardLE_indexedProduct hA hB hAB
  refine ⟨hLE, fun hBack ↦ ?_⟩
  obtain ⟨e, he⟩ := (show indexedDisjointUnion A I ≋ indexedProduct B I from
    ⟨hLE, hBack⟩).exists_bijective
  obtain ⟨g, hg, hgNo⟩ := konig_diagonal_outside_range hA hB hAB he.1
  exact hgNo (he.2.2.symm ▸ hg)

/-- **König's theorem** (strict cardinal inequality form) in `Z`. -/
theorem konig_inequality {A B I : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hStrict : ∀ i ∈ I, A ‘ i <# B ‘ i) :
    indexedDisjointUnion A I <# indexedProduct B I :=
  konig_inequality_of_mem hA hB
    (fun i hi ↦ (cardLT_iff_mem_of_isCardinal (hA.2.2 i hi) (hB.2.2 i hi)).mp (hStrict i hi))

section ZF

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem HasChoice.indexedCardinalSum_cardLT_product (hAC : HasChoice V) {A B I : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hStrict : ∀ i ∈ I, A ‘ i <# B ‘ i) :
    indexedCardinalSum A I <# indexedCardinalProduct B I := by
  have h := konig_inequality hA hB hStrict
  have hD := hAC.card_spec (indexedDisjointUnion A I)
  have hP := hAC.card_spec (indexedProduct B I)
  exact ⟨hD.2.le.trans (h.1.trans hP.2.ge),
    fun hBack ↦ h.2 (hP.2.ge.trans (hBack.trans hD.2.le))⟩

theorem indexedCardinalSum_cardLT_product_of_choice [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖] {A B I : V}
    (hA : IsCardinalFamilyOn A I) (hB : IsCardinalFamilyOn B I)
    (hStrict : ∀ i ∈ I, A ‘ i <# B ‘ i) :
    indexedCardinalSum A I <# indexedCardinalProduct B I :=
  hasChoice_of_models_ac.indexedCardinalSum_cardLT_product hA hB hStrict

end ZF

end Konig

end FFL.FirstOrder.SetTheory
