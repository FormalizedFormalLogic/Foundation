module

public import Foundation.FirstOrder.SetTheory.Partition.DushnikMiller

/-!
# The Erdős–Rado Theorem, Weakly Compact Cardinals, and Ramsey Cardinals

This file proves the finite-arity Erdős–Rado partition theorem for beth cardinals, develops
weakly compact and Ramsey cardinals, and sets up pair-color profile trees:
- extensive ordinal iteration (`exists_extensive_ordinal_iteration`);
- strong-limit small power bounds (`IsStrongLimitCardinal.small_power`);
- finite pattern codes, pattern closure hulls (`exists_finitePattern_closed_superset`),
  end-homogeneous sequences (`exists_endHomogeneous_sequence_of_closed`), and finite-arity
  partition transfer (`HasPartitionRelation.power_successor`);
- the finite Erdős–Rado beth partition theorem `ℶ_n⁺ → (ℵ₁)^(n+1)_ω`
  (`HasChoice.finite_beth_partition`, `HasChoice.finite_beth_partition_blocks`);
- weakly compact cardinals (`IsWeaklyCompact`) and proof that every weakly compact cardinal is
  strongly inaccessible (`IsWeaklyCompact.isRegular`, `IsWeaklyCompact.isStrongLimitCardinal`,
  `IsWeaklyCompact.isInaccessible`);
- Ramsey cardinals (`IsRamseyCardinal`), the obstruction `¬ HasRamseyProperty ω`, and proof that
  every Ramsey cardinal is weakly compact (`IsRamseyCardinal.isWeaklyCompact`);
- pair-color profile levels and nodes (`pairColorLevel`, `pairColorNodes`) used in the tree
  characterization of weak compactness.

## References
- [Jec03], Chapter 9 (Combinatorial Set Theory: Partition Properties, Theorem 9.6, and Weakly
  Compact and Ramsey Cardinals).
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Extensive ordinal iteration and strong-limit small powers -/

/-- Iterate an extensive operation `g` on `Z`, collecting the seed `S` and all earlier stages at
every step. -/
theorem exists_extensive_ordinal_iteration {g Z θ S : V} (hθ : IsOrdinal θ)
    (hg : g ∈ Z ^ Z) (hExt : ∀ B ∈ Z, B ⊆ g ‘ B)
    (hUnion : ∀ α ∈ θ, ∀ r ∈ Z ^ α, S ∪ ⋃ˢ range r ∈ Z) :
    ∃ F ∈ Z ^ θ,
      (∀ j ∈ θ, S ⊆ F ‘ j) ∧
      (∀ i ∈ θ, ∀ j ∈ θ, i ⊆ j → F ‘ i ⊆ F ‘ j) ∧
      ∀ j ∈ θ, ∃ B ∈ Z, (∀ i ∈ j, F ‘ i ⊆ B) ∧ F ‘ j = g ‘ B := by
  let Step : V → V := fun r ↦ g ‘ (S ∪ ⋃ˢ range r)
  have hStepDef : ℒₛₑₜ-function₁[V] Step := by unfold Step; zdef
  obtain ⟨F, hF, hRec⟩ := exists_bounded_ordinal_recursion Step hStepDef hθ fun i hi r hr ↦
    range_subset_of_mem_function hg _ (value_mem_range hg (hUnion i hi r hr))
  have hStage (j : V) (hj : j ∈ θ) : ∃ B ∈ Z, S ⊆ B ∧ (∀ i ∈ j, F ‘ i ⊆ B) ∧ F ‘ j = g ‘ B := by
    obtain ⟨r, hr, hRange, hVal⟩ := hRec j hj
    refine ⟨S ∪ ⋃ˢ range r, hUnion j hj r hr, subset_union_left _ _, fun i hi ↦ ?_, hVal⟩
    obtain ⟨x, _, hix⟩ := exists_of_mem_function hF i (hθ.transitive _ hj _ hi)
    have him : F ‘ i ∈ range r :=
      hRange.symm ▸ (value_eq_of_kpair_mem hF hix).symm ▸ mem_image_iff.mpr ⟨i, hi, hix⟩
    exact subset_trans (subset_sUnion_of_mem him) (subset_union_right _ _)
  refine ⟨F, hF, ?_, ?_, fun j hj ↦ ?_⟩
  · intro j hj
    obtain ⟨B, hB, hSB, _, hEq⟩ := hStage j hj
    exact hEq.symm ▸ subset_trans hSB (hExt B hB)
  · intro i hi j hj hij
    have : IsOrdinal i := hθ.of_mem hi
    have : IsOrdinal j := hθ.of_mem hj
    rcases IsOrdinal.subset_iff.mp hij with rfl | hlt
    · exact subset_refl _
    · obtain ⟨B, hB, _, hPrev, hEq⟩ := hStage j hj
      exact hEq.symm ▸ subset_trans (hPrev i hlt) (hExt B hB)
  · obtain ⟨B, hB, _, hPrev, hEq⟩ := hStage j hj
    exact ⟨B, hB, hPrev, hEq⟩

/-- Strong limits bound function spaces of arbitrary small sets. -/
theorem IsStrongLimitCardinal.small_power {κ X Y : V} (h : IsStrongLimitCardinal κ)
    (hAC : HasChoice V) (hX : X <# κ) (hY : Y <# κ) : X ^ Y <# κ := by
  have hx := hAC.card_spec X
  have hy := hAC.card_spec Y
  have hxκ : card X ∈ κ := (cardLT_iff_mem_of_isCardinal hx.1 h.1).mp
    ⟨hx.2.le.trans hX.1, fun hh ↦ hX.2 (hh.trans hx.2.le)⟩
  have hyκ : card Y ∈ κ := (cardLT_iff_mem_of_isCardinal hy.1 h.1).mp
    ⟨hy.2.le.trans hY.1, fun hh ↦ hY.2 (hh.trans hy.2.le)⟩
  have hp := h.power_cardLT hx.1 hxκ hy.1 hyκ
  have hb : X ^ Y ≤# (card X) ^ (card Y) :=
    (hx.2.ge.function_base Y).trans (hy.2.symm.function_domain (card X)).le
  exact ⟨hb.trans hp.1, fun hh ↦ hp.2 (hh.trans hb)⟩

theorem IsStrongLimitCardinal.small_power_ordinal {κ C α : V} (h : IsStrongLimitCardinal κ)
    (hAC : HasChoice V) (hC : C <# κ) (hα : α ∈ κ) : C ^ α <# κ :=
  h.small_power hAC hC ⟨cardLE_of_subset (h.1.1.transitive _ hα),
    fun hh ↦ h.1.2 α hα ⟨cardLE_of_subset (h.1.1.transitive _ hα), hh⟩⟩

/-! ### Finite color patterns, closure hulls, and end-homogeneous sequences -/

/-- Triples `(A, B, t)` where `A, B ∈ D` and `t : [A]^r → C`. -/
noncomputable def finitePatternCodes (D C r : V) : V :=
  {p ∈ D ×ˢ (D ×ˢ ℘ (subsetsOfCardinality (⋃ˢ D) r ×ˢ C)) ;
    kpair.π₂ (kpair.π₂ p) ∈ C ^ subsetsOfCardinality (kpair.π₁ p) r}

lemma mem_finitePatternCodes {D C r A B t : V} :
    ⟨A, ⟨B, t⟩ₖ⟩ₖ ∈ finitePatternCodes D C r ↔
      A ∈ D ∧ B ∈ D ∧ t ∈ C ^ subsetsOfCardinality A r := by
  simp only [finitePatternCodes, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  constructor
  · rintro ⟨⟨hA, hB, _⟩, ht⟩
    exact ⟨hA, hB, ht⟩
  · rintro ⟨hA, hB, ht⟩
    refine ⟨⟨hA, hB, mem_power_iff.mpr ?_⟩, ht⟩
    exact subset_trans (subset_prod_of_mem_function ht)
      (prod_subset_prod_of_subset
        (subsetsOfCardinality_mono (subset_sUnion_of_mem hA)) (subset_refl C))

instance finitePatternCodes.definable : ℒₛₑₜ-function₃[V] finitePatternCodes := by
  have hd : ℒₛₑₜ-relation₄[V] (fun Q D C r ↦ ∀ p, p ∈ Q ↔
      p ∈ D ×ˢ (D ×ˢ ℘ (subsetsOfCardinality (⋃ˢ D) r ×ˢ C)) ∧
      kpair.π₂ (kpair.π₂ p) ∈ C ^ subsetsOfCardinality (kpair.π₁ p) r) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = finitePatternCodes (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, finitePatternCodes, mem_sep_iff]

/-- Cardinal bound for the dependent family of pattern codes. -/
theorem finitePatternCodes_cardLE (hAC : HasChoice V) {D C r ν : V}
    (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hD : D ≤# ν)
    (hPatterns : ∀ A ∈ D, C ^ subsetsOfCardinality A r ≤# ν) :
    finitePatternCodes D C r ≤# ν := by
  let Q := finitePatternCodes D C r
  let F : V → V := fun A ↦ ({A} : V) ×ˢ (D ×ˢ (C ^ subsetsOfCardinality A r))
  have hFsub (A : V) (hA : A ∈ D) : F A ⊆ Q := by
    intro p hp
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_prod_iff.mp hp
    have he := mem_singleton_iff.mp ha
    subst a
    obtain ⟨B, hB, t, ht, rfl⟩ := mem_prod_iff.mp hq
    exact mem_finitePatternCodes.mpr ⟨hA, hB, ht⟩
  have hFdef : ℒₛₑₜ-function₁[V] F := by unfold F; zdef
  have hFmap : ∀ A ∈ D, F A ∈ ℘ Q := fun A hA ↦ mem_power_iff.mpr (hFsub A hA)
  let g := graphOfDefinable D (℘ Q) F hFdef
  have hg : g ∈ (℘ Q) ^ D := graphOfDefinable_mem_function hFdef hFmap
  have hv (A : V) (hA : A ∈ D) : g ‘ A = F A := value_graphOfDefinable hFdef hFmap hA
  have hEq : ⋃ˢ range g = Q := by
    apply subset_antisymm
    · intro p hp
      obtain ⟨Y, hY, hpY⟩ := mem_sUnion_iff.mp hp
      exact mem_power_iff.mp (range_subset_of_mem_function hg Y hY) p hpY
    · intro p hp
      obtain ⟨A, hA, q, hq, he⟩ := mem_prod_iff.mp (mem_sep_iff.mp hp).1
      obtain ⟨B, hB, t, _, heq⟩ := mem_prod_iff.mp hq
      subst p
      subst q
      have ht := (mem_finitePatternCodes.mp hp).2.2
      apply mem_sUnion_iff.mpr
      refine ⟨g ‘ A, value_mem_range hg hA, ?_⟩
      rw [hv A hA]
      exact kpair_mem_iff.mpr ⟨by simp, kpair_mem_iff.mpr ⟨hB, ht⟩⟩
  change Q ≤# ν
  rw [← hEq]
  apply hAC.sUnion_cardLE_of_bound hν hων ((hAC.range_cardLE hg).trans hD)
  intro Y hY
  obtain ⟨A, hAY⟩ := mem_range_iff.mp hY
  obtain ⟨hA, _, rfl⟩ := kpair_mem_graphOfDefinable_iff.mp hAY
  have hOne : ({A} : V) ≤# ν := (cardLE_of_subset
    (show ({A} : V) ⊆ D from fun _ hx ↦ (mem_singleton_iff.mp hx).symm ▸ hA)).trans hD
  have hSquare := (prod_cardEQ_self_of_isCardinal_of_ω_subset hν hων).le
  exact (hOne.prod ((hD.prod (hPatterns A hA)).trans hSquare)).trans hSquare

/-- There are at most `2^κ` finite-subset color patterns on a set of size `≤ κ`. -/
theorem finitePatterns_cardLE_power (hAC : HasChoice V) {A C r κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hr : r ∈ (ω : V))
    (hA : A ≤# κ) (hC : C ≤# κ) : C ^ subsetsOfCardinality A r ≤# ℘ κ := by
  have hSub : subsetsOfCardinality κ r ⊆ finiteSubsets κ := fun _ hs ↦ by
    have hh := mem_subsetsOfCardinality.mp hs
    exact mem_finiteSubsets.mpr ⟨hh.1, r, hr, hh.2⟩
  have hDomain : subsetsOfCardinality A r ≤# κ :=
    (hA.sizedSubsets r).trans ((cardLE_of_subset hSub).trans (hAC.finiteSubsets_cardEQ hκ hωκ).le)
  have hGraph : C ^ subsetsOfCardinality A r ⊆ ℘ (subsetsOfCardinality A r ×ˢ C) :=
    fun _ hf ↦ mem_power_iff.mpr (subset_prod_of_mem_function hf)
  exact (cardLE_of_subset hGraph).trans
    (((hDomain.prod hC).trans (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).le).power)

/-- A witness realizes a code while avoiding both its domain and its forbidden set. -/
def RealizesFinitePattern (c r p x : V) : Prop :=
  x ∉ kpair.π₁ p ∧ x ∉ kpair.π₁ (kpair.π₂ p) ∧
    ∀ s ∈ subsetsOfCardinality (kpair.π₁ p) r,
      c ‘ (insert x s) = (kpair.π₂ (kpair.π₂ p)) ‘ s

instance RealizesFinitePattern.definable : ℒₛₑₜ-relation₄[V] RealizesFinitePattern := by
  unfold RealizesFinitePattern
  zdef

/-- One enlargement step realizing every realizable pattern without increasing a cardinal bound. -/
theorem exists_finitePattern_enlargement (hAC : HasChoice V) {M X D C r c ν : V}
    (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hMX : M ⊆ X) (hM : M ≤# ν)
    (hD : D ≤# ν) (hPatterns : ∀ A ∈ D, C ^ subsetsOfCardinality A r ≤# ν) :
    ∃ N, M ⊆ N ∧ N ⊆ X ∧ N ≤# ν ∧
      ∀ A ∈ D, ∀ B ∈ D, ∀ t ∈ C ^ subsetsOfCardinality A r,
        (∃ z ∈ X, RealizesFinitePattern c r ⟨A, ⟨B, t⟩ₖ⟩ₖ z) →
        ∃ x ∈ N, RealizesFinitePattern c r ⟨A, ⟨B, t⟩ₖ⟩ₖ x := by
  let Q := sep (finitePatternCodes D C r)
    (fun p ↦ ∃ z ∈ X, RealizesFinitePattern c r p z) (by zdef)
  obtain ⟨f, hf, hChoice⟩ := hAC.select_definable_relation Q X (RealizesFinitePattern c r)
    (by zdef) fun _ hp ↦ (mem_sep_iff.mp hp).2
  have hQ : Q ≤# ν := (cardLE_of_subset (show Q ⊆ finitePatternCodes D C r from sep_subset)).trans
    (finitePatternCodes_cardLE hAC hν hων hD hPatterns)
  refine ⟨M ∪ range f, subset_union_left _ _, ?_, ?_, ?_⟩
  · intro x hx
    exact (mem_union_iff.mp hx).elim (hMX x) (range_subset_of_mem_function hf x)
  · exact hAC.union_cardLE_of_bound hν hων hM ((hAC.range_cardLE hf).trans hQ)
  · intro A hA B hB t ht hReal
    have hp : ⟨A, ⟨B, t⟩ₖ⟩ₖ ∈ Q := mem_sep_iff.mpr ⟨mem_finitePatternCodes.mpr ⟨hA, hB, ht⟩, hReal⟩
    exact ⟨f ‘ ⟨A, ⟨B, t⟩ₖ⟩ₖ, mem_union_iff.mpr (Or.inr (value_mem_range hf hp)), hChoice _ hp⟩

theorem exists_finitePattern_enlargement_of_small_domains (hAC : HasChoice V)
    {M X D C r c κ ν : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hPower : ℘ κ ≤# ν)
    (hMX : M ⊆ X) (hM : M ≤# ν) (hD : D ≤# ν)
    (hSmall : ∀ A ∈ D, A ≤# κ) (hC : C ≤# κ) (hr : r ∈ (ω : V)) :
    ∃ N, M ⊆ N ∧ N ⊆ X ∧ N ≤# ν ∧
      ∀ A ∈ D, ∀ B ∈ D, ∀ t ∈ C ^ subsetsOfCardinality A r,
        (∃ z ∈ X, RealizesFinitePattern c r ⟨A, ⟨B, t⟩ₖ⟩ₖ z) →
        ∃ x ∈ N, RealizesFinitePattern c r ⟨A, ⟨B, t⟩ₖ⟩ₖ x :=
  exists_finitePattern_enlargement hAC hν hων hMX hM hD fun A hA ↦
    (finitePatterns_cardLE_power hAC hκ hωκ hr (hSmall A hA) hC).trans hPower

theorem smallDomains_cardLE_two_pow (hAC : HasChoice V) {M κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hTheta : hartogs κ ≤# M) (hM : M ≤# (2 : V) ^ κ) :
    subsetsBelowCardinality M (hartogs κ) ≤# (2 : V) ^ κ := by
  have hh := hartogs_isCardinal κ
  have hκh := self_mem_hartogs_of_isOrdinal hκ.1
  have hωθ := subset_trans hωκ (hh.1.transitive _ hκh)
  have hInf : ¬ IsFinite M := fun h ↦ h.not_cardLE_of_omega_subset (subset_refl (ω : V))
    ((cardLE_of_subset hωθ).trans hTheta)
  have hOne : (1 : V) ∈ hartogs κ := hωθ _ one_mem_ω
  have hNe : IsNonempty M := by
    obtain ⟨e, he, _⟩ := hTheta
    obtain ⟨x, hx, _⟩ := exists_of_mem_function he κ hκh
    exact ⟨x, hx⟩
  have hBound := hAC.subsetsBelow_cardLE_cardinalPowerBelow hInf hOne hTheta
  rw [hAC.cardinalPowerBelow_hartogs hNe hκ] at hBound
  have hTwo : (2 : V) ≤# M := (cardLE_of_subset
    (subset_trans (isCardinal_ω.1.transitive _ two_mem_ω) hωθ)).trans hTheta
  exact hBound.trans ((hAC.card_spec (M ^ κ)).2.le.trans
    (function_cardEQ_two_pow_of_cardLE hκ hωκ hTwo hM).le)

theorem exists_finitePattern_enlargement_power (hAC : HasChoice V) {M X C r c κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hMX : M ⊆ X) (hSize : M ≋ ℘ κ)
    (hC : C ≤# κ) (hr : r ∈ (ω : V)) :
    ∃ N, M ⊆ N ∧ N ⊆ X ∧ N ≋ ℘ κ ∧
      ∀ A ∈ subsetsBelowCardinality M (hartogs κ),
      ∀ B ∈ subsetsBelowCardinality M (hartogs κ),
      ∀ t ∈ C ^ subsetsOfCardinality A r,
        (∃ z ∈ X, RealizesFinitePattern c r ⟨A, ⟨B, t⟩ₖ⟩ₖ z) →
        ∃ x ∈ N, RealizesFinitePattern c r ⟨A, ⟨B, t⟩ₖ⟩ₖ x := by
  have hν := hAC.card_spec (℘ κ)
  have hθν : hartogs κ ⊆ card (℘ κ) := hartogs_least κ _ hν.1.1
    fun h ↦ (cardLT_power κ).2 (hν.2.ge.trans h)
  have hTheta : hartogs κ ≤# M := (cardLE_of_subset hθν).trans (hν.2.le.trans hSize.ge)
  have hωSize : (ω : V) ⊆ card (℘ κ) :=
    (cardLE_iff_subset_of_isCardinal isCardinal_ω hν.1).mp
      ((cardLE_of_subset hωκ).trans ((cardLT_power κ).1.trans hν.2.ge))
  have hD := (smallDomains_cardLE_two_pow hAC hκ hωκ hTheta
    (hSize.le.trans (two_pow_cardEQ_power κ).ge)).trans ((two_pow_cardEQ_power κ).le.trans hν.2.ge)
  have hSmall : ∀ A ∈ subsetsBelowCardinality M (hartogs κ), A ≤# κ := fun A hA ↦ by
    obtain ⟨_, μ, hμ, _, he⟩ := mem_subsetsBelowCardinality.mp hA
    exact he.le.trans (cardLE_of_mem_hartogs hμ)
  obtain ⟨N, hMN, hNX, hN, hReal⟩ := exists_finitePattern_enlargement_of_small_domains hAC hκ hωκ
    hν.1 hωSize hν.2.ge hMX (hSize.le.trans hν.2.ge) hD hSmall hC hr (c := c)
  exact ⟨N, hMN, hNX, ⟨hN.trans hν.2.le, hSize.ge.trans (cardLE_of_subset hMN)⟩, hReal⟩

/-- Any small subset of the union of a regular-length increasing chain is captured by one stage. -/
theorem small_subset_captured_by_chain (hAC : HasChoice V) {F θ Y A : V}
    (hθ : IsCardinal θ) (hr : IsRegular θ) (hω : (ω : V) ⊆ θ)
    (hf : F ∈ Y ^ θ)
    (hInc : ∀ i ∈ θ, ∀ j ∈ θ, i ⊆ j → F ‘ i ⊆ F ‘ j)
    (hA : A ⊆ ⋃ˢ range F) (hSmall : A <# θ) :
    ∃ i ∈ θ, A ⊆ F ‘ i := by
  obtain ⟨α, hα, e, he⟩ := exists_small_ordinal_enumeration hθ.1 hSmall
  have hTotal : ∀ a ∈ α, ∃ i ∈ θ, e ‘ a ∈ F ‘ i := by
    intro a ha
    have hx := hA _ (range_subset_of_mem_function he.1 _ (value_mem_range he.1 ha))
    obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hiB⟩ := mem_range_iff.mp hB
    exact ⟨i, (mem_of_mem_functions hf hiB).1, (value_eq_of_kpair_mem hf hiB).symm ▸ hxB⟩
  obtain ⟨g, hg, hgSpec⟩ := hAC.select_definable_relation α θ (fun a i ↦ e ‘ a ∈ F ‘ i)
    (by zdef) hTotal
  let δ := ⋃ˢ range g
  have hδ : δ ∈ θ := hr.sup_range_mem hθ hω hα hg
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨a, hax⟩ := mem_range_iff.mp (he.2.2.symm ▸ hx)
  have ha := (mem_of_mem_functions he.1 hax).1
  have hi := range_subset_of_mem_function hg _ (value_mem_range hg ha)
  have hxStage : x ∈ F ‘ (g ‘ a) := value_eq_of_kpair_mem he.1 hax ▸ hgSpec a ha
  exact hInc _ hi δ hδ (subset_sUnion_of_mem (value_mem_range hg ha)) x hxStage

/-- Closure under all realizable finite color patterns on small domains with avoidance. -/
def IsFinitePatternClosed (M X C r c θ : V) : Prop :=
  ∀ A ∈ subsetsBelowCardinality M θ, ∀ B ∈ subsetsBelowCardinality M θ,
    ∀ t ∈ C ^ subsetsOfCardinality A r,
      (∃ z ∈ X, RealizesFinitePattern c r ⟨A, ⟨B, t⟩ₖ⟩ₖ z) →
      ∃ x ∈ M, RealizesFinitePattern c r ⟨A, ⟨B, t⟩ₖ⟩ₖ x

instance IsFinitePatternClosed.definable (X C r c θ : V) :
    ℒₛₑₜ-predicate[V] (fun M ↦ IsFinitePatternClosed M X C r c θ) := by
  unfold IsFinitePatternClosed
  zdef

theorem finitePatternClosed_union_chain (hAC : HasChoice V) {F θ Y X C r c : V}
    (hθ : IsCardinal θ) (hr : IsRegular θ) (hω : (ω : V) ⊆ θ)
    (hf : F ∈ Y ^ θ)
    (hInc : ∀ i ∈ θ, ∀ j ∈ θ, i ⊆ j → F ‘ i ⊆ F ‘ j)
    (hStep : ∀ i ∈ θ,
      ∀ A ∈ subsetsBelowCardinality (F ‘ i) θ,
      ∀ B ∈ subsetsBelowCardinality (F ‘ i) θ,
      ∀ t ∈ C ^ subsetsOfCardinality A r,
        (∃ z ∈ X, RealizesFinitePattern c r ⟨A, ⟨B, t⟩ₖ⟩ₖ z) →
        ∃ x ∈ F ‘ (succ i), RealizesFinitePattern c r ⟨A, ⟨B, t⟩ₖ⟩ₖ x) :
    IsFinitePatternClosed (⋃ˢ range F) X C r c θ := by
  intro A hA B hB t ht hReal
  have hAS := (mem_subsetsBelowCardinality_iff_of_isCardinal hθ).mp hA
  have hBS := (mem_subsetsBelowCardinality_iff_of_isCardinal hθ).mp hB
  have hSub : A ∪ B ⊆ ⋃ˢ range F := fun x hx ↦
    (mem_union_iff.mp hx).elim (hAS.1 x) (hBS.1 x)
  obtain ⟨i, hi, hCap⟩ := small_subset_captured_by_chain hAC hθ hr hω hf hInc hSub
    (hAC.union_cardLT hω hAS.2 hBS.2)
  have ha : A ∈ subsetsBelowCardinality (F ‘ i) θ :=
    (mem_subsetsBelowCardinality_iff_of_isCardinal hθ).mpr
      ⟨subset_trans (subset_union_left _ _) hCap, hAS.2⟩
  have hb : B ∈ subsetsBelowCardinality (F ‘ i) θ :=
    (mem_subsetsBelowCardinality_iff_of_isCardinal hθ).mpr
      ⟨subset_trans (subset_union_right _ _) hCap, hBS.2⟩
  obtain ⟨x, hx, hxr⟩ := hStep i hi A ha B hb t ht hReal
  have hs := (isLimitOrdinal_of_isCardinal_of_ω_subset hθ hω).succ_mem hi
  exact ⟨x, subset_sUnion_of_mem (value_mem_range hf hs) x hx, hxr⟩

theorem union_chain_cardEQ (hAC : HasChoice V) {F θ Y ν i : V}
    (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hθν : θ ≤# ν)
    (hf : F ∈ Y ^ θ) (hSize : ∀ j ∈ θ, F ‘ j ≤# ν)
    (hi : i ∈ θ) (hSeed : F ‘ i ≋ ν) : ⋃ˢ range F ≋ ν := by
  refine ⟨hAC.sUnion_cardLE_of_bound hν hων ((hAC.range_cardLE hf).trans hθν) ?_,
    hSeed.ge.trans (cardLE_of_subset (subset_sUnion_of_mem (value_mem_range hf hi)))⟩
  intro A hA
  obtain ⟨j, hjA⟩ := mem_range_iff.mp hA
  exact value_eq_of_kpair_mem hf hjA ▸ hSize j (mem_of_mem_functions hf hjA).1

/-- Close a seed of size `2^κ` under all realizable finite color patterns on domains of size
`≤ κ`, preserving cardinality `2^κ`. -/
theorem exists_finitePattern_closed_superset (hAC : HasChoice V) {S X C r c κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSX : S ⊆ X) (hSize : S ≋ ℘ κ)
    (hC : C ≤# κ) (hr : r ∈ (ω : V)) :
    ∃ M, S ⊆ M ∧ M ⊆ X ∧ M ≋ ℘ κ ∧
      IsFinitePatternClosed M X C r c (hartogs κ) := by
  let θ := hartogs κ
  let Z := {M ∈ ℘ X ; M ≋ ℘ κ}
  let E : V → V → Prop := fun M N ↦ M ⊆ N ∧
    ∀ A ∈ subsetsBelowCardinality M θ, ∀ B ∈ subsetsBelowCardinality M θ,
      ∀ t ∈ C ^ subsetsOfCardinality A r,
        (∃ z ∈ X, RealizesFinitePattern c r ⟨A, ⟨B, t⟩ₖ⟩ₖ z) →
        ∃ x ∈ N, RealizesFinitePattern c r ⟨A, ⟨B, t⟩ₖ⟩ₖ x
  have hEd : ℒₛₑₜ-relation[V] E := by unfold E; zdef
  have hTotal : ∀ M ∈ Z, ∃ N ∈ Z, E M N := by
    intro M hM
    obtain ⟨hMX, hME⟩ := mem_sep_iff.mp hM
    obtain ⟨N, hMN, hNX, hNE, hReal⟩ := exists_finitePattern_enlargement_power hAC hκ hωκ
      (mem_power_iff.mp hMX) hME hC hr (c := c)
    exact ⟨N, mem_sep_iff.mpr ⟨mem_power_iff.mpr hNX, hNE⟩, hMN, hReal⟩
  obtain ⟨g, hg, hgSpec⟩ := hAC.select_definable_relation Z Z E hEd hTotal
  have hExt : ∀ M ∈ Z, M ⊆ g ‘ M := fun M hM ↦ (hgSpec M hM).1
  have hθ := hartogs_isCardinal κ
  have hκθ := self_mem_hartogs_of_isOrdinal hκ.1
  have hωθ : (ω : V) ⊆ θ := subset_trans hωκ (hθ.1.transitive _ hκθ)
  have hν := hAC.card_spec (℘ κ)
  have hθν : θ ⊆ card (℘ κ) := hartogs_least κ _ hν.1.1
    fun h ↦ (cardLT_power κ).2 (hν.2.ge.trans h)
  have hων := subset_trans hωθ hθν
  have hZSize {M : V} (hM : M ∈ Z) : M ≤# card (℘ κ) :=
    (mem_sep_iff.mp hM).2.le.trans hν.2.ge
  have hZSub {M : V} (hM : M ∈ Z) : M ⊆ X := mem_power_iff.mp (mem_sep_iff.mp hM).1
  have hUnion : ∀ α ∈ θ, ∀ q ∈ Z ^ α, S ∪ ⋃ˢ range q ∈ Z := by
    intro α hα q hq
    have hUS : ⋃ˢ range q ⊆ X := fun x hx ↦ by
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
      exact hZSub (range_subset_of_mem_function hq _ hB) x hxB
    have hαSize : α ≤# card (℘ κ) :=
      (cardLE_of_subset (hθ.1.transitive _ hα)).trans (cardLE_of_subset hθν)
    have hUSz := hAC.sUnion_cardLE_of_bound hν.1 hων ((hAC.range_cardLE hq).trans hαSize)
      fun B hB ↦ hZSize (range_subset_of_mem_function hq _ hB)
    have hBound := hAC.union_cardLE_of_bound hν.1 hων (hSize.le.trans hν.2.ge) hUSz
    exact mem_sep_iff.mpr ⟨mem_power_iff.mpr fun x hx ↦
      (mem_union_iff.mp hx).elim (hSX x) (hUS x),
      ⟨hBound.trans hν.2.le, hSize.ge.trans (cardLE_of_subset (subset_union_left _ _))⟩⟩
  obtain ⟨F, hF, hSeed, hInc, hStage⟩ := exists_extensive_ordinal_iteration hθ.1 hg hExt hUnion
  have hValue (i : V) (hi : i ∈ θ) : F ‘ i ∈ Z :=
    range_subset_of_mem_function hF _ (value_mem_range hF hi)
  have h0 : (0 : V) ∈ θ := hωθ _ zero_mem_ω
  refine ⟨⋃ˢ range F,
    subset_trans (hSeed 0 h0) (subset_sUnion_of_mem (value_mem_range hF h0)), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
    exact hZSub (range_subset_of_mem_function hF _ hB) x hxB
  · exact (union_chain_cardEQ hAC hν.1 hων (cardLE_of_subset hθν) hF
      (fun i hi ↦ hZSize (hValue i hi)) h0
      ((mem_sep_iff.mp (hValue 0 h0)).2.trans hν.2.symm)).trans hν.2
  · apply finitePatternClosed_union_chain hAC hθ (hAC.hartogs_isRegular hκ hωκ) hωθ hF hInc
    intro i hi A hA B hB t ht hReal
    have hs := (isLimitOrdinal_of_isCardinal_of_ω_subset hθ hωθ).succ_mem hi
    obtain ⟨W, hW, hPrev, hEq⟩ := hStage (succ i) hs
    have hIW := hPrev i (mem_succ_self i)
    have ha := mem_subsetsBelowCardinality.mp hA
    have hb := mem_subsetsBelowCardinality.mp hB
    have haW : A ∈ subsetsBelowCardinality W θ :=
      mem_subsetsBelowCardinality.mpr ⟨subset_trans ha.1 hIW, ha.2⟩
    have hbW : B ∈ subsetsBelowCardinality W θ :=
      mem_subsetsBelowCardinality.mpr ⟨subset_trans hb.1 hIW, hb.2⟩
    obtain ⟨x, hx, hxr⟩ := (hgSpec W hW).2 A haW B hbW t ht hReal
    exact ⟨x, hEq.symm ▸ hx, hxr⟩

lemma insert_mem_sizedSubsets {A X s z r : V} (hAX : A ⊆ X) (hz : z ∈ X)
    (hzA : z ∉ A) (hs : s ∈ subsetsOfCardinality A r) :
    insert z s ∈ subsetsOfCardinality X (succ r) := by
  have hh := mem_subsetsOfCardinality.mp hs
  exact mem_subsetsOfCardinality.mpr ⟨fun _ hx ↦ (mem_insert.mp hx).elim
    (fun he ↦ he.symm ▸ hz) (fun hx ↦ hAX _ (hh.1 _ hx)),
    hh.2.insert_succ fun h ↦ hzA (hh.1 _ h)⟩

/-- The trace of a coloring at an external point `z ∉ A`. -/
theorem exists_coloring_trace {A X C c z r : V}
    (hc : c ∈ C ^ subsetsOfCardinality X (succ r)) (hAX : A ⊆ X) (hz : z ∈ X) (hzA : z ∉ A) :
    ∃ t ∈ C ^ subsetsOfCardinality A r,
      ∀ s ∈ subsetsOfCardinality A r, t ‘ s = c ‘ (insert z s) := by
  have hDef : ℒₛₑₜ-function₁[V] (fun s : V ↦ c ‘ (insert z s)) := by zdef
  have hMap : ∀ s ∈ subsetsOfCardinality A r, c ‘ (insert z s) ∈ C := fun s hs ↦
    range_subset_of_mem_function hc _ (value_mem_range hc (insert_mem_sizedSubsets hAX hz hzA hs))
  exact ⟨graphOfDefinable (subsetsOfCardinality A r) C (fun s ↦ c ‘ (insert z s)) hDef,
    graphOfDefinable_mem_function hDef hMap,
    fun s hs ↦ value_graphOfDefinable hDef hMap hs⟩

/-- The color of a finite subset of the sequence does not depend on its last point. -/
def IsEndHomogeneousSequence (F θ r c z : V) : Prop :=
  ∀ i ∈ θ, ∀ s ∈ subsetsOfCardinality (F “ i) r,
    c ‘ (insert (F ‘ i) s) = c ‘ (insert z s)

instance IsEndHomogeneousSequence.definable : ℒₛₑₜ-relation₅[V] IsEndHomogeneousSequence := by
  unfold IsEndHomogeneousSequence
  zdef

theorem exists_endHomogeneous_sequence_of_closed (hAC : HasChoice V) {M X C c z r κ : V}
    (hMX : M ⊆ X) (hClosed : IsFinitePatternClosed M X C r c (hartogs κ))
    (hc : c ∈ C ^ subsetsOfCardinality X (succ r)) (hz : z ∈ X) (hzM : z ∉ M) :
    ∃ F ∈ M ^ hartogs κ, Injective F ∧ IsEndHomogeneousSequence F (hartogs κ) r c z := by
  let D := subsetsBelowCardinality M (hartogs κ)
  let Next : V → V → Prop := fun A x ↦ x ∉ A ∧ ∀ s ∈ subsetsOfCardinality A r,
    c ‘ (insert x s) = c ‘ (insert z s)
  have hd : ℒₛₑₜ-relation[V] Next := by unfold Next; zdef
  have hTotal : ∀ A ∈ D, ∃ x ∈ M, Next A x := by
    intro A hA
    have hAM := (mem_subsetsBelowCardinality.mp hA).1
    have hzA : z ∉ A := fun h ↦ hzM (hAM _ h)
    obtain ⟨t, ht, hTrace⟩ := exists_coloring_trace hc (subset_trans hAM hMX) hz hzA
    have hReal : RealizesFinitePattern c r ⟨A, ⟨A, t⟩ₖ⟩ₖ z := by
      simp only [RealizesFinitePattern, kpair.π₁_kpair, kpair.π₂_kpair]
      exact ⟨hzA, hzA, fun s hs ↦ (hTrace s hs).symm⟩
    obtain ⟨x, hx, hReal⟩ := hClosed A hA A hA t ht ⟨z, hz, hReal⟩
    simp only [RealizesFinitePattern, kpair.π₁_kpair, kpair.π₂_kpair] at hReal
    exact ⟨x, hx, hReal.1, fun s hs ↦ (hReal.2.2 s hs).trans (hTrace s hs)⟩
  obtain ⟨g, hg, hgSpec⟩ := hAC.select_definable_relation D M Next hd hTotal
  obtain ⟨F, hF, hInj, hStep⟩ := exists_fresh_ordinal_sequence hAC hg fun A hA ↦ (hgSpec A hA).1
  refine ⟨F, hF, hInj, fun i hi s hs ↦ ?_⟩
  rw [(hStep i hi).2]
  exact (hgSpec _ (hStep i hi).1).2 s hs

/-- Apply an `r`-ary partition relation to the trace of an end-homogeneous sequence. -/
theorem endHomogeneous_partition_transfer {F θ M X C c z r μ ν : V}
    (hθ : IsOrdinal θ) (hr : r ∈ (ω : V)) (hF : F ∈ M ^ θ) (hInj : Injective F)
    (hMX : M ⊆ X) (hz : z ∈ X) (hzM : z ∉ M)
    (hc : c ∈ C ^ subsetsOfCardinality X (succ r))
    (hEnd : IsEndHomogeneousSequence F θ r c z)
    (hArrow : HasPartitionRelation θ μ r ν) (hC : C ≤# ν) :
    ∃ H, H ⊆ X ∧ H ≋ μ ∧ IsHomogeneousFor c H (succ r) := by
  have hImage {u : V} (hu : u ∈ subsetsOfCardinality θ r) :
      (F “ u) ∈ subsetsOfCardinality M r := by
    have hh := mem_subsetsOfCardinality.mp hu
    exact mem_subsetsOfCardinality.mpr ⟨image_subset_of_mem_function hF,
      (image_cardEQ_of_injective hF hInj hh.1).trans hh.2⟩
  have hDdef : ℒₛₑₜ-function₁[V] (fun u : V ↦ c ‘ (insert z (F “ u))) := by zdef
  have hDmap : ∀ u ∈ subsetsOfCardinality θ r, c ‘ (insert z (F “ u)) ∈ C := fun u hu ↦
    range_subset_of_mem_function hc _ (value_mem_range hc
      (insert_mem_sizedSubsets hMX hz hzM (hImage hu)))
  let d := graphOfDefinable (subsetsOfCardinality θ r) C (fun u ↦ c ‘ (insert z (F “ u))) hDdef
  have hd : d ∈ C ^ subsetsOfCardinality θ r := graphOfDefinable_mem_function hDdef hDmap
  have hdValue (u : V) (hu : u ∈ subsetsOfCardinality θ r) : d ‘ u = c ‘ (insert z (F “ u)) :=
    value_graphOfDefinable hDdef hDmap hu
  obtain ⟨I, hI, hSize, γ, hHom⟩ := hArrow C hC d hd
  refine ⟨F “ I, subset_trans (image_subset_of_mem_function hF) hMX,
    (image_cardEQ_of_injective hF hInj hI).trans hSize, γ, fun q hq ↦ ?_⟩
  have hqs := mem_subsetsOfCardinality.mp hq
  obtain ⟨a, haI, haq, haSize⟩ := exists_subset_preimage_of_injective hF hInj hqs.1
  have haθ := subset_trans haI hI
  obtain ⟨m, hm, s, hsa, hsm, hsSize, has⟩ :=
    finite_ordinal_subset_split_last hθ hr haθ (haSize.trans hqs.2)
  have hmθ := haθ m hm
  have hsθ := subset_trans hsa haθ
  have hsI : s ∈ subsetsOfCardinality I r :=
    mem_subsetsOfCardinality.mpr ⟨subset_trans hsa haI, hsSize⟩
  have hsImage : (F “ s) ∈ subsetsOfCardinality (F “ m) r :=
    mem_subsetsOfCardinality.mpr
      ⟨image_mono hsm, (image_cardEQ_of_injective hF hInj hsθ).trans hsSize⟩
  have hEq : q = insert (F ‘ m) (F “ s) := by
    rw [← haq, has, image_insert_of_mem_function hF hmθ]
  rw [hEq]
  exact (hEnd m hmθ _ hsImage).trans
    ((hdValue s (subsetsOfCardinality_mono hI _ hsI)).symm.trans (hHom s hsI))

/-- The finite-arity stepping lemma: `κ⁺ → (μ)^r_ν` implies `(2^κ)⁺ → (μ)^{r+1}_ν`. -/
theorem HasPartitionRelation.power_successor (hAC : HasChoice V) {κ μ r ν : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hr : r ∈ (ω : V)) (hν : ν ≤# κ)
    (hArrow : HasPartitionRelation (hartogs κ) μ r ν) :
    HasPartitionRelation (hartogs (card (℘ κ))) μ (succ r) ν := by
  classical
  intro C hC c hc
  have hSize := hAC.card_spec (℘ κ)
  have hAmbient := hartogs_isCardinal (card (℘ κ))
  have hSeed : card (℘ κ) ⊆ hartogs (card (℘ κ)) :=
    hAmbient.1.transitive _ (self_mem_hartogs_of_isOrdinal hSize.1.1)
  obtain ⟨M, _, hMX, hME, hClosed⟩ := exists_finitePattern_closed_superset hAC hκ hωκ
    hSeed hSize.2 (hC.trans hν) hr (c := c)
  have hOutside : ∃ z ∈ hartogs (card (℘ κ)), z ∉ M := by
    by_contra hn
    have hSub : hartogs (card (℘ κ)) ⊆ M := fun z hz ↦ by
      by_contra hzM
      exact hn ⟨z, hz, hzM⟩
    exact hartogs_not_cardLE (card (℘ κ)) ((cardLE_of_subset hSub).trans (hME.le.trans hSize.2.ge))
  obtain ⟨z, hz, hzM⟩ := hOutside
  obtain ⟨F, hF, hInj, hEnd⟩ := exists_endHomogeneous_sequence_of_closed hAC hMX hClosed hc hz hzM
  exact endHomogeneous_partition_transfer (hartogs_isOrdinal κ) hr hF hInj hMX hz hzM hc hEnd
    hArrow hC

/-! ### The finite Erdős–Rado beth partition theorem -/

/-- **Erdős–Rado theorem** for finite beth numbers: `ℶ_n⁺ → (ℵ₁)^{n+1}_ω` for every `n ∈ ω`. -/
theorem HasChoice.finite_beth_partition (hAC : HasChoice V) {n : V} (hn : n ∈ (ω : V)) :
    HasPartitionRelation (hartogs (beth n)) (hartogs (ω : V)) (succ n) ω := by
  apply naturalNumber_induction
    (P := fun n ↦ HasPartitionRelation (hartogs (beth n)) (hartogs (ω : V)) (succ n) ω)
    (by zdef) ?_ ?_ n hn
  · simpa [succ, one_def, zero_def] using hAC.beth_partitionRelation_zero
  · intro k hk ih
    have : IsOrdinal k := IsOrdinal.nat hk
    have hκ := hAC.beth_isCardinal (α := k)
    have hωκ := hAC.omega_subset_beth (α := k)
    simpa only [beth_succ k] using
      ih.power_successor hAC hκ hωκ (ω_succ_closed hk) (cardLE_of_subset hωκ)

/-- Literal partition formulation of Erdős–Rado for `ℶ_n⁺`. -/
theorem HasChoice.finite_beth_partition_blocks (hAC : HasChoice V) {n P : V}
    (hn : n ∈ (ω : V))
    (hP : IsPartitionOn P (subsetsOfCardinality (hartogs (beth n)) (succ n)))
    (hCount : P ≤# (ω : V)) :
    ∃ H, H ⊆ hartogs (beth n) ∧ H ≋ hartogs (ω : V) ∧
      ∃ B ∈ P, subsetsOfCardinality H (succ n) ⊆ B := by
  have hh := hartogs_isCardinal (ω : V)
  have hSmall : succ n ⊆ hartogs (ω : V) := subset_trans
    (isCardinal_ω.1.transitive _ (ω_succ_closed hn))
    (hh.1.transitive _ (self_mem_hartogs_of_isOrdinal isCardinal_ω.1))
  exact (hAC.finite_beth_partition hn).homogeneous_block hP hCount (cardLE_of_subset hSmall)

/-! ### Weakly compact and Ramsey cardinals -/

/-- An uncountable cardinal with the symmetric two-color pair partition property `κ → (κ)^2_2`. -/
def IsWeaklyCompact (κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ∈ κ ∧ HasAsymmetricPairPartitionRelation κ κ κ

instance IsWeaklyCompact.definable : ℒₛₑₜ-predicate[V] IsWeaklyCompact := by
  unfold IsWeaklyCompact
  zdef

theorem IsWeaklyCompact.homogeneous_block {κ P : V} (h : IsWeaklyCompact κ)
    (hP : IsPartitionOn P (subsetsOfCardinality κ 2)) (hTwo : P ≋ (2 : V)) :
    ∃ H, H ⊆ κ ∧ H ≋ κ ∧ ∃ C ∈ P, subsetsOfCardinality H 2 ⊆ C := by
  obtain ⟨R, hR, B, hB, hne, hEq⟩ := mem_subsetsOfCardinality_two_iff.mp
    (mem_subsetsOfCardinality.mpr ⟨subset_refl P, hTwo⟩)
  have hUnion : R ∪ B = subsetsOfCardinality κ 2 := by
    rw [← hP.2.1, hEq]
    ext p
    simp
  have hPart : IsTwoColorPairPartition κ R B := ⟨hUnion, hP.2.2 R hR B hB hne⟩
  rcases h.2.2 R B hPart with ⟨H, hH, hSize, hHom⟩ | ⟨H, hH, hSize, hHom⟩
  · exact ⟨H, hH, hSize, R, hR, hHom⟩
  · exact ⟨H, hH, hSize, B, hB, hHom⟩

/-- Every weakly compact cardinal is regular. -/
theorem IsWeaklyCompact.isRegular {κ : V} (h : IsWeaklyCompact κ) (hAC : HasChoice V) :
    IsRegular κ := by
  have hωκ := h.1.1.transitive _ h.2.1
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset h.1 hωκ
  have hc := cofinality_isCardinal hl
  by_contra hn
  have hcκ : cofinality κ ∈ κ := by
    have : IsOrdinal κ := h.1.1
    have : IsOrdinal (cofinality κ) := hc.1
    rcases IsOrdinal.subset_iff.mp (cofinality_subset hl) with he | hm
    · exact False.elim (hn he)
    · exact hm
  obtain ⟨c, hcFun⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal hl)
  obtain ⟨f, hf, hfSpec⟩ := hAC.select_definable_relation κ (cofinality κ)
    (fun x i ↦ x ∈ c ‘ i) (by zdef) fun x hx ↦ by
      rw [← hcFun.2.2] at hx
      obtain ⟨Y, hY, hxY⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hiY⟩ := mem_range_iff.mp hY
      exact ⟨i, (mem_of_mem_functions hcFun.1.1 hiY).1,
        by simpa only [value_eq_of_kpair_mem hcFun.1.1 hiY] using hxY⟩
  obtain ⟨H, hH, hSize, hCase⟩ := h.2.2.large_constant_or_injective hf
  rcases hCase with hConst | hInj
  · obtain ⟨e, he⟩ := hSize.symm.exists_bijective
    obtain ⟨x, hx, _⟩ := exists_of_mem_function he.1 0 (hωκ _ zero_mem_ω)
    have hi : f ‘ x ∈ cofinality κ :=
      range_subset_of_mem_function hf _ (value_mem_range hf (hH _ hx))
    have hcVal : c ‘ (f ‘ x) ∈ κ :=
      range_subset_of_mem_function hcFun.1.1 _ (value_mem_range hcFun.1.1 hi)
    have hBound : H ⊆ c ‘ (f ‘ x) := fun y hy ↦ by
      have hm := hfSpec y (hH _ hy)
      rw [hConst y hy x hx] at hm
      exact hm
    exact h.1.2 _ hcVal ⟨cardLE_of_subset (h.1.1.transitive _ hcVal),
      hSize.ge.trans (cardLE_of_subset hBound)⟩
  · have hle : H ≤# cofinality κ := ⟨f ↾ H, restrict_mem_function_of_subset hf hH, hInj⟩
    exact h.1.2 _ hcκ ⟨cardLE_of_subset (h.1.1.transitive _ hcκ), hSize.ge.trans hle⟩

/-- Every weakly compact cardinal is a strong limit cardinal. -/
theorem IsWeaklyCompact.isStrongLimitCardinal {κ : V} (h : IsWeaklyCompact κ)
    (hAC : HasChoice V) : IsStrongLimitCardinal κ := by
  have hωκ := h.1.1.transitive _ h.2.1
  refine ⟨h.1, hωκ, fun μ hμκ hμ ↦ ?_⟩
  by_cases hFin : μ ∈ (ω : V)
  · exact ((IsFinite.of_mem_ω two_mem_ω).function_nat hFin).cardLT_of_omega_subset hωκ
  · have hωμ : (ω : V) ⊆ μ := by
      have : IsOrdinal μ := hμ.1
      rcases IsOrdinal.mem_trichotomy (α := μ) (β := (ω : V)) with hm | he | hm
      · exact False.elim (hFin hm)
      · exact he.symm ▸ subset_refl (ω : V)
      · exact hμ.1.transitive _ hm
    have hSucc : hartogs μ ≤# κ := cardLE_of_subset (hartogs_least μ κ h.1.1 fun hle ↦
      h.1.2 μ hμκ ⟨cardLE_of_subset (h.1.1.transitive _ hμκ), hle⟩)
    have hNo : ¬ κ ≤# (2 : V) ^ μ := fun hle ↦
      not_binary_symmetric_pair_partition hAC hμ hωμ
        ((h.2.2.of_cardLE hle).mono_targets hSucc hSucc)
    refine ⟨?_, hNo⟩
    have hp := hAC.card_spec ((2 : V) ^ μ)
    have : IsOrdinal (card ((2 : V) ^ μ)) := hp.1.1
    have : IsOrdinal κ := h.1.1
    rcases IsOrdinal.subset_or_supset (α := card ((2 : V) ^ μ)) (β := κ) with hs | hs
    · exact hp.2.ge.trans (cardLE_of_subset hs)
    · exact False.elim (hNo ((cardLE_of_subset hs).trans hp.2.le))

/-- Every weakly compact cardinal is strongly inaccessible. -/
theorem IsWeaklyCompact.isInaccessible {κ : V} (h : IsWeaklyCompact κ) (hAC : HasChoice V) :
    IsInaccessible κ :=
  ⟨h.isStrongLimitCardinal hAC, h.isRegular hAC, fun he ↦ mem_irrefl (ω : V) (he ▸ h.2.1)⟩

/-- Simultaneous homogeneity across all finite arities `X → (X)^{<ω}_2`. -/
def HasRamseyProperty (X : V) : Prop :=
  ∀ R B, R ∪ B = finiteSubsets X → R ∩ B = ∅ →
    ∃ H, H ⊆ X ∧ H ≋ X ∧ ∀ n ∈ (ω : V),
      subsetsOfCardinality H n ⊆ R ∨ subsetsOfCardinality H n ⊆ B

instance HasRamseyProperty.definable : ℒₛₑₜ-predicate[V] HasRamseyProperty := by
  unfold HasRamseyProperty
  zdef

/-- An infinite cardinal satisfying the Ramsey partition property `κ → (κ)^{<ω}_2`. -/
def IsRamseyCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ⊆ κ ∧ HasRamseyProperty κ

instance IsRamseyCardinal.definable : ℒₛₑₜ-predicate[V] IsRamseyCardinal := by
  unfold IsRamseyCardinal
  zdef

theorem sizedSubsets_subset_finiteSubsets {X n : V} (hn : n ∈ (ω : V)) :
    subsetsOfCardinality X n ⊆ finiteSubsets X := fun _ hs ↦ by
  obtain ⟨hsub, he⟩ := mem_subsetsOfCardinality.mp hs
  exact mem_finiteSubsets.mpr ⟨hsub, n, hn, he⟩

/-- The Ramsey property implies the symmetric two-color pair partition property in `ZF`. -/
theorem HasRamseyProperty.pair_partition {X : V} (h : HasRamseyProperty X) :
    HasAsymmetricPairPartitionRelation X X X := by
  intro R B hp
  have hR : R ⊆ finiteSubsets X := fun s hs ↦
    sizedSubsets_subset_finiteSubsets two_mem_ω s (hp.1 ▸ mem_union_iff.mpr (Or.inl hs))
  let D := finiteSubsets X \ R
  have hu : R ∪ D = finiteSubsets X := by
    ext s
    constructor
    · exact fun hs ↦ (mem_union_iff.mp hs).elim (hR s) fun hh ↦ (mem_sdiff_iff.mp hh).1
    · intro hs
      by_cases hh : s ∈ R
      · exact mem_union_iff.mpr (Or.inl hh)
      · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hs, hh⟩))
  have hd : R ∩ D = ∅ := subset_antisymm (fun _ hs ↦ by
    have hh := mem_inter_iff.mp hs
    exact ((mem_sdiff_iff.mp hh.2).2 hh.1).elim) (empty_subset _)
  obtain ⟨H, hH, hsize, hh⟩ := h R D hu hd
  rcases hh 2 two_mem_ω with hr | hb
  · exact Or.inl ⟨H, hH, hsize, hr⟩
  · refine Or.inr ⟨H, hH, hsize, fun s hs ↦ ?_⟩
    have hnot := (mem_sdiff_iff.mp (hb s hs)).2
    exact (mem_union_iff.mp (hp.1.symm ▸ subsetsOfCardinality_mono hH s hs)).resolve_left hnot

/-- Finite sets of natural numbers containing their own cardinality. -/
noncomputable def finiteSizeMemberSets : V :=
  {s ∈ finiteSubsets (ω : V) ; ∃ n ∈ (ω : V), s ≋ n ∧ n ∈ s}

theorem finiteSizeMemberSets_iff {s n : V} (hs : s ⊆ (ω : V)) (hn : n ∈ (ω : V)) (he : s ≋ n) :
    s ∈ (finiteSizeMemberSets : V) ↔ n ∈ s := by
  constructor
  · intro hh
    obtain ⟨_, m, hm, hem, hms⟩ := mem_sep_iff.mp hh
    have hnm := IsCardinal.eq_of_cardEQ (isCardinal_of_mem_ω hn) (isCardinal_of_mem_ω hm)
      (he.symm.trans hem)
    exact hnm.symm ▸ hms
  · exact fun hh ↦ mem_sep_iff.mpr ⟨mem_finiteSubsets.mpr ⟨hs, n, hn, he⟩, n, hn, he, hh⟩

theorem finiteSizeMemberSets_splits (hAC : HasChoice V) {H : V}
    (hH : H ⊆ (ω : V)) (hSize : H ≋ (ω : V)) :
    ∃ n ∈ (ω : V), (∃ s ∈ subsetsOfCardinality H n, s ∈ (finiteSizeMemberSets : V)) ∧
      (∃ s ∈ subsetsOfCardinality H n, s ∉ (finiteSizeMemberSets : V)) := by
  have hRest0 := hAC.sdiff_cardEQ_of_small (subset_refl (ω : V)) hSize
    ((IsFinite.singleton (0 : V)).cardLT_of_omega_subset (subset_refl _))
  obtain ⟨e, he, _⟩ := hRest0.ge
  obtain ⟨n, hn, _⟩ := exists_of_mem_function he 0 zero_mem_ω
  obtain ⟨hnH, hn0⟩ := mem_sdiff_iff.mp hn
  have hnω := hH n hnH
  have hnz : n ≠ 0 := fun hh ↦ hn0 (mem_singleton_iff.mpr hh)
  obtain ⟨m, hm, hnm⟩ := (mem_ω_eq_zero_or_eq_succ hnω).resolve_left hnz
  have hRest := hAC.sdiff_cardEQ_of_small (subset_refl (ω : V)) hSize
    ((IsFinite.singleton n).cardLT_of_omega_subset (subset_refl _))
  obtain ⟨s, hs⟩ := isNonempty_subsetsOfCardinality_iff.mpr
    ((cardLE_of_subset (IsOrdinal.ω.transitive _ hm)).trans hRest.ge)
  obtain ⟨t, ht⟩ := isNonempty_subsetsOfCardinality_iff.mpr
    ((cardLE_of_subset (IsOrdinal.ω.transitive _ hnω)).trans hRest.ge)
  have hs' := mem_subsetsOfCardinality.mp hs
  have ht' := mem_subsetsOfCardinality.mp ht
  have hns : n ∉ s := fun hh ↦ (mem_sdiff_iff.mp (hs'.1 n hh)).2 (mem_singleton_iff.mpr rfl)
  have hnt : n ∉ t := fun hh ↦ (mem_sdiff_iff.mp (ht'.1 n hh)).2 (mem_singleton_iff.mpr rfl)
  have hsH : insert n s ⊆ H := fun x hx ↦
    (mem_insert.mp hx).elim (fun hh ↦ hh.symm ▸ hnH) fun hh ↦ (mem_sdiff_iff.mp (hs'.1 x hh)).1
  have hsN : insert n s ≋ n := by
    rw [hnm]
    exact hs'.2.insert_succ (hnm ▸ hns)
  have htH : t ⊆ H := fun x hx ↦ (mem_sdiff_iff.mp (ht'.1 x hx)).1
  exact ⟨n, hnω, ⟨insert n s, mem_subsetsOfCardinality.mpr ⟨hsH, hsN⟩,
    (finiteSizeMemberSets_iff (subset_trans hsH hH) hnω hsN).mpr (mem_insert.mpr (Or.inl rfl))⟩,
    ⟨t, mem_subsetsOfCardinality.mpr ⟨htH, ht'.2⟩,
      fun hh ↦ hnt ((finiteSizeMemberSets_iff (subset_trans htH hH) hnω ht'.2).mp hh)⟩⟩

/-- `ω` does not satisfy the simultaneous finite-arity Ramsey property `ω → (ω)^{<ω}_2`. -/
theorem not_hasRamseyProperty_omega (hAC : HasChoice V) : ¬ HasRamseyProperty (ω : V) := by
  intro h
  let R : V := finiteSizeMemberSets
  let B := finiteSubsets (ω : V) \ R
  have hu : R ∪ B = finiteSubsets (ω : V) := by
    ext s
    constructor
    · exact fun hs ↦ (mem_union_iff.mp hs).elim (fun hh ↦ (mem_sep_iff.mp hh).1)
        fun hh ↦ (mem_sdiff_iff.mp hh).1
    · intro hs
      by_cases hh : s ∈ R
      · exact mem_union_iff.mpr (Or.inl hh)
      · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hs, hh⟩))
  have hd : R ∩ B = ∅ := subset_antisymm (fun _ hs ↦ by
    have hh := mem_inter_iff.mp hs
    exact ((mem_sdiff_iff.mp hh.2).2 hh.1).elim) (empty_subset _)
  obtain ⟨H, hH, hs, hhom⟩ := h R B hu hd
  obtain ⟨n, hn, ⟨s, hsH, hsR⟩, ⟨t, htH, htR⟩⟩ := finiteSizeMemberSets_splits hAC hH hs
  rcases hhom n hn with hh | hh
  · exact htR (hh t htH)
  · exact (mem_sdiff_iff.mp (hh s hsH)).2 hsR

/-- Every Ramsey cardinal is weakly compact (and hence strongly inaccessible). -/
theorem IsRamseyCardinal.isWeaklyCompact {κ : V} (h : IsRamseyCardinal κ)
    (hAC : HasChoice V) : IsWeaklyCompact κ := by
  have hn : κ ≠ (ω : V) := fun hh ↦ not_hasRamseyProperty_omega hAC (hh ▸ h.2.2)
  have : IsOrdinal κ := h.1.1
  have hω : (ω : V) ∈ κ := by
    rcases IsOrdinal.subset_iff.mp h.2.1 with hh | hh
    · exact (hn hh.symm).elim
    · exact hh
  exact ⟨h.1, hω, h.2.2.pair_partition⟩

/-! ### Pair-color profiles for inaccessible tree partitions -/

/-- Level `α` of the pair-color profile tree of `c : [κ]^2 → C`. -/
noncomputable def pairColorLevel (c C κ α : V) : V :=
  {f ∈ C ^ α ; ∃ β ∈ κ, α ⊆ β ∧ ∀ γ ∈ α, f ‘ γ = c ‘ (insert γ ({β} : V))}

@[simp] theorem mem_pairColorLevel {c C κ α f : V} :
    f ∈ pairColorLevel c C κ α ↔ f ∈ C ^ α ∧
      ∃ β ∈ κ, α ⊆ β ∧ ∀ γ ∈ α, f ‘ γ = c ‘ (insert γ ({β} : V)) := mem_sep_iff

instance pairColorLevel.definable : ℒₛₑₜ-function₄[V] pairColorLevel := by
  have hd : ℒₛₑₜ-relation₅[V] (fun L c C κ α ↦ ∀ f, f ∈ L ↔ f ∈ C ^ α ∧
    ∃ β ∈ κ, α ⊆ β ∧ ∀ γ ∈ α, f ‘ γ = c ‘ (insert γ ({β} : V))) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = pairColorLevel (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_pairColorLevel]

theorem pairColorLevel_nonempty {c C κ α : V} (hκ : IsOrdinal κ)
    (hc : c ∈ C ^ subsetsOfCardinality κ 2) (hα : α ∈ κ) :
    IsNonempty (pairColorLevel c C κ α) := by
  have hDef : ℒₛₑₜ-function₁[V] (fun γ : V ↦ c ‘ (insert γ ({α} : V))) := by zdef
  have hMap : ∀ γ ∈ α, c ‘ (insert γ ({α} : V)) ∈ C := fun γ hγ ↦ by
    have hp := pair_mem_subsetsOfCardinality_two (hκ.transitive _ hα _ hγ) hα
      fun hh ↦ mem_irrefl α (hh ▸ hγ)
    exact range_subset_of_mem_function hc _ (value_mem_range hc hp)
  let f := graphOfDefinable α C (fun γ ↦ c ‘ (insert γ ({α} : V))) hDef
  have hf : f ∈ C ^ α := graphOfDefinable_mem_function hDef hMap
  exact ⟨f, mem_pairColorLevel.mpr ⟨hf, α, hα, subset_refl _,
    fun γ hγ ↦ value_graphOfDefinable hDef hMap hγ⟩⟩

theorem pairColorLevel_restrict {c C κ α β f : V}
    (hf : f ∈ pairColorLevel c C κ α) (hβ : β ⊆ α) :
    f ↾ β ∈ pairColorLevel c C κ β := by
  obtain ⟨hf, γ, hγκ, hαγ, hval⟩ := mem_pairColorLevel.mp hf
  refine mem_pairColorLevel.mpr ⟨restrict_mem_function_of_subset hf hβ,
    γ, hγκ, subset_trans hβ hαγ, fun i hi ↦ ?_⟩
  exact (restrict_value_eq_of_mem_function hf hβ hi).trans (hval i (hβ i hi))

theorem pairColorLevel_small {c C κ α : V} (hκ : IsStrongLimitCardinal κ)
    (hAC : HasChoice V) (hC : C <# κ) (hα : α ∈ κ) :
    pairColorLevel c C κ α <# κ := by
  have hp := hκ.small_power_ordinal hAC hC hα
  have hs : pairColorLevel c C κ α ⊆ C ^ α := sep_subset
  exact ⟨(cardLE_of_subset hs).trans hp.1, fun hh ↦ hp.2 (hh.trans (cardLE_of_subset hs))⟩

attribute [local aesop 5 (rule_sets := [Definability]) safe] Language.DefinableFunction₄.comp

/-- All pair-color profiles of domain `< κ` as a single set of functions. -/
noncomputable def pairColorNodes (c C κ : V) : V :=
  sep (℘ (κ ×ˢ C)) (fun f ↦ ∃ α ∈ κ, f ∈ pairColorLevel c C κ α) (by zdef)

@[simp] theorem mem_pairColorNodes {c C κ f : V} (hκ : IsOrdinal κ) :
    f ∈ pairColorNodes c C κ ↔ ∃ α ∈ κ, f ∈ pairColorLevel c C κ α := by
  constructor
  · exact fun hh ↦ (mem_sep_iff.mp hh).2
  · rintro ⟨α, hα, hf⟩
    refine mem_sep_iff.mpr ⟨mem_power_iff.mpr ?_, α, hα, hf⟩
    intro p hp
    obtain ⟨i, hi, a, ha, rfl⟩ := mem_prod_iff.mp
      (subset_prod_of_mem_function (mem_pairColorLevel.mp hf).1 p hp)
    exact kpair_mem_iff.mpr ⟨hκ.transitive _ hα _ hi, ha⟩

instance pairColorNodes.definable : ℒₛₑₜ-function₃[V] pairColorNodes := by
  have hd : ℒₛₑₜ-relation₄[V] (fun T c C κ ↦ ∀ f, f ∈ T ↔
    f ∈ ℘ (κ ×ˢ C) ∧ ∃ α ∈ κ, f ∈ pairColorLevel c C κ α) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = pairColorNodes (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, pairColorNodes, mem_sep_iff]

theorem pairColorNode_spec {c C κ f : V} (hκ : IsOrdinal κ)
    (hf : f ∈ pairColorNodes c C κ) :
    domain f ∈ κ ∧ f ∈ pairColorLevel c C κ (domain f) := by
  obtain ⟨α, hα, hf⟩ := (mem_pairColorNodes hκ).mp hf
  rw [domain_eq_of_mem_function (mem_pairColorLevel.mp hf).1]
  exact ⟨hα, hf⟩

theorem pairColorNode_restrict {c C κ f α : V} (hκ : IsOrdinal κ)
    (hf : f ∈ pairColorNodes c C κ) (hα : α ∈ domain f) :
    f ↾ α ∈ pairColorNodes c C κ := by
  have hn := pairColorNode_spec hκ hf
  exact (mem_pairColorNodes hκ).mpr ⟨α, hκ.transitive _ hn.1 _ hα,
    pairColorLevel_restrict hn.2 ((hκ.of_mem hn.1).transitive _ hα)⟩

end FFL.FirstOrder.SetTheory
