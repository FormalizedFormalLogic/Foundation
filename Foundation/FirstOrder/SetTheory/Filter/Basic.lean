module

public import Foundation.FirstOrder.SetTheory.Cardinal.Power

/-!
# Finite sets, filters, ideals, and ultrafilters

This file develops internal finite-set induction, finite-subset cardinality, filters, ideals,
generated filters, principal filters, ultrafilters, and the ultrafilter extension theorem over
`Z` / `ZF` / `ZFC`:
- `finiteSet_induction`, `exists_finite_witness_set`, `finiteSubsets`, and small-subset arithmetic
  (`HasChoice.finiteSubsets_cardEQ`, `HasChoice.sdiff_cardEQ_of_small`),
- Proper filters (`IsFilterOn`), proper ideals (`IsIdealOn`), and the finite intersection property
  (`HasFiniteIntersectionProperty`),
- Operations on filters (`IsFilterOn.sInter`, `IsFilterOn.sUnion_of_directed`,
  `IsFilterOn.sUnion_of_chain`), `generatedFilter`, and `principalFilter`,
- Ultrafilters (`IsUltrafilterOn`), equivalence with maximal filters
  (`isUltrafilterOn_iff_isMaximalFilterOn`), and the ultrafilter extension theorem
  (`HasChoice.exists_ultrafilter_extension`, `exists_ultrafilter_extension`).

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 7]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Finite sets, induction, witnesses, and small subsets -/

section FiniteSetsZ

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- The set of all finite subsets of `X`. -/
noncomputable def finiteSubsets (X : V) : V := {s ∈ ℘ X ; IsFinite s}

@[simp] lemma mem_finiteSubsets {s X : V} : s ∈ finiteSubsets X ↔ s ⊆ X ∧ IsFinite s := by
  simp only [finiteSubsets, mem_sep_iff, mem_power_iff]

instance finiteSubsets.definable : ℒₛₑₜ-function₁[V] finiteSubsets := by
  have hd : ℒₛₑₜ-relation[V] (fun Y X ↦ ∀ s, s ∈ Y ↔ s ⊆ X ∧ IsFinite s) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = finiteSubsets (v 1) ↔ _
  simp only [mem_ext_iff, mem_finiteSubsets]

end FiniteSetsZ

section FiniteSetsZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem IsFinite.singleton (A : V) : IsFinite ({A} : V) := by
  refine IsFinite.of_cardLE_mem_ω one_mem_ω ⟨{⟨A, (0 : V)⟩ₖ}, ?_, ?_⟩
  · apply mem_function.intro
    · intro p hp
      have he : p = ⟨A, (0 : V)⟩ₖ := by simpa using hp
      subst p
      exact mem_prod_iff.mpr ⟨A, by simp, 0, by simp [one_def], rfl⟩
    · intro x hx
      have he : x = A := by simpa using hx
      subst x
      exact ⟨0, by simp, fun y hy ↦ by simpa using hy⟩
  · intro x y z hx hy
    have hx' : ⟨x, z⟩ₖ = ⟨A, (0 : V)⟩ₖ := by simpa using hx
    have hy' : ⟨y, z⟩ₖ = ⟨A, (0 : V)⟩ₖ := by simpa using hy
    exact (kpair_inj (hx'.trans hy'.symm)).1

/-- Induction over internally finite sets for any definable predicate. -/
theorem finiteSet_induction {P : V → Prop} (hP : ℒₛₑₜ-predicate[V] P)
    (h0 : P ∅) (hStep : ∀ x S : V, P S → P (insert x S)) {I : V} (hI : IsFinite I) : P I := by
  obtain ⟨n, hn, he⟩ := hI
  obtain ⟨e, he⟩ := he.symm.exists_bijective
  have hf := he.1
  have hall : ∀ k ∈ (ω : V), k ⊆ n → P (image e k) := by
    apply naturalNumber_induction (fun k ↦ k ⊆ n → P (image e k)) (by zdef)
    · intro _
      have hz : image e (0 : V) = ∅ := by ext y; simp [mem_image_iff, zero_def]
      rw [hz]; exact h0
    · intro k _ ih hsn
      have hkn : k ⊆ n := fun j hj ↦ hsn j (mem_succ_iff.mpr (Or.inr hj))
      have hk : k ∈ n := hsn k (mem_succ_self k)
      have heq : image e (succ k) = insert (e ‘ k) (image e k) := by
        ext y
        simp only [mem_image_iff, mem_insert]
        constructor
        · rintro ⟨j, hj, hjy⟩
          rcases mem_succ_iff.mp hj with rfl | hj
          · exact Or.inl (value_eq_of_kpair_mem hf hjy).symm
          · exact Or.inr ⟨j, hj, hjy⟩
        · rintro (rfl | ⟨j, hj, hjy⟩)
          · obtain ⟨y, _, hky⟩ := exists_of_mem_function hf k hk
            exact ⟨k, mem_succ_self k, (value_eq_of_kpair_mem hf hky).symm ▸ hky⟩
          · exact ⟨j, mem_succ_iff.mpr (Or.inr hj), hjy⟩
      rw [heq]
      exact hStep _ _ (ih hkn)
  have hImage : image e n = I := by
    apply subset_antisymm (image_subset_of_mem_function hf)
    intro y hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp (he.2.2.symm ▸ hy)
    exact mem_image_iff.mpr ⟨x, (mem_of_mem_functions hf hxy).1, hxy⟩
  exact hImage ▸ hall n hn (subset_refl n)

theorem IsFinite.sUnion {H : V} (hH : IsFinite H) (hEach : ∀ A ∈ H, IsFinite A) :
    IsFinite (⋃ˢ H) := by
  have h := finiteSet_induction (P := fun H : V ↦ (∀ A ∈ H, IsFinite A) → IsFinite (⋃ˢ H))
    (by zdef) (fun _ ↦ by simpa using IsFinite.empty) (fun A H ih hEach ↦ by
      have hA := hEach A (mem_insert.mpr (Or.inl rfl))
      have hU := ih fun B hB ↦ hEach B (mem_insert.mpr (Or.inr hB))
      have he : ⋃ˢ insert A H = A ∪ ⋃ˢ H := by ext x; simp [mem_sUnion_iff]
      rw [he]; exact hA.union hU) hH
  exact h hEach

theorem IsFinite.bounded_in_omega {A : V} (hA : IsFinite A) (hAω : A ⊆ (ω : V)) :
    ∃ n ∈ (ω : V), A ⊆ n := by
  have h := finiteSet_induction (P := fun A : V ↦ A ⊆ (ω : V) → ∃ n ∈ (ω : V), A ⊆ n)
    (by zdef) (fun _ ↦ ⟨0, zero_mem_ω, by simp⟩) (fun x S ih hω ↦ by
      have hxω := hω x (mem_insert.mpr (Or.inl rfl))
      obtain ⟨n, hn, hSn⟩ := ih fun y hy ↦ hω y (mem_insert.mpr (Or.inr hy))
      have : IsOrdinal x := IsOrdinal.nat hxω
      have : IsOrdinal n := IsOrdinal.nat hn
      rcases IsOrdinal.subset_or_supset x n with hxn | hnx
      · refine ⟨succ n, ω_succ_closed hn, fun y hy ↦ ?_⟩
        rcases mem_insert.mp hy with rfl | hy
        · exact (IsOrdinal.subset_iff.mp hxn).elim (fun h ↦ h ▸ mem_succ_self n)
            (fun h ↦ mem_succ_iff.mpr (Or.inr h))
        · exact mem_succ_iff.mpr (Or.inr (hSn y hy))
      · refine ⟨succ x, ω_succ_closed hxω, fun y hy ↦ ?_⟩
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_succ_self _
        · exact mem_succ_iff.mpr (Or.inr (hnx y (hSn y hy)))) hA
  exact h hAω

theorem IsFinite.image_of_mem_function {f X Y A : V} (hA : IsFinite A) (hf : f ∈ Y ^ X)
    (hAX : A ⊆ X) : IsFinite (image f A) := by
  obtain ⟨n, hn, he⟩ := hA
  obtain ⟨R, hR⟩ := isWellOrderable_of_cardLE_ordinal (IsOrdinal.nat hn) he.le
  let r := f ↾ A
  have : IsFunction f := IsFunction.of_mem hf
  have : IsFunction r := IsFunction.restrict f A
  have hDom : domain r = A := by
    rw [domain_restrict_eq, domain_eq_of_mem_function hf]
    exact inter_eq_right_of_subset hAX
  have hr : r ∈ (image f A) ^ A := by
    have h := IsFunction.mem_function r
    rwa [hDom] at h
  exact IsFinite.of_cardLE_mem_ω hn ((hR.cardLE_of_surjective hr rfl).trans he.le)

lemma IsFinite.power {X : V} (hX : IsFinite X) : IsFinite (℘ X) := by
  obtain ⟨n, hn, he⟩ := hX
  have h2Fin : IsFinite (2 : V) := IsFinite.of_mem_ω two_mem_ω
  exact (h2Fin.function_nat hn).of_cardLE (he.le.power.trans (two_pow_cardEQ_power n).ge)

/-- Finitely many nonempty definable requirements admit a finite witness set (in `ZF`). -/
theorem exists_finite_witness_set {I X : V} {R : V → V → Prop}
    (hR : ℒₛₑₜ-relation[V] R) (hFin : IsFinite I)
    (hExists : ∀ i ∈ I, ∃ x ∈ X, R i x) :
    ∃ S : V, S ⊆ X ∧ IsFinite S ∧ ∀ i ∈ I, ∃ x ∈ S, R i x := by
  have h := finiteSet_induction
    (P := fun J : V ↦ (∀ i ∈ J, ∃ x ∈ X, R i x) →
      ∃ S : V, S ⊆ X ∧ IsFinite S ∧ ∀ i ∈ J, ∃ x ∈ S, R i x) (by zdef)
    (fun _ ↦ ⟨∅, by simp, IsFinite.empty, fun _ hi ↦ (not_mem_empty hi).elim⟩)
    (fun i J ih hJ ↦ by
      obtain ⟨x, hxX, hxR⟩ := hJ i (by simp)
      obtain ⟨S, hSX, hSfin, hS⟩ := ih fun j hj ↦ hJ j (mem_insert.mpr (Or.inr hj))
      refine ⟨insert x S, fun y hy ↦ (mem_insert.mp hy).elim (fun h ↦ h ▸ hxX) (hSX y),
        (IsFinite.singleton x).union hSfin |>.of_subset (fun y hy ↦ by
          rcases mem_insert.mp hy with rfl | hy
          · exact mem_union_iff.mpr (Or.inl (by simp))
          · exact mem_union_iff.mpr (Or.inr hy)), fun j hj ↦ ?_⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨x, by simp, hxR⟩
      · obtain ⟨y, hyS, hyR⟩ := hS j hj
        exact ⟨y, mem_insert.mpr (Or.inr hyS), hyR⟩) hFin
  exact h hExists

lemma finiteSubsets_eq_subsetsBelow_omega (X : V) :
    finiteSubsets X = subsetsBelowCardinality X ω := by
  ext s
  simp only [mem_finiteSubsets, mem_subsetsBelowCardinality]
  exact ⟨fun ⟨hs, n, hn, he⟩ ↦ ⟨hs, n, hn, isCardinal_of_mem_ω hn, he⟩,
    fun ⟨hs, n, hn, _, he⟩ ↦ ⟨hs, n, hn, he⟩⟩

lemma finite_power_cardLE_infinite_cardinal {κ n : V} (hκ : IsCardinal κ)
    (hωκ : (ω : V) ⊆ κ) (hn : n ∈ (ω : V)) : κ ^ n ≤# κ := by
  apply naturalNumber_induction (fun n ↦ κ ^ n ≤# κ) (by zdef) ?_ ?_ n hn
  · have hZero : κ ^ (0 : V) = (1 : V) := by
      ext f
      simp only [mem_function_iff, zero_def, empty_prod, subset_empty_iff_eq_empty,
        not_mem_empty, false_implies, forall_const, and_true, one_def', mem_singleton_iff]
    rw [hZero]
    exact cardLE_of_subset (subset_trans (isCardinal_ω.1.transitive _ one_mem_ω) hωκ)
  · intro k _ ih
    exact (function_insert_cardLE_prod κ k k).trans
      ((ih.prod (CardLE.refl κ)).trans (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).le)

lemma base_cardLE_finiteSubsets (X : V) : X ≤# finiteSubsets X := by
  have hFdef : ℒₛₑₜ-function₁[V] (fun x : V ↦ ({x} : V)) := by zdef
  have hMap : ∀ x ∈ X, ({x} : V) ∈ finiteSubsets X := fun x hx ↦
    mem_finiteSubsets.mpr ⟨fun y hy ↦ (mem_singleton_iff.mp hy) ▸ hx, IsFinite.singleton x⟩
  refine ⟨graphOfDefinable X (finiteSubsets X) (fun x ↦ {x}) hFdef,
    graphOfDefinable_mem_function hFdef hMap, fun x y z hx hy ↦ ?_⟩
  have hx' := kpair_mem_graphOfDefinable_iff.mp hx
  have hy' := kpair_mem_graphOfDefinable_iff.mp hy
  have heq : ({x} : V) = {y} := hx'.2.2.symm.trans hy'.2.2
  exact mem_singleton_iff.mp (heq ▸ (by simp : x ∈ ({x} : V)))

/-- The finite subsets of an infinite cardinal `κ` have cardinality `κ` (under AC). -/
theorem HasChoice.finiteSubsets_cardEQ (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) : finiteSubsets κ ≋ κ := by
  have hInf : ¬ IsFinite κ := fun h ↦ h.not_cardLE_of_omega_subset hωκ (CardLE.refl κ)
  have he := hAC.subsetsBelowCardinality_cardEQ hInf isCardinal_ω one_mem_ω (cardLE_of_subset hωκ)
  rw [card_eq_self_of_isCardinal hκ] at he
  have hBound : cardinalPowerBelow κ ω ⊆ κ := cardinalPowerBelow_subset fun n hn _ ↦ by
    simpa only [card_eq_self_of_isCardinal hκ] using
      hAC.card_mono (finite_power_cardLE_infinite_cardinal hκ hωκ hn)
  refine ⟨?_, base_cardLE_finiteSubsets κ⟩
  rw [finiteSubsets_eq_subsetsBelow_omega]
  exact he.le.trans (cardLE_of_subset hBound)

theorem HasChoice.finiteSubsets_cardEQ_of_cardEQ (hAC : HasChoice V) {X κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hX : X ≋ κ) : finiteSubsets X ≋ κ := by
  have hInf : ¬ IsFinite X := fun h ↦ h.not_cardLE_of_omega_subset hωκ hX.ge
  have hκInf : ¬ IsFinite κ := fun h ↦ h.not_cardLE_of_omega_subset hωκ (CardLE.refl κ)
  have hCard : card X = κ := (hAC.card_eq_of_cardEQ hX).trans (card_eq_self_of_isCardinal hκ)
  have heX := hAC.subsetsBelowCardinality_cardEQ hInf isCardinal_ω one_mem_ω
    ((cardLE_of_subset hωκ).trans hX.ge)
  have heκ := hAC.subsetsBelowCardinality_cardEQ hκInf isCardinal_ω one_mem_ω (cardLE_of_subset hωκ)
  rw [hCard] at heX
  rw [card_eq_self_of_isCardinal hκ] at heκ
  rw [← finiteSubsets_eq_subsetsBelow_omega] at heX heκ
  exact (heX.trans heκ.symm).trans (hAC.finiteSubsets_cardEQ hκ hωκ)

lemma IsFinite.cardLE_of_omega_subset {A κ : V} (hA : IsFinite A) (hωκ : (ω : V) ⊆ κ) :
    A ≤# κ := by
  obtain ⟨n, hn, he⟩ := hA
  exact he.le.trans (cardLE_of_subset (subset_trans (isCardinal_ω.1.transitive _ hn) hωκ))

lemma HasChoice.union_cardLE_of_bound (hAC : HasChoice V) {A B κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hA : A ≤# κ) (hB : B ≤# κ) : A ∪ B ≤# κ := by
  let H : V := {A} ∪ {B}
  have hFin : IsFinite H := (IsFinite.singleton A).union (IsFinite.singleton B)
  have hBound : ∀ C ∈ H, C ≤# κ := fun C hC ↦
    (mem_union_iff.mp hC).elim (fun h ↦ (mem_singleton_iff.mp h).symm ▸ hA)
      (fun h ↦ (mem_singleton_iff.mp h).symm ▸ hB)
  have hEq : ⋃ˢ H = A ∪ B := by ext x; simp [H]
  rw [← hEq]
  exact hAC.sUnion_cardLE_of_bound hκ hωκ (hFin.cardLE_of_omega_subset hωκ) hBound

/-- A finite union of two `< κ`-sized sets has size `< κ`, even when `κ` is singular. -/
lemma HasChoice.union_cardLT (hAC : HasChoice V) {A B κ : V}
    (hωκ : (ω : V) ⊆ κ) (hA : A <# κ) (hB : B <# κ) : A ∪ B <# κ := by
  have hOrdered : ∀ X Y : V, X <# κ → Y <# κ → X ≤# Y → X ∪ Y <# κ := by
    intro X Y _hX hY hXY
    by_cases hFin : IsFinite Y
    · have hU : IsFinite (X ∪ Y) := (hFin.of_cardLE hXY).union hFin
      exact ⟨hU.cardLE_of_omega_subset hωκ, hU.not_cardLE_of_omega_subset hωκ⟩
    · have hc := hAC.card_spec Y
      have hω := hAC.omega_subset_card_of_infinite hFin
      have hU := (hAC.union_cardLE_of_bound hc.1 hω (hXY.trans hc.2.ge) hc.2.ge).trans hc.2.le
      exact ⟨hU.trans hY.1, fun h ↦ hY.2 (h.trans hU)⟩
  have ha := hAC.card_spec A
  have hb := hAC.card_spec B
  have : IsOrdinal (card A) := ha.1.1
  have : IsOrdinal (card B) := hb.1.1
  rcases IsOrdinal.subset_or_supset (card A) (card B) with h | h
  · exact hOrdered A B hA hB (ha.2.ge.trans ((cardLE_of_subset h).trans hb.2.le))
  · simpa only [union_comm] using
      hOrdered B A hB hA (hb.2.ge.trans ((cardLE_of_subset h).trans ha.2.le))

/-- Removing fewer than `κ` points from a `κ`-sized set leaves a `κ`-sized set. -/
theorem HasChoice.sdiff_cardEQ_of_small (hAC : HasChoice V) {X D κ : V}
    (hωκ : (ω : V) ⊆ κ) (hX : X ≋ κ) (hD : D <# κ) : X \ D ≋ κ := by
  have hUpper : X \ D ≤# κ :=
    (cardLE_of_subset fun x hx ↦ (mem_sdiff_iff.mp hx).1).trans hX.le
  refine ⟨hUpper, ?_⟩
  by_contra hNo
  have hUnion := hAC.union_cardLT hωκ ⟨hUpper, hNo⟩ hD
  refine hUnion.2 (hX.ge.trans (cardLE_of_subset fun x hx ↦ ?_))
  by_cases hxD : x ∈ D
  · exact mem_union_iff.mpr (Or.inr hxD)
  · exact mem_union_iff.mpr (Or.inl (mem_sdiff_iff.mpr ⟨hx, hxD⟩))

end FiniteSetsZF

/-! ### Filters, ideals, generated filters, and ultrafilters -/

section FiltersZ

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- A proper filter on `X`. -/
structure IsFilterOn (F X : V) : Prop where
  subset_space : ∀ A ∈ F, A ⊆ X
  space_mem : X ∈ F
  empty_not_mem : ∅ ∉ F
  inter_mem : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F
  upward : ∀ A ∈ F, ∀ B : V, A ⊆ B → B ⊆ X → B ∈ F

/-- A proper ideal on `X`. -/
structure IsIdealOn (I X : V) : Prop where
  subset_space : ∀ A ∈ I, A ⊆ X
  empty_mem : ∅ ∈ I
  space_not_mem : X ∉ I
  union_mem : ∀ A ∈ I, ∀ B ∈ I, A ∪ B ∈ I
  downward : ∀ A ∈ I, ∀ B : V, B ⊆ A → B ∈ I

instance IsFilterOn.definable : ℒₛₑₜ-relation[V] IsFilterOn := by
  have hd : ℒₛₑₜ-relation[V] (fun F X : V ↦
      (∀ A ∈ F, A ⊆ X) ∧ X ∈ F ∧ ∅ ∉ F ∧
      (∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) ∧
      (∀ A ∈ F, ∀ B : V, A ⊆ B → B ⊆ X → B ∈ F)) := by zdef
  refine hd.of_iff fun v ↦
    ⟨fun h ↦ ⟨h.subset_space, h.space_mem, h.empty_not_mem, h.inter_mem, h.upward⟩,
     fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

instance IsIdealOn.definable : ℒₛₑₜ-relation[V] IsIdealOn := by
  have hd : ℒₛₑₜ-relation[V] (fun I X : V ↦
      (∀ A ∈ I, A ⊆ X) ∧ ∅ ∈ I ∧ X ∉ I ∧
      (∀ A ∈ I, ∀ B ∈ I, A ∪ B ∈ I) ∧
      (∀ A ∈ I, ∀ B : V, B ⊆ A → B ∈ I)) := by zdef
  refine hd.of_iff fun v ↦
    ⟨fun h ↦ ⟨h.subset_space, h.empty_mem, h.space_not_mem, h.union_mem, h.downward⟩,
     fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Every nonempty finite subfamily of `F` has nonempty intersection. -/
def HasFiniteIntersectionProperty (F : V) : Prop :=
  ∀ H : V, H ⊆ F → IsFinite H → IsNonempty H → IsNonempty (⋂ˢ H)

instance HasFiniteIntersectionProperty.definable :
    ℒₛₑₜ-predicate[V] HasFiniteIntersectionProperty := by
  unfold HasFiniteIntersectionProperty
  zdef

theorem IsFilterOn.nonempty {F X : V} (h : IsFilterOn F X) : IsNonempty F := ⟨X, h.space_mem⟩

theorem IsIdealOn.nonempty {I X : V} (h : IsIdealOn I X) : IsNonempty I := ⟨∅, h.empty_mem⟩

theorem IsFilterOn.of_nonempty {F X : V}
    (hSub : ∀ A ∈ F, A ⊆ X) (hNe : IsNonempty F) (hEmpty : ∅ ∉ F)
    (hInter : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F)
    (hUp : ∀ A ∈ F, ∀ B : V, A ⊆ B → B ⊆ X → B ∈ F) : IsFilterOn F X := by
  obtain ⟨A, hA⟩ := hNe
  exact ⟨hSub, hUp A hA X (hSub A hA) (subset_refl X), hEmpty, hInter, hUp⟩

theorem IsIdealOn.of_nonempty {I X : V}
    (hSub : ∀ A ∈ I, A ⊆ X) (hNe : IsNonempty I) (hSpace : X ∉ I)
    (hUnion : ∀ A ∈ I, ∀ B ∈ I, A ∪ B ∈ I)
    (hDown : ∀ A ∈ I, ∀ B : V, B ⊆ A → B ∈ I) : IsIdealOn I X := by
  obtain ⟨A, hA⟩ := hNe
  exact ⟨hSub, hDown A hA ∅ (by simp), hSpace, hUnion, hDown⟩

theorem IsFilterOn.member_nonempty {F X A : V} (h : IsFilterOn F X) (hA : A ∈ F) :
    IsNonempty A :=
  ne_empty_iff_isNonempty.mp fun he ↦ h.empty_not_mem (he ▸ hA)

theorem IsFilterOn.space_nonempty {F X : V} (h : IsFilterOn F X) : IsNonempty X :=
  h.member_nonempty h.space_mem

theorem IsIdealOn.space_nonempty {I X : V} (h : IsIdealOn I X) : IsNonempty X :=
  ne_empty_iff_isNonempty.mp fun he ↦ h.space_not_mem (he.symm ▸ h.empty_mem)

theorem HasFiniteIntersectionProperty.of_subset {F G : V}
    (h : HasFiniteIntersectionProperty F) (hGF : G ⊆ F) : HasFiniteIntersectionProperty G :=
  fun H hH hFin hNe ↦ h H (subset_trans hH hGF) hFin hNe

theorem IsFilterOn.sInter {K X : V} (hK : IsNonempty K)
    (h : ∀ F ∈ K, IsFilterOn F X) : IsFilterOn (⋂ˢ K) X := by
  have ⟨F₀, hF₀⟩ := hK
  exact ⟨fun A hA ↦ (h F₀ hF₀).subset_space A (mem_sInter_iff_of_nonempty.mp hA F₀ hF₀),
    mem_sInter_iff_of_nonempty.mpr fun F hF ↦ (h F hF).space_mem,
    fun he ↦ (h F₀ hF₀).empty_not_mem (mem_sInter_iff_of_nonempty.mp he F₀ hF₀),
    fun A hA B hB ↦ mem_sInter_iff_of_nonempty.mpr fun F hF ↦
      (h F hF).inter_mem A (mem_sInter_iff_of_nonempty.mp hA F hF) B
        (mem_sInter_iff_of_nonempty.mp hB F hF),
    fun A hA B hAB hBX ↦ mem_sInter_iff_of_nonempty.mpr fun F hF ↦
      (h F hF).upward A (mem_sInter_iff_of_nonempty.mp hA F hF) B hAB hBX⟩

theorem IsFilterOn.sUnion_of_directed {K X : V} (hK : IsNonempty K)
    (h : ∀ F ∈ K, IsFilterOn F X)
    (hDir : ∀ F ∈ K, ∀ G ∈ K, ∃ H ∈ K, F ⊆ H ∧ G ⊆ H) : IsFilterOn (⋃ˢ K) X := by
  obtain ⟨F₀, hF₀⟩ := hK
  refine ⟨fun A hA ↦ ?_, mem_sUnion_iff.mpr ⟨F₀, hF₀, (h F₀ hF₀).space_mem⟩, fun he ↦ ?_,
    fun A hA B hB ↦ ?_, fun A hA B hAB hBX ↦ ?_⟩
  · obtain ⟨F, hF, hAF⟩ := mem_sUnion_iff.mp hA
    exact (h F hF).subset_space A hAF
  · obtain ⟨F, hF, heF⟩ := mem_sUnion_iff.mp he
    exact (h F hF).empty_not_mem heF
  · obtain ⟨F, hF, hAF⟩ := mem_sUnion_iff.mp hA
    obtain ⟨G, hG, hBG⟩ := mem_sUnion_iff.mp hB
    obtain ⟨H, hH, hFH, hGH⟩ := hDir F hF G hG
    exact mem_sUnion_iff.mpr ⟨H, hH, (h H hH).inter_mem A (hFH A hAF) B (hGH B hBG)⟩
  · obtain ⟨F, hF, hAF⟩ := mem_sUnion_iff.mp hA
    exact mem_sUnion_iff.mpr ⟨F, hF, (h F hF).upward A hAF B hAB hBX⟩

theorem IsFilterOn.sUnion_of_chain {K X : V} (hK : IsNonempty K)
    (h : ∀ F ∈ K, IsFilterOn F X)
    (hChain : ∀ F ∈ K, ∀ G ∈ K, F ⊆ G ∨ G ⊆ F) : IsFilterOn (⋃ˢ K) X :=
  IsFilterOn.sUnion_of_directed hK h fun F hF G hG ↦
    (hChain F hF G hG).elim (fun hFG ↦ ⟨G, hG, hFG, subset_refl G⟩)
      (fun hGF ↦ ⟨F, hF, subset_refl F, hGF⟩)

/-- Intersection relative to `X`, so the empty family has intersection `X`. -/
noncomputable def intersectionWithin (X H : V) : V := {x ∈ X ; ∀ A ∈ H, x ∈ A}

@[simp] lemma mem_intersectionWithin {X H x : V} :
    x ∈ intersectionWithin X H ↔ x ∈ X ∧ ∀ A ∈ H, x ∈ A := mem_sep_iff

instance intersectionWithin.definable : ℒₛₑₜ-function₂[V] intersectionWithin := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Y X H ↦ ∀ x : V, x ∈ Y ↔ x ∈ X ∧ ∀ A ∈ H, x ∈ A) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = intersectionWithin (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_intersectionWithin]

@[simp] theorem intersectionWithin_empty (X : V) : intersectionWithin X ∅ = X := by
  ext x; simp

theorem intersectionWithin_eq_sInter {X H : V} (hH : IsNonempty H)
    (hSub : ∀ A ∈ H, A ⊆ X) : intersectionWithin X H = ⋂ˢ H := by
  have ⟨A, hA⟩ := hH
  ext x
  simp only [mem_intersectionWithin, mem_sInter_iff_of_nonempty]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSub A hA x (h A hA), h⟩⟩

theorem intersectionWithin_union (X H J : V) :
    intersectionWithin X (H ∪ J) = intersectionWithin X H ∩ intersectionWithin X J := by
  ext x
  simp only [mem_intersectionWithin, mem_inter_iff, mem_union_iff]
  grind

/-- The filter on `X` generated by `S`: supersets in `℘ X` of finite intersections from `S`. -/
noncomputable def generatedFilter (S X : V) : V :=
  {A ∈ ℘ X ; ∃ H : V, H ⊆ S ∧ IsFinite H ∧ intersectionWithin X H ⊆ A}

@[simp] lemma mem_generatedFilter {S X A : V} :
    A ∈ generatedFilter S X ↔
      A ⊆ X ∧ ∃ H : V, H ⊆ S ∧ IsFinite H ∧ intersectionWithin X H ⊆ A := by
  simp [generatedFilter, mem_power_iff]

instance generatedFilter.definable : ℒₛₑₜ-function₂[V] generatedFilter := by
  have hd : ℒₛₑₜ-relation₃[V] (fun F S X ↦ ∀ A : V, A ∈ F ↔ A ⊆ X ∧
      ∃ H : V, H ⊆ S ∧ IsFinite H ∧ intersectionWithin X H ⊆ A) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = generatedFilter (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_generatedFilter]

@[simp] theorem generatedFilter_empty (X : V) : generatedFilter ∅ X = {X} := by
  ext A
  rw [mem_generatedFilter]
  constructor
  · rintro ⟨hAX, H, hH, _, hHA⟩
    have he : H = ∅ := subset_empty_iff_eq_empty.mp hH
    rw [he, intersectionWithin_empty] at hHA
    simpa using subset_antisymm hAX hHA
  · intro hA
    have he : A = X := by simpa using hA
    subst A
    exact ⟨subset_refl X, ∅, by simp, IsFinite.empty, by simp⟩

/-- Supersets of `A` inside `X` (a proper filter when `A ⊆ X` is nonempty). -/
noncomputable def principalFilter (A X : V) : V := {B ∈ ℘ X ; A ⊆ B}

@[simp] lemma mem_principalFilter {A X B : V} : B ∈ principalFilter A X ↔ B ⊆ X ∧ A ⊆ B := by
  simp only [principalFilter, mem_sep_iff, mem_power_iff]

instance principalFilter.definable : ℒₛₑₜ-function₂[V] principalFilter := by
  have hd : ℒₛₑₜ-relation₃[V] (fun F A X ↦ ∀ B, B ∈ F ↔ B ⊆ X ∧ A ⊆ B) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = principalFilter (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_principalFilter]

def IsPrincipalFilterOn (F X : V) : Prop :=
  ∃ A : V, A ⊆ X ∧ IsNonempty A ∧ F = principalFilter A X

instance IsPrincipalFilterOn.definable : ℒₛₑₜ-relation[V] IsPrincipalFilterOn := by
  unfold IsPrincipalFilterOn
  zdef

theorem principalFilter_isFilter {A X : V} (hAX : A ⊆ X) (hA : IsNonempty A) :
    IsFilterOn (principalFilter A X) X where
  subset_space _ hB := (mem_principalFilter.mp hB).1
  space_mem := mem_principalFilter.mpr ⟨subset_refl _, hAX⟩
  empty_not_mem h := by
    obtain ⟨a, ha⟩ := hA
    exact not_mem_empty ((mem_principalFilter.mp h).2 a ha)
  inter_mem _ hB _ hC := by
    have hb := mem_principalFilter.mp hB
    have hc := mem_principalFilter.mp hC
    exact mem_principalFilter.mpr ⟨fun x hx ↦ hb.1 x (mem_inter_iff.mp hx).1,
      fun x hx ↦ mem_inter_iff.mpr ⟨hb.2 x hx, hc.2 x hx⟩⟩
  upward _ hB _ hBC hCX :=
    mem_principalFilter.mpr ⟨hCX, subset_trans (mem_principalFilter.mp hB).2 hBC⟩

theorem IsPrincipalFilterOn.isFilter {F X : V} (h : IsPrincipalFilterOn F X) : IsFilterOn F X := by
  obtain ⟨_, hAX, hA, rfl⟩ := h
  exact principalFilter_isFilter hAX hA

theorem IsFilterOn.eq_principal_of_singleton_mem {F X x : V} (hF : IsFilterOn F X)
    (hx : ({x} : V) ∈ F) : F = principalFilter {x} X := by
  ext A
  refine ⟨fun hA ↦ mem_principalFilter.mpr ⟨hF.subset_space A hA, fun z hz ↦ ?_⟩, fun hA ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hF.member_nonempty (hF.inter_mem {x} hx A hA)
    obtain ⟨hyx, hyA⟩ := mem_inter_iff.mp hy
    exact (mem_singleton_iff.mp hz).trans (mem_singleton_iff.mp hyx).symm ▸ hyA
  · have ha := mem_principalFilter.mp hA
    exact hF.upward {x} hx A ha.2 ha.1

/-- A filter able to omit every point of `X` is nonprincipal. -/
theorem not_isPrincipalFilterOn_of_omits_points {F X : V}
    (hOmit : ∀ x ∈ X, ∃ A ∈ F, x ∉ A) : ¬ IsPrincipalFilterOn F X := by
  rintro ⟨B, hBX, ⟨x, hx⟩, rfl⟩
  obtain ⟨A, hA, hxA⟩ := hOmit x (hBX x hx)
  exact hxA ((mem_principalFilter.mp hA).2 x hx)

/-- A proper filter deciding every subset of `X`. -/
def IsUltrafilterOn (F X : V) : Prop :=
  IsFilterOn F X ∧ ∀ A : V, A ⊆ X → A ∈ F ∨ X \ A ∈ F

/-- A maximal proper filter on `X`. -/
def IsMaximalFilterOn (F X : V) : Prop :=
  IsFilterOn F X ∧ ∀ G : V, IsFilterOn G X → F ⊆ G → G = F

instance IsUltrafilterOn.definable : ℒₛₑₜ-relation[V] IsUltrafilterOn := by
  unfold IsUltrafilterOn; zdef

instance IsMaximalFilterOn.definable : ℒₛₑₜ-relation[V] IsMaximalFilterOn := by
  unfold IsMaximalFilterOn; zdef

theorem IsUltrafilterOn.isFilter {F X : V} (h : IsUltrafilterOn F X) : IsFilterOn F X := h.1

theorem IsMaximalFilterOn.isFilter {F X : V} (h : IsMaximalFilterOn F X) : IsFilterOn F X := h.1

theorem IsFilterOn.complement_not_mem {F X A : V} (h : IsFilterOn F X) (hA : A ∈ F) :
    X \ A ∉ F := by
  intro hAc
  have he : A ∩ (X \ A) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_sdiff_iff, not_mem_empty, iff_false]
    exact fun hx ↦ hx.2.2 hx.1
  exact h.empty_not_mem (he ▸ h.inter_mem A hA (X \ A) hAc)

theorem IsUltrafilterOn.complement_mem_iff {F X A : V} (h : IsUltrafilterOn F X)
    (hAX : A ⊆ X) : X \ A ∈ F ↔ A ∉ F :=
  ⟨fun hAc hA ↦ h.1.complement_not_mem hA hAc, fun hA ↦ (h.2 A hAX).resolve_left hA⟩

theorem IsUltrafilterOn.isMaximal {F X : V} (h : IsUltrafilterOn F X) :
    IsMaximalFilterOn F X := by
  refine ⟨h.1, fun G hG hFG ↦ subset_antisymm (fun A hAG ↦ ?_) hFG⟩
  by_contra hAF
  exact hG.complement_not_mem hAG (hFG _ ((h.2 A (hG.subset_space A hAG)).resolve_left hAF))

theorem IsFilterOn.inter_nonempty_of_complement_not_mem {F X A B : V}
    (h : IsFilterOn F X) (hAc : X \ A ∉ F) (hB : B ∈ F) : IsNonempty (B ∩ A) := by
  apply ne_empty_iff_isNonempty.mp
  intro he
  refine hAc (h.upward B hB (X \ A) (fun x hx ↦ mem_sdiff_iff.mpr
    ⟨h.subset_space B hB x hx, fun hxA ↦ not_mem_empty (he ▸ mem_inter_iff.mpr ⟨hx, hxA⟩)⟩)
    (fun _ hx ↦ (mem_sdiff_iff.mp hx).1))

theorem IsUltrafilterOn.isPrincipal_iff_singleton_mem {F X : V} (hF : IsUltrafilterOn F X) :
    IsPrincipalFilterOn F X ↔ ∃ x ∈ X, ({x} : V) ∈ F := by
  constructor
  · rintro ⟨A, hAX, ⟨x, hx⟩, hEq⟩
    have hxX := hAX x hx
    refine ⟨x, hxX, ?_⟩
    have hsX : ({x} : V) ⊆ X := fun _ hy ↦ (mem_singleton_iff.mp hy) ▸ hxX
    rcases hF.2 {x} hsX with h | h
    · exact h
    · exact ((mem_sdiff_iff.mp ((mem_principalFilter.mp (hEq ▸ h)).2 x hx)).2 (by simp)).elim
  · rintro ⟨x, hx, hsing⟩
    exact ⟨{x}, fun _ hy ↦ (mem_singleton_iff.mp hy) ▸ hx, ⟨x, by simp⟩,
      hF.1.eq_principal_of_singleton_mem hsing⟩

/-- All proper filters on `X` extending `F`. -/
noncomputable def filterExtensions (F X : V) : V :=
  {G ∈ ℘ (℘ X) ; IsFilterOn G X ∧ F ⊆ G}

lemma mem_filterExtensions {F X G : V} :
    G ∈ filterExtensions F X ↔ IsFilterOn G X ∧ F ⊆ G := by
  simp only [filterExtensions, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun A hA ↦ mem_power_iff.mpr (h.1.subset_space A hA), h⟩⟩

end FiltersZ

section FiltersZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every finite subfamily of a filter has a common lower bound in the filter. -/
theorem IsFilterOn.finite_lower_bound {F X H : V} (h : IsFilterOn F X)
    (hHF : H ⊆ F) (hFin : IsFinite H) : ∃ U ∈ F, ∀ A ∈ H, U ⊆ A := by
  have hall := finiteSet_induction
    (P := fun J : V ↦ J ⊆ F → ∃ U ∈ F, ∀ A ∈ J, U ⊆ A) (by zdef)
    (fun _ ↦ ⟨X, h.space_mem, fun _ hA ↦ (not_mem_empty hA).elim⟩)
    (fun B J ih hJF ↦ by
      obtain ⟨U, hUF, hU⟩ := ih fun A hA ↦ hJF A (mem_insert.mpr (Or.inr hA))
      refine ⟨U ∩ B, h.inter_mem U hUF B (hJF B (by simp)), fun A hA x hx ↦ ?_⟩
      rcases mem_insert.mp hA with rfl | hAJ
      · exact (mem_inter_iff.mp hx).2
      · exact hU A hAJ x (mem_inter_iff.mp hx).1) hFin
  exact hall hHF

theorem IsFilterOn.sInter_mem_of_finite_nonempty {F X H : V} (h : IsFilterOn F X)
    (hHF : H ⊆ F) (hFin : IsFinite H) (hNe : IsNonempty H) : ⋂ˢ H ∈ F := by
  obtain ⟨U, hUF, hU⟩ := h.finite_lower_bound hHF hFin
  have ⟨A, hAH⟩ := hNe
  exact h.upward U hUF (⋂ˢ H) (subset_sInter_iff_of_nonempty.mpr hU)
    (subset_trans (sInter_subset_of_mem_of_nonempty hAH) (h.subset_space A (hHF A hAH)))

theorem IsFilterOn.finiteIntersectionProperty {F X : V} (h : IsFilterOn F X) :
    HasFiniteIntersectionProperty F :=
  fun _ hHF hFin hNe ↦ h.member_nonempty (h.sInter_mem_of_finite_nonempty hHF hFin hNe)

theorem subset_generatedFilter {S X : V} (hS : ∀ A ∈ S, A ⊆ X) : S ⊆ generatedFilter S X := by
  intro A hA
  refine mem_generatedFilter.mpr ⟨hS A hA, {A}, fun B hB ↦ ?_, IsFinite.singleton A,
    fun x hx ↦ (mem_intersectionWithin.mp hx).2 A (by simp)⟩
  have he : B = A := by simpa using hB
  exact he.symm ▸ hA

theorem generatedFilter_isFilterOn {S X : V} (hX : IsNonempty X)
    (hS : ∀ A ∈ S, A ⊆ X) (hFIP : HasFiniteIntersectionProperty S) :
    IsFilterOn (generatedFilter S X) X where
  subset_space _ hA := (mem_generatedFilter.mp hA).1
  space_mem := mem_generatedFilter.mpr ⟨subset_refl X, ∅, by simp, IsFinite.empty, by simp⟩
  empty_not_mem he := by
    obtain ⟨_, H, hHS, hFin, hSub⟩ := mem_generatedFilter.mp he
    rcases eq_empty_or_isNonempty H with rfl | hNe
    · rw [intersectionWithin_empty] at hSub
      obtain ⟨x, hx⟩ := hX
      exact not_mem_empty (hSub x hx)
    · rw [intersectionWithin_eq_sInter hNe fun A hA ↦ hS A (hHS A hA)] at hSub
      obtain ⟨x, hx⟩ := hFIP H hHS hFin hNe
      exact not_mem_empty (hSub x hx)
  inter_mem A hA B hB := by
    obtain ⟨hAX, H, hHS, hHFin, hHA⟩ := mem_generatedFilter.mp hA
    obtain ⟨_, J, hJS, hJFin, hJB⟩ := mem_generatedFilter.mp hB
    refine mem_generatedFilter.mpr ⟨fun x hx ↦ hAX x (mem_inter_iff.mp hx).1,
      H ∪ J, fun U hU ↦ (mem_union_iff.mp hU).elim (hHS U) (hJS U), hHFin.union hJFin, ?_⟩
    rw [intersectionWithin_union]
    exact fun x hx ↦
      mem_inter_iff.mpr ⟨hHA x (mem_inter_iff.mp hx).1, hJB x (mem_inter_iff.mp hx).2⟩
  upward _ hA _ hAB hBX := by
    obtain ⟨_, H, hHS, hFin, hHA⟩ := mem_generatedFilter.mp hA
    exact mem_generatedFilter.mpr ⟨hBX, H, hHS, hFin, subset_trans hHA hAB⟩

theorem generatedFilter_minimal {S X F : V} (hF : IsFilterOn F X) (hSF : S ⊆ F) :
    generatedFilter S X ⊆ F := by
  intro A hA
  obtain ⟨hAX, H, hHS, hFin, hHA⟩ := mem_generatedFilter.mp hA
  obtain ⟨U, hUF, hU⟩ := hF.finite_lower_bound (subset_trans hHS hSF) hFin
  exact hF.upward U hUF A (fun x hx ↦ hHA x (mem_intersectionWithin.mpr
    ⟨hF.subset_space U hUF x hx, fun B hB ↦ hU B hB x hx⟩)) hAX

theorem generatedFilter_subset_iff {S X F : V} (hF : IsFilterOn F X)
    (hS : ∀ A ∈ S, A ⊆ X) : generatedFilter S X ⊆ F ↔ S ⊆ F :=
  ⟨fun h ↦ subset_trans (subset_generatedFilter hS) h, generatedFilter_minimal hF⟩

theorem IsFilterOn.insert_hasFiniteIntersectionProperty {F X A : V}
    (h : IsFilterOn F X) (hAc : X \ A ∉ F) : HasFiniteIntersectionProperty (insert A F) := by
  intro H hH hFin hNe
  have hHF : H \ {A} ⊆ F := fun B hB ↦ by
    obtain ⟨hBH, hBA⟩ := mem_sdiff_iff.mp hB
    rcases mem_insert.mp (hH B hBH) with he | hBF
    · exact (hBA (by simp [he])).elim
    · exact hBF
  obtain ⟨U, hUF, hU⟩ := h.finite_lower_bound hHF hFin.sdiff
  obtain ⟨x, hx⟩ := h.inter_nonempty_of_complement_not_mem hAc hUF
  obtain ⟨hxU, hxA⟩ := mem_inter_iff.mp hx
  refine ⟨x, mem_sInter_iff.mpr ⟨hNe, fun B hBH ↦ ?_⟩⟩
  by_cases he : B = A
  · exact he.symm ▸ hxA
  · exact hU B (mem_sdiff_iff.mpr ⟨hBH, by simpa using he⟩) x hxU

theorem IsMaximalFilterOn.isUltrafilter {F X : V} (h : IsMaximalFilterOn F X) :
    IsUltrafilterOn F X := by
  refine ⟨h.1, fun A hAX ↦ ?_⟩
  by_cases hAc : X \ A ∈ F
  · exact Or.inr hAc
  · have hSub : ∀ B ∈ insert A F, B ⊆ X := fun B hB ↦
      (mem_insert.mp hB).elim (fun he ↦ he ▸ hAX) (h.1.subset_space B)
    have hGen := generatedFilter_isFilterOn h.1.space_nonempty hSub
      (h.1.insert_hasFiniteIntersectionProperty hAc)
    have hIncl := subset_generatedFilter hSub
    have hFG : F ⊆ generatedFilter (insert A F) X :=
      fun B hB ↦ hIncl B (mem_insert.mpr (Or.inr hB))
    exact Or.inl (h.2 _ hGen hFG ▸ hIncl A (by simp))

theorem isUltrafilterOn_iff_isMaximalFilterOn (F X : V) :
    IsUltrafilterOn F X ↔ IsMaximalFilterOn F X :=
  ⟨IsUltrafilterOn.isMaximal, IsMaximalFilterOn.isUltrafilter⟩

/-- Every proper filter extends to an ultrafilter (under Choice). -/
theorem HasChoice.exists_ultrafilter_extension (hAC : HasChoice V) {F X : V} (hF : IsFilterOn F X) :
    ∃ U : V, IsUltrafilterOn U X ∧ F ⊆ U := by
  let P := filterExtensions F X
  have hFP : F ∈ P := mem_filterExtensions.mpr ⟨hF, subset_refl F⟩
  obtain ⟨U, hUP, hMax⟩ := hAC.hasZorn P (inclusionOrder P) (inclusionOrder_isPartialOrderOn P)
    fun K hK ↦ by
      rcases eq_empty_or_isNonempty K with rfl | hNe
      · exact ⟨F, hFP, by simp⟩
      · have hEach : ∀ G ∈ K, IsFilterOn G X := fun G hG ↦ (mem_filterExtensions.mp (hK.1 G hG)).1
        have hChain : ∀ G ∈ K, ∀ H ∈ K, G ⊆ H ∨ H ⊆ G := fun G hG H hH ↦
          (hK.2 G hG H hH).imp (fun h ↦ (mem_inclusionOrder.mp h).2.2)
            (fun h ↦ (mem_inclusionOrder.mp h).2.2)
        have hUnion := IsFilterOn.sUnion_of_chain hNe hEach hChain
        obtain ⟨G, hG⟩ := hNe
        have hBound : ⋃ˢ K ∈ P := mem_filterExtensions.mpr
          ⟨hUnion, subset_trans (mem_filterExtensions.mp (hK.1 G hG)).2 (subset_sUnion_of_mem hG)⟩
        exact ⟨⋃ˢ K, hBound, fun H hH ↦ mem_inclusionOrder.mpr
          ⟨hK.1 H hH, hBound, subset_sUnion_of_mem hH⟩⟩
  have hU := mem_filterExtensions.mp hUP
  refine ⟨U, IsMaximalFilterOn.isUltrafilter ⟨hU.1, fun G hG hUG ↦ ?_⟩, hU.2⟩
  have hGP : G ∈ P := mem_filterExtensions.mpr ⟨hG, subset_trans hU.2 hUG⟩
  exact hMax G hGP (mem_inclusionOrder.mpr ⟨hUP, hGP, hUG⟩)

theorem HasChoice.exists_ultrafilter_of_finiteIntersectionProperty (hAC : HasChoice V) {S X : V}
    (hX : IsNonempty X) (hS : ∀ A ∈ S, A ⊆ X) (hFIP : HasFiniteIntersectionProperty S) :
    ∃ U : V, IsUltrafilterOn U X ∧ S ⊆ U := by
  obtain ⟨U, hU, hSub⟩ := hAC.exists_ultrafilter_extension (generatedFilter_isFilterOn hX hS hFIP)
  exact ⟨U, hU, subset_trans (subset_generatedFilter hS) hSub⟩

theorem exists_ultrafilter_extension [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖] {F X : V} (hF : IsFilterOn F X) :
    ∃ U : V, IsUltrafilterOn U X ∧ F ⊆ U :=
  hasChoice_of_models_ac.exists_ultrafilter_extension hF

theorem exists_ultrafilter_of_finiteIntersectionProperty [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖] {S X : V}
    (hX : IsNonempty X) (hS : ∀ A ∈ S, A ⊆ X) (hFIP : HasFiniteIntersectionProperty S) :
    ∃ U : V, IsUltrafilterOn U X ∧ S ⊆ U :=
  hasChoice_of_models_ac.exists_ultrafilter_of_finiteIntersectionProperty hX hS hFIP

end FiltersZF

end FFL.FirstOrder.SetTheory
