module

public import Foundation.FirstOrder.SetTheory.Measure.Basic
public import Foundation.FirstOrder.SetTheory.Topology.Basic
public import Foundation.FirstOrder.SetTheory.Cardinal.Choice
public import Foundation.FirstOrder.SetTheory.Choice.Basic
public import Foundation.FirstOrder.SetTheory.Filter.Basic
public import Foundation.FirstOrder.SetTheory.Order.OrderType

/-!
# Foundations for Descriptive Set Theory and Outer Measures

This file collects the foundational combinatorics and set-algebra tools used
across descriptive set theory and Carathéodory outer measure theory:

- countable choice selection (`HasCountableChoice.select_definable_relation`),
  countable unions of countable sets (`HasCountableChoice.sUnion_countable`,
  `HasCountableChoice.sUnion_mem_omegaOne`), and countable-domain cover and
  power-set selectors in $\mathrm{ZF}$ (`exists_countableCoverSelector`,
  `exists_countablePowerChoice`, `exists_countable_empty_padded_enumeration`);
- finite definable choice (`exists_function_on_finite_of_definableRelation`),
  finite increment partitions, common refinements, and finite partition
  assembly (`finite_partition_refinement_assembly`);
- successor extension of set-coded functions (`functionAppend`);
- raw symmetric difference (`setSymmetricDifference`);
- generated $\sigma$-algebras (`generatedSigmaAlgebra`) and Borel sets
  (`borelSets`) of internal topological spaces.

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

/-! ### Countable choice, countable selectors, and countable unions -/

/-- Countable choice suffices to select a definable total relation on a countable domain. -/
theorem HasCountableChoice.select_definable_relation (hCC : HasCountableChoice V)
    {I Y : V} (hI : I ≤# (ω : V)) (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) (hTotal : ∀ i ∈ I, ∃ y ∈ Y, R i y) :
    ∃ f ∈ Y ^ I, ∀ i ∈ I, R i (f ‘ i) := by
  have : ℒₛₑₜ-relation[V] R := hR
  obtain ⟨e, he, hei⟩ := hI
  let C : V → V := fun n ↦ sep (Y ∪ {(∅ : V)})
    (fun y ↦ (∃ i ∈ I, e ‘ i = n ∧ y ∈ Y ∧ R i y) ∨ (n ∉ range e ∧ y = ∅)) (by zdef)
  have hCd : ℒₛₑₜ-function₁[V] C := by
    have hd : ℒₛₑₜ-relation[V] (fun z n ↦ ∀ y, y ∈ z ↔
        y ∈ Y ∪ {(∅ : V)} ∧
          ((∃ i ∈ I, e ‘ i = n ∧ y ∈ Y ∧ R i y) ∨ (n ∉ range e ∧ y = ∅))) := by zdef
    apply hd.of_iff
    intro v
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  have hNe (n : V) : IsNonempty (C n) := by
    by_cases hnr : n ∈ range e
    · obtain ⟨i, hin⟩ := mem_range_iff.mp hnr
      have hi := (mem_of_mem_functions he hin).1
      obtain ⟨y, hy, hRy⟩ := hTotal i hi
      exact ⟨y, mem_sep_iff.mpr ⟨mem_union_iff.mpr (Or.inl hy),
        Or.inl ⟨i, hi, value_eq_of_kpair_mem he hin, hy, hRy⟩⟩⟩
    · exact ⟨∅, mem_sep_iff.mpr ⟨by simp, Or.inr ⟨hnr, rfl⟩⟩⟩
  have hAMap : ∀ n ∈ (ω : V), C n ∈ ℘ (Y ∪ {(∅ : V)}) := fun _ _ ↦ mem_power_iff.mpr sep_subset
  let A := graphOfDefinable ω (℘ (Y ∪ {(∅ : V)})) C hCd
  have hA : A ∈ (℘ (Y ∪ {(∅ : V)})) ^ (ω : V) := graphOfDefinable_mem_function hCd hAMap
  have hAv (n : V) (hn : n ∈ (ω : V)) : A ‘ n = C n := value_graphOfDefinable hCd hAMap hn
  obtain ⟨c, _, hcChoice⟩ := hCC A
    ⟨IsFunction.of_mem hA, domain_eq_of_mem_function hA, fun n hn ↦ hAv n hn ▸ hNe n⟩
  have hSelected (i : V) (hi : i ∈ I) : c ‘ (e ‘ i) ∈ Y ∧ R i (c ‘ (e ‘ i)) := by
    have hni := range_subset_of_mem_function he _ (value_mem_range he hi)
    have hci := hcChoice (e ‘ i) hni
    rw [hAv _ hni] at hci
    obtain ⟨_, hrel⟩ := mem_sep_iff.mp hci
    rcases hrel with ⟨j, hj, hji, hyY, hRj⟩ | ⟨hnot, _⟩
    · obtain ⟨u, hu, _⟩ := exists_unique_of_mem_function he j hj
      obtain ⟨v, hv, _⟩ := exists_unique_of_mem_function he i hi
      have huv : u = v := (value_eq_of_kpair_mem he hu).symm.trans
        (hji.trans (value_eq_of_kpair_mem he hv))
      subst v
      have hji' := hei j i u hu hv
      subst j
      exact ⟨hyY, hRj⟩
    · exact False.elim (hnot (value_mem_range he hi))
  have hfDef : ℒₛₑₜ-function₁[V] (fun i ↦ c ‘ (e ‘ i)) := by zdef
  have hfMap : ∀ i ∈ I, c ‘ (e ‘ i) ∈ Y := fun i hi ↦ (hSelected i hi).1
  let f := graphOfDefinable I Y (fun i ↦ c ‘ (e ‘ i)) hfDef
  have hf : f ∈ Y ^ I := graphOfDefinable_mem_function hfDef hfMap
  refine ⟨f, hf, fun i hi ↦ ?_⟩
  rw [value_graphOfDefinable hfDef hfMap hi]
  exact (hSelected i hi).2

/-- Enumerate every admissible witness in a countably coded set `B`, padding missing codes with
the least admissible witness (without choice). -/
theorem exists_countableCoverSelector {I B e : V} {R : V → V → Prop}
    (he : e ∈ (ω : V) ^ B) (hei : Injective e) (hR : ℒₛₑₜ-relation[V] R)
    (hTotal : ∀ i ∈ I, ∃ W ∈ B, R i W) :
    ∃ f ∈ B ^ (I ×ˢ (ω : V)),
      (∀ i ∈ I, ∀ k ∈ (ω : V), R i (f ‘ ⟨i, k⟩ₖ)) ∧
      ∀ i ∈ I, ∀ W ∈ B, R i W → ∃ k ∈ (ω : V), f ‘ ⟨i, k⟩ₖ = W := by
  have : ℒₛₑₜ-relation[V] R := hR
  obtain ⟨q, hq, hqR⟩ := exists_leastCodeSelector he hei hR hTotal
  have hqB : ∀ i ∈ I, q ‘ i ∈ B := fun i hi ↦
    range_subset_of_mem_function hq _ (value_mem_range hq hi)
  have hInjVal {W Z : V} (hW : W ∈ B) (hZ : Z ∈ B) (hEq : e ‘ W = e ‘ Z) : W = Z := by
    obtain ⟨u, _, hWu⟩ := exists_of_mem_function he W hW
    obtain ⟨v, _, hZv⟩ := exists_of_mem_function he Z hZ
    have huv : u = v := (value_eq_of_kpair_mem he hWu).symm.trans
      (hEq.trans (value_eq_of_kpair_mem he hZv))
    subst v
    exact hei W Z u hWu hZv
  let S : V → V → Prop := fun p W ↦
    (W ∈ B ∧ R (kpair.π₁ p) W ∧ e ‘ W = kpair.π₂ p) ∨
      ((¬ ∃ Z ∈ B, R (kpair.π₁ p) Z ∧ e ‘ Z = kpair.π₂ p) ∧ W = q ‘ (kpair.π₁ p))
  have : ℒₛₑₜ-relation[V] S := by unfold S; zdef
  have hUnique : ∀ p ∈ I ×ˢ (ω : V), ∃! W, W ∈ B ∧ S p W := by
    intro p hp
    obtain ⟨i, hi, k, _, rfl⟩ := mem_prod_iff.mp hp
    simp only [S, kpair.π₁_kpair, kpair.π₂_kpair]
    by_cases hExists : ∃ W ∈ B, R i W ∧ e ‘ W = k
    · obtain ⟨W, hW, hRW, hCode⟩ := hExists
      refine ⟨W, ⟨hW, Or.inl ⟨hW, hRW, hCode⟩⟩, fun Z ⟨_, hZ⟩ ↦ ?_⟩
      rcases hZ with ⟨hZ, _, hCodeZ⟩ | ⟨hNo, _⟩
      · exact hInjVal hZ hW (hCodeZ.trans hCode.symm)
      · exact (hNo ⟨W, hW, hRW, hCode⟩).elim
    · refine ⟨q ‘ i, ⟨hqB i hi, Or.inr ⟨hExists, rfl⟩⟩, fun W ⟨_, hW⟩ ↦ ?_⟩
      rcases hW with ⟨hW, hRW, hCode⟩ | ⟨_, hEq⟩
      · exact (hExists ⟨W, hW, hRW, hCode⟩).elim
      · exact hEq
  let f : V := sep ((I ×ˢ (ω : V)) ×ˢ B) (fun u ↦ S (kpair.π₁ u) (kpair.π₂ u))
    (Language.DefinableRel.comp (P := S) (by zdef) (by zdef))
  have hPair (p W : V) : ⟨p, W⟩ₖ ∈ f ↔ p ∈ I ×ˢ (ω : V) ∧ W ∈ B ∧ S p W := by
    simp only [f, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, and_assoc]
  have hf : f ∈ B ^ (I ×ˢ (ω : V)) := mem_function.intro sep_subset fun p hp ↦ by
    obtain ⟨W, ⟨hWB, hSW⟩, hU⟩ := hUnique p hp
    exact ⟨W, (hPair p W).mpr ⟨hp, hWB, hSW⟩, fun Z hZ ↦
      hU Z ((hPair p Z).mp hZ).2⟩
  have hValues (p : V) (hp : p ∈ I ×ˢ (ω : V)) : S p (f ‘ p) := by
    obtain ⟨W, _, hW⟩ := exists_of_mem_function hf p hp
    rw [value_eq_of_kpair_mem hf hW]
    exact ((hPair p W).mp hW).2.2
  refine ⟨f, hf, fun i hi k hk ↦ ?_, fun i hi W hW hRW ↦ ?_⟩
  · have h := hValues _ (kpair_mem_iff.mpr ⟨hi, hk⟩)
    simp only [S, kpair.π₁_kpair, kpair.π₂_kpair] at h
    rcases h with h | ⟨_, hEq⟩
    · exact h.2.1
    · rw [hEq]; exact hqR i hi
  · have hk := range_subset_of_mem_function he _ (value_mem_range he hW)
    refine ⟨e ‘ W, hk, value_eq_of_kpair_mem hf ((hPair _ W).mpr
      ⟨kpair_mem_iff.mpr ⟨hi, hk⟩, hW, ?_⟩)⟩
    simp only [S, kpair.π₁_kpair, kpair.π₂_kpair]
    exact Or.inl ⟨hW, hRW, trivial⟩

/-- Enumerate a countable family by inverting one injection into `ω`, padding missing codes with
`∅` so no nonempty member is repeated (without choice). -/
theorem exists_countable_empty_padded_enumeration {H : V} (hCount : H ≤# (ω : V)) :
    ∃ f ∈ (insert (∅ : V) H) ^ (ω : V),
      (∀ n ∈ (ω : V), f ‘ n ∈ H ∨ f ‘ n = ∅) ∧
      ⋃ˢ range f = ⋃ˢ H ∧
      ∀ n ∈ (ω : V), ∀ m ∈ (ω : V),
        f ‘ n ≠ ∅ → f ‘ m ≠ ∅ → f ‘ n = f ‘ m → n = m := by
  obtain ⟨e, he, hInj⟩ := hCount
  have hInv := inverse_mem_function he hInj
  have hOff (n : V) (hn : n ∉ range e) : (inverse e) ‘ n = ∅ := by
    ext z
    simp only [not_mem_empty, iff_false]
    intro hz
    obtain ⟨_, A, _, hnA⟩ := mem_sep_iff.mp hz
    exact hn (mem_range_of_kpair_mem (kpair_mem_inverse_iff.mp hnA))
  have hInside (n : V) : (inverse e) ‘ n ∈ H ∨ (inverse e) ‘ n = ∅ := by
    by_cases hn : n ∈ range e
    · exact Or.inl (range_subset_of_mem_function hInv _ (value_mem_range hInv hn))
    · exact Or.inr (hOff n hn)
  have hfDef : ℒₛₑₜ-function₁[V] (fun n ↦ (inverse e) ‘ n) := by zdef
  have hfMap : ∀ n ∈ (ω : V), (inverse e) ‘ n ∈ insert (∅ : V) H := fun n _ ↦
    (hInside n).elim (fun hn ↦ mem_insert.mpr (Or.inr hn)) (fun hn ↦ mem_insert.mpr (Or.inl hn))
  let f := graphOfDefinable ω (insert (∅ : V) H) (fun n ↦ (inverse e) ‘ n) hfDef
  have hf : f ∈ (insert (∅ : V) H) ^ (ω : V) := graphOfDefinable_mem_function hfDef hfMap
  have hValue : ∀ n ∈ (ω : V), f ‘ n = (inverse e) ‘ n :=
    fun n hn ↦ value_graphOfDefinable hfDef hfMap hn
  refine ⟨f, hf, fun n hn ↦ hValue n hn ▸ hInside n, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
      have hn := (mem_of_mem_functions hf hnA).1
      have hAValue : A = (inverse e) ‘ n :=
        (value_eq_of_kpair_mem hf hnA).symm.trans (hValue n hn)
      rcases hInside n with hAH | hEmpty
      · exact mem_sUnion_iff.mpr ⟨A, hAValue.symm ▸ hAH, hxA⟩
      · exact (not_mem_empty ((hAValue.trans hEmpty) ▸ hxA)).elim
    · intro hx
      obtain ⟨A, hAH, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hn, hAn⟩ := exists_of_mem_function he A hAH
      have hCode : (inverse e) ‘ n = A :=
        value_eq_of_kpair_mem hInv (kpair_mem_inverse_iff.mpr hAn)
      exact mem_sUnion_iff.mpr ⟨f ‘ n, value_mem_range hf hn,
        ((hValue n hn).trans hCode).symm ▸ hxA⟩
  · intro n hn m hm hNNonempty hMNonempty hEqual
    have hnR : n ∈ range e := by
      by_contra hnNot
      exact hNNonempty ((hValue n hn).trans (hOff n hnNot))
    have hmR : m ∈ range e := by
      by_contra hmNot
      exact hMNonempty ((hValue m hm).trans (hOff m hmNot))
    have hSame : (inverse e) ‘ n = (inverse e) ‘ m :=
      (hValue n hn).symm.trans (hEqual.trans (hValue m hm))
    obtain ⟨A, _, hnA⟩ := exists_of_mem_function hInv n hnR
    obtain ⟨B, _, hmB⟩ := exists_of_mem_function hInv m hmR
    have hAB : A = B := (value_eq_of_kpair_mem hInv hnA).symm.trans
      (hSame.trans (value_eq_of_kpair_mem hInv hmB))
    subst B
    exact inverse_injective he n m A hnA hmB

/-- Pairwise disjoint countable families have genuinely disjoint sequence terms when enumerated
with empty padding. -/
theorem exists_countable_disjoint_empty_padded_enumeration {H : V}
    (hCount : H ≤# (ω : V))
    (hDisjoint : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → A ∩ B = ∅) :
    ∃ f ∈ (insert (∅ : V) H) ^ (ω : V),
      ⋃ˢ range f = ⋃ˢ H ∧
      ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ≠ m → (f ‘ n) ∩ (f ‘ m) = ∅ := by
  obtain ⟨f, hf, hMembers, hUnion, hNoRepeat⟩ := exists_countable_empty_padded_enumeration hCount
  refine ⟨f, hf, hUnion, fun n hn m hm hnm ↦ ?_⟩
  rcases hMembers n hn with hN | hN
  · rcases hMembers m hm with hM | hM
    · by_cases hnEmpty : f ‘ n = ∅
      · simp only [hnEmpty, empty_inter]
      by_cases hmEmpty : f ‘ m = ∅
      · simp only [hmEmpty, inter_empty]
      exact hDisjoint _ hN _ hM fun he ↦ hnm (hNoRepeat n hn m hm hnEmpty hmEmpty he)
    · simp only [hM, inter_empty]
  · simp only [hN, empty_inter]

/-- In `ZF`, a countable set has a choice function on all of its nonempty subsets. -/
theorem exists_countablePowerChoice {X : V} (hX : X ≤# (ω : V)) :
    ∃ c ∈ X ^ nonemptySubsets X,
      ∀ A, A ⊆ X → IsNonempty A → c ‘ A ∈ A := by
  obtain ⟨e, he, hInj⟩ := hX
  let R : V → V → Prop := fun A x ↦ x ∈ X ∧ x ∈ A ∧
    ∀ y, y ∈ X → y ∈ A → e ‘ x ⊆ e ‘ y
  have : ℒₛₑₜ-relation[V] R := by unfold R; zdef
  have hUnique : ∀ A ∈ nonemptySubsets X, ∃! x, x ∈ X ∧ R A x := by
    intro A hA
    obtain ⟨hAX, hNe⟩ := mem_sep_iff.mp hA
    have hSub := mem_power_iff.mp hAX
    obtain ⟨x, hx, hUniq⟩ := exists_unique_least_code_of_countable_pred he hInj
      (P := fun x ↦ x ∈ A) (by zdef) (by obtain ⟨x, hx⟩ := hNe; exact ⟨x, hSub x hx, hx⟩)
    exact ⟨x, ⟨hx.1, hx⟩, fun y hy ↦ hUniq y hy.2⟩
  let c : V := sep (nonemptySubsets X ×ˢ X) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p))
    (Language.DefinableRel.comp (P := R) (by zdef) (by zdef))
  have hPair (A x : V) : ⟨A, x⟩ₖ ∈ c ↔ A ∈ nonemptySubsets X ∧ x ∈ X ∧ R A x := by
    simp only [c, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, and_assoc]
  have hc : c ∈ X ^ nonemptySubsets X := mem_function.intro sep_subset fun A hA ↦ by
    obtain ⟨x, ⟨hxX, hRAx⟩, hU⟩ := hUnique A hA
    exact ⟨x, (hPair A x).mpr ⟨hA, hxX, hRAx⟩, fun y hy ↦ hU y ((hPair A y).mp hy).2⟩
  refine ⟨c, hc, fun A hAX hNe ↦ ?_⟩
  have hA : A ∈ nonemptySubsets X := mem_sep_iff.mpr ⟨mem_power_iff.mpr hAX, hNe⟩
  obtain ⟨x, _, hPairAx⟩ := exists_of_mem_function hc A hA
  rw [value_eq_of_kpair_mem hc hPairAx]
  exact ((hPair A x).mp hPairAx).2.2.2.1

/-- Countably many countable sets have countable union under countable choice. -/
theorem HasCountableChoice.sUnion_countable (hCC : HasCountableChoice V)
    {H : V} (hH : H ≤# (ω : V)) (hCount : ∀ A ∈ H, A ≤# (ω : V)) :
    ⋃ˢ H ≤# (ω : V) := by
  obtain ⟨g, _, hgSpec⟩ := hCC.select_definable_relation
    (Y := ℘ ((⋃ˢ H) ×ˢ (ω : V))) hH
    (fun A f ↦ f ∈ (ω : V) ^ A ∧ Injective f) (by zdef) fun A hA ↦ by
      obtain ⟨f, hf, hfi⟩ := hCount A hA
      exact ⟨f, mem_power_iff.mpr (subset_trans (subset_prod_of_mem_function hf)
        (prod_subset_prod_of_subset (subset_sUnion_of_mem hA) (subset_refl _))), hf, hfi⟩
  obtain ⟨e, he, hei⟩ := hH
  let N : V → V := fun x ↦ sep (ω : V) (fun n ↦ ∃ A ∈ H, ⟨A, n⟩ₖ ∈ e ∧ x ∈ A) (by zdef)
  have : ℒₛₑₜ-function₁[V] N := by
    have hd : ℒₛₑₜ-relation[V] (fun B x ↦ ∀ n, n ∈ B ↔
        n ∈ (ω : V) ∧ ∃ A ∈ H, ⟨A, n⟩ₖ ∈ e ∧ x ∈ A) := by zdef
    apply hd.of_iff
    intro v
    change v 0 = N (v 1) ↔ _
    simp only [N, mem_ext_iff, mem_sep_iff]
  have hLeast (x : V) (hx : x ∈ ⋃ˢ H) : ⋂ˢ (N x) ∈ N x := by
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hn, hAn⟩ := exists_of_mem_function he A hA
    have : IsNonempty (N x) := ⟨n, mem_sep_iff.mpr ⟨hn, A, hA, hAn, hxA⟩⟩
    exact IsOrdinal.sInter_mem fun _ hn ↦ IsOrdinal.nat (mem_sep_iff.mp hn).1
  let L : V → V := fun x ↦ ⋂ˢ (N x)
  let A : V → V := fun x ↦ (inverse e) ‘ (L x)
  have hOwner (x : V) (hx : x ∈ ⋃ˢ H) : A x ∈ H ∧ x ∈ A x := by
    obtain ⟨_, B, hB, hBn, hxB⟩ := mem_sep_iff.mp (hLeast x hx)
    have hInv := inverse_mem_function he hei
    have hv : A x = B := value_eq_of_kpair_mem hInv (kpair_mem_inverse_iff.mpr hBn)
    exact hv.symm ▸ ⟨hB, hxB⟩
  let F : V → V := fun x ↦ ⟨L x, (g ‘ (A x)) ‘ x⟩ₖ
  have hFd : ℒₛₑₜ-function₁[V] F := by unfold F A L; zdef
  have hfMap : ∀ x ∈ ⋃ˢ H, F x ∈ (ω : V) ×ˢ (ω : V) := fun x hx ↦ by
    have ho := hOwner x hx
    have hi := (hgSpec (A x) ho.1).1
    exact kpair_mem_iff.mpr ⟨(mem_sep_iff.mp (hLeast x hx)).1,
      range_subset_of_mem_function hi _ (value_mem_range hi ho.2)⟩
  let f := graphOfDefinable (⋃ˢ H) ((ω : V) ×ˢ (ω : V)) F hFd
  have hf : f ∈ ((ω : V) ×ˢ (ω : V)) ^ (⋃ˢ H) := graphOfDefinable_mem_function hFd hfMap
  have hInj : Injective f := by
    intro x y p hxp hyp
    have hx := (mem_of_mem_functions hf hxp).1
    have hy := (mem_of_mem_functions hf hyp).1
    have hpx : p = F x :=
      (value_eq_of_kpair_mem hf hxp).symm.trans (value_graphOfDefinable hFd hfMap hx)
    have hpy : p = F y :=
      (value_eq_of_kpair_mem hf hyp).symm.trans (value_graphOfDefinable hFd hfMap hy)
    have hxy : F x = F y := hpx.symm.trans hpy
    have hL : L x = L y := by simpa only [F, kpair.π₁_kpair] using congrArg kpair.π₁ hxy
    have hA : A x = A y := congrArg (fun n ↦ (inverse e) ‘ n) hL
    have hValue : (g ‘ (A x)) ‘ x = (g ‘ (A x)) ‘ y := by
      have hh : (g ‘ (A x)) ‘ x = (g ‘ (A y)) ‘ y := by
        simpa only [F, kpair.π₂_kpair] using congrArg kpair.π₂ hxy
      rwa [← hA] at hh
    have ho := hOwner x hx
    have hoy : y ∈ A x := hA.symm ▸ (hOwner y hy).2
    obtain ⟨hi, hii⟩ := hgSpec (A x) ho.1
    obtain ⟨u, hu, _⟩ := exists_unique_of_mem_function hi x ho.2
    obtain ⟨v, hv, _⟩ := exists_unique_of_mem_function hi y hoy
    have huv : u = v := (value_eq_of_kpair_mem hi hu).symm.trans
      (hValue.trans (value_eq_of_kpair_mem hi hv))
    subst v
    exact hii x y u hu hv
  exact (show ⋃ˢ H ≤# (ω : V) ×ˢ (ω : V) from ⟨f, hf, hInj⟩).trans
    (prod_cardEQ_self_of_isCardinal_of_ω_subset isCardinal_ω (subset_refl _)).le

/-- Every countable subset of `ω₁` has its ordinal supremum below `ω₁`. -/
theorem HasCountableChoice.sUnion_mem_omegaOne (hCC : HasCountableChoice V)
    {H : V} (hH : H ⊆ hartogs (ω : V)) (hCount : H ≤# (ω : V)) :
    ⋃ˢ H ∈ hartogs (ω : V) := by
  have hOrd : IsOrdinal (⋃ˢ H) :=
    IsOrdinal.sUnion fun α hα ↦ (hartogs_isOrdinal (ω : V)).of_mem (hH α hα)
  have hSmall := hCC.sUnion_countable hCount fun α hα ↦ cardLE_of_mem_hartogs (hH α hα)
  have : IsOrdinal (⋃ˢ H) := hOrd
  have : IsOrdinal (hartogs (ω : V)) := hartogs_isOrdinal (ω : V)
  rcases IsOrdinal.mem_trichotomy (⋃ˢ H) (hartogs (ω : V)) with hlt | heq | hgt
  · exact hlt
  · exact False.elim (hartogs_not_cardLE (ω : V) (heq ▸ hSmall))
  · exact False.elim (hartogs_not_cardLE (ω : V)
      ((cardLE_of_subset (hOrd.transitive _ hgt)).trans hSmall))

/-- Sequence-indexed countable union of countable sets is countable under countable choice. -/
theorem HasCountableChoice.sUnion_range_countable (hCC : HasCountableChoice V)
    {f Y : V} (hf : f ∈ Y ^ (ω : V))
    (hCount : ∀ n ∈ (ω : V), f ‘ n ≤# (ω : V)) :
    ⋃ˢ range f ≤# (ω : V) := by
  have hRange : range f ≤# (ω : V) :=
    (wellOrderOn_memRelOn (α := (ω : V))).cardLE_of_surjective
      (mem_function_range_of_mem_function hf) rfl
  refine hCC.sUnion_countable hRange fun A hA ↦ ?_
  obtain ⟨n, hnA⟩ := mem_range_iff.mp hA
  have hn := (mem_of_mem_functions hf hnA).1
  exact value_eq_of_kpair_mem hf hnA ▸ hCount n hn

/-! ### Finite definable choice and finite partitions -/

/-- Finite witness selection for a definable total relation is provable internally in `ZF`. -/
theorem exists_function_on_finite_of_definableRelation {X Y : V} {P : V → V → Prop}
    (hX : IsFinite X) (hP : ℒₛₑₜ-relation[V] P)
    (hTotal : ∀ x ∈ X, ∃ y ∈ Y, P x y) :
    ∃ f ∈ Y ^ X, ∀ x ∈ X, P x (f ‘ x) := by
  have : ℒₛₑₜ-relation[V] P := hP
  have h := finiteSet_induction
    (P := fun A : V ↦ A ⊆ X → ∃ f ∈ Y ^ A, ∀ x ∈ A, P x (f ‘ x))
    (by zdef) ?_ ?_ hX
  · exact h (subset_refl X)
  · intro _
    exact ⟨∅, mem_function.intro (empty_subset _) fun _ hx ↦ (not_mem_empty hx).elim,
      fun _ hx ↦ (not_mem_empty hx).elim⟩
  · intro x A ih hAX
    have hA : A ⊆ X := fun z hz ↦ hAX z (mem_insert.mpr (Or.inr hz))
    obtain ⟨f, hf, hValues⟩ := ih hA
    by_cases hxA : x ∈ A
    · have he : insert x A = A := by
        ext z
        exact ⟨fun hz ↦ (mem_insert.mp hz).elim (fun he ↦ he.symm ▸ hxA) id,
          fun hz ↦ mem_insert.mpr (Or.inr hz)⟩
      exact he.symm ▸ ⟨f, hf, hValues⟩
    · obtain ⟨y, hy, hxy⟩ := hTotal x (hAX x (mem_insert.mpr (Or.inl rfl)))
      have : IsFunction f := IsFunction.of_mem hf
      have hxD : x ∉ domain f := by
        rw [domain_eq_of_mem_function hf]
        exact hxA
      let g := insert ⟨x, y⟩ₖ f
      have hgFn : IsFunction g := IsFunction.insert f x y hxD
      have hDom : domain g = insert x A := by
        simp only [g, domain_insert, domain_eq_of_mem_function hf]
      have hRan : range g ⊆ Y := fun z hz ↦ by
        change z ∈ range (insert ⟨x, y⟩ₖ f) at hz
        rw [range_insert] at hz
        exact (mem_insert.mp hz).elim (fun he ↦ he ▸ hy) (range_subset_of_mem_function hf z)
      have hg : g ∈ Y ^ insert x A := by
        have hh := hgFn.mem_function
        rw [hDom] at hh
        exact mem_function_of_mem_function_of_subset hh hRan
      refine ⟨g, hg, fun z hz ↦ ?_⟩
      rcases mem_insert.mp hz with rfl | hzA
      · exact (value_eq_of_kpair_mem hg (mem_insert.mpr (Or.inl rfl))).symm ▸ hxy
      · obtain ⟨w, _, hzw⟩ := exists_of_mem_function hf z hzA
        have he := (value_eq_of_kpair_mem hg (mem_insert.mpr (Or.inr hzw))).trans
          (value_eq_of_kpair_mem hf hzw).symm
        exact he.symm ▸ hValues z hzA

/-- Successive disjoint increments of a finite increasing sequence form a finite disjoint
partition of its final value. -/
theorem finite_disjoint_increment_partition {C D N Y : V}
    (hD : D ∈ Y ^ (ω : V)) (hN : N ∈ (ω : V))
    (hZero : C ‘ (0 : V) = ∅)
    (hStep : ∀ i ∈ N, C ‘ i ∪ D ‘ i = C ‘ (succ i) ∧ C ‘ i ∩ D ‘ i = ∅) :
    (D “ N) ⊆ Y ∧ IsFinite (D “ N) ∧ ⋃ˢ (D “ N) = C ‘ N ∧
      ∀ A ∈ D “ N, ∀ B ∈ D “ N, A ≠ B → A ∩ B = ∅ := by
  have hPrefix : ∀ j ∈ (ω : V), j ⊆ N → ∀ x,
      x ∈ C ‘ j ↔ ∃ i ∈ j, x ∈ D ‘ i := by
    apply naturalNumber_induction (fun j ↦ j ⊆ N → ∀ x,
      x ∈ C ‘ j ↔ ∃ i ∈ j, x ∈ D ‘ i) (by zdef)
    · intro _ x
      rw [hZero]
      simp only [not_mem_empty, false_iff, not_exists, not_and]
      intro i hi
      exact (not_mem_empty (zero_def (V := V) ▸ hi)).elim
    · intro j _ ih hs x
      have hjN := hs j (mem_succ_self j)
      have hsub : j ⊆ N := fun i hi ↦ hs i (mem_succ_iff.mpr (Or.inr hi))
      rw [← (hStep j hjN).1, mem_union_iff, ih hsub x]
      constructor
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, mem_succ_iff.mpr (Or.inr hi), hx⟩
        · exact ⟨j, mem_succ_self j, hx⟩
      · rintro ⟨i, hi, hx⟩
        rcases mem_succ_iff.mp hi with rfl | hi
        · exact Or.inr hx
        · exact Or.inl ⟨i, hi, hx⟩
  have hIndex : ∀ A ∈ D “ N, ∃ i ∈ N, A = D ‘ i := fun A hA ↦ by
    obtain ⟨i, hi, hiA⟩ := mem_image_iff.mp hA
    exact ⟨i, hi, (value_eq_of_kpair_mem hD hiA).symm⟩
  refine ⟨image_subset_of_mem_function hD,
    (IsFinite.of_mem_ω hN).image_of_mem_function hD
      (fun i hi ↦ IsOrdinal.ω.transitive _ hN _ hi), ?_, ?_⟩
  · ext x
    rw [hPrefix N hN (subset_refl N) x]
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨i, hi, rfl⟩ := hIndex A hA
      exact ⟨i, hi, hxA⟩
    · rintro ⟨i, hi, hxi⟩
      obtain ⟨y, _, hiy⟩ := exists_of_mem_function hD i (IsOrdinal.ω.transitive _ hN _ hi)
      have he := value_eq_of_kpair_mem hD hiy
      exact mem_sUnion_iff.mpr ⟨y, mem_image_iff.mpr ⟨i, hi, hiy⟩, he ▸ hxi⟩
  · intro A hA B hB hne
    obtain ⟨i, hi, rfl⟩ := hIndex A hA
    obtain ⟨j, hj, rfl⟩ := hIndex B hB
    have hiω := IsOrdinal.ω.transitive _ hN _ hi
    have hjω := IsOrdinal.ω.transitive _ hN _ hj
    ext x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
    have : IsOrdinal i := IsOrdinal.nat hiω
    have : IsOrdinal j := IsOrdinal.nat hjω
    rcases IsOrdinal.mem_trichotomy i j with hij | he | hji
    · have hxC := (hPrefix j hjω ((IsOrdinal.nat hN).transitive _ hj) x).mpr ⟨i, hij, hxi⟩
      have hbad := mem_inter_iff.mpr ⟨hxC, hxj⟩
      rw [(hStep j hj).2] at hbad
      exact not_mem_empty hbad
    · exact hne (he ▸ rfl)
    · have hxC := (hPrefix i hiω ((IsOrdinal.nat hN).transitive _ hi) x).mpr ⟨j, hji, hxj⟩
      have hbad := mem_inter_iff.mpr ⟨hxC, hxi⟩
      rw [(hStep i hi).2] at hbad
      exact not_mem_empty hbad

/-- Distinct increment positions are disjoint, even when both values are empty. -/
theorem finite_disjoint_increment_positions {C D N Y : V}
    (hD : D ∈ Y ^ (ω : V)) (hN : N ∈ (ω : V))
    (hZero : C ‘ (0 : V) = ∅)
    (hStep : ∀ i ∈ N, C ‘ i ∪ D ‘ i = C ‘ (succ i) ∧ C ‘ i ∩ D ‘ i = ∅) :
    ∀ i ∈ N, ∀ j ∈ N, i ≠ j → D ‘ i ∩ D ‘ j = ∅ := by
  have hEarlier : ∀ i ∈ N, ∀ j ∈ N, i ∈ j → D ‘ i ⊆ C ‘ j := by
    intro i hi j hj hij
    have hjω := IsOrdinal.ω.transitive _ hN _ hj
    obtain ⟨_, _, hUnion, _⟩ := finite_disjoint_increment_partition hD hjω hZero
      fun k hk ↦ hStep k ((IsOrdinal.nat hN).transitive _ hj _ hk)
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function hD i (IsOrdinal.ω.transitive _ hN _ hi)
    have hImage : D ‘ i ∈ D “ j :=
      (value_eq_of_kpair_mem hD hiy).symm ▸ mem_image_iff.mpr ⟨i, hij, hiy⟩
    intro x hx
    exact hUnion ▸ mem_sUnion_iff.mpr ⟨D ‘ i, hImage, hx⟩
  intro i hi j hj hne
  ext x
  simp only [not_mem_empty, iff_false]
  intro hx
  obtain ⟨hxi, hxj⟩ := mem_inter_iff.mp hx
  have : IsOrdinal i := IsOrdinal.nat (IsOrdinal.ω.transitive _ hN _ hi)
  have : IsOrdinal j := IsOrdinal.nat (IsOrdinal.ω.transitive _ hN _ hj)
  rcases IsOrdinal.mem_trichotomy i j with hij | he | hji
  · have hbad := mem_inter_iff.mpr ⟨hEarlier i hi j hj hij x hxi, hxj⟩
    rw [(hStep j hj).2] at hbad
    exact not_mem_empty hbad
  · exact hne he
  · have hbad := mem_inter_iff.mpr ⟨hEarlier j hj i hi hji x hxj, hxi⟩
    rw [(hStep i hi).2] at hbad
    exact not_mem_empty hbad

/-- Pairwise intersections refine two finite disjoint families. -/
theorem exists_finite_partition_common_refinement {B H K : V}
    (hH : H ⊆ B) (hK : K ⊆ B) (hHF : IsFinite H) (hKF : IsFinite K)
    (hMeet : ∀ A ∈ B, ∀ E ∈ B, A ∩ E ∈ B)
    (hHD : ∀ A ∈ H, ∀ E ∈ H, A ≠ E → A ∩ E = ∅)
    (hKD : ∀ A ∈ K, ∀ E ∈ K, A ≠ E → A ∩ E = ∅) :
    ∃ R, R ⊆ B ∧ IsFinite R ∧ ⋃ˢ R = ⋃ˢ H ∩ ⋃ˢ K ∧
      (∀ D ∈ R, ∃ A ∈ H, ∃ E ∈ K, D = A ∩ E) ∧
      (∀ A ∈ H, ∀ E ∈ K, A ∩ E ∈ R) ∧
      ∀ D ∈ R, ∀ F ∈ R, D ≠ F → D ∩ F = ∅ := by
  let T := fun z : V ↦ kpair.π₁ z ∩ kpair.π₂ z
  have hT : ℒₛₑₜ-function₁[V] T := by unfold T; zdef
  have hgMap : ∀ z ∈ H ×ˢ K, T z ∈ B := fun z hz ↦ by
    obtain ⟨A, hA, E, hE, rfl⟩ := mem_prod_iff.mp hz
    simpa only [T, kpair.π₁_kpair, kpair.π₂_kpair] using hMeet A (hH A hA) E (hK E hE)
  let g := graphOfDefinable (H ×ˢ K) B T hT
  have hg : g ∈ B ^ (H ×ˢ K) := graphOfDefinable_mem_function hT hgMap
  let R := g “ (H ×ˢ K)
  have hTag : ∀ D ∈ R, ∃ A ∈ H, ∃ E ∈ K, D = A ∩ E := fun D hD ↦ by
    obtain ⟨z, hz, hzD⟩ := mem_image_iff.mp hD
    obtain ⟨A, hA, E, hE, rfl⟩ := mem_prod_iff.mp hz
    have he : D = T ⟨A, E⟩ₖ := (value_eq_of_kpair_mem hg hzD).symm.trans
      (value_graphOfDefinable hT hgMap (kpair_mem_iff.mpr ⟨hA, hE⟩))
    exact ⟨A, hA, E, hE, by simpa only [T, kpair.π₁_kpair, kpair.π₂_kpair] using he⟩
  have hAll : ∀ A ∈ H, ∀ E ∈ K, A ∩ E ∈ R := fun A hA E hE ↦ by
    have hz : ⟨A, E⟩ₖ ∈ H ×ˢ K := kpair_mem_iff.mpr ⟨hA, hE⟩
    refine mem_image_iff.mpr ⟨⟨A, E⟩ₖ, hz, kpair_mem_graphOfDefinable_iff.mpr ⟨hz, ?_, ?_⟩⟩
    · exact hMeet A (hH A hA) E (hK E hE)
    · simp only [T, kpair.π₁_kpair, kpair.π₂_kpair]
  refine ⟨R, image_subset_of_mem_function hg,
    (hHF.prod hKF).image_of_mem_function hg (subset_refl _), ?_, hTag, hAll, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨A, hA, E, hE, rfl⟩ := hTag D hD
      obtain ⟨hxA, hxE⟩ := mem_inter_iff.mp hxD
      exact mem_inter_iff.mpr ⟨mem_sUnion_iff.mpr ⟨A, hA, hxA⟩,
        mem_sUnion_iff.mpr ⟨E, hE, hxE⟩⟩
    · intro hx
      obtain ⟨hxH, hxK⟩ := mem_inter_iff.mp hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxH
      obtain ⟨E, hE, hxE⟩ := mem_sUnion_iff.mp hxK
      exact mem_sUnion_iff.mpr ⟨A ∩ E, hAll A hA E hE, mem_inter_iff.mpr ⟨hxA, hxE⟩⟩
  · intro D hD F hF hne
    obtain ⟨A, hA, E, hE, rfl⟩ := hTag D hD
    obtain ⟨A', hA', E', hE', rfl⟩ := hTag F hF
    ext x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨hxAE, hxAE'⟩ := mem_inter_iff.mp hx
    obtain ⟨hxA, hxE⟩ := mem_inter_iff.mp hxAE
    obtain ⟨hxA', hxE'⟩ := mem_inter_iff.mp hxAE'
    by_cases heA : A = A'
    · by_cases heE : E = E'
      · exact hne (by rw [heA, heE])
      · have hbad := mem_inter_iff.mpr ⟨hxE, hxE'⟩
        rw [hKD E hE E' hE' heE] at hbad
        exact not_mem_empty hbad
    · have hbad := mem_inter_iff.mpr ⟨hxA, hxA'⟩
      rw [hHD A hA A' hA' heA] at hbad
      exact not_mem_empty hbad

/-- A finite disjoint partition using members of `B` (empty members allowed). -/
def IsFinitePartitionIn (B A J : V) : Prop :=
  J ⊆ B ∧ IsFinite J ∧ ⋃ˢ J = A ∧
    ∀ D ∈ J, ∀ F ∈ J, D ≠ F → D ∩ F = ∅

instance IsFinitePartitionIn.definable : ℒₛₑₜ-relation₃[V] IsFinitePartitionIn := by
  unfold IsFinitePartitionIn; zdef

/-- Refining each member of a finite disjoint family yields a finite disjoint family with the
same union. -/
theorem finite_partition_refinement_assembly {B H R : V}
    (hH : IsFinite H) (hR : R ∈ (℘ B) ^ H)
    (hFinite : ∀ A ∈ H, IsFinite (R ‘ A))
    (hUnion : ∀ A ∈ H, ⋃ˢ (R ‘ A) = A)
    (hParents : ∀ A ∈ H, ∀ E ∈ H, A ≠ E → A ∩ E = ∅)
    (hRows : ∀ A ∈ H, ∀ D ∈ R ‘ A, ∀ F ∈ R ‘ A, D ≠ F → D ∩ F = ∅) :
    ⋃ˢ (R “ H) ⊆ B ∧ IsFinite (⋃ˢ (R “ H)) ∧
      ⋃ˢ (⋃ˢ (R “ H)) = ⋃ˢ H ∧
      (∀ D ∈ ⋃ˢ (R “ H), ∀ F ∈ ⋃ˢ (R “ H), D ≠ F → D ∩ F = ∅) ∧
      (∀ A ∈ H, ⋃ˢ sep (⋃ˢ (R “ H)) (fun D ↦ D ⊆ A) (by zdef) = A) ∧
      ∀ D ∈ ⋃ˢ (R “ H), IsNonempty D → ∃! A, A ∈ H ∧ D ∈ R ‘ A := by
  have hTag : ∀ D ∈ ⋃ˢ (R “ H), ∃ A ∈ H, D ∈ R ‘ A := fun D hD ↦ by
    obtain ⟨J, hJ, hDJ⟩ := mem_sUnion_iff.mp hD
    obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
    exact ⟨A, hA, (value_eq_of_kpair_mem hR hAJ).symm ▸ hDJ⟩
  have hAll : ∀ A ∈ H, ∀ D ∈ R ‘ A, D ∈ ⋃ˢ (R “ H) := fun A hA D hD ↦ by
    obtain ⟨J, _, hAJ⟩ := exists_of_mem_function hR A hA
    exact mem_sUnion_iff.mpr ⟨J, mem_image_iff.mpr ⟨A, hA, hAJ⟩,
      value_eq_of_kpair_mem hR hAJ ▸ hD⟩
  have hChild : ∀ A ∈ H, ∀ D ∈ R ‘ A, D ⊆ A := fun A hA D hD x hx ↦
    hUnion A hA ▸ mem_sUnion_iff.mpr ⟨D, hD, hx⟩
  have hParentUnique : ∀ A ∈ H, ∀ E ∈ H, ∀ D,
      D ∈ R ‘ A → D ∈ R ‘ E → IsNonempty D → A = E := by
    intro A hA E hE D hDA hDE hne
    by_contra hAE
    obtain ⟨x, hx⟩ := hne
    have hbad := mem_inter_iff.mpr ⟨hChild A hA D hDA x hx, hChild E hE D hDE x hx⟩
    rw [hParents A hA E hE hAE] at hbad
    exact not_mem_empty hbad
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨A, hA, hDA⟩ := hTag D hD
    exact (mem_power_iff.mp (range_subset_of_mem_function hR _ (value_mem_range hR hA))) D hDA
  · refine (hH.image_of_mem_function hR (subset_refl H)).sUnion fun J hJ ↦ ?_
    obtain ⟨A, hA, hAJ⟩ := mem_image_iff.mp hJ
    exact value_eq_of_kpair_mem hR hAJ ▸ hFinite A hA
  · ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      obtain ⟨A, hA, hDA⟩ := hTag D hD
      exact mem_sUnion_iff.mpr ⟨A, hA, hChild A hA D hDA x hxD⟩
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      rw [← hUnion A hA] at hxA
      obtain ⟨D, hDA, hxD⟩ := mem_sUnion_iff.mp hxA
      exact mem_sUnion_iff.mpr ⟨D, hAll A hA D hDA, hxD⟩
  · intro D hD F hF hDF
    obtain ⟨A, hA, hDA⟩ := hTag D hD
    obtain ⟨E, hE, hFE⟩ := hTag F hF
    by_cases hAE : A = E
    · subst E
      exact hRows A hA D hDA F hFE hDF
    · ext x
      simp only [not_mem_empty, iff_false]
      intro hx
      obtain ⟨hxD, hxF⟩ := mem_inter_iff.mp hx
      have hbad := mem_inter_iff.mpr ⟨hChild A hA D hDA x hxD, hChild E hE F hFE x hxF⟩
      rw [hParents A hA E hE hAE] at hbad
      exact not_mem_empty hbad
  · intro A hA
    ext x
    constructor
    · intro hx
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp hx
      exact (mem_sep_iff.mp hD).2 x hxD
    · intro hx
      rw [← hUnion A hA] at hx
      obtain ⟨D, hDA, hxD⟩ := mem_sUnion_iff.mp hx
      exact mem_sUnion_iff.mpr ⟨D, mem_sep_iff.mpr ⟨hAll A hA D hDA, hChild A hA D hDA⟩, hxD⟩
  · intro D hD hne
    obtain ⟨A, hA, hDA⟩ := hTag D hD
    exact ⟨A, ⟨hA, hDA⟩, fun E hE ↦ hParentUnique E hE.1 A hA D hE.2 hDA hne⟩

/-- Separately existing row refinements can be selected and assembled in `ZF`. -/
theorem exists_finite_partition_assembly_of_definableRelation
    {B C H : V} {P : V → V → Prop}
    (hH : IsFinitePartitionIn B C H) (hP : ℒₛₑₜ-relation[V] P)
    (hTotal : ∀ A ∈ H, ∃ J, IsFinitePartitionIn B A J ∧ P A J) :
    ∃ R ∈ (℘ B) ^ H,
      (∀ A ∈ H, IsFinitePartitionIn B A (R ‘ A) ∧ P A (R ‘ A)) ∧
      IsFinitePartitionIn B C (⋃ˢ (R “ H)) ∧
      ∀ D ∈ ⋃ˢ (R “ H), IsNonempty D → ∃! A, A ∈ H ∧ D ∈ R ‘ A := by
  have : ℒₛₑₜ-relation[V] P := hP
  have hQ : ℒₛₑₜ-relation[V] (fun A J ↦ IsFinitePartitionIn B A J ∧ P A J) := by zdef
  obtain ⟨R, hR, hRows⟩ := exists_function_on_finite_of_definableRelation hH.2.1 hQ fun A hA ↦ by
    obtain ⟨J, hJ, hPJ⟩ := hTotal A hA
    exact ⟨J, mem_power_iff.mpr hJ.1, hJ, hPJ⟩
  obtain ⟨hRB, hRF, hRU, hRD, _, hUnique⟩ := finite_partition_refinement_assembly
    hH.2.1 hR (fun A hA ↦ (hRows A hA).1.2.1)
    (fun A hA ↦ (hRows A hA).1.2.2.1) hH.2.2.2
    (fun A hA ↦ (hRows A hA).1.2.2.2)
  exact ⟨R, hR, hRows, ⟨hRB, hRF, hRU.trans hH.2.2.1, hRD⟩, hUnique⟩

/-! ### Function successor extension and symmetric difference -/

/-- Append one value to a set-coded function with domain `n`. -/
noncomputable def functionAppend (f n y : V) : V := insert ⟨n, y⟩ₖ f

instance functionAppend.definable : ℒₛₑₜ-function₃[V] functionAppend := by
  unfold functionAppend; zdef

theorem functionAppend_mem_function {f n y Y : V}
    (hf : f ∈ Y ^ n) (hy : y ∈ Y) : functionAppend f n y ∈ Y ^ succ n := by
  have : IsFunction f := IsFunction.of_mem hf
  have hn : n ∉ domain f := by
    rw [domain_eq_of_mem_function hf]
    exact mem_irrefl n
  have hFn : IsFunction (functionAppend f n y) := IsFunction.insert f n y hn
  have hd : domain (functionAppend f n y) = succ n := by
    simp only [functionAppend, domain_insert, domain_eq_of_mem_function hf]
    rfl
  have hr : range (functionAppend f n y) ⊆ Y := fun z hz ↦ by
    rw [functionAppend, range_insert] at hz
    exact (mem_insert.mp hz).elim (fun he ↦ he ▸ hy) (range_subset_of_mem_function hf z)
  have hh := hFn.mem_function
  rw [hd] at hh
  exact mem_function_of_mem_function_of_subset hh hr

theorem functionAppend_value_old {f n y Y i : V}
    (hf : f ∈ Y ^ n) (hy : y ∈ Y) (hi : i ∈ n) :
    (functionAppend f n y) ‘ i = f ‘ i := by
  obtain ⟨z, _, hiz⟩ := exists_of_mem_function hf i hi
  exact (value_eq_of_kpair_mem (functionAppend_mem_function hf hy)
    (mem_insert.mpr (Or.inr hiz))).trans (value_eq_of_kpair_mem hf hiz).symm

theorem functionAppend_value_last {f n y Y : V}
    (hf : f ∈ Y ^ n) (hy : y ∈ Y) : (functionAppend f n y) ‘ n = y :=
  value_eq_of_kpair_mem (functionAppend_mem_function hf hy) (mem_insert.mpr (Or.inl rfl))

/-- Raw symmetric difference of two internal sets. -/
noncomputable def setSymmetricDifference (A B : V) : V := (A \ B) ∪ (B \ A)

instance setSymmetricDifference.definable :
    ℒₛₑₜ-function₂[V] setSymmetricDifference := by
  unfold setSymmetricDifference; zdef

@[simp] theorem mem_setSymmetricDifference {A B x : V} :
    x ∈ setSymmetricDifference A B ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by
  simp only [setSymmetricDifference, mem_union_iff, mem_sdiff_iff]

@[simp] theorem setSymmetricDifference_self (A : V) :
    setSymmetricDifference A A = ∅ := by
  ext x; simp only [mem_setSymmetricDifference, not_mem_empty]; tauto

theorem setSymmetricDifference_comm (A B : V) :
    setSymmetricDifference A B = setSymmetricDifference B A := by
  ext x; simp only [mem_setSymmetricDifference]; tauto

@[simp] theorem setSymmetricDifference_empty_right (A : V) :
    setSymmetricDifference A ∅ = A := by
  ext x; simp only [mem_setSymmetricDifference, not_mem_empty]; tauto

@[simp] theorem setSymmetricDifference_empty_left (A : V) :
    setSymmetricDifference ∅ A = A := by
  rw [setSymmetricDifference_comm]
  exact setSymmetricDifference_empty_right A

theorem setSymmetricDifference_subset_union (A B : V) :
    setSymmetricDifference A B ⊆ A ∪ B := by
  intro x hx
  simp only [mem_setSymmetricDifference, mem_union_iff] at hx ⊢
  tauto

theorem setSymmetricDifference_subset {A B X : V}
    (hA : A ⊆ X) (hB : B ⊆ X) : setSymmetricDifference A B ⊆ X := fun x hx ↦
  (mem_setSymmetricDifference.mp hx).elim (fun h ↦ hA x h.1) (fun h ↦ hB x h.1)

theorem setSymmetricDifference_triangle_subset (A B C : V) :
    setSymmetricDifference A C ⊆
      setSymmetricDifference A B ∪ setSymmetricDifference B C := by
  intro x hx
  simp only [mem_setSymmetricDifference, mem_union_iff] at hx ⊢
  tauto

theorem setSymmetricDifference_relative_complements {A B X : V}
    (hA : A ⊆ X) (hB : B ⊆ X) :
    setSymmetricDifference (X \ A) (X \ B) = setSymmetricDifference A B := by
  ext x
  have hxA := hA x
  have hxB := hB x
  simp only [mem_setSymmetricDifference, mem_sdiff_iff]
  tauto

theorem setSymmetricDifference_eq_sdiff_of_subset {A B : V}
    (hAB : A ⊆ B) : setSymmetricDifference A B = B \ A := by
  ext x
  have hxAB := hAB x
  simp only [mem_setSymmetricDifference, mem_sdiff_iff]
  tauto

theorem setSymmetricDifference_sUnion_range_subset {H f d Y Z : V}
    (hf : f ∈ Y ^ H) (hd : d ∈ Z ^ H)
    (hValues : ∀ A ∈ H, d ‘ A = setSymmetricDifference A (f ‘ A)) :
    setSymmetricDifference (⋃ˢ H) (⋃ˢ range f) ⊆ ⋃ˢ range d := by
  intro x hx
  rcases mem_setSymmetricDifference.mp hx with ⟨hxH, hxNotF⟩ | ⟨hxF, hxNotH⟩
  · obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxH
    refine mem_sUnion_iff.mpr ⟨d ‘ A, value_mem_range hd hA, ?_⟩
    rw [hValues A hA]
    exact mem_setSymmetricDifference.mpr (Or.inl ⟨hxA, fun hxFA ↦
      hxNotF (mem_sUnion_iff.mpr ⟨f ‘ A, value_mem_range hf hA, hxFA⟩)⟩)
  · obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hxF
    obtain ⟨A, hAB⟩ := mem_range_iff.mp hB
    have hA := (mem_of_mem_functions hf hAB).1
    have hxFA : x ∈ f ‘ A := (value_eq_of_kpair_mem hf hAB).symm ▸ hxB
    refine mem_sUnion_iff.mpr ⟨d ‘ A, value_mem_range hd hA, ?_⟩
    rw [hValues A hA]
    exact mem_setSymmetricDifference.mpr (Or.inr ⟨hxFA, fun hxA ↦
      hxNotH (mem_sUnion_iff.mpr ⟨A, hA, hxA⟩)⟩)

theorem mem_setSymmetricDifference_range_unions {I f g Y Z x : V}
    (hf : f ∈ Y ^ I) (hg : g ∈ Z ^ I)
    (hx : x ∈ setSymmetricDifference (⋃ˢ range f) (⋃ˢ range g)) :
    ∃ i ∈ I, x ∈ setSymmetricDifference (f ‘ i) (g ‘ i) := by
  rcases mem_setSymmetricDifference.mp hx with ⟨hxF, hxNotG⟩ | ⟨hxG, hxNotF⟩
  · obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxF
    obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
    have hi := (mem_of_mem_functions hf hiA).1
    exact ⟨i, hi, mem_setSymmetricDifference.mpr (Or.inl ⟨(value_eq_of_kpair_mem hf hiA).symm ▸ hxA,
      fun hxGi ↦ hxNotG (mem_sUnion_iff.mpr ⟨g ‘ i, value_mem_range hg hi, hxGi⟩)⟩)⟩
  · obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hxG
    obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
    have hi := (mem_of_mem_functions hg hiA).1
    exact ⟨i, hi, mem_setSymmetricDifference.mpr (Or.inr ⟨(value_eq_of_kpair_mem hg hiA).symm ▸ hxA,
      fun hxFi ↦ hxNotF (mem_sUnion_iff.mpr ⟨f ‘ i, value_mem_range hf hi, hxFi⟩)⟩)⟩

theorem exists_setSymmetricDifference_family {I f g X : V}
    (hf : f ∈ (℘ X) ^ I) (hg : g ∈ (℘ X) ^ I) :
    ∃ d ∈ (℘ X) ^ I,
      (∀ i ∈ I, d ‘ i = setSymmetricDifference (f ‘ i) (g ‘ i)) ∧
      setSymmetricDifference (⋃ˢ range f) (⋃ˢ range g) ⊆ ⋃ˢ range d := by
  have hdDef : ℒₛₑₜ-function₁[V] (fun i ↦ setSymmetricDifference (f ‘ i) (g ‘ i)) := by zdef
  have hdMap : ∀ i ∈ I, setSymmetricDifference (f ‘ i) (g ‘ i) ∈ ℘ X := fun i hi ↦
    mem_power_iff.mpr (setSymmetricDifference_subset
      (mem_power_iff.mp (range_subset_of_mem_function hf _ (value_mem_range hf hi)))
      (mem_power_iff.mp (range_subset_of_mem_function hg _ (value_mem_range hg hi))))
  let d := graphOfDefinable I (℘ X) (fun i ↦ setSymmetricDifference (f ‘ i) (g ‘ i)) hdDef
  have hd : d ∈ (℘ X) ^ I := graphOfDefinable_mem_function hdDef hdMap
  have hValue (i : V) (hi : i ∈ I) : d ‘ i = setSymmetricDifference (f ‘ i) (g ‘ i) :=
    value_graphOfDefinable hdDef hdMap hi
  refine ⟨d, hd, hValue, fun x hx ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_setSymmetricDifference_range_unions hf hg hx
  exact mem_sUnion_iff.mpr ⟨d ‘ i, value_mem_range hd hi, (hValue i hi).symm ▸ hxi⟩

/-! ### Generated `σ`-algebras and Borel sets -/

/-- Intersection of `σ`-algebras inside `℘ X`, including the empty family. -/
theorem sigmaAlgebra_intersectionWithin {X H : V}
    (hH : ∀ B ∈ H, IsSigmaAlgebraOfSubsetsOn B X) :
    IsSigmaAlgebraOfSubsetsOn (intersectionWithin (℘ X) H) X := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun A hA ↦ mem_power_iff.mp (mem_intersectionWithin.mp hA).1
  · exact mem_intersectionWithin.mpr ⟨by simp, fun B hB ↦ (hH B hB).1.empty_mem⟩
  · exact mem_intersectionWithin.mpr ⟨by simp, fun B hB ↦ (hH B hB).1.space_mem⟩
  · intro A hA D hD
    obtain ⟨hAX, hAH⟩ := mem_intersectionWithin.mp hA
    obtain ⟨hDX, hDH⟩ := mem_intersectionWithin.mp hD
    exact mem_intersectionWithin.mpr
      ⟨(powerSet_isAlgebraOfSubsets X).union_mem A hAX D hDX,
        fun B hB ↦ (hH B hB).1.union_mem A (hAH B hB) D (hDH B hB)⟩
  · intro A hA D hD
    obtain ⟨hAX, hAH⟩ := mem_intersectionWithin.mp hA
    obtain ⟨hDX, hDH⟩ := mem_intersectionWithin.mp hD
    exact mem_intersectionWithin.mpr
      ⟨(powerSet_isAlgebraOfSubsets X).inter_mem A hAX D hDX,
        fun B hB ↦ (hH B hB).1.inter_mem A (hAH B hB) D (hDH B hB)⟩
  · intro A hA
    obtain ⟨hAX, hAH⟩ := mem_intersectionWithin.mp hA
    exact mem_intersectionWithin.mpr
      ⟨(powerSet_isAlgebraOfSubsets X).compl_mem A hAX,
        fun B hB ↦ (hH B hB).1.compl_mem A (hAH B hB)⟩
  · intro K hK hCount
    exact mem_intersectionWithin.mpr
      ⟨(powerSet_isSigmaAlgebra X).2 K
          (fun A hA ↦ (mem_intersectionWithin.mp (hK A hA)).1) hCount,
        fun B hB ↦ (hH B hB).2 K
          (fun A hA ↦ (mem_intersectionWithin.mp (hK A hA)).2 B hB) hCount⟩

theorem sigmaAlgebra_sInter {X H : V} (hNe : IsNonempty H)
    (hH : ∀ B ∈ H, IsSigmaAlgebraOfSubsetsOn B X) :
    IsSigmaAlgebraOfSubsetsOn (⋂ˢ H) X := by
  rw [← intersectionWithin_eq_sInter hNe
    (fun B hB A hA ↦ mem_power_iff.mpr ((hH B hB).1.subset_space A hA))]
  exact sigmaAlgebra_intersectionWithin hH

noncomputable def sigmaAlgebrasContaining (S X : V) : V :=
  sep (℘ (℘ X)) (fun B ↦ IsSigmaAlgebraOfSubsetsOn B X ∧ S ⊆ B) (by zdef)

@[simp] theorem mem_sigmaAlgebrasContaining {S X B : V} :
    B ∈ sigmaAlgebrasContaining S X ↔ IsSigmaAlgebraOfSubsetsOn B X ∧ S ⊆ B := by
  simp only [sigmaAlgebrasContaining, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨fun A hA ↦ mem_power_iff.mpr (h.1.1.subset_space A hA), h⟩⟩

instance sigmaAlgebrasContaining.definable : ℒₛₑₜ-function₂[V] sigmaAlgebrasContaining := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H S X ↦ ∀ B,
      B ∈ H ↔ IsSigmaAlgebraOfSubsetsOn B X ∧ S ⊆ B) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = sigmaAlgebrasContaining (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_sigmaAlgebrasContaining]

/-- The `σ`-algebra generated by a family of subsets of `X`. -/
noncomputable def generatedSigmaAlgebra (S X : V) : V :=
  intersectionWithin (℘ X) (sigmaAlgebrasContaining S X)

instance generatedSigmaAlgebra.definable : ℒₛₑₜ-function₂[V] generatedSigmaAlgebra := by
  unfold generatedSigmaAlgebra; zdef

@[simp] theorem mem_generatedSigmaAlgebra {S X A : V} :
    A ∈ generatedSigmaAlgebra S X ↔ A ⊆ X ∧
      ∀ B, IsSigmaAlgebraOfSubsetsOn B X → S ⊆ B → A ∈ B := by
  simp only [generatedSigmaAlgebra, mem_intersectionWithin, mem_power_iff,
    mem_sigmaAlgebrasContaining, and_imp]

theorem generatedSigmaAlgebra_isSigmaAlgebra (S X : V) :
    IsSigmaAlgebraOfSubsetsOn (generatedSigmaAlgebra S X) X :=
  sigmaAlgebra_intersectionWithin fun _ hB ↦ (mem_sigmaAlgebrasContaining.mp hB).1

theorem subset_generatedSigmaAlgebra {S X : V} (hS : S ⊆ ℘ X) :
    S ⊆ generatedSigmaAlgebra S X :=
  fun A hA ↦ mem_generatedSigmaAlgebra.mpr
    ⟨mem_power_iff.mp (hS A hA), fun _ _ hSB ↦ hSB A hA⟩

theorem generatedSigmaAlgebra_least {S X B : V}
    (hB : IsSigmaAlgebraOfSubsetsOn B X) (hSB : S ⊆ B) :
    generatedSigmaAlgebra S X ⊆ B :=
  fun _ hA ↦ (mem_generatedSigmaAlgebra.mp hA).2 B hB hSB

theorem generatedSigmaAlgebra_unique {S X B : V} (hS : S ⊆ ℘ X)
    (hB : IsSigmaAlgebraOfSubsetsOn B X) (hSB : S ⊆ B)
    (hLeast : ∀ D, IsSigmaAlgebraOfSubsetsOn D X → S ⊆ D → B ⊆ D) :
    B = generatedSigmaAlgebra S X :=
  subset_antisymm
    (hLeast _ (generatedSigmaAlgebra_isSigmaAlgebra S X) (subset_generatedSigmaAlgebra hS))
    (generatedSigmaAlgebra_least hB hSB)

theorem generatedSigmaAlgebra_mono {S R X : V} (hSR : S ⊆ R) (hR : R ⊆ ℘ X) :
    generatedSigmaAlgebra S X ⊆ generatedSigmaAlgebra R X :=
  generatedSigmaAlgebra_least (generatedSigmaAlgebra_isSigmaAlgebra R X)
    (subset_trans hSR (subset_generatedSigmaAlgebra hR))

/-- Borel sets of any set-coded topological space. -/
noncomputable def borelSets (T : V) : V :=
  generatedSigmaAlgebra (Topology.topology T) (Topology.space T)

instance borelSets.definable : ℒₛₑₜ-function₁[V] borelSets := by
  unfold borelSets; zdef

theorem borelSets_isSigmaAlgebra (T : V) :
    IsSigmaAlgebraOfSubsetsOn (borelSets T) (Topology.space T) :=
  generatedSigmaAlgebra_isSigmaAlgebra _ _

theorem IsTopologicalSpace.open_mem_borelSets {T U : V}
    (hT : IsTopologicalSpace T) (hU : U ∈ Topology.topology T) : U ∈ borelSets T :=
  subset_generatedSigmaAlgebra hT.subset_power U hU

theorem IsTopologicalSpace.closed_mem_borelSets {T A : V}
    (hT : IsTopologicalSpace T) (hA : IsClosed T A) : A ∈ borelSets T := by
  have hc := (borelSets_isSigmaAlgebra T).1.compl_mem _ (hT.open_mem_borelSets hA.2)
  have he : Topology.space T \ (Topology.space T \ A) = A := by
    ext x
    simp only [mem_sdiff_iff]
    constructor
    · intro h
      by_contra hn
      exact h.2 ⟨h.1, hn⟩
    · intro hx
      exact ⟨hA.1 x hx, fun h ↦ h.2 hx⟩
  exact he ▸ hc

theorem borelSets_least {T B : V}
    (hB : IsSigmaAlgebraOfSubsetsOn B (Topology.space T))
    (hOpen : Topology.topology T ⊆ B) : borelSets T ⊆ B :=
  generatedSigmaAlgebra_least hB hOpen

end FFL.FirstOrder.SetTheory
