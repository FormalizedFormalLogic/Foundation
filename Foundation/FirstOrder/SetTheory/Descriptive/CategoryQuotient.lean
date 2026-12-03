module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Basic
public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Completion
public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Distributivity
public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Saturation
public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Stone
public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Descriptive.Category
public import Foundation.FirstOrder.SetTheory.Filter.Uniform
public import Foundation.FirstOrder.SetTheory.Measure.Caratheodory

/-!
# Baire-Category Boolean Quotient and Completeness via Countable Density

This file develops Boolean completeness via countable order-density, quotient comparisons on
literal algebras of subsets, and the complete Baire-category Boolean quotient of a second-countable
nonmeager topological space under countable choice `CC`:

- countable density implies the countable chain condition and upgrades `σ`-completeness to full
  completeness (`IsBooleanAlgebraOn.antichain_countable_of_countable_dense`,
  `IsSigmaCompleteBooleanAlgebraOn.exists_join_of_countable_dense`,
  `IsBooleanAlgebraOn.meet_of_join_complement_range`,
  `IsSigmaCompleteBooleanAlgebraOn.complete_of_countable_dense`);
- isomorphism of onto Boolean homomorphisms with identical fibers
  (`exists_booleanIsomorphism_of_same_fibers`) and transport/reflection of completeness across
  Boolean isomorphisms (`IsBooleanIsomorphism.complete_of_source`,
  `IsBooleanIsomorphism.complete_of_target`);
- `σ`-completeness of surjective Boolean quotients under `CC`
  (`HasCountableChoice.exists_countable_preimage`,
  `IsBooleanHomomorphism.sigmaComplete_of_surjective`);
- literal set Boolean algebras (`IsSetBooleanAlgebraOn`) and their ideal/quotient identities;
- comparison of the Borel and Baire-property quotients modulo meager sets
  (`IsTopologicalSpace.borel_baireProperty_quotient_comparison`,
  `IsTopologicalSpace.exists_borel_presentation_of_baireProperty_quotient`);
- countable dense basis classes and completeness of the Baire-category quotient
  (`nonzeroBasisQuotientClasses`,
  `IsSetBooleanAlgebraOn.baireQuotient_countable_dense`,
  `IsSetBooleanAlgebraOn.baireQuotient_complete_of_secondCountable`,
  `exists_complete_baireCategoryQuotient`).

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

/-! ### Completeness via countable order-density -/

private theorem dense_code_definable (E k R : V) :
    ℒₛₑₜ-relation[V] (fun a n ↦ n ∈ (ω : V) ∧
      ∃ e ∈ E, ⟨e, n⟩ₖ ∈ k ∧ ⟨e, a⟩ₖ ∈ R) := by
  zdef

private theorem below_some_definable (H R : V) :
    ℒₛₑₜ-predicate[V] (fun e ↦ ∃ a ∈ H, ⟨e, a⟩ₖ ∈ R) := by
  zdef

/-- A countable order-dense set of nonzero elements bounds every antichain. One injection coding
the dense set determines a least-code selector; no choice axiom is used. -/
theorem IsBooleanAlgebraOn.antichain_countable_of_countable_dense
    {B j m c z o E H : V} (hB : IsBooleanAlgebraOn B j m c z o)
    (hE : IsDenseBooleanSubset E B m c z) (hCount : E ≤# (ω : V))
    (hH : IsBooleanAntichainOn H B m z) : H ≤# (ω : V) := by
  obtain ⟨k, hk, hInj⟩ := hCount
  let P : V → V → Prop := fun a n ↦ n ∈ (ω : V) ∧
    ∃ e ∈ E, ⟨e, n⟩ₖ ∈ k ∧ ⟨e, a⟩ₖ ∈ booleanOrder B m c z
  have hP : ℒₛₑₜ-relation[V] P := dense_code_definable E k (booleanOrder B m c z)
  let R : V → V → Prop := fun a n ↦ P a n ∧ ∀ i, P a i → n ⊆ i
  have hR : ℒₛₑₜ-relation[V] R := by
    dsimp [R]
    apply Language.Definable.and hP
    apply Language.Definable.all
    apply Language.Definable.imp (hP.retraction ![1, 0])
    zdef
  have hPa (a : V) : ℒₛₑₜ-predicate[V] (P a) :=
    Language.DefinableRel.comp (P := P) (.const a) (.projection 0)
  have hFun : ∀ a ∈ H, ∃! n, R a n := by
    intro a ha
    have haz : a ≠ z := fun he ↦ hH.2.1 (he ▸ ha)
    obtain ⟨e, he, hea⟩ := hE.2.2 a (hH.1 a ha) haz
    obtain ⟨n₀, hn₀, hen₀⟩ := exists_of_mem_function hk e he
    obtain ⟨α, hα, hLeast⟩ := exists_minimal (P a) (hPa a)
      ⟨⟨n₀, IsOrdinal.nat hn₀⟩, hn₀, e, he, hen₀, hea⟩
    have hnR : R a α.val := ⟨hα, fun i hi ↦ by
      have hle := hLeast ⟨i, IsOrdinal.nat hi.1⟩ hi
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact (IsOrdinal.nat hi.1).transitive _ hlt
      · exact (congrArg Ordinal.val heq) ▸ subset_refl _⟩
    exact ⟨α.val, hnR, fun i hi ↦ subset_antisymm (hi.2 α.val hα) (hnR.2 i hi.1)⟩
  have hPairDef : ℒₛₑₜ-predicate[V] (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) :=
    Language.DefinableRel.comp (P := R) (by zdef) (by zdef)
  let f : V := sep (H ×ˢ (ω : V)) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) hPairDef
  have hPair (a n : V) : ⟨a, n⟩ₖ ∈ f ↔ a ∈ H ∧ R a n := by
    simp only [f, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨fun hh ↦ ⟨hh.1.1, hh.2⟩, fun hh ↦ ⟨⟨hh.1, hh.2.1.1⟩, hh.2⟩⟩
  have hf : f ∈ (ω : V) ^ H := by
    apply mem_function.intro sep_subset
    intro a ha
    obtain ⟨n, hn, hUnique⟩ := hFun a ha
    exact ⟨n, (hPair a n).mpr ⟨ha, hn⟩, fun i hi ↦ hUnique i ((hPair a i).mp hi).2⟩
  refine ⟨f, hf, fun a b n han hbn ↦ ?_⟩
  obtain ⟨ha, hRa⟩ := (hPair a n).mp han
  obtain ⟨hb, hRb⟩ := (hPair b n).mp hbn
  obtain ⟨e, he, hen, hea⟩ := hRa.1.2
  obtain ⟨d, _, hdn, hdb⟩ := hRb.1.2
  have heb : ⟨e, b⟩ₖ ∈ booleanOrder B m c z := (hInj e d n hen hdn).symm ▸ hdb
  by_contra hab
  have hBoth := hB.le_meet (hH.1 a ha) (hH.1 b hb) (hE.1 e he) hea heb
  rw [hH.2.2 a ha b hb hab] at hBoth
  have hez := hB.order_antisymm (hE.1 e he) hB.zero_mem hBoth (hB.zero_le (hE.1 e he))
  exact hE.2.1 (hez ▸ he)

/-- In a `σ`-complete Boolean algebra, the dense elements lying below some member of an arbitrary
family already have that family's join. -/
theorem IsSigmaCompleteBooleanAlgebraOn.exists_join_of_countable_dense
    {B j m c z o E H : V} (hB : IsSigmaCompleteBooleanAlgebraOn B j m c z o)
    (hE : IsDenseBooleanSubset E B m c z) (hCount : E ≤# (ω : V))
    (hHB : H ⊆ B) : ∃ s, IsBooleanJoin B m c z H s := by
  let L : V := sep E (fun e ↦ ∃ a ∈ H, ⟨e, a⟩ₖ ∈ booleanOrder B m c z)
    (below_some_definable H (booleanOrder B m c z))
  have hLB : L ⊆ B := subset_trans sep_subset hE.1
  have hLCount : L ≤# (ω : V) := (cardLE_of_subset (show L ⊆ E from sep_subset)).trans hCount
  obtain ⟨⟨s, hs⟩, _⟩ := hB.2 L hLB hLCount
  refine ⟨s, ⟨⟨hs.1.1, fun a ha ↦ ?_⟩, fun b hb ↦ ?_⟩⟩
  · by_contra hNot
    have hDiff : booleanDifference m c a s ≠ z :=
      fun he ↦ hNot (mem_booleanOrder.mpr ⟨hHB a ha, hs.1.1, he⟩)
    obtain ⟨e, he, heDiff⟩ := hE.2.2 _ (hB.1.difference_mem (hHB a ha) hs.1.1) hDiff
    have heB := hE.1 e he
    have hea := hB.1.order_trans heB (hB.1.difference_mem (hHB a ha) hs.1.1)
      (hHB a ha) heDiff (hB.1.meet_le_left (hHB a ha) (hB.1.compl_mem hs.1.1))
    have heL : e ∈ L := mem_sep_iff.mpr ⟨he, a, ha, hea⟩
    have heComp := hB.1.order_trans heB (hB.1.difference_mem (hHB a ha) hs.1.1)
      (hB.1.compl_mem hs.1.1) heDiff
      (hB.1.meet_le_right (hHB a ha) (hB.1.compl_mem hs.1.1))
    have hBoth := hB.1.le_meet hs.1.1 (hB.1.compl_mem hs.1.1) heB (hs.1.2 e heL) heComp
    rw [hB.1.meet_compl hs.1.1] at hBoth
    have hez := hB.1.order_antisymm heB hB.1.zero_mem hBoth (hB.1.zero_le heB)
    exact hE.2.1 (hez ▸ he)
  · apply hs.2 b
    refine ⟨hb.1, fun e heL ↦ ?_⟩
    obtain ⟨he, a, ha, hea⟩ := mem_sep_iff.mp heL
    exact hB.1.order_trans (hE.1 e he) (hHB a ha) hb.1 hea (hb.2 a ha)

/-- Complementation turns an existing join of the complements into a meet of the original
family. -/
theorem IsBooleanAlgebraOn.meet_of_join_complement_range
    {B j m c z o H g s : V} (hB : IsBooleanAlgebraOn B j m c z o)
    (hHB : H ⊆ B) (hg : g ∈ B ^ H)
    (hVal : ∀ a ∈ H, g ‘ a = c ‘ a)
    (hs : IsBooleanJoin B m c z (range g) s) :
    IsBooleanMeet B m c z H (c ‘ s) := by
  let _ := hB.carrierAlgebra
  refine ⟨⟨hB.compl_mem hs.1.1, fun a ha ↦ ?_⟩, fun b hb ↦ ?_⟩
  · change (⟨s, hs.1.1⟩ : {x : V // x ∈ B})ᶜ ≤ ⟨a, hHB a ha⟩
    apply compl_le_iff_compl_le.mp
    change ⟨c ‘ a, s⟩ₖ ∈ booleanOrder B m c z
    rw [← hVal a ha]
    exact hs.1.2 _ (value_mem_range hg ha)
  · change (⟨b, hb.1⟩ : {x : V // x ∈ B}) ≤ (⟨s, hs.1.1⟩ : {x : V // x ∈ B})ᶜ
    apply le_compl_comm.mp
    apply hs.2 _ ⟨hB.compl_mem hb.1, fun d hd ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := function_range_preimage hg hd
    rw [hVal a ha]
    change (⟨a, hHB a ha⟩ : {x : V // x ∈ B})ᶜ ≤ (⟨b, hb.1⟩ : {x : V // x ∈ B})ᶜ
    exact compl_le_compl (show (⟨b, hb.1⟩ : {x : V // x ∈ B}) ≤ ⟨a, hHB a ha⟩ from hb.2 a ha)

/-- `σ`-completeness and a countable order-dense set imply full completeness in `ZF`. -/
theorem IsSigmaCompleteBooleanAlgebraOn.complete_of_countable_dense
    {B j m c z o E : V} (hB : IsSigmaCompleteBooleanAlgebraOn B j m c z o)
    (hE : IsDenseBooleanSubset E B m c z) (hCount : E ≤# (ω : V)) :
    IsCompleteBooleanAlgebraOn B j m c z o := by
  refine ⟨hB.1, fun H hHB ↦ ?_⟩
  have hJoin := hB.exists_join_of_countable_dense hE hCount hHB
  have hgDef : ℒₛₑₜ-function₁[V] (fun a ↦ c ‘ a) := by zdef
  have hgMap : ∀ a ∈ H, c ‘ a ∈ B := fun a ha ↦ hB.1.compl_mem (hHB a ha)
  let g := graphOfDefinable H B (fun a ↦ c ‘ a) hgDef
  have hg : g ∈ B ^ H := graphOfDefinable_mem_function hgDef hgMap
  have hVal a ha : g ‘ a = c ‘ a := value_graphOfDefinable hgDef hgMap ha
  obtain ⟨s, hs⟩ := hB.exists_join_of_countable_dense hE hCount (range_subset_of_mem_function hg)
  exact ⟨hJoin, c ‘ s, hB.1.meet_of_join_complement_range hHB hg hVal hs⟩

/-! ### Boolean homomorphism fibers, isomorphism completeness, and `σ`-quotients -/

/-- Two onto Boolean homomorphisms from one source, with identical fibers, induce an isomorphism
between their targets. -/
theorem exists_booleanIsomorphism_of_same_fibers
    {B D E j m c z o J M C Z O J' M' C' Z' O' f g : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : IsBooleanAlgebraOn D J M C Z O)
    (hE : IsBooleanAlgebraOn E J' M' C' Z' O')
    (hf : IsBooleanHomomorphism f B D j m c z o J M C Z O)
    (hg : IsBooleanHomomorphism g B E j m c z o J' M' C' Z' O')
    (hFOnto : range f = D) (hGOnto : range g = E)
    (hFibers : ∀ a ∈ B, ∀ b ∈ B, f ‘ a = f ‘ b ↔ g ‘ a = g ‘ b) :
    ∃ F, IsBooleanIsomorphism F D E J M C Z O J' M' C' Z' O' ∧
      ∀ a ∈ B, F ‘ (f ‘ a) = g ‘ a := by
  let F : V := {p ∈ D ×ˢ E;
    ∃ a ∈ B, f ‘ a = kpair.π₁ p ∧ g ‘ a = kpair.π₂ p}
  have hF : F ∈ E ^ D := by
    apply mem_function.intro sep_subset
    intro y hy
    obtain ⟨a, ha, hfa⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hy)
    refine ⟨g ‘ a, ?_, ?_⟩
    · exact mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hy, hg.value_mem ha⟩,
        a, ha, by simpa only [kpair.π₁_kpair] using hfa, by simp only [kpair.π₂_kpair]⟩
    · intro x hx
      obtain ⟨_, b, hb, hfb, hgb⟩ := mem_sep_iff.mp hx
      simp only [kpair.π₁_kpair] at hfb
      simp only [kpair.π₂_kpair] at hgb
      exact hgb.symm.trans ((hFibers b hb a ha).mp (hfb.trans hfa.symm))
  have hGraphValue (y x : V) (hy : y ∈ D) (hx : x ∈ E)
      (hWitness : ∃ a ∈ B, f ‘ a = y ∧ g ‘ a = x) : F ‘ y = x := by
    apply value_eq_of_kpair_mem hF
    refine mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hy, hx⟩, ?_⟩
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hWitness
  have hValue : ∀ a ∈ B, F ‘ (f ‘ a) = g ‘ a :=
    fun a ha ↦ hGraphValue _ _ (hf.value_mem ha) (hg.value_mem ha) ⟨a, ha, rfl, rfl⟩
  have hHom : IsBooleanHomomorphism F D E J M C Z O J' M' C' Z' O' := by
    refine ⟨hF, ?_, ?_, ?_, ?_, ?_⟩
    · exact hGraphValue Z Z' hD.zero_mem hE.zero_mem
        ⟨z, hB.zero_mem, hf.map_zero, hg.map_zero⟩
    · rw [← hf.map_one, hValue o hB.one_mem, hg.map_one]
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hx)
      obtain ⟨b, hb, rfl⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hy)
      rw [← hf.map_join ha hb, hValue _ (hB.join_mem ha hb),
        hValue a ha, hValue b hb, hg.map_join ha hb]
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hx)
      obtain ⟨b, hb, rfl⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hy)
      rw [← hf.map_meet ha hb, hValue _ (hB.meet_mem ha hb),
        hValue a ha, hValue b hb, hg.map_meet ha hb]
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hx)
      rw [← hf.map_compl ha, hValue _ (hB.compl_mem ha), hValue a ha, hg.map_compl ha]
  have hInjective : Injective F := by
    intro y w x hyx hwx
    have hy := (mem_of_mem_functions hF hyx).1
    have hw := (mem_of_mem_functions hF hwx).1
    obtain ⟨a, ha, hfa⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hy)
    obtain ⟨b, hb, hfb⟩ := function_range_preimage hf.mem_function (hFOnto.symm ▸ hw)
    have hga := hValue a ha
    have hgb := hValue b hb
    rw [hfa, value_eq_of_kpair_mem hF hyx] at hga
    rw [hfb, value_eq_of_kpair_mem hF hwx] at hgb
    exact hfa.symm.trans (((hFibers a ha b hb).mpr (hga.symm.trans hgb)).trans hfb)
  have hRange : range F = E := by
    apply subset_antisymm (range_subset_of_mem_function hF)
    intro x hx
    obtain ⟨a, ha, hga⟩ := function_range_preimage hg.mem_function (hGOnto.symm ▸ hx)
    rw [← hga]
    exact hValue a ha ▸ value_mem_range hF (hf.value_mem ha)
  exact ⟨F, ⟨⟨hHom, hInjective⟩, hRange⟩, hValue⟩

/-- Full Boolean completeness transports through an isomorphism. -/
theorem IsBooleanIsomorphism.complete_of_source
    {f B D j m c z o J M C Z O : V}
    (hf : IsBooleanIsomorphism f B D j m c z o J M C Z O)
    (hB : IsCompleteBooleanAlgebraOn B j m c z o)
    (hD : IsBooleanAlgebraOn D J M C Z O) :
    IsCompleteBooleanAlgebraOn D J M C Z O := by
  have hHom := hf.1.1
  refine ⟨hD, fun H hHD ↦ ?_⟩
  let A : V := {a ∈ B; f ‘ a ∈ H}
  have hAB : A ⊆ B := sep_subset
  have hImage : (f “ A) = H := by
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha, hay⟩ := mem_image_iff.mp hy
      exact (value_eq_of_kpair_mem hHom.mem_function hay) ▸ (mem_sep_iff.mp ha).2
    · intro hy
      obtain ⟨a, haB, hay⟩ := function_range_preimage hHom.mem_function (hf.2.symm ▸ hHD y hy)
      obtain ⟨t, _, hat⟩ := exists_of_mem_function hHom.mem_function a haB
      have hty : t = y := (value_eq_of_kpair_mem hHom.mem_function hat).symm.trans hay
      exact mem_image_iff.mpr ⟨a, mem_sep_iff.mpr ⟨haB, hay.symm ▸ hy⟩, hty ▸ hat⟩
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hB.2 A hAB
  exact ⟨⟨f ‘ s, hImage ▸ hf.preserves_join hB.1 hD hAB hs⟩,
    ⟨f ‘ t, hImage ▸ hf.preserves_meet hB.1 hD hAB ht⟩⟩

/-- Full completeness reflects through an isomorphism. -/
theorem IsBooleanIsomorphism.complete_of_target
    {f B D j m c z o J M C Z O : V}
    (hf : IsBooleanIsomorphism f B D j m c z o J M C Z O)
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : IsCompleteBooleanAlgebraOn D J M C Z O) :
    IsCompleteBooleanAlgebraOn B j m c z o := by
  have hHom := hf.1.1
  refine ⟨hB, fun H hHB ↦ ?_⟩
  have hImageSub : (f “ H) ⊆ D := image_subset_of_mem_function hHom.mem_function
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hD.2 _ hImageSub
  obtain ⟨a, ha, has⟩ := function_range_preimage hHom.mem_function (hf.2.symm ▸ hs.1.1)
  obtain ⟨b, hb, hbt⟩ := function_range_preimage hHom.mem_function (hf.2.symm ▸ ht.1.1)
  refine ⟨⟨a, ⟨⟨ha, fun x hx ↦ ?_⟩, fun u hu ↦ ?_⟩⟩, ⟨b, ⟨⟨hb, fun x hx ↦ ?_⟩, fun u hu ↦ ?_⟩⟩⟩
  · apply (hHom.order_iff_of_injective hB hD.1 hf.1.2 (hHB x hx) ha).mp
    rw [has]
    exact hs.1.2 _ (function_value_mem_image hHom.mem_function (hHB x hx) hx)
  · apply (hHom.order_iff_of_injective hB hD.1 hf.1.2 ha hu.1).mp
    rw [has]
    apply hs.2 _ ⟨hHom.value_mem hu.1, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    rw [← value_eq_of_kpair_mem hHom.mem_function hxy]
    exact hHom.preserves_order hB hD.1 (hHB x hx) hu.1 (hu.2 x hx)
  · apply (hHom.order_iff_of_injective hB hD.1 hf.1.2 hb (hHB x hx)).mp
    rw [hbt]
    exact ht.1.2 _ (function_value_mem_image hHom.mem_function (hHB x hx) hx)
  · apply (hHom.order_iff_of_injective hB hD.1 hf.1.2 hu.1 hb).mp
    rw [hbt]
    apply ht.2 _ ⟨hHom.value_mem hu.1, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    rw [← value_eq_of_kpair_mem hHom.mem_function hxy]
    exact hHom.preserves_order hB hD.1 hu.1 (hHB x hx) (hu.2 x hx)

/-- Countable choice lifts one countable family through an onto internal function. -/
theorem HasCountableChoice.exists_countable_preimage (hCC : HasCountableChoice V)
    {f X Y H : V} (hf : f ∈ Y ^ X) (hOnto : range f = Y)
    (hHY : H ⊆ Y) (hCount : H ≤# (ω : V)) :
    ∃ A, A ⊆ X ∧ A ≤# (ω : V) ∧ (f “ A) = H := by
  obtain ⟨g, hg, hChosen⟩ := hCC.select_definable_relation
    (Y := X) hCount (fun y x ↦ f ‘ x = y) (by zdef)
    (fun y hy ↦ function_range_preimage hf (hOnto.symm ▸ hHY y hy))
  refine ⟨range g, range_subset_of_mem_function hg,
    range_cardLE_omega_of_mem_function_of_cardLE_omega hg hCount, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
    obtain ⟨t, ht, rfl⟩ := function_range_preimage hg hx
    have he : y = t := (value_eq_of_kpair_mem hf hxy).symm.trans (hChosen t ht)
    exact he.symm ▸ ht
  · intro hy
    have hxX := range_subset_of_mem_function hg _ (value_mem_range hg hy)
    obtain ⟨t, _, hxt⟩ := exists_of_mem_function hf (g ‘ y) hxX
    have he : t = y := (value_eq_of_kpair_mem hf hxt).symm.trans (hChosen y hy)
    exact mem_image_iff.mpr ⟨g ‘ y, value_mem_range hg hy, he ▸ hxt⟩

/-- A `σ`-complete algebra modulo a `σ`-complete kernel has a `σ`-complete onto homomorphic image
under countable choice alone. -/
theorem IsBooleanHomomorphism.sigmaComplete_of_surjective
    {f B D j m c z o J M C Z O : V}
    (hf : IsBooleanHomomorphism f B D j m c z o J M C Z O)
    (hCC : HasCountableChoice V)
    (hB : IsSigmaCompleteBooleanAlgebraOn B j m c z o)
    (hD : IsBooleanAlgebraOn D J M C Z O) (hOnto : range f = D)
    (hI : IsSigmaCompleteBooleanIdealOn (booleanKernel f B Z) B j m c z o) :
    IsSigmaCompleteBooleanAlgebraOn D J M C Z O := by
  have hκ : IsCardinal (hartogs (ω : V)) := hartogs_isCardinal _
  have hKernel := isSigmaCompleteBooleanIdealOn_iff_cardinalComplete_omega_one.mp hI
  refine ⟨hD, fun H hHD hCount ↦ ?_⟩
  obtain ⟨A, hAB, hACount, hImage⟩ :=
    hCC.exists_countable_preimage hf.mem_function hOnto hHD hCount
  have hSmall : A <# hartogs (ω : V) :=
    (cardLT_hartogs_iff_cardLE_of_isCardinal isCardinal_ω).mpr hACount
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hB.2 A hAB hACount
  exact ⟨⟨f ‘ s, hImage ▸ hf.preserves_small_join hB.1 hD hOnto hκ hKernel hAB hSmall hs⟩,
    ⟨f ‘ t, hImage ▸ hf.preserves_small_meet hB.1 hD hOnto hκ hKernel hAB hSmall ht⟩⟩

/-! ### Literal set Boolean algebras and quotients -/

/-- Boolean algebra data calibrated to the literal set operations on an algebra of subsets. -/
structure IsSetBooleanAlgebraOn (S X j m c : V) : Prop where
  algebra : IsBooleanAlgebraOn S j m c ∅ X
  sets : IsAlgebraOfSubsetsOn S X
  join_eq : ∀ a ∈ S, ∀ b ∈ S, j ‘ ⟨a, b⟩ₖ = a ∪ b
  meet_eq : ∀ a ∈ S, ∀ b ∈ S, m ‘ ⟨a, b⟩ₖ = a ∩ b
  compl_eq : ∀ a ∈ S, c ‘ a = X \ a

instance IsSetBooleanAlgebraOn.definable : ℒₛₑₜ-relation₅[V] IsSetBooleanAlgebraOn := by
  have hd : ℒₛₑₜ-relation₅[V] (fun S X j m c ↦
      IsBooleanAlgebraOn S j m c ∅ X ∧ IsAlgebraOfSubsetsOn S X ∧
      (∀ a ∈ S, ∀ b ∈ S, j ‘ ⟨a, b⟩ₖ = a ∪ b) ∧
      (∀ a ∈ S, ∀ b ∈ S, m ‘ ⟨a, b⟩ₖ = a ∩ b) ∧
      (∀ a ∈ S, c ‘ a = X \ a)) := by
    apply Language.Definable.and
    · exact Language.Definable.substitution
        (f := ![fun v : Fin 5 → V ↦ v 0, fun v ↦ v 2, fun v ↦ v 3,
          fun v ↦ v 4, fun _ ↦ (∅ : V), fun v ↦ v 1])
        IsBooleanAlgebraOn.definable (by
          intro i
          fin_cases i <;> first
            | exact Language.DefinableFunction.projection _
            | exact Language.DefinableFunction.const _)
    · apply Language.Definable.and
      · zdef
      · apply Language.Definable.and
        · zdef
        · apply Language.Definable.and <;> zdef
  apply hd.of_iff
  intro v
  exact ⟨fun h ↦ ⟨h.algebra, h.sets, h.join_eq, h.meet_eq, h.compl_eq⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

theorem IsAlgebraOfSubsetsOn.exists_setBooleanAlgebra {S X : V}
    (hSets : IsAlgebraOfSubsetsOn S X) (hX : IsNonempty X) :
    ∃ j m c, IsSetBooleanAlgebraOn S X j m c := by
  obtain ⟨j, m, c, hAlgebra, hj, hm, hc⟩ := hSets.exists_booleanAlgebra hX
  exact ⟨j, m, c, hAlgebra, hSets, hj, hm, hc⟩

namespace IsSetBooleanAlgebraOn
variable {S X j m c : V} (h : IsSetBooleanAlgebraOn S X j m c)
include h

theorem difference_eq {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    booleanDifference m c a b = a \ b := by
  unfold booleanDifference
  rw [h.meet_eq a ha _ (h.algebra.compl_mem hb), h.compl_eq b hb]
  ext x
  have hxX := h.sets.subset_space a ha x
  simp only [mem_inter_iff, mem_sdiff_iff]
  tauto

theorem symmDiff_eq {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    booleanSymmDiff j m c a b = setSymmetricDifference a b := by
  unfold booleanSymmDiff
  rw [h.join_eq _ (h.algebra.difference_mem ha hb) _ (h.algebra.difference_mem hb ha),
    h.difference_eq ha hb, h.difference_eq hb ha]
  rfl

theorem order_iff_subset {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ⟨a, b⟩ₖ ∈ booleanOrder S m c ∅ ↔ a ⊆ b :=
  h.algebra.set_order_iff_subset h.meet_eq ha hb

/-- A proper set ideal restricts to a proper Boolean ideal on any literal set algebra. -/
theorem restricted_ideal {I : V} (hI : IsIdealOn I X) :
    IsBooleanIdealOn (I ∩ S) S j m c ∅ X := by
  refine ⟨fun a ha ↦ (mem_inter_iff.mp ha).2,
    mem_inter_iff.mpr ⟨hI.empty_mem, h.sets.empty_mem⟩,
    fun hx ↦ hI.space_not_mem (mem_inter_iff.mp hx).1, fun a ha b hb ↦ ?_, fun a ha b hb hba ↦ ?_⟩
  · obtain ⟨haI, haS⟩ := mem_inter_iff.mp ha
    obtain ⟨hbI, hbS⟩ := mem_inter_iff.mp hb
    rw [h.join_eq a haS b hbS]
    exact mem_inter_iff.mpr ⟨hI.union_mem a haI b hbI, h.sets.union_mem a haS b hbS⟩
  · obtain ⟨haI, haS⟩ := mem_inter_iff.mp ha
    exact mem_inter_iff.mpr ⟨hI.downward a haI b ((h.order_iff_subset hb haS).mp hba), hb⟩

/-- An existing literal union in the source algebra is its Boolean join. -/
theorem union_isJoin {H : V} (hHS : H ⊆ S) (hUnion : ⋃ˢ H ∈ S) :
    IsBooleanJoin S m c ∅ H (⋃ˢ H) := by
  refine ⟨⟨hUnion, fun a ha ↦
    (h.order_iff_subset (hHS a ha) hUnion).mpr (subset_sUnion_of_mem ha)⟩, fun d hd ↦ ?_⟩
  apply (h.order_iff_subset hUnion hd.1).mpr
  intro x hx
  obtain ⟨a, ha, hxA⟩ := mem_sUnion_iff.mp hx
  exact (h.order_iff_subset (hHS a ha) hd.1).mp (hd.2 a ha) x hxA

/-- Carrier-relative intersection represents an existing Boolean meet. -/
theorem intersection_isMeet {H : V} (hHS : H ⊆ S) (hInter : intersectionWithin X H ∈ S) :
    IsBooleanMeet S m c ∅ H (intersectionWithin X H) := by
  refine ⟨⟨hInter, fun a ha ↦ (h.order_iff_subset hInter (hHS a ha)).mpr
      (fun x hx ↦ (mem_intersectionWithin.mp hx).2 a ha)⟩, fun d hd ↦ ?_⟩
  apply (h.order_iff_subset hd.1 hInter).mpr
  intro x hx
  refine mem_intersectionWithin.mpr ⟨h.sets.subset_space d hd.1 x hx, fun a ha ↦ ?_⟩
  exact (h.order_iff_subset hd.1 (hHS a ha)).mp (hd.2 a ha) x hx

/-- Canonical ideal relation membership is literal symmetric difference membership in `I`. -/
theorem idealRelation_iff_symmDiff_mem (I : V) {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ⟨a, b⟩ₖ ∈ booleanIdealRelation (I ∩ S) S j m c ↔ setSymmetricDifference a b ∈ I := by
  have hSymmMem : booleanSymmDiff j m c a b ∈ S :=
    h.algebra.join_mem (h.algebra.difference_mem ha hb) (h.algebra.difference_mem hb ha)
  simp only [mem_booleanIdealRelation, ha, hb, true_and, mem_inter_iff, hSymmMem, and_true]
  rw [h.symmDiff_eq ha hb]

omit h in
/-- Kernel equality reads quotient zero as ambient ideal membership. -/
theorem quotient_zero_iff_mem {I Z π a : V} (_h : IsSetBooleanAlgebraOn S X j m c)
    (hKer : booleanKernel π S Z = I ∩ S) (ha : a ∈ S) : π ‘ a = Z ↔ a ∈ I := by
  have hEq : a ∈ booleanKernel π S Z ↔ a ∈ I := by
    rw [hKer, mem_inter_iff]
    simp only [ha, and_true]
  simpa only [mem_booleanKernel, ha, true_and] using hEq

/-- Literal `σ`-algebra closure supplies countable Boolean joins and meets. -/
theorem sigmaComplete (hSigma : IsSigmaAlgebraOfSubsetsOn S X) :
    IsSigmaCompleteBooleanAlgebraOn S j m c ∅ X := by
  refine ⟨h.algebra, fun H hHS hCount ↦ ?_⟩
  exact ⟨⟨⋃ˢ H, h.union_isJoin hHS (hSigma.2 H hHS hCount)⟩,
    ⟨intersectionWithin X H, h.intersection_isMeet hHS (hSigma.intersectionWithin_mem hHS hCount)⟩⟩

theorem sigmaComplete_restricted_ideal {I : V}
    (hSigma : IsSigmaAlgebraOfSubsetsOn S X) (hSigmaI : IsSigmaCompleteIdealOn I X) :
    IsSigmaCompleteBooleanIdealOn (I ∩ S) S j m c ∅ X := by
  refine ⟨h.restricted_ideal hSigmaI.1, fun H hH hCount b hJoin ↦ ?_⟩
  have hHS : H ⊆ S := fun a ha ↦ (mem_inter_iff.mp (hH a ha)).2
  have hHI : H ⊆ I := fun a ha ↦ (mem_inter_iff.mp (hH a ha)).1
  have hUnionS := hSigma.2 H hHS hCount
  have hEq := h.algebra.booleanJoin_unique hJoin (h.union_isJoin hHS hUnionS)
  rw [hEq]
  exact mem_inter_iff.mpr ⟨hSigmaI.2 H hHI hCount, hUnionS⟩

/-- Quotient order is literal set difference modulo the given kernel. -/
theorem quotient_order_iff_sdiff_mem {I Q J M C Z O π a b : V}
    (_hQ : IsBooleanAlgebraOn Q J M C Z O)
    (hπ : IsBooleanHomomorphism π S Q j m c ∅ X J M C Z O)
    (hKer : booleanKernel π S Z = I ∩ S) (ha : a ∈ S) (hb : b ∈ S) :
    ⟨π ‘ a, π ‘ b⟩ₖ ∈ booleanOrder Q M C Z ↔ a \ b ∈ I := by
  have hDiffMem := h.algebra.difference_mem ha hb
  have hOrder := hπ.difference_mem_kernel_iff h.algebra ha hb
  rw [hKer, mem_inter_iff] at hOrder
  have hOrderI : ⟨π ‘ a, π ‘ b⟩ₖ ∈ booleanOrder Q M C Z ↔ booleanDifference m c a b ∈ I := by
    simpa only [hDiffMem, and_true] using hOrder.symm
  simpa only [h.difference_eq ha hb] using hOrderI

/-- Identical quotient fibers are exactly literal symmetric differences in the ambient ideal. -/
theorem quotient_eq_iff_symmDiff_mem {I Q J M C Z O π a b : V}
    (hQ : IsBooleanAlgebraOn Q J M C Z O)
    (hπ : IsBooleanHomomorphism π S Q j m c ∅ X J M C Z O)
    (hKer : booleanKernel π S Z = I ∩ S) (ha : a ∈ S) (hb : b ∈ S) :
    π ‘ a = π ‘ b ↔ setSymmetricDifference a b ∈ I := by
  have hSymmMem : booleanSymmDiff j m c a b ∈ S :=
    h.algebra.join_mem (h.algebra.difference_mem ha hb) (h.algebra.difference_mem hb ha)
  have hMapDiff (a b : V) (ha : a ∈ S) (hb : b ∈ S) :
      π ‘ (booleanDifference m c a b) = booleanDifference M C (π ‘ a) (π ‘ b) := by
    unfold booleanDifference
    rw [hπ.map_meet ha (h.algebra.compl_mem hb), hπ.map_compl hb]
  have hMap : π ‘ (booleanSymmDiff j m c a b) = booleanSymmDiff J M C (π ‘ a) (π ‘ b) := by
    unfold booleanSymmDiff
    rw [hπ.map_join (h.algebra.difference_mem ha hb) (h.algebra.difference_mem hb ha),
      hMapDiff a b ha hb, hMapDiff b a hb ha]
  let _ := hQ.carrierAlgebra
  let u : {q : V // q ∈ Q} := ⟨π ‘ a, hπ.value_mem ha⟩
  let v : {q : V // q ∈ Q} := ⟨π ‘ b, hπ.value_mem hb⟩
  have hZero : booleanSymmDiff J M C (π ‘ a) (π ‘ b) = Z ↔ π ‘ a = π ‘ b := by
    constructor
    · intro hz
      have he : symmDiff u v = ⊥ := Subtype.ext hz
      exact congrArg Subtype.val (symmDiff_eq_bot.mp he)
    · intro he
      have hSub : u = v := Subtype.ext he
      exact congrArg Subtype.val (symmDiff_eq_bot.mpr hSub)
  have hFiber : booleanSymmDiff j m c a b ∈ booleanKernel π S Z ↔ π ‘ a = π ‘ b := by
    simp only [mem_booleanKernel, hSymmMem, true_and, hMap, hZero]
  rw [hKer, mem_inter_iff] at hFiber
  have hFiberI : π ‘ a = π ‘ b ↔ booleanSymmDiff j m c a b ∈ I := by
    simpa only [hSymmMem, and_true] using hFiber.symm
  simpa only [h.symmDiff_eq ha hb] using hFiberI

end IsSetBooleanAlgebraOn

/-! ### Baire-category Boolean quotient and Borel comparison -/

/-- Properness of the meager ideal requires only that the whole carrier is not meager. -/
theorem meagerSets_isIdealOn_of_space_not_meager {T : V}
    (hNot : ¬ IsMeager T (Topology.space T)) : IsIdealOn (meagerSets T) (Topology.space T) :=
  ⟨fun _ hA ↦ (mem_meagerSets.mp hA).1, mem_meagerSets.mpr (IsMeager.empty T),
    fun hSpace ↦ hNot (mem_meagerSets.mp hSpace),
    fun _ hA _ hB ↦ mem_meagerSets.mpr ((mem_meagerSets.mp hA).union (mem_meagerSets.mp hB)),
    fun _ hA _ hBA ↦ mem_meagerSets.mpr ((mem_meagerSets.mp hA).of_subset hBA)⟩

/-- The raw proper meager ideal is `σ`-complete under explicit countable choice. -/
theorem meagerSets_isSigmaCompleteIdealOn_of_space_not_meager (hCC : HasCountableChoice V)
    {T : V} (hNot : ¬ IsMeager T (Topology.space T)) :
    IsSigmaCompleteIdealOn (meagerSets T) (Topology.space T) :=
  ⟨meagerSets_isIdealOn_of_space_not_meager hNot,
    fun _ hH hCount ↦ meagerSets_sUnion_mem hCC hH hCount⟩

/-- A Boolean homomorphism restricts to a smaller literal set algebra even when its source
operation graphs are separately calibrated. -/
theorem IsSetBooleanAlgebraOn.restrict_hom_to_set_algebra
    {S D X j m c jd md cd Q J M C Z O π : V}
    (hS : IsSetBooleanAlgebraOn S X j m c) (hD : IsSetBooleanAlgebraOn D X jd md cd)
    (hSub : D ⊆ S)
    (hπ : IsBooleanHomomorphism π S Q j m c ∅ X J M C Z O) :
    IsBooleanHomomorphism (π ↾ D) D Q jd md cd ∅ X J M C Z O := by
  have hR : π ↾ D ∈ Q ^ D := restrict_mem_function_of_mapsTo hπ.mem_function hSub
    (fun A hA ↦ hπ.value_mem (hSub A hA))
  have hVal (A : V) (hA : A ∈ D) : (π ↾ D) ‘ A = π ‘ A :=
    restrict_value_eq_on_domain hπ.mem_function hR hA
  refine ⟨hR, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hVal ∅ hD.sets.empty_mem]; exact hπ.map_zero
  · rw [hVal X hD.sets.space_mem]; exact hπ.map_one
  · intro A hA B hB
    rw [hVal _ (hD.algebra.join_mem hA hB), hVal A hA, hVal B hB,
      hD.join_eq A hA B hB, ← hS.join_eq A (hSub A hA) B (hSub B hB)]
    exact hπ.map_join (hSub A hA) (hSub B hB)
  · intro A hA B hB
    rw [hVal _ (hD.algebra.meet_mem hA hB), hVal A hA, hVal B hB,
      hD.meet_eq A hA B hB, ← hS.meet_eq A (hSub A hA) B (hSub B hB)]
    exact hπ.map_meet (hSub A hA) (hSub B hB)
  · intro A hA
    rw [hVal _ (hD.algebra.compl_mem hA), hVal A hA,
      hD.compl_eq A hA, ← hS.compl_eq A (hSub A hA)]
    exact hπ.map_compl (hSub A hA)

/-- Any onto presentations of the Borel and Baire-property algebras modulo their restricted meager
ideals are isomorphic. -/
theorem IsTopologicalSpace.borel_baireProperty_quotient_comparison
    {T j m c jb mb cb QBP QBorel J M C Z O Jb Mb Cb Zb Ob πBP πBorel : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hBP : IsSetBooleanAlgebraOn (bairePropertySets T) (Topology.space T) j m c)
    (hBorel : IsSetBooleanAlgebraOn (borelSets T) (Topology.space T) jb mb cb)
    (hQBP : IsBooleanAlgebraOn QBP J M C Z O)
    (hQBorel : IsBooleanAlgebraOn QBorel Jb Mb Cb Zb Ob)
    (hπBP : IsBooleanHomomorphism πBP (bairePropertySets T) QBP
      j m c ∅ (Topology.space T) J M C Z O)
    (hπBorel : IsBooleanHomomorphism πBorel (borelSets T) QBorel
      jb mb cb ∅ (Topology.space T) Jb Mb Cb Zb Ob)
    (hOntoBP : range πBP = QBP) (hOntoBorel : range πBorel = QBorel)
    (hKerBP : booleanKernel πBP (bairePropertySets T) Z = meagerSets T ∩ bairePropertySets T)
    (hKerBorel : booleanKernel πBorel (borelSets T) Zb = meagerSets T ∩ borelSets T) :
    ∃ F, IsBooleanIsomorphism F QBorel QBP Jb Mb Cb Zb Ob J M C Z O ∧
      ∀ A ∈ borelSets T, F ‘ (πBorel ‘ A) = πBP ‘ A := by
  have hSub := hT.borelSets_subset_bairePropertySets hCC
  have hRestricted := hBP.restrict_hom_to_set_algebra hBorel hSub hπBP
  have hRestrVal (A : V) (hA : A ∈ borelSets T) : (πBP ↾ (borelSets T)) ‘ A = πBP ‘ A :=
    restrict_value_eq_on_domain hπBP.mem_function hRestricted.mem_function hA
  have hRestrOnto : range (πBP ↾ (borelSets T)) = QBP := by
    apply subset_antisymm (range_subset_of_mem_function hRestricted.mem_function)
    intro q hq
    obtain ⟨A, hA, hAq⟩ := function_range_preimage hπBP.mem_function (hOntoBP.symm ▸ hq)
    obtain ⟨U, hU, hDiff⟩ := (mem_bairePropertySets.mp hA).2
    have hUBorel := hT.open_mem_borelSets hU
    have hEq : πBP ‘ A = πBP ‘ U :=
      (hBP.quotient_eq_iff_symmDiff_mem hQBP hπBP hKerBP hA (hSub U hUBorel)).mpr
        (mem_meagerSets.mpr hDiff)
    have hValue : (πBP ↾ (borelSets T)) ‘ U = q :=
      (hRestrVal U hUBorel).trans (hEq.symm.trans hAq)
    exact hValue ▸ value_mem_range hRestricted.mem_function hUBorel
  have hFibers : ∀ A ∈ borelSets T, ∀ B ∈ borelSets T,
      πBorel ‘ A = πBorel ‘ B ↔
        (πBP ↾ (borelSets T)) ‘ A = (πBP ↾ (borelSets T)) ‘ B := by
    intro A hA B hB
    rw [hRestrVal A hA, hRestrVal B hB]
    exact (hBorel.quotient_eq_iff_symmDiff_mem hQBorel hπBorel hKerBorel hA hB).trans
      (hBP.quotient_eq_iff_symmDiff_mem hQBP hπBP hKerBP (hSub A hA) (hSub B hB)).symm
  obtain ⟨F, hF, hFactor⟩ := exists_booleanIsomorphism_of_same_fibers
    hBorel.algebra hQBorel hQBP hπBorel hRestricted hOntoBorel hRestrOnto hFibers
  exact ⟨F, hF, fun A hA ↦ (hFactor A hA).trans (hRestrVal A hA)⟩

/-- Present a supplied Baire-property quotient by the canonical Borel quotient of the same meager
ideal. -/
theorem IsTopologicalSpace.exists_borel_presentation_of_baireProperty_quotient
    {T j m c QBP J M C Z O πBP : V}
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hNot : ¬ IsMeager T (Topology.space T))
    (hBP : IsSetBooleanAlgebraOn (bairePropertySets T) (Topology.space T) j m c)
    (hQBP : IsBooleanAlgebraOn QBP J M C Z O)
    (hπBP : IsBooleanHomomorphism πBP (bairePropertySets T) QBP
      j m c ∅ (Topology.space T) J M C Z O)
    (hOntoBP : range πBP = QBP)
    (hKerBP : booleanKernel πBP (bairePropertySets T) Z = meagerSets T ∩ bairePropertySets T) :
    ∃ jb mb cb, IsSetBooleanAlgebraOn (borelSets T) (Topology.space T) jb mb cb ∧
      let Rb := booleanIdealRelation (meagerSets T ∩ borelSets T) (borelSets T) jb mb cb
      let Qb := booleanQuotient (meagerSets T ∩ borelSets T) (borelSets T) jb mb cb
      ∃ Jb Mb Cb πb F,
        IsBooleanAlgebraOn Qb Jb Mb Cb
          (eqClass Rb (borelSets T) ∅) (eqClass Rb (borelSets T) (Topology.space T)) ∧
        IsBooleanHomomorphism πb (borelSets T) Qb jb mb cb ∅ (Topology.space T)
          Jb Mb Cb (eqClass Rb (borelSets T) ∅) (eqClass Rb (borelSets T) (Topology.space T)) ∧
        range πb = Qb ∧ (∀ A ∈ borelSets T, πb ‘ A = eqClass Rb (borelSets T) A) ∧
        booleanKernel πb (borelSets T) (eqClass Rb (borelSets T) ∅) =
          meagerSets T ∩ borelSets T ∧
        IsBooleanIsomorphism F Qb QBP Jb Mb Cb (eqClass Rb (borelSets T) ∅)
          (eqClass Rb (borelSets T) (Topology.space T)) J M C Z O ∧
        (∀ A ∈ borelSets T, F ‘ (πb ‘ A) = πBP ‘ A) := by
  have hX : IsNonempty (Topology.space T) := ne_empty_iff_isNonempty.mp
    (fun hEmpty ↦ hBP.algebra.zero_ne_one hEmpty.symm)
  obtain ⟨jb, mb, cb, hBorel⟩ := (borelSets_isSigmaAlgebra T).1.exists_setBooleanAlgebra hX
  have hIdeal := hBorel.restricted_ideal (meagerSets_isIdealOn_of_space_not_meager hNot)
  obtain ⟨Jb, Mb, Cb, πb, hQb, hπb, hOntob, hValb, hKerb⟩ := hBorel.algebra.quotient_exists hIdeal
  obtain ⟨F, hF, hFactor⟩ := hT.borel_baireProperty_quotient_comparison hCC hBP hBorel
    hQBP hQb hπBP hπb hOntoBP hOntob hKerBP hKerb
  exact ⟨jb, mb, cb, hBorel, Jb, Mb, Cb, πb, F, hQb, hπb, hOntob, hValb, hKerb, hF, hFactor⟩

/-- The nonzero images of the members of a basis. -/
noncomputable def nonzeroBasisQuotientClasses (π B z : V) : V :=
  {q ∈ range (π ↾ B); q ≠ z}

instance nonzeroBasisQuotientClasses.definable :
    ℒₛₑₜ-function₃[V] nonzeroBasisQuotientClasses := by
  have hd : ℒₛₑₜ-relation₄[V] (fun D π B z ↦
      ∀ q, q ∈ D ↔ q ∈ range (π ↾ B) ∧ q ≠ z) := by zdef
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, nonzeroBasisQuotientClasses, mem_sep_iff]
  rfl

/-- Countable basis classes are order-dense modulo the meager ideal. -/
theorem IsSetBooleanAlgebraOn.baireQuotient_countable_dense
    {T B j m c Q J M C Z O π : V}
    (hSets : IsSetBooleanAlgebraOn (bairePropertySets T) (Topology.space T) j m c)
    (hT : IsTopologicalSpace T) (hCC : HasCountableChoice V)
    (hBasis : IsBasisFor T B) (hCount : B ≤# (ω : V))
    (hQ : IsBooleanAlgebraOn Q J M C Z O)
    (hπ : IsBooleanHomomorphism π (bairePropertySets T) Q j m c ∅ (Topology.space T) J M C Z O)
    (hOnto : range π = Q)
    (hKer : booleanKernel π (bairePropertySets T) Z = meagerSets T ∩ bairePropertySets T) :
    nonzeroBasisQuotientClasses π B Z ≤# (ω : V) ∧
      IsDenseBooleanSubset (nonzeroBasisQuotientClasses π B Z) Q M C Z := by
  have hBSource : B ⊆ bairePropertySets T := fun U hU ↦
    mem_bairePropertySets.mpr (hT.open_hasBaireProperty (hBasis.mem_topology hU))
  have hr : π ↾ B ∈ Q ^ B := restrict_mem_function_of_mapsTo hπ.mem_function
    hBSource (fun U hU ↦ hπ.value_mem (hBSource U hU))
  have hValue U hU : (π ↾ B) ‘ U = π ‘ U :=
    restrict_value_eq_on_domain hπ.mem_function hr hU
  refine ⟨(cardLE_of_subset (show nonzeroBasisQuotientClasses π B Z ⊆ range (π ↾ B)
      from sep_subset)).trans
      (range_cardLE_omega_of_mem_function_of_cardLE_omega hr hCount),
    ⟨subset_trans sep_subset (range_subset_of_mem_function hr),
     fun hz ↦ (mem_sep_iff.mp hz).2 rfl, fun q hq hqNe ↦ ?_⟩⟩
  obtain ⟨A, hA, hAq⟩ := function_range_preimage hπ.mem_function (hOnto.symm ▸ hq)
  have hNotA : ¬ IsMeager T A := fun hMeager ↦
    hqNe (hAq.symm.trans ((hSets.quotient_zero_iff_mem hKer hA).mpr (mem_meagerSets.mpr hMeager)))
  obtain ⟨U, hUB, hNotU, hUA⟩ :=
    (mem_bairePropertySets.mp hA).exists_nonmeager_basis_refinement hT hCC hBasis hCount hNotA
  have hUS := hBSource U hUB
  have hUZ : π ‘ U ≠ Z := fun hZero ↦
    hNotU (mem_meagerSets.mp ((hSets.quotient_zero_iff_mem hKer hUS).mp hZero))
  refine ⟨π ‘ U, mem_sep_iff.mpr ⟨hValue U hUB ▸ value_mem_range hr hUB, hUZ⟩, ?_⟩
  rw [← hAq]
  exact (hSets.quotient_order_iff_sdiff_mem hQ hπ hKer hUS hA).mpr (mem_meagerSets.mpr hUA)

/-- `σ`-completeness and the countable dense basis upgrade the Baire-property quotient to a
complete Boolean algebra with countable antichains. -/
theorem IsSetBooleanAlgebraOn.baireQuotient_complete_of_secondCountable
    {T j m c Q J M C Z O π : V}
    (hSets : IsSetBooleanAlgebraOn (bairePropertySets T) (Topology.space T) j m c)
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T)
    (hCC : HasCountableChoice V)
    (hIdeal : IsSigmaCompleteIdealOn (meagerSets T) (Topology.space T))
    (hQ : IsBooleanAlgebraOn Q J M C Z O)
    (hπ : IsBooleanHomomorphism π (bairePropertySets T) Q j m c ∅ (Topology.space T) J M C Z O)
    (hOnto : range π = Q)
    (hKer : booleanKernel π (bairePropertySets T) Z = meagerSets T ∩ bairePropertySets T) :
    IsCompleteBooleanAlgebraOn Q J M C Z O ∧
      (∀ H, IsBooleanAntichainOn H Q M Z → H ≤# (ω : V)) ∧
      ∃ B, IsBasisFor T B ∧ B ≤# (ω : V) ∧
        nonzeroBasisQuotientClasses π B Z ≤# (ω : V) ∧
        IsDenseBooleanSubset (nonzeroBasisQuotientClasses π B Z) Q M C Z := by
  have hSigmaSets := hT.bairePropertySets_isSigmaAlgebra hCC
  have hSigmaSource := hSets.sigmaComplete hSigmaSets
  have hSigmaKernel : IsSigmaCompleteBooleanIdealOn
      (booleanKernel π (bairePropertySets T) Z) (bairePropertySets T)
      j m c ∅ (Topology.space T) := by
    rw [hKer]
    exact hSets.sigmaComplete_restricted_ideal hSigmaSets hIdeal
  have hSigmaQ := hπ.sigmaComplete_of_surjective hCC hSigmaSource hQ hOnto hSigmaKernel
  obtain ⟨B, hCount, hBasis⟩ := hSecond
  obtain ⟨hECount, hDense⟩ :=
    hSets.baireQuotient_countable_dense hT hCC hBasis hCount hQ hπ hOnto hKer
  exact ⟨hSigmaQ.complete_of_countable_dense hDense hECount,
    fun H hH ↦ hQ.antichain_countable_of_countable_dense hDense hECount hH,
    B, hBasis, hCount, hECount, hDense⟩

/-- The Baire-property quotient by meager sets is a complete Boolean algebra with a countable
order-dense basis and countable antichains. Its canonical Borel presentation is isomorphic and
complete as well. -/
theorem exists_complete_baireCategoryQuotient {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T)
    (hCC : HasCountableChoice V) (hNotMeager : ¬ IsMeager T (Topology.space T)) :
    ∃ j m c, IsSetBooleanAlgebraOn (bairePropertySets T) (Topology.space T) j m c ∧
      let S := bairePropertySets T
      let I := meagerSets T ∩ S
      let R := booleanIdealRelation I S j m c
      let Q := booleanQuotient I S j m c
      let Z := eqClass R S ∅
      let O := eqClass R S (Topology.space T)
      ∃ J M C π, IsCompleteBooleanAlgebraOn Q J M C Z O ∧
        IsBooleanHomomorphism π S Q j m c ∅ (Topology.space T) J M C Z O ∧
        range π = Q ∧ (∀ A ∈ S, π ‘ A = eqClass R S A) ∧
        booleanKernel π S Z = I ∧
        (∀ H, IsBooleanAntichainOn H Q M Z → H ≤# (ω : V)) ∧
        (∃ B, IsBasisFor T B ∧ B ≤# (ω : V) ∧
          nonzeroBasisQuotientClasses π B Z ≤# (ω : V) ∧
          IsDenseBooleanSubset (nonzeroBasisQuotientClasses π B Z) Q M C Z) ∧
        ∃ jb mb cb, IsSetBooleanAlgebraOn (borelSets T) (Topology.space T) jb mb cb ∧
          let Sb := borelSets T
          let Ib := meagerSets T ∩ Sb
          let Rb := booleanIdealRelation Ib Sb jb mb cb
          let Qb := booleanQuotient Ib Sb jb mb cb
          let Zb := eqClass Rb Sb ∅
          let Ob := eqClass Rb Sb (Topology.space T)
          ∃ Jb Mb Cb πb F, IsCompleteBooleanAlgebraOn Qb Jb Mb Cb Zb Ob ∧
            IsBooleanHomomorphism πb Sb Qb jb mb cb ∅ (Topology.space T) Jb Mb Cb Zb Ob ∧
            range πb = Qb ∧ (∀ A ∈ Sb, πb ‘ A = eqClass Rb Sb A) ∧
            booleanKernel πb Sb Zb = Ib ∧
            IsBooleanIsomorphism F Qb Q Jb Mb Cb Zb Ob J M C Z O ∧
            (∀ A ∈ Sb, F ‘ (πb ‘ A) = π ‘ A) := by
  have hIdeal := meagerSets_isIdealOn_of_space_not_meager hNotMeager
  have hSigmaIdeal := meagerSets_isSigmaCompleteIdealOn_of_space_not_meager hCC hNotMeager
  obtain ⟨j, m, c, hSets⟩ :=
    hT.bairePropertySets_isAlgebra.exists_setBooleanAlgebra hIdeal.space_nonempty
  obtain ⟨J, M, C, π, hQ, hπ, hOnto, hClass, hKer⟩ :=
    hSets.algebra.quotient_exists (hSets.restricted_ideal hIdeal)
  obtain ⟨hComplete, hCCC, B, hBasis, hCount, hECount, hDense⟩ :=
    hSets.baireQuotient_complete_of_secondCountable hT hSecond hCC hSigmaIdeal hQ hπ hOnto hKer
  obtain ⟨jb, mb, cb, hBorel, Jb, Mb, Cb, πb, F, hQb, hπb, hOntob, hClassb, hKerb, hF, hFactor⟩ :=
    hT.exists_borel_presentation_of_baireProperty_quotient hCC hNotMeager hSets hQ hπ hOnto hKer
  exact ⟨j, m, c, hSets, J, M, C, π, hComplete, hπ, hOnto, hClass, hKer,
    hCCC, ⟨B, hBasis, hCount, hECount, hDense⟩,
    jb, mb, cb, hBorel, Jb, Mb, Cb, πb, F, hF.complete_of_target hQb hComplete,
    hπb, hOntob, hClassb, hKerb, hF, hFactor⟩

end FFL.FirstOrder.SetTheory
