module

public import Foundation.FirstOrder.SetTheory.Measure.Series
public import Foundation.FirstOrder.SetTheory.Measure.Ideal
public import Foundation.FirstOrder.SetTheory.Cardinal.Power

/-!
# Binary Splitting Trees for Atomless Countably Saturated Ideals

This file implements Ulam's transfinite splitting-tree reduction for an
atomless countably saturated (ccc) ideal $I$ on a set $X$:

- using a single object-level splitting selector (`IsIdealSplitSelector`), we
  recursively build a transfinite family of pairwise disjoint positive levels
  (`IsIdealLevelSystem`) up to $\omega_1$;
- by the countable chain condition (`HasCountableDisjointPositiveSets`), every
  point $x \in X$ drops out of the positive levels at some countable limit
  ordinal (`IsIdealLevelSystem.exists_terminal_cell`), partitioning $X$ into
  null terminal cells (`IsIdealLevelSystem.terminal_union`,
  `IsIdealLevelSystem.terminal_disjoint`);
- each terminal cell is uniquely coded by its countable branch of positive
  nodes (`IsIdealLevelSystem.terminalCode_injective`,
  `IsIdealLevelSystem.terminalFamily_cardLE_continuum`), producing a map
  $g : X \to 2^\omega$ all of whose fibers belong to $I$
  (`IsAtomlessIdealOn.exists_continuum_null_fiber_map`).

## References

- [Jec03] Thomas Jech, *Set Theory*, Chapter 10 (Theorem 10.1, Ulam's Theorem
  on Real-Valued Measurable Cardinals).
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

private lemma isLimitOrdinal_of_not_succ {α : V} (hα : IsOrdinal α)
    (h0 : α ≠ 0) (hns : ¬ ∃ β, α = succ β) : IsLimitOrdinal α := by
  refine ⟨hα, h0, fun β hβ ↦ ?_⟩
  have : IsOrdinal β := hα.of_mem hβ
  have : IsOrdinal (succ β) := IsOrdinal.succ
  rcases IsOrdinal.mem_trichotomy (succ β) α with hlt | heq | hgt
  · exact hlt
  · exact (hns ⟨β, heq.symm⟩).elim
  · rcases mem_succ_iff.mp hgt with rfl | hgt
    · exact (mem_irrefl α hβ).elim
    · exact (mem_irrefl α (hα.transitive _ hβ _ hgt)).elim

private lemma not_exists_succ_of_isLimitOrdinal {α : V} (h : IsLimitOrdinal α) :
    ¬ ∃ β, α = succ β := fun ⟨β, hβ⟩ ↦
  mem_irrefl α (hβ ▸ h.2.2 β (hβ.symm ▸ mem_succ_self β))

/-! ### Splitting selectors and successor levels -/

noncomputable def idealSplitCandidates (I A : V) : V :=
  sep (℘ A) (fun B ↦ B ∉ I ∧ A \ B ∉ I) (by zdef)

@[simp] theorem mem_idealSplitCandidates {I A B : V} :
    B ∈ idealSplitCandidates I A ↔ B ⊆ A ∧ B ∉ I ∧ A \ B ∉ I := by
  simp only [idealSplitCandidates, mem_sep_iff, mem_power_iff]

instance idealSplitCandidates.definable : ℒₛₑₜ-function₂[V] idealSplitCandidates := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S I A ↦ ∀ B, B ∈ S ↔ B ⊆ A ∧ B ∉ I ∧ A \ B ∉ I) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = idealSplitCandidates (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_idealSplitCandidates]

def IsIdealSplitSelector (s I X : V) : Prop :=
  s ∈ (℘ X) ^ ((℘ X) \ I) ∧
    ∀ A ∈ (℘ X) \ I, s ‘ A ∈ idealSplitCandidates I A

instance IsIdealSplitSelector.definable : ℒₛₑₜ-relation₃[V] IsIdealSplitSelector := by
  unfold IsIdealSplitSelector; zdef

/-- One object-level choice function supplies all splittings simultaneously. -/
theorem IsAtomlessIdealOn.exists_splitSelector {I X : V}
    (h : IsAtomlessIdealOn I X) (hAC : HasChoice V) : ∃ s, IsIdealSplitSelector s I X := by
  obtain ⟨c, _, hc⟩ := hAC.exists_power_choiceFunction (℘ X)
  have hsel (A : V) (hA : A ∈ (℘ X) \ I) :
      c ‘ (idealSplitCandidates I A) ∈ idealSplitCandidates I A := by
    obtain ⟨hAX, hpos⟩ := mem_sdiff_iff.mp hA
    have hsub := mem_power_iff.mp hAX
    apply hc
    · intro B hB
      exact mem_power_iff.mpr (subset_trans (mem_idealSplitCandidates.mp hB).1 hsub)
    · obtain ⟨B, hB, hBI, hAI⟩ := h.1.split_of_not_atom hsub hpos (h.2 A hsub)
      exact ⟨B, mem_idealSplitCandidates.mpr ⟨hB, hBI, hAI⟩⟩
  have hsDef : ℒₛₑₜ-function₁[V] (fun A ↦ c ‘ (idealSplitCandidates I A)) := by zdef
  have hsMap : ∀ A ∈ (℘ X) \ I, c ‘ (idealSplitCandidates I A) ∈ ℘ X := fun A hA ↦
    mem_power_iff.mpr (subset_trans (mem_idealSplitCandidates.mp (hsel A hA)).1
      (mem_power_iff.mp (mem_sdiff_iff.mp hA).1))
  let s := graphOfDefinable ((℘ X) \ I) (℘ X) (fun A ↦ c ‘ (idealSplitCandidates I A)) hsDef
  have hs : s ∈ (℘ X) ^ ((℘ X) \ I) := graphOfDefinable_mem_function hsDef hsMap
  refine ⟨s, hs, fun A hA ↦ ?_⟩
  rw [value_graphOfDefinable hsDef hsMap hA]
  exact hsel A hA

def IsPositiveDisjointFamily (I X L : V) : Prop :=
  L ⊆ ℘ X ∧ (∀ A ∈ L, A ∉ I) ∧
    ∀ A ∈ L, ∀ B ∈ L, A ≠ B → A ∩ B = ∅

instance IsPositiveDisjointFamily.definable : ℒₛₑₜ-relation₃[V] IsPositiveDisjointFamily := by
  unfold IsPositiveDisjointFamily; zdef

noncomputable def idealSplitLevel (s X L : V) : V :=
  sep (℘ X) (fun B ↦ ∃ A ∈ L, B = s ‘ A ∨ B = A \ s ‘ A) (by zdef)

@[simp] theorem mem_idealSplitLevel {s X L B : V} :
    B ∈ idealSplitLevel s X L ↔ B ⊆ X ∧ ∃ A ∈ L, B = s ‘ A ∨ B = A \ s ‘ A := by
  simp only [idealSplitLevel, mem_sep_iff, mem_power_iff]

instance idealSplitLevel.definable : ℒₛₑₜ-function₃[V] idealSplitLevel := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K s X L ↦ ∀ B, B ∈ K ↔
      B ⊆ X ∧ ∃ A ∈ L, B = s ‘ A ∨ B = A \ s ‘ A) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = idealSplitLevel (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_idealSplitLevel]

theorem IsIdealSplitSelector.child_spec {s I X L A : V} (hs : IsIdealSplitSelector s I X)
    (hL : IsPositiveDisjointFamily I X L) (hA : A ∈ L) :
    s ‘ A ⊆ A ∧ s ‘ A ∉ I ∧ A \ s ‘ A ∉ I :=
  mem_idealSplitCandidates.mp (hs.2 A (mem_sdiff_iff.mpr ⟨hL.1 A hA, hL.2.1 A hA⟩))

theorem IsIdealSplitSelector.splitLevel_positiveDisjoint {s I X L : V}
    (hs : IsIdealSplitSelector s I X) (hL : IsPositiveDisjointFamily I X L) :
    IsPositiveDisjointFamily I X (idealSplitLevel s X L) := by
  refine ⟨fun B hB ↦ mem_power_iff.mpr (mem_idealSplitLevel.mp hB).1, ?_, ?_⟩
  · intro B hB
    obtain ⟨_, A, hA, hb⟩ := mem_idealSplitLevel.mp hB
    rcases hb with rfl | rfl
    · exact (hs.child_spec hL hA).2.1
    · exact (hs.child_spec hL hA).2.2
  · intro B hB C hC hne
    obtain ⟨_, A, hA, hb⟩ := mem_idealSplitLevel.mp hB
    obtain ⟨_, D, hD, hc⟩ := mem_idealSplitLevel.mp hC
    have hBA : B ⊆ A := by
      rcases hb with rfl | rfl
      · exact (hs.child_spec hL hA).1
      · exact fun _ hx ↦ (mem_sdiff_iff.mp hx).1
    have hCD : C ⊆ D := by
      rcases hc with rfl | rfl
      · exact (hs.child_spec hL hD).1
      · exact fun _ hx ↦ (mem_sdiff_iff.mp hx).1
    ext x
    simp only [not_mem_empty, iff_false]
    intro hx
    obtain ⟨hxB, hxC⟩ := mem_inter_iff.mp hx
    by_cases hAD : A = D
    · subst D
      rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
      · exact hne rfl
      · exact (mem_sdiff_iff.mp hxC).2 hxB
      · exact (mem_sdiff_iff.mp hxB).2 hxC
      · exact hne rfl
    · exact not_mem_empty
        ((hL.2.2 A hA D hD hAD) ▸ mem_inter_iff.mpr ⟨hBA x hxB, hCD x hxC⟩)

theorem IsIdealSplitSelector.splitLevel_union {s I X L : V}
    (hs : IsIdealSplitSelector s I X) (hL : IsPositiveDisjointFamily I X L) :
    ⋃ˢ (idealSplitLevel s X L) = ⋃ˢ L := by
  ext x
  constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
    obtain ⟨_, A, hA, hb⟩ := mem_idealSplitLevel.mp hB
    refine mem_sUnion_iff.mpr ⟨A, hA, ?_⟩
    rcases hb with rfl | rfl
    · exact (hs.child_spec hL hA).1 x hxB
    · exact (mem_sdiff_iff.mp hxB).1
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    have hAX := mem_power_iff.mp (hL.1 A hA)
    by_cases hb : x ∈ s ‘ A
    · exact mem_sUnion_iff.mpr ⟨s ‘ A, mem_idealSplitLevel.mpr
        ⟨subset_trans (hs.child_spec hL hA).1 hAX, A, hA, Or.inl rfl⟩, hb⟩
    · exact mem_sUnion_iff.mpr ⟨A \ s ‘ A, mem_idealSplitLevel.mpr
        ⟨fun y hy ↦ hAX y (mem_sdiff_iff.mp hy).1, A, hA, Or.inr rfl⟩,
        mem_sdiff_iff.mpr ⟨hxA, hb⟩⟩

theorem IsIdealSplitSelector.splitLevel_countable {s I X L : V}
    (hs : IsIdealSplitSelector s I X) (hL : IsPositiveDisjointFamily I X L)
    (hcc : HasCountableDisjointPositiveSets I X) : idealSplitLevel s X L ≤# (ω : V) := by
  have hh := hs.splitLevel_positiveDisjoint hL
  exact hcc _ hh.1 hh.2.1 hh.2.2

/-! ### Limit levels and transfinite recursion -/

/-- All intersections of choices of cells at earlier levels (including null/empty ones). -/
noncomputable def idealLimitPieces (X L θ : V) : V :=
  sep (℘ X) (fun A ↦ ∃ b ∈ (℘ X) ^ θ,
    (∀ i ∈ θ, b ‘ i ∈ L ‘ i) ∧ A = intersectionWithin X (range b)) (by zdef)

@[simp] theorem mem_idealLimitPieces {X L θ A : V} :
    A ∈ idealLimitPieces X L θ ↔ A ⊆ X ∧ ∃ b ∈ (℘ X) ^ θ,
      (∀ i ∈ θ, b ‘ i ∈ L ‘ i) ∧ A = intersectionWithin X (range b) := by
  simp only [idealLimitPieces, mem_sep_iff, mem_power_iff]

instance idealLimitPieces.definable : ℒₛₑₜ-function₃[V] idealLimitPieces := by
  have hd : ℒₛₑₜ-relation₄[V] (fun H X L θ ↦ ∀ A, A ∈ H ↔ A ⊆ X ∧
      ∃ b ∈ (℘ X) ^ θ, (∀ i ∈ θ, b ‘ i ∈ L ‘ i) ∧ A = intersectionWithin X (range b)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = idealLimitPieces (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_idealLimitPieces]

theorem idealLimitPieces_disjoint {I X L θ : V}
    (hL : ∀ i ∈ θ, IsPositiveDisjointFamily I X (L ‘ i)) :
    ∀ A ∈ idealLimitPieces X L θ, ∀ C ∈ idealLimitPieces X L θ, A ≠ C → A ∩ C = ∅ := by
  intro A hA C hC hne
  obtain ⟨_, b, hb, hbl, rfl⟩ := mem_idealLimitPieces.mp hA
  obtain ⟨_, c, hc, hcl, rfl⟩ := mem_idealLimitPieces.mp hC
  ext x
  simp only [not_mem_empty, iff_false]
  intro hx
  obtain ⟨hxb, hxc⟩ := mem_inter_iff.mp hx
  have he (i : V) (hi : i ∈ θ) : b ‘ i = c ‘ i := by
    by_contra hh
    have hxbi := (mem_intersectionWithin.mp hxb).2 _ (value_mem_range hb hi)
    have hxci := (mem_intersectionWithin.mp hxc).2 _ (value_mem_range hc hi)
    exact not_mem_empty
      (((hL i hi).2.2 _ (hbl i hi) _ (hcl i hi) hh) ▸ mem_inter_iff.mpr ⟨hxbi, hxci⟩)
  have hbc : b = c := by
    apply function_ext hb hc
    intro i hi D _ hiD
    obtain ⟨E, _, hiE⟩ := exists_of_mem_function hc i hi
    have hED := (value_eq_of_kpair_mem hc hiE).symm.trans
      ((he i hi).symm.trans (value_eq_of_kpair_mem hb hiD))
    exact hED ▸ hiE
  exact hne (congrArg (fun b ↦ intersectionWithin X (range b)) hbc)

/-- Every point surviving all earlier levels belongs to a limit cell (without choice). -/
theorem mem_union_idealLimitPieces {I X L θ x : V}
    (hL : ∀ i ∈ θ, IsPositiveDisjointFamily I X (L ‘ i)) :
    x ∈ ⋃ˢ (idealLimitPieces X L θ) ↔ x ∈ X ∧ ∀ i ∈ θ, ∃ A ∈ L ‘ i, x ∈ A := by
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    obtain ⟨_, b, hb, hbl, rfl⟩ := mem_idealLimitPieces.mp hA
    obtain ⟨hxX, hxB⟩ := mem_intersectionWithin.mp hxA
    exact ⟨hxX, fun i hi ↦ ⟨b ‘ i, hbl i hi, hxB _ (value_mem_range hb hi)⟩⟩
  · rintro ⟨hxX, hx⟩
    let b : V := sep (θ ×ˢ (℘ X)) (fun p ↦ kpair.π₂ p ∈ L ‘ (kpair.π₁ p) ∧ x ∈ kpair.π₂ p)
      (by zdef)
    have hpair (i A : V) : ⟨i, A⟩ₖ ∈ b ↔ i ∈ θ ∧ A ∈ ℘ X ∧ A ∈ L ‘ i ∧ x ∈ A := by
      simp only [b, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
      tauto
    have hb : b ∈ (℘ X) ^ θ := by
      apply mem_function.intro
      · intro p hp; exact (mem_sep_iff.mp hp).1
      · intro i hi
        obtain ⟨A, hA, hxA⟩ := hx i hi
        refine ⟨A, (hpair i A).mpr ⟨hi, (hL i hi).1 A hA, hA, hxA⟩, fun C hC ↦ ?_⟩
        obtain ⟨_, _, hCl, hxC⟩ := (hpair i C).mp hC
        by_contra hne
        exact not_mem_empty (((hL i hi).2.2 C hCl A hA hne) ▸ mem_inter_iff.mpr ⟨hxC, hxA⟩)
    have hval (i : V) (hi : i ∈ θ) : b ‘ i ∈ L ‘ i ∧ x ∈ b ‘ i := by
      obtain ⟨A, _, hiA⟩ := exists_of_mem_function hb i hi
      have he := value_eq_of_kpair_mem hb hiA
      exact he.symm ▸ ((hpair i A).mp hiA).2.2
    refine mem_sUnion_iff.mpr ⟨intersectionWithin X (range b), mem_idealLimitPieces.mpr
      ⟨fun y hy ↦ (mem_intersectionWithin.mp hy).1, b, hb, fun i hi ↦ (hval i hi).1, rfl⟩, ?_⟩
    refine mem_intersectionWithin.mpr ⟨hxX, fun A hA ↦ ?_⟩
    obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
    exact (value_eq_of_kpair_mem hb hiA) ▸ (hval i (mem_of_mem_functions hb hiA).1).2

theorem idealLimitPieces_positiveDisjoint {I X L θ : V}
    (hL : ∀ i ∈ θ, IsPositiveDisjointFamily I X (L ‘ i)) :
    IsPositiveDisjointFamily I X ((idealLimitPieces X L θ) \ I) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA; exact mem_power_iff.mpr (mem_idealLimitPieces.mp (mem_sdiff_iff.mp hA).1).1
  · intro A hA; exact (mem_sdiff_iff.mp hA).2
  · intro A hA C hC hne
    exact idealLimitPieces_disjoint hL A (mem_sdiff_iff.mp hA).1 C (mem_sdiff_iff.mp hC).1 hne

theorem idealLimitPieces_positive_countable {I X L θ : V}
    (hL : ∀ i ∈ θ, IsPositiveDisjointFamily I X (L ‘ i))
    (hcc : HasCountableDisjointPositiveSets I X) :
    ((idealLimitPieces X L θ) \ I) ≤# (ω : V) := by
  have hh := idealLimitPieces_positiveDisjoint hL
  exact hcc _ hh.1 hh.2.1 hh.2.2

noncomputable def idealLevelStep (s I X r : V) : V := by
  classical
  exact if domain r = 0 then {X}
    else if ∃ β, domain r = succ β then idealSplitLevel s X (r ‘ (⋃ˢ (domain r)))
    else idealLimitPieces X r (domain r) \ I

instance idealLevelStep.definable : ℒₛₑₜ-function₄[V] idealLevelStep := by
  have hd : ℒₛₑₜ-relation₅[V] (fun Y s I X r ↦
    (domain r = 0 ∧ Y = {X}) ∨
    (domain r ≠ 0 ∧ (∃ β, domain r = succ β) ∧ Y = idealSplitLevel s X (r ‘ (⋃ˢ (domain r)))) ∨
    (domain r ≠ 0 ∧ ¬ (∃ β, domain r = succ β) ∧ Y = idealLimitPieces X r (domain r) \ I)) := by
    zdef
  apply hd.of_iff
  intro v
  change v 0 = idealLevelStep (v 1) (v 2) (v 3) (v 4) ↔ _
  unfold idealLevelStep
  split_ifs <;> simp_all

theorem idealLevelStep_mem (s I X r : V) : idealLevelStep s I X r ∈ ℘ (℘ X) := by
  apply mem_power_iff.mpr
  intro A hA
  unfold idealLevelStep at hA
  split_ifs at hA
  · exact (mem_singleton_iff.mp hA).symm ▸ mem_power_iff.mpr (subset_refl X)
  · exact mem_power_iff.mpr (mem_idealSplitLevel.mp hA).1
  · exact mem_power_iff.mpr (mem_idealLimitPieces.mp (mem_sdiff_iff.mp hA).1).1

def IsIdealLevelSystem (F s I X θ : V) : Prop :=
  IsOrdinal θ ∧ F ∈ (℘ (℘ X)) ^ θ ∧
    ∀ i ∈ θ, F ‘ i = idealLevelStep s I X (F ↾ i)

instance IsIdealLevelSystem.definable : ℒₛₑₜ-relation₅[V] IsIdealLevelSystem := by
  unfold IsIdealLevelSystem
  zdef

theorem exists_idealLevelSystem (s I X : V) {θ : V} (hθ : IsOrdinal θ) :
    ∃ F, IsIdealLevelSystem F s I X θ := by
  obtain ⟨F, hF, hrec⟩ := exists_exact_bounded_ordinal_recursion
    (idealLevelStep s I X) (by zdef) hθ fun _ _ r _ ↦ idealLevelStep_mem s I X r
  exact ⟨F, hθ, hF, hrec⟩

theorem IsIdealLevelSystem.restrict_domain {F s I X θ i : V}
    (h : IsIdealLevelSystem F s I X θ) (hi : i ∈ θ) : domain (F ↾ i) = i := by
  rw [domain_restrict_eq, domain_eq_of_mem_function h.2.1]
  exact inter_eq_right_of_subset (h.1.transitive _ hi)

theorem IsIdealLevelSystem.zero {F s I X θ : V}
    (h : IsIdealLevelSystem F s I X θ) (h0 : (0 : V) ∈ θ) : F ‘ (0 : V) = {X} := by
  rw [h.2.2 0 h0]
  unfold idealLevelStep
  rw [h.restrict_domain h0]
  simp

theorem IsIdealLevelSystem.successor {F s I X θ i : V}
    (h : IsIdealLevelSystem F s I X θ) (hi : succ i ∈ θ) :
    F ‘ (succ i) = idealSplitLevel s X (F ‘ i) := by
  have his : IsOrdinal (succ i) := h.1.of_mem hi
  have hio : IsOrdinal i := his.of_mem (mem_succ_self i)
  have hn : succ i ≠ (0 : V) := fun he ↦ not_mem_empty (he ▸ mem_succ_self i)
  have hex : ∃ β, succ i = succ β := ⟨i, rfl⟩
  have hu : ⋃ˢ (succ i) = i := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, hxj⟩ := mem_sUnion_iff.mp hx
      rcases mem_succ_iff.mp hj with rfl | hj
      · exact hxj
      · exact hio.transitive _ hj _ hxj
    · intro hx; exact mem_sUnion_iff.mpr ⟨i, mem_succ_self i, hx⟩
  rw [h.2.2 _ hi]
  unfold idealLevelStep
  rw [h.restrict_domain hi]
  simp only [hn, hex, ↓reduceIte, hu]
  rw [restrict_value_eq_on_domain h.2.1
    (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hi)) (mem_succ_self i)]

theorem IsIdealLevelSystem.limit {F s I X θ i : V}
    (h : IsIdealLevelSystem F s I X θ) (hi : i ∈ θ) (hl : IsLimitOrdinal i) :
    F ‘ i = idealLimitPieces X (F ↾ i) i \ I := by
  have h0 : i ≠ (0 : V) := by rw [zero_def]; exact hl.2.1
  have hns := not_exists_succ_of_isLimitOrdinal hl
  rw [h.2.2 i hi]
  unfold idealLevelStep
  rw [h.restrict_domain hi]
  simp only [h0, hns, ↓reduceIte]

/-! ### Level invariants and path termination -/

theorem IsIdealLevelSystem.level {F s I X θ : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) : ∀ i ∈ θ, IsPositiveDisjointFamily I X (F ‘ i) := by
  have hall : ∀ α : Ordinal V, α.val ∈ θ → IsPositiveDisjointFamily I X (F ‘ α.val) := by
    apply transfinite_induction
      (P := fun α ↦ α ∈ θ → IsPositiveDisjointFamily I X (F ‘ α)) (by zdef)
    intro α ih hi
    by_cases hz : α.val = 0
    · rw [hz, h.zero (hz ▸ hi)]
      refine ⟨?_, ?_, ?_⟩
      · intro A hA; exact (mem_singleton_iff.mp hA).symm ▸ mem_power_iff.mpr (subset_refl X)
      · intro A hA; exact (mem_singleton_iff.mp hA).symm ▸ hI.space_not_mem
      · intro A hA B hB hne
        exact (hne ((mem_singleton_iff.mp hA).trans (mem_singleton_iff.mp hB).symm)).elim
    · by_cases hsucc : ∃ β, α.val = succ β
      · obtain ⟨β, he⟩ := hsucc
        have hbα : β ∈ α.val := he.symm ▸ mem_succ_self β
        have hbθ := h.1.transitive _ hi _ hbα
        have hb := ih ⟨β, α.ordinal.of_mem hbα⟩ (Ordinal.lt_def.mpr hbα) hbθ
        rw [he, h.successor (he ▸ hi)]
        exact hs.splitLevel_positiveDisjoint hb
      · rw [h.limit hi (isLimitOrdinal_of_not_succ α.ordinal hz hsucc)]
        apply idealLimitPieces_positiveDisjoint
        intro β hb
        rw [restrict_value_eq_on_domain h.2.1
          (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hi)) hb]
        exact ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb) (h.1.transitive _ hi _ hb)
  exact fun i hi ↦ hall ⟨i, h.1.of_mem hi⟩ hi

theorem IsIdealLevelSystem.level_countable {F s I X θ i : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X) (hi : i ∈ θ) :
    (F ‘ i) ≤# (ω : V) := by
  have hh := h.level hs hI i hi
  exact hcc _ hh.1 hh.2.1 hh.2.2

/-- Every later positive cell is contained in a cell at each earlier level. -/
theorem IsIdealLevelSystem.refines {F s I X θ : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) :
    ∀ i ∈ θ, ∀ j ∈ i, ∀ A ∈ F ‘ i, ∃ B ∈ F ‘ j, A ⊆ B := by
  have hall : ∀ α : Ordinal V, α.val ∈ θ →
      ∀ j ∈ α.val, ∀ A ∈ F ‘ α.val, ∃ B ∈ F ‘ j, A ⊆ B := by
    apply transfinite_induction (P := fun α ↦ α ∈ θ →
      ∀ j ∈ α, ∀ A ∈ F ‘ α, ∃ B ∈ F ‘ j, A ⊆ B) (by zdef)
    intro α ih hi j hj A hA
    by_cases hz : α.val = 0
    · exact (not_mem_empty (hz ▸ hj)).elim
    · by_cases hsucc : ∃ β, α.val = succ β
      · obtain ⟨β, he⟩ := hsucc
        have hbα : β ∈ α.val := he.symm ▸ mem_succ_self β
        have hbθ := h.1.transitive _ hi _ hbα
        rw [he, h.successor (he ▸ hi)] at hA
        obtain ⟨_, D, hD, had⟩ := mem_idealSplitLevel.mp hA
        have hAD : A ⊆ D := by
          rcases had with rfl | rfl
          · exact (hs.child_spec (h.level hs hI β hbθ) hD).1
          · exact fun _ hx ↦ (mem_sdiff_iff.mp hx).1
        rcases mem_succ_iff.mp (he ▸ hj) with rfl | hjβ
        · exact ⟨D, hD, hAD⟩
        · obtain ⟨B, hB, hDB⟩ := ih ⟨β, α.ordinal.of_mem hbα⟩
            (Ordinal.lt_def.mpr hbα) hbθ j hjβ D hD
          exact ⟨B, hB, subset_trans hAD hDB⟩
      · rw [h.limit hi (isLimitOrdinal_of_not_succ α.ordinal hz hsucc)] at hA
        obtain ⟨_, b, hb, hbl, heq⟩ := mem_idealLimitPieces.mp (mem_sdiff_iff.mp hA).1
        have hBj := hbl j hj
        rw [restrict_value_eq_on_domain h.2.1
          (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hi)) hj] at hBj
        exact ⟨b ‘ j, hBj, fun _ hx ↦
          (mem_intersectionWithin.mp (heq ▸ hx)).2 _ (value_mem_range hb hj)⟩
  exact fun i hi ↦ hall ⟨i, h.1.of_mem hi⟩ hi

theorem IsPositiveDisjointFamily.eq_of_common_point {I X L A B x : V}
    (h : IsPositiveDisjointFamily I X L) (hA : A ∈ L) (hB : B ∈ L)
    (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra hn
  exact not_mem_empty ((h.2.2 A hA B hB hn) ▸ mem_inter_iff.mpr ⟨hxA, hxB⟩)

/-- A point surviving a limit-length level system forces that length to be countable. -/
theorem IsIdealLevelSystem.survival_length_countable {F s I X θ x : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hθ : IsLimitOrdinal θ) (hx : x ∈ X)
    (hsurv : ∀ i ∈ θ, ∃ A ∈ F ‘ i, x ∈ A) : θ ≤# (ω : V) := by
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp
    ((mem_union_idealLimitPieces (h.level hs hI)).mpr ⟨hx, hsurv⟩)
  obtain ⟨_, b, hb, hbl, rfl⟩ := mem_idealLimitPieces.mp hA
  have hxb (i : V) (hi : i ∈ θ) : x ∈ b ‘ i :=
    (mem_intersectionWithin.mp hxA).2 _ (value_mem_range hb hi)
  apply hcc.decreasing_length_countable hI hθ hb
  · intro i hi j hj hij
    have : IsOrdinal i := hθ.1.of_mem hi
    have : IsOrdinal j := hθ.1.of_mem hj
    rcases IsOrdinal.subset_iff.mp hij with rfl | hij
    · exact subset_refl _
    · obtain ⟨B, hB, hsub⟩ := h.refines hs hI j hj i hij _ (hbl j hj)
      have he := (h.level hs hI i hi).eq_of_common_point hB (hbl i hi)
        (hsub x (hxb j hj)) (hxb i hi)
      exact he ▸ hsub
  · intro i hi
    have hsi := hθ.succ_mem hi
    have hchild := hbl (succ i) hsi
    rw [h.successor hsi] at hchild
    obtain ⟨_, D, hD, hc⟩ := mem_idealSplitLevel.mp hchild
    have hd := hs.child_spec (h.level hs hI i hi) hD
    have hxD : x ∈ D := by
      rcases hc with he | he
      · exact hd.1 x (he ▸ hxb (succ i) hsi)
      · exact (mem_sdiff_iff.mp (he ▸ hxb (succ i) hsi)).1
    have heD := (h.level hs hI i hi).eq_of_common_point hD (hbl i hi) hxD (hxb i hi)
    rw [← heD]
    rcases hc with he | he
    · rw [he]; exact hd.2.2
    · rw [he]
      have heq : D \ (D \ s ‘ D) = s ‘ D := by
        ext y
        simp only [mem_sdiff_iff]
        constructor
        · intro hy
          by_contra hn
          exact hy.2 ⟨hy.1, hn⟩
        · intro hy
          exact ⟨hd.1 y hy, fun hn ↦ hn.2 hy⟩
      rw [heq]
      exact hd.2.1

theorem IsIdealLevelSystem.exists_missing_level {F s I X θ x : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hθ : IsLimitOrdinal θ) (hu : ¬ θ ≤# (ω : V)) (hx : x ∈ X) :
    ∃ i ∈ θ, ¬ ∃ A ∈ F ‘ i, x ∈ A := by
  by_contra hn
  push Not at hn
  exact hu (h.survival_length_countable hs hI hcc hθ hx hn)

/-! ### Terminal null cells, partition, and countable path codes -/

/-- Every point first leaves the positive levels at a null limit intersection. -/
theorem IsIdealLevelSystem.exists_terminal_cell {F s I X θ x : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hθ : IsLimitOrdinal θ) (hu : ¬ θ ≤# (ω : V)) (hx : x ∈ X) :
    ∃ i ∈ θ, IsLimitOrdinal i ∧
      (∀ j ∈ i, ∃ B ∈ F ‘ j, x ∈ B) ∧
      ∃ A ∈ idealLimitPieces X (F ↾ i) i, A ∈ I ∧ x ∈ A := by
  obtain ⟨k, hk, hmiss⟩ := h.exists_missing_level hs hI hcc hθ hu hx
  let M := sep θ (fun i ↦ ¬ ∃ A ∈ F ‘ i, x ∈ A) (by zdef)
  have : IsNonempty M := ⟨k, mem_sep_iff.mpr ⟨hk, hmiss⟩⟩
  have hiM : ⋂ˢ M ∈ M := IsOrdinal.sInter_mem fun _ hm ↦ h.1.of_mem (mem_sep_iff.mp hm).1
  set i := ⋂ˢ M
  obtain ⟨hi, hmi⟩ := mem_sep_iff.mp hiM
  have hio : IsOrdinal i := h.1.of_mem hi
  have hprev : ∀ j ∈ i, ∃ B ∈ F ‘ j, x ∈ B := fun j hj ↦ by
    by_contra hn
    exact mem_irrefl j ((mem_sInter_iff.mp hj).2 j (mem_sep_iff.mpr ⟨h.1.transitive _ hi _ hj, hn⟩))
  have hn : i ≠ 0 := by
    intro he
    apply hmi
    rw [he, h.zero (he ▸ hi)]
    exact ⟨X, mem_singleton_iff.mpr rfl, hx⟩
  have hns : ¬ ∃ j, i = succ j := by
    rintro ⟨j, he⟩
    have hj : j ∈ θ := h.1.transitive _ hi _ (he.symm ▸ mem_succ_self j)
    obtain ⟨B, hB, hxB⟩ := hprev j (he.symm ▸ mem_succ_self j)
    have hxU : x ∈ ⋃ˢ (F ‘ i) := by
      rw [he, h.successor (he ▸ hi), hs.splitLevel_union (h.level hs hI j hj)]
      exact mem_sUnion_iff.mpr ⟨B, hB, hxB⟩
    exact hmi (mem_sUnion_iff.mp hxU)
  have hl : IsLimitOrdinal i := isLimitOrdinal_of_not_succ hio hn hns
  have hv (j : V) (hj : j ∈ i) : (F ↾ i) ‘ j = F ‘ j :=
    restrict_value_eq_on_domain h.2.1
      (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hi)) hj
  have hlevels : ∀ j ∈ i, IsPositiveDisjointFamily I X ((F ↾ i) ‘ j) := fun j hj ↦ by
    rw [hv j hj]
    exact h.level hs hI j (h.1.transitive _ hi _ hj)
  have hsurv : ∀ j ∈ i, ∃ B ∈ (F ↾ i) ‘ j, x ∈ B := fun j hj ↦ by
    rw [hv j hj]
    exact hprev j hj
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp
    ((mem_union_idealLimitPieces hlevels).mpr ⟨hx, hsurv⟩)
  refine ⟨i, hi, hl, hprev, A, hA, ?_, hxA⟩
  by_contra hAI
  apply hmi
  refine ⟨A, ?_, hxA⟩
  rw [h.limit hi hl]
  exact mem_sdiff_iff.mpr ⟨hA, hAI⟩

noncomputable def idealTerminalFamily (F I X θ : V) : V :=
  sep (℘ X) (fun A ↦ A ≠ ∅ ∧ A ∈ I ∧
    ∃ i ∈ θ, IsLimitOrdinal i ∧ A ∈ idealLimitPieces X (F ↾ i) i) (by zdef)

@[simp] theorem mem_idealTerminalFamily {F I X θ A : V} :
    A ∈ idealTerminalFamily F I X θ ↔ A ⊆ X ∧ A ≠ ∅ ∧ A ∈ I ∧
      ∃ i ∈ θ, IsLimitOrdinal i ∧ A ∈ idealLimitPieces X (F ↾ i) i := by
  simp only [idealTerminalFamily, mem_sep_iff, mem_power_iff]

instance idealTerminalFamily.definable : ℒₛₑₜ-function₄[V] idealTerminalFamily := by
  have hd : ℒₛₑₜ-relation₅[V] (fun H F I X θ ↦ ∀ A, A ∈ H ↔
      A ⊆ X ∧ A ≠ ∅ ∧ A ∈ I ∧
        ∃ i ∈ θ, IsLimitOrdinal i ∧ A ∈ idealLimitPieces X (F ↾ i) i) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = idealTerminalFamily (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_idealTerminalFamily]

theorem IsIdealLevelSystem.restricted_levels {F s I X θ i : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hi : i ∈ θ) :
    ∀ j ∈ i, IsPositiveDisjointFamily I X ((F ↾ i) ‘ j) := by
  intro j hj
  rw [restrict_value_eq_on_domain h.2.1
    (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hi)) hj]
  exact h.level hs hI j (h.1.transitive _ hi _ hj)

/-- A null limit cell cannot meet any positive cell at its terminal level. -/
theorem IsIdealLevelSystem.terminal_avoids_level {F s I X θ i A B : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hi : i ∈ θ) (hl : IsLimitOrdinal i)
    (hA : A ∈ idealLimitPieces X (F ↾ i) i) (hAI : A ∈ I)
    (hB : B ∈ F ‘ i) : A ∩ B = ∅ := by
  have hp := (h.level hs hI i hi).2.1 B hB
  rw [h.limit hi hl] at hB
  exact idealLimitPieces_disjoint (h.restricted_levels hs hI hi)
    A hA B (mem_sdiff_iff.mp hB).1 fun he ↦ hp (he ▸ hAI)

theorem IsIdealLevelSystem.terminal_disjoint {F s I X θ : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) :
    ∀ A ∈ idealTerminalFamily F I X θ, ∀ B ∈ idealTerminalFamily F I X θ,
      A ≠ B → A ∩ B = ∅ := by
  intro A hA B hB hne
  obtain ⟨_, _, hAI, i, hi, hli, hAi⟩ := mem_idealTerminalFamily.mp hA
  obtain ⟨_, _, hBI, j, hj, hlj, hBj⟩ := mem_idealTerminalFamily.mp hB
  have hsep (C D k l : V) (hk : k ∈ θ) (hl : l ∈ θ)
      (hlk : IsLimitOrdinal k) (hC : C ∈ idealLimitPieces X (F ↾ k) k)
      (hCI : C ∈ I) (hD : D ∈ idealLimitPieces X (F ↾ l) l) (hkl : k ∈ l) :
      ∀ x, x ∈ C → x ∈ D → False := by
    intro x hxC hxD
    obtain ⟨_, b, hb, hbl, he⟩ := mem_idealLimitPieces.mp hD
    have hxcell := (mem_intersectionWithin.mp (he ▸ hxD)).2 _ (value_mem_range hb hkl)
    have hcell := hbl k hkl
    rw [restrict_value_eq_on_domain h.2.1
      (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hl)) hkl] at hcell
    exact not_mem_empty ((h.terminal_avoids_level hs hI hk hlk hC hCI hcell) ▸
      mem_inter_iff.mpr ⟨hxC, hxcell⟩)
  have : IsOrdinal i := h.1.of_mem hi
  have : IsOrdinal j := h.1.of_mem hj
  rcases IsOrdinal.mem_trichotomy i j with hij | he | hji
  · ext x
    simp only [not_mem_empty, iff_false]
    intro hx
    exact hsep A B i j hi hj hli hAi hAI hBj hij x
      (mem_inter_iff.mp hx).1 (mem_inter_iff.mp hx).2
  · subst j
    exact idealLimitPieces_disjoint (h.restricted_levels hs hI hi) A hAi B hBj hne
  · ext x
    simp only [not_mem_empty, iff_false]
    intro hx
    exact hsep B A j i hj hi hlj hBj hBI hAi hji x
      (mem_inter_iff.mp hx).2 (mem_inter_iff.mp hx).1

theorem IsIdealLevelSystem.terminal_union {F s I X θ : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hθ : IsLimitOrdinal θ) (hu : ¬ θ ≤# (ω : V)) :
    ⋃ˢ (idealTerminalFamily F I X θ) = X := by
  ext x
  constructor
  · intro hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (mem_idealTerminalFamily.mp hA).1 x hxA
  · intro hx
    obtain ⟨i, hi, hl, _, A, hA, hAI, hxA⟩ :=
      h.exists_terminal_cell hs hI hcc hθ hu hx
    exact mem_sUnion_iff.mpr ⟨A, mem_idealTerminalFamily.mpr
      ⟨(mem_idealLimitPieces.mp hA).1, fun he ↦ not_mem_empty (he ▸ hxA),
        hAI, i, hi, hl, hA⟩, hxA⟩

/-- The positive cells containing a terminal cell form its canonical path code. -/
noncomputable def idealTerminalCode (F A : V) : V :=
  sep (⋃ˢ (range F)) (fun B ↦ A ⊆ B) (by zdef)

@[simp] theorem mem_idealTerminalCode {F A B : V} :
    B ∈ idealTerminalCode F A ↔ B ∈ ⋃ˢ (range F) ∧ A ⊆ B := by
  simp only [idealTerminalCode, mem_sep_iff]

instance idealTerminalCode.definable : ℒₛₑₜ-function₂[V] idealTerminalCode := by
  have hd : ℒₛₑₜ-relation₃[V] (fun C F A ↦ ∀ B, B ∈ C ↔ B ∈ ⋃ˢ (range F) ∧ A ⊆ B) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = idealTerminalCode (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_idealTerminalCode]

/-- The path code determines the terminal cell by intersection. -/
theorem IsIdealLevelSystem.terminalCode_intersection {F s I X θ A : V}
    (h : IsIdealLevelSystem F s I X θ) (hA : A ∈ idealTerminalFamily F I X θ) :
    intersectionWithin X (idealTerminalCode F A) = A := by
  obtain ⟨hAX, _, _, i, hi, _, hAi⟩ := mem_idealTerminalFamily.mp hA
  obtain ⟨_, b, hb, hbl, he⟩ := mem_idealLimitPieces.mp hAi
  have hval (j : V) (hj : j ∈ i) : b ‘ j ∈ F ‘ j := by
    have hh := hbl j hj
    rw [restrict_value_eq_on_domain h.2.1
      (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hi)) hj] at hh
    exact hh
  have hcode : range b ⊆ idealTerminalCode F A := by
    intro B hB
    obtain ⟨j, hjB⟩ := mem_range_iff.mp hB
    have hj := (mem_of_mem_functions hb hjB).1
    have hv := value_eq_of_kpair_mem hb hjB
    refine mem_idealTerminalCode.mpr ⟨mem_sUnion_iff.mpr ⟨F ‘ j,
      value_mem_range h.2.1 (h.1.transitive _ hi _ hj), hv ▸ hval j hj⟩, fun x hx ↦
        (mem_intersectionWithin.mp (he ▸ hx)).2 B hB⟩
  ext x
  constructor
  · intro hx
    rw [he]
    obtain ⟨hxX, hall⟩ := mem_intersectionWithin.mp hx
    exact mem_intersectionWithin.mpr ⟨hxX, fun B hB ↦ hall B (hcode B hB)⟩
  · intro hx
    exact mem_intersectionWithin.mpr ⟨hAX x hx,
      fun B hB ↦ (mem_idealTerminalCode.mp hB).2 x hx⟩

theorem IsIdealLevelSystem.terminalCode_injective {F s I X θ A B : V}
    (h : IsIdealLevelSystem F s I X θ)
    (hA : A ∈ idealTerminalFamily F I X θ) (hB : B ∈ idealTerminalFamily F I X θ)
    (he : idealTerminalCode F A = idealTerminalCode F B) : A = B := by
  rw [← h.terminalCode_intersection hA, ← h.terminalCode_intersection hB, he]

/-- Every code is exactly the range of any branch witnessing its terminal cell. -/
theorem IsIdealLevelSystem.terminalCode_eq_range {F s I X θ A i b : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hi : i ∈ θ) (hli : IsLimitOrdinal i)
    (hAI : A ∈ I) (hne : A ≠ ∅) (hb : b ∈ (℘ X) ^ i)
    (hbl : ∀ j ∈ i, b ‘ j ∈ (F ↾ i) ‘ j)
    (he : A = intersectionWithin X (range b)) :
    idealTerminalCode F A = range b := by
  have hAX : A ⊆ X := fun _ hx ↦ (mem_intersectionWithin.mp (he ▸ hx)).1
  have hAi : A ∈ idealLimitPieces X (F ↾ i) i :=
    mem_idealLimitPieces.mpr ⟨hAX, b, hb, hbl, he⟩
  obtain ⟨x, hx⟩ := ne_empty_iff_isNonempty.mp hne
  have hval (j : V) (hj : j ∈ i) : b ‘ j ∈ F ‘ j := by
    have hh := hbl j hj
    rw [restrict_value_eq_on_domain h.2.1
      (restrict_mem_function_of_subset h.2.1 (h.1.transitive _ hi)) hj] at hh
    exact hh
  ext B
  constructor
  · intro hB
    obtain ⟨hBF, hAB⟩ := mem_idealTerminalCode.mp hB
    obtain ⟨L, hL, hBL⟩ := mem_sUnion_iff.mp hBF
    obtain ⟨j, hjL⟩ := mem_range_iff.mp hL
    have hj := (mem_of_mem_functions h.2.1 hjL).1
    have hBj : B ∈ F ‘ j := (value_eq_of_kpair_mem h.2.1 hjL).symm ▸ hBL
    have hxB := hAB x hx
    have : IsOrdinal i := h.1.of_mem hi
    have : IsOrdinal j := h.1.of_mem hj
    rcases IsOrdinal.mem_trichotomy j i with hji | hji | hij
    · have hxb := (mem_intersectionWithin.mp (he ▸ hx)).2 _ (value_mem_range hb hji)
      have heB := (h.level hs hI j hj).eq_of_common_point hBj (hval j hji) hxB hxb
      exact heB.symm ▸ value_mem_range hb hji
    · subst j
      exact (not_mem_empty ((h.terminal_avoids_level hs hI hi hli hAi hAI hBj) ▸
        mem_inter_iff.mpr ⟨hx, hxB⟩)).elim
    · obtain ⟨C, hC, hBC⟩ := h.refines hs hI j hj i hij B hBj
      exact (not_mem_empty ((h.terminal_avoids_level hs hI hi hli hAi hAI hC) ▸
        mem_inter_iff.mpr ⟨hx, hBC x hxB⟩)).elim
  · intro hB
    obtain ⟨j, hjB⟩ := mem_range_iff.mp hB
    have hj := (mem_of_mem_functions hb hjB).1
    have hv := value_eq_of_kpair_mem hb hjB
    exact mem_idealTerminalCode.mpr ⟨mem_sUnion_iff.mpr ⟨F ‘ j,
      value_mem_range h.2.1 (h.1.transitive _ hi _ hj), hv ▸ hval j hj⟩,
      fun _ hy ↦ (mem_intersectionWithin.mp (he ▸ hy)).2 B hB⟩

/-- A disjoint covering has an internal cell map without making choices. -/
theorem exists_partition_cell_map {H X : V} (hsub : H ⊆ ℘ X)
    (hcover : ⋃ˢ H = X)
    (hdis : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → A ∩ B = ∅) :
    ∃ f ∈ H ^ X, ∀ A ∈ H, filterPreimage f X {A} = A := by
  let f : V := sep (X ×ˢ H) (fun p ↦ kpair.π₁ p ∈ kpair.π₂ p) (by zdef)
  have hpair (x A : V) : ⟨x, A⟩ₖ ∈ f ↔ x ∈ X ∧ A ∈ H ∧ x ∈ A := by
    simp only [f, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    tauto
  have hf : f ∈ H ^ X := by
    apply mem_function.intro
    · intro p hp; exact (mem_sep_iff.mp hp).1
    · intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp (hcover.symm ▸ hx)
      refine ⟨A, (hpair x A).mpr ⟨hx, hA, hxA⟩, fun B hB ↦ ?_⟩
      obtain ⟨_, hBH, hxB⟩ := (hpair x B).mp hB
      by_contra hn
      exact not_mem_empty ((hdis B hBH A hA hn) ▸ mem_inter_iff.mpr ⟨hxB, hxA⟩)
  refine ⟨f, hf, fun A hA ↦ ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxX, he⟩ := mem_filterPreimage.mp hx
    have heq : f ‘ x = A := mem_singleton_iff.mp he
    obtain ⟨B, _, hxB⟩ := exists_of_mem_function hf x hxX
    have hBA : B = A := (value_eq_of_kpair_mem hf hxB).symm.trans heq
    exact hBA ▸ ((hpair x B).mp hxB).2.2
  · intro hx
    have hxX := mem_power_iff.mp (hsub A hA) x hx
    have he := value_eq_of_kpair_mem hf ((hpair x A).mpr ⟨hxX, hA, hx⟩)
    exact mem_filterPreimage.mpr ⟨hxX, mem_singleton_iff.mpr he⟩

/-- The terminal cells are exactly the fibers of a null-fiber map. -/
theorem IsIdealLevelSystem.exists_terminal_map {F s I X θ : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hθ : IsLimitOrdinal θ) (hu : ¬ θ ≤# (ω : V)) :
    ∃ f ∈ (idealTerminalFamily F I X θ) ^ X,
      ∀ A ∈ idealTerminalFamily F I X θ,
        filterPreimage f X {A} = A ∧ filterPreimage f X {A} ∈ I := by
  obtain ⟨f, hf, hfib⟩ := exists_partition_cell_map
    (fun A hA ↦ mem_power_iff.mpr (mem_idealTerminalFamily.mp hA).1)
    (h.terminal_union hs hI hcc hθ hu) (h.terminal_disjoint hs hI)
  exact ⟨f, hf, fun A hA ↦ ⟨hfib A hA, (hfib A hA).symm ▸ (mem_idealTerminalFamily.mp hA).2.2.1⟩⟩

/-! ### Countable subsets and continuum coding of terminal cells -/

noncomputable def countableSubsets (N : V) : V :=
  sep (℘ N) (fun C ↦ C ≤# (ω : V)) (by zdef)

@[simp] theorem mem_countableSubsets {N C : V} :
    C ∈ countableSubsets N ↔ C ⊆ N ∧ C ≤# (ω : V) := by
  simp only [countableSubsets, mem_sep_iff, mem_power_iff]

instance countableSubsets.definable : ℒₛₑₜ-function₁[V] countableSubsets := by
  have hd : ℒₛₑₜ-relation[V] (fun H N ↦ ∀ C, C ∈ H ↔ C ⊆ N ∧ C ≤# (ω : V)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = countableSubsets (v 1) ↔ _
  simp only [mem_ext_iff, mem_countableSubsets]

theorem IsIdealLevelSystem.terminalCode_countable {F s I X θ A : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hsmall : ∀ i ∈ θ, i ≤# (ω : V))
    (hA : A ∈ idealTerminalFamily F I X θ) : idealTerminalCode F A ≤# (ω : V) := by
  obtain ⟨_, hne, hAI, i, hi, hli, hAi⟩ := mem_idealTerminalFamily.mp hA
  obtain ⟨_, b, hb, hbl, he⟩ := mem_idealLimitPieces.mp hAi
  rw [h.terminalCode_eq_range hs hI hi hli hAI hne hb hbl he]
  exact range_cardLE_omega_of_mem_function_of_cardLE_omega hb (hsmall i hi)

/-- Terminal cells inject into countable subsets of the positive-node set. -/
theorem IsIdealLevelSystem.terminalFamily_cardLE_countableSubsets {F s I X θ : V}
    (h : IsIdealLevelSystem F s I X θ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hsmall : ∀ i ∈ θ, i ≤# (ω : V)) :
    idealTerminalFamily F I X θ ≤# countableSubsets (⋃ˢ (range F)) := by
  have heDef : ℒₛₑₜ-function₁[V] (idealTerminalCode F) := by zdef
  have heMap : ∀ A ∈ idealTerminalFamily F I X θ,
      idealTerminalCode F A ∈ countableSubsets (⋃ˢ (range F)) := fun A hA ↦
    mem_countableSubsets.mpr ⟨fun _ hB ↦ (mem_idealTerminalCode.mp hB).1,
      h.terminalCode_countable hs hI hsmall hA⟩
  let e := graphOfDefinable (idealTerminalFamily F I X θ)
    (countableSubsets (⋃ˢ (range F))) (idealTerminalCode F) heDef
  have he : e ∈ (countableSubsets (⋃ˢ (range F))) ^ (idealTerminalFamily F I X θ) :=
    graphOfDefinable_mem_function heDef heMap
  refine ⟨e, he, fun A B C hAC hBC ↦ ?_⟩
  have hA := (mem_of_mem_functions he hAC).1
  have hB := (mem_of_mem_functions he hBC).1
  have hEA : C = idealTerminalCode F A :=
    (value_eq_of_kpair_mem he hAC).symm.trans (value_graphOfDefinable heDef heMap hA)
  have hEB : C = idealTerminalCode F B :=
    (value_eq_of_kpair_mem he hBC).symm.trans (value_graphOfDefinable heDef heMap hB)
  exact h.terminalCode_injective hA hB (hEA.symm.trans hEB)

theorem CardLE.countableSubsets_mono {X Y : V} (hXY : X ≤# Y) :
    countableSubsets X ≤# countableSubsets Y := by
  obtain ⟨e, he, hinj⟩ := hXY
  have hfDef : ℒₛₑₜ-function₁[V] (fun A ↦ e “ A) := by zdef
  have hfMap : ∀ A ∈ countableSubsets X, (e “ A) ∈ countableSubsets Y := fun A hA ↦ by
    obtain ⟨hAX, hc⟩ := mem_countableSubsets.mp hA
    have hran : range (e ↾ A) = e “ A := by
      ext y
      simp only [mem_range_iff, mem_image_iff, kpair_mem_restrict_iff]
      exact ⟨fun ⟨x, hxy, hx⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hxy, hx⟩⟩
    exact mem_countableSubsets.mpr ⟨image_subset_of_mem_function he,
      hran ▸ range_cardLE_omega_of_mem_function_of_cardLE_omega
        (restrict_mem_function_of_subset he hAX) hc⟩
  let f := graphOfDefinable (countableSubsets X) (countableSubsets Y) (fun A ↦ e “ A) hfDef
  have hf : f ∈ (countableSubsets Y) ^ (countableSubsets X) :=
    graphOfDefinable_mem_function hfDef hfMap
  refine ⟨f, hf, fun A B C hAC hBC ↦ ?_⟩
  have hA := (mem_of_mem_functions hf hAC).1
  have hB := (mem_of_mem_functions hf hBC).1
  have hEA : C = e “ A :=
    (value_eq_of_kpair_mem hf hAC).symm.trans (value_graphOfDefinable hfDef hfMap hA)
  have hEB : C = e “ B :=
    (value_eq_of_kpair_mem hf hBC).symm.trans (value_graphOfDefinable hfDef hfMap hB)
  have heq : (e “ A) = (e “ B) := hEA.symm.trans hEB
  have hsub : ∀ S T : V, S ⊆ X → (e “ S) = (e “ T) → S ⊆ T := by
    intro S T hSX hST x hx
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function he x (hSX x hx)
    have hy : y ∈ e “ T := hST ▸ mem_image_iff.mpr ⟨x, hx, hxy⟩
    obtain ⟨z, hz, hzy⟩ := mem_image_iff.mp hy
    exact (hinj x z y hxy hzy).symm ▸ hz
  exact subset_antisymm (hsub A B (mem_countableSubsets.mp hA).1 heq)
    (hsub B A (mem_countableSubsets.mp hB).1 heq.symm)

theorem countableSubsets_subset_smallSubsets (X : V) :
    countableSubsets X ⊆ subsetsBelowCardinality X (hartogs (ω : V)) := by
  intro A hA
  obtain ⟨hAX, hc⟩ := mem_countableSubsets.mp hA
  apply (mem_subsetsBelowCardinality_iff_of_isCardinal (hartogs_isCardinal (ω : V))).mpr
  have hωH : (ω : V) ∈ hartogs (ω : V) := self_mem_hartogs_of_isOrdinal isCardinal_ω.1
  refine ⟨hAX, hc.trans (cardLE_of_subset ((hartogs_isOrdinal (ω : V)).transitive _ hωH)), ?_⟩
  intro hn
  exact hartogs_not_cardLE (ω : V) (hn.trans hc)

/-- At bases of size at least `ω₁`, countable subsets are bounded by `X ^ ω`. -/
theorem HasChoice.countableSubsets_cardLE_power (hAC : HasChoice V) {X : V}
    (hInf : ¬ IsFinite X) (hX : IsNonempty X) (hH : hartogs (ω : V) ≤# X) :
    countableSubsets X ≤# X ^ (ω : V) := by
  have hωH : (ω : V) ∈ hartogs (ω : V) := self_mem_hartogs_of_isOrdinal isCardinal_ω.1
  have hOne : (1 : V) ∈ hartogs (ω : V) :=
    (hartogs_isOrdinal (ω : V)).transitive _ hωH _ one_mem_ω
  have hb := hAC.subsetsBelow_cardLE_cardinalPowerBelow hInf hOne hH
  rw [hAC.cardinalPowerBelow_hartogs hX isCardinal_ω] at hb
  exact (cardLE_of_subset (countableSubsets_subset_smallSubsets X)).trans
    (hb.trans (hAC.card_spec _).2.le)

theorem IsIdealLevelSystem.nodes_cardLE {F s I X κ : V}
    (h : IsIdealLevelSystem F s I X κ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hAC : HasChoice V) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    ⋃ˢ (range F) ≤# κ := by
  apply hAC.sUnion_cardLE_of_bound hκ hω (hAC.range_cardLE h.2.1)
  intro L hL
  obtain ⟨i, hiL⟩ := mem_range_iff.mp hL
  have hi := (mem_of_mem_functions h.2.1 hiL).1
  have hv := value_eq_of_kpair_mem h.2.1 hiL
  exact hv ▸ ((h.level_countable hs hI hcc hi).trans (cardLE_of_subset hω))

theorem IsIdealLevelSystem.terminalFamily_cardLE_countableSubsets_cardinal {F s I X κ : V}
    (h : IsIdealLevelSystem F s I X κ) (hs : IsIdealSplitSelector s I X)
    (hI : IsIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hAC : HasChoice V) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hsmall : ∀ i ∈ κ, i ≤# (ω : V)) :
    idealTerminalFamily F I X κ ≤# countableSubsets κ :=
  (h.terminalFamily_cardLE_countableSubsets hs hI hsmall).trans
    (h.nodes_cardLE hs hI hcc hAC hκ hω).countableSubsets_mono

theorem HasChoice.omegaOne_cardLE_continuum (hAC : HasChoice V) :
    hartogs (ω : V) ≤# (2 : V) ^ (ω : V) := by
  have hc := hAC.card_spec (℘ (ω : V))
  have hn : ¬ card (℘ (ω : V)) ≤# (ω : V) := fun hh ↦
    (cardLT_power (ω : V)).2 (hc.2.ge.trans hh)
  exact (cardLE_of_subset (hartogs_least (ω : V) _ hc.1.1 hn)).trans
    (hc.2.le.trans (two_pow_cardEQ_power (ω : V)).ge)

theorem HasChoice.countableSubsets_omegaOne_cardLE_continuum (hAC : HasChoice V) :
    countableSubsets (hartogs (ω : V)) ≤# (2 : V) ^ (ω : V) := by
  have hw : (ω : V) ∈ hartogs (ω : V) := self_mem_hartogs_of_isOrdinal isCardinal_ω.1
  have hsub := (hartogs_isOrdinal (ω : V)).transitive _ hw
  have hinf : ¬ IsFinite (hartogs (ω : V)) :=
    fun hh ↦ hh.not_cardLE_of_omega_subset hsub (CardLE.refl _)
  have hne : IsNonempty (hartogs (ω : V)) := ⟨ω, hw⟩
  have htwo : (2 : V) ≤# hartogs (ω : V) :=
    cardLE_of_subset (subset_trans (IsOrdinal.ω.transitive _ two_mem_ω) hsub)
  exact (hAC.countableSubsets_cardLE_power hinf hne (CardLE.refl _)).trans
    (function_cardEQ_two_pow_of_cardLE isCardinal_ω (subset_refl _) htwo
      hAC.omegaOne_cardLE_continuum).le

theorem IsIdealLevelSystem.terminalFamily_cardLE_continuum {F s I X : V}
    (h : IsIdealLevelSystem F s I X (hartogs (ω : V)))
    (hs : IsIdealSplitSelector s I X) (hI : IsIdealOn I X)
    (hcc : HasCountableDisjointPositiveSets I X) (hAC : HasChoice V) :
    idealTerminalFamily F I X (hartogs (ω : V)) ≤# (2 : V) ^ (ω : V) := by
  have hw : (ω : V) ∈ hartogs (ω : V) := self_mem_hartogs_of_isOrdinal isCardinal_ω.1
  exact (h.terminalFamily_cardLE_countableSubsets_cardinal hs hI hcc hAC
    (hartogs_isCardinal _) ((hartogs_isOrdinal (ω : V)).transitive _ hw)
    (fun _ hi ↦ cardLE_of_mem_hartogs hi)).trans hAC.countableSubsets_omegaOne_cardLE_continuum

/-- Atomless ccc ideals admit a continuum-valued map with every fiber null. -/
theorem IsAtomlessIdealOn.exists_continuum_null_fiber_map {I X : V}
    (ha : IsAtomlessIdealOn I X) (hcc : HasCountableDisjointPositiveSets I X)
    (hAC : HasChoice V) :
    ∃ g ∈ ((2 : V) ^ (ω : V)) ^ X,
      ∀ y ∈ (2 : V) ^ (ω : V), filterPreimage g X {y} ∈ I := by
  obtain ⟨s, hs⟩ := ha.exists_splitSelector hAC
  obtain ⟨F, hF⟩ := exists_idealLevelSystem s I X (hartogs_isOrdinal (ω : V))
  have hw : (ω : V) ∈ hartogs (ω : V) := self_mem_hartogs_of_isOrdinal isCardinal_ω.1
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset (hartogs_isCardinal (ω : V))
    ((hartogs_isOrdinal (ω : V)).transitive _ hw)
  obtain ⟨f, hf, hfib⟩ := hF.exists_terminal_map hs ha.1 hcc hl (hartogs_not_cardLE (ω : V))
  obtain ⟨e, he, hinj⟩ := hF.terminalFamily_cardLE_continuum hs ha.1 hcc hAC
  have hgDef : ℒₛₑₜ-function₁[V] (fun x ↦ e ‘ (f ‘ x)) := by zdef
  have hgMap : ∀ x ∈ X, e ‘ (f ‘ x) ∈ (2 : V) ^ (ω : V) := fun x hx ↦
    range_subset_of_mem_function he _ (value_mem_range he
      (range_subset_of_mem_function hf _ (value_mem_range hf hx)))
  let g := graphOfDefinable X ((2 : V) ^ (ω : V)) (fun x ↦ e ‘ (f ‘ x)) hgDef
  have hg : g ∈ ((2 : V) ^ (ω : V)) ^ X := graphOfDefinable_mem_function hgDef hgMap
  have hv (x : V) (hx : x ∈ X) : g ‘ x = e ‘ (f ‘ x) := value_graphOfDefinable hgDef hgMap hx
  refine ⟨g, hg, fun y _ ↦ ?_⟩
  by_cases hex : ∃ x ∈ X, g ‘ x = y
  · obtain ⟨x, hx, hxy⟩ := hex
    have hcell := range_subset_of_mem_function hf _ (value_mem_range hf hx)
    apply ha.1.downward _ (hfib _ hcell).2
    intro z hz
    obtain ⟨hzX, hzy⟩ := mem_filterPreimage.mp hz
    have hev : e ‘ (f ‘ z) = e ‘ (f ‘ x) :=
      (hv z hzX).symm.trans ((mem_singleton_iff.mp hzy).trans (hxy.symm.trans (hv x hx)))
    have hzcell := range_subset_of_mem_function hf _ (value_mem_range hf hzX)
    obtain ⟨u, _, hzu⟩ := exists_of_mem_function he _ hzcell
    obtain ⟨v, _, hxv⟩ := exists_of_mem_function he _ hcell
    have huv : u = v := (value_eq_of_kpair_mem he hzu).symm.trans
      (hev.trans (value_eq_of_kpair_mem he hxv))
    have heq := hinj _ _ v (huv ▸ hzu) hxv
    exact mem_filterPreimage.mpr ⟨hzX, mem_singleton_iff.mpr heq⟩
  · have hem : filterPreimage g X {y} = ∅ := by
      ext x
      simp only [not_mem_empty, iff_false]
      intro hx
      obtain ⟨hxX, hxy⟩ := mem_filterPreimage.mp hx
      exact hex ⟨x, hxX, mem_singleton_iff.mp hxy⟩
    exact hem.symm ▸ ha.1.empty_mem

end FFL.FirstOrder.SetTheory
