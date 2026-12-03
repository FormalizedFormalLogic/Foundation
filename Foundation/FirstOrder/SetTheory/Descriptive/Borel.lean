module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Measure.Measurable
public import Foundation.FirstOrder.SetTheory.Topology.BaireCategory
public import Foundation.FirstOrder.SetTheory.Recursion

/-!
# The Borel Hierarchy, Separation, and Continuous Preimages

This file formalizes the transfinite Borel hierarchy ($\mathbf{\Sigma}^0_\alpha$
and $\mathbf{\Pi}^0_\alpha$) in internal topological spaces:

- zero-indexed transfinite hierarchy (`borelSigma`, `borelPi`) built via
  `Replacement.transfiniteRec` and proved jointly definable as a 2-ary function;
- $\mathrm{ZF}$ inclusion in `borelSets`, countable-choice exhaustion below
  $\omega_1$ (`IsTopologicalSpace.borelSigmaBelow_eq_borelSets`,
  `IsTopologicalSpace.mem_borelSets_iff_exists_sigma`), and closure of
  $\mathbf{\Sigma}^0_\alpha$ under countable unions and $\mathbf{\Pi}^0_\alpha$
  under countable intersections;
- continuous maps (`IsContinuousMap`) preserve each additive and multiplicative
  Borel level in $\mathrm{ZF}$ (`IsContinuousMap.borelSigma_preimage`) and
  Borel sets under countable choice (`IsContinuousMap.borel_preimage`);
- Borel separation (`BorelSeparated`) and its stability under countable unions
  (`borelSeparated_sUnions`);
- full nesting and finite Boolean closure of Borel levels in second-countable
  metric / Polish spaces (`IsMetricOn.open_subset_borelSigma_first`,
  `IsPolishMetricOn.borelSigma_mono`, `IsPolishMetricOn.borelSigma_inter`).

## References

- [Jec03] Thomas Jech, *Set Theory*, Chapter 11 (Borel Sets and the Borel
  Hierarchy).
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

/-! ### Complement families, countable union families, and transfinite Borel hierarchy -/

/-- Relative complements of members of a family of subsets of `X`. -/
noncomputable def complementFamily (X H : V) : V :=
  sep (℘ X) (fun A ↦ X \ A ∈ H) (by zdef)

@[simp] theorem mem_complementFamily {X H A : V} :
    A ∈ complementFamily X H ↔ A ⊆ X ∧ X \ A ∈ H := by
  simp only [complementFamily, mem_sep_iff, mem_power_iff]

instance complementFamily.definable : ℒₛₑₜ-function₂[V] complementFamily := by
  have hd : ℒₛₑₜ-relation₃[V] (fun C X H ↦ ∀ A, A ∈ C ↔ A ⊆ X ∧ X \ A ∈ H) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = complementFamily (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_complementFamily]

/-- Countable unions from `H` inside `℘ X`, including the empty union. -/
noncomputable def countableUnionFamily (X H : V) : V :=
  sep (℘ X) (fun A ↦ ∃ K, K ⊆ H ∧ K ≤# (ω : V) ∧ A = ⋃ˢ K) (by zdef)

@[simp] theorem mem_countableUnionFamily {X H A : V} :
    A ∈ countableUnionFamily X H ↔ A ⊆ X ∧
      ∃ K, K ⊆ H ∧ K ≤# (ω : V) ∧ A = ⋃ˢ K := by
  simp only [countableUnionFamily, mem_sep_iff, mem_power_iff]

instance countableUnionFamily.definable : ℒₛₑₜ-function₂[V] countableUnionFamily := by
  have hd : ℒₛₑₜ-relation₃[V] (fun C X H ↦ ∀ A,
      A ∈ C ↔ A ⊆ X ∧ ∃ K, K ⊆ H ∧ K ≤# (ω : V) ∧ A = ⋃ˢ K) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = countableUnionFamily (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_countableUnionFamily]

theorem relativeComplement_involutive {X A : V} (hA : A ⊆ X) : X \ (X \ A) = A := by
  ext x
  simp only [mem_sdiff_iff]
  constructor
  · intro h
    by_contra hn
    exact h.2 ⟨h.1, hn⟩
  · intro hx
    exact ⟨hA x hx, fun h ↦ h.2 hx⟩

/-- Zero-indexed recursion step for the Borel hierarchy: level `0` is the topology, and every
later level consists of countable unions of complements of earlier levels. -/
noncomputable def borelHierarchyStep (T r : V) : V := by
  classical
  exact if domain r = ∅ then Topology.topology T else
    countableUnionFamily (Topology.space T)
      (complementFamily (Topology.space T) (⋃ˢ range r))

instance borelHierarchyStep.definable : ℒₛₑₜ-function₂[V] borelHierarchyStep := by
  have hd : ℒₛₑₜ-relation₃[V] (fun y T r ↦
      (domain r = ∅ ∧ y = Topology.topology T) ∨
      (domain r ≠ ∅ ∧ y = countableUnionFamily (Topology.space T)
        (complementFamily (Topology.space T) (⋃ˢ range r)))) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = borelHierarchyStep (v 1) (v 2) ↔ _
  unfold borelHierarchyStep
  split_ifs <;> simp_all

theorem borelHierarchyStep_fixed_definable (T : V) :
    ℒₛₑₜ-function₁[V] (borelHierarchyStep T) := by zdef

/-- The additive Borel hierarchy `Σ⁰_α(T)` (zero-indexed). -/
noncomputable def borelSigma (T α : V) : V :=
  Replacement.transfiniteRec (borelHierarchyStep T) (borelHierarchyStep_fixed_definable T) α

instance borelSigma.definable : ℒₛₑₜ-function₂[V] borelSigma := by
  have hd : ℒₛₑₜ-relation₃[V] (fun y T α ↦
      (IsOrdinal α ∧ ∃ f, Seq f ∧ lh f = α ∧
        (∀ β ∈ lh f, ∀ z, ⟨β, z⟩ₖ ∈ f ↔ z = borelHierarchyStep T (f ↾ β)) ∧
        y = borelHierarchyStep T f) ∨
      (¬ IsOrdinal α ∧ y = ∅)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = borelSigma (v 1) (v 2) ↔ _
  by_cases hα : IsOrdinal (v 2)
  · simp only [hα, true_and, not_true_eq_false, false_and, or_false]
    let α : Ordinal V := ⟨v 2, hα⟩
    have hAtt := Replacement.isAttempt_attemptOrEmpty
      (borelHierarchyStep (v 1)) (borelHierarchyStep_fixed_definable (v 1)) α
    have hLh := Replacement.lh_attemptOrEmpty_eq
      (borelHierarchyStep (v 1)) (borelHierarchyStep_fixed_definable (v 1)) α
    have hEq : attemptOrEmpty (borelHierarchyStep (v 1)) α =
        Replacement.replAttemptOrEmpty (borelHierarchyStep (v 1))
          (borelHierarchyStep_fixed_definable (v 1)) α :=
      Replacement.attemptOrEmpty_eq_replAttemptOrEmpty _ _ α
    constructor
    · intro hy
      refine ⟨attemptOrEmpty (borelHierarchyStep (v 1)) α, hAtt.1, hLh, hAtt.2, ?_⟩
      simpa only [borelSigma, Replacement.transfiniteRec, hα, ite_true, hEq] using hy
    · rintro ⟨f, hSeq, hFLh, hFRec, hy⟩
      have hFAtt : IsAttempt (borelHierarchyStep (v 1)) f := ⟨hSeq, hFRec⟩
      have : IsFunction f := hSeq.IsFunction
      have : IsFunction (attemptOrEmpty (borelHierarchyStep (v 1)) α) := hAtt.1.IsFunction
      have hfEq : f = attemptOrEmpty (borelHierarchyStep (v 1)) α :=
        IsAttempt.isAttempt_unique hFAtt hAtt hFLh hLh
      rw [hy, borelSigma, Replacement.transfiniteRec]
      simp only [hα, ite_true, hfEq]
      exact congrArg (borelHierarchyStep (v 1)) hEq
  · simp only [borelSigma, Replacement.transfiniteRec, hα, ite_false, false_and,
      not_false_eq_true, true_and, false_or]

/-- The multiplicative Borel hierarchy `Π⁰_α(T)` (zero-indexed). -/
noncomputable def borelPi (T α : V) : V :=
  complementFamily (Topology.space T) (borelSigma T α)

instance borelPi.definable : ℒₛₑₜ-function₂[V] borelPi := by
  unfold borelPi; zdef

@[simp] theorem mem_borelPi {T α A : V} :
    A ∈ borelPi T α ↔ A ⊆ Topology.space T ∧ Topology.space T \ A ∈ borelSigma T α :=
  mem_complementFamily

private theorem borelSigma_eq_step {T α : V} (hα : IsOrdinal α) :
    borelSigma T α = borelHierarchyStep T
      (repl (fun β ↦ ⟨β, borelSigma T β⟩ₖ) (by zdef) α) :=
  Replacement.transfiniteRec_spec (borelHierarchyStep T)
    (borelHierarchyStep_fixed_definable T) ⟨α, hα⟩

private theorem domain_borelHistory (T α : V) :
    domain (repl (fun β ↦ ⟨β, borelSigma T β⟩ₖ) (by zdef) α) = α := by
  ext β
  simp only [mem_domain_iff, repl_spec, kpair_iff]
  exact ⟨fun ⟨_, γ, hγ, h1, _⟩ ↦ h1 ▸ hγ, fun hβ ↦ ⟨borelSigma T β, β, hβ, rfl, rfl⟩⟩

private theorem mem_borelHistory_union {T α A : V} :
    A ∈ ⋃ˢ range (repl (fun β ↦ ⟨β, borelSigma T β⟩ₖ) (by zdef) α) ↔
      ∃ β ∈ α, A ∈ borelSigma T β := by
  simp only [mem_sUnion_iff, mem_range_iff, repl_spec, kpair_iff]
  constructor
  · rintro ⟨B, ⟨_, β, hβ, _, rfl⟩, hAB⟩
    exact ⟨β, hβ, hAB⟩
  · rintro ⟨β, hβ, hA⟩
    exact ⟨borelSigma T β, ⟨β, β, hβ, rfl, rfl⟩, hA⟩

@[simp] theorem borelSigma_zero (T : V) : borelSigma T ∅ = Topology.topology T := by
  rw [borelSigma_eq_step (show IsOrdinal (∅ : V) from inferInstance)]
  simp only [borelHierarchyStep, domain_borelHistory, ite_true]

@[simp] theorem mem_borelPi_zero {T A : V} : A ∈ borelPi T ∅ ↔ IsClosed T A := by
  rw [mem_borelPi, borelSigma_zero]
  rfl

/-- Single characterization covering both successor and nonzero limit Borel levels. -/
theorem mem_borelSigma_of_nonzero {T α A : V} (hα : IsOrdinal α) (hne : α ≠ ∅) :
    A ∈ borelSigma T α ↔ A ⊆ Topology.space T ∧
      ∃ K, K ≤# (ω : V) ∧ A = ⋃ˢ K ∧
        ∀ B ∈ K, ∃ β ∈ α, B ∈ borelPi T β := by
  rw [borelSigma_eq_step hα]
  simp only [borelHierarchyStep, domain_borelHistory, hne, ite_false, mem_countableUnionFamily]
  constructor
  · rintro ⟨hA, K, hK, hc, he⟩
    refine ⟨hA, K, hc, he, fun B hB ↦ ?_⟩
    obtain ⟨hBX, hBc⟩ := mem_complementFamily.mp (hK B hB)
    obtain ⟨β, hβ, hBcβ⟩ := mem_borelHistory_union.mp hBc
    exact ⟨β, hβ, mem_borelPi.mpr ⟨hBX, hBcβ⟩⟩
  · rintro ⟨hA, K, hc, he, hK⟩
    refine ⟨hA, K, fun B hB ↦ ?_, hc, he⟩
    obtain ⟨β, hβ, hBβ⟩ := hK B hB
    obtain ⟨hBX, hBcβ⟩ := mem_borelPi.mp hBβ
    exact mem_complementFamily.mpr ⟨hBX, mem_borelHistory_union.mpr ⟨β, hβ, hBcβ⟩⟩

/-- Every level of the Borel hierarchy is contained in `borelSets T` (in `ZF`). -/
theorem IsTopologicalSpace.borelSigma_subset_borelSets {T α : V}
    (hT : IsTopologicalSpace T) (hα : IsOrdinal α) : borelSigma T α ⊆ borelSets T := by
  have hall : ∀ α : Ordinal V, borelSigma T α.val ⊆ borelSets T := by
    apply transfinite_induction (P := fun α ↦ borelSigma T α ⊆ borelSets T) (by zdef)
    intro α ih
    by_cases hz : α.val = ∅
    · rw [hz, borelSigma_zero]
      exact fun U hU ↦ hT.open_mem_borelSets hU
    · intro A hA
      obtain ⟨_, K, hc, he, hK⟩ := (mem_borelSigma_of_nonzero α.ordinal hz).mp hA
      rw [he]
      refine (borelSets_isSigmaAlgebra T).2 K (fun B hB ↦ ?_) hc
      obtain ⟨β, hβ, hBβ⟩ := hK B hB
      obtain ⟨hBX, hBc⟩ := mem_borelPi.mp hBβ
      have hb := ih ⟨β, α.ordinal.of_mem hβ⟩ (Ordinal.lt_def.mpr hβ) _ hBc
      exact relativeComplement_involutive hBX ▸ (borelSets_isSigmaAlgebra T).1.compl_mem _ hb
  exact hall ⟨α, hα⟩

theorem IsTopologicalSpace.borelPi_subset_borelSets {T α : V}
    (hT : IsTopologicalSpace T) (hα : IsOrdinal α) : borelPi T α ⊆ borelSets T := by
  intro A hA
  obtain ⟨hAX, hc⟩ := mem_borelPi.mp hA
  exact relativeComplement_involutive hAX ▸
    (borelSets_isSigmaAlgebra T).1.compl_mem _ (hT.borelSigma_subset_borelSets hα _ hc)

theorem borelPi_subset_borelSigma_of_mem {T α β : V}
    (hβ : IsOrdinal β) (hαβ : α ∈ β) : borelPi T α ⊆ borelSigma T β := by
  have hn : β ≠ ∅ := fun he ↦ not_mem_empty (he ▸ hαβ)
  intro A hA
  refine (mem_borelSigma_of_nonzero hβ hn).mpr ⟨(mem_borelPi.mp hA).1, {A}, ?_, by simp, ?_⟩
  · exact (IsFinite.singleton A).cardLE_of_omega_subset (subset_refl _)
  · intro B hB
    exact ⟨α, hαβ, (mem_singleton_iff.mp hB).symm ▸ hA⟩

theorem IsTopologicalSpace.borelSigma_subset_borelPi_of_mem {T α β : V}
    (hT : IsTopologicalSpace T) (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    borelSigma T α ⊆ borelPi T β := by
  intro A hA
  have hAX := (borelSets_isSigmaAlgebra T).1.subset_space A
    (hT.borelSigma_subset_borelSets (hβ.of_mem hαβ) A hA)
  refine mem_borelPi.mpr ⟨hAX, borelPi_subset_borelSigma_of_mem hβ hαβ _
    (mem_borelPi.mpr ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩)⟩
  rw [relativeComplement_involutive hAX]
  exact hA

theorem borelSigma_mono_of_nonzero {T α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hne : α ≠ ∅) (hαβ : α ⊆ β) :
    borelSigma T α ⊆ borelSigma T β := by
  have hβne : β ≠ ∅ := fun he ↦ hne (subset_antisymm (he ▸ hαβ) (empty_subset α))
  intro A hA
  obtain ⟨hAX, K, hK, he, hLevels⟩ := (mem_borelSigma_of_nonzero hα hne).mp hA
  exact (mem_borelSigma_of_nonzero hβ hβne).mpr ⟨hAX, K, hK, he, fun B hB ↦ by
    obtain ⟨γ, hγ, hBg⟩ := hLevels B hB
    exact ⟨γ, hαβ γ hγ, hBg⟩⟩

/-! ### Exhaustion below `ω₁` under countable choice -/

noncomputable def borelSigmaBelow (T θ : V) : V :=
  sep (℘ (Topology.space T)) (fun A ↦ ∃ α ∈ θ, A ∈ borelSigma T α) (by zdef)

@[simp] theorem mem_borelSigmaBelow {T θ A : V} :
    A ∈ borelSigmaBelow T θ ↔ A ⊆ Topology.space T ∧ ∃ α ∈ θ, A ∈ borelSigma T α := by
  simp only [borelSigmaBelow, mem_sep_iff, mem_power_iff]

instance borelSigmaBelow.definable : ℒₛₑₜ-function₂[V] borelSigmaBelow := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B T θ ↦ ∀ A, A ∈ B ↔
      A ⊆ Topology.space T ∧ ∃ α ∈ θ, A ∈ borelSigma T α) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = borelSigmaBelow (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_borelSigmaBelow]

noncomputable def borelPiBelow (T θ : V) : V :=
  sep (℘ (Topology.space T)) (fun A ↦ ∃ α ∈ θ, A ∈ borelPi T α) (by zdef)

@[simp] theorem mem_borelPiBelow {T θ A : V} :
    A ∈ borelPiBelow T θ ↔ A ⊆ Topology.space T ∧ ∃ α ∈ θ, A ∈ borelPi T α := by
  simp only [borelPiBelow, mem_sep_iff, mem_power_iff]

instance borelPiBelow.definable : ℒₛₑₜ-function₂[V] borelPiBelow := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B T θ ↦ ∀ A, A ∈ B ↔
      A ⊆ Topology.space T ∧ ∃ α ∈ θ, A ∈ borelPi T α) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = borelPiBelow (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_borelPiBelow]

private theorem omegaOne_isLimitOrdinal : IsLimitOrdinal (hartogs (ω : V)) := by
  have hw : (ω : V) ∈ hartogs (ω : V) := self_mem_hartogs_of_isOrdinal isCardinal_ω.1
  exact isLimitOrdinal_of_isCardinal_of_ω_subset (hartogs_isCardinal (ω : V))
    ((hartogs_isOrdinal (ω : V)).transitive _ hw)

private theorem zero_mem_omegaOne : (∅ : V) ∈ hartogs (ω : V) := by
  have hw : (ω : V) ∈ hartogs (ω : V) := self_mem_hartogs_of_isOrdinal isCardinal_ω.1
  exact zero_def (V := V) ▸ (hartogs_isOrdinal (ω : V)).transitive _ hw _ zero_mem_ω

theorem IsTopologicalSpace.borelSigmaBelow_eq_borelPiBelow {T : V}
    (hT : IsTopologicalSpace T) :
    borelSigmaBelow T (hartogs (ω : V)) = borelPiBelow T (hartogs (ω : V)) := by
  ext A
  constructor
  · intro hA
    obtain ⟨hAX, α, hα, hAs⟩ := mem_borelSigmaBelow.mp hA
    have hs := omegaOne_isLimitOrdinal.succ_mem hα
    exact mem_borelPiBelow.mpr ⟨hAX, succ α, hs,
      hT.borelSigma_subset_borelPi_of_mem ((hartogs_isOrdinal (ω : V)).of_mem hs)
        (mem_succ_self α) A hAs⟩
  · intro hA
    obtain ⟨hAX, α, hα, hAp⟩ := mem_borelPiBelow.mp hA
    have hs := omegaOne_isLimitOrdinal.succ_mem hα
    exact mem_borelSigmaBelow.mpr ⟨hAX, succ α, hs,
      borelPi_subset_borelSigma_of_mem ((hartogs_isOrdinal (ω : V)).of_mem hs)
        (mem_succ_self α) A hAp⟩

theorem IsTopologicalSpace.borelSigmaBelow_compl {T A : V} (hT : IsTopologicalSpace T)
    (hA : A ∈ borelSigmaBelow T (hartogs (ω : V))) :
    Topology.space T \ A ∈ borelSigmaBelow T (hartogs (ω : V)) := by
  rw [hT.borelSigmaBelow_eq_borelPiBelow]
  obtain ⟨hAX, α, hα, hAs⟩ := mem_borelSigmaBelow.mp hA
  refine mem_borelPiBelow.mpr ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, α, hα,
    mem_borelPi.mpr ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩⟩
  rw [relativeComplement_involutive hAX]
  exact hAs

theorem IsTopologicalSpace.borelSigmaBelow_sUnion (hCC : HasCountableChoice V)
    {T H : V} (hT : IsTopologicalSpace T)
    (hH : H ⊆ borelSigmaBelow T (hartogs (ω : V))) (hc : H ≤# (ω : V)) :
    ⋃ˢ H ∈ borelSigmaBelow T (hartogs (ω : V)) := by
  have hPi : ∀ A ∈ H, ∃ α ∈ hartogs (ω : V), A ∈ borelPi T α := fun A hA ↦ by
    have hh := hH A hA
    rw [hT.borelSigmaBelow_eq_borelPiBelow] at hh
    exact (mem_borelPiBelow.mp hh).2
  obtain ⟨g, hg, hRanks⟩ := hCC.select_definable_relation hc
    (fun A α ↦ A ∈ borelPi T α) (by zdef) hPi
  have hRg : range g ⊆ hartogs (ω : V) := range_subset_of_mem_function hg
  have hSup := hCC.sUnion_mem_omegaOne hRg
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hg hc)
  have hθ := omegaOne_isLimitOrdinal.succ_mem hSup
  have ho := (hartogs_isOrdinal (ω : V)).of_mem hθ
  have hn : succ (⋃ˢ range g) ≠ ∅ := fun he ↦ not_mem_empty (he ▸ mem_succ_self (⋃ˢ range g))
  have hX : ⋃ˢ H ⊆ Topology.space T := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (mem_borelSigmaBelow.mp (hH A hA)).1 x hxA
  refine mem_borelSigmaBelow.mpr ⟨hX, succ (⋃ˢ range g), hθ,
    (mem_borelSigma_of_nonzero ho hn).mpr ⟨hX, H, hc, rfl, fun A hA ↦ ?_⟩⟩
  have hr := value_mem_range hg hA
  have : IsOrdinal (g ‘ A) := (hartogs_isOrdinal (ω : V)).of_mem (hRg _ hr)
  have : IsOrdinal (⋃ˢ range g) := (hartogs_isOrdinal (ω : V)).of_mem hSup
  have hle : g ‘ A ⊆ ⋃ˢ range g := subset_sUnion_of_mem hr
  exact ⟨g ‘ A, mem_succ_iff.mpr (IsOrdinal.subset_iff.mp hle), hRanks A hA⟩

theorem IsTopologicalSpace.borelSigmaBelow_isSigmaAlgebra (hCC : HasCountableChoice V)
    {T : V} (hT : IsTopologicalSpace T) :
    IsSigmaAlgebraOfSubsetsOn (borelSigmaBelow T (hartogs (ω : V))) (Topology.space T) := by
  let B := borelSigmaBelow T (hartogs (ω : V))
  have hOpen : Topology.topology T ⊆ B := fun A hA ↦
    mem_borelSigmaBelow.mpr ⟨hT.member_subset_space hA, ∅, zero_mem_omegaOne,
      (borelSigma_zero T).symm ▸ hA⟩
  have hUnion (A : V) (hA : A ∈ B) (D : V) (hD : D ∈ B) : A ∪ D ∈ B := by
    have hh : {A} ∪ {D} ⊆ B := fun _ hZ ↦
      (mem_union_iff.mp hZ).elim
        (fun ha ↦ (mem_singleton_iff.mp ha).symm ▸ hA)
        (fun hd ↦ (mem_singleton_iff.mp hd).symm ▸ hD)
    have hc : ({A} ∪ {D} : V) ≤# (ω : V) :=
      ((IsFinite.singleton A).union (IsFinite.singleton D)).cardLE_of_omega_subset (subset_refl _)
    have he : ⋃ˢ ({A} ∪ {D} : V) = A ∪ D := by
      ext x
      simp only [mem_sUnion_iff, mem_union_iff, mem_singleton_iff]
      exact ⟨fun ⟨_, h, hx⟩ ↦ h.elim (fun h ↦ Or.inl (h ▸ hx)) (fun h ↦ Or.inr (h ▸ hx)),
        fun h ↦ h.elim (fun hx ↦ ⟨A, Or.inl rfl, hx⟩) (fun hx ↦ ⟨D, Or.inr rfl, hx⟩)⟩
    exact he ▸ hT.borelSigmaBelow_sUnion hCC hh hc
  refine ⟨⟨fun _ hA ↦ (mem_borelSigmaBelow.mp hA).1,
    hOpen _ hT.empty_mem_topology, hOpen _ hT.space_mem_topology, hUnion, ?_,
    fun _ hA ↦ hT.borelSigmaBelow_compl hA⟩,
    fun _ hH hc ↦ hT.borelSigmaBelow_sUnion hCC hH hc⟩
  intro A hA D hD
  have hh := hT.borelSigmaBelow_compl
    (hUnion _ (hT.borelSigmaBelow_compl hA) _ (hT.borelSigmaBelow_compl hD))
  have hAX := (mem_borelSigmaBelow.mp hA).1
  have he : Topology.space T \ ((Topology.space T \ A) ∪ (Topology.space T \ D)) = A ∩ D := by
    ext x
    simp only [mem_sdiff_iff, mem_union_iff, mem_inter_iff]
    constructor
    · intro h
      exact ⟨by by_contra hn; exact h.2 (Or.inl ⟨h.1, hn⟩),
        by by_contra hn; exact h.2 (Or.inr ⟨h.1, hn⟩)⟩
    · intro h
      exact ⟨hAX x h.1, fun hn ↦ hn.elim (fun hn ↦ hn.2 h.1) (fun hn ↦ hn.2 h.2)⟩
  exact he ▸ hh

theorem IsTopologicalSpace.borelSigmaBelow_eq_borelSets (hCC : HasCountableChoice V)
    {T : V} (hT : IsTopologicalSpace T) :
    borelSigmaBelow T (hartogs (ω : V)) = borelSets T :=
  subset_antisymm
    (fun A hA ↦ by
      obtain ⟨_, α, hα, hAs⟩ := mem_borelSigmaBelow.mp hA
      exact hT.borelSigma_subset_borelSets ((hartogs_isOrdinal (ω : V)).of_mem hα) A hAs)
    (borelSets_least (hT.borelSigmaBelow_isSigmaAlgebra hCC) fun _ hA ↦
      mem_borelSigmaBelow.mpr ⟨hT.member_subset_space hA, ∅, zero_mem_omegaOne,
        (borelSigma_zero T).symm ▸ hA⟩)

theorem IsTopologicalSpace.borelPiBelow_eq_borelSets (hCC : HasCountableChoice V)
    {T : V} (hT : IsTopologicalSpace T) :
    borelPiBelow T (hartogs (ω : V)) = borelSets T :=
  hT.borelSigmaBelow_eq_borelPiBelow.symm.trans (hT.borelSigmaBelow_eq_borelSets hCC)

theorem IsTopologicalSpace.mem_borelSets_iff_exists_sigma (hCC : HasCountableChoice V)
    {T A : V} (hT : IsTopologicalSpace T) :
    A ∈ borelSets T ↔ ∃ α ∈ hartogs (ω : V), A ∈ borelSigma T α := by
  constructor
  · intro hA
    rw [← hT.borelSigmaBelow_eq_borelSets hCC] at hA
    exact (mem_borelSigmaBelow.mp hA).2
  · rintro ⟨α, hα, hA⟩
    exact hT.borelSigma_subset_borelSets ((hartogs_isOrdinal (ω : V)).of_mem hα) A hA

theorem IsTopologicalSpace.mem_borelSets_iff_exists_pi (hCC : HasCountableChoice V)
    {T A : V} (hT : IsTopologicalSpace T) :
    A ∈ borelSets T ↔ ∃ α ∈ hartogs (ω : V), A ∈ borelPi T α := by
  constructor
  · intro hA
    rw [← hT.borelPiBelow_eq_borelSets hCC] at hA
    exact (mem_borelPiBelow.mp hA).2
  · rintro ⟨α, hα, hA⟩
    exact hT.borelPi_subset_borelSets ((hartogs_isOrdinal (ω : V)).of_mem hα) A hA

/-! ### Nesting, Borel separation, continuous preimages, and level closure -/

theorem borelSigma_mono_of_open_subset_first {T α β : V}
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅))
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    borelSigma T α ⊆ borelSigma T β := by
  by_cases hz : α = ∅
  · rw [hz, borelSigma_zero]
    by_cases hb : β = ∅
    · rw [hb, borelSigma_zero]
    · have hzero : (∅ : V) ∈ β := by
        have : IsOrdinal β := hβ
        rcases IsOrdinal.mem_trichotomy (∅ : V) β with h | he | h
        · exact h
        · exact (hb he.symm).elim
        · exact (not_mem_empty h).elim
      have hOne : succ (∅ : V) ⊆ β := fun z hz ↦ by
        rcases mem_succ_iff.mp hz with rfl | hz
        · exact hzero
        · exact (not_mem_empty hz).elim
      have hne : succ (∅ : V) ≠ ∅ := fun he ↦ not_mem_empty (he ▸ mem_succ_self (∅ : V))
      exact subset_trans hOpen (borelSigma_mono_of_nonzero inferInstance hβ hne hOne)
  · exact borelSigma_mono_of_nonzero hα hβ hz hαβ

theorem borelPi_mono_of_open_subset_first {T α β : V}
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅))
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    borelPi T α ⊆ borelPi T β := fun _ hA ↦ by
  obtain ⟨hAX, hc⟩ := mem_borelPi.mp hA
  exact mem_borelPi.mpr ⟨hAX, borelSigma_mono_of_open_subset_first hOpen hα hβ hαβ _ hc⟩

theorem borelSigma_succ_of_open_subset_first {T α : V}
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅)) (hα : IsOrdinal α) :
    borelSigma T (succ α) = countableUnionFamily (Topology.space T) (borelPi T α) := by
  have : IsOrdinal α := hα
  have hn : succ α ≠ ∅ := fun he ↦ not_mem_empty (he ▸ mem_succ_self α)
  ext A
  rw [mem_borelSigma_of_nonzero inferInstance hn, mem_countableUnionFamily]
  constructor
  · rintro ⟨hAX, K, hc, he, hK⟩
    refine ⟨hAX, K, fun B hB ↦ ?_, hc, he⟩
    obtain ⟨β, hβ, hBp⟩ := hK B hB
    have hβo : IsOrdinal β := (inferInstance : IsOrdinal (succ α)).of_mem hβ
    have hle : β ⊆ α := IsOrdinal.subset_iff.mpr (mem_succ_iff.mp hβ)
    exact borelPi_mono_of_open_subset_first hOpen hβo hα hle B hBp
  · rintro ⟨hAX, K, hK, hc, he⟩
    exact ⟨hAX, K, hc, he, fun B hB ↦ ⟨α, mem_succ_self α, hK B hB⟩⟩

/-- A Borel separator contains `A` and its relative complement contains `B`. -/
def BorelSeparated (T A B : V) : Prop :=
  ∃ C ∈ borelSets T, A ⊆ C ∧ B ⊆ Topology.space T \ C

instance BorelSeparated.definable : ℒₛₑₜ-relation₃[V] BorelSeparated := by
  unfold BorelSeparated; zdef

theorem BorelSeparated.symm {T A B : V} (h : BorelSeparated T A B) :
    BorelSeparated T B A := by
  obtain ⟨C, hC, hAC, hBC⟩ := h
  have hCX := (borelSets_isSigmaAlgebra T).1.subset_space C hC
  refine ⟨Topology.space T \ C, (borelSets_isSigmaAlgebra T).1.compl_mem C hC, hBC, ?_⟩
  rwa [relativeComplement_involutive hCX]

theorem BorelSeparated.mono {T A B A' B' : V} (h : BorelSeparated T A B)
    (hA : A' ⊆ A) (hB : B' ⊆ B) : BorelSeparated T A' B' := by
  obtain ⟨C, hC, hAC, hBC⟩ := h
  exact ⟨C, hC, subset_trans hA hAC, subset_trans hB hBC⟩

theorem borelSeparated_sUnion_left (hCC : HasCountableChoice V) {T H B : V}
    (hCount : H ≤# (ω : V)) (hB : B ⊆ Topology.space T)
    (hSep : ∀ A ∈ H, BorelSeparated T A B) :
    BorelSeparated T (⋃ˢ H) B := by
  obtain ⟨f, hf, hChosen⟩ := hCC.select_definable_relation hCount
    (fun A C ↦ A ⊆ C ∧ B ⊆ Topology.space T \ C) (by zdef) hSep
  have hUnion : ⋃ˢ range f ∈ borelSets T :=
    (borelSets_isSigmaAlgebra T).2 (range f) (range_subset_of_mem_function hf)
      (range_cardLE_omega_of_mem_function_of_cardLE_omega hf hCount)
  refine ⟨⋃ˢ range f, hUnion, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact mem_sUnion_iff.mpr ⟨f ‘ A, value_mem_range hf hA, (hChosen A hA).1 x hxA⟩
  · refine mem_sdiff_iff.mpr ⟨hB x hx, fun hxU ↦ ?_⟩
    obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hxU
    obtain ⟨A, hAC⟩ := mem_range_iff.mp hC
    have hA := (mem_of_mem_functions hf hAC).1
    have he := value_eq_of_kpair_mem hf hAC
    exact (mem_sdiff_iff.mp ((hChosen A hA).2 x hx)).2 (by simpa only [he] using hxC)

theorem borelSeparated_sUnions (hCC : HasCountableChoice V) {T H K : V}
    (hH : H ≤# (ω : V)) (hK : K ≤# (ω : V))
    (hHX : ∀ A ∈ H, A ⊆ Topology.space T) (hKX : ∀ B ∈ K, B ⊆ Topology.space T)
    (hSep : ∀ A ∈ H, ∀ B ∈ K, BorelSeparated T A B) :
    BorelSeparated T (⋃ˢ H) (⋃ˢ K) := by
  refine borelSeparated_sUnion_left hCC hH (fun x hx ↦ ?_) fun A hA ↦
    (borelSeparated_sUnion_left hCC hK (hHX A hA) fun B hB ↦ (hSep A hA B hB).symm).symm
  obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
  exact hKX B hB x hxB

theorem exists_not_borelSeparated_of_sUnions (hCC : HasCountableChoice V) {T H K : V}
    (hH : H ≤# (ω : V)) (hK : K ≤# (ω : V))
    (hHX : ∀ A ∈ H, A ⊆ Topology.space T) (hKX : ∀ B ∈ K, B ⊆ Topology.space T)
    (hNot : ¬ BorelSeparated T (⋃ˢ H) (⋃ˢ K)) :
    ∃ A ∈ H, ∃ B ∈ K, ¬ BorelSeparated T A B := by
  by_contra hNone
  refine hNot (borelSeparated_sUnions hCC hH hK hHX hKX fun A hA B hB ↦ ?_)
  by_contra hAB
  exact hNone ⟨A, hA, B, hB, hAB⟩

theorem IsTopologicalSpace.borelSeparated_of_open {T A B U : V}
    (hT : IsTopologicalSpace T) (hU : U ∈ Topology.topology T)
    (hA : A ⊆ U) (hB : B ⊆ Topology.space T \ U) : BorelSeparated T A B :=
  ⟨U, hT.open_mem_borelSets hU, hA, hB⟩

/-- An internal function between topological spaces that pulls open sets back to open sets. -/
def IsContinuousMap (f S T : V) : Prop :=
  f ∈ (Topology.space T) ^ (Topology.space S) ∧
    ∀ U ∈ Topology.topology T, filterPreimage f (Topology.space S) U ∈ Topology.topology S

instance IsContinuousMap.definable : ℒₛₑₜ-relation₃[V] IsContinuousMap := by
  unfold IsContinuousMap; zdef

theorem filterPreimage_complement {f X Y A : V} (hf : f ∈ Y ^ X) :
    filterPreimage f X (Y \ A) = X \ filterPreimage f X A := by
  ext x
  simp only [mem_filterPreimage, mem_sdiff_iff]
  have hv : x ∈ X → f ‘ x ∈ Y := fun hx ↦ range_subset_of_mem_function hf _ (value_mem_range hf hx)
  tauto

/-- Continuous inverse images preserve each additive Borel level in `ZF`. -/
theorem IsContinuousMap.borelSigma_preimage {f S T α A : V}
    (hf : IsContinuousMap f S T) (hα : IsOrdinal α) (hA : A ∈ borelSigma T α) :
    filterPreimage f (Topology.space S) A ∈ borelSigma S α := by
  have hall : ∀ α : Ordinal V, ∀ A ∈ borelSigma T α.val,
      filterPreimage f (Topology.space S) A ∈ borelSigma S α.val := by
    apply transfinite_induction
      (P := fun α ↦ ∀ A ∈ borelSigma T α,
        filterPreimage f (Topology.space S) A ∈ borelSigma S α) (by zdef)
    intro α ih A hA
    by_cases hz : α.val = ∅
    · rw [hz, borelSigma_zero] at hA ⊢
      exact hf.2 A hA
    obtain ⟨_, K, hc, he, hK⟩ := (mem_borelSigma_of_nonzero α.ordinal hz).mp hA
    have hgDef : ℒₛₑₜ-function₁[V] (fun B ↦ filterPreimage f (Topology.space S) B) := by zdef
    have hgMap : ∀ B ∈ K, filterPreimage f (Topology.space S) B ∈ ℘ (Topology.space S) :=
      fun _ _ ↦ mem_power_iff.mpr fun _ hx ↦ (mem_filterPreimage.mp hx).1
    let g := graphOfDefinable K (℘ (Topology.space S))
      (fun B ↦ filterPreimage f (Topology.space S) B) hgDef
    have hg : g ∈ (℘ (Topology.space S)) ^ K := graphOfDefinable_mem_function hgDef hgMap
    have hEq : filterPreimage f (Topology.space S) A = ⋃ˢ range g := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxS, hxA⟩ := mem_filterPreimage.mp hx
        rw [he] at hxA
        obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hxA
        exact mem_sUnion_iff.mpr ⟨filterPreimage f (Topology.space S) B,
          mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hB, hgMap B hB, rfl⟩),
          mem_filterPreimage.mpr ⟨hxS, hxB⟩⟩
      · intro hx
        obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
        obtain ⟨B, hBC⟩ := mem_range_iff.mp hC
        have hB := (mem_of_mem_functions hg hBC).1
        have hEqC : C = filterPreimage f (Topology.space S) B :=
          (value_eq_of_kpair_mem hg hBC).symm.trans (value_graphOfDefinable hgDef hgMap hB)
        obtain ⟨hxS, hxB⟩ := mem_filterPreimage.mp (hEqC ▸ hxC)
        exact mem_filterPreimage.mpr ⟨hxS, he.symm ▸ mem_sUnion_iff.mpr ⟨B, hB, hxB⟩⟩
    refine (mem_borelSigma_of_nonzero α.ordinal hz).mpr ⟨fun _ hx ↦ (mem_filterPreimage.mp hx).1,
      range g, range_cardLE_omega_of_mem_function_of_cardLE_omega hg hc, hEq, fun C hC ↦ ?_⟩
    obtain ⟨B, hBC⟩ := mem_range_iff.mp hC
    have hB := (mem_of_mem_functions hg hBC).1
    obtain ⟨β, hβ, hBp⟩ := hK B hB
    have hEqC : C = filterPreimage f (Topology.space S) B :=
      (value_eq_of_kpair_mem hg hBC).symm.trans (value_graphOfDefinable hgDef hgMap hB)
    refine ⟨β, hβ, hEqC.symm ▸ mem_borelPi.mpr ⟨fun _ hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩⟩
    rw [← filterPreimage_complement hf.1]
    exact ih ⟨β, α.ordinal.of_mem hβ⟩ (Ordinal.lt_def.mpr hβ) _ (mem_borelPi.mp hBp).2
  exact hall ⟨α, hα⟩ A hA

theorem IsContinuousMap.borelPi_preimage {f S T α A : V}
    (hf : IsContinuousMap f S T) (hα : IsOrdinal α) (hA : A ∈ borelPi T α) :
    filterPreimage f (Topology.space S) A ∈ borelPi S α := by
  refine mem_borelPi.mpr ⟨fun _ hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩
  rw [← filterPreimage_complement hf.1]
  exact hf.borelSigma_preimage hα (mem_borelPi.mp hA).2

theorem IsContinuousMap.borel_preimage (hCC : HasCountableChoice V) {f S T A : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hA : A ∈ borelSets T) : filterPreimage f (Topology.space S) A ∈ borelSets S := by
  obtain ⟨α, hα, hAα⟩ := (hT.mem_borelSets_iff_exists_sigma hCC).mp hA
  have ho := (hartogs_isOrdinal (ω : V)).of_mem hα
  exact hS.borelSigma_subset_borelSets ho _ (hf.borelSigma_preimage ho hAα)

theorem IsTopologicalSpace.borelSigma_sUnion (hCC : HasCountableChoice V)
    {T α H : V} (hT : IsTopologicalSpace T) (hα : IsOrdinal α)
    (hH : H ⊆ borelSigma T α) (hc : H ≤# (ω : V)) : ⋃ˢ H ∈ borelSigma T α := by
  by_cases hz : α = ∅
  · rw [hz, borelSigma_zero] at hH ⊢
    exact hT.sUnion_mem hH
  have hTotal : ∀ A ∈ H, ∃ K ∈ ℘ (℘ (Topology.space T)),
      K ≤# (ω : V) ∧ A = ⋃ˢ K ∧ ∀ B ∈ K, ∃ β ∈ α, B ∈ borelPi T β := fun A hA ↦ by
    obtain ⟨_, K, hKc, he, hK⟩ := (mem_borelSigma_of_nonzero hα hz).mp (hH A hA)
    refine ⟨K, mem_power_iff.mpr fun B hB ↦ ?_, hKc, he, hK⟩
    obtain ⟨_, _, hBβ⟩ := hK B hB
    exact mem_power_iff.mpr (mem_borelPi.mp hBβ).1
  obtain ⟨g, hg, hSpec⟩ := hCC.select_definable_relation hc
    (fun A K ↦ K ≤# (ω : V) ∧ A = ⋃ˢ K ∧ ∀ B ∈ K, ∃ β ∈ α, B ∈ borelPi T β)
    (by zdef) hTotal
  have hRange : range g ≤# (ω : V) :=
    range_cardLE_omega_of_mem_function_of_cardLE_omega hg hc
  have hFlatten : ⋃ˢ range g ≤# (ω : V) := hCC.sUnion_countable hRange fun K hK ↦ by
    obtain ⟨A, hAK⟩ := mem_range_iff.mp hK
    have hA := (mem_of_mem_functions hg hAK).1
    exact value_eq_of_kpair_mem hg hAK ▸ (hSpec A hA).1
  have hEq : ⋃ˢ H = ⋃ˢ (⋃ˢ range g) := by
    ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      rw [(hSpec A hA).2.1] at hxA
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hxA
      exact mem_sUnion_iff.mpr ⟨B, mem_sUnion_iff.mpr ⟨g ‘ A, value_mem_range hg hA, hB⟩, hxB⟩
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
      obtain ⟨K, hK, hBK⟩ := mem_sUnion_iff.mp hB
      obtain ⟨A, hAK⟩ := mem_range_iff.mp hK
      have hA := (mem_of_mem_functions hg hAK).1
      have hv := value_eq_of_kpair_mem hg hAK
      refine mem_sUnion_iff.mpr ⟨A, hA, ?_⟩
      rw [(hSpec A hA).2.1, hv]
      exact mem_sUnion_iff.mpr ⟨B, hBK, hxB⟩
  refine (mem_borelSigma_of_nonzero hα hz).mpr ⟨fun x hx ↦ ?_, ⋃ˢ range g, hFlatten, hEq,
    fun B hB ↦ ?_⟩
  · obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
    exact (borelSets_isSigmaAlgebra T).1.subset_space A
      (hT.borelSigma_subset_borelSets hα A (hH A hA)) x hxA
  · obtain ⟨K, hK, hBK⟩ := mem_sUnion_iff.mp hB
    obtain ⟨A, hAK⟩ := mem_range_iff.mp hK
    have hA := (mem_of_mem_functions hg hAK).1
    exact (hSpec A hA).2.2 B ((value_eq_of_kpair_mem hg hAK).symm ▸ hBK)

theorem IsTopologicalSpace.borelPi_intersectionWithin (hCC : HasCountableChoice V)
    {T α H : V} (hT : IsTopologicalSpace T) (hα : IsOrdinal α)
    (hH : H ⊆ borelPi T α) (hc : H ≤# (ω : V)) :
    intersectionWithin (Topology.space T) H ∈ borelPi T α := by
  have hgDef : ℒₛₑₜ-function₁[V] (fun A ↦ Topology.space T \ A) := by zdef
  have hgMap : ∀ A ∈ H, Topology.space T \ A ∈ borelSigma T α := fun A hA ↦
    (mem_borelPi.mp (hH A hA)).2
  let g := graphOfDefinable H (borelSigma T α) (fun A ↦ Topology.space T \ A) hgDef
  have hg : g ∈ (borelSigma T α) ^ H := graphOfDefinable_mem_function hgDef hgMap
  have hUnion := hT.borelSigma_sUnion hCC hα (range_subset_of_mem_function hg)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega hg hc)
  have he : Topology.space T \ intersectionWithin (Topology.space T) H = ⋃ˢ range g := by
    ext x
    simp only [mem_sdiff_iff, mem_intersectionWithin]
    constructor
    · intro hx
      have hn : ¬ ∀ A ∈ H, x ∈ A := fun h ↦ hx.2 ⟨hx.1, h⟩
      push Not at hn
      obtain ⟨A, hA, hxA⟩ := hn
      exact mem_sUnion_iff.mpr ⟨Topology.space T \ A,
        mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hA, hgMap A hA, rfl⟩),
        mem_sdiff_iff.mpr ⟨hx.1, hxA⟩⟩
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
      obtain ⟨A, hAB⟩ := mem_range_iff.mp hB
      have hA := (mem_of_mem_functions hg hAB).1
      have hb : B = Topology.space T \ A :=
        (value_eq_of_kpair_mem hg hAB).symm.trans (value_graphOfDefinable hgDef hgMap hA)
      obtain ⟨hxX, hxA⟩ := mem_sdiff_iff.mp (hb ▸ hxB)
      exact ⟨hxX, fun h ↦ hxA (h.2 A hA)⟩
  exact mem_borelPi.mpr ⟨fun _ hx ↦ (mem_intersectionWithin.mp hx).1, he.symm ▸ hUnion⟩

theorem IsTopologicalSpace.borelPi_sInter (hCC : HasCountableChoice V)
    {T α H : V} (hT : IsTopologicalSpace T) (hα : IsOrdinal α)
    (hne : IsNonempty H) (hH : H ⊆ borelPi T α) (hc : H ≤# (ω : V)) :
    ⋂ˢ H ∈ borelPi T α := by
  have he := intersectionWithin_eq_sInter hne fun A hA ↦ (mem_borelPi.mp (hH A hA)).1
  exact he ▸ hT.borelPi_intersectionWithin hCC hα hH hc

/-! ### Metric/Polish Borel nesting and finite Boolean operations -/

theorem IsMetricOn.open_eq_countable_union_closed {d X U : V}
    (hd : IsMetricOn d X) (hSecond : IsSecondCountable (metricTopologicalSpace d X))
    (hU : U ∈ Topology.topology (metricTopologicalSpace d X)) :
    ∃ H, H ≤# (ω : V) ∧ U = ⋃ˢ H ∧
      ∀ A ∈ H, IsClosed (metricTopologicalSpace d X) A := by
  let T := metricTopologicalSpace d X
  have hT : IsTopologicalSpace T := hd.metricTopologicalSpace_isTopologicalSpace
  obtain ⟨B, hBc, hB⟩ := hSecond
  let S : V := sep B (fun W ↦ closure T W ⊆ U) (by zdef)
  have hSc : S ≤# (ω : V) := (cardLE_of_subset (show S ⊆ B from sep_subset)).trans hBc
  have hgDef : ℒₛₑₜ-function₁[V] (fun W ↦ closure T W) := by zdef
  have hgMap : ∀ W ∈ S, closure T W ∈ ℘ (Topology.space T) := fun _ _ ↦
    mem_power_iff.mpr (closure_isClosed hT).1
  let g := graphOfDefinable S (℘ (Topology.space T)) (fun W ↦ closure T W) hgDef
  have hg : g ∈ (℘ (Topology.space T)) ^ S := graphOfDefinable_mem_function hgDef hgMap
  refine ⟨range g, range_cardLE_omega_of_mem_function_of_cardLE_omega hg hSc, ?_, fun A hA ↦ ?_⟩
  · apply subset_antisymm
    · intro x hx
      obtain ⟨W, hWB, hxW, hWU, _⟩ :=
        hd.exists_basis_refinement_closure_small hB hU hx realZero_lt_realOne
      have hWS : W ∈ S := mem_sep_iff.mpr ⟨hWB, hWU⟩
      have hWX : W ⊆ Topology.space T := hT.member_subset_space (hB.mem_topology hWB)
      exact mem_sUnion_iff.mpr ⟨closure T W,
        mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hWS, hgMap W hWS, rfl⟩),
        subset_closure hT hWX x hxW⟩
    · intro x hx
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
      obtain ⟨W, hWA⟩ := mem_range_iff.mp hA
      have hWS := (mem_of_mem_functions hg hWA).1
      have he : A = closure T W :=
        (value_eq_of_kpair_mem hg hWA).symm.trans (value_graphOfDefinable hgDef hgMap hWS)
      exact (mem_sep_iff.mp hWS).2 x (he ▸ hxA)
  · obtain ⟨W, hWA⟩ := mem_range_iff.mp hA
    have hWS := (mem_of_mem_functions hg hWA).1
    have he : A = closure T W :=
      (value_eq_of_kpair_mem hg hWA).symm.trans (value_graphOfDefinable hgDef hgMap hWS)
    exact he.symm ▸ closure_isClosed hT

theorem IsMetricOn.open_subset_borelSigma_first {d X : V}
    (hd : IsMetricOn d X) (hSecond : IsSecondCountable (metricTopologicalSpace d X)) :
    Topology.topology (metricTopologicalSpace d X) ⊆
      borelSigma (metricTopologicalSpace d X) (succ ∅) := by
  intro U hU
  obtain ⟨H, hc, he, hClosed⟩ := hd.open_eq_countable_union_closed hSecond hU
  have hn : succ (∅ : V) ≠ ∅ := fun he ↦ not_mem_empty (he ▸ mem_succ_self (∅ : V))
  refine (mem_borelSigma_of_nonzero inferInstance hn).mpr
    ⟨hd.metricTopologicalSpace_isTopologicalSpace.member_subset_space hU, H, hc, he,
      fun A hA ↦ ⟨∅, mem_succ_self (∅ : V), mem_borelPi_zero.mpr (hClosed A hA)⟩⟩

theorem IsPolishMetricOn.open_eq_countable_union_closed {d X U : V}
    (hd : IsPolishMetricOn d X)
    (hU : U ∈ Topology.topology (metricTopologicalSpace d X)) :
    ∃ H, H ≤# (ω : V) ∧ U = ⋃ˢ H ∧
      ∀ A ∈ H, IsClosed (metricTopologicalSpace d X) A :=
  hd.1.1.open_eq_countable_union_closed (hd.1.1.secondCountable_of_separable hd.2) hU

theorem IsPolishMetricOn.borelSigma_mono {d X α β : V}
    (hd : IsPolishMetricOn d X) (hα : IsOrdinal α) (hβ : IsOrdinal β) (hle : α ⊆ β) :
    borelSigma (metricTopologicalSpace d X) α ⊆ borelSigma (metricTopologicalSpace d X) β :=
  borelSigma_mono_of_open_subset_first
    (hd.1.1.open_subset_borelSigma_first (hd.1.1.secondCountable_of_separable hd.2)) hα hβ hle

theorem IsPolishMetricOn.borelPi_mono {d X α β : V}
    (hd : IsPolishMetricOn d X) (hα : IsOrdinal α) (hβ : IsOrdinal β) (hle : α ⊆ β) :
    borelPi (metricTopologicalSpace d X) α ⊆ borelPi (metricTopologicalSpace d X) β :=
  borelPi_mono_of_open_subset_first
    (hd.1.1.open_subset_borelSigma_first (hd.1.1.secondCountable_of_separable hd.2)) hα hβ hle

theorem IsPolishMetricOn.borelSigma_succ {d X α : V}
    (hd : IsPolishMetricOn d X) (hα : IsOrdinal α) :
    borelSigma (metricTopologicalSpace d X) (succ α) =
      countableUnionFamily X (borelPi (metricTopologicalSpace d X) α) := by
  simpa only [space_metricTopologicalSpace] using borelSigma_succ_of_open_subset_first
    (hd.1.1.open_subset_borelSigma_first (hd.1.1.secondCountable_of_separable hd.2)) hα

private theorem pairFamily_countable (A B : V) : ({A} ∪ {B} : V) ≤# (ω : V) :=
  ((IsFinite.singleton A).union (IsFinite.singleton B)).cardLE_of_omega_subset (subset_refl _)

theorem IsTopologicalSpace.borelSigma_union (hCC : HasCountableChoice V)
    {T α A B : V} (hT : IsTopologicalSpace T) (hα : IsOrdinal α)
    (hA : A ∈ borelSigma T α) (hB : B ∈ borelSigma T α) : A ∪ B ∈ borelSigma T α := by
  have hSub : ({A} ∪ {B} : V) ⊆ borelSigma T α := fun _ hC ↦
    (mem_union_iff.mp hC).elim
      (fun h ↦ (mem_singleton_iff.mp h).symm ▸ hA)
      (fun h ↦ (mem_singleton_iff.mp h).symm ▸ hB)
  have he : ⋃ˢ ({A} ∪ {B} : V) = A ∪ B := by
    ext x
    simp only [mem_sUnion_iff, mem_union_iff, mem_singleton_iff]
    exact ⟨fun ⟨_, h, hx⟩ ↦ h.elim (fun h ↦ Or.inl (h ▸ hx)) (fun h ↦ Or.inr (h ▸ hx)),
      fun h ↦ h.elim (fun hx ↦ ⟨A, Or.inl rfl, hx⟩) (fun hx ↦ ⟨B, Or.inr rfl, hx⟩)⟩
  exact he ▸ hT.borelSigma_sUnion hCC hα hSub (pairFamily_countable A B)

theorem IsTopologicalSpace.borelPi_inter (hCC : HasCountableChoice V)
    {T α A B : V} (hT : IsTopologicalSpace T) (hα : IsOrdinal α)
    (hA : A ∈ borelPi T α) (hB : B ∈ borelPi T α) : A ∩ B ∈ borelPi T α := by
  have hSub : ({A} ∪ {B} : V) ⊆ borelPi T α := fun _ hC ↦
    (mem_union_iff.mp hC).elim
      (fun h ↦ (mem_singleton_iff.mp h).symm ▸ hA)
      (fun h ↦ (mem_singleton_iff.mp h).symm ▸ hB)
  have he : intersectionWithin (Topology.space T) ({A} ∪ {B}) = A ∩ B := by
    ext x
    constructor
    · intro hx
      have hh := (mem_intersectionWithin.mp hx).2
      exact mem_inter_iff.mpr ⟨hh A (by simp), hh B (by simp)⟩
    · intro hx
      obtain ⟨hxA, hxB⟩ := mem_inter_iff.mp hx
      exact mem_intersectionWithin.mpr ⟨(mem_borelPi.mp hA).1 x hxA, fun _ hC ↦
        (mem_union_iff.mp hC).elim
          (fun h ↦ (mem_singleton_iff.mp h).symm ▸ hxA)
          (fun h ↦ (mem_singleton_iff.mp h).symm ▸ hxB)⟩
  exact he ▸ hT.borelPi_intersectionWithin hCC hα hSub (pairFamily_countable A B)

theorem IsTopologicalSpace.borelSigma_inter_of_open_subset_first
    (hCC : HasCountableChoice V) {T α A B : V} (hT : IsTopologicalSpace T)
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅)) (hα : IsOrdinal α)
    (hA : A ∈ borelSigma T α) (hB : B ∈ borelSigma T α) : A ∩ B ∈ borelSigma T α := by
  by_cases hz : α = ∅
  · rw [hz, borelSigma_zero] at hA hB ⊢
    exact hT.inter_mem hA hB
  obtain ⟨hAX, K, hKc, hAK, hK⟩ := (mem_borelSigma_of_nonzero hα hz).mp hA
  obtain ⟨_, L, hLc, hBL, hL⟩ := (mem_borelSigma_of_nonzero hα hz).mp hB
  have hProd : K ×ˢ L ≤# (ω : V) := (hKc.prod hLc).trans
    (prod_cardEQ_self_of_isCardinal_of_ω_subset isCardinal_ω (subset_refl _)).le
  have hgDef : ℒₛₑₜ-function₁[V] (fun p ↦ kpair.π₁ p ∩ kpair.π₂ p) := by zdef
  have hgMap : ∀ p ∈ K ×ˢ L, kpair.π₁ p ∩ kpair.π₂ p ∈ ℘ (Topology.space T) := fun p hp ↦ by
    obtain ⟨C, hC, D, _, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨_, _, hCp⟩ := hK C hC
    exact mem_power_iff.mpr (by
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
        (show C ∩ D ⊆ Topology.space T from
          fun x hx ↦ (mem_borelPi.mp hCp).1 x (mem_inter_iff.mp hx).1))
  let g := graphOfDefinable (K ×ˢ L) (℘ (Topology.space T))
    (fun p ↦ kpair.π₁ p ∩ kpair.π₂ p) hgDef
  have hg : g ∈ (℘ (Topology.space T)) ^ (K ×ˢ L) := graphOfDefinable_mem_function hgDef hgMap
  have hEq : A ∩ B = ⋃ˢ range g := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxA, hxB⟩ := mem_inter_iff.mp hx
      obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp (hAK ▸ hxA)
      obtain ⟨D, hD, hxD⟩ := mem_sUnion_iff.mp (hBL ▸ hxB)
      have hp := kpair_mem_iff.mpr ⟨hC, hD⟩
      have hm : ⟨⟨C, D⟩ₖ, C ∩ D⟩ₖ ∈ g := kpair_mem_graphOfDefinable_iff.mpr
        ⟨hp, by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hgMap _ hp,
          by simp only [kpair.π₁_kpair, kpair.π₂_kpair]⟩
      exact mem_sUnion_iff.mpr ⟨C ∩ D, mem_range_of_kpair_mem hm, mem_inter_iff.mpr ⟨hxC, hxD⟩⟩
    · intro hx
      obtain ⟨E, hE, hxE⟩ := mem_sUnion_iff.mp hx
      obtain ⟨p, hpE⟩ := mem_range_iff.mp hE
      obtain ⟨C, hC, D, hD, rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions hg hpE).1
      have he : E = C ∩ D := by
        have hv := (value_eq_of_kpair_mem hg hpE).symm.trans
          (value_graphOfDefinable hgDef hgMap (kpair_mem_iff.mpr ⟨hC, hD⟩))
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hv
      obtain ⟨hxC, hxD⟩ := mem_inter_iff.mp (he ▸ hxE)
      rw [hAK, hBL]
      exact mem_inter_iff.mpr ⟨mem_sUnion_iff.mpr ⟨C, hC, hxC⟩, mem_sUnion_iff.mpr ⟨D, hD, hxD⟩⟩
  refine (mem_borelSigma_of_nonzero hα hz).mpr ⟨fun x hx ↦ hAX x (mem_inter_iff.mp hx).1, range g,
    range_cardLE_omega_of_mem_function_of_cardLE_omega hg hProd, hEq, fun E hE ↦ ?_⟩
  obtain ⟨p, hpE⟩ := mem_range_iff.mp hE
  obtain ⟨C, hC, D, hD, rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions hg hpE).1
  have he : E = C ∩ D := by
    have hv := (value_eq_of_kpair_mem hg hpE).symm.trans
      (value_graphOfDefinable hgDef hgMap (kpair_mem_iff.mpr ⟨hC, hD⟩))
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hv
  obtain ⟨β, hβ, hCp⟩ := hK C hC
  obtain ⟨γ, hγ, hDp⟩ := hL D hD
  have : IsOrdinal β := hα.of_mem hβ
  have : IsOrdinal γ := hα.of_mem hγ
  rw [he]
  rcases IsOrdinal.subset_or_supset β γ with hle | hle
  · exact ⟨γ, hγ, hT.borelPi_inter hCC (hα.of_mem hγ)
      (borelPi_mono_of_open_subset_first hOpen (hα.of_mem hβ) (hα.of_mem hγ) hle C hCp) hDp⟩
  · exact ⟨β, hβ, hT.borelPi_inter hCC (hα.of_mem hβ) hCp
      (borelPi_mono_of_open_subset_first hOpen (hα.of_mem hγ) (hα.of_mem hβ) hle D hDp)⟩

theorem IsTopologicalSpace.borelPi_union_of_open_subset_first
    (hCC : HasCountableChoice V) {T α A B : V} (hT : IsTopologicalSpace T)
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅)) (hα : IsOrdinal α)
    (hA : A ∈ borelPi T α) (hB : B ∈ borelPi T α) : A ∪ B ∈ borelPi T α := by
  obtain ⟨hAX, hAc⟩ := mem_borelPi.mp hA
  obtain ⟨hBX, hBc⟩ := mem_borelPi.mp hB
  have hh := hT.borelSigma_inter_of_open_subset_first hCC hOpen hα hAc hBc
  have he : Topology.space T \ (A ∪ B) =
      (Topology.space T \ A) ∩ (Topology.space T \ B) := by
    ext x; simp only [mem_sdiff_iff, mem_union_iff, mem_inter_iff]; tauto
  exact mem_borelPi.mpr
    ⟨fun x hx ↦ (mem_union_iff.mp hx).elim (hAX x) (hBX x), he.symm ▸ hh⟩

theorem IsPolishMetricOn.borelSigma_inter (hCC : HasCountableChoice V)
    {d X α A B : V} (hd : IsPolishMetricOn d X) (hα : IsOrdinal α)
    (hA : A ∈ borelSigma (metricTopologicalSpace d X) α)
    (hB : B ∈ borelSigma (metricTopologicalSpace d X) α) :
    A ∩ B ∈ borelSigma (metricTopologicalSpace d X) α :=
  hd.1.1.metricTopologicalSpace_isTopologicalSpace.borelSigma_inter_of_open_subset_first
    hCC (hd.1.1.open_subset_borelSigma_first (hd.1.1.secondCountable_of_separable hd.2)) hα hA hB

theorem IsPolishMetricOn.borelPi_union (hCC : HasCountableChoice V)
    {d X α A B : V} (hd : IsPolishMetricOn d X) (hα : IsOrdinal α)
    (hA : A ∈ borelPi (metricTopologicalSpace d X) α)
    (hB : B ∈ borelPi (metricTopologicalSpace d X) α) :
    A ∪ B ∈ borelPi (metricTopologicalSpace d X) α :=
  hd.1.1.metricTopologicalSpace_isTopologicalSpace.borelPi_union_of_open_subset_first
    hCC (hd.1.1.open_subset_borelSigma_first (hd.1.1.secondCountable_of_separable hd.2)) hα hA hB

end FFL.FirstOrder.SetTheory
