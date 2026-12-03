module

public import Foundation.FirstOrder.SetTheory.Cardinal.Power

/-!
# GCH, the beth hierarchy, strong limits, inaccessible cardinals, and SCH

This file develops the classical cardinal hypotheses and large-cardinal hierarchy in `ZF` / `ZFC`:
- the Generalized Continuum Hypothesis (`Axiom.generalizedContinuumHypothesis`, `𝗚𝗖𝗛`, `HasGCH`),
  its set-theoretic form `HasSetGCH` and Sierpiński's theorem (`HasSetGCH.hasChoice`), and the three
  cardinal exponentiation laws under GCH,
- the beth hierarchy `beth` ($\beth_\alpha$) via `Recursion.SuccLimit.Blueprint.sUnion`, its
  strict monotonicity under AC, and the characterization `HasGCH V ↔ ∀ α, beth α = aleph α`,
- strong limit cardinals (`IsStrongLimitCardinal`), strongly inaccessible cardinals
  (`IsInaccessible`), and their equivalence with limit / weakly inaccessible cardinals under GCH,
- the Singular Cardinal Hypothesis (`Axiom.singularCardinalHypothesis`, `𝗦𝗖𝗛`, `HasSCH`),
  `GCH → SCH`, and complete cardinal exponentiation under `ZFC + SCH`.

## References

- [Jec03, Chapter 5]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Semisentence blueprints for `card`, `IsCofinalFunction`, and `cofinality` -/

section Blueprints

def IsCardinal.dfn : SetTheorySemisentence 1 :=
  “κ. !IsOrdinal.dfn κ ∧ ∀ α ∈ κ, ¬ !CardEQ.dfn α κ”

def card.dfn : SetTheorySemisentence 2 :=
  f“κ X. (!IsCardinal.dfn κ ∧ !CardEQ.dfn κ X) ∨
    (¬ (∃ μ, !IsCardinal.dfn μ ∧ !CardEQ.dfn μ X) ∧ !isEmpty κ)”

def IsCofinalFunction.dfn : SetTheorySemisentence 3 := f“f α X.
  (f ∈ !function.dfn X α ∧
    ∀ β ∈ α, ∀ γ ∈ α, β ∈ γ → !value.dfn f β ∈ !value.dfn f γ) ∧
  (!range.dfn f ⊆ X ∧ !sUnion.dfn (!range.dfn f) = X)”

def cofinality.dfn : SetTheorySemisentence 2 := f“α X.
  (!IsOrdinal.dfn α ∧ (∃ f, !IsCofinalFunction.dfn f α X) ∧
    ∀ ξ, !IsOrdinal.dfn ξ → (∃ g, !IsCofinalFunction.dfn g ξ X) → α ⊆ ξ) ∨
  (¬ (∃ ξ, !IsOrdinal.dfn ξ ∧ ∃ f, !IsCofinalFunction.dfn f ξ X) ∧ !isEmpty α)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

instance IsCardinal.defined : ℒₛₑₜ-predicate[V] IsCardinal via IsCardinal.dfn :=
  ⟨fun v ↦ by simp [IsCardinal.dfn, IsCardinal]⟩

instance card.defined : ℒₛₑₜ-function₁[V] card via card.dfn :=
  ⟨fun v ↦ by
    simp [card.dfn, card_eq_total_iff, isEmpty_iff_eq_empty]
    simp only [imp_iff_not_or]⟩

instance IsCofinalFunction.defined :
    ℒₛₑₜ-relation₃[V] IsCofinalFunction via IsCofinalFunction.dfn :=
  ⟨fun v ↦ by
    simp [IsCofinalFunction.dfn, IsCofinalFunction, IsStrictIncreasingFunction, IsCofinal]⟩

instance cofinality.defined : ℒₛₑₜ-function₁[V] cofinality via cofinality.dfn :=
  ⟨fun v ↦ by
    simp [cofinality.dfn, cofinality_eq_total_iff, HasCofinalFunction, isEmpty_iff_eq_empty]
    simp only [imp_iff_not_or]⟩

end Blueprints

/-! ### Generalized Continuum Hypothesis (GCH) -/

section GCH

namespace Axiom

/-- Pure membership-language Generalized Continuum Hypothesis: `℘ κ ≋ κ⁺` for every infinite
cardinal `κ`. -/
def generalizedContinuumHypothesis : SetTheorySentence := f“∀ κ,
  (!IsCardinal.dfn κ ∧ !isω ⊆ κ) →
  ∃ θ, !hartogs.dfn θ κ ∧ !CardEQ.dfn (!power.dfn κ) θ”

end Axiom

def GeneralizedContinuumHypothesis : SetTheory := {Axiom.generalizedContinuumHypothesis}

notation "𝗚𝗖𝗛" => GeneralizedContinuumHypothesis

abbrev ZermeloFraenkelGCH : SetTheory := 𝗭𝗙 ∪ 𝗚𝗖𝗛
abbrev ZermeloFraenkelChoiceGCH : SetTheory := 𝗭𝗙𝗖 ∪ 𝗚𝗖𝗛

notation "𝗭𝗙𝗚𝗖𝗛" => ZermeloFraenkelGCH
notation "𝗭𝗙𝗖𝗚𝗖𝗛" => ZermeloFraenkelChoiceGCH

instance : 𝗭𝗙 ⪯ 𝗭𝗙𝗚𝗖𝗛 := inferInstance
instance : 𝗚𝗖𝗛 ⪯ 𝗭𝗙𝗚𝗖𝗛 := inferInstance
instance : 𝗭𝗙𝗖 ⪯ 𝗭𝗙𝗖𝗚𝗖𝗛 := inferInstance
instance : 𝗚𝗖𝗛 ⪯ 𝗭𝗙𝗖𝗚𝗖𝗛 := inferInstance

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Semantic form of GCH on infinite initial ordinals in `ZF`. -/
def HasGCH (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : Prop :=
  ∀ κ : V, IsCardinal κ → (ω : V) ⊆ κ → ℘ κ ≋ hartogs κ

/-- Semantic form of GCH on all infinite sets in `ZF`. -/
def HasSetGCH (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : Prop :=
  ∀ X : V, ¬ IsFinite X → ℘ X ≋ hartogs X

@[simp] lemma models_generalizedContinuumHypothesis_iff :
    V↓[ℒₛₑₜ] ⊧ Axiom.generalizedContinuumHypothesis ↔ HasGCH V := by
  simp [models_iff, Axiom.generalizedContinuumHypothesis, HasGCH]

@[simp] lemma models_GCH_iff : V↓[ℒₛₑₜ] ⊧* 𝗚𝗖𝗛 ↔ HasGCH V := by
  simp [GeneralizedContinuumHypothesis]

lemma models_zfgch_iff : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗚𝗖𝗛 ↔ V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 ∧ HasGCH V := by
  rw [ZermeloFraenkelGCH, Semantics.ModelsSet.union_iff (T := 𝗭𝗙) (U := 𝗚𝗖𝗛), models_GCH_iff]

lemma models_zfcgch_iff : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖𝗚𝗖𝗛 ↔ V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 ∧ HasGCH V := by
  rw [ZermeloFraenkelChoiceGCH, Semantics.ModelsSet.union_iff (T := 𝗭𝗙𝗖) (U := 𝗚𝗖𝗛), models_GCH_iff]

lemma CardEQ.hartogs_eq {X Y : V} (h : X ≋ Y) : hartogs X = hartogs Y :=
  subset_antisymm (hartogs_mono_of_cardLE h.le) (hartogs_mono_of_cardLE h.ge)

lemma card_eq_of_cardinal_equinumerous {X κ : V} (hκ : IsCardinal κ) (h : X ≋ κ) :
    card X = κ :=
  ((card_eq_iff ⟨κ, hκ, h.symm⟩).mpr ⟨hκ, h.symm⟩).symm

theorem HasChoice.gch_iff_setGCH (hAC : HasChoice V) : HasGCH V ↔ HasSetGCH V := by
  constructor
  · intro hG X hInf
    have hX := hAC.card_spec X
    have hPow : ℘ X ≋ ℘ (card X) := ⟨hX.2.ge.power, hX.2.le.power⟩
    have h := hPow.trans (hG _ hX.1 (hAC.omega_subset_card_of_infinite hInf))
    rwa [hX.2.hartogs_eq] at h
  · intro hG κ _ hInf
    exact hG κ fun hFin ↦ hFin.not_cardLE_of_omega_subset hInf (CardLE.refl κ)

lemma HasGCH.two_power (hG : HasGCH V) {κ : V} (hκ : IsCardinal κ) (hInf : (ω : V) ⊆ κ) :
    (2 : V) ^ κ ≋ hartogs κ := (two_pow_cardEQ_power κ).trans (hG κ hκ hInf)

/-- **Sierpiński's theorem**: GCH on all infinite sets implies AC in `ZF`. -/
theorem HasSetGCH.hasChoice (hG : HasSetGCH V) : HasChoice V := by
  apply HasWellOrdering.hasChoice
  intro X
  by_cases hFin : IsFinite X
  · obtain ⟨n, hn, hXn⟩ := hFin
    exact isWellOrderable_of_cardLE_ordinal (IsOrdinal.of_mem hn) hXn.le
  · exact isWellOrderable_of_cardLE_ordinal (hartogs_isOrdinal X)
      ((cardLT_power X).1.trans (hG X hFin).le)

theorem hasSetGCH_iff_choice_and_gch : HasSetGCH V ↔ HasChoice V ∧ HasGCH V :=
  ⟨fun h ↦ ⟨h.hasChoice, h.hasChoice.gch_iff_setGCH.mpr h⟩,
   fun ⟨hAC, hG⟩ ↦ hAC.gch_iff_setGCH.mp hG⟩

theorem HasGCH.power_of_base_le (hG : HasGCH V) {κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hωκ : (ω : V) ⊆ κ) (hκμ : κ ⊆ μ) :
    κ ^ μ ≋ hartogs μ := by
  have h2κ : (2 : V) ⊆ κ := subset_trans
    ((inferInstance : IsOrdinal (ω : V)).transitive _ two_mem_ω) hωκ
  exact (cardinal_function_cardEQ_two_pow_of_le hκ hμ h2κ hκμ (Or.inl hωκ)).trans
    (hG.two_power hμ (subset_trans hωκ hκμ))

lemma infinite_base_cardLE_power {κ μ : V} (hωκ : (ω : V) ⊆ κ) (hωμ : (ω : V) ⊆ μ) :
    κ ≤# κ ^ μ := (base_cardLE_function_one κ).trans
  (function_cardLE_of_domain_subset ⟨0, hωκ _ zero_mem_ω⟩
    (subset_trans ((inferInstance : IsOrdinal (ω : V)).transitive _ one_mem_ω) hωμ))

theorem HasGCH.power_of_cofinality_le (hG : HasGCH V) (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (_hμ : IsCardinal μ) (hωκ : (ω : V) ⊆ κ)
    (hμκ : μ ∈ κ) (hCof : cofinality κ ⊆ μ) : κ ^ μ ≋ hartogs κ := by
  have hUpper := (function_cardLE_two_pow_base hκ hωκ (hκ.1.transitive _ hμκ)).trans
    (hG.two_power hκ hωκ).le
  have hNo : ¬ κ ^ μ ≤# κ := fun h ↦
    not_cardLE_power_cofinality hκ hωκ
      ((function_cardLE_of_domain_subset ⟨0, hωκ _ zero_mem_ω⟩ hCof).trans h)
  have hC := hAC.card_spec (κ ^ μ)
  have hSucc := hartogs_least κ (card (κ ^ μ)) hC.1.1 (fun h ↦ hNo (hC.2.ge.trans h))
  exact ⟨hUpper, (cardLE_of_subset hSucc).trans hC.2.le⟩

lemma HasGCH.smaller_base_power_cardLE (hG : HasGCH V) (hAC : HasChoice V) {α κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hακ : α ∈ κ) (hμκ : μ ∈ κ) : α ^ μ ≤# κ := by
  have hα := hAC.card_spec α
  have hcακ : card α ∈ κ := card_mem_of_mem_of_isCardinal hκ (hκ.1.of_mem hακ) hακ
  have hBound : ∀ ν : V, IsCardinal ν → (ω : V) ⊆ ν → ν ∈ κ →
      card α ⊆ ν → μ ⊆ ν → α ^ μ ≤# κ := fun ν hν hων hνκ hcαν hμν ↦
    (hα.2.ge.function_base μ).trans
      ((function_cardLE_two_pow_of_subsets hν hων hcαν hμν).trans
        ((hG.two_power hν hων).le.trans (cardLE_of_subset
          (hartogs_least_cardinal_above hν hκ hνκ))))
  have : IsOrdinal (card α) := hα.1.1
  have : IsOrdinal μ := hμ.1
  rcases IsOrdinal.subset_or_supset (card α) μ with hαμ | hμα
  · exact hBound μ hμ hωμ hμκ hαμ (subset_refl μ)
  · exact hBound (card α) hα.1 (subset_trans hωμ hμα) hcακ (subset_refl _) hμα

theorem HasGCH.power_of_lt_cofinality (hG : HasGCH V) (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hωκ : (ω : V) ⊆ κ) (hωμ : (ω : V) ⊆ μ)
    (hμCof : μ ∈ cofinality κ) : κ ^ μ ≋ κ := by
  have hμκ := cofinality_subset (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ) μ hμCof
  have hFdef : ℒₛₑₜ-function₁[V] (fun α ↦ α ^ μ) := by zdef
  let R := repl (fun α ↦ α ^ μ) hFdef κ
  have hRκ : R ≤# κ := by
    let F := graphOfDefinable κ R (fun α ↦ α ^ μ) hFdef
    have hF : F ∈ R ^ κ := graphOfDefinable_mem_function _
      (fun α hα ↦ (repl_spec hFdef).mpr ⟨α, hα, rfl⟩)
    refine hAC.cardLE_of_surjective hF (subset_antisymm (range_subset_of_mem_function hF) ?_)
    intro P hP
    obtain ⟨α, hα, rfl⟩ := (repl_spec hFdef).mp hP
    exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hα, hP, rfl⟩)
  have hSub : κ ^ μ ⊆ ⋃ˢ R := fun f hf ↦ by
    obtain ⟨α, hα, hfα⟩ := function_mem_smaller_base_of_lt_cofinality hκ hωκ hμCof hf
    exact mem_sUnion_iff.mpr ⟨α ^ μ, (repl_spec hFdef).mpr ⟨α, hα, rfl⟩, hfα⟩
  refine ⟨(cardLE_of_subset hSub).trans (hAC.sUnion_cardLE_of_bound hκ hωκ hRκ fun P hP ↦ ?_),
    infinite_base_cardLE_power hωκ hωμ⟩
  obtain ⟨α, hα, rfl⟩ := (repl_spec hFdef).mp hP
  exact hG.smaller_base_power_cardLE hAC hκ hμ hωμ hα hμκ

section GCHModels

variable [V↓[ℒₛₑₜ] ⊧* 𝗚𝗖𝗛]

theorem gch_card_power_of_base_le {κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hωκ : (ω : V) ⊆ κ) (hκμ : κ ⊆ μ) :
    card (κ ^ μ) = hartogs μ :=
  card_eq_of_cardinal_equinumerous (hartogs_isCardinal μ)
    ((models_GCH_iff.mp inferInstance).power_of_base_le hκ hμ hωκ hκμ)

variable [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖]

theorem gch_card_power_of_cofinality_le {κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hωκ : (ω : V) ⊆ κ)
    (hμκ : μ ∈ κ) (hCof : cofinality κ ⊆ μ) : card (κ ^ μ) = hartogs κ :=
  card_eq_of_cardinal_equinumerous (hartogs_isCardinal κ)
    ((models_GCH_iff.mp inferInstance).power_of_cofinality_le
      hasChoice_of_models_ac hκ hμ hωκ hμκ hCof)

theorem gch_card_power_of_lt_cofinality {κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hωκ : (ω : V) ⊆ κ) (hωμ : (ω : V) ⊆ μ)
    (hμCof : μ ∈ cofinality κ) : card (κ ^ μ) = κ :=
  card_eq_of_cardinal_equinumerous hκ
    ((models_GCH_iff.mp inferInstance).power_of_lt_cofinality
      hasChoice_of_models_ac hκ hμ hωκ hωμ hμCof)

end GCHModels

end GCH

/-! ### The beth hierarchy `beth` -/

section Beth

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Blueprint for the beth hierarchy: `ℶ_0 = ω`, `ℶ_{α+1} = card (℘ ℶ_α)`,
`ℶ_λ = ⋃_{δ < λ} ℶ_δ`. -/
def bethBlueprint : Recursion.SuccLimit.Blueprint 0 :=
  .sUnion isω f“y prev β. !card.dfn y (!power.dfn prev)”

noncomputable def bethConstruction : Recursion.SuccLimit.Construction V bethBlueprint where
  zero _ := ω
  succ _ _ prev := card (℘ prev)
  limit _ f := ⋃ˢ range f
  zero_defined := .mk fun v ↦ by simp [bethBlueprint, Recursion.SuccLimit.Blueprint.sUnion, isω, ω]
  succ_defined := .mk fun v ↦ by
    simp [bethBlueprint, Recursion.SuccLimit.Blueprint.sUnion]
  limit_defined := .mk fun v ↦ by
    simp [bethBlueprint, Recursion.SuccLimit.Blueprint.sUnion]

/-- The `α`-th beth number `ℶ_α` (or `∅` if `¬IsOrdinal α`). -/
noncomputable def beth (α : V) : V :=
  bethConstruction.result ![] α

def beth.dfn : SetTheorySemisentence 2 := bethBlueprint.resultDef

instance beth.defined : ℒₛₑₜ-function₁[V] beth via beth.dfn := .mk fun v ↦ by
  simpa [beth, beth.dfn, Matrix.empty_eq] using bethConstruction.result_defined.iff v

instance beth.definable : ℒₛₑₜ-function₁[V] beth := beth.defined.to_definable

@[simp] lemma beth_empty : beth (∅ : V) = ω :=
  bethConstruction.result_empty ![]

@[simp] lemma beth_zero : beth (0 : V) = ω := by
  rw [zero_def, beth_empty]

@[simp] lemma beth_succ (α : V) [IsOrdinal α] : beth (succ α) = card (℘ beth α) :=
  bethConstruction.result_succ ![] α

lemma beth_limit {γ : V} (hγ : IsLimitOrdinal γ) :
    beth γ = ⋃ˢ repl beth beth.definable γ :=
  bethConstruction.result_limit_sUnion ![] (fun _ ↦ rfl) hγ

lemma mem_beth_limit_iff {γ x : V} (hγ : IsLimitOrdinal γ) :
    x ∈ beth γ ↔ ∃ δ ∈ γ, x ∈ beth δ := by
  simpa [beth] using bethConstruction.mem_result_limit_sUnion_iff ![] (fun _ ↦ rfl) hγ (x := x)

lemma beth_succ_cardEQ_of_exists {α : V} [IsOrdinal α]
    (h : ∃ κ, IsCardinal κ ∧ κ ≋ ℘ beth α) : beth (succ α) ≋ ℘ beth α := by
  rw [beth_succ]; exact card_cardEQ h

lemma HasChoice.beth_succ_cardEQ (hAC : HasChoice V) {α : V} [IsOrdinal α] :
    beth (succ α) ≋ ℘ beth α :=
  beth_succ_cardEQ_of_exists (hAC.exists_isCardinal_cardEQ _)

lemma HasChoice.beth_succ_cardEQ_two_power (hAC : HasChoice V) {α : V} [IsOrdinal α] :
    beth (succ α) ≋ (2 : V) ^ beth α :=
  (hAC.beth_succ_cardEQ (α := α)).trans (two_pow_cardEQ_power _).symm

lemma HasChoice.beth_isCardinal (hAC : HasChoice V) {α : V} [hα : IsOrdinal α] :
    IsCardinal (beth α) := by
  suffices ∀ γ : Ordinal V, IsCardinal (beth γ.val) from this ⟨α, hα⟩
  apply transfinite_induction_cases (fun γ ↦ IsCardinal (beth γ)) (by zdef)
  · rw [beth_empty]; exact isCardinal_ω
  · intro γ _; rw [Ordinal.succ_val, beth_succ]; exact (hAC.card_spec _).1
  · intro γ hlim ih
    rw [beth_limit hlim]
    refine isCardinal_sUnion fun κ hκ ↦ ?_
    obtain ⟨δ, hδγ, rfl⟩ := (repl_spec beth.definable).mp hκ
    exact ih ⟨δ, γ.ordinal.of_mem hδγ⟩ hδγ

lemma HasChoice.beth_mem_succ (hAC : HasChoice V) {α : V} [IsOrdinal α] :
    beth α ∈ beth (succ α) := by
  apply (cardLT_iff_mem_of_isCardinal hAC.beth_isCardinal
    (hAC.beth_isCardinal (α := succ α))).mp
  have he := hAC.beth_succ_cardEQ (α := α)
  exact ⟨(cardLT_power _).1.trans he.ge, fun h ↦ (cardLT_power _).2 (he.ge.trans h)⟩

lemma HasChoice.beth_strictMono (hAC : HasChoice V) {β α : V} [hα : IsOrdinal α] (hb : β ∈ α) :
    beth β ∈ beth α := by
  suffices ∀ γ : Ordinal V, ∀ ξ ∈ γ.val, beth ξ ∈ beth γ.val from this ⟨α, hα⟩ β hb
  apply transfinite_induction_cases (fun γ ↦ ∀ ξ ∈ γ, beth ξ ∈ beth γ) (by zdef)
  · simp
  · intro γ ih ξ hξ
    rw [Ordinal.succ_val]
    have hself := hAC.beth_mem_succ (α := γ.val)
    rcases mem_succ_iff.mp hξ with rfl | hξγ
    · exact hself
    · exact (hAC.beth_isCardinal (α := succ γ.val)).1.transitive _ hself _ (ih ξ hξγ)
  · intro γ hlim ih ξ hξ
    have : IsOrdinal ξ := γ.ordinal.of_mem hξ
    exact (mem_beth_limit_iff hlim).mpr ⟨succ ξ, hlim.succ_mem hξ, hAC.beth_mem_succ⟩

lemma HasChoice.omega_subset_beth (hAC : HasChoice V) {α : V} [hα : IsOrdinal α] :
    (ω : V) ⊆ beth α := by
  rcases IsOrdinal.mem_trichotomy (0 : V) α with hp | hz | hn
  · have hm : (ω : V) ∈ beth α := by simpa using hAC.beth_strictMono hp
    exact (hAC.beth_isCardinal (α := α)).1.transitive _ hm
  · rw [← hz, beth_zero]
  · rw [zero_def] at hn; exact (not_mem_empty hn).elim

lemma HasGCH.beth_eq_aleph (hG : HasGCH V) {α : V} [hα : IsOrdinal α] :
    beth α = aleph α := by
  suffices ∀ γ : Ordinal V, beth γ.val = aleph γ.val from this ⟨α, hα⟩
  apply transfinite_induction_cases (fun γ ↦ beth γ = aleph γ) (by zdef)
  · rw [beth_empty, aleph_empty]
  · intro γ ih
    rw [Ordinal.succ_val, beth_succ, aleph_succ, ih]
    exact card_eq_of_cardinal_equinumerous (hartogs_isCardinal _)
      (hG _ aleph_isCardinal (omega_subset_aleph γ.ordinal))
  · intro γ hlim ih
    ext x
    rw [mem_beth_limit_iff hlim, mem_aleph_limit_iff hlim]
    constructor <;> rintro ⟨δ, hδγ, hx⟩
    · exact ⟨δ, hδγ, ih ⟨δ, γ.ordinal.of_mem hδγ⟩ hδγ ▸ hx⟩
    · exact ⟨δ, hδγ, (ih ⟨δ, γ.ordinal.of_mem hδγ⟩ hδγ).symm ▸ hx⟩

/-- Equality `ℶ_α = ℵ_α` for all ordinals `α` characterizes GCH in `ZF`. -/
theorem hasGCH_iff_beth_eq_aleph :
    HasGCH V ↔ ∀ α : V, [IsOrdinal α] → beth α = aleph α := by
  constructor
  · intro hG α _; exact hG.beth_eq_aleph
  · intro he κ hκ hω
    obtain ⟨α, rfl, _⟩ := existsUnique_aleph_eq_of_isCardinal_of_ω_subset hκ hω
    have : IsOrdinal α.val := α.ordinal
    have hs := he (succ α.val)
    rw [beth_succ, aleph_succ, he α.val] at hs
    rcases (card_eq_total_iff (℘ aleph α.val) (hartogs (aleph α.val))).mp hs.symm with h | h
    · exact h.2.symm
    · have hm := self_mem_hartogs_of_isOrdinal (aleph_isOrdinal (α := α.val))
      rw [h.2] at hm
      exact (not_mem_empty hm).elim

lemma HasGCH.beth_isCardinal (hG : HasGCH V) {α : V} [IsOrdinal α] : IsCardinal (beth α) := by
  rw [hG.beth_eq_aleph]; exact aleph_isCardinal

lemma HasGCH.beth_succ_cardEQ (hG : HasGCH V) {α : V} [hα : IsOrdinal α] :
    beth (succ α) ≋ ℘ beth α := by
  rw [hG.beth_eq_aleph (α := succ α), hG.beth_eq_aleph (α := α), aleph_succ]
  exact (hG _ aleph_isCardinal (omega_subset_aleph hα)).symm

theorem models_GCH_iff_beth_eq_aleph :
    V↓[ℒₛₑₜ] ⊧* 𝗚𝗖𝗛 ↔ ∀ α : V, [IsOrdinal α] → beth α = aleph α :=
  models_GCH_iff.trans hasGCH_iff_beth_eq_aleph

end Beth

/-! ### Strong limit and strongly inaccessible cardinals -/

section StrongLimit

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `κ` is a strong limit cardinal if it is infinite and `2 ^ μ <# κ` for every cardinal `μ < κ`. -/
def IsStrongLimitCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ⊆ κ ∧ ∀ μ ∈ κ, IsCardinal μ → (2 : V) ^ μ <# κ

instance IsStrongLimitCardinal.definable : ℒₛₑₜ-predicate[V] IsStrongLimitCardinal := by
  unfold IsStrongLimitCardinal; zdef

/-- `κ` is strongly inaccessible if it is an uncountable regular strong limit cardinal. -/
def IsInaccessible (κ : V) : Prop :=
  IsStrongLimitCardinal κ ∧ IsRegular κ ∧ κ ≠ ω

instance IsInaccessible.definable : ℒₛₑₜ-predicate[V] IsInaccessible := by
  unfold IsInaccessible; zdef

theorem IsInaccessible.omega_mem {κ : V} (h : IsInaccessible κ) : (ω : V) ∈ κ := by
  have : IsOrdinal κ := h.1.1.1
  rcases IsOrdinal.subset_iff.mp h.1.2.1 with he | hm
  · exact (h.2.2 he.symm).elim
  · exact hm

lemma IsFinite.cardLT_of_omega_subset {X κ : V} (hX : IsFinite X)
    (hωκ : (ω : V) ⊆ κ) : X <# κ := by
  obtain ⟨n, hn, he⟩ := hX
  exact ⟨he.le.trans (cardLE_of_subset (subset_trans (isCardinal_ω.1.transitive _ hn) hωκ)),
    (show IsFinite X from ⟨n, hn, he⟩).not_cardLE_of_omega_subset hωκ⟩

theorem isStrongLimitCardinal_omega : IsStrongLimitCardinal (ω : V) :=
  ⟨isCardinal_ω, subset_refl _, fun _ hμ _ ↦ by
    have h2Fin : IsFinite (2 : V) := ⟨2, two_mem_ω, CardEQ.refl _⟩
    exact (h2Fin.function_nat hμ).cardLT_of_omega_subset (subset_refl _)⟩

theorem IsStrongLimitCardinal.ne_hartogs_of_isCardinal {κ ν : V}
    (hκ : IsStrongLimitCardinal κ) (hν : IsCardinal ν) : κ ≠ hartogs ν := fun he ↦ by
  have hνκ : ν ∈ κ := he ▸ self_mem_hartogs_of_isOrdinal hν.1
  have hs := hκ.2.2 ν hνκ hν
  have hr := card_spec (exists_isCardinal_cardEQ_of_cardLE hs.1 ⟨κ, hκ.1, CardEQ.refl κ⟩)
  have hm : card ((2 : V) ^ ν) ∈ κ :=
    (cardLT_iff_mem_of_isCardinal hr.1 hκ.1).mp ⟨hr.2.le.trans hs.1, fun h ↦ hs.2 (h.trans hr.2.le)⟩
  rw [he] at hm
  exact (cardLT_power ν).2
    ((two_pow_cardEQ_power ν).ge.trans (hr.2.ge.trans (cardLE_of_mem_hartogs hm)))

theorem HasChoice.strongLimit_isLimitCardinal (hAC : HasChoice V) {κ : V}
    (hκ : IsStrongLimitCardinal κ) : IsLimitCardinal κ :=
  ⟨hκ.1, hκ.2.1, fun ⟨X, he⟩ ↦
    hκ.ne_hartogs_of_isCardinal (hAC.card_spec X).1 (he.trans (hAC.card_spec X).2.hartogs_eq.symm)⟩

private lemma ordinal_finite_or_omega_subset {α : V} (hα : IsOrdinal α) :
    α ∈ (ω : V) ∨ (ω : V) ⊆ α := by
  have := hα
  rcases IsOrdinal.mem_trichotomy α (ω : V) with hf | he | hi
  · exact Or.inl hf
  · exact Or.inr (he ▸ subset_refl _)
  · exact Or.inr (hα.transitive _ hi)

theorem HasGCH.limit_isStrongLimitCardinal (hG : HasGCH V) {κ : V}
    (hκ : IsLimitCardinal κ) : IsStrongLimitCardinal κ := by
  refine ⟨hκ.1, hκ.2.1, fun μ hμκ hμ ↦ ?_⟩
  rcases ordinal_finite_or_omega_subset hμ.1 with hf | hi
  · have h2Fin : IsFinite (2 : V) := ⟨2, two_mem_ω, CardEQ.refl _⟩
    exact (h2Fin.function_nat hf).cardLT_of_omega_subset hκ.2.1
  · have he := hG.two_power hμ hi
    have hs := (cardLT_iff_mem_of_isCardinal (hartogs_isCardinal μ) hκ.1).mpr (hκ.hartogs_mem hμκ)
    exact ⟨he.le.trans hs.1, fun h ↦ hs.2 (h.trans he.le)⟩

theorem IsStrongLimitCardinal.power_cardLT {κ α β : V}
    (hκ : IsStrongLimitCardinal κ) (hα : IsCardinal α) (hακ : α ∈ κ)
    (hβ : IsCardinal β) (hβκ : β ∈ κ) : α ^ β <# κ := by
  have hInfinite (hi : (ω : V) ⊆ α ∨ (ω : V) ⊆ β) : α ^ β <# κ := by
    have := hα.1
    have := hβ.1
    rcases IsOrdinal.subset_or_supset α β with hab | hba
    · have hb : (ω : V) ⊆ β := hi.elim (fun h ↦ subset_trans h hab) id
      have hu := function_cardLE_two_pow_of_subsets hβ hb hab (subset_refl β)
      have hs := hκ.2.2 β hβκ hβ
      exact ⟨hu.trans hs.1, fun h ↦ hs.2 (h.trans hu)⟩
    · have ha : (ω : V) ⊆ α := hi.elim id (fun h ↦ subset_trans h hba)
      have hu := function_cardLE_two_pow_base hα ha hba
      have hs := hκ.2.2 α hακ hα
      exact ⟨hu.trans hs.1, fun h ↦ hs.2 (h.trans hu)⟩
  rcases ordinal_finite_or_omega_subset hα.1 with hfα | hiα
  · rcases ordinal_finite_or_omega_subset hβ.1 with hfβ | hiβ
    · have hαFin : IsFinite α := ⟨α, hfα, CardEQ.refl _⟩
      exact (hαFin.function_nat hfβ).cardLT_of_omega_subset hκ.2.1
    · exact hInfinite (Or.inr hiβ)
  · exact hInfinite (Or.inl hiα)

theorem HasChoice.strongLimit_powerBelow_eq (hAC : HasChoice V) {κ : V}
    (hκ : IsStrongLimitCardinal κ) : cardinalPowerBelow (2 : V) κ = κ := by
  apply subset_antisymm
  · exact cardinalPowerBelow_subset fun μ hμκ hμ ↦
      (cardLE_iff_subset_of_isCardinal (hAC.card_spec _).1 hκ.1).mp
        ((hAC.card_spec _).2.le.trans (hκ.2.2 μ hμκ hμ).1)
  · intro x hx
    have hν := hartogs_isCardinal x
    have hνκ := (hAC.strongLimit_isLimitCardinal hκ).hartogs_mem hx
    have hs : hartogs x ≤# cardinalPowerBelow (2 : V) κ :=
      (cardLT_power (hartogs x)).1.trans ((two_pow_cardEQ_power (hartogs x)).ge.trans
        ((hAC.card_spec _).2.ge.trans (cardLE_of_subset (power_subset_cardinalPowerBelow hν hνκ))))
    exact (cardLE_iff_subset_of_isCardinal hν (hAC.cardinalPowerBelow_isCardinal _ _)).mp hs
      x (self_mem_hartogs_of_isOrdinal (hκ.1.1.of_mem hx))

theorem HasChoice.strongLimit_two_power_cardEQ (hAC : HasChoice V) {κ : V}
    (hκ : IsStrongLimitCardinal κ) : (2 : V) ^ κ ≋ κ ^ cofinality κ := by
  have h := hAC.power_cardEQ_powerBelow_cofinality (X := (2 : V)) ⟨0, by simp⟩ hκ.1 hκ.2.1
  rwa [hAC.strongLimit_powerBelow_eq hκ] at h

theorem HasChoice.strongLimit_card_two_power_eq_gimel (hAC : HasChoice V) {κ : V}
    (hκ : IsStrongLimitCardinal κ) : card ((2 : V) ^ κ) = gimel κ :=
  hAC.card_eq_of_cardEQ (hAC.strongLimit_two_power_cardEQ hκ)

theorem IsInaccessible.isWeaklyInaccessible {κ : V} (hκ : IsInaccessible κ)
    (hAC : HasChoice V) : IsWeaklyInaccessible κ :=
  ⟨hAC.strongLimit_isLimitCardinal hκ.1, hκ.2.1, hκ.2.2⟩

theorem HasGCH.weaklyInaccessible_isInaccessible (hG : HasGCH V) {κ : V}
    (hκ : IsWeaklyInaccessible κ) : IsInaccessible κ :=
  ⟨hG.limit_isStrongLimitCardinal hκ.1, hκ.2.1, hκ.2.2⟩

theorem HasGCH.strongLimit_iff_limit (hG : HasGCH V) (hAC : HasChoice V) {κ : V} :
    IsStrongLimitCardinal κ ↔ IsLimitCardinal κ :=
  ⟨hAC.strongLimit_isLimitCardinal, hG.limit_isStrongLimitCardinal⟩

theorem HasGCH.inaccessible_iff_weaklyInaccessible (hG : HasGCH V)
    (hAC : HasChoice V) {κ : V} : IsInaccessible κ ↔ IsWeaklyInaccessible κ :=
  ⟨fun h ↦ h.isWeaklyInaccessible hAC, hG.weaklyInaccessible_isInaccessible⟩

@[simp] theorem not_isInaccessible_omega : ¬ IsInaccessible (ω : V) := fun h ↦ h.2.2 rfl

@[simp] theorem not_isWeaklyInaccessible_omega : ¬ IsWeaklyInaccessible (ω : V) :=
  fun h ↦ h.2.2 rfl

section ZFC

variable [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖]

theorem IsStrongLimitCardinal.isLimitCardinal {κ : V} (hκ : IsStrongLimitCardinal κ) :
    IsLimitCardinal κ := hasChoice_of_models_ac.strongLimit_isLimitCardinal hκ

theorem IsStrongLimitCardinal.powerBelow_eq {κ : V} (hκ : IsStrongLimitCardinal κ) :
    cardinalPowerBelow (2 : V) κ = κ := hasChoice_of_models_ac.strongLimit_powerBelow_eq hκ

theorem IsStrongLimitCardinal.two_power_cardEQ {κ : V} (hκ : IsStrongLimitCardinal κ) :
    (2 : V) ^ κ ≋ κ ^ cofinality κ := hasChoice_of_models_ac.strongLimit_two_power_cardEQ hκ

theorem IsStrongLimitCardinal.card_two_power_eq_gimel {κ : V} (hκ : IsStrongLimitCardinal κ) :
    card ((2 : V) ^ κ) = gimel κ := hasChoice_of_models_ac.strongLimit_card_two_power_eq_gimel hκ

theorem inaccessible_implies_weaklyInaccessible {κ : V} (hκ : IsInaccessible κ) :
    IsWeaklyInaccessible κ := hκ.isWeaklyInaccessible hasChoice_of_models_ac

variable [V↓[ℒₛₑₜ] ⊧* 𝗚𝗖𝗛]

theorem strongLimit_iff_limit {κ : V} : IsStrongLimitCardinal κ ↔ IsLimitCardinal κ :=
  (models_GCH_iff.mp inferInstance).strongLimit_iff_limit hasChoice_of_models_ac

theorem inaccessible_iff_weaklyInaccessible {κ : V} :
    IsInaccessible κ ↔ IsWeaklyInaccessible κ :=
  (models_GCH_iff.mp inferInstance).inaccessible_iff_weaklyInaccessible hasChoice_of_models_ac

end ZFC

end StrongLimit

/-! ### Singular Cardinal Hypothesis (SCH) -/

section SCH

namespace Axiom

/-- Singular Cardinal Hypothesis in `ℒₛₑₜ`: for every infinite cardinal `κ` with
`2 ^ cf κ <# κ`, `κ ^ cf κ ≋ κ⁺`. -/
def singularCardinalHypothesis : SetTheorySentence := f“∀ κ,
  (!IsCardinal.dfn κ ∧ !isω ⊆ κ) →
  !CardLT.dfn (!power.dfn (!cofinality.dfn κ)) κ →
  ∃ θ, !hartogs.dfn θ κ ∧ !CardEQ.dfn (!function.dfn κ (!cofinality.dfn κ)) θ”

end Axiom

def SingularCardinalHypothesis : SetTheory := {Axiom.singularCardinalHypothesis}

notation "𝗦𝗖𝗛" => SingularCardinalHypothesis

abbrev ZermeloFraenkelSCH : SetTheory := 𝗭𝗙 ∪ 𝗦𝗖𝗛
abbrev ZermeloFraenkelChoiceSCH : SetTheory := 𝗭𝗙𝗖 ∪ 𝗦𝗖𝗛

notation "𝗭𝗙𝗦𝗖𝗛" => ZermeloFraenkelSCH
notation "𝗭𝗙𝗖𝗦𝗖𝗛" => ZermeloFraenkelChoiceSCH

instance : 𝗭𝗙 ⪯ 𝗭𝗙𝗦𝗖𝗛 := inferInstance
instance : 𝗦𝗖𝗛 ⪯ 𝗭𝗙𝗦𝗖𝗛 := inferInstance
instance : 𝗭𝗙𝗖 ⪯ 𝗭𝗙𝗖𝗦𝗖𝗛 := inferInstance
instance : 𝗦𝗖𝗛 ⪯ 𝗭𝗙𝗖𝗦𝗖𝗛 := inferInstance

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Semantic form of SCH on infinite initial ordinals in `ZF`. -/
def HasSCH (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : Prop :=
  ∀ κ : V, IsCardinal κ → (ω : V) ⊆ κ →
    ℘ (cofinality κ) <# κ → κ ^ cofinality κ ≋ hartogs κ

@[simp] lemma models_singularCardinalHypothesis_iff :
    V↓[ℒₛₑₜ] ⊧ Axiom.singularCardinalHypothesis ↔ HasSCH V := by
  simp [models_iff, Axiom.singularCardinalHypothesis, HasSCH]

@[simp] lemma models_SCH_iff : V↓[ℒₛₑₜ] ⊧* 𝗦𝗖𝗛 ↔ HasSCH V := by
  simp [SingularCardinalHypothesis]

lemma models_zfsch_iff : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗦𝗖𝗛 ↔ V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 ∧ HasSCH V := by
  rw [ZermeloFraenkelSCH, Semantics.ModelsSet.union_iff (T := 𝗭𝗙) (U := 𝗦𝗖𝗛), models_SCH_iff]

lemma models_zfcsch_iff : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖𝗦𝗖𝗛 ↔ V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 ∧ HasSCH V := by
  rw [ZermeloFraenkelChoiceSCH, Semantics.ModelsSet.union_iff (T := 𝗭𝗙𝗖) (U := 𝗦𝗖𝗛), models_SCH_iff]

lemma binary_power_cardLT_iff_power {μ κ : V} : (2 : V) ^ μ <# κ ↔ ℘ μ <# κ :=
  let he := two_pow_cardEQ_power μ
  ⟨fun h ↦ ⟨he.ge.trans h.1, fun hr ↦ h.2 (hr.trans he.ge)⟩,
   fun h ↦ ⟨he.le.trans h.1, fun hr ↦ h.2 (hr.trans he.le)⟩⟩

lemma exponent_mem_of_binary_power_cardLT {μ κ : V} (hμ : IsCardinal μ)
    (hκ : IsCardinal κ) (h : (2 : V) ^ μ <# κ) : μ ∈ κ :=
  let hi := (cardLT_power μ).1.trans (two_pow_cardEQ_power μ).ge
  (cardLT_iff_mem_of_isCardinal hμ hκ).mp ⟨hi.trans h.1, fun hr ↦ h.2 (hr.trans hi)⟩

theorem HasSCH.power_cofinality (hS : HasSCH V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (h : (2 : V) ^ cofinality κ <# κ) :
    κ ^ cofinality κ ≋ hartogs κ := hS κ hκ hωκ (binary_power_cardLT_iff_power.mp h)

theorem hasSCH_iff_binary_power : HasSCH V ↔
    ∀ κ : V, IsCardinal κ → (ω : V) ⊆ κ →
      (2 : V) ^ cofinality κ <# κ → κ ^ cofinality κ ≋ hartogs κ :=
  ⟨fun h _ hκ hωκ hs ↦ h.power_cofinality hκ hωκ hs,
   fun h κ hκ hωκ hs ↦ h κ hκ hωκ (binary_power_cardLT_iff_power.mpr hs)⟩

theorem HasSCH.gimel_eq (hS : HasSCH V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (h : (2 : V) ^ cofinality κ <# κ) :
    gimel κ = hartogs κ :=
  card_eq_of_cardinal_equinumerous (hartogs_isCardinal κ) (hS.power_cofinality hκ hωκ h)

theorem HasGCH.hasSCH (hG : HasGCH V) (hAC : HasChoice V) : HasSCH V := fun _ hκ hωκ hs ↦
  let hC := cofinality_isCardinal (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ)
  hG.power_of_cofinality_le hAC hκ hC hωκ
    (exponent_mem_of_binary_power_cardLT hC hκ (binary_power_cardLT_iff_power.mpr hs))
    (subset_refl _)

theorem HasSCH.card_two_power_eq_hartogs_powerBelow_of_no_plateau
    (hS : HasSCH V) (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ)
    (hNo : ¬ HasPowerPlateauBelow (2 : V) κ) :
    card ((2 : V) ^ κ) = hartogs (cardinalPowerBelow (2 : V) κ) := by
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hC := cofinality_isCardinal hLim
  have hωC := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal hLim)
  have hBelow := hAC.cardinalPowerBelow_isCardinal (2 : V) κ
  have hm := hAC.power_mem_powerBelow_of_no_plateau (X := (2 : V)) ⟨0, by simp⟩ hC hSing hNo
  have hRep := hAC.card_spec ((2 : V) ^ cofinality κ)
  have hLt := (cardLT_iff_mem_of_isCardinal hRep.1 hBelow).mpr hm
  have hs : (2 : V) ^ cofinality κ <# cardinalPowerBelow (2 : V) κ :=
    ⟨hRep.2.ge.trans hLt.1, fun h ↦ hLt.2 (h.trans hRep.2.ge)⟩
  have hωBelow : (ω : V) ⊆ cardinalPowerBelow (2 : V) κ :=
    subset_trans hωC ((cardLE_iff_subset_of_isCardinal hC hBelow).mp
      ((cardLT_power _).1.trans ((two_pow_cardEQ_power _).ge.trans hs.1)))
  have hCeq := hAC.cofinality_powerBelow_of_no_plateau (X := (2 : V)) ⟨0, by simp⟩ hκ hωκ hNo
  rw [hAC.card_power_eq_gimel_powerBelow_of_no_plateau ⟨0, by simp⟩ hκ hωκ hNo]
  apply hS.gimel_eq hBelow hωBelow
  rwa [hCeq]

theorem HasSCH.card_two_power_singular_cases (hS : HasSCH V) (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ) :
    (HasPowerPlateauBelow (2 : V) κ ∧ card ((2 : V) ^ κ) = cardinalPowerBelow (2 : V) κ) ∨
    (¬ HasPowerPlateauBelow (2 : V) κ ∧
      card ((2 : V) ^ κ) = hartogs (cardinalPowerBelow (2 : V) κ)) := by
  by_cases hp : HasPowerPlateauBelow (2 : V) κ
  · exact Or.inl ⟨hp, hAC.card_two_power_eq_powerBelow_of_singular_plateau hκ hωκ hSing hp⟩
  · exact Or.inr ⟨hp, hS.card_two_power_eq_hartogs_powerBelow_of_no_plateau hAC hκ hωκ hSing hp⟩

theorem HasSCH.power_eq_hartogs_of_ne_base (hS : HasSCH V) (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hBound : (2 : V) ^ μ <# κ) (hNotBase : card (κ ^ μ) ≠ κ) :
    cofinality κ ⊆ μ ∧ card (κ ^ μ) = hartogs κ := by
  have hBase := infinite_base_cardLE_power hωκ hωμ
  have hRep := hAC.card_spec (κ ^ μ)
  have hNotBinary : card (κ ^ μ) ≠ card ((2 : V) ^ μ) := fun he ↦ by
    have h := hBase.trans hRep.2.ge
    rw [he] at h
    exact hBound.2 (h.trans (hAC.card_spec _).2.le)
  obtain ⟨ρ, hρ, _, hρκ, hCμ, he⟩ :=
    hAC.exists_gimel_power_base hκ hωκ hμ hωμ hNotBinary hNotBase
  have hPower : κ ^ μ ≋ gimel ρ := by have h := hRep.2.symm; rwa [he] at h
  have hωρ := hρ.2.1
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hρ.1 hωρ
  have hC := cofinality_isCardinal hLim
  have hωC := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal hLim)
  have hBinary := function_cardLE_of_domain_subset (X := (2 : V)) ⟨0, by simp⟩ hCμ
  have hNo : ¬ ρ ≤# (2 : V) ^ cofinality ρ := fun hLarge ↦ by
    have hTwo : (2 : V) ≤# ρ := cardLE_of_subset
      (subset_trans (isCardinal_ω.1.transitive _ two_mem_ω) hωρ)
    have hAbsorb := function_cardEQ_two_pow_of_cardLE hC hωC hTwo hLarge
    exact hBound.2 (hBase.trans (hPower.le.trans
      ((hAC.gimel_spec ρ).2.le.trans (hAbsorb.le.trans hBinary))))
  have hs : (2 : V) ^ cofinality ρ <# ρ := by
    refine ⟨?_, hNo⟩
    have hp := hAC.card_spec ((2 : V) ^ cofinality ρ)
    have := hp.1.1
    have := hρ.1.1
    rcases IsOrdinal.subset_or_supset (card ((2 : V) ^ cofinality ρ)) ρ with h | h
    · exact hp.2.ge.trans (cardLE_of_subset h)
    · exact (hNo ((cardLE_of_subset h).trans hp.2.le)).elim
  have hGim := hS.gimel_eq hρ.1 hωρ hs
  have hρκeq : ρ = κ := by
    have := hρ.1.1
    have := hκ.1
    rcases IsOrdinal.subset_iff.mp hρκ with hEq | hMem
    · exact hEq
    · have hHρκ := hartogs_least_cardinal_above hρ.1 hκ hMem
      have hPowerH : κ ^ μ ≋ hartogs ρ := by rwa [hGim] at hPower
      exact (hNotBase (card_eq_of_cardinal_equinumerous hκ
        ⟨hPowerH.le.trans (cardLE_of_subset hHρκ), hBase⟩)).elim
  subst ρ
  exact ⟨hCμ, he.trans hGim⟩

theorem infinite_power_cardEQ_two_power_of_base_cardLE {κ μ : V}
    (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hBound : κ ≤# (2 : V) ^ μ) : κ ^ μ ≋ (2 : V) ^ μ :=
  function_cardEQ_two_pow_of_cardLE hμ hωμ
    (cardLE_of_subset (subset_trans (isCardinal_ω.1.transitive _ two_mem_ω) hωκ)) hBound

theorem HasSCH.card_power_of_lt_cofinality (hS : HasSCH V) (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hBound : (2 : V) ^ μ <# κ) (hCof : μ ∈ cofinality κ) : card (κ ^ μ) = κ := by
  by_contra hn
  exact mem_irrefl μ ((hS.power_eq_hartogs_of_ne_base hAC hκ hωκ hμ hωμ hBound hn).1 μ hCof)

theorem HasSCH.card_power_of_cofinality_le (hS : HasSCH V) (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hBound : (2 : V) ^ μ <# κ) (hCof : cofinality κ ⊆ μ) :
    card (κ ^ μ) = hartogs κ := by
  apply (hS.power_eq_hartogs_of_ne_base hAC hκ hωκ hμ hωμ hBound ?_).2
  intro he
  have h := (hAC.card_spec (κ ^ μ)).2.ge
  rw [he] at h
  exact not_cardLE_power_cofinality hκ hωκ
    ((function_cardLE_of_domain_subset ⟨0, hωκ _ zero_mem_ω⟩ hCof).trans h)

open Classical in
/-- Complete infinite-cardinal exponentiation under `ZFC + SCH`. -/
theorem HasSCH.card_power_cases (hS : HasSCH V) (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) :
    card (κ ^ μ) = if κ ≤# (2 : V) ^ μ then card ((2 : V) ^ μ)
      else if μ ∈ cofinality κ then κ else hartogs κ := by
  classical
  split_ifs with hb hc
  · exact hAC.card_eq_of_cardEQ (infinite_power_cardEQ_two_power_of_base_cardLE hωκ hμ hωμ hb)
  · have hBound : (2 : V) ^ μ <# κ := by
      refine ⟨?_, hb⟩
      have hp := hAC.card_spec ((2 : V) ^ μ)
      have := hp.1.1; have := hκ.1
      rcases IsOrdinal.subset_or_supset (card ((2 : V) ^ μ)) κ with h | h
      · exact hp.2.ge.trans (cardLE_of_subset h)
      · exact (hb ((cardLE_of_subset h).trans hp.2.le)).elim
    exact hS.card_power_of_lt_cofinality hAC hκ hωκ hμ hωμ hBound hc
  · have hBound : (2 : V) ^ μ <# κ := by
      refine ⟨?_, hb⟩
      have hp := hAC.card_spec ((2 : V) ^ μ)
      have := hp.1.1; have := hκ.1
      rcases IsOrdinal.subset_or_supset (card ((2 : V) ^ μ)) κ with h | h
      · exact hp.2.ge.trans (cardLE_of_subset h)
      · exact (hb ((cardLE_of_subset h).trans hp.2.le)).elim
    apply hS.card_power_of_cofinality_le hAC hκ hωκ hμ hωμ hBound
    have := hμ.1
    have := (cofinality_isCardinal (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ)).1
    rcases IsOrdinal.mem_trichotomy μ (cofinality κ) with h | h | h
    · exact (hc h).elim
    · rw [h]
    · exact hμ.1.transitive _ h

section ZFC

variable [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖]

theorem gch_implies_sch (hG : HasGCH V) : HasSCH V :=
  hG.hasSCH hasChoice_of_models_ac

variable [V↓[ℒₛₑₜ] ⊧* 𝗦𝗖𝗛]

theorem sch_card_two_power_singular_cases {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ) :
    (HasPowerPlateauBelow (2 : V) κ ∧ card ((2 : V) ^ κ) = cardinalPowerBelow (2 : V) κ) ∨
    (¬ HasPowerPlateauBelow (2 : V) κ ∧
      card ((2 : V) ^ κ) = hartogs (cardinalPowerBelow (2 : V) κ)) :=
  (models_SCH_iff.mp inferInstance).card_two_power_singular_cases
    hasChoice_of_models_ac hκ hωκ hSing

theorem sch_card_power_of_lt_cofinality {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hBound : (2 : V) ^ μ <# κ) (hCof : μ ∈ cofinality κ) : card (κ ^ μ) = κ :=
  (models_SCH_iff.mp inferInstance).card_power_of_lt_cofinality
    hasChoice_of_models_ac hκ hωκ hμ hωμ hBound hCof

theorem sch_card_power_of_cofinality_le {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hBound : (2 : V) ^ μ <# κ) (hCof : cofinality κ ⊆ μ) : card (κ ^ μ) = hartogs κ :=
  (models_SCH_iff.mp inferInstance).card_power_of_cofinality_le
    hasChoice_of_models_ac hκ hωκ hμ hωμ hBound hCof

open Classical in
theorem sch_card_power_cases {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) :
    card (κ ^ μ) = if κ ≤# (2 : V) ^ μ then card ((2 : V) ^ μ)
      else if μ ∈ cofinality κ then κ else hartogs κ :=
  (models_SCH_iff.mp inferInstance).card_power_cases
    hasChoice_of_models_ac hκ hωκ hμ hωμ

end ZFC

end SCH

end FFL.FirstOrder.SetTheory
