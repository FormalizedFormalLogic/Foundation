module

public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.Transitive
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.Syntax

/-!
# Inaccessible Rank Models and Relative Consistency of No Inaccessibles

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))


/-! ### InaccessibleRankModel -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An inaccessible rank stage models ZF. Ambient choice is not assumed:
the required native image bound comes from regularity and the explicit
choice-free cardinal bounds for members of the stage. -/
theorem IsInaccessible.setModelsZF_cumulativeHierarchy {κ : V} (hκ : IsInaccessible κ) :
    setModelsTheory (cumulativeHierarchy κ) 𝗭𝗙 := by
  apply hκ.isLimitOrdinal.setModelsZF_cumulativeHierarchy_of_regular_small_members
    hκ.omega_mem hκ.2.1
  exact fun X hX ↦ hκ.mem_cumulativeHierarchy_cardLT hX

/-- Ambient choice transfers separately to the rank stage. Together with
its ZF model theorem this gives ZFC, with choice still an explicit input. -/
theorem IsInaccessible.setModelsZFC_cumulativeHierarchy {κ : V}
    (hκ : IsInaccessible κ) (hAC : HasChoice V) :
    setModelsTheory (cumulativeHierarchy κ) 𝗭𝗙𝗖 := by
  have hZF := hκ.setModelsZF_cumulativeHierarchy
  have hChoice := hκ.isLimitOrdinal.1.setModelsAC_cumulativeHierarchy hAC
  intro σ hσ
  rcases hσ with hσ | hσ
  · exact hZF σ hσ
  · exact hChoice σ hσ

/-- The same carrier has a checked native membership-language structure.
This is set-coded structure data, not just an external subtype model. -/
theorem IsInaccessible.internalSetStructure_cumulativeHierarchy {κ : V}
    (hκ : IsInaccessible κ) :
    IsInternalStructure internalSetLanguage (internalSetStructure (cumulativeHierarchy κ)) :=
  internalSetStructure_isInternalStructure hκ.isLimitOrdinal.nonempty_cumulativeHierarchy

/-- Each fixed ZF axiom instance has a native quoted sentence code which
the inaccessible stage satisfies. This does not postulate an internal set
of quotations of the externally indexed infinite axiom schemas. -/
theorem IsInaccessible.internalSetSatisfies_cumulativeHierarchy_of_mem_ZF {κ : V}
    (hκ : IsInaccessible κ) {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    internalSetSatisfies (cumulativeHierarchy κ)
      (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  (internalSetSatisfies_quoteSetSentence_iff (cumulativeHierarchy κ) σ).mpr
    (hκ.setModelsZF_cumulativeHierarchy σ hσ)

/-- Fixed-sentence native satisfaction for ZFC, under explicit ambient
choice. No internal coding of the whole external theory is asserted. -/
theorem IsInaccessible.internalSetSatisfies_cumulativeHierarchy_of_mem_ZFC {κ : V}
    (hκ : IsInaccessible κ) (hAC : HasChoice V) {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙𝗖) :
    internalSetSatisfies (cumulativeHierarchy κ)
      (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  (internalSetSatisfies_quoteSetSentence_iff (cumulativeHierarchy κ) σ).mpr
    (hκ.setModelsZFC_cumulativeHierarchy hAC σ hσ)
end
end FFL.FirstOrder.SetTheory

/-! ### InaccessibleExtension -/

namespace FFL.FirstOrder.SetTheory
section
/-- The fixed inaccessible-existence sentence is literally the negation
of the fixed no-inaccessible sentence. -/
def Axiom.existsInaccessible : Sentence ℒₛₑₜ := ∼Axiom.noInaccessible

def InaccessibleCardinalExistence : Theory ℒₛₑₜ := {Axiom.existsInaccessible}
abbrev ZermeloFraenkelInaccessible : Theory ℒₛₑₜ := 𝗭𝗙 ∪ InaccessibleCardinalExistence
abbrev ZermeloFraenkelChoiceInaccessible : Theory ℒₛₑₜ := 𝗭𝗙𝗖 ∪ InaccessibleCardinalExistence

instance : 𝗭𝗙 ⪯ ZermeloFraenkelInaccessible := inferInstance
instance : InaccessibleCardinalExistence ⪯ ZermeloFraenkelInaccessible := inferInstance
instance : 𝗭𝗙𝗖 ⪯ ZermeloFraenkelChoiceInaccessible := inferInstance
instance : InaccessibleCardinalExistence ⪯ ZermeloFraenkelChoiceInaccessible := inferInstance

@[simp] theorem neg_existsInaccessible : ∼Axiom.existsInaccessible = Axiom.noInaccessible := by
  simp [Axiom.existsInaccessible]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem models_existsInaccessible_iff :
    V↓[ℒₛₑₜ] ⊧ Axiom.existsInaccessible ↔ ∃ κ : V, IsInaccessible κ := by
  classical
  simp [models_iff, Axiom.existsInaccessible, Axiom.noInaccessible]

@[simp] theorem models_InaccessibleCardinalExistence_iff :
    V↓[ℒₛₑₜ] ⊧* InaccessibleCardinalExistence ↔ ∃ κ : V, IsInaccessible κ := by
  simp [InaccessibleCardinalExistence]

theorem models_zf_inaccessible_iff :
    V↓[ℒₛₑₜ] ⊧* ZermeloFraenkelInaccessible ↔
      V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 ∧ ∃ κ : V, IsInaccessible κ := by
  rw [← models_InaccessibleCardinalExistence_iff]
  simp only [ZermeloFraenkelInaccessible, models_theory_iff, Set.mem_union, or_imp, forall_and]

theorem models_zfc_inaccessible_iff :
    V↓[ℒₛₑₜ] ⊧* ZermeloFraenkelChoiceInaccessible ↔
      V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 ∧ ∃ κ : V, IsInaccessible κ := by
  rw [← models_InaccessibleCardinalExistence_iff]
  simp only [ZermeloFraenkelChoiceInaccessible, models_theory_iff, Set.mem_union, or_imp,
    forall_and]

/-- A model of ZF with an inaccessible has a native set-coded rank
structure whose carrier satisfies every fixed external ZF axiom instance.
No internal set of all axiom codes or internal proof-soundness claim is made. -/
theorem exists_zf_rankModel_of_models_inaccessible
    (h : V↓[ℒₛₑₜ] ⊧* ZermeloFraenkelInaccessible) :
    ∃ κ : V, IsInaccessible κ ∧
      IsInternalStructure internalSetLanguage (internalSetStructure (cumulativeHierarchy κ)) ∧
      setModelsTheory (cumulativeHierarchy κ) 𝗭𝗙 := by
  obtain ⟨_, κ, hκ⟩ := models_zf_inaccessible_iff.mp h
  exact ⟨κ, hκ, hκ.internalSetStructure_cumulativeHierarchy,
    hκ.setModelsZF_cumulativeHierarchy⟩

/-- ZFC supplies the explicit ambient choice hypothesis needed to make
the same rank structure a ZFC set model. -/
theorem exists_zfc_rankModel_of_models_inaccessible
    (h : V↓[ℒₛₑₜ] ⊧* ZermeloFraenkelChoiceInaccessible) :
    ∃ κ : V, IsInaccessible κ ∧
      IsInternalStructure internalSetLanguage (internalSetStructure (cumulativeHierarchy κ)) ∧
      setModelsTheory (cumulativeHierarchy κ) 𝗭𝗙𝗖 := by
  obtain ⟨hZFC, κ, hκ⟩ := models_zfc_inaccessible_iff.mp h
  have : V↓[ℒₛₑₜ] ⊧* 𝗔𝗖 := models_of_subtheory hZFC
  have hAC : HasChoice V :=
    models_choice_iff.mp (models_of_mem (T := 𝗔𝗖) (Set.mem_singleton _))
  exact ⟨κ, hκ, hκ.internalSetStructure_cumulativeHierarchy,
    hκ.setModelsZFC_cumulativeHierarchy hAC⟩

local instance extensionElementStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  ⟨fun y x ↦ x.val ∈ y.val⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem consistent_of_nonempty_setModels {A : V} {T : Theory ℒₛₑₜ}
    (hA : IsNonempty A) (hT : setModelsTheory A T) : Entailment.Consistent T := by
  have : Nonempty {x : V // x ∈ A} := by
    obtain ⟨x, hx⟩ := hA
    exact ⟨⟨x, hx⟩⟩
  have : {x : V // x ∈ A}↓[ℒₛₑₜ] ⊧* T := (setModelsTheory_iff_subtype A T).mp hT
  exact consistent_of_model (T := T) (M := {x : V // x ∈ A})

/-- An external consistency consequence of the checked rank set model. -/
theorem consistent_zf_of_model_inaccessible
    (h : V↓[ℒₛₑₜ] ⊧* ZermeloFraenkelInaccessible) : Entailment.Consistent 𝗭𝗙 := by
  obtain ⟨_, hκ, _, hModel⟩ := exists_zf_rankModel_of_models_inaccessible h
  exact consistent_of_nonempty_setModels hκ.isLimitOrdinal.nonempty_cumulativeHierarchy hModel

/-- The analogous external consistency consequence for ZFC. -/
theorem consistent_zfc_of_model_inaccessible
    (h : V↓[ℒₛₑₜ] ⊧* ZermeloFraenkelChoiceInaccessible) : Entailment.Consistent 𝗭𝗙𝗖 := by
  obtain ⟨_, hκ, _, hModel⟩ := exists_zfc_rankModel_of_models_inaccessible h
  exact consistent_of_nonempty_setModels hκ.isLimitOrdinal.nonempty_cumulativeHierarchy hModel
end
end FFL.FirstOrder.SetTheory

/-! ### LeastInaccessibleModel -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local instance leastRankElementStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  ⟨fun y x ↦ x.val ∈ y.val⟩

/-- The least inaccessible stage satisfies the literal parameter-free
sentence saying that there are no inaccessible cardinals. The ambient
ordinal of an internal inaccessible would be a smaller inaccessible. -/
theorem setModelsNoInaccessible_of_least_inaccessible {κ : V}
    (hκ : IsInaccessible κ) (hLeast : ∀ η ∈ κ, ¬ IsInaccessible η) :
    setModelsSentence (cumulativeHierarchy κ) Axiom.noInaccessible := by
  let U : Set V := {x : V | x ∈ cumulativeHierarchy κ}
  have : Nonempty {x : V // x ∈ cumulativeHierarchy κ} := by
    obtain ⟨x, hx⟩ := hκ.isLimitOrdinal.nonempty_cumulativeHierarchy
    exact ⟨⟨x, hx⟩⟩
  have : Nonempty U := inferInstanceAs (Nonempty {x : V // x ∈ cumulativeHierarchy κ})
  have hZF : U↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
    (setModelsTheory_iff_subtype (cumulativeHierarchy κ) 𝗭𝗙).mp
      hκ.setModelsZF_cumulativeHierarchy
  have : U↓[ℒₛₑₜ] ⊧* 𝗭 := models_of_subtheory hZF
  have hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U :=
    fun a ha b hb ↦ hκ.isLimitOrdinal.transitive_cumulativeHierarchy.transitive a ha b hb
  have hPow : ∀ a : U, ℘ a.val ∈ U :=
    fun a ↦ hκ.isLimitOrdinal.power_mem_cumulativeHierarchy a.property
  have hω : (ω : V) ∈ U :=
    hκ.isLimitOrdinal.omega_mem_cumulativeHierarchy hκ.omega_mem
  apply (setModelsSentence_iff_subtype (cumulativeHierarchy κ) Axiom.noInaccessible).mpr
  apply (models_noInaccessible_iff (V := U)).mpr
  intro η hη
  have hηV := (isInaccessible_subtype_iff hU hPow hω η).mp hη
  have hηκ : η.val ∈ κ := by
    have hr := rank_mem_of_mem_cumulativeHierarchy hκ.1.1.1 η.property
    simpa only [rank_ordinal hηV.1.1.1] using hr
  exact hLeast η.val hηκ hηV

/-- ZF plus no inaccessible cardinals has the least inaccessible rank
stage as a set model, without assuming ambient choice. -/
theorem setModelsZFNoInaccessible_of_least_inaccessible {κ : V}
    (hκ : IsInaccessible κ) (hLeast : ∀ η ∈ κ, ¬ IsInaccessible η) :
    setModelsTheory (cumulativeHierarchy κ) ZermeloFraenkelNoInaccessible := by
  intro σ hσ
  rcases hσ with hσ | hσ
  · exact hκ.setModelsZF_cumulativeHierarchy σ hσ
  · have he : σ = Axiom.noInaccessible := by simpa [NoInaccessibleCardinals] using hσ
    subst σ
    exact setModelsNoInaccessible_of_least_inaccessible hκ hLeast

/-- Ambient choice adds AC to the same least-stage model. -/
theorem setModelsZFCNoInaccessible_of_least_inaccessible {κ : V}
    (hκ : IsInaccessible κ) (hLeast : ∀ η ∈ κ, ¬ IsInaccessible η)
    (hAC : HasChoice V) :
    setModelsTheory (cumulativeHierarchy κ) ZermeloFraenkelChoiceNoInaccessible := by
  intro σ hσ
  rcases hσ with hσ | hσ
  · exact hκ.setModelsZFC_cumulativeHierarchy hAC σ hσ
  · have he : σ = Axiom.noInaccessible := by simpa [NoInaccessibleCardinals] using hσ
    subst σ
    exact setModelsNoInaccessible_of_least_inaccessible hκ hLeast

/-- The no-inaccessible sentence also has a native quoted code satisfied
by the least inaccessible stage. -/
theorem internalSetSatisfies_noInaccessible_of_least_inaccessible {κ : V}
    (hκ : IsInaccessible κ) (hLeast : ∀ η ∈ κ, ¬ IsInaccessible η) :
    internalSetSatisfies (cumulativeHierarchy κ)
      (SetSyntaxQuotation.quoteSetSentence (V := V) Axiom.noInaccessible) :=
  (internalSetSatisfies_quoteSetSentence_iff (cumulativeHierarchy κ)
    Axiom.noInaccessible).mpr (setModelsNoInaccessible_of_least_inaccessible hκ hLeast)
end
end FFL.FirstOrder.SetTheory

/-! ### NoInaccessibleConsistency -/

namespace FFL.FirstOrder.SetTheory
section
local instance consistencyElementStructure {V : Type*} [SetStructure V] (A : V) :
    SetStructure {x : V // x ∈ A} := ⟨fun y x ↦ x.val ∈ y.val⟩

/-- If the ambient model already has no inaccessible, retain it. Otherwise
use its internally least inaccessible stage. The rank-model hypothesis
makes the base theory explicit, rather than transferring arbitrary axioms. -/
private theorem consistent_add_noInaccessible_of_rank_models
    (T : Theory ℒₛₑₜ) (V : Type*) [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [V↓[ℒₛₑₜ] ⊧* T]
    (hRank : ∀ κ : V, IsInaccessible κ → (∀ η ∈ κ, ¬ IsInaccessible η) →
      setModelsTheory (cumulativeHierarchy κ) (T ∪ NoInaccessibleCardinals)) :
    Entailment.Consistent (T ∪ NoInaccessibleCardinals) := by
  classical
  by_cases hSome : ∃ κ : V, IsInaccessible κ
  · obtain ⟨κ₀, hκ₀⟩ := hSome
    obtain ⟨κ, hκ, hMin⟩ := exists_minimal
      (fun κ : V ↦ IsInaccessible κ) (by zdef) ⟨⟨κ₀, hκ₀.1.1.1⟩, hκ₀⟩
    have hLeast : ∀ η ∈ κ.val, ¬ IsInaccessible η := by
      intro η hη hηI
      exact mem_irrefl η ((hMin ⟨η, hηI.1.1.1⟩ hηI) η hη)
    let M := {x : V // x ∈ cumulativeHierarchy κ.val}
    have : Nonempty M := ⟨⟨∅, hκ.isLimitOrdinal.empty_mem_cumulativeHierarchy⟩⟩
    have : M↓[ℒₛₑₜ] ⊧* (T ∪ NoInaccessibleCardinals) :=
      (setModelsTheory_iff_subtype (cumulativeHierarchy κ.val)
        (T ∪ NoInaccessibleCardinals)).mp (hRank κ.val hκ hLeast)
    exact consistent_of_model (T := T ∪ NoInaccessibleCardinals) (M := M)
  · have hNo : V↓[ℒₛₑₜ] ⊧* NoInaccessibleCardinals :=
      models_NoInaccessibleCardinals_iff.mpr (fun κ hκ ↦ hSome ⟨κ, hκ⟩)
    have : V↓[ℒₛₑₜ] ⊧* (T ∪ NoInaccessibleCardinals) :=
      models_theory_iff.mpr fun φ hφ ↦
        hφ.elim (models_of_mem (T := T)) (models_of_mem (T := NoInaccessibleCardinals))
    exact consistent_of_model (T := T ∪ NoInaccessibleCardinals) (M := V)

/-- Completeness gives an equality-language model; `QuotNormalize` yields a `SetStructure`. -/
private theorem consistent_of_consistent_set_models
    {T U : Theory ℒₛₑₜ} [𝗘𝗤 ℒₛₑₜ ⪯ T] (hT : Entailment.Consistent T)
    (hModels : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* T],
      Entailment.Consistent U) : Entailment.Consistent U := by
  have sat := Theory.small_satisfiable_of_consistent hT
  let M := ModelOfSat sat
  have hM : M↓[ℒₛₑₜ] ⊧* T := ModelOfSat.models sat
  have : M↓[ℒₛₑₜ] ⊧* (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ) := models_of_subtheory hM
  let N := QuotNormalize M
  have : N↓[ℒₛₑₜ] ⊧* T := (QuotNormalize.elementary_equiv (M := M)).modelsTheory.mpr hM
  exact hModels N

/-- Any native ZF model yields external consistency of ZF with no inaccessible cardinals. -/
theorem consistent_zf_noInaccessible_of_model
    (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    Entailment.Consistent ZermeloFraenkelNoInaccessible := by
  apply consistent_add_noInaccessible_of_rank_models 𝗭𝗙 V
  intro κ hκ hLeast
  exact setModelsZFNoInaccessible_of_least_inaccessible hκ hLeast

/-- A native ZFC model yields external consistency of ZFC with no inaccessible cardinals. -/
theorem consistent_zfc_noInaccessible_of_model
    (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖] :
    Entailment.Consistent ZermeloFraenkelChoiceNoInaccessible := by
  apply consistent_add_noInaccessible_of_rank_models 𝗭𝗙𝗖 V
  intro κ hκ hLeast
  have hAC : HasChoice V :=
    models_choice_iff.mp (models_of_mem (T := 𝗔𝗖) (Set.mem_singleton _))
  exact setModelsZFCNoInaccessible_of_least_inaccessible hκ hLeast hAC

/-- External relative consistency of `ZF + ¬∃κ Inacc(κ)` over `ZF`. -/
theorem consistent_zf_noInaccessible (h : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent ZermeloFraenkelNoInaccessible := by
  apply consistent_of_consistent_set_models h
  intro V _ _ _
  exact consistent_zf_noInaccessible_of_model V

/-- External relative consistency of `ZFC + ¬∃κ Inacc(κ)` over `ZFC`. -/
theorem consistent_zfc_noInaccessible (h : Entailment.Consistent 𝗭𝗙𝗖) :
    Entailment.Consistent ZermeloFraenkelChoiceNoInaccessible := by
  apply consistent_of_consistent_set_models h
  intro V _ _ _
  exact consistent_zfc_noInaccessible_of_model V
end
end FFL.FirstOrder.SetTheory
