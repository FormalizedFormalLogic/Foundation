module

public import Foundation.FirstOrder.SetTheory.Cardinal.Hypotheses
public import Foundation.FirstOrder.SetTheory.Constructible.RankTaggedContext
public import Foundation.FirstOrder.SetTheory.Constructible.Relativization
public import Foundation.FirstOrder.SetTheory.Constructible.RowComparison
public import Foundation.FirstOrder.SetTheory.Constructible.SchematicReplay
public import Foundation.FirstOrder.SetTheory.Constructible.TermCertificates
public import Foundation.FirstOrder.SetTheory.Constructible.WellOrderGCH
public import Foundation.FirstOrder.SetTheory.Model.Reflection
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Tait
public import Foundation.FirstOrder.SetTheory.Provability.ZFProvability

/-!
# Internal Relative Consistency of ZFC + V=L + GCH

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### ConstructibleChoiceInternalConsistency -/

namespace FFL.FirstOrder.SetTheory
section

/-- The native consistency sentence for ZF with one specified sentence adjoined. -/
def setZFAdjoinedConsistency (σ : Sentence ℒₛₑₜ) : Sentence ℒₛₑₜ := f“∃ T,
  !internalSetZFAxioms.dfn T ∧ ∃ U,
    !(internalSetTheoryExtension.dfn σ) U T ∧ !InternalSetTaitConsistent.dfn U”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem models_setZFAdjoinedConsistency_iff (σ : Sentence ℒₛₑₜ) :
    V↓[ℒₛₑₜ] ⊧ setZFAdjoinedConsistency σ ↔
      InternalSetTaitConsistent (internalSetTheoryExtension σ (internalSetZFAxioms : V)) := by
  simp [setZFAdjoinedConsistency, models_iff]

/-- The schemas in the two native axiom sets are identical, even for nonstandard
formula codes. Only the fixed choice axiom has been added. -/
theorem internalSetZFCAxioms_eq_adjoin_choice :
    (internalSetZFCAxioms : V) = internalSetTheoryExtension Axiom.choice internalSetZFAxioms := by
  ext p
  rw [mem_internalSetZFCAxioms, mem_internalSetTheoryExtension, mem_internalSetZFAxioms]
  constructor
  · rintro (⟨σ, hσ, rfl⟩ | hs)
    · rcases (mem_setFixedZFCAxioms_iff σ).mp hσ with hf | rfl
      · exact Or.inr (Or.inl ⟨σ, hf, rfl⟩)
      · exact Or.inl rfl
    · exact Or.inr (Or.inr hs)
  · rintro (rfl | h)
    · exact Or.inl IsInternalSetFixedZFCAxiom.choice
    · exact h.to_zfc

/-- Quotation and native modus ponens turn a fixed ZF implication into an
actual native proof from the adjoined antecedent. -/
theorem internalSetTaitProvable_adjoined_of_zf_imp {σ τ : Sentence ℒₛₑₜ}
    (h : 𝗭𝗙 ⊢ σ 🡒 τ) :
    InternalSetTaitProvable (internalSetTheoryExtension σ (internalSetZFAxioms : V))
      ({SetSyntaxQuotation.quoteSetSentence τ} : V) := by
  have hImp := internalSetZFProvable_of_provable (V := V) h
  unfold InternalSetZFProvable at hImp
  rw [← internalSetImp_quoteSetSentence] at hImp
  apply (hImp.mono (subset_internalSetTheoryExtension σ _)).modusPonens
  exact internalSetTaitProvable_axiom
    (isInternalSetSequent_singleton_iff.mpr (isInternalSetFormula_quoteSetSemisentence (ω : V) σ))
    (by simp) (quote_mem_internalSetTheoryExtension σ _)

/-- Replacing an adjoined axiom by a ZF-provably weaker one preserves native
consistency, without assuming either axiom in the ambient model. -/
theorem internalSetTaitConsistent_adjoined_of_zf_imp {σ τ : Sentence ℒₛₑₜ}
    (h : 𝗭𝗙 ⊢ σ 🡒 τ)
    (hC : InternalSetTaitConsistent (internalSetTheoryExtension σ (internalSetZFAxioms : V))) :
    InternalSetTaitConsistent (internalSetTheoryExtension τ (internalSetZFAxioms : V)) := by
  apply hC.of_axioms_provable
  intro p hp hpForm
  rcases mem_internalSetTheoryExtension.mp hp with rfl | hp
  · exact internalSetTaitProvable_adjoined_of_zf_imp h
  · exact internalSetTaitProvable_axiom (isInternalSetSequent_singleton_iff.mpr hpForm)
      (by simp) (subset_internalSetTheoryExtension σ _ p hp)

theorem zf_proves_constructibility_implies_choice :
    𝗭𝗙 ⊢ axiomOfConstructibility 🡒 Axiom.choice := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact (Semantics.Imp.models_imply ..).mpr (models_choice_of_axiomOfConstructibility (V := M))

/-- The consistency of ZF+V=L here is the native *sentence*, not consistency
of an external Lean theory. -/
theorem zf_proves_zfcConsistency_of_constructibilityConsistency :
    𝗭𝗙 ⊢ setZFAdjoinedConsistency axiomOfConstructibility 🡒 setZFCConsistency := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  apply (Semantics.Imp.models_imply ..).mpr
  intro h
  apply models_setZFCConsistency_iff.mpr
  rw [internalSetZFCAxioms_eq_adjoin_choice]
  exact internalSetTaitConsistent_adjoined_of_zf_imp zf_proves_constructibility_implies_choice
    ((models_setZFAdjoinedConsistency_iff _).mp h)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRelativizationQuotation -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native relativization is exactly the quotation of the external translation,
including its guards under arbitrarily many nested binders. -/
theorem internalSetRelativize_quoteSetSemisentence (g : Semisentence ℒₛₑₜ 1)
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    internalSetRelativize (quoteSetSemisentence (V := V) g) (quoteSetSemisentence φ) =
      quoteSetSemisentence (relativizeToPredicate g φ) := by
  induction φ with
  | verum => exact internalSetRelativize_verum _
  | falsum => exact internalSetRelativize_falsum _
  | rel r v => cases r <;> simp only [relativizeToPredicate, quoteSetSemisentence,
      quoteSetFormula_rel, internalSetRelativize_rel]
  | nrel r v => cases r <;> simp only [relativizeToPredicate, quoteSetSemisentence,
      quoteSetFormula_nrel, internalSetRelativize_nrel]
  | and a b ha hb =>
    exact (internalSetRelativize_and _ _ _).trans (congrArg₂ internalSetAnd ha hb)
  | or a b ha hb =>
    exact (internalSetRelativize_or _ _ _).trans (congrArg₂ internalSetOr ha hb)
  | all a ha =>
    refine (internalSetRelativize_all _ _).trans (congrArg internalSetAll (congrArg₂
      internalSetOr ?_ ha))
    exact (congrArg internalSetNeg (quoteSetSemisentence_unaryGuard g _).symm).trans
      (internalSetNeg_quoteFormula Empty.elim _)
  | exs a ha =>
    exact (internalSetRelativize_exs _ _).trans (congrArg internalSetExs
      (congrArg₂ internalSetAnd (quoteSetSemisentence_unaryGuard g _).symm ha))

/-- Each externally proved ZFC sentence gives a native ZF proof of the native
L-translation of its code. This does not assert that all native proofs are quotations. -/
theorem internalSetZFProvable_relativize_quote_of_zfc_provable {σ : Sentence ℒₛₑₜ} (h : 𝗭𝗙𝗖 ⊢ σ) :
    InternalSetZFProvable (internalSetRelativize (quoteSetSemisentence (V :=
      V) isConstructibleFormula)
      (quoteSetSentence σ)) := by
  unfold quoteSetSentence
  rw [internalSetRelativize_quoteSetSemisentence]
  exact nativeZFProvable_constructibleRelativization h

/-- The specific extra native axiom of ZFC has a ZF-provable L-translation. -/
theorem internalSetZFProvable_relativize_choice :
    InternalSetZFProvable (internalSetRelativize (quoteSetSemisentence (V :=
      V) isConstructibleFormula)
      (quoteSetSentence Axiom.choice)) :=
  internalSetZFProvable_relativize_quote_of_zfc_provable
    (Entailment.by_axm (Or.inr (Set.mem_singleton Axiom.choice)))

/-- This covers the entire fixed-axiom branch of the *native* recognizer,
including equality and choice. Schema bodies are not assumed to be quotations. -/
theorem IsInternalSetFixedZFCAxiom.provable_constructibleRelativization {p : V}
    (h : IsInternalSetFixedZFCAxiom p) :
    InternalSetZFProvable (internalSetRelativize
      (quoteSetSemisentence (V := V) isConstructibleFormula) p) := by
  obtain ⟨σ, hσ, rfl⟩ := h
  exact internalSetZFProvable_relativize_quote_of_zfc_provable
    (Entailment.by_axm (setFixedZFCAxioms_subset_zfc σ hσ))

/-- The domain guard has a witness in ZF, as required to discharge
auxiliary free-variable guards from a refutation. -/
theorem internalSetZFProvable_constructibleGuard_nonempty :
    InternalSetZFProvable (internalSetExs
      (quoteSetSemisentence (V := V) isConstructibleFormula)) := by
  apply internalSetZFProvable_of_provable (σ := ∃¹ isConstructibleFormula)
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simp only [models_iff, Semiformula.eval_ex, eval_isConstructibleFormula, Matrix.cons_val_zero]
  exact ⟨∅, isConstructible_empty⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRowSchemaHoleProjection -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Projection invariance of an interpreted closed-free matrix even after
the substitution of its ambient parameters has been opened repeatedly. -/
theorem NativeSetRelationAssignment.subst_projection_tuple {L : Language} [L.Relational] (I :
  NativeSetRelationAssignment L V)
    {m n : ℕ} (φ : Semisentence L n) (σ : Fin n → Fin m) {b f : V}
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ (m : V)) (hf : f ∈
      internalSetTerms (ω : V) 0 ^ (ω : V)) :
    let ψ := Rew.subst (fun i ↦ (.bvar (σ i) : ClosedSemiterm L m)) ▹ φ
    internalSetSubst (ω : V) 0 b f (I.value (ψ : Semiproposition L m)) =
      I.ruleInstance (quoteNativeTuple (fun i ↦ b ‘ ((σ i).val : V))) φ := by
  intro ψ
  calc
    _ = I.ruleInstance b ψ := internalSetSubst_eq_of_agree (I.value_semisentence_formula ψ)
      zero_mem_ω zero_mem_ω hb hb hf internalSetFreeIdentityMap_mem_function (empty_subset _)
        (empty_subset _) (fun _ _ ↦ rfl) (fun _ hi ↦ (not_mem_empty hi).elim)
    _ = _ := I.ruleInstance_project σ φ hb (quoteNativeTuple_mem_function _ (fun i ↦
      range_subset_of_mem_function hb _ (value_mem_range hb ((mem_natCast_iff_exists_fin m _).mpr
        ⟨σ i, rfl⟩))))
      (fun i ↦ (quoteNativeTuple_value (fun j ↦ b ‘ ((σ j).val : V)) i).symm)

namespace RankTaggedSchema
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)

theorem unaryHoles_subst (I : NativeSetRelationAssignment S₄ V) {m : ℕ} (σ : Fin 1 →
  Fin m) {b f : V}
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ ((3 + m : ℕ) : V)) (hf : f ∈
      internalSetTerms (ω : V) 0 ^ (ω : V)) :
    internalSetSubst (ω : V) 0 b f (unaryHoles I σ) =
      I.ruleInstance (quoteNativeTuple ![b ‘ ((paramSlot m 0).val : V), b ‘ ((σ 0).val : V),
        b ‘ ((paramSlot m 2).val : V)]) rankTaggedSchemaUnary := by
  let idx : Fin 3 → Fin (3 + m) := ![paramSlot m 0, localSlot (σ 0), paramSlot m 2]
  have ht : (fun i ↦ (.bvar (idx i) : ClosedSemiterm S₄ (3 + m))) = ![#(paramSlot m 0),
    #(localSlot (σ 0)), #(paramSlot m 2)] := (Matrix.fun_eq_vec_three _)
  have H := I.subst_projection_tuple rankTaggedSchemaUnary idx hb hf
  dsimp only at H
  rw [ht, show (fun i ↦ b ‘ ((idx i).val : V)) = ![b ‘ ((paramSlot m 0).val : V),
    b ‘ ((σ 0).val : V), b ‘ ((paramSlot m 2).val : V)] from (Matrix.fun_eq_vec_three _)] at H
  exact H

theorem binaryHoles_subst (I : NativeSetRelationAssignment S₄ V) {m : ℕ} (σ : Fin 2 →
  Fin m) {b f : V}
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ ((3 + m : ℕ) : V)) (hf : f ∈
      internalSetTerms (ω : V) 0 ^ (ω : V)) :
    internalSetSubst (ω : V) 0 b f (binaryHoles I σ) =
      I.ruleInstance (quoteNativeTuple ![b ‘ ((paramSlot m 0).val : V), b ‘ ((σ 0).val : V),
        b ‘ ((σ 1).val : V), b ‘ ((paramSlot m 2).val : V)]) rankTaggedSchemaBinary := by
  let idx : Fin 4 → Fin (3 + m) :=
    ![paramSlot m 0, localSlot (σ 0), localSlot (σ 1), paramSlot m 2]
  have ht : (fun i ↦ (.bvar (idx i) : ClosedSemiterm S₄ (3 + m))) = ![#(paramSlot m 0),
    #(localSlot (σ 0)), #(localSlot (σ 1)), #(paramSlot m 2)] := (Matrix.fun_eq_vec_four _)
  have H := I.subst_projection_tuple rankTaggedSchemaBinary idx hb hf
  dsimp only at H
  rw [ht, show (fun i ↦ b ‘ ((idx i).val : V)) = ![b ‘ ((paramSlot m 0).val : V),
    b ‘ ((σ 0).val : V), b ‘ ((σ 1).val : V),
      b ‘ ((paramSlot m 2).val : V)] from (Matrix.fun_eq_vec_four _)] at H
  exact H

end RankTaggedSchema
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRowSchemaScope -/

namespace FFL.FirstOrder.SetTheory.RankTaggedSchema
section
open InternalSetFormulaTemplate SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "Terms" => internalSetTerms (ω : V) (0 : V)
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)

/-- Native state at an occurrence underneath m of the schema's binders.
The source retains the three external parameter slots; the target only
has the binders of the template. -/
structure Scope (D name : V) (m : ℕ) (Γ b f c g : V) : Prop where
  sequent : IsInternalSetSequent Γ
  source : b ∈ Terms ^ ((3 + m : ℕ) : V)
  target : c ∈ Terms ^ (m : V)
  subst : f ∈ Terms ^ (ω : V)
  read : ∀ i : Fin m, b ‘ (i.val : V) = c ‘ (i.val : V)
  free : RowFreeReadbacks D Γ g (b ‘ ((paramSlot m 0).val : V))
  nameAt : RowHFNameIn Γ (b ‘ ((paramSlot m 2).val : V)) name

private theorem shiftNamed {Γ Δ t c : V} (ht : Term t) (h : RowHFNameIn Γ t c)
    (hΔ : IsInternalSetSequent Δ) (inc : internalSetShiftSequent Γ ⊆ Δ) :
    RowHFNameIn Δ (internalSetTermFreeShift t) c := by
  have hs := h.shift
  rw [internalSetShiftSequent_insert,
    internalSetSyntacticShift_subst_of_closed (internalSetHFName_formula c) ht] at hs
  exact hs.weaken (hΔ.insert (hs.sequent.2 _ (by simp))) (by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert.mpr (.inr (inc _ hx)))

theorem Scope.atSource {D name : V} {m : ℕ} {Γ b f c g : V}
    (s : Scope D name m Γ b f c g) (i : Fin (3 + m)) : Term (b ‘ (i.val : V)) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function s.source _ (value_mem_range s.source
    ((mem_natCast_iff_exists_fin (3 + m) _).mpr ⟨i, rfl⟩)))

theorem Scope.openBinder {D name : V} {m : ℕ} {Γ b f c g : V} (s : Scope D name m Γ b f c g) :
    Scope D name (m + 1) (insert (internalSetNeg (internalSetSyntacticFree G))
      (internalSetShiftSequent Γ))
      (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) (internalSetOpenedBoundMap c)
        (internalSetOpenedFreeMap g) := by
  let Δ := insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ)
  have hΔ : IsInternalSetSequent Δ :=
    s.sequent.shift.insert (isInternalSetFormula_quoteSetSemisentence (ω : V)
      isConstructibleFormula).syntacticFree.neg
  have inc : internalSetShiftSequent Γ ⊆ Δ := fun _ hx ↦ mem_insert.mpr (.inr hx)
  have slot (i : Fin 3) : (internalSetOpenedBoundMap b) ‘ ((paramSlot (m+1) i).val : V) =
      internalSetTermFreeShift (b ‘ ((paramSlot m i).val : V)) := by
    have he : (paramSlot (m+1) i).val = (paramSlot m i).val + 1 := by simp [paramSlot,
      Fin.addNat, Nat.add_assoc]
    rw [he, num_succ_def]
    exact internalSetOpenedBoundMap_succ (ofNat_mem_ω _) s.source ((mem_natCast_iff_exists_fin
      (3+m) _).mpr ⟨_, rfl⟩)
  refine ⟨hΔ, ?_, ?_, internalSetOpenedFreeMap_mem_function s.subst, ?_, ?_, ?_⟩
  · simpa only [Nat.add_succ,
    num_succ_def] using internalSetOpenedBoundMap_mem_function (ofNat_mem_ω _) s.source
  · simpa only [num_succ_def] using internalSetOpenedBoundMap_mem_function (ofNat_mem_ω _) s.target
  · exact opened_agree (d := 3) (e := 0) s.source (by simpa using s.target) s.read
  · rw [slot, internalSetOpenedFreeMap_eq_freeShiftTuple s.free.1]
    exact s.free.shift_weaken hΔ inc
  · rw [slot]
    exact shiftNamed (s.atSource _) s.nameAt hΔ inc

/-- It is enough to compare each hole in a valid scope. Negative
occurrences and repeated holes do not require any additional data. -/
theorem Scope.holes {n m : ℕ} {D name T Γ b f c g : V} {H K : HoleFamily n V} (z :
  InternalSetFormulaTemplate n m)
    (s : Scope D name m Γ b f c g)
    (pointwise : ∀ {l : ℕ} {Γ' b' f' c' g' : V} (τ : Fin n → Fin l), Scope D name l Γ' b' f' c' g' →
      InternalSetSignedEquivalenceIn T Γ' (internalSetSubst (ω : V) 0 b' f' (H τ))
        (internalSetSubst (ω : V) 0 c' g' (K τ))) :
    HoleComparisons T G H K z Γ b f c g := by
  induction z generalizing Γ b f c g with
  | rel => trivial
  | hole τ => exact pointwise τ s
  | neg _ ih => exact ih s
  | and _ _ ih jh | or _ _ ih jh => exact ⟨ih s, jh s⟩
  | all _ ih | exs _ ih => exact ih s.openBinder

theorem Scope.root {D Γ ε A p name g : V} (free : RowFreeReadbacks D Γ g ε)
    (hA : Term A) (hp : Term p) (hn : RowHFNameIn Γ p name) :
    Scope D name 0 Γ (quoteNativeTuple ![ε, A, p]) internalSetFreeIdentityMap ∅ g := by
  let b : Fin 3 → V := ![ε, A, p]
  have hb : ∀ i, Term (b i) := by simpa [b, Fin.forall_fin_succ] using And.intro free.2.1 ⟨hA, hp⟩
  refine ⟨hn.sequent.subset (by intro x hx; simp [hx]), quoteNativeTuple_mem_function b (fun i ↦
    mem_internalSetTerms.mpr (hb i)), ?_, internalSetFreeIdentityMap_mem_function, (fun i ↦
      i.elim0), ?_, ?_⟩
  · simpa using (IsInternalAssignment.empty (internalSetTerms (ω : V) 0)).2
  · rw [quoteNativeTuple_value]; exact free
  · rw [quoteNativeTuple_value]; exact hn

end
end FFL.FirstOrder.SetTheory.RankTaggedSchema

/-! ### InternalSetGCHConsistency -/

namespace FFL.FirstOrder.SetTheory
section

/-- Consistency of the actual native ZFC axiom set with one named sentence
adjoined. In particular, its schemas still range over all internal formula codes. -/
def setZFCAdjoinedConsistency (σ : Sentence ℒₛₑₜ) : Sentence ℒₛₑₜ := f“∃ T,
  !internalSetZFCAxioms.dfn T ∧ ∃ U,
    !(internalSetTheoryExtension.dfn σ) U T ∧ !InternalSetTaitConsistent.dfn U”

abbrev setZFGCHConsistency : Sentence ℒₛₑₜ :=
  setZFAdjoinedConsistency Axiom.generalizedContinuumHypothesis

abbrev setZFCGCHConsistency : Sentence ℒₛₑₜ :=
  setZFCAdjoinedConsistency Axiom.generalizedContinuumHypothesis

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem models_setZFCAdjoinedConsistency_iff (σ : Sentence ℒₛₑₜ) :
    V↓[ℒₛₑₜ] ⊧ setZFCAdjoinedConsistency σ ↔
      InternalSetTaitConsistent (internalSetTheoryExtension σ (internalSetZFCAxioms : V)) := by
  simp [setZFCAdjoinedConsistency, models_iff]

theorem models_setZFCConsistency_of_models_setZFCAdjoinedConsistency (σ : Sentence ℒₛₑₜ)
    (h : V↓[ℒₛₑₜ] ⊧ setZFCAdjoinedConsistency σ) : V↓[ℒₛₑₜ] ⊧ setZFCConsistency :=
  models_setZFCConsistency_iff.mpr
    (((models_setZFCAdjoinedConsistency_iff σ).mp h).anti (subset_internalSetTheoryExtension σ _))

theorem models_setZFConsistency_of_models_setZFAdjoinedConsistency (σ : Sentence ℒₛₑₜ)
    (h : V↓[ℒₛₑₜ] ⊧ setZFAdjoinedConsistency σ) : V↓[ℒₛₑₜ] ⊧ setZFConsistency :=
  models_setZFConsistency_iff.mpr
    (((models_setZFAdjoinedConsistency_iff σ).mp h).anti (subset_internalSetTheoryExtension σ _))

theorem models_setZFAdjoinedConsistency_of_models_setZFCAdjoinedConsistency (σ : Sentence ℒₛₑₜ)
    (h : V↓[ℒₛₑₜ] ⊧ setZFCAdjoinedConsistency σ) : V↓[ℒₛₑₜ] ⊧ setZFAdjoinedConsistency σ :=
  (models_setZFAdjoinedConsistency_iff σ).mpr (((models_setZFCAdjoinedConsistency_iff σ).mp h).anti
    (internalSetTheoryExtension_mono σ internalSetZFAxioms_subset_internalSetZFCAxioms))

theorem models_setZFGCHConsistency_of_models_setZFCGCHConsistency
    (h : V↓[ℒₛₑₜ] ⊧ setZFCGCHConsistency) : V↓[ℒₛₑₜ] ⊧ setZFGCHConsistency :=
  models_setZFAdjoinedConsistency_of_models_setZFCAdjoinedConsistency _ h

/-- If ZF proves that σ supplies both choice and τ, then consistency of
native ZF+σ implies consistency of native ZFC+τ, by replaying axioms. -/
theorem internalSetTaitConsistent_zfcAdjoined_of_zf_imp {σ τ : Sentence ℒₛₑₜ}
    (hChoice : 𝗭𝗙 ⊢ σ 🡒 Axiom.choice) (hτ : 𝗭𝗙 ⊢ σ 🡒 τ)
    (hCon : InternalSetTaitConsistent (internalSetTheoryExtension σ (internalSetZFAxioms : V))) :
    InternalSetTaitConsistent (internalSetTheoryExtension τ (internalSetZFCAxioms : V)) := by
  apply hCon.of_axioms_provable
  intro p hp hpForm
  rcases mem_internalSetTheoryExtension.mp hp with rfl | hp
  · exact internalSetTaitProvable_adjoined_of_zf_imp hτ
  rw [internalSetZFCAxioms_eq_adjoin_choice] at hp
  rcases mem_internalSetTheoryExtension.mp hp with rfl | hp
  · exact internalSetTaitProvable_adjoined_of_zf_imp hChoice
  · exact internalSetTaitProvable_axiom (isInternalSetSequent_singleton_iff.mpr hpForm)
      (by simp) (subset_internalSetTheoryExtension σ _ p hp)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleSchemaInterpretation -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation

/-- For a recognizer of axiom codes, say inside set theory that the
L-translation of every recognized code has a native ZF proof. -/
def constructibleAxiomTranslationSentence (χ : Semisentence ℒₛₑₜ 1) : Sentence ℒₛₑₜ := f“
  ∀ p, !χ p → !InternalSetZFProvable.dfn
    (!internalSetRelativize.dfn (!((setFormulaCodeExpr isConstructibleFormula).name)) p)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem models_constructibleAxiomTranslationSentence (χ : Semisentence ℒₛₑₜ 1) :
    V↓[ℒₛₑₜ] ⊧ constructibleAxiomTranslationSentence χ ↔
      ∀ p : V, V ⊧/![p] χ → InternalSetZFProvable
        (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) p) := by
  simp [constructibleAxiomTranslationSentence, models_iff]

/-- In particular, ZF proves the interpretation of the entire fixed axiom
list, not a conjunction of externally assumed correctness premises. -/
theorem zf_proves_constructibleFixedAxiomTranslations :
    𝗭𝗙 ⊢ constructibleAxiomTranslationSentence IsInternalSetFixedZFCAxiom.dfn := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  apply (models_constructibleAxiomTranslationSentence _).mpr
  intro p hp
  exact (show IsInternalSetFixedZFCAxiom p by simpa using hp).provable_constructibleRelativization

/-- The two missing uniform schema interpretations, expressed as a single
object-language sentence. Its provability is not assumed as an axiom. -/
def constructibleSchemaTranslations : Sentence ℒₛₑₜ :=
  constructibleAxiomTranslationSentence IsInternalSetSeparationAxiom.dfn ⋏
    constructibleAxiomTranslationSentence IsInternalSetReplacementAxiom.dfn

theorem models_constructibleSchemaTranslations_iff :
    V↓[ℒₛₑₜ] ⊧ constructibleSchemaTranslations ↔
      ∀ p ∈ (internalSetZFCAxioms : V), InternalSetZFProvable
        (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) p) := by
  simp only [constructibleSchemaTranslations, Semantics.And.models_and,
    models_constructibleAxiomTranslationSentence, Defined.eval_iff, Matrix.cons_val_zero]
  constructor
  · intro ⟨hSep, hRep⟩ p hp
    rcases mem_internalSetZFCAxioms.mp hp with hf | hs | hr
    · exact hf.provable_constructibleRelativization
    · exact hSep p hs
    · exact hRep p hr
  · intro h
    exact ⟨fun p hp ↦ h p (mem_internalSetZFCAxioms.mpr (.inr (.inl hp))),
      fun p hp ↦ h p (mem_internalSetZFCAxioms.mpr (.inr (.inr hp)))⟩

theorem zf_proves_constructibleAxiomTranslations_iff_schemas :
    𝗭𝗙 ⊢ constructibleAxiomTranslationSentence IsInternalSetZFCAxiom.dfn 🡘
      constructibleSchemaTranslations := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  apply (Semantics.models_iff ..).mpr
  rw [models_constructibleAxiomTranslationSentence, models_constructibleSchemaTranslations_iff]
  simp only [Defined.eval_iff, Matrix.cons_val_zero, mem_internalSetZFCAxioms]

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRowSchemaScopeComparison -/

namespace FFL.FirstOrder.SetTheory.RankTaggedSchema
section
open InternalSetFormulaTemplate SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)

private theorem fromScopedComparisons {n : ℕ} (z : InternalSetFormulaTemplate n 0) (H :
  HoleFamily n V)
    {D Γ f r c ε A p : V} (hr : IsInternalSetFormula D (n : V) r)
    (hH : ∀ {m : ℕ} (σ : Fin n → Fin m), IsInternalSetFormula (ω : V) ((3 + m : ℕ) : V) (H σ))
    (free : RowFreeReadbacks D Γ f ε) (hA : Term A) (hp : Term p) (name : RowHFNameIn Γ p c)
    (pointwise : ∀ {l : ℕ} {Δ B F C g : V} (σ : Fin n → Fin l) (_s : Scope D c l Δ B F C g),
      EqIn Δ (internalSetSubst (ω : V) 0 B F (H σ)) (internalSetSubst (ω : V) 0 C g
        (internalSetBoundRename σ r))) :
    EqIn Γ (internalSetSubst (ω : V) 0 (quoteNativeTuple ![ε, A,
      p]) internalSetFreeIdentityMap (guardedLayout G H z))
      (internalSetSubst (ω : V) 0 ∅ f (z.guardedValue G r)) := by
  let K : HoleFamily n V := fun σ ↦ internalSetBoundRename σ r
  have s0 := Scope.root free hA hp name
  have hD : D ⊆ (ω : V) := fun i hi ↦ (free.2.2 i hi).1
  have hK {m : ℕ} (σ : Fin n → Fin m) : IsInternalSetFormula D ((0 + m : ℕ) : V) (K σ) := by
    simpa only [Nat.zero_add] using hr.boundRename_on hD σ
  have hs : HoleComparisons (internalSetZFAxioms : V) G H K z Γ _ _ _ _ := s0.holes z (H :=
    H) (K := K) pointwise
  have hh := signed_of_holes (d := 3) (e := 0) (H := H) (K :=
    K) z (isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula)
    (fun {m} ↦ @hH m) (fun {m} ↦ @hK m) s0.sequent s0.source s0.target s0.subst free.1 s0.read hs
  exact (congrArg (fun u ↦
    EqIn Γ _ (internalSetSubst (ω : V) 0 ∅ f u)) (layout_boundRename z G r)).mp hh

private theorem unaryHoles_typed (I : NativeSetRelationAssignment (Language.setWithRelations
  (Language.SingleSetRelation 4)) V)
    {m : ℕ} (σ : Fin 1 →
      Fin m) : IsInternalSetFormula (ω : V) ((3 + m : ℕ) : V) (unaryHoles I σ) := by
  unfold unaryHoles
  exact I.value_formula _

private theorem unaryScopePoint {D a q c : V} {l : ℕ} {Δ B F C g : V} (ha : a ∈
  (ω : V)) (hr : rank q ∈ a)
    (hq : IsInternalSetFormula D (1 : V) q) (hc : internalSetHFDecode c = q) (σ : Fin 1 →
      Fin l) (s : Scope D c l Δ B F C g) :
    EqIn Δ (internalSetSubst (ω : V) 0 B F (unaryHoles (nativeSetPredicateExpansion
      (constructibleTruthRow_typed ha)) σ))
      (internalSetSubst (ω : V) 0 C g (internalSetBoundRename σ (internalSetRelativize G q))) := by
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  have hD : D ⊆ (ω : V) := fun i hi ↦ (s.free.2.2 i hi).1
  have hRel := hq.relativize (isInternalSetFormula_quoteSetSemisentence D isConstructibleFormula)
  let w : Fin 1 → V := fun i ↦ B ‘ ((σ i).val : V)
  have htuple : (fun i ↦ C ‘ ((σ i).val : V)) = ![w 0] :=
    (funext (fun i ↦ (s.read (σ i)).symm) : (fun i ↦ C ‘ ((σ i).val : V)) =
      w).trans (Matrix.fun_eq_vec_one _)
  have hL := unaryHoles_subst I σ s.source s.subst
  have hR := (internalSetSubst_boundRename_select σ hRel hD s.target s.free.1).trans
    (congrArg (fun e ↦
      internalSetSubst (ω : V) 0 (quoteNativeTuple e) g (internalSetRelativize G q)) htuple)
  exact (congrArg₂ (EqIn Δ) hL hR).mpr (unary ha hr hq s.free (s.atSource (localSlot (σ 0)))
    (s.atSource (paramSlot l 2)) hc s.nameAt)

/-- Both directions of the complete guarded separation matrix, before
identifying the interpreted surface syntax with its template layout. -/
theorem separationScope {D Γ f a q c ε A p : V} (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (hq : IsInternalSetFormula D (1 : V) q) (free : RowFreeReadbacks D Γ f ε)
    (hA : Term A) (hp : Term p) (hc : internalSetHFDecode c = q) (name : RowHFNameIn Γ p c) :
    EqIn Γ (internalSetSubst (ω : V) 0 (quoteNativeTuple ![ε, A, p]) internalSetFreeIdentityMap
      (guardedLayout G (unaryHoles (nativeSetPredicateExpansion (constructibleTruthRow_typed
        ha))) separationTemplate))
      (internalSetSubst (ω : V) 0 ∅ f (separationTemplate.guardedValue G (internalSetRelativize G
        q))) :=
  @fromScopedComparisons V _ _ _ 1 separationTemplate (@unaryHoles V _ _ _
    (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)))
    D Γ f (internalSetRelativize G q) c ε A p
    (hq.relativize (isInternalSetFormula_quoteSetSemisentence D isConstructibleFormula))
    (fun {_m} σ ↦ unaryHoles_typed (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)) σ)
    free hA hp name (fun {l} {Δ B F C g} σ s ↦
      @unaryScopePoint V _ _ _ D a q c l Δ B F C g ha hr hq hc σ s)

private theorem binaryHoles_typed (I : NativeSetRelationAssignment (Language.setWithRelations
  (Language.SingleSetRelation 4)) V)
    {m : ℕ} (σ : Fin 2 →
      Fin m) : IsInternalSetFormula (ω : V) ((3 + m : ℕ) : V) (binaryHoles I σ) := by
  unfold binaryHoles
  exact I.value_formula _

private theorem binaryScopePoint {D a q c : V} {l : ℕ} {Δ B F C g : V} (ha : a ∈
  (ω : V)) (hr : rank q ∈ a)
    (hq : IsInternalSetFormula D (2 : V) q) (hc : internalSetHFDecode c = q) (σ : Fin 2 →
      Fin l) (s : Scope D c l Δ B F C g) :
    EqIn Δ (internalSetSubst (ω : V) 0 B F (binaryHoles (nativeSetPredicateExpansion
      (constructibleTruthRow_typed ha)) σ))
      (internalSetSubst (ω : V) 0 C g (internalSetBoundRename σ (internalSetRelativize G q))) := by
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  have hD : D ⊆ (ω : V) := fun i hi ↦ (s.free.2.2 i hi).1
  have hRel := hq.relativize (isInternalSetFormula_quoteSetSemisentence D isConstructibleFormula)
  let w : Fin 2 → V := fun i ↦ B ‘ ((σ i).val : V)
  have htuple : (fun i ↦ C ‘ ((σ i).val : V)) = ![w 0, w 1] :=
    (funext (fun i ↦ (s.read (σ i)).symm) : (fun i ↦ C ‘ ((σ i).val : V)) =
      w).trans (Matrix.fun_eq_vec_two _)
  have hL := binaryHoles_subst I σ s.source s.subst
  have hR := (internalSetSubst_boundRename_select σ hRel hD s.target s.free.1).trans
    (congrArg (fun e ↦
      internalSetSubst (ω : V) 0 (quoteNativeTuple e) g (internalSetRelativize G q)) htuple)
  exact (congrArg₂ (EqIn Δ) hL hR).mpr (binary ha hr hq s.free (s.atSource (localSlot (σ 0)))
    (s.atSource (localSlot (σ 1)))
    (s.atSource (paramSlot l 2)) hc s.nameAt)

/-- Both directions of the complete guarded replacement matrix, before
identifying the interpreted surface syntax with its template layout. -/
theorem replacementScope {D Γ f a q c ε A p : V} (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (hq : IsInternalSetFormula D (2 : V) q) (free : RowFreeReadbacks D Γ f ε)
    (hA : Term A) (hp : Term p) (hc : internalSetHFDecode c = q) (name : RowHFNameIn Γ p c) :
    EqIn Γ (internalSetSubst (ω : V) 0 (quoteNativeTuple ![ε, A, p]) internalSetFreeIdentityMap
      (guardedLayout G (binaryHoles (nativeSetPredicateExpansion (constructibleTruthRow_typed
        ha))) replacementTemplate))
      (internalSetSubst (ω : V) 0 ∅ f (replacementTemplate.guardedValue G (internalSetRelativize
        G q))) :=
  @fromScopedComparisons V _ _ _ 2 replacementTemplate (@binaryHoles V _ _ _
    (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)))
    D Γ f (internalSetRelativize G q) c ε A p
    (hq.relativize (isInternalSetFormula_quoteSetSemisentence D isConstructibleFormula))
    (fun {_m} σ ↦ binaryHoles_typed (nativeSetPredicateExpansion (constructibleTruthRow_typed
      ha)) σ)
    free hA hp name (fun {l} {Δ B F C g} σ s ↦
      @binaryScopePoint V _ _ _ D a q c l Δ B F C g ha hr hq hc σ s)

end
end FFL.FirstOrder.SetTheory.RankTaggedSchema

/-! ### InternalChoiceConsistencyReduction -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation

/-- The formal proof-interpretation principle. T, U and the unary domain
guard G are all variables of the object language, not external theories. -/
def internalSetRelativizationConsistencyPrinciple : Sentence ℒₛₑₜ := f“
  ∀ T U G, !IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat 1).name)) G →
    !InternalSetTaitProvable.dfn U (!singleton.dfn (!internalSetExs.dfn G)) →
    (∀ p ∈ T, !IsInternalSetOpenFormula.dfn p →
      !InternalSetTaitProvable.dfn U (!singleton.dfn (!internalSetRelativize.dfn G p))) →
    !InternalSetTaitConsistent.dfn U → !InternalSetTaitConsistent.dfn T”

theorem zf_proves_internalSetRelativizationConsistencyPrinciple :
    𝗭𝗙 ⊢ internalSetRelativizationConsistencyPrinciple := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simpa [internalSetRelativizationConsistencyPrinciple, models_iff] using
    fun T U G hG hne hAx hU ↦ hU.of_relativization hG hne hAx

/-- Both the uniform schema hypothesis and the two consistency assertions
are sentences of ZF. The antecedent covers all internally recognized schema
codes and is not inferred from the translation of each external formula. -/
theorem zf_proves_choiceConsistencyReduction :
    𝗭𝗙 ⊢ constructibleSchemaTranslations 🡒 (setZFConsistency 🡒 setZFCConsistency) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simp only [Semantics.Imp.models_imply]
  intro hS hC
  apply models_setZFCConsistency_iff.mpr
  exact (models_setZFConsistency_iff.mp hC).of_relativization
    (isInternalSetFormula_quoteSetSemisentence (∅ : M) isConstructibleFormula)
    internalSetZFProvable_constructibleGuard_nonempty
    (fun p hp _ ↦ models_constructibleSchemaTranslations_iff.mp hS p hp)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Any putative counterexample has a specific obstruction: a schema
code occurring on a line of the claimed refutation, whose L-translation
has no ZF proof. The witness comes from the given derivation itself. -/
theorem exists_uninterpreted_schema_on_refutation {d : V}
    (hd : IsInternalSetTaitDerivation (internalSetZFCAxioms : V) d)
    (he : (∅ : V) ∈ range d) (hc : InternalSetTaitConsistent (internalSetZFAxioms : V)) :
    ∃ Γ ∈ range d, ∃ p ∈ Γ, (IsInternalSetSeparationAxiom p ∨ IsInternalSetReplacementAxiom p) ∧
      ¬ InternalSetZFProvable (internalSetRelativize (quoteSetSemisentence
        isConstructibleFormula) p) := by
  classical
  by_contra! hn
  have hC : InternalSetTaitConsistent ((internalSetZFCAxioms : V) ∩ ⋃ˢ range d) := by
    apply hc.of_relativization (isInternalSetFormula_quoteSetSemisentence (∅ : V)
      isConstructibleFormula)
      internalSetZFProvable_constructibleGuard_nonempty
    intro p hp _
    obtain ⟨hpT, hpD⟩ := mem_inter_iff.mp hp
    obtain ⟨Γ, hΓ, hpΓ⟩ := mem_sUnion_iff.mp hpD
    rcases mem_internalSetZFCAxioms.mp hpT with hf | hs
    · exact hf.provable_constructibleRelativization
    · exact hn Γ hΓ p hpΓ hs
  exact hC ⟨d, hd.restrict_axioms, he⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleGuardedMatrixConsistency -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation

/-- The actual set of negative guard formulas for the native names below k.
The membership graph also defines the same set when k is empty. -/
def internalSetGuardPrefix.dfn : Semisentence ℒₛₑₜ 3 := f“D G k.
  ∀ q, q ∈ D ↔ ∃ i ∈ k,
    !internalSetNeg.dfn q (!internalSetSyntacticSubst.dfn (!internalSetFvar.dfn i) G)”

/-- For all native n-ary bodies, require a ZF proof of the translated
open matrix under exactly its parameter guards. There is no quantification
over truth in a proper class. -/
def constructibleOpenMatrixProofs (n : ℕ) (μ : Semisentence ℒₛₑₜ 2) : Sentence ℒₛₑₜ := f“
  ∀ T G, !internalSetZFAxioms.dfn T → !((setFormulaCodeExpr isConstructibleFormula).name) G →
  ∀ p m k, !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat n).name)) p →
    !μ m p → !IsInternalSetLeastFreeBound.dfn (!isEmpty) m k →
      !InternalSetTaitProvable.dfn T
        (!insert.dfn (!internalSetRelativize.dfn G m) (!internalSetGuardPrefix.dfn G k))”

def constructibleOpenSchemaProofs : Sentence ℒₛₑₜ :=
  constructibleOpenMatrixProofs 1 internalSetSeparationMatrix.dfn ⋏
  constructibleOpenMatrixProofs 2 internalSetReplacementMatrix.dfn

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance internalSetGuardPrefix.defined :
    ℒₛₑₜ-function₂[V] internalSetGuardPrefix via internalSetGuardPrefix.dfn := by
  refine ⟨fun e ↦ ?_⟩
  suffices (∀ q : V, q ∈ e 0 ↔ ∃ i ∈ e 2,
      q = internalSetNeg (internalSetSyntacticSubst (internalSetFvar i) (e 1))) ↔
      e 0 = internalSetGuardPrefix (e 1) (e 2) by
    simpa [internalSetGuardPrefix.dfn] using this
  rw [mem_ext_iff]
  simp only [mem_internalSetGuardPrefix, internalSetGuardAt]

private theorem models_openMatrix (n : ℕ) (μ : Semisentence ℒₛₑₜ 2) (F : V → V)
    [ℒₛₑₜ-function₁[V] F via μ] :
    V↓[ℒₛₑₜ] ⊧ constructibleOpenMatrixProofs n μ ↔
      ∀ p : V, IsInternalSetFormula (ω : V) (n : V) p →
        ∀ k : V, IsInternalSetLeastFreeBound 0 (F p) k →
          InternalSetTaitProvable (internalSetZFAxioms : V)
            (insert (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) (F p))
              (internalSetGuardPrefix (quoteSetSemisentence isConstructibleFormula) k)) := by
  suffices (∀ p m k : V, IsInternalSetFormula (ω : V) (n : V) p → m = F p →
        IsInternalSetLeastFreeBound 0 m k →
        InternalSetTaitProvable (internalSetZFAxioms : V)
          (insert (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) m)
            (internalSetGuardPrefix (quoteSetSemisentence isConstructibleFormula) k))) ↔
      ∀ p : V, IsInternalSetFormula (ω : V) (n : V) p →
        ∀ k : V, IsInternalSetLeastFreeBound 0 (F p) k →
          InternalSetTaitProvable (internalSetZFAxioms : V)
            (insert (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) (F p))
              (internalSetGuardPrefix (quoteSetSemisentence isConstructibleFormula) k)) by
    simpa [constructibleOpenMatrixProofs, models_iff, zero_def] using this
  constructor
  · exact fun h p hp k hk ↦ h p (F p) k hp rfl hk
  · rintro h p _ k hp rfl hk
    exact h p hp k hk

/-- The native closure elimination and introduction prove an equivalence, not
just a sufficient-condition reduction. The same argument covers both schemas. -/
private theorem recognized_schema_iff_openMatrix (n : ℕ) (χ : Semisentence ℒₛₑₜ 1)
    (μ : Semisentence ℒₛₑₜ 2) (F : V → V) [ℒₛₑₜ-function₁[V] F via μ]
    (hχ : ∀ q : V, (V ⊧/![q] χ) ↔ ∃ p, IsInternalSetFormula (ω : V) (n : V) p ∧
      IsInternalSetUnivClosure q (F p))
    (hF : ∀ p : V, IsInternalSetFormula (ω : V) (n : V) p → IsInternalSetOpenFormula (F p)) :
    V↓[ℒₛₑₜ] ⊧ constructibleAxiomTranslationSentence χ ↔
      V↓[ℒₛₑₜ] ⊧ constructibleOpenMatrixProofs n μ := by
  rw [models_constructibleAxiomTranslationSentence, models_openMatrix n μ F]
  have hG := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  constructor
  · intro h p hp k hk
    obtain ⟨q, hq, _⟩ := (hF p hp).existsUnique_univClosure
    exact (hq.provable_relativize_iff_matrix hk hG).mp (h q ((hχ q).mpr ⟨p, hp, hq⟩))
  · intro h q hq
    obtain ⟨p, hp, hcl⟩ := (hχ q).mp hq
    exact hcl.provable_relativize_of_matrix hG (h p hp)

theorem models_constructibleSchemaTranslations_iff_open :
    V↓[ℒₛₑₜ] ⊧ constructibleSchemaTranslations ↔ V↓[ℒₛₑₜ] ⊧ constructibleOpenSchemaProofs := by
  simp only [constructibleSchemaTranslations, constructibleOpenSchemaProofs,
    Semantics.And.models_and]
  apply and_congr
  · apply recognized_schema_iff_openMatrix 1 _ _ internalSetSeparationMatrix
    · intro q
      simp only [Defined.eval_iff, Matrix.cons_val_zero, IsInternalSetSeparationAxiom,
        num_succ_def, cast_zero_def]
      simp [succ, one_def, zero_def]
    · exact fun _ hp ↦ hp.separationMatrix
  · apply recognized_schema_iff_openMatrix 2 _ _ internalSetReplacementMatrix
    · intro q
      simp only [Defined.eval_iff, Matrix.cons_val_zero, IsInternalSetReplacementAxiom,
        num_succ_def, cast_zero_def]
      have htwo : (2 : V) = succ (succ 0) := by
        apply mem_ext
        intro x
        simp [succ, two_def, one_def, zero_def, or_comm]
      rw [htwo]
    · exact fun _ hp ↦ hp.replacementMatrix

theorem zf_proves_schemaTranslations_iff_open :
    𝗭𝗙 ⊢ constructibleSchemaTranslations 🡘 constructibleOpenSchemaProofs := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact (Semantics.models_iff ..).mpr models_constructibleSchemaTranslations_iff_open

theorem zf_proves_choiceConsistency_of_openSchemaProofs :
    𝗭𝗙 ⊢ constructibleOpenSchemaProofs 🡒 (setZFConsistency 🡒 setZFCConsistency) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  have h := models_of_provable (M := M) inferInstance zf_proves_choiceConsistencyReduction
  simp only [Semantics.Imp.models_imply] at h ⊢
  exact fun ho ↦ h (models_constructibleSchemaTranslations_iff_open.mpr ho)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleReindexedSchemaProofs -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Any reindexing of the free names of a fixed ZFC theorem can be closed
and interpreted in L. The *new* universal closure uses the model's least
bound, not the arity of the external proof. -/
theorem nativeZFProvable_constructibleReindexedClosure (φ : Proposition ℒₛₑₜ)
    (hφ : 𝗭𝗙𝗖 ⊢ φ.univCl) (c : ℕ → V) {q : V}
    (hq : IsInternalSetUnivClosure q (quoteFormula setFuncCode setRelCode c φ)) :
    InternalSetZFProvable (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) q)
      := by
  have hG := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  apply hq.provable_relativize_of_matrix hG
  intro j hj
  obtain ⟨b, hb, hjNames, hEq⟩ := exists_internalSetTerms_reindex φ c hj.1 hj.2.1
  rw [← hEq]
  exact (IsInternalSetUnivClosure.quoteFormula φ).elim_guarded_terms_in_prefix
    (isInternalSetLeastFreeBound_quoteFormula φ) hG hb hj.1 hjNames
    (internalSetZFProvable_relativize_quote_of_zfc_provable hφ)

/-- External shape, but not necessarily an external code: each free name may
be any native natural. This is deliberately a metatheoretic condition. -/
def HasExternalSetFormulaShape (n : ℕ) (p : V) : Prop :=
  ∃ (φ : Semiproposition ℒₛₑₜ n) (c : ℕ → V), (∀ i, c i ∈ (ω : V)) ∧
    p = quoteFormula setFuncCode setRelCode c φ

theorem HasExternalSetFormulaShape.separation_interpreted {p q : V}
    (hp : HasExternalSetFormulaShape 1 p)
    (hq : IsInternalSetUnivClosure q (internalSetSeparationMatrix p)) :
    InternalSetZFProvable (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) q)
      := by
  obtain ⟨φ, c, hc, rfl⟩ := hp
  rw [internalSetSeparationMatrix_quoteFormulaWithNames c hc φ] at hq
  apply nativeZFProvable_constructibleReindexedClosure _ _ c hq
  rw [separationTemplate_instantiate]
  exact Entailment.by_axm (Or.inl (Or.inl (Or.inr ⟨φ⟩)))

theorem HasExternalSetFormulaShape.replacement_interpreted {p q : V}
    (hp : HasExternalSetFormulaShape 2 p)
    (hq : IsInternalSetUnivClosure q (internalSetReplacementMatrix p)) :
    InternalSetZFProvable (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) q)
      := by
  obtain ⟨φ, c, hc, rfl⟩ := hp
  rw [internalSetReplacementMatrix_quoteFormulaWithNames c hc φ] at hq
  apply nativeZFProvable_constructibleReindexedClosure _ _ c hq
  rw [replacementTemplate_instantiate]
  exact Entailment.by_axm (Or.inl (Or.inr ⟨φ⟩))

/-- A native ZFC refutation in a model of Con(ZF) would have to contain
a schema with nonstandard *body shape*. Large variable labels alone can
never supply the obstruction. The witness occurs in the given derivation. -/
theorem exists_nonstandard_shape_schema_on_refutation {d : V}
    (hd : IsInternalSetTaitDerivation (internalSetZFCAxioms : V) d)
    (he : (∅ : V) ∈ range d) (hc : InternalSetTaitConsistent (internalSetZFAxioms : V)) :
    ∃ Γ ∈ range d, ∃ q ∈ Γ,
      (∃ p, IsInternalSetFormula (ω : V) (1 : V) p ∧
        IsInternalSetUnivClosure q (internalSetSeparationMatrix p) ∧
          ¬ HasExternalSetFormulaShape 1 p) ∨
      (∃ p, IsInternalSetFormula (ω : V) (2 : V) p ∧
        IsInternalSetUnivClosure q (internalSetReplacementMatrix p) ∧
          ¬ HasExternalSetFormulaShape 2 p) := by
  obtain ⟨Γ, hΓ, q, hq, hsch, hbad⟩ := exists_uninterpreted_schema_on_refutation hd he hc
  refine ⟨Γ, hΓ, q, hq, ?_⟩
  rcases hsch with ⟨p, hp, hcl⟩ | ⟨p, hp, hcl⟩
  · exact Or.inl ⟨p, hp, hcl, fun h ↦ hbad (h.separation_interpreted hcl)⟩
  · exact Or.inr ⟨p, hp, hcl, fun h ↦ hbad (h.replacement_interpreted hcl)⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTheoryRankFragments -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Internally finite proof support is already in an earlier stage of a
continuous chain. No uniform choice of proof lines or witnesses is used. -/
theorem IsContinuousTransitiveChain.provable_iff_exists_fragment {F : V → V}
    (hF : IsContinuousTransitiveChain F) (hDef : ℒₛₑₜ-function₁[V] F)
    {δ T Γ : V} (hδ : IsLimitOrdinal δ) (hT : T ⊆ F δ) :
    InternalSetTaitProvable T Γ ↔ ∃ i ∈ δ, InternalSetTaitProvable (T ∩ F i) Γ := by
  constructor
  · intro h
    obtain ⟨B, hBT, hfin, hB⟩ := internalSetTaitProvable_iff_exists_finite_subtheory.mp h
    obtain ⟨i, hi, hBi⟩ := hF.captures_finite hDef hδ hfin (subset_trans hBT hT)
    exact ⟨i, hi, hB.mono (fun x hx ↦ mem_inter_iff.mpr ⟨hBT x hx, hBi x hx⟩)⟩
  · rintro ⟨_, _, h⟩
    exact h.mono (fun _ hx ↦ (mem_inter_iff.mp hx).1)

/-- T is consistent iff every cut of T at a native finite rank is
consistent. This quantifies over the model's ω, not external naturals. -/
theorem internalSetTaitConsistent_iff_all_rankFragments {T : V}
    (hT : T ⊆ cumulativeHierarchy (ω : V)) : InternalSetTaitConsistent T ↔
      ∀ n ∈ (ω : V), InternalSetTaitConsistent (T ∩ cumulativeHierarchy n) := by
  constructor
  · exact fun h _ _ ↦ h.anti (fun _ hx ↦ (mem_inter_iff.mp hx).1)
  · intro h hp
    obtain ⟨n, hn, hnp⟩ :=
      (cumulativeHierarchy_isContinuousTransitiveChain.provable_iff_exists_fragment
      cumulativeHierarchy.definable isLimitOrdinal_omega hT).mp hp
    exact h n hn hnp

/-- A single object-language quantifier over all finite-rank cuts. -/
def internalSetFiniteRankConsistency (theory : Semisentence ℒₛₑₜ 1) : Sentence ℒₛₑₜ := f“
  ∀ T, !theory T → ∀ n ∈ !isω, ∀ H, !IsCumulativeHierarchyValue.dfn H n →
    !InternalSetTaitConsistent.dfn (!inter.dfn T H)”

theorem models_internalSetFiniteRankConsistency (theory : Semisentence ℒₛₑₜ 1) (T : V)
    [ℒₛₑₜ-function₀[V] T via theory] : V↓[ℒₛₑₜ] ⊧ internalSetFiniteRankConsistency theory ↔
      ∀ n ∈ (ω : V), InternalSetTaitConsistent (T ∩ cumulativeHierarchy n) := by
  suffices (∀ n ∈ (ω : V), IsOrdinal n →
        InternalSetTaitConsistent (T ∩ cumulativeHierarchy n)) ↔
      ∀ n ∈ (ω : V), InternalSetTaitConsistent (T ∩ cumulativeHierarchy n) by
    simpa [internalSetFiniteRankConsistency, models_iff, IsCumulativeHierarchyValue] using this
  constructor
  · intro h n hn
    exact h n hn (IsOrdinal.nat hn)
  · intro h n hn _
    exact h n hn

theorem zf_proves_setZFCConsistency_iff_all_rankFragments :
    𝗭𝗙 ⊢ setZFCConsistency 🡘 internalSetFiniteRankConsistency internalSetZFCAxioms.dfn := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  apply (Semantics.models_iff ..).mpr
  rw [models_setZFCConsistency_iff,
    models_internalSetFiniteRankConsistency _ (internalSetZFCAxioms : M)]
  exact internalSetTaitConsistent_iff_all_rankFragments
    internalSetZFCAxioms_subset_cumulativeHierarchy_omega

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleGuardedConsistencyConclusion -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation

/-- The two uniform proof callbacks, at every native body code and its actual
free-name bound. `false` selects Separation, `true` selects Replacement. -/
def NativeGuardedSchemaMatrices (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : Prop :=
  ∀ (repl : Bool) {q k : V}, IsInternalSetFormula (ω : V) (RankTaggedSchema.arity repl : V) q →
    let m := if repl then internalSetReplacementMatrix q else internalSetSeparationMatrix q
    IsInternalSetLeastFreeBound 0 m k →
      InternalSetTaitProvable (internalSetZFAxioms : V)
        (insert (internalSetRelativize (quoteSetSemisentence isConstructibleFormula) m)
          (internalSetGuardPrefix (quoteSetSemisentence isConstructibleFormula) k))

/-- Exact object-language meaning of the callbacks, including matrices of
nonstandard depth and arity of the outer parameter prefix. -/
theorem models_constructibleOpenSchemaProofs_iff_guarded {V : Type*}
    [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    V↓[ℒₛₑₜ] ⊧ constructibleOpenSchemaProofs ↔ NativeGuardedSchemaMatrices V := by
  rw [← models_constructibleSchemaTranslations_iff_open, models_constructibleSchemaTranslations_iff]
  have hG := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  constructor
  · intro h repl p k hp
    cases repl
    · dsimp only []
      intro hk
      obtain ⟨q, hq, _⟩ := hp.separationMatrix.existsUnique_univClosure
      exact (hq.provable_relativize_iff_matrix hk hG).mp
        (h q (mem_internalSetZFCAxioms.mpr (.inr (.inl ⟨p, hp, hq⟩))))
    · dsimp only []
      intro hk
      obtain ⟨q, hq, _⟩ := hp.replacementMatrix.existsUnique_univClosure
      exact (hq.provable_relativize_iff_matrix hk hG).mp
        (h q (mem_internalSetZFCAxioms.mpr (.inr (.inr ⟨p, hp, hq⟩))))
  · intro h q hq
    rcases mem_internalSetZFCAxioms.mp hq with hf | ⟨p, hp, hcl⟩ | ⟨p, hp, hcl⟩
    · exact hf.provable_constructibleRelativization
    · exact hcl.provable_relativize_of_matrix hG (fun _ hk ↦ h false hp hk)
    · exact hcl.provable_relativize_of_matrix hG (fun _ hk ↦ h true hp hk)

/-- It suffices to construct the two native proof transformations in
every model of ZF. This produces a ZF proof, not just an implication about
external consistency, and neither consistency assumption is a premise. -/
theorem zf_proves_choiceConsistency_of_guardedMatrices
    (h : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
      NativeGuardedSchemaMatrices V) :
    𝗭𝗙 ⊢ setZFConsistency 🡒 setZFCConsistency := by
  apply zf_proves_choiceConsistency_of_openSchemaProofs ⨀ _
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact models_constructibleOpenSchemaProofs_iff_guarded.mpr (h M)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardedPrefixEnvironment -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
namespace GuardedPrefix
open RealizedAssignment
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def slotProof (φ : Semisentence ℒₛₑₜ 1) (Γ v : V) : Prop :=
  InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst v
    (quoteSetSemisentence φ)) Γ)

instance slotProof.definable (φ : Semisentence ℒₛₑₜ 1) : ℒₛₑₜ-relation[V] (slotProof φ) :=
  Language.DefinableRel.comp (P := InternalSetTaitProvable) (.const internalSetZFAxioms)
    (Language.DefinableFunction₂.comp (F := insert) (Language.DefinableFunction₂.comp (F :=
      internalSetSyntacticSubst)
      (.projection 1) (.const (quoteSetSemisentence φ))) (.projection 0))

theorem slotProof_iff {Γ v : V} (φ : Semisentence ℒₛₑₜ 1) (hv : IsInternalSetTerm (ω : V) 0 v) :
    slotProof φ Γ v ↔
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![v] φ) Γ) := by
  unfold slotProof
  rw [internalSetSyntacticSubst_eq_quoteAssignment hv]
  rfl

def termGuards (Γ n b : V) : Prop := ∀ i ∈ n, slotProof isConstructibleFormula Γ (b ‘ i)

instance termGuards.definable : ℒₛₑₜ-relation₃[V] termGuards := by unfold termGuards; zdef

/-- A conservative eigencontext in which a finite tuple is realized by a single open term. -/
def Assembled (Γ n b : V) : Prop :=
  ∃ Δ σ v : V, IsConservativeEigenContext Γ Δ σ ∧
    InternalSetRealizedAssignment Δ n (nativeOpenTupleAction σ b) v ∧
    slotProof finiteAssignment Δ v ∧ slotProof constructibleRange Δ v

instance Assembled.definable : ℒₛₑₜ-relation₃[V] Assembled := by
  unfold Assembled
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.and
  · exact Language.DefinableRel₃.comp (P :=
    IsConservativeEigenContext) (.projection 3) (.projection 2) (.projection 1)
  apply Language.Definable.and
  · exact Language.DefinableRel₄.comp (P :=
    InternalSetRealizedAssignment) (.projection 2) (.projection 4)
      (Language.DefinableFunction₃.comp (F :=
        internalSetTermSubstMap) (.const ∅) (.projection 1) (.projection 5)) (.projection 0)
  apply Language.Definable.and <;> exact Language.DefinableRel.comp (.projection 2) (.projection 0)

private theorem base {Γ b : V} (hΓ : IsInternalSetSequent Γ) (hb : b ∈
  internalSetTerms (ω : V) (0 : V) ^ (0 : V)) :
    Assembled Γ 0 b := by
  let W : Fin 0 → V := ![]
  have hw : ∀ i, IsInternalSetTerm (ω : V) 0 (W i) := fun i ↦ i.elim0
  have H : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt W (∃¹
    prefixSeed)) Γ) :=
    nativeZFRule_replay _ zf_prefixSeed hΓ (quoteInternalAssignment_valid W (fun i ↦
      mem_internalSetTerms.mpr (hw i))).2
  let e := internalSetFvar (0 : V)
  have he : IsInternalSetTerm (ω : V) 0 e := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  obtain ⟨ctx, hp⟩ := (IsConservativeEigenContext.refl hΓ).open_exists W hw prefixSeed H
  let Δ := insert (internalSetNeg (nativeRuleAt (e :> fun i ↦
    internalSetTermFreeShift (W i)) prefixSeed)) (internalSetShiftSequent Γ)
  have ey : (e :> fun i ↦ internalSetTermFreeShift (W i)) = ![e] := (Matrix.fun_eq_vec_one _)
  change InternalSetTaitProvable _ (insert (nativeRuleAt (e :> fun i ↦
    internalSetTermFreeShift (W i)) prefixSeed) Δ) at hp
  rw [ey] at hp
  change InternalSetTaitProvable _ (insert (nativeRuleInstance _ (_ ⋏ _)) Δ) at hp
  rw [nativeRuleInstance_and] at hp
  exact ⟨_, _, e, ctx, ⟨ctx.2.1, zero_mem_ω, ctx.tuple_typed hb, he, fun _ hi ↦
    (not_mem_empty hi).elim⟩,
    (slotProof_iff _ he).mpr hp.and_elim_left_context,
      (slotProof_iff _ he).mpr hp.and_elim_right_context⟩

private theorem step {Γ n b t : V} (hn : n ∈ (ω : V)) (ht : IsInternalSetTerm (ω : V) 0 t)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hc : slotProof isConstructibleFormula Γ t)
    (a : Assembled Γ n b) : Assembled Γ (succ n) (internalSetBoundCons n t b) := by
  obtain ⟨Δ, σ, v, ctx, hOld, hF, hR⟩ := a
  let t' := nativeOpenTermAction σ t
  have ht' := ctx.term_typed ht
  have hv := hOld.2.2.2.1
  have hG := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  have hC := (ctx.2.2.2 _ ((hG.mono_free (empty_subset _)).syntacticSubst ht)).mp hc
  rw [ctx.action_unary hG ht] at hC
  have hf := (slotProof_iff _ hv).mp hF
  have hr := (slotProof_iff _ hv).mp hR
  have hEx := native_prefixStep ht' hv ctx.2.1 hC hf hr
  let W : Fin 2 → V := ![t', v]
  have hW : ∀ j, IsInternalSetTerm (ω : V) 0 (W j) := by
    simpa [W, Fin.forall_fin_succ] using And.intro ht' hv
  let e := internalSetFvar (0 : V)
  let y := e :> fun i ↦ internalSetTermFreeShift (W i)
  let Θ := insert (internalSetNeg (nativeRuleAt y prefixStep)) (internalSetShiftSequent Δ)
  have he : IsInternalSetTerm (ω : V) 0 e := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  obtain ⟨ctx', H⟩ := ctx.open_exists W hW prefixStep hEx
  have hΘ : IsInternalSetSequent Θ := ctx'.2.1
  have sub : internalSetShiftSequent Δ ⊆ Θ := fun _ hx ↦ mem_insert.mpr (.inr hx)
  have hs := hOld.shift.weaken hΘ sub
  have hf' := ctx_shift_at ![v] (by simpa) finiteAssignment hΘ sub hf
  have ev : (fun j ↦ internalSetTermFreeShift ((![v] : Fin 1 → V) j)) =
    ![internalSetTermFreeShift v] := (Matrix.fun_eq_vec_one _)
  rw [ev, ← native_rule_at_eq _ (by simpa using hv.termFreeShift)] at hf'
  change InternalSetTaitProvable _ (insert (nativeRuleInstance _ (_ ⋏ _)) Θ) at H
  rw [nativeRuleInstance_and] at H
  have graph := H.and_elim_left_context
  have rangeProof := H.and_elim_right_context
  have hy : ∀ j, IsInternalSetTerm (ω : V) 0 (y j) := Fin.cases he (fun i ↦ (hW i).termFreeShift)
  have ey : y = ![e, internalSetTermFreeShift t', internalSetTermFreeShift v] :=
    (Matrix.fun_eq_vec_three _)
  change InternalSetTaitProvable _
    (insert (nativeRuleAt y internalSetIntrinsicPrepend.dfn) Θ) at graph
  rw [← native_rule_at_eq y hy, ey] at graph
  obtain ⟨next, hnF⟩ := hs.prepend_graph ht'.termFreeShift he hf' graph
  change InternalSetTaitProvable _ (insert (nativeRuleAt y (projectRuleFormula _
    constructibleRange)) Θ) at rangeProof
  rw [nativeRuleAt_project y hy, show y ∘ (![0] : Fin 1 → Fin 3) =
    ![e] from (Matrix.fun_eq_vec_one _)] at rangeProof
  rw [native_rule_at_eq _ (by simpa)] at hnF
  refine ⟨Θ, _, e, ctx', ?_, (slotProof_iff _ he).mpr hnF, (slotProof_iff _ he).mpr rangeProof⟩
  rw [ctx.shifted_cons hn ht hb]
  exact next

/-- Native-length assembly; b need not be a quotation and there is no external
enumeration of its free labels or of the contextual constructibility proofs. -/
theorem assemble {Γ n b : V} (hΓ : IsInternalSetSequent Γ) (hn : n ∈ (ω : V))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hGuards : termGuards Γ n b) : Assembled Γ n
      b := by
  let R := fun k : V ↦ ∀ a : V, a ∈ internalSetTerms (ω : V) (0 : V) ^ k → termGuards Γ k a →
    Assembled Γ k a
  have hR : ℒₛₑₜ-predicate[V] R := by unfold R; zdef
  have H : ∀ k ∈ (ω : V), R k := by
    apply naturalNumber_induction (P := R) hR
    · exact fun a ha _ ↦ base hΓ ha
    · intro k hk ih a ha hG
      let := IsOrdinal.nat hk
      obtain ⟨t, ht, b, hb, rfl⟩ :=
        (show IsInternalAssignment (internalSetTerms (ω : V) 0) (succ k) a from ⟨ω_succ_closed
          hk, ha⟩).exists_prepend hk
      have h0 := hG (0 : V) (IsOrdinal.empty_mem_iff_nonempty.mpr ⟨k, mem_succ_self k⟩)
      rw [assignmentPrepend_zero hb ht] at h0
      apply step hk (mem_internalSetTerms.mp ht) hb.2 h0
      apply ih b hb.2
      intro i hi
      let := IsOrdinal.of_mem hi
      have hh := hG (succ i) (mem_succ_iff.mpr (IsOrdinal.subset_iff.mp
        (Ordinal.subset_succ_iff.mpr hi)))
      rwa [assignmentPrepend_succ hb ht hi] at hh
  exact H n hn b hb hGuards

/-- Exactly the negative guard-prefix assumptions in the native schema matrix.
A term can occur more than once; only the named free variables must lie below k. -/
theorem assemble_in_guardPrefix {k n b : V} (hk : k ∈ (ω : V)) (hn : n ∈ (ω : V))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hs : ∀ i ∈ n, ∃ j ∈ k, b ‘ i = internalSetFvar j) :
    Assembled (internalSetGuardPrefix (quoteSetSemisentence isConstructibleFormula) k) n b := by
  let G := quoteSetSemisentence (V := V) isConstructibleFormula
  have hG := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  have hΓ := internalSetGuardPrefix_sequent hG hk
  apply assemble hΓ hn hb
  intro i hi
  obtain ⟨j, hj, he⟩ := hs i hi
  rw [he]
  have ht : IsInternalSetTerm (ω : V) 0 (internalSetFvar j) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, IsOrdinal.ω.transitive _ hk _ hj⟩
  exact internalSetTaitProvable_closed (p := internalSetSyntacticSubst (internalSetFvar j) G)
    (hΓ.insert ((hG.mono_free (empty_subset _)).syntacticSubst ht))
    (mem_insert.mpr (.inl rfl)) (mem_insert.mpr (.inr (internalSetGuardAt_mem_guardPrefix G hj)))

end GuardedPrefix

namespace GuardedPrefix
open RealizedAssignment
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A genuine total free environment in a conservative extension of the
original guarded context. Reads match *all* members of the internal tuple;
every proof about transported old formulas can be taken back to Γ. -/
theorem Assembled.total {Γ n b : V} (a : Assembled Γ n b) (hb : b ∈
  internalSetTerms (ω : V) (0 : V) ^ n) :
    ∃ Θ τ e : V, IsConservativeEigenContext Γ Θ τ ∧
      InternalSetRealizedAssignment Θ n (nativeOpenTupleAction τ b) e ∧
      slotProof nativeSchemaEnvironmentFormula Θ e := by
  obtain ⟨Δ, σ, v, ctx, h, hF, hR⟩ := a
  let W : Fin 1 → V := ![v]
  have hv := h.2.2.2.1
  have hW : ∀ i, IsInternalSetTerm (ω : V) 0 (W i) := by simpa [W] using hv
  let φ := projectRuleFormula (![0] : Fin 1 →
    Fin 2) nativeSchemaEnvironmentFormula ⋏ projectRuleFormula ![1, 0] extendsEnvironment
  have H := nativeZFRule_replay _ zf_totalEnvironment h.1 (quoteInternalAssignment_valid W (fun i
    ↦ mem_internalSetTerms.mpr (hW i))).2
  rw [nativeRuleInstance_imp, nativeRuleInstance_imp] at H
  have hEx := (H.modusPonens_context ((slotProof_iff _ hv).mp hF)).modusPonens_context
    ((slotProof_iff _ hv).mp hR)
  let e := internalSetFvar (0 : V)
  let y := e :> fun i ↦ internalSetTermFreeShift (W i)
  let Θ := insert (internalSetNeg (nativeRuleAt y φ)) (internalSetShiftSequent Δ)
  have he : IsInternalSetTerm (ω : V) 0 e := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have hy : ∀ i, IsInternalSetTerm (ω : V) 0 (y i) := Fin.cases he (fun j ↦ (hW j).termFreeShift)
  obtain ⟨ctx', g⟩ := ctx.open_exists W hW φ hEx
  change InternalSetTaitProvable _ (insert (nativeRuleInstance _ (_ ⋏ _)) Θ) at g
  rw [nativeRuleInstance_and] at g
  have hEnv := g.and_elim_left_context
  have hExt := g.and_elim_right_context
  change InternalSetTaitProvable _ (insert (nativeRuleAt y (projectRuleFormula _ _)) Θ) at hEnv hExt
  rw [nativeRuleAt_project y hy, show y ∘ (![0] : Fin 1 → Fin 2) =
    ![e] from (Matrix.fun_eq_vec_one _)] at hEnv
  rw [nativeRuleAt_project y hy, show y ∘ (![1, 0] : Fin 2 → Fin 2) =
    ![internalSetTermFreeShift v, e] from (Matrix.fun_eq_vec_two _),
    ← native_rule_at_eq _ (by simpa [Fin.forall_fin_succ] using And.intro hv.termFreeShift he)]
      at hExt
  have hs : internalSetShiftSequent Δ ⊆ Θ := fun _ hx ↦ mem_insert.mpr (.inr hx)
  have hr := (h.shift.weaken ctx'.2.1 hs).extend_environment he hExt
  refine ⟨Θ, _, e, ctx', ?_, (slotProof_iff _ he).mpr hEnv⟩
  have eqTuples : nativeOpenTupleAction (internalSetFreeShiftTuple σ) b =
    internalSetFreeShiftTuple (nativeOpenTupleAction σ b) := by
    apply nativeFunction_eq_of_values (ctx'.tuple_typed hb)
      (internalSetFreeShiftTuple_mem_function (ctx.tuple_typed hb))
    intro i hi
    have ht := mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))
    rw [IsConservativeEigenContext.tuple_value hb hi,
      internalSetFreeShiftTuple_value (ctx.tuple_typed hb) hi,
      IsConservativeEigenContext.tuple_value hb hi, ctx.shift_term ht]
  rwa [eqTuples]

/-- In the actual guard-prefix context, the resulting environment realizes
the old free names on their entire native initial segment. Thus the tuple in
the conclusion is literally the restriction of the context's renaming map. -/
theorem total_in_guardPrefix {k : V} (hk : k ∈ (ω : V)) :
    let Γ := internalSetGuardPrefix (quoteSetSemisentence isConstructibleFormula) k
    ∃ Θ τ e : V, IsConservativeEigenContext Γ Θ τ ∧ InternalSetRealizedAssignment Θ k (τ ↾ k) e ∧
      slotProof nativeSchemaEnvironmentFormula Θ e := by
  let B := (internalSetFreeIdentityMap : V) ↾ k
  have hs : k ⊆ (ω : V) := fun i hi ↦ IsOrdinal.ω.transitive _ hk i hi
  have res {f A : V} (hf : f ∈ A ^ (ω : V)) {i : V} (hi : i ∈ k) : (f ↾ k) ‘ i = f ‘ i := by
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function hf i (hs i hi)
    exact (value_eq_of_kpair_mem (restrict_mem_function_of_subset hf hs)
      (kpair_mem_restrict_iff.mpr ⟨hiy, hi⟩)).trans
      (value_eq_of_kpair_mem hf hiy).symm
  have hb := restrict_mem_function_of_subset (internalSetFreeIdentityMap_mem_function (V := V)) hs
  have read (i : V) (hi : i ∈ k) : B ‘ i = internalSetFvar i :=
    (res internalSetFreeIdentityMap_mem_function hi).trans (internalSetFreeIdentityMap_value (hs
      i hi))
  obtain ⟨Θ, τ, e, ctx, hE, hF⟩ := (assemble_in_guardPrefix hk hk hb (fun i hi ↦ ⟨i, hi,
    read i hi⟩)).total hb
  refine ⟨Θ, τ, e, ctx, ?_, hF⟩
  have heq : nativeOpenTupleAction τ B = τ ↾ k := by
    apply nativeFunction_eq_of_values (ctx.tuple_typed hb) (restrict_mem_function_of_subset
      ctx.2.2.1 hs)
    intro i hi
    rw [IsConservativeEigenContext.tuple_value hb hi, read i hi, res ctx.2.2.1 hi]
    exact internalSetTermSubst_fvar ∅ τ i
  exact heq ▸ hE

/-- Discharge the auxiliary environment and all auxiliary eigenvariables,
returning an actual native proof of the original guarded open goal. -/
theorem prove_from_total {k p : V} (hk : k ∈ (ω : V)) (hp : IsInternalSetOpenFormula p)
    (h : ∀ Θ τ e : V,
      IsConservativeEigenContext (internalSetGuardPrefix (quoteSetSemisentence
        isConstructibleFormula) k) Θ τ →
      InternalSetRealizedAssignment Θ k (τ ↾ k) e → slotProof nativeSchemaEnvironmentFormula Θ e →
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeOpenAction τ p) Θ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert p (internalSetGuardPrefix
      (quoteSetSemisentence isConstructibleFormula) k)) := by
  obtain ⟨Θ, τ, e, ctx, real, env⟩ := total_in_guardPrefix hk
  exact (ctx.2.2.2 p hp).mpr (h Θ τ e ctx real env)

end GuardedPrefix
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleBoundedDepthInterpretation -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A native schema axiom, with only the depth of its body bounded. In
particular the names, least free bound and length of the universal closure
may be nonstandard even for depth zero. -/
def IsInternalSetDepthBoundedInstance {n : ℕ} (a : InternalSetFormulaTemplate n 0)
    (d : ℕ) (q : V) : Prop :=
  ∃ p, IsInternalSetFormula (ω : V) (n : V) p ∧ InternalSetLogicalDepthLE d p ∧
    IsInternalSetUnivClosure q (a.nativeValue p)

def IsInternalSetDepthBoundedInstance.dfn {n : ℕ} (a : InternalSetFormulaTemplate n 0)
    (d : ℕ) : Semisentence ℒₛₑₜ 1 := f“q.
  ∃ p m, !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat n).name)) p ∧
    !(InternalSetLogicalDepthLE.dfn d) p ∧ !(a.dfn) m p ∧ !IsInternalSetUnivClosure.dfn q m”

instance IsInternalSetDepthBoundedInstance.defined {n : ℕ} (a : InternalSetFormulaTemplate n 0)
    (d : ℕ) : ℒₛₑₜ-predicate[V] (IsInternalSetDepthBoundedInstance a d)
    via (IsInternalSetDepthBoundedInstance.dfn a d) :=
  ⟨fun v ↦ by simp [IsInternalSetDepthBoundedInstance.dfn, IsInternalSetDepthBoundedInstance]⟩

theorem InternalSetLogicalDepthLE.hasExternalSetFormulaShape {d n : ℕ} {p : V}
    (hd : InternalSetLogicalDepthLE d p) (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    HasExternalSetFormulaShape n p := by
  obtain ⟨c, hc, φ, h⟩ := hd.exists_quoteFormulaWithNames hp
  exact ⟨φ, c, hc, h⟩

/-- A fixed first-order sentence for each standard depth. Both universal
quantifiers range over the full universe of the model, not over Lean codes. -/
def constructibleBoundedDepthSchemaTranslations (d : ℕ) : Sentence ℒₛₑₜ :=
  constructibleAxiomTranslationSentence (IsInternalSetDepthBoundedInstance.dfn separationTemplate
    d) ⋏
    constructibleAxiomTranslationSentence (IsInternalSetDepthBoundedInstance.dfn
      replacementTemplate d)

theorem zf_proves_constructibleBoundedDepthSchemaTranslations (d : ℕ) :
    𝗭𝗙 ⊢ constructibleBoundedDepthSchemaTranslations d := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simp only [constructibleBoundedDepthSchemaTranslations, Semantics.And.models_and,
    models_constructibleAxiomTranslationSentence, Defined.eval_iff, Matrix.cons_val_zero]
  constructor
  · rintro q ⟨p, hp, hd, hq⟩
    exact (hd.hasExternalSetFormulaShape hp).separation_interpreted hq
  · rintro q ⟨p, hp, hd, hq⟩
    exact (hd.hasExternalSetFormulaShape hp).replacement_interpreted hq

/-- All fragments obtained by bounding the logical depth of both schema
bodies, or by further restricting the recognized axioms. -/
def constructibleBoundedDepthFragmentConsistency (d : ℕ) : Sentence ℒₛₑₜ := f“
  ∀ T, (∀ q ∈ T, !IsInternalSetFixedZFCAxiom.dfn q ∨
    !(IsInternalSetDepthBoundedInstance.dfn separationTemplate d) q ∨
    !(IsInternalSetDepthBoundedInstance.dfn replacementTemplate d) q) →
    !setZFConsistency → !InternalSetTaitConsistent.dfn T”

theorem zf_proves_constructibleBoundedDepthFragmentConsistency (d : ℕ) :
    𝗭𝗙 ⊢ constructibleBoundedDepthFragmentConsistency d := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  suffices ∀ T : M, (∀ q ∈ T, IsInternalSetFixedZFCAxiom q ∨
        IsInternalSetDepthBoundedInstance separationTemplate d q ∨
        IsInternalSetDepthBoundedInstance replacementTemplate d q) →
      M↓[ℒₛₑₜ] ⊧ setZFConsistency → InternalSetTaitConsistent T by
    simpa [constructibleBoundedDepthFragmentConsistency, models_iff] using this
  intro T hT hCon
  replace hCon := (models_setZFConsistency_iff (V := M)).mp hCon
  apply hCon.of_relativization (isInternalSetFormula_quoteSetSemisentence (∅ : M)
    isConstructibleFormula)
    internalSetZFProvable_constructibleGuard_nonempty
  intro q hq _
  rcases hT q hq with hf | ⟨p, hp, hd, hc⟩ | ⟨p, hp, hd, hc⟩
  · exact hf.provable_constructibleRelativization
  · exact (hd.hasExternalSetFormulaShape hp).separation_interpreted hc
  · exact (hd.hasExternalSetFormulaShape hp).replacement_interpreted hc

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleGuardedSchemaAssembly -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "Proves" => InternalSetTaitProvable (internalSetZFAxioms : V)
local notation "sm" => internalSetFreeShiftTuple
local notation "sf" => internalSetTermFreeShift
local notation "S" => internalSetSyntacticShift
local notation "z" => internalSetFvar (0 : V)

theorem InternalSetSignedEquivalenceIn.positive_mp {T Γ P Q : V}
    (h : InternalSetSignedEquivalenceIn T Γ P Q) (left : InternalSetTaitProvable T (insert P Γ)) :
    InternalSetTaitProvable T (insert Q Γ) := by
  have hΔ : IsInternalSetSequent (insert Q Γ) := h.forward.sequent.subset (fun _ h ↦
    mem_insert.mpr (.inr h))
  have hp := left.sequent.2 P (by simp)
  exact (left.weaken (hΔ.insert hp) (by
    intro u hu; rcases mem_insert.mp hu with rfl | hu
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hu))))).cut h.forward hΔ hp

namespace RankTaggedSchema

/-- The actual native schema matrix before its prefix of universal closures. -/
noncomputable def nativeMatrix (replacement : Bool) (q : V) : V :=
  if replacement then internalSetReplacementMatrix q else internalSetSeparationMatrix q

private theorem env_shift_hf {Θ ε : V} (hΘ : IsInternalSetSequent Θ) (he : Term ε) (c : V)
    (h : Proves (insert (nativeRuleAt ![ε] nativeSchemaEnvironmentFormula) Θ)) :
    Proves (insert (nativeRuleAt ![sf ε] nativeSchemaEnvironmentFormula) (rowHFGuard c Θ)) := by
  have hh := h.shift
  rw [internalSetShiftSequent_insert, nativeRuleAt_shift _ _ (by simpa using he),
    show (fun i ↦ sf ((![ε] : Fin 1 → V) i)) = ![sf ε] from (Matrix.fun_eq_vec_one _)] at hh
  exact hh.weaken ((rowHFGuard_sequent c hΘ).insert (hh.sequent.2 _ (by simp))) (by
    intro u hu; rcases mem_insert.mp hu with rfl | hu
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hu))))

private theorem shift_action {D p f : V} (hp : IsInternalSetFormula D 0 p)
    (hf : f ∈ internalSetTerms (ω : V) 0 ^ D) :
    S (nativeOpenAction f p) = nativeOpenAction (sm f) p := by
  have hem := (IsInternalAssignment.empty (internalSetTerms (ω : V) 0)).2
  have e : sm (∅ : V) = ∅ :=
    nativeFunction_eq_of_values (internalSetFreeShiftTuple_mem_function hem) hem
    (fun _ hi ↦ (not_mem_empty hi).elim)
  exact (internalSetSyntacticShift_subst_on hp hem hf).trans (by rw [e])

/-- The only remaining input here is a congruence for the fixed outer
schema pattern. The native body, its rank name, and the environment for
its (possibly nonstandard finite) support are all constructed and
discharged, not left as assumptions on the original guarded context. -/
theorem guarded_matrix_of_comparison (repl : Bool) {q k : V}
    (hq : IsInternalSetFormula (ω : V) (arity repl : V) q)
    (hk : IsInternalSetLeastFreeBound 0 (nativeMatrix repl q) k)
    (compare : ∀ {a Γ ε A p c f : V} (ha : a ∈ (ω : V)), rank q ∈ a →
      IsInternalSetFormula k (arity repl : V) q → Term A → Term p →
      RowFreeReadbacks k Γ f ε → internalSetHFDecode c = q → RowHFNameIn Γ p c →
      EqIn Γ ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance
        (quoteNativeTuple ![ε, A, p]) (matrix repl))
        (nativeOpenAction f (internalSetRelativize G (nativeMatrix repl q)))) :
    Proves (insert (internalSetRelativize G (nativeMatrix repl q)) (internalSetGuardPrefix G k))
      := by
  have hK := IsOrdinal.ω.transitive _ hk.1
  have hp : IsInternalSetFormula k (arity repl : V) q := by
    cases repl
    · exact hk.separation_parameter hq
    · exact hk.replacement_parameter hq
  let Φ := internalSetRelativize G (nativeMatrix repl q)
  have hΦ : IsInternalSetFormula k 0 Φ :=
    hk.2.1.relativize (isInternalSetFormula_quoteSetSemisentence k isConstructibleFormula)
  apply GuardedPrefix.prove_from_total hk.1 (hΦ.mono_free hK)
  intro Θ τ ε ctx hReal env
  have hΘ := ctx.2.1
  have free : RowFreeReadbacks k Θ (τ ↾ k) ε :=
    ⟨hReal.2.2.1, hReal.2.2.2.1, fun i hi ↦ ⟨hK _ hi, hReal.2.2.2.2 i hi⟩⟩
  have hε := free.2.1
  have Henv := (GuardedPrefix.slotProof_iff _ hε).mp env
  have hf := free.1
  have hem := (IsInternalAssignment.empty (internalSetTerms (ω : V) 0)).2
  have eqAct : nativeOpenAction τ Φ = nativeOpenAction (τ ↾ k) Φ := by
    apply internalSetSubst_eq_of_agree hΦ zero_mem_ω zero_mem_ω hem hem ctx.2.2.1 hf hK
      (subset_refl _) (fun _ _ ↦ rfl)
    intro i hi
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function ctx.2.2.1 i (hK i hi)
    exact (value_eq_of_kpair_mem ctx.2.2.1 hiy).trans
      (value_eq_of_kpair_mem hf (kpair_mem_restrict_iff.mpr ⟨hiy, hi⟩)).symm
  change Proves (insert (nativeOpenAction τ Φ) Θ)
  rw [eqAct]
  have hact := hΦ.subst zero_mem_ω hem hf
  obtain ⟨c, _, hc⟩ :=
    exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
      hq.mem_cumulativeHierarchy_omega
  let a := succ (rank q)
  have ha : a ∈ (ω : V) := hq.constructibleTruthRow_certificates.1
  have hr : rank q ∈ a := mem_succ_self _
  obtain ⟨ca, _, hca⟩ :=
    exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega ha)
  let Θ' := rowHFGuard c Θ
  let Δ := rowHFGuard ca Θ'
  have hΘ' := rowHFGuard_sequent c hΘ
  have hΔ := rowHFGuard_sequent ca hΘ'
  have hz : Term z := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have name : RowHFNameIn Δ (sf z) c := (rowHFGuard_name c hΘ).shiftGuard hz ca
  have marker : RowHFNameIn Δ z ca := rowHFGuard_name ca hΘ'
  have free' := free.shift_weaken hΘ' (fun _ h ↦ mem_insert.mpr (.inr h))
  have free'' := free'.shift_weaken hΔ (fun _ h ↦ mem_insert.mpr (.inr h))
  have env'' := env_shift_hf hΘ' hε.termFreeShift ca (env_shift_hf hΘ hε c Henv)
  apply rowHFGuard_eliminate c hΘ hact
  apply rowHFGuard_eliminate ca hΘ' hact.syntacticShift
  rw [shift_action hΦ hf, shift_action hΦ free'.1]
  apply (compare ha hr hp hz hz.termFreeShift free'' hc name).positive_mp
  apply matrix_proof repl ha hca (hc ▸ hq) (hc ▸ hr) free''.2.1 hz hz.termFreeShift marker name
    env''

end RankTaggedSchema
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleOmegaStandardConsistency -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Standardness here is an external hypothesis about the ambient model;
it is not an axiom or a sentence asserted to be provable in ZF. -/
theorem IsInternalSetFormula.hasExternalSetFormulaShape_of_omegaStandard {n : ℕ} {p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hStd : ∀ k ∈ (ω : V), ∃ d : ℕ, k = (d : V)) : HasExternalSetFormulaShape n p := by
  obtain ⟨d, hd⟩ :=
    hp.exists_standardLogicalDepth_of_omegaStandard omega_subset_cumulativeHierarchy_omega hStd
  exact hd.hasExternalSetFormulaShape hp

/-- Both uniform schema translations hold in any ω-standard model of ZF. -/
theorem models_constructibleSchemaTranslations_of_omegaStandard
    (hStd : ∀ k ∈ (ω : V), ∃ d : ℕ, k = (d : V)) : V↓[ℒₛₑₜ] ⊧ constructibleSchemaTranslations := by
  apply models_constructibleSchemaTranslations_iff.mpr
  intro q hq
  rcases mem_internalSetZFCAxioms.mp hq with hf | ⟨p, hp, hc⟩ | ⟨p, hp, hc⟩
  · exact hf.provable_constructibleRelativization
  · exact (IsInternalSetFormula.hasExternalSetFormulaShape_of_omegaStandard (n :=
    1) hp hStd).separation_interpreted hc
  · exact (IsInternalSetFormula.hasExternalSetFormulaShape_of_omegaStandard (n :=
    2) hp hStd).replacement_interpreted hc

/-- The internal consistency implication holds semantically under the
external ω-standardness hypothesis. -/
theorem models_choiceConsistencyImplication_of_omegaStandard
    (hStd : ∀ k ∈ (ω : V), ∃ d : ℕ, k = (d : V)) :
    V↓[ℒₛₑₜ] ⊧ (setZFConsistency 🡒 setZFCConsistency) := by
  apply Semantics.Imp.models_imply.mpr
  intro hCon
  exact models_setZFCConsistency_iff.mpr ((models_setZFConsistency_iff.mp hCon).of_relativization
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula)
    internalSetZFProvable_constructibleGuard_nonempty (fun p hp _ ↦
      models_constructibleSchemaTranslations_iff.mp
        (models_constructibleSchemaTranslations_of_omegaStandard hStd) p hp))

/-- One and the same body fails every standard logical-depth bound. Its
set-theoretic rank is a model-natural strictly above every numeral. -/
def HasNonstandardSetFormulaDepth (p : V) : Prop :=
  (∀ d : ℕ, ¬ InternalSetLogicalDepthLE d p) ∧ rank p ∈ (ω : V) ∧
    ∀ d : ℕ, (d : V) ∈ rank p

theorem IsInternalSetFormula.nonstandardDepth_of_noExternalShape {n : ℕ} {p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hs : ¬ HasExternalSetFormulaShape n p) : HasNonstandardSetFormulaDepth p := by
  have hdeep (d : ℕ) : ¬ InternalSetLogicalDepthLE d p := fun h ↦
    hs (h.hasExternalSetFormulaShape hp)
  have hRank := (mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mp
    hp.mem_cumulativeHierarchy_omega
  refine ⟨hdeep, hRank, fun d ↦ ?_⟩
  rcases IsOrdinal.ω.trichotomy (d : V) (ofNat_mem_ω d) (rank p) hRank with h | h | h
  · exact h
  · exact (hdeep (d + 1) (hp.logicalDepthLE_of_rank_lt
      (by rw [num_succ_def, ← h]; exact mem_succ_self _))).elim
  · exact (hdeep d (hp.logicalDepthLE_of_rank_lt h)).elim

/-- An obstruction would be a particular schema occurrence in the given
proof, not a different body or derivation for each standard bound. -/
theorem exists_nonstandard_depth_schema_on_refutation {d : V}
    (hd : IsInternalSetTaitDerivation (internalSetZFCAxioms : V) d)
    (he : (∅ : V) ∈ range d) (hc : InternalSetTaitConsistent (internalSetZFAxioms : V)) :
    ∃ Γ ∈ range d, ∃ q ∈ Γ,
      (∃ p, IsInternalSetFormula (ω : V) (1 : V) p ∧
        IsInternalSetUnivClosure q (internalSetSeparationMatrix p) ∧
          HasNonstandardSetFormulaDepth p) ∨
      (∃ p, IsInternalSetFormula (ω : V) (2 : V) p ∧
        IsInternalSetUnivClosure q (internalSetReplacementMatrix p) ∧
          HasNonstandardSetFormulaDepth p) := by
  obtain ⟨Γ, hΓ, q, hq, hs⟩ := exists_nonstandard_shape_schema_on_refutation hd he hc
  refine ⟨Γ, hΓ, q, hq, ?_⟩
  rcases hs with ⟨p, hp, hcl, hbad⟩ | ⟨p, hp, hcl, hbad⟩
  · exact .inl ⟨p, hp, hcl, IsInternalSetFormula.nonstandardDepth_of_noExternalShape hp hbad⟩
  · exact .inr ⟨p, hp, hcl, IsInternalSetFormula.nonstandardDepth_of_noExternalShape hp hbad⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRowSchemaMatrixComparison -/

namespace FFL.FirstOrder.SetTheory.RankTaggedSchema
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "Proves" => InternalSetTaitProvable (internalSetZFAxioms : V)

/-- Both signs compare the entire matrix, not just the instantiated formula
parameter. This includes all occurrences in Replacement's functionality
premise as well as those in the Separation and Replacement conclusions. -/
theorem matrixComparison (repl : Bool) {D Γ f a q c ε A p : V}
    (ha : a ∈ (ω : V)) (hr : rank q ∈ a) (hq : IsInternalSetFormula D (arity repl : V) q)
    (free : RowFreeReadbacks D Γ f ε) (hA : Term A) (hp : Term p)
    (hc : internalSetHFDecode c = q) (name : RowHFNameIn Γ p c) :
    EqIn Γ ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance
        (quoteNativeTuple ![ε, A, p]) (matrix repl))
      (nativeOpenAction f (internalSetRelativize G (nativeMatrix repl q))) := by
  have hD : D ⊆ (ω : V) := fun i hi ↦ (free.2.2 i hi).1
  have hG := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  cases repl
  · have eq := congrArg₂ (fun x y : V ↦ EqIn Γ
        (internalSetSubst (ω : V) 0 (quoteNativeTuple ![ε, A,
          p]) internalSetFreeIdentityMap x) (nativeOpenAction f y))
      (separationAt_value (constructibleTruthRow_typed ha))
      (internalSetRelativize_separationMatrix (hq.mono_free hD) hG)
    exact eq.mpr (separationScope ha hr hq free hA hp hc name)
  · have eq := congrArg₂ (fun x y : V ↦ EqIn Γ
        (internalSetSubst (ω : V) 0 (quoteNativeTuple ![ε, A,
          p]) internalSetFreeIdentityMap x) (nativeOpenAction f y))
      (replacementAt_value (constructibleTruthRow_typed ha))
      (internalSetRelativize_replacementMatrix (hq.mono_free hD) hG)
    exact eq.mpr (replacementScope ha hr hq free hA hp hc name)

/-- Uniform native proofs of both actual relativized schema matrices in
the exact guarded-prefix context. No external standardness assumption on
the formula, its free bound, its rank, or any proof code is needed. -/
theorem guarded_matrix (repl : Bool) {q k : V}
    (hq : IsInternalSetFormula (ω : V) (arity repl : V) q)
    (hk : IsInternalSetLeastFreeBound 0 (nativeMatrix repl q) k) :
    Proves (insert (internalSetRelativize G (nativeMatrix repl q)) (internalSetGuardPrefix G k)) :=
  guarded_matrix_of_comparison repl hq hk fun ha hr hp hA hP free hc name ↦
    matrixComparison repl ha hr hp free hA hP hc name

end
end FFL.FirstOrder.SetTheory.RankTaggedSchema

/-! ### ConstructibleChoiceConsistencyTheorem -/

namespace FFL.FirstOrder.SetTheory
section

/-- The replay works for all schema codes recognized in a model of ZF,
including ones not obtained by quoting an external formula. -/
theorem nativeGuardedSchemaMatrices (V : Type*) [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : NativeGuardedSchemaMatrices V := by
  intro repl p k hp
  dsimp only []
  intro hk
  exact RankTaggedSchema.guarded_matrix repl hp hk

theorem zf_proves_constructibleOpenSchemaProofs : 𝗭𝗙 ⊢ constructibleOpenSchemaProofs := by
  apply provable_of_models.{0} 𝗭𝗙
  intro V _ _ _
  exact models_constructibleOpenSchemaProofs_iff_guarded.mpr (nativeGuardedSchemaMatrices V)

theorem zf_proves_constructibleSchemaTranslations : 𝗭𝗙 ⊢ constructibleSchemaTranslations := by
  apply provable_of_models.{0} 𝗭𝗙
  intro V _ _ _
  exact models_constructibleSchemaTranslations_iff_open.mpr
    (models_constructibleOpenSchemaProofs_iff_guarded.mpr (nativeGuardedSchemaMatrices V))

/-- The internal relative consistency of Choice: ZF itself proves the
implication between the two consistency sentences. There is no Choice,
consistency, or standardness assumption on this theorem. -/
theorem zf_proves_choiceConsistencyImplication : 𝗭𝗙 ⊢ setZFConsistency 🡒 setZFCConsistency :=
  zf_proves_choiceConsistency_of_openSchemaProofs ⨀ zf_proves_constructibleOpenSchemaProofs

/-- The converse is simpler: every ZF proof is already a ZFC proof. -/
theorem zf_proves_zfConsistency_iff_zfcConsistency : 𝗭𝗙 ⊢ setZFConsistency 🡘 setZFCConsistency := by
  apply provable_of_models.{0} 𝗭𝗙
  intro V _ _ _
  apply (Semantics.models_iff ..).mpr
  exact ⟨(Semantics.Imp.models_imply ..).mp (models_of_provable
    (inferInstanceAs (V↓[ℒₛₑₜ] ⊧* 𝗭𝗙)) zf_proves_choiceConsistencyImplication),
    models_setZFConsistency_of_models_setZFCConsistency⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleGCHInternalConsistency -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation

/-- Interpret ZFC with one additional axiom in L. The schema translation covers
all native ZFC axiom codes; only the new fixed sentence uses quotation. -/
theorem models_setZFCAdjoinedConsistency_of_constructibleRelativization
    {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙 ⊢ relativizeToPredicate isConstructibleFormula σ)
    (hC : V↓[ℒₛₑₜ] ⊧ setZFConsistency) : V↓[ℒₛₑₜ] ⊧ setZFCAdjoinedConsistency σ := by
  apply (models_setZFCAdjoinedConsistency_iff σ).mpr
  apply (models_setZFConsistency_iff.mp hC).of_relativization
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula)
    internalSetZFProvable_constructibleGuard_nonempty
  intro p hp _
  rcases mem_internalSetTheoryExtension.mp hp with rfl | hp
  · unfold quoteSetSentence
    rw [internalSetRelativize_quoteSetSemisentence]
    exact internalSetZFProvable_of_provable hσ
  · exact (models_constructibleSchemaTranslations_iff.mp (models_of_provable
      (inferInstanceAs (V↓[ℒₛₑₜ] ⊧* 𝗭𝗙)) zf_proves_constructibleSchemaTranslations)) p hp

/-- If ZF proves σ in L, ZF proves the equivalence of its own native
consistency sentence with that for ZFC+σ. -/
theorem zf_proves_zfConsistency_iff_zfcAdjoinedConsistency_of_constructibleRelativization
    {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙 ⊢ relativizeToPredicate isConstructibleFormula σ) :
    𝗭𝗙 ⊢ setZFConsistency 🡘 setZFCAdjoinedConsistency σ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact (Semantics.models_iff ..).mpr
    ⟨models_setZFCAdjoinedConsistency_of_constructibleRelativization hσ,
      fun h ↦ models_setZFConsistency_of_models_setZFCConsistency
        (models_setZFCConsistency_of_models_setZFCAdjoinedConsistency σ h)⟩

/-- The internal equiconsistency of ZF and ZFC+GCH. -/
theorem zf_proves_zfConsistency_iff_zfcgchConsistency :
    𝗭𝗙 ⊢ setZFConsistency 🡘 setZFCGCHConsistency :=
  zf_proves_zfConsistency_iff_zfcAdjoinedConsistency_of_constructibleRelativization
    zf_proves_constructible_gch

/-- ZF proves Con(ZF) → Con(ZFC+GCH), not either consistency assertion alone. -/
theorem zf_proves_gchConsistencyImplication :
    𝗭𝗙 ⊢ setZFConsistency 🡒 setZFCGCHConsistency := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  have h := (Semantics.models_iff ..).mp
    (models_of_provable (M := M) inferInstance zf_proves_zfConsistency_iff_zfcgchConsistency)
  exact (Semantics.Imp.models_imply ..).mpr h.1

/-- Adding GCH alone to ZF likewise preserves consistency. -/
theorem zf_proves_zfConsistency_iff_zfgchConsistency :
    𝗭𝗙 ⊢ setZFConsistency 🡘 setZFGCHConsistency := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact (Semantics.models_iff ..).mpr
    ⟨fun h ↦ models_setZFGCHConsistency_of_models_setZFCGCHConsistency
        (models_setZFCAdjoinedConsistency_of_constructibleRelativization
          zf_proves_constructible_gch h),
      models_setZFConsistency_of_models_setZFAdjoinedConsistency _⟩

/-- In particular, GCH adds no consistency strength over ZFC. -/
theorem zf_proves_zfcConsistency_iff_zfcgchConsistency :
    𝗭𝗙 ⊢ setZFCConsistency 🡘 setZFCGCHConsistency := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  have h1 := (Semantics.models_iff ..).mp
    (models_of_provable (M := M) inferInstance zf_proves_zfConsistency_iff_zfcConsistency)
  have h2 := (Semantics.models_iff ..).mp
    (models_of_provable (M := M) inferInstance zf_proves_zfConsistency_iff_zfcgchConsistency)
  exact (Semantics.models_iff ..).mpr (h1.symm.trans h2)

end
end FFL.FirstOrder.SetTheory
