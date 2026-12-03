module

public import Foundation.FirstOrder.SetTheory.Model.Inaccessible
public import Foundation.FirstOrder.SetTheory.Provability.BoundedDerivations
public import Foundation.FirstOrder.SetTheory.Provability.HFBoundedProofs
public import Foundation.FirstOrder.SetTheory.Provability.NamedApplication
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Tait
public import Foundation.FirstOrder.SetTheory.Provability.ZFProvability

/-!
# Diagonal Lemma, Hilbert-Bernays-Loeb Conditions, and Second Incompleteness for ZF

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

/-! ### InternalSetConcretePositiveIntrospection -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace InternalSetConcreteTheory

/-- All four concrete native theories contain the actual native ZF axiom
set, without assuming their extra axioms in the ambient model. -/
theorem zfAxioms_subset_axioms (s : InternalSetConcreteTheory) :
    (internalSetZFAxioms : V) ⊆ s.axioms := by
  cases s with
  | zf => exact subset_refl _
  | zfc => exact internalSetZFAxioms_subset_internalSetZFCAxioms
  | zfi => exact internalSetZFAxioms_subset_internalSetZFIAxioms
  | zfci =>
      exact subset_trans (internalSetZFAxioms_subset_internalSetZFCAxioms (V := V))
        (internalSetZFCAxioms_subset_internalSetZFCIAxioms (V := V))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_reverse_three (φ : Semisentence ℒₛₑₜ 3) (p d W : V) :
    V ⊧/![W, d, p] (φ.subst ![#2, #1, #0]) ↔ V ⊧/![p, d, W] φ := by
  have hValues : (Semiterm.val ![W, d, p] Empty.elim ∘
      (![#2, #1, #0] : Fin 3 → Semiterm ℒₛₑₜ Empty 3)) = ![p, d, W] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl
      (fun k ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) k) j) i
  simp only [Semiformula.eval_substs, hValues]

private theorem certificate_consequences (s : InternalSetConcreteTheory)
    {C cd cW p d W : V}
    (hP : internalSetHFDecode (C ‘ (0 : V)) = p)
    (hD : internalSetHFDecode cd = d)
    (hW : internalSetHFDecode cW = W)
    (hAccept : V ⊧/![p, d, W] s.sentenceProvabilityWitness) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) (1 : V)
      (internalSetHFNameAssignment (1 : V) C)
      (SetSyntaxQuotation.quoteSetSemisentence s.sentenceProvabilityCertificateGraph) := by
  let φ : Semisentence ℒₛₑₜ 3 := s.sentenceProvabilityWitness.subst ![#2, #1, #0]
  let D : V := internalSetRawAssignmentPrepend (1 : V) cd C
  let E : V := internalSetRawAssignmentPrepend (2 : V) cW D
  have hφ : IsMembershipBounded φ := s.sentenceProvabilityWitness_membershipBounded.subst _
  have hOld : (fun i : Fin 1 ↦ internalSetHFDecode (C ‘ ((i : ℕ) : V))) = ![p] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa only [Fin.val_zero, cast_zero_def, Matrix.cons_val_zero] using hP
  have hEval : V ⊧/(fun i : Fin 3 ↦ internalSetHFDecode (E ‘ ((i : ℕ) : V))) φ := by
    change V ⊧/(fun i : Fin 3 ↦ internalSetHFDecode
      ((internalSetRawAssignmentPrepend ((2 : ℕ) : V) cW D) ‘ ((i : ℕ) : V))) φ
    rw [internalSetHFDecode_rawPrepend_values (n := 2) D cW]
    change V ⊧/(internalSetHFDecode cW :>
      fun i : Fin 2 ↦ internalSetHFDecode
        ((internalSetRawAssignmentPrepend ((1 : ℕ) : V) cd C) ‘ ((i : ℕ) : V))) φ
    rw [internalSetHFDecode_rawPrepend_values (n := 1) C cd, hOld, hD, hW]
    exact (eval_reverse_three s.sentenceProvabilityWitness p d W).mpr hAccept
  have hInner := internalSetZFNamedConsequences_exs_hf_of_membershipBounded
    (n := 2) hφ D cW hEval
  have hOne : ((1 : ℕ) : V) = (1 : V) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, num_succ_def, cast_zero_def]
    simp [one_def, zero_def, succ]
  have hTwo : ((2 : ℕ) : V) = succ (1 : V) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, num_succ_def, hOne]
  have hp : IsInternalSetFormula (∅ : V) (succ (1 : V))
      (SetSyntaxQuotation.quoteSetSemisentence (Semiformula.exs φ)) := by
    rw [← hTwo]
    exact isInternalSetFormula_quoteSetSemisentence (∅ : V) (Semiformula.exs φ)
  have hInner' : InternalSetNamedConsequences (internalSetZFAxioms : V) (succ (1 : V))
      (internalSetHFNameAssignment (succ (1 : V)) D)
      (SetSyntaxQuotation.quoteSetSemisentence (Semiformula.exs φ)) := by
    rw [← hTwo]
    exact hInner
  have hOuter := internalSetZFNamedConsequences_exs_hf (d := cd) hp hInner'
  have hCode : SetSyntaxQuotation.quoteSetSemisentence (V := V)
      s.sentenceProvabilityCertificateGraph =
      internalSetExs (SetSyntaxQuotation.quoteSetSemisentence (Semiformula.exs φ)) := by
    unfold InternalSetConcreteTheory.sentenceProvabilityCertificateGraph
      SetSyntaxQuotation.quoteSetSemisentence internalSetExs
    exact SetSyntaxQuotation.quoteFormula_exs _ _ _ (Semiformula.exs φ)
  rw [hCode]
  exact hOuter

/-- An actual concrete native proof supplies HF checking witnesses.
The bounded matrix is compiled, its two unrestricted existential
witnesses are introduced by actual HF-name existence proofs, and the
result is transported to the original code name of the proved formula.
The native proof and its formula need not be externally standard. -/
theorem internalSetZFProvable_certificate_of_provable (s : InternalSetConcreteTheory) {p : V}
    (h : InternalSetTaitProvable (s.axioms : V) ({p} : V)) :
    InternalSetZFProvable (internalSetNamedApply s.sentenceProvabilityCertificateGraph p) := by
  have hp : IsInternalSetOpenFormula p := isInternalSetSequent_singleton_iff.mp h.sequent
  have hTree : IsInternalSetCodeTree p := hp.codeTree
  obtain ⟨cp, _hcp, hDecode⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
    hTree.mem_cumulativeHierarchy_omega
  obtain ⟨d, hd, W, hW, hAccept⟩ := s.exists_hf_sentenceProvabilityWitness h
  obtain ⟨cd, _hcd, hD⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hd
  obtain ⟨cW, _hcW, hCW⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hW
  let C : V := quoteInternalAssignment ({cp} : V) ![cp]
  have hC : C ‘ (0 : V) = cp := by
    simpa only [C, Fin.val_zero, SetSyntaxQuotation.natCode, cast_zero_def,
      Matrix.cons_val_zero] using
      quoteInternalAssignment_value ![cp] (by simp : ∀ i : Fin 1, (![cp] i) ∈ ({cp} : V)) (0 :
        Fin 1)
  have hNamed := certificate_consequences s
    (C := C) (cd := cd) (cW := cW) (p := p) (d := d) (W := W)
    (by rw [hC]; exact hDecode) hD hCW hAccept
  have hHF := internalSetZFProvable_hfNamedApply_of_namedConsequences hNamed
  rw [hC] at hHF
  have hInput : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetHFNamedApply s.sentenceProvabilityCertificateGraph cp) ∅) := by
    simpa only [InternalSetZFProvable, insert_empty_eq] using hHF
  have hOut :=
    internalSetTaitProvable_namedApply_of_hfNamedApply s.sentenceProvabilityCertificateGraph
    (internalSetZFNameImp_hfName_codeName hTree hDecode) hInput
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))
  simpa only [InternalSetZFProvable, insert_empty_eq] using hOut

/-- Positive introspection into the original literal concrete predicate.
Only a fixed external compatibility proof is quoted, never an arbitrary
native derivation; the ambient base ZF is already sufficient. -/
theorem internalSetZFProvable_positiveIntrospection (s : InternalSetConcreteTheory) {p : V}
    (h : InternalSetTaitProvable (s.axioms : V) ({p} : V)) :
    InternalSetZFProvable (internalSetNamedApply s.originalProvabilityPredicate p) :=
  internalSetZFProvable_namedApply_of_imp s.internalSetZFProvable_sentenceProvabilityCompatibility p
    (s.internalSetZFProvable_certificate_of_provable h)

/-- The stronger base-ZF proof is also an actual proof in the native
target theory. This uses only inclusion of axiom codes. -/
theorem internalSetTaitProvable_positiveIntrospection (s : InternalSetConcreteTheory) {p : V}
    (h : InternalSetTaitProvable (s.axioms : V) ({p} : V)) :
    InternalSetTaitProvable (s.axioms : V)
      ({internalSetNamedApply s.originalProvabilityPredicate p} : V) :=
  (s.internalSetZFProvable_positiveIntrospection h).mono s.zfAxioms_subset_axioms

end InternalSetConcreteTheory

theorem InternalSetZFProvable.positiveIntrospection {p : V} (h : InternalSetZFProvable p) :
    InternalSetZFProvable (internalSetNamedApply InternalSetZFProvable.dfn p) :=
  InternalSetConcreteTheory.zf.internalSetTaitProvable_positiveIntrospection h

theorem InternalSetZFCProvable.positiveIntrospection {p : V} (h : InternalSetZFCProvable p) :
    InternalSetZFCProvable (internalSetNamedApply InternalSetZFCProvable.dfn p) :=
  InternalSetConcreteTheory.zfc.internalSetTaitProvable_positiveIntrospection h

theorem InternalSetZFIProvable.positiveIntrospection {p : V} (h : InternalSetZFIProvable p) :
    InternalSetZFIProvable (internalSetNamedApply InternalSetZFIProvable.dfn p) :=
  InternalSetConcreteTheory.zfi.internalSetTaitProvable_positiveIntrospection h

theorem InternalSetZFCIProvable.positiveIntrospection {p : V} (h : InternalSetZFCIProvable p) :
    InternalSetZFCIProvable (internalSetNamedApply InternalSetZFCIProvable.dfn p) :=
  InternalSetConcreteTheory.zfci.internalSetTaitProvable_positiveIntrospection h
end
end FFL.FirstOrder.SetTheory

/-! ### SetProvabilityHBL3 -/

namespace FFL.FirstOrder.SetTheory
section
/-- Actual positive introspection in every ambient ZF model supplies
HBL3 by first-order completeness. No target-theory model is assumed. -/
theorem setProvabilityOperator_hbl3_of_models {T : Theory ℒₛₑₜ}
    (B : ProvabilityAbstraction.ProvabilityOperator 𝗭𝗙 T)
    (hIntrospection : ∀ (M : Type) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
      (σ : Sentence ℒₛₑₜ), M↓[ℒₛₑₜ] ⊧ B σ → M↓[ℒₛₑₜ] ⊧ B (B σ)) : B.HBL3 := by
  refine ⟨?_⟩
  intro σ
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simpa only [Semantics.Imp.models_imply] using hIntrospection M σ

instance setZFProvabilityOperator.hbl3 : setZFProvabilityOperator.HBL3 :=
  setProvabilityOperator_hbl3_of_models _ (by
    intro M _ _ _ σ h
    rw [models_setZFProvabilityOperator] at h ⊢
    have hNative := h.positiveIntrospection
    rw [internalSetNamedApply_quoteSentence] at hNative
    exact hNative)

instance setZFCProvabilityOperator.hbl3 : setZFCProvabilityOperator.HBL3 :=
  setProvabilityOperator_hbl3_of_models _ (by
    intro M _ _ _ σ h
    rw [models_setZFCProvabilityOperator] at h ⊢
    have hNative := h.positiveIntrospection
    rw [internalSetNamedApply_quoteSentence] at hNative
    exact hNative)

instance setZFIProvabilityOperator.hbl3 : setZFIProvabilityOperator.HBL3 :=
  setProvabilityOperator_hbl3_of_models _ (by
    intro M _ _ _ σ h
    rw [models_setZFIProvabilityOperator] at h ⊢
    have hNative := h.positiveIntrospection
    rw [internalSetNamedApply_quoteSentence] at hNative
    exact hNative)

instance setZFCIProvabilityOperator.hbl3 : setZFCIProvabilityOperator.HBL3 :=
  setProvabilityOperator_hbl3_of_models _ (by
    intro M _ _ _ σ h
    rw [models_setZFCIProvabilityOperator] at h ⊢
    have hNative := h.positiveIntrospection
    rw [internalSetNamedApply_quoteSentence] at hNative
    exact hNative)

/-- The concrete operators now carry all three derivability conditions. -/
instance setZFProvabilityOperator.hbl : setZFProvabilityOperator.HBL where
instance setZFCProvabilityOperator.hbl : setZFCProvabilityOperator.HBL where
instance setZFIProvabilityOperator.hbl : setZFIProvabilityOperator.HBL where
instance setZFCIProvabilityOperator.hbl : setZFCIProvabilityOperator.HBL where
end
end FFL.FirstOrder.SetTheory

/-! ### SetTheorySecondIncompleteness -/

namespace FFL.FirstOrder.SetTheory
section
open ProvabilityAbstraction FFL.Entailment

/-- Make the composed base inclusion available to the operator interface. -/
instance zf_weakerThan_zfc_inaccessible : 𝗭𝗙 ⪯ ZermeloFraenkelChoiceInaccessible :=
  WeakerThan.trans (𝓣 := 𝗭𝗙𝗖) (inferInstance : 𝗭𝗙 ⪯ 𝗭𝗙𝗖)
    (inferInstance : 𝗭𝗙𝗖 ⪯ ZermeloFraenkelChoiceInaccessible)

/-- The original consistency sentence is unprovable once its concrete
operator has HBL and a fixed point. Only the explicit consistency
hypothesis is used; no inaccessible-model reflection is inferred. -/
theorem setConsistency_unprovable_of_operator {T : Theory ℒₛₑₜ}
    [𝗭𝗙 ⪯ T] (hCon : Entailment.Consistent T)
    (B : ProvabilityOperator 𝗭𝗙 T) [B.HBL]
    (hFix : B.HasGodelFixedPoint) {c : Sentence ℒₛₑₜ}
    (hEq : 𝗭𝗙 ⊢ c 🡘 B.con) : T ⊬ c := by
  intro hc
  apply @ProvabilityOperator.con_unprovable _ _ _ B _ _ hCon hFix
  have hEqT : T ⊢ c 🡘 B.con := WeakerThan.pbl hEq
  exact (Entailment.K_left hEqT) ⨀ hc

theorem setZFConsistency_unprovable (hCon : Entailment.Consistent 𝗭𝗙) :
    𝗭𝗙 ⊬ setZFConsistency :=
  setConsistency_unprovable_of_operator hCon setZFProvabilityOperator
    setZFProvabilityOperator_hasGodelFixedPoint setZFConsistency_iff_operator_con

theorem setZFCConsistency_unprovable (hCon : Entailment.Consistent 𝗭𝗙𝗖) :
    𝗭𝗙𝗖 ⊬ setZFCConsistency :=
  setConsistency_unprovable_of_operator hCon setZFCProvabilityOperator
    setZFCProvabilityOperator_hasGodelFixedPoint setZFCConsistency_iff_operator_con

theorem setZFIConsistency_unprovable
    (hCon : Entailment.Consistent ZermeloFraenkelInaccessible) :
    ZermeloFraenkelInaccessible ⊬ setZFIConsistency :=
  setConsistency_unprovable_of_operator hCon setZFIProvabilityOperator
    setZFIProvabilityOperator_hasGodelFixedPoint setZFIConsistency_iff_operator_con

theorem setZFCIConsistency_unprovable
    (hCon : Entailment.Consistent ZermeloFraenkelChoiceInaccessible) :
    ZermeloFraenkelChoiceInaccessible ⊬ setZFCIConsistency :=
  setConsistency_unprovable_of_operator hCon setZFCIProvabilityOperator
    setZFCIProvabilityOperator_hasGodelFixedPoint setZFCIConsistency_iff_operator_con

/-- For the requested relative-consistency obstruction, only the native
rank-model reflection/internal base-consistency theorem remains to be
supplied. The conclusion is unprovability, not external falsity. -/
theorem zf_inaccessible_relative_consistency_unprovable_of_reflection
    (hCon : Entailment.Consistent ZermeloFraenkelInaccessible)
    (hReflection : ZermeloFraenkelInaccessible ⊢ setZFConsistency) :
    𝗭𝗙 ⊬ setZFConsistency 🡒 setZFIConsistency := by
  intro h
  apply setZFIConsistency_unprovable hCon
  exact (WeakerThan.pbl h) ⨀ hReflection

theorem zfc_inaccessible_relative_consistency_unprovable_of_reflection
    (hCon : Entailment.Consistent ZermeloFraenkelChoiceInaccessible)
    (hReflection : ZermeloFraenkelChoiceInaccessible ⊢ setZFCConsistency) :
    𝗭𝗙𝗖 ⊬ setZFCConsistency 🡒 setZFCIConsistency := by
  intro h
  apply setZFCIConsistency_unprovable hCon
  exact (WeakerThan.pbl h) ⨀ hReflection
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNativeModelConsistency -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A native sentence ignores every raw free-assignment graph, not
merely the externally standard assignments. Its grammar, rather than
a quotation or a standardness hypothesis, makes the source support empty. -/
theorem internalSetOpenEval_iff_satisfies_of_sentence {A ε p : V}
    (hp : IsInternalSetSentence p) :
    InternalSetOpenEval A ε p ↔ internalSetSatisfies A p := by
  exact (internalSetEval_mono_free hp (empty_subset (ω : V))
    (IsInternalAssignment.empty A) (by intro i hi; exact (not_mem_empty hi).elim)).symm

/-- Sentence-model satisfaction supplies precisely the omega-assignment
semantics used by native Tait soundness. -/
theorem internalSetModelsTheory.openModelsTheory {A T : V}
    (h : internalSetModelsTheory A T) : InternalSetOpenModelsTheory A T := by
  intro p hp ε _hε
  exact (internalSetOpenEval_iff_satisfies_of_sentence (h p hp).sentence).mpr (h p hp)

/-- Uniform satisfaction of all native sentence axioms in a nonempty
native set excludes every internally finite empty-sequent proof. -/
theorem internalSetTaitConsistent_of_sentence_model {A T : V}
    (hA : IsNonempty A) (hT : internalSetModelsTheory A T) :
    InternalSetTaitConsistent T :=
  internalSetTaitConsistent_of_model hA hT.openModelsTheory

/-- Fixed-axiom recognition is exactly a finite family of quotations,
so the existing rank-stage theorem applies to every recognized fixed
axiom. This argument is deliberately not used for native schema codes. -/
theorem IsInaccessible.internalSetSatisfies_fixedZFAxiom {κ q : V}
    (hκ : IsInaccessible κ) (hq : IsInternalSetFixedZFAxiom q) :
    internalSetSatisfies (cumulativeHierarchy κ) q := by
  obtain ⟨σ, hσ, rfl⟩ := hq
  exact hκ.internalSetSatisfies_cumulativeHierarchy_of_mem_ZF
    (setFixedZFAxioms_subset_zf σ hσ)

/-- The finite ZFC core additionally uses explicit ambient choice. -/
theorem IsInaccessible.internalSetSatisfies_fixedZFCAxiom {κ q : V}
    (hκ : IsInaccessible κ) (hAC : HasChoice V) (hq : IsInternalSetFixedZFCAxiom q) :
    internalSetSatisfies (cumulativeHierarchy κ) q := by
  obtain ⟨σ, hσ, rfl⟩ := hq
  exact hκ.internalSetSatisfies_cumulativeHierarchy_of_mem_ZFC hAC
    (setFixedZFCAxioms_subset_zfc σ hσ)

/-- The recognizer decomposition retains both full native schemas,
including internally nonstandard matrix and universal-closure codes. -/
theorem internalSetModelsZF_of_axiom_satisfaction {A : V}
    (hFixed : ∀ q, IsInternalSetFixedZFAxiom q → internalSetSatisfies A q)
    (hSep : ∀ q, IsInternalSetSeparationAxiom q → internalSetSatisfies A q)
    (hRep : ∀ q, IsInternalSetReplacementAxiom q → internalSetSatisfies A q) :
    internalSetModelsTheory A (internalSetZFAxioms : V) := by
  intro q hq
  rcases mem_internalSetZFAxioms.mp hq with hq | hq | hq
  · exact hFixed q hq
  · exact hSep q hq
  · exact hRep q hq

theorem internalSetModelsZFC_of_axiom_satisfaction {A : V}
    (hFixed : ∀ q, IsInternalSetFixedZFCAxiom q → internalSetSatisfies A q)
    (hSep : ∀ q, IsInternalSetSeparationAxiom q → internalSetSatisfies A q)
    (hRep : ∀ q, IsInternalSetReplacementAxiom q → internalSetSatisfies A q) :
    internalSetModelsTheory A (internalSetZFCAxioms : V) := by
  intro q hq
  rcases mem_internalSetZFCAxioms.mp hq with hq | hq | hq
  · exact hFixed q hq
  · exact hSep q hq
  · exact hRep q hq

/-- Only the two genuine native-schema reflection obligations remain
as callbacks. Fixed external schema satisfaction is not substituted for
these stronger uniform native-code hypotheses. -/
theorem IsInaccessible.internalSetModelsZF_of_nativeSchemas {κ : V}
    (hκ : IsInaccessible κ)
    (hSep : ∀ q, IsInternalSetSeparationAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q)
    (hRep : ∀ q, IsInternalSetReplacementAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q) :
    internalSetModelsTheory (cumulativeHierarchy κ) (internalSetZFAxioms : V) :=
  internalSetModelsZF_of_axiom_satisfaction
    (fun _ hq ↦ hκ.internalSetSatisfies_fixedZFAxiom hq) hSep hRep

theorem IsInaccessible.internalSetModelsZFC_of_nativeSchemas {κ : V}
    (hκ : IsInaccessible κ) (hAC : HasChoice V)
    (hSep : ∀ q, IsInternalSetSeparationAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q)
    (hRep : ∀ q, IsInternalSetReplacementAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q) :
    internalSetModelsTheory (cumulativeHierarchy κ) (internalSetZFCAxioms : V) :=
  internalSetModelsZFC_of_axiom_satisfaction
    (fun _ hq ↦ hκ.internalSetSatisfies_fixedZFCAxiom hAC hq) hSep hRep

theorem IsInaccessible.internalSetTaitConsistentZF_of_nativeSchemas {κ : V}
    (hκ : IsInaccessible κ)
    (hSep : ∀ q, IsInternalSetSeparationAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q)
    (hRep : ∀ q, IsInternalSetReplacementAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q) :
    InternalSetTaitConsistent (internalSetZFAxioms : V) :=
  internalSetTaitConsistent_of_sentence_model hκ.isLimitOrdinal.nonempty_cumulativeHierarchy
    (hκ.internalSetModelsZF_of_nativeSchemas hSep hRep)

theorem IsInaccessible.internalSetTaitConsistentZFC_of_nativeSchemas {κ : V}
    (hκ : IsInaccessible κ) (hAC : HasChoice V)
    (hSep : ∀ q, IsInternalSetSeparationAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q)
    (hRep : ∀ q, IsInternalSetReplacementAxiom q →
      internalSetSatisfies (cumulativeHierarchy κ) q) :
    InternalSetTaitConsistent (internalSetZFCAxioms : V) :=
  internalSetTaitConsistent_of_sentence_model hκ.isLimitOrdinal.nonempty_cumulativeHierarchy
    (hκ.internalSetModelsZFC_of_nativeSchemas hAC hSep hRep)

end
end FFL.FirstOrder.SetTheory

namespace FFL.FirstOrder.SetTheory
section

/-- A uniform native sentence-model callback, in every model of T,
is enough for an actual T-proof of the original base consistency
sentence. The callback must cover the whole native axiom set. -/
theorem setZFConsistency_provable_of_nativeModels {T : Theory ℒₛₑₜ} [𝗭𝗙 ⪯ T]
    (hModels : ∀ (M : Type) [SetStructure M] [Nonempty M]
      [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [M↓[ℒₛₑₜ] ⊧* T],
      ∃ A : M, IsNonempty A ∧ internalSetModelsTheory A (internalSetZFAxioms : M)) :
    T ⊢ setZFConsistency := by
  have : 𝗘𝗤 ℒₛₑₜ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗭𝗙)
    (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙) (inferInstance : 𝗭𝗙 ⪯ T)
  apply provable_of_models.{0} T
  intro M _ _ hM
  have : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_of_subtheory hM
  obtain ⟨A, hA, hModel⟩ := hModels M
  have hCon : M↓[ℒₛₑₜ] ⊧ setZFConsistency := models_setZFConsistency_iff.mpr
    (internalSetTaitConsistent_of_sentence_model hA hModel)
  simpa only [Semantics.models_iff] using hCon

theorem setZFCConsistency_provable_of_nativeModels {T : Theory ℒₛₑₜ} [𝗭𝗙 ⪯ T]
    (hModels : ∀ (M : Type) [SetStructure M] [Nonempty M]
      [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [M↓[ℒₛₑₜ] ⊧* T],
      ∃ A : M, IsNonempty A ∧ internalSetModelsTheory A (internalSetZFCAxioms : M)) :
    T ⊢ setZFCConsistency := by
  have : 𝗘𝗤 ℒₛₑₜ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗭𝗙)
    (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙) (inferInstance : 𝗭𝗙 ⪯ T)
  apply provable_of_models.{0} T
  intro M _ _ hM
  have : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_of_subtheory hM
  obtain ⟨A, hA, hModel⟩ := hModels M
  have hCon : M↓[ℒₛₑₜ] ⊧ setZFCConsistency := models_setZFCConsistency_iff.mpr
    (internalSetTaitConsistent_of_sentence_model hA hModel)
  simpa only [Semantics.models_iff] using hCon

/-- Native model reflection is the explicit remaining hypothesis.
The second-incompleteness obstruction itself is already concrete. -/
theorem zf_inaccessible_relative_consistency_unprovable_of_nativeModels
    (hCon : Entailment.Consistent ZermeloFraenkelInaccessible)
    (hModels : ∀ (M : Type) [SetStructure M] [Nonempty M]
      [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [M↓[ℒₛₑₜ] ⊧* ZermeloFraenkelInaccessible],
      ∃ A : M, IsNonempty A ∧ internalSetModelsTheory A (internalSetZFAxioms : M)) :
    𝗭𝗙 ⊬ setZFConsistency 🡒 setZFIConsistency :=
  zf_inaccessible_relative_consistency_unprovable_of_reflection hCon
    (setZFConsistency_provable_of_nativeModels hModels)

theorem zfc_inaccessible_relative_consistency_unprovable_of_nativeModels
    (hCon : Entailment.Consistent ZermeloFraenkelChoiceInaccessible)
    (hModels : ∀ (M : Type) [SetStructure M] [Nonempty M]
      [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [M↓[ℒₛₑₜ] ⊧* ZermeloFraenkelChoiceInaccessible],
      ∃ A : M, IsNonempty A ∧ internalSetModelsTheory A (internalSetZFCAxioms : M)) :
    𝗭𝗙𝗖 ⊬ setZFCConsistency 🡒 setZFCIConsistency :=
  zfc_inaccessible_relative_consistency_unprovable_of_reflection hCon
    (setZFCConsistency_provable_of_nativeModels hModels)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetInaccessibleReflection -/

namespace FFL.FirstOrder.SetTheory
section
section Native
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Uniform native ZF reflection in an inaccessible stage. This includes
every native separation/replacement code and internally finite universal
closure, without an external standardness hypothesis. -/
theorem IsInaccessible.internalSetModelsZF_cumulativeHierarchy {κ : V}
    (hκ : IsInaccessible κ) :
    internalSetModelsTheory (cumulativeHierarchy κ) (internalSetZFAxioms : V) :=
  hκ.internalSetModelsZF_of_nativeSchemas
    (fun _ hq ↦ hκ.internalSetSatisfies_cumulativeHierarchy_of_separationAxiom hq)
    (fun _ hq ↦ hκ.internalSetSatisfies_cumulativeHierarchy_of_replacementAxiom hq)

/-- Native ZFC reflection uses ambient choice only for the single
choice axiom. Both full native schemas already hold in base ZF. -/
theorem IsInaccessible.internalSetModelsZFC_cumulativeHierarchy {κ : V}
    (hκ : IsInaccessible κ) (hAC : HasChoice V) :
    internalSetModelsTheory (cumulativeHierarchy κ) (internalSetZFCAxioms : V) :=
  hκ.internalSetModelsZFC_of_nativeSchemas hAC
    (fun _ hq ↦ hκ.internalSetSatisfies_cumulativeHierarchy_of_separationAxiom hq)
    (fun _ hq ↦ hκ.internalSetSatisfies_cumulativeHierarchy_of_replacementAxiom hq)

/-- Native Tait soundness now excludes all internally finite ZF
contradictions, including internally nonstandard proofs. -/
theorem IsInaccessible.internalSetTaitConsistentZF {κ : V} (hκ : IsInaccessible κ) :
    InternalSetTaitConsistent (internalSetZFAxioms : V) :=
  internalSetTaitConsistent_of_sentence_model hκ.isLimitOrdinal.nonempty_cumulativeHierarchy
    hκ.internalSetModelsZF_cumulativeHierarchy

theorem IsInaccessible.internalSetTaitConsistentZFC {κ : V}
    (hκ : IsInaccessible κ) (hAC : HasChoice V) :
    InternalSetTaitConsistent (internalSetZFCAxioms : V) :=
  internalSetTaitConsistent_of_sentence_model hκ.isLimitOrdinal.nonempty_cumulativeHierarchy
    (hκ.internalSetModelsZFC_cumulativeHierarchy hAC)

end Native

/-- The inaccessible extension proves the original, explicit native ZF
consistency sentence. Completeness is applied uniformly to arbitrary
models of the extension, after full native schema soundness is proved. -/
theorem zfi_provable_setZFConsistency :
    ZermeloFraenkelInaccessible ⊢ setZFConsistency := by
  apply setZFConsistency_provable_of_nativeModels
  intro M _ _ _ hM
  obtain ⟨_hZF, κ, hκ⟩ := models_zf_inaccessible_iff.mp hM
  exact ⟨cumulativeHierarchy κ, hκ.isLimitOrdinal.nonempty_cumulativeHierarchy,
    hκ.internalSetModelsZF_cumulativeHierarchy⟩

theorem zfci_provable_setZFCConsistency :
    ZermeloFraenkelChoiceInaccessible ⊢ setZFCConsistency := by
  apply setZFCConsistency_provable_of_nativeModels
  intro M _ _ _ hM
  obtain ⟨hZFC, κ, hκ⟩ := models_zfc_inaccessible_iff.mp hM
  have hAC : HasChoice M := models_AC_iff.mp (models_of_subtheory hZFC)
  exact ⟨cumulativeHierarchy κ, hκ.isLimitOrdinal.nonempty_cumulativeHierarchy,
    hκ.internalSetModelsZFC_cumulativeHierarchy hAC⟩

/-- The approved conclusion is unprovability of the relative-consistency
implication, assuming consistency of the stronger theory. It is not a
refutation of the corresponding external implication. -/
theorem zf_inaccessible_relative_consistency_unprovable
    (hCon : Entailment.Consistent ZermeloFraenkelInaccessible) :
    𝗭𝗙 ⊬ setZFConsistency 🡒 setZFIConsistency :=
  zf_inaccessible_relative_consistency_unprovable_of_reflection hCon zfi_provable_setZFConsistency

theorem zfc_inaccessible_relative_consistency_unprovable
    (hCon : Entailment.Consistent ZermeloFraenkelChoiceInaccessible) :
    𝗭𝗙𝗖 ⊬ setZFCConsistency 🡒 setZFCIConsistency :=
  zfc_inaccessible_relative_consistency_unprovable_of_reflection hCon
    zfci_provable_setZFCConsistency
end
end FFL.FirstOrder.SetTheory
