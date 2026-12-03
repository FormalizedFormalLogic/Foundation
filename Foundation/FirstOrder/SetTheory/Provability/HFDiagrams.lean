module

public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.NameProofs
public import Foundation.FirstOrder.SetTheory.Provability.NamedApplication
public import Foundation.FirstOrder.SetTheory.Provability.NamedInsert
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Foundation.FirstOrder.SetTheory.Provability.TaitEquality

/-!
# Hereditarily Finite Positive and Negative Diagrams

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetHFNamedApplicationLogic -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every raw native HF presentation supports genuine negation transport
for arbitrary native closed unary predicates. Existence and uniqueness
are supplied by their actual native proofs, not semantic evaluation. -/
theorem internalSetZFProvable_hfName_apply_negation (c : V) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) :
    InternalSetZFProvable (internalSetAnd
      (internalSetImp (internalSetApply (internalSetHFName c) (internalSetNeg p))
        (internalSetNeg (internalSetApply (internalSetHFName c) p)))
      (internalSetImp (internalSetNeg (internalSetApply (internalSetHFName c) p))
        (internalSetApply (internalSetHFName c) (internalSetNeg p)))) := by
  exact internalSetTaitProvable_apply_negation_equivalence
    (internalSetZFProvable_hfName_exists c) (internalSetZFNameUnique_hfName c)
    (internalSetHFName_formula c) hp
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))

/-- Choice is not used; the actual native ZF derivation is transported. -/
theorem internalSetZFCProvable_hfName_apply_negation (c : V) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) :
    InternalSetZFCProvable (internalSetAnd
      (internalSetImp (internalSetApply (internalSetHFName c) (internalSetNeg p))
        (internalSetNeg (internalSetApply (internalSetHFName c) p)))
      (internalSetImp (internalSetNeg (internalSetApply (internalSetHFName c) p))
        (internalSetApply (internalSetHFName c) (internalSetNeg p)))) :=
  (internalSetZFProvable_hfName_apply_negation c hp).to_zfc

/-- The inaccessible extension inherits the same native implication proofs. -/
theorem internalSetZFIProvable_hfName_apply_negation (c : V) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) :
    InternalSetZFIProvable (internalSetAnd
      (internalSetImp (internalSetApply (internalSetHFName c) (internalSetNeg p))
        (internalSetNeg (internalSetApply (internalSetHFName c) p)))
      (internalSetImp (internalSetNeg (internalSetApply (internalSetHFName c) p))
        (internalSetApply (internalSetHFName c) (internalSetNeg p)))) :=
  (internalSetZFProvable_hfName_apply_negation c hp).to_zfi

/-- No ambient choice or inaccessible-cardinal assumption is introduced. -/
theorem internalSetZFCIProvable_hfName_apply_negation (c : V) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) :
    InternalSetZFCIProvable (internalSetAnd
      (internalSetImp (internalSetApply (internalSetHFName c) (internalSetNeg p))
        (internalSetNeg (internalSetApply (internalSetHFName c) p)))
      (internalSetImp (internalSetNeg (internalSetApply (internalSetHFName c) p))
        (internalSetApply (internalSetHFName c) (internalSetNeg p)))) :=
  (internalSetZFProvable_hfName_apply_negation c hp).to_zfi.to_zfci

/-- Conjunction commutes with native HF-named application through actual
proofs. The raw presentation and both native predicates may be nonstandard. -/
theorem internalSetZFProvable_hfName_apply_and (c : V) {p q : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q) :
    InternalSetZFProvable (internalSetAnd
      (internalSetImp (internalSetApply (internalSetHFName c) (internalSetAnd p q))
        (internalSetAnd (internalSetApply (internalSetHFName c) p)
          (internalSetApply (internalSetHFName c) q)))
      (internalSetImp (internalSetAnd (internalSetApply (internalSetHFName c) p)
          (internalSetApply (internalSetHFName c) q))
        (internalSetApply (internalSetHFName c) (internalSetAnd p q)))) :=
  internalSetTaitProvable_apply_and_equivalence (internalSetZFNameUnique_hfName c)
    (internalSetHFName_formula c) hp hq
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))

/-- Disjunction commutes with native HF-named application without any
semantic truth-reflection or external-standardness assumption. -/
theorem internalSetZFProvable_hfName_apply_or (c : V) {p q : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q) :
    InternalSetZFProvable (internalSetAnd
      (internalSetImp (internalSetApply (internalSetHFName c) (internalSetOr p q))
        (internalSetOr (internalSetApply (internalSetHFName c) p)
          (internalSetApply (internalSetHFName c) q)))
      (internalSetImp (internalSetOr (internalSetApply (internalSetHFName c) p)
          (internalSetApply (internalSetHFName c) q))
        (internalSetApply (internalSetHFName c) (internalSetOr p q)))) :=
  internalSetTaitProvable_apply_or_equivalence (internalSetHFName_formula c) hp hq
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFMembersProofs -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Actual native coverage of all members of a named set by a unary
predicate. The two guards are the set's name and actual membership;
the conclusion is a predicate instance, not a semantic assertion. -/
def InternalSetNameMembershipCoverage (T a p : V) : Prop :=
  ∀ w z, IsInternalSetTerm (ω : V) (0 : V) w →
    IsInternalSetTerm (ω : V) (0 : V) z →
      InternalSetTaitProvable T
        (insert (internalSetNeg (internalSetSyntacticSubst z a))
          (insert (internalSetNeg (internalSetRel (1 : V) w z))
            ({internalSetSyntacticSubst w p} : V)))

instance InternalSetNameMembershipCoverage.definable :
    ℒₛₑₜ-relation₃[V] InternalSetNameMembershipCoverage := by
  unfold InternalSetNameMembershipCoverage
  zdef

theorem InternalSetNameMembershipCoverage.mono {T U a p : V}
    (h : InternalSetNameMembershipCoverage T a p) (hTU : T ⊆ U) :
    InternalSetNameMembershipCoverage U a p := by
  intro w z hw hz
  exact (h w z hw hz).mono hTU

theorem InternalSetNameMembershipCoverage.context {T a p w z Γ : V}
    (h : InternalSetNameMembershipCoverage T a p)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z) (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst z a))
        (insert (internalSetNeg (internalSetRel (1 : V) w z))
          (insert (internalSetSyntacticSubst w p) Γ))) :=
  (h w z hw hz).signed_binary_context hΓ

theorem InternalSetNameMembershipCoverage.of_instances {T a p w z Γ : V}
    (h : InternalSetNameMembershipCoverage T a p)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hName : InternalSetTaitProvable T (insert (internalSetSyntacticSubst z a) Γ))
    (hMem : InternalSetTaitProvable T (insert (internalSetRel (1 : V) w z) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst w p) Γ) :=
  (h w z hw hz).signed_binary_of_instances hName hMem

/-- Turn a uniform actual contextual rule into a signed coverage sequent.
Explicit grammar makes its two identity premises meaningful. -/
theorem InternalSetNameMembershipCoverage.of_context_rule {T a p : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRule : ∀ w z Γ, IsInternalSetTerm (ω : V) (0 : V) w →
      IsInternalSetTerm (ω : V) (0 : V) z →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst z a) Γ) →
      InternalSetTaitProvable T (insert (internalSetRel (1 : V) w z) Γ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst w p) Γ)) :
    InternalSetNameMembershipCoverage T a p := by
  intro w z hw hz
  let A : V := internalSetSyntacticSubst z a
  let M : V := internalSetRel (1 : V) w z
  let P : V := internalSetSyntacticSubst w p
  let Γ : V := insert (internalSetNeg A) (insert (internalSetNeg M) ({P} : V))
  have hA := (ha.mono_free (empty_subset (ω : V))).syntacticSubst hz
  have hM : IsInternalSetOpenFormula M :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hw, hz⟩
  have hP := (hp.mono_free (empty_subset (ω : V))).syntacticSubst hw
  have hΓ : IsInternalSetSequent Γ :=
    ((isInternalSetSequent_singleton_iff.mpr hP).insert hM.neg).insert hA.neg
  have hApos : InternalSetTaitProvable T (insert A Γ) :=
    internalSetTaitProvable_closed (p := A) (hΓ.insert hA) (by simp) (by simp [Γ])
  have hMpos : InternalSetTaitProvable T (insert M Γ) :=
    internalSetTaitProvable_closed (p := M) (hΓ.insert hM) (by simp) (by simp [Γ])
  exact (hRule w z Γ hw hz hApos hMpos).weaken hΓ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · exact hq)

theorem InternalSetNameMembershipCoverage.emptyName {T p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setEmptyMembershipSentence} : V)) :
    InternalSetNameMembershipCoverage T internalSetEmptyName p := by
  apply InternalSetNameMembershipCoverage.of_context_rule internalSetEmptyName_formula hp
  intro w z Γ hw hz hEmpty hMem
  have hΓ : IsInternalSetSequent Γ := hMem.sequent.subset (by intro q hq; simp [hq])
  have hM : IsInternalSetOpenFormula (internalSetRel (1 : V) w z) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hw, hz⟩
  have hNot : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetRel (1 : V) w z)) Γ) := by
    simpa only [internalSetNeg_rel] using
      InternalSetTaitProvable.empty_not_mem_context hSeed hw hz hEmpty
  exact (hMem.cut hNot hΓ hM).weaken
    (hΓ.insert ((hp.mono_free (empty_subset _)).syntacticSubst hw))
    (by intro q hq; simp [hq])

private theorem fresh_term (n : ℕ) :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (n : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, ofNat_mem_ω n⟩

private theorem shift_instance_twice {p w : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetSyntacticSubst w p)) =
      internalSetSyntacticSubst
        (internalSetTermFreeShift (internalSetTermFreeShift w)) p := by
  rw [internalSetSyntacticShift_subst_of_closed hp hw,
    internalSetSyntacticShift_subst_of_closed hp hw.termFreeShift]

private theorem weaken_insert {T Γ Δ P : V}
    (h : InternalSetTaitProvable T (insert P Γ))
    (hΔ : IsInternalSetSequent Δ) (hIncl : Γ ⊆ Δ) :
    InternalSetTaitProvable T (insert P Δ) :=
  h.weaken (hΔ.insert (h.sequent.2 P (by simp))) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · exact mem_insert.mpr (.inr (hIncl q hq)))

private theorem drop_present {T Γ P : V}
    (h : InternalSetTaitProvable T (insert P Γ))
    (hΓ : IsInternalSetSequent Γ) (hP : P ∈ Γ) : InternalSetTaitProvable T Γ :=
  h.weaken hΓ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hP
    · exact hq)

/-- Insertion adds the head name as one more disjunct covering members.
Only the bounding-set name is opened; the closed output predicate and
the entire old context undergo the exact same two free shifts. -/
theorem InternalSetNameMembershipCoverage.insertName {T a b p : V}
    (hTail : InternalSetNameMembershipCoverage T b p)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetNameMembershipCoverage T (internalSetInsertName a b) (internalSetOr a p) := by
  have hOr := isInternalSetFormula_or_iff.mpr ⟨ha, hp⟩
  apply InternalSetNameMembershipCoverage.of_context_rule (ha.insertName hb) hOr
  intro w z Γ hw hz hInsert hMem
  apply hInsert.insertName_elim_into ha hb hz
    ((hOr.mono_free (empty_subset _)).syntacticSubst hw) hRefl
  intro Δ hΔ hOld hA hB hI
  let w₂ : V := internalSetTermFreeShift (internalSetTermFreeShift w)
  let z₂ : V := internalSetTermFreeShift (internalSetTermFreeShift z)
  let A : V := internalSetSyntacticSubst w₂ a
  let P : V := internalSetSyntacticSubst w₂ p
  let O : V := internalSetOr A P
  let Θ : V := insert O Δ
  have hw₂ : IsInternalSetTerm (ω : V) (0 : V) w₂ := hw.termFreeShift.termFreeShift
  have hz₂ : IsInternalSetTerm (ω : V) (0 : V) z₂ := hz.termFreeShift.termFreeShift
  have hAf : IsInternalSetOpenFormula A := (ha.mono_free (empty_subset _)).syntacticSubst hw₂
  have hPf : IsInternalSetOpenFormula P := (hp.mono_free (empty_subset _)).syntacticSubst hw₂
  have hOf : IsInternalSetOpenFormula O := isInternalSetFormula_or_iff.mpr ⟨hAf, hPf⟩
  have hΘ : IsInternalSetSequent Θ := hΔ.insert hOf
  have hΔΘ : Δ ⊆ Θ := by intro q hq; simp [Θ, hq]
  have hMemShift := hMem.shift.shift
  rw [internalSetShiftSequent_insert, internalSetShiftSequent_insert,
    internalSetSyntacticShift_rel, internalSetSyntacticShift_rel] at hMemShift
  have hM : InternalSetTaitProvable T (insert (internalSetRel (1 : V) w₂ z₂) Δ) :=
    weaken_insert hMemShift hΔ hOld
  have hIΘ := weaken_insert hI hΘ hΔΘ
  have hMΘ := weaken_insert hM hΘ hΔΘ
  have hEq : IsInternalSetOpenFormula
      (internalSetRel (0 : V) w₂ (internalSetFvar (1 : V))) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hw₂, fresh_term 1⟩
  have hOldMem : IsInternalSetOpenFormula
      (internalSetRel (1 : V) w₂ (internalSetFvar (0 : V))) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hw₂, fresh_term 0⟩
  have hEqCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetRel (0 : V) w₂ (internalSetFvar (1 : V)))) Θ) := by
    let K : V := insert (internalSetNeg
      (internalSetRel (0 : V) w₂ (internalSetFvar (1 : V)))) Θ
    have hK : IsInternalSetSequent K := hΘ.insert hEq.neg
    have hIncl : Δ ⊆ K := by intro q hq; simp [K, Θ, hq]
    have hHead := weaken_insert hA hK hIncl
    have hEqPos : InternalSetTaitProvable T
        (insert (internalSetRel (0 : V) w₂ (internalSetFvar (1 : V))) K) :=
      internalSetTaitProvable_closed
        (p := internalSetRel (0 : V) w₂ (internalSetFvar (1 : V)))
        (hK.insert hEq) (by simp) (by simp [K])
    have hReverse := hEqPos.eq_symm_context hSymm
    have hSubst := internalSetTaitProvable_eq_substitution_imp hRefl hSymm hRel
      (ha.mono_free (empty_subset _)) (fresh_term 1) hw₂
    have hSubstK := hSubst.weaken
      (hK.insert (isInternalSetSequent_singleton_iff.mp hSubst.sequent))
      (fun _ hq ↦ mem_insert.mpr (.inl (mem_singleton_iff.mp hq)))
    have hAt : InternalSetTaitProvable T (insert A K) :=
      (hSubstK.modusPonens_context hReverse).modusPonens_context hHead
    have hOut : InternalSetTaitProvable T (insert O K) := hAt.or_intro_left_context hPf
    exact drop_present hOut hK (by simp [Θ])
  have hTailCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetRel (1 : V) w₂ (internalSetFvar (0 : V)))) Θ) := by
    let K : V := insert (internalSetNeg
      (internalSetRel (1 : V) w₂ (internalSetFvar (0 : V)))) Θ
    have hK : IsInternalSetSequent K := hΘ.insert hOldMem.neg
    have hIncl : Δ ⊆ K := by intro q hq; simp [K, Θ, hq]
    have hBpos := weaken_insert hB hK hIncl
    have hMemPos : InternalSetTaitProvable T
        (insert (internalSetRel (1 : V) w₂ (internalSetFvar (0 : V))) K) :=
      internalSetTaitProvable_closed
        (p := internalSetRel (1 : V) w₂ (internalSetFvar (0 : V)))
        (hK.insert hOldMem) (by simp) (by simp [K])
    have hPt := hTail.of_instances hw₂ (fresh_term 0) hBpos hMemPos
    have hOut : InternalSetTaitProvable T (insert O K) := hPt.or_intro_right_context hAf
    exact drop_present hOut hK (by simp [Θ])
  have hResult : InternalSetTaitProvable T Θ :=
    InternalSetTaitProvable.insert_mem_cases_elim hSeed hw₂ hz₂
      (fresh_term 1) (fresh_term 0) hIΘ hMΘ hEqCase hTailCase
  rw [shift_instance_twice hOr hw]
  simpa only [Θ, O, A, P, w₂, internalSetSyntacticSubst, internalSetSubst,
    internalSetSubstAt_or zero_mem_ω] using hResult

/-- Every raw HF presentation has actual native membership exhaustion.
The native rank induction reduces only the raw tail; no enumeration by
external finite syntax and no body-parameter reassignment is involved. -/
theorem internalSetZF_hfMembersCoverage (c : V) :
    InternalSetNameMembershipCoverage (internalSetZFAxioms : V)
      (internalSetHFName c) (internalSetHFMembersName c) := by
  have hAll : ∀ c : V, True → InternalSetNameMembershipCoverage (internalSetZFAxioms : V)
      (internalSetHFName c) (internalSetHFMembersName c) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ InternalSetNameMembershipCoverage (internalSetZFAxioms : V)
        (internalSetHFName c) (internalSetHFMembersName c)) (by zdef)
    intro c _ ih
    by_cases hc : IsKPair c
    · obtain ⟨x, y, rfl⟩ := hc
      rw [internalSetHFName_kpair, internalSetHFMembersName_kpair]
      exact (ih y trivial (rank_lt_kpair_right x y)).insertName
        (internalSetHFName_formula x) (internalSetHFName_formula y)
        (internalSetHFMembersName_formula y) internalSetZFProvable_insertMembershipSentence
        (quoteSetSentence_mem_internalSetZFAxioms
          (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
        (quoteSetSentence_mem_internalSetZFAxioms
          (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
        (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
          (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))
    · rw [internalSetHFName_of_not_pair hc, internalSetHFMembersName_of_not_pair hc]
      exact InternalSetNameMembershipCoverage.emptyName
        (isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω 1))
        internalSetZFProvable_emptyMembershipSentence
  exact hAll c trivial

theorem internalSetZFTaitProvable_hfMembers_of_mem {c w z Γ : V}
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hName : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst z (internalSetHFName c)) Γ))
    (hMem : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetRel (1 : V) w z) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst w (internalSetHFMembersName c)) Γ) :=
  (internalSetZF_hfMembersCoverage c).of_instances hw hz hName hMem

theorem internalSetHFMembersCoverage_of_zf_subset {T : V}
    (hT : (internalSetZFAxioms : V) ⊆ T) (c : V) :
    InternalSetNameMembershipCoverage T (internalSetHFName c) (internalSetHFMembersName c) :=
  (internalSetZF_hfMembersCoverage c).mono hT
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNameSubsets -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Actual signed subset diagrams between native unary names. -/
def InternalSetNameSubset (T a b : V) : Prop :=
  ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
    IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b))
          ({internalSetSubsetInstance s t} : V)))

/-- The negative diagram is a proof of the literal native negation of
subset, not host-level failure to find a positive subset proof. -/
def InternalSetNameNSubset (T a b : V) : Prop :=
  ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
    IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b))
          ({internalSetNeg (internalSetSubsetInstance s t)} : V)))

instance InternalSetNameSubset.definable : ℒₛₑₜ-relation₃[V] InternalSetNameSubset := by
  unfold InternalSetNameSubset
  zdef

instance InternalSetNameNSubset.definable : ℒₛₑₜ-relation₃[V] InternalSetNameNSubset := by
  unfold InternalSetNameNSubset
  zdef

theorem InternalSetNameSubset.mono {T U a b : V}
    (h : InternalSetNameSubset T a b) (hTU : T ⊆ U) : InternalSetNameSubset U a b := by
  intro s t hs ht
  exact (h s t hs ht).mono hTU

theorem InternalSetNameNSubset.mono {T U a b : V}
    (h : InternalSetNameNSubset T a b) (hTU : T ⊆ U) : InternalSetNameNSubset U a b := by
  intro s t hs ht
  exact (h s t hs ht).mono hTU

theorem InternalSetNameSubset.context {T a b s t Γ : V}
    (h : InternalSetNameSubset T a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b))
          (insert (internalSetSubsetInstance s t) Γ))) :=
  (h s t hs ht).signed_binary_context hΓ

theorem InternalSetNameNSubset.context {T a b s t Γ : V}
    (h : InternalSetNameNSubset T a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b))
          (insert (internalSetNeg (internalSetSubsetInstance s t)) Γ))) :=
  (h s t hs ht).signed_binary_context hΓ

theorem InternalSetNameSubset.of_instances {T a b s t Γ : V}
    (h : InternalSetNameSubset T a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hB : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSubsetInstance s t) Γ) :=
  (h s t hs ht).signed_binary_of_instances hA hB

theorem InternalSetNameNSubset.of_instances {T a b s t Γ : V}
    (h : InternalSetNameNSubset T a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hB : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ)) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetSubsetInstance s t)) Γ) :=
  (h s t hs ht).signed_binary_of_instances hA hB

private theorem signed_of_context_rule {T a b : V} (P : V → V → V)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hP : ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t → IsInternalSetOpenFormula (P s t))
    (hRule : ∀ s t Γ, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) →
      InternalSetTaitProvable T (insert (P s t) Γ)) :
    ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b)) ({P s t} : V))) := by
  intro s t hs ht
  let Γ : V := insert (internalSetNeg (internalSetSyntacticSubst s a))
    (insert (internalSetNeg (internalSetSyntacticSubst t b)) ({P s t} : V))
  have hAf := (ha.mono_free (empty_subset (ω : V))).syntacticSubst hs
  have hBf := (hb.mono_free (empty_subset (ω : V))).syntacticSubst ht
  have hΓ : IsInternalSetSequent Γ :=
    ((isInternalSetSequent_singleton_iff.mpr (hP s t hs ht)).insert hBf.neg).insert hAf.neg
  have hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst s a)
      (hΓ.insert hAf) (by simp) (by simp [Γ])
  have hB : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst t b)
      (hΓ.insert hBf) (by simp) (by simp [Γ])
  exact (hRule s t Γ hs ht hA hB).weaken hΓ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · exact hq)

theorem InternalSetNameSubset.of_context_rule {T a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hRule : ∀ s t Γ, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) →
      InternalSetTaitProvable T (insert (internalSetSubsetInstance s t) Γ)) :
    InternalSetNameSubset T a b :=
  signed_of_context_rule internalSetSubsetInstance ha hb
    (fun _ _ hs ht ↦ internalSetSubsetInstance_formula hs ht) hRule

theorem InternalSetNameNSubset.of_context_rule {T a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hRule : ∀ s t Γ, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) →
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSubsetInstance s t)) Γ)) :
    InternalSetNameNSubset T a b :=
  signed_of_context_rule (fun s t ↦ internalSetNeg (internalSetSubsetInstance s t)) ha hb
    (fun _ _ hs ht ↦ (internalSetSubsetInstance_formula hs ht).neg) hRule

private theorem fresh_zero : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩

private theorem fresh_one : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (1 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, ofNat_mem_ω 1⟩

private noncomputable def shiftTerm2 (t : V) : V :=
  internalSetTermFreeShift (internalSetTermFreeShift t)

private theorem shift_subset_twice {s t : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetSubsetInstance s t)) =
      internalSetSubsetInstance (shiftTerm2 s) (shiftTerm2 t) := by
  rw [internalSetSyntacticShift_subsetInstance hs ht,
    internalSetSyntacticShift_subsetInstance hs.termFreeShift ht.termFreeShift]
  rfl

private theorem shift_nsubset_twice {s t : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticShift
      (internalSetSyntacticShift (internalSetNeg (internalSetSubsetInstance s t))) =
        internalSetNeg (internalSetSubsetInstance (shiftTerm2 s) (shiftTerm2 t)) := by
  rw [internalSetSyntacticShift_neg (internalSetSubsetInstance_formula hs ht),
    internalSetSyntacticShift_neg (internalSetSubsetInstance_formula hs ht).syntacticShift,
    shift_subset_twice hs ht]

private theorem mem_shift_twice {p Γ : V} (hp : p ∈ Γ) :
    internalSetSyntacticShift (internalSetSyntacticShift p) ∈
      internalSetShiftSequent (internalSetShiftSequent Γ) :=
  mem_internalSetShiftSequent.mpr
    ⟨internalSetSyntacticShift p, mem_internalSetShiftSequent.mpr ⟨p, hp, rfl⟩, rfl⟩

private theorem identity_of_neg_mem {T Γ p : V} (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetOpenFormula p) (hn : internalSetNeg p ∈ Γ) :
    InternalSetTaitProvable T (insert p Γ) :=
  internalSetTaitProvable_closed (p := p) (hΓ.insert hp) (by simp) (by simp [hn])

/-- A uniform two-witness frame for positive and negative subset outputs
from a left insertion name. Every old free term and side formula shifts twice. -/
private theorem insert_left_relation_context {T Γ c b d s t : V} (R : V → V → V)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hd : IsInternalSetFormula (∅ : V) (1 : V) d)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hInsert : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst s (internalSetInsertName c b)) Γ))
    (hD : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t d) Γ))
    (hR : IsInternalSetOpenFormula (R s t))
    (hShift : internalSetSyntacticShift (internalSetSyntacticShift (R s t)) =
      R (shiftTerm2 s) (shiftTerm2 t))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hBuild : ∀ Δ, IsInternalSetSequent Δ →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (internalSetFvar (1 : V)) c) Δ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) b) Δ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (shiftTerm2 t) d) Δ) →
      InternalSetTaitProvable T (insert (internalSetInsertGraph (shiftTerm2 s)
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))) Δ) →
      InternalSetTaitProvable T (insert (R (shiftTerm2 s) (shiftTerm2 t)) Δ)) :
    InternalSetTaitProvable T (insert (R s t) Γ) := by
  let Δ : V := insert (R s t) Γ
  let K : V := insert
    (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (1 : V)) c))
    (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) b))
      (insert (internalSetNeg (internalSetInsertGraph (shiftTerm2 s)
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))))
        (internalSetShiftSequent (internalSetShiftSequent Δ))))
  have hΓ : IsInternalSetSequent Γ := hD.sequent.subset (by intro p hp; simp [hp])
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hR
  have hC := (hc.mono_free (empty_subset (ω : V))).syntacticSubst fresh_one
  have hB := (hb.mono_free (empty_subset (ω : V))).syntacticSubst fresh_zero
  have hI : IsInternalSetOpenFormula (internalSetInsertGraph (shiftTerm2 s)
      (internalSetFvar (1 : V)) (internalSetFvar (0 : V))) :=
    internalSetInsertGraph_formula hs.termFreeShift.termFreeShift fresh_one fresh_zero
  have hK : IsInternalSetSequent K :=
    ((hΔ.shift.shift.insert hI.neg).insert hB.neg).insert hC.neg
  have hInsertForm := hInsert.sequent.2
    (internalSetSyntacticSubst s (internalSetInsertName c b)) (by simp)
  have hInsert' : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst s (internalSetInsertName c b)) Δ) :=
    hInsert.weaken (hΔ.insert hInsertForm) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hp))))
  apply hInsert'.insertName_elim hc hb hs hRefl
  change InternalSetTaitProvable T K
  have hCpos := identity_of_neg_mem (T := T) hK hC (by simp [K])
  have hBpos := identity_of_neg_mem (T := T) hK hB (by simp [K])
  have hIpos := identity_of_neg_mem (T := T) hK hI (by simp [K])
  have hDshift := hD.shift.shift
  rw [internalSetShiftSequent_insert, internalSetShiftSequent_insert,
    shift_instance_twice hd ht] at hDshift
  have hSub : Γ ⊆ Δ := by intro p hp; simp [Δ, hp]
  have hSub2 := internalSetShiftSequent_mono (internalSetShiftSequent_mono hSub)
  have hDpos : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (shiftTerm2 t) d) K) :=
    hDshift.weaken (hK.insert
      ((hd.mono_free (empty_subset _)).syntacticSubst ht.termFreeShift.termFreeShift)) (by
        intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · exact mem_insert.mpr (.inl rfl)
        · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr
            (mem_insert.mpr (.inr (hSub2 p hp)))))))))
  have hOut := hBuild K hK hCpos hBpos hDpos hIpos
  have hOutMem : R (shiftTerm2 s) (shiftTerm2 t) ∈ K := by
    have hh := mem_shift_twice (Γ := Δ) (p := R s t) (by simp [Δ])
    rw [hShift] at hh
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hh)))))
  apply hOut.weaken hK
  intro p hp
  rcases mem_insert.mp hp with rfl | hp
  · exact hOutMem
  · exact hp

/-- The empty name is a subset of every grammatical native name. -/
theorem internalSetNameSubset_emptyName_left {T b : V}
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V)) :
    InternalSetNameSubset T (internalSetEmptyName : V) b := by
  apply InternalSetNameSubset.of_context_rule internalSetEmptyName_formula hb
  intro s t Γ hs ht hEmpty _hB
  exact InternalSetTaitProvable.subset_empty_context hSeed hs ht hEmpty

/-- Inserting a member of d into a subset of d preserves subset. -/
theorem InternalSetNameSubset.insertName {T c b d : V}
    (hSub : InternalSetNameSubset T b d)
    (hMem : InternalSetNameRel T (1 : V) c d)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hd : IsInternalSetFormula (∅ : V) (1 : V) d)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetNameSubset T (internalSetInsertName c b) d := by
  apply InternalSetNameSubset.of_context_rule (hc.insertName hb) hd
  intro s t Γ hs ht hInsert hD
  apply insert_left_relation_context internalSetSubsetInstance hc hb hd hs ht hInsert hD
    (internalSetSubsetInstance_formula hs ht) (shift_subset_twice hs ht) hRefl
  intro Δ _hΔ hC hB hD2 hI
  exact InternalSetTaitProvable.subset_insert_context hSeed
    hs.termFreeShift.termFreeShift ht.termFreeShift.termFreeShift fresh_one fresh_zero hI
    (hMem.of_instances fresh_one ht.termFreeShift.termFreeShift hC hD2)
    (hSub.of_instances fresh_zero ht.termFreeShift.termFreeShift hB hD2)

/-- A newly inserted nonmember is a witness to failure of subset. -/
theorem InternalSetNameNRel.not_subset_insert_head {T c b d : V}
    (hNMem : InternalSetNameNRel T (1 : V) c d)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hd : IsInternalSetFormula (∅ : V) (1 : V) d)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetNameNSubset T (internalSetInsertName c b) d := by
  apply InternalSetNameNSubset.of_context_rule (hc.insertName hb) hd
  intro s t Γ hs ht hInsert hD
  apply insert_left_relation_context (fun s t ↦ internalSetNeg (internalSetSubsetInstance s t))
    hc hb hd hs ht hInsert hD (internalSetSubsetInstance_formula hs ht).neg
    (shift_nsubset_twice hs ht) hRefl
  intro Δ _hΔ hC _hB hD2 hI
  exact InternalSetTaitProvable.not_subset_insert_head_context hSeed
    hs.termFreeShift.termFreeShift ht.termFreeShift.termFreeShift fresh_one fresh_zero hI
    (hNMem.of_instances fresh_one ht.termFreeShift.termFreeShift hC hD2)

/-- Failure of subset for the tail persists after insertion. -/
theorem InternalSetNameNSubset.insertName {T c b d : V}
    (hNSub : InternalSetNameNSubset T b d)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hd : IsInternalSetFormula (∅ : V) (1 : V) d)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetNameNSubset T (internalSetInsertName c b) d := by
  apply InternalSetNameNSubset.of_context_rule (hc.insertName hb) hd
  intro s t Γ hs ht hInsert hD
  apply insert_left_relation_context (fun s t ↦ internalSetNeg (internalSetSubsetInstance s t))
    hc hb hd hs ht hInsert hD (internalSetSubsetInstance_formula hs ht).neg
    (shift_nsubset_twice hs ht) hRefl
  intro Δ _hΔ _hC hB hD2 hI
  exact InternalSetTaitProvable.not_subset_insert_tail_context hSeed
    hs.termFreeShift.termFreeShift ht.termFreeShift.termFreeShift fresh_one fresh_zero hI
    (hNSub.of_instances fresh_zero ht.termFreeShift.termFreeShift hB hD2)

/-- Two actual subset diagrams yield the signed equality diagram. -/
theorem InternalSetNameSubset.eq_of_mutual {T a b : V}
    (hST : InternalSetNameSubset T a b) (hTS : InternalSetNameSubset T b a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V)) :
    InternalSetNameRel T (0 : V) a b := by
  apply InternalSetNameRel.of_context_rule ha hb (by simp)
  intro s t Γ hs ht hA hB
  exact InternalSetTaitProvable.eq_of_subsets_context hSeed hs ht
    (hST.of_instances hs ht hA hB) (hTS.of_instances ht hs hB hA)

/-- An actual negative subset diagram gives a signed inequality diagram. -/
theorem InternalSetNameNSubset.ne_of_not_subset {T a b : V}
    (hNST : InternalSetNameNSubset T a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V)) :
    InternalSetNameNRel T (0 : V) a b := by
  apply InternalSetNameNRel.of_context_rule ha hb (by simp)
  intro s t Γ hs ht hA hB
  exact InternalSetTaitProvable.neq_of_not_subset_context hSeed hs ht
    (hNST.of_instances hs ht hA hB)

theorem internalSetZFNameSubset_emptyName_left {b : V}
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) :
    InternalSetNameSubset (internalSetZFAxioms : V) (internalSetEmptyName : V) b :=
  internalSetNameSubset_emptyName_left hb internalSetZFProvable_subsetProofSentence

theorem internalSetZFNameSubset_insertName {c b d : V}
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hd : IsInternalSetFormula (∅ : V) (1 : V) d)
    (hMem : InternalSetNameRel (internalSetZFAxioms : V) (1 : V) c d)
    (hSub : InternalSetNameSubset (internalSetZFAxioms : V) b d) :
    InternalSetNameSubset (internalSetZFAxioms : V) (internalSetInsertName c b) d :=
  hSub.insertName hMem hc hb hd internalSetZFProvable_subsetProofSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))

theorem internalSetZFNameNSubset_insert_head {c b d : V}
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hd : IsInternalSetFormula (∅ : V) (1 : V) d)
    (hNMem : InternalSetNameNRel (internalSetZFAxioms : V) (1 : V) c d) :
    InternalSetNameNSubset (internalSetZFAxioms : V) (internalSetInsertName c b) d :=
  hNMem.not_subset_insert_head hc hb hd internalSetZFProvable_subsetProofSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))

theorem internalSetZFNameNSubset_insert_tail {c b d : V}
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hd : IsInternalSetFormula (∅ : V) (1 : V) d)
    (hNSub : InternalSetNameNSubset (internalSetZFAxioms : V) b d) :
    InternalSetNameNSubset (internalSetZFAxioms : V) (internalSetInsertName c b) d :=
  hNSub.insertName hc hb hd internalSetZFProvable_subsetProofSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))

theorem internalSetZFNameRel_eq_of_subsets {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hST : InternalSetNameSubset (internalSetZFAxioms : V) a b)
    (hTS : InternalSetNameSubset (internalSetZFAxioms : V) b a) :
    InternalSetNameRel (internalSetZFAxioms : V) (0 : V) a b :=
  hST.eq_of_mutual hTS ha hb internalSetZFProvable_subsetProofSentence

theorem internalSetZFNameNRel_ne_of_not_subset {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hNST : InternalSetNameNSubset (internalSetZFAxioms : V) a b) :
    InternalSetNameNRel (internalSetZFAxioms : V) (0 : V) a b :=
  hNST.ne_of_not_subset ha hb internalSetZFProvable_subsetProofSentence
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFAtomicDiagrams -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Signed atomic and subset diagrams for the decoded values of two raw
HF presentations. These are actual native derivations at all native term
labels, not satisfaction assertions or external finite-code enumerations. -/
def InternalSetHFAtomicDiagram (T c d : V) : Prop :=
  ((internalSetHFDecode c ∈ internalSetHFDecode d →
      InternalSetNameRel T (1 : V) (internalSetHFName c) (internalSetHFName d)) ∧
    (internalSetHFDecode c ∉ internalSetHFDecode d →
      InternalSetNameNRel T (1 : V) (internalSetHFName c) (internalSetHFName d))) ∧
  ((internalSetHFDecode c ⊆ internalSetHFDecode d →
      InternalSetNameSubset T (internalSetHFName c) (internalSetHFName d)) ∧
    (¬ internalSetHFDecode c ⊆ internalSetHFDecode d →
      InternalSetNameNSubset T (internalSetHFName c) (internalSetHFName d))) ∧
  ((internalSetHFDecode c = internalSetHFDecode d →
      InternalSetNameRel T (0 : V) (internalSetHFName c) (internalSetHFName d)) ∧
    (internalSetHFDecode c ≠ internalSetHFDecode d →
      InternalSetNameNRel T (0 : V) (internalSetHFName c) (internalSetHFName d)))

instance InternalSetHFAtomicDiagram.definable :
    ℒₛₑₜ-relation₃[V] InternalSetHFAtomicDiagram := by
  unfold InternalSetHFAtomicDiagram
  zdef

private abbrev MemCases (c d : V) : Prop :=
  (internalSetHFDecode c ∈ internalSetHFDecode d →
    InternalSetNameRel (internalSetZFAxioms : V) (1 :
      V) (internalSetHFName c) (internalSetHFName d)) ∧
  (internalSetHFDecode c ∉ internalSetHFDecode d →
    InternalSetNameNRel (internalSetZFAxioms : V) (1 :
      V) (internalSetHFName c) (internalSetHFName d))

private abbrev SubsetCases (c d : V) : Prop :=
  (internalSetHFDecode c ⊆ internalSetHFDecode d →
    InternalSetNameSubset (internalSetZFAxioms : V) (internalSetHFName c) (internalSetHFName d)) ∧
  (¬ internalSetHFDecode c ⊆ internalSetHFDecode d →
    InternalSetNameNSubset (internalSetZFAxioms : V) (internalSetHFName c) (internalSetHFName d))

private abbrev EqCases (c d : V) : Prop :=
  (internalSetHFDecode c = internalSetHFDecode d →
    InternalSetNameRel (internalSetZFAxioms : V) (0 :
      V) (internalSetHFName c) (internalSetHFName d)) ∧
  (internalSetHFDecode c ≠ internalSetHFDecode d →
    InternalSetNameNRel (internalSetZFAxioms : V) (0 :
      V) (internalSetHFName c) (internalSetHFName d))

private theorem membership_step (c d : V)
    (ih : ∀ e, rankPrecedes e d → InternalSetHFAtomicDiagram (internalSetZFAxioms : V) c e) :
    MemCases c d := by
  by_cases hd : IsKPair d
  · obtain ⟨x, y, rfl⟩ := hd
    have hx := ih x (rank_lt_kpair_left x y)
    have hy := ih y (rank_lt_kpair_right x y)
    constructor
    · intro hMem
      have hCases : internalSetHFDecode c = internalSetHFDecode x ∨
          internalSetHFDecode c ∈ internalSetHFDecode y := by
        simpa only [internalSetHFDecode_kpair, mem_insert] using hMem
      rw [internalSetHFName_kpair]
      rcases hCases with hEq | hMem
      · exact internalSetZFNameRel_mem_insert_of_eq (internalSetHFName_formula c)
          (internalSetHFName_formula x) (internalSetHFName_formula y) (hx.2.2.1 hEq)
      · exact internalSetZFNameRel_mem_insert_of_mem (internalSetHFName_formula c)
          (internalSetHFName_formula x) (internalSetHFName_formula y) (hy.1.1 hMem)
    · intro hNMem
      have hNEq : internalSetHFDecode c ≠ internalSetHFDecode x := by
        intro hEq
        apply hNMem
        rw [internalSetHFDecode_kpair, hEq]
        exact mem_insert.mpr (.inl rfl)
      have hNMemTail : internalSetHFDecode c ∉ internalSetHFDecode y := by
        intro hMem
        apply hNMem
        rw [internalSetHFDecode_kpair]
        exact mem_insert.mpr (.inr hMem)
      rw [internalSetHFName_kpair]
      exact internalSetZFNameNRel_not_mem_insert (internalSetHFName_formula c)
        (internalSetHFName_formula x) (internalSetHFName_formula y)
        (hx.2.2.2 hNEq) (hy.1.2 hNMemTail)
  · constructor
    · intro hMem
      rw [internalSetHFDecode_of_not_pair hd] at hMem
      exact (not_mem_empty hMem).elim
    · intro _hNMem
      rw [internalSetHFName_of_not_pair hd]
      exact internalSetZFNameNRel_emptyName_right (internalSetHFName_formula c)

private theorem subset_step (c d : V)
    (ih : ∀ e, rankPrecedes e c → InternalSetHFAtomicDiagram (internalSetZFAxioms : V) e d) :
    SubsetCases c d := by
  by_cases hc : IsKPair c
  · obtain ⟨x, y, rfl⟩ := hc
    have hx := ih x (rank_lt_kpair_left x y)
    have hy := ih y (rank_lt_kpair_right x y)
    constructor
    · intro hSub
      have hHead : internalSetHFDecode x ∈ internalSetHFDecode d := by
        apply hSub
        rw [internalSetHFDecode_kpair]
        exact mem_insert.mpr (.inl rfl)
      have hTail : internalSetHFDecode y ⊆ internalSetHFDecode d := by
        intro z hz
        apply hSub
        rw [internalSetHFDecode_kpair]
        exact mem_insert.mpr (.inr hz)
      rw [internalSetHFName_kpair]
      exact internalSetZFNameSubset_insertName (internalSetHFName_formula x)
        (internalSetHFName_formula y) (internalSetHFName_formula d)
        (hx.1.1 hHead) (hy.2.1.1 hTail)
    · intro hNSub
      rw [internalSetHFName_kpair]
      by_cases hHead : internalSetHFDecode x ∈ internalSetHFDecode d
      · have hNTail : ¬ internalSetHFDecode y ⊆ internalSetHFDecode d := by
          intro hTail
          apply hNSub
          intro z hz
          rw [internalSetHFDecode_kpair, mem_insert] at hz
          rcases hz with rfl | hz
          · exact hHead
          · exact hTail z hz
        exact internalSetZFNameNSubset_insert_tail (internalSetHFName_formula x)
          (internalSetHFName_formula y) (internalSetHFName_formula d) (hy.2.1.2 hNTail)
      · exact internalSetZFNameNSubset_insert_head (internalSetHFName_formula x)
          (internalSetHFName_formula y) (internalSetHFName_formula d) (hx.1.2 hHead)
  · constructor
    · intro _hSub
      rw [internalSetHFName_of_not_pair hc]
      exact internalSetZFNameSubset_emptyName_left (internalSetHFName_formula d)
    · intro hNSub
      apply False.elim
      apply hNSub
      rw [internalSetHFDecode_of_not_pair hc]
      exact empty_subset _

private theorem equality_from_subsets (c d : V)
    (hCD : SubsetCases c d) (hDC : SubsetCases d c) : EqCases c d := by
  constructor
  · intro hEq
    have hSub : internalSetHFDecode c ⊆ internalSetHFDecode d := hEq ▸ subset_refl _
    have hRev : internalSetHFDecode d ⊆ internalSetHFDecode c := hEq ▸ subset_refl _
    exact internalSetZFNameRel_eq_of_subsets (internalSetHFName_formula c)
      (internalSetHFName_formula d) (hCD.1 hSub) (hDC.1 hRev)
  · intro hNEq
    by_cases hSub : internalSetHFDecode c ⊆ internalSetHFDecode d
    · have hNRev : ¬ internalSetHFDecode d ⊆ internalSetHFDecode c :=
        fun hRev ↦ hNEq (subset_antisymm hSub hRev)
      exact (internalSetZFNameNRel_ne_of_not_subset (internalSetHFName_formula d)
        (internalSetHFName_formula c) (hDC.2 hNRev)).eq_symm
        (internalSetHFName_formula d) (internalSetHFName_formula c)
        (quoteSetSentence_mem_internalSetZFAxioms
          (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    · exact internalSetZFNameNRel_ne_of_not_subset (internalSetHFName_formula c)
        (internalSetHFName_formula d) (hCD.2 hSub)

/-- Simultaneous native signed HF atomic proof production. The outer
and inner rank inductions retain both orientations, so each recursive
call lowers one raw-code coordinate without assuming external finiteness. -/
theorem internalSetZF_hfAtomicDiagram (c d : V) :
    InternalSetHFAtomicDiagram (internalSetZFAxioms : V) c d := by
  have hAll : ∀ c : V, True → ∀ d,
      InternalSetHFAtomicDiagram (internalSetZFAxioms : V) c d ∧
        InternalSetHFAtomicDiagram (internalSetZFAxioms : V) d c := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ ∀ d, InternalSetHFAtomicDiagram (internalSetZFAxioms : V) c d ∧
        InternalSetHFAtomicDiagram (internalSetZFAxioms : V) d c) (by zdef)
    intro c _ ihC
    have hInner : ∀ d : V, True →
        InternalSetHFAtomicDiagram (internalSetZFAxioms : V) c d ∧
          InternalSetHFAtomicDiagram (internalSetZFAxioms : V) d c := by
      apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
        rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
        (fun d ↦ InternalSetHFAtomicDiagram (internalSetZFAxioms : V) c d ∧
          InternalSetHFAtomicDiagram (internalSetZFAxioms : V) d c) (by zdef)
      intro d _ ihD
      have hLeft (e : V) (he : rankPrecedes e c) := ihC e trivial he d
      have hRight (e : V) (he : rankPrecedes e d) := ihD e trivial he
      have hMCD := membership_step c d (fun e he ↦ (hRight e he).1)
      have hMDC := membership_step d c (fun e he ↦ (hLeft e he).2)
      have hSCD := subset_step c d (fun e he ↦ (hLeft e he).1)
      have hSDC := subset_step d c (fun e he ↦ (hRight e he).2)
      exact ⟨⟨hMCD, hSCD, equality_from_subsets c d hSCD hSDC⟩,
        ⟨hMDC, hSDC, equality_from_subsets d c hSDC hSCD⟩⟩
    exact fun d ↦ hInner d trivial
  exact (hAll c trivial d).1

theorem internalSetZFNameRel_hfName_mem {c d : V}
    (h : internalSetHFDecode c ∈ internalSetHFDecode d) :
    InternalSetNameRel (internalSetZFAxioms : V) (1 :
      V) (internalSetHFName c) (internalSetHFName d) :=
  (internalSetZF_hfAtomicDiagram c d).1.1 h

theorem internalSetZFNameNRel_hfName_not_mem {c d : V}
    (h : internalSetHFDecode c ∉ internalSetHFDecode d) :
    InternalSetNameNRel (internalSetZFAxioms : V) (1 :
      V) (internalSetHFName c) (internalSetHFName d) :=
  (internalSetZF_hfAtomicDiagram c d).1.2 h

theorem internalSetZFNameSubset_hfName_subset {c d : V}
    (h : internalSetHFDecode c ⊆ internalSetHFDecode d) :
    InternalSetNameSubset (internalSetZFAxioms : V) (internalSetHFName c) (internalSetHFName d) :=
  (internalSetZF_hfAtomicDiagram c d).2.1.1 h

theorem internalSetZFNameNSubset_hfName_not_subset {c d : V}
    (h : ¬ internalSetHFDecode c ⊆ internalSetHFDecode d) :
    InternalSetNameNSubset (internalSetZFAxioms : V) (internalSetHFName c) (internalSetHFName d) :=
  (internalSetZF_hfAtomicDiagram c d).2.1.2 h

theorem internalSetZFNameRel_hfName_eq {c d : V}
    (h : internalSetHFDecode c = internalSetHFDecode d) :
    InternalSetNameRel (internalSetZFAxioms : V) (0 :
      V) (internalSetHFName c) (internalSetHFName d) :=
  (internalSetZF_hfAtomicDiagram c d).2.2.1 h

theorem internalSetZFNameNRel_hfName_ne {c d : V}
    (h : internalSetHFDecode c ≠ internalSetHFDecode d) :
    InternalSetNameNRel (internalSetZFAxioms : V) (0 :
      V) (internalSetHFName c) (internalSetHFName d) :=
  (internalSetZF_hfAtomicDiagram c d).2.2.2 h

/-- Every native extension of ZF inherits the same six signed diagrams. -/
theorem internalSetHFAtomicDiagram_of_zf_subset {T : V}
    (hT : (internalSetZFAxioms : V) ⊆ T) (c d : V) : InternalSetHFAtomicDiagram T c d := by
  have h := internalSetZF_hfAtomicDiagram c d
  exact ⟨⟨fun hm ↦ (h.1.1 hm).mono hT, fun hn ↦ (h.1.2 hn).mono hT⟩,
    ⟨fun hs ↦ (h.2.1.1 hs).mono hT, fun hn ↦ (h.2.1.2 hn).mono hT⟩,
    ⟨fun he ↦ (h.2.2.1 he).mono hT, fun hn ↦ (h.2.2.2 hn).mono hT⟩⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFNameAssignments -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Name every raw read of a parameter graph on its specified native
domain. The graph itself need not be a function or a well-formed code:
the existing total raw read and HF decoder defaults are preserved. -/
noncomputable def internalSetHFNameAssignment (n c : V) : V :=
  classFunctionRestriction (fun i ↦ internalSetHFName (c ‘ i)) (by zdef) n

instance internalSetHFNameAssignment.definable :
    ℒₛₑₜ-function₂[V] internalSetHFNameAssignment := by
  have hd : ℒₛₑₜ-relation₃[V] (fun a n c ↦ ∀ p,
      p ∈ a ↔ ∃ i ∈ n, p = ⟨i, internalSetHFName (c ‘ i)⟩ₖ) := by zdef
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff, internalSetHFNameAssignment, mem_classFunctionRestriction]
  rfl

theorem mem_internalSetHFNameAssignment {n c p : V} :
    p ∈ internalSetHFNameAssignment n c ↔
      ∃ i ∈ n, p = ⟨i, internalSetHFName (c ‘ i)⟩ₖ :=
  mem_classFunctionRestriction

instance internalSetHFNameAssignment.isFunction (n c : V) :
    IsFunction (internalSetHFNameAssignment n c) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem internalSetHFNameAssignment_domain (n c : V) :
    domain (internalSetHFNameAssignment n c) = n :=
  domain_classFunctionRestriction _ _ _

theorem internalSetHFNameAssignment_value {n c i : V} (hi : i ∈ n) :
    (internalSetHFNameAssignment n c) ‘ i = internalSetHFName (c ‘ i) :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩)

theorem internalSetHFNameAssignment_formula {n c i : V} (hi : i ∈ n) :
    IsInternalSetFormula (∅ : V) (1 : V) ((internalSetHFNameAssignment n c) ‘ i) := by
  rw [internalSetHFNameAssignment_value hi]
  exact internalSetHFName_formula _

/-- The matching assignment of represented values, not of raw codes. -/
noncomputable def internalSetHFDecodeAssignment (n c : V) : V :=
  classFunctionRestriction (fun i ↦ internalSetHFDecode (c ‘ i)) (by zdef) n

instance internalSetHFDecodeAssignment.definable :
    ℒₛₑₜ-function₂[V] internalSetHFDecodeAssignment := by
  have hd : ℒₛₑₜ-relation₃[V] (fun a n c ↦ ∀ p,
      p ∈ a ↔ ∃ i ∈ n, p = ⟨i, internalSetHFDecode (c ‘ i)⟩ₖ) := by zdef
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff, internalSetHFDecodeAssignment, mem_classFunctionRestriction]
  rfl

theorem mem_internalSetHFDecodeAssignment {n c p : V} :
    p ∈ internalSetHFDecodeAssignment n c ↔
      ∃ i ∈ n, p = ⟨i, internalSetHFDecode (c ‘ i)⟩ₖ :=
  mem_classFunctionRestriction

instance internalSetHFDecodeAssignment.isFunction (n c : V) :
    IsFunction (internalSetHFDecodeAssignment n c) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem internalSetHFDecodeAssignment_domain (n c : V) :
    domain (internalSetHFDecodeAssignment n c) = n :=
  domain_classFunctionRestriction _ _ _

theorem internalSetHFDecodeAssignment_value {n c i : V} (hi : i ∈ n) :
    (internalSetHFDecodeAssignment n c) ‘ i = internalSetHFDecode (c ‘ i) :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩)

/-- All reads decode to HF, even for a malformed source graph. -/
theorem internalSetHFDecodeAssignment_mem_function (n c : V) :
    internalSetHFDecodeAssignment n c ∈ cumulativeHierarchy (ω : V) ^ n := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_internalSetHFDecodeAssignment.mp hp
    exact kpair_mem_iff.mpr ⟨hi, internalSetHFDecode_mem_cumulativeHierarchy_omega _⟩
  · intro i hi
    refine ⟨internalSetHFDecode (c ‘ i),
      kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩, ?_⟩
    intro t ht
    exact (kpair_mem_classFunctionRestriction.mp ht).2

/-- Agreeing raw reads suffice. No injectivity of HF presentations is
asserted by either of these graph congruence theorems. -/
theorem internalSetHFNameAssignment_congr {n c d : V}
    (h : ∀ i ∈ n, c ‘ i = d ‘ i) :
    internalSetHFNameAssignment n c = internalSetHFNameAssignment n d := by
  ext p
  simp only [mem_internalSetHFNameAssignment]
  constructor <;> rintro ⟨i, hi, rfl⟩
  · exact ⟨i, hi, by rw [h i hi]⟩
  · exact ⟨i, hi, by rw [h i hi]⟩

theorem internalSetHFDecodeAssignment_congr {n c d : V}
    (h : ∀ i ∈ n, c ‘ i = d ‘ i) :
    internalSetHFDecodeAssignment n c = internalSetHFDecodeAssignment n d := by
  ext p
  simp only [mem_internalSetHFDecodeAssignment]
  constructor <;> rintro ⟨i, hi, rfl⟩
  · exact ⟨i, hi, by rw [h i hi]⟩
  · exact ⟨i, hi, by rw [h i hi]⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFQuantifierFreeProofs -/

namespace FFL.FirstOrder.SetTheory
section
/-- The external quantifier-free fragment of set-theoretic syntax. This
predicate does not classify arbitrary native formula codes as standard. -/
inductive IsSetQuantifierFree {ξ : Type*} : {n : ℕ} → Semiformula ℒₛₑₜ ξ n → Prop
  | verum {n : ℕ} : IsSetQuantifierFree (⊤ : Semiformula ℒₛₑₜ ξ n)
  | falsum {n : ℕ} : IsSetQuantifierFree (⊥ : Semiformula ℒₛₑₜ ξ n)
  | rel {k n : ℕ} (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n) :
      IsSetQuantifierFree (.rel r v)
  | nrel {k n : ℕ} (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ n) :
      IsSetQuantifierFree (.nrel r v)
  | and {n : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ n} :
      IsSetQuantifierFree φ → IsSetQuantifierFree ψ → IsSetQuantifierFree (φ ⋏ ψ)
  | or {n : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ n} :
      IsSetQuantifierFree φ → IsSetQuantifierFree ψ → IsSetQuantifierFree (φ ⋎ ψ)

theorem IsSetQuantifierFree.neg {ξ : Type*} {n : ℕ} {φ : Semiformula ℒₛₑₜ ξ n}
    (h : IsSetQuantifierFree φ) : IsSetQuantifierFree (∼φ) := by
  induction h with
  | verum => exact .falsum
  | falsum => exact .verum
  | rel r v => exact .nrel r v
  | nrel r v => exact .rel r v
  | and _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .and ih₁ ih₂

theorem IsSetQuantifierFree.imp {ξ : Type*} {n : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsSetQuantifierFree φ) (hψ : IsSetQuantifierFree ψ) :
    IsSetQuantifierFree (φ 🡒 ψ) := .or hφ.neg hψ

theorem IsSetQuantifierFree.iff {ξ : Type*} {n : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsSetQuantifierFree φ) (hψ : IsSetQuantifierFree ψ) :
    IsSetQuantifierFree (φ 🡘 ψ) := .and (hφ.imp hψ) (hψ.imp hφ)

/-- The quantifier-free fragment embeds in the existing external
membership-bounded fragment. -/
theorem IsSetQuantifierFree.membershipBounded {ξ : Type*} {n : ℕ} {φ : Semiformula ℒₛₑₜ ξ n}
    (h : IsSetQuantifierFree φ) : IsMembershipBounded φ := by
  induction h with
  | verum => exact .verum
  | falsum => exact .falsum
  | rel r v => exact .rel r v
  | nrel r v => exact .nrel r v
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂

private theorem setTerm_exists_bvar {n : ℕ} (t : Semiterm ℒₛₑₜ Empty n) :
    ∃ i : Fin n, t = Semiterm.bvar i := by
  cases t with
  | bvar i => exact ⟨i, rfl⟩
  | fvar x => exact x.elim
  | func f _ => exact f.elim

private theorem setTerm_pair_bvars {n : ℕ} (v : Fin 2 → Semiterm ℒₛₑₜ Empty n) :
    ∃ i j : Fin n, v = ![Semiterm.bvar i, Semiterm.bvar j] := by
  obtain ⟨i, hi⟩ := setTerm_exists_bvar (v 0)
  obtain ⟨j, hj⟩ := setTerm_exists_bvar (v 1)
  refine ⟨i, j, ?_⟩
  funext k
  refine Fin.cases ?_ (fun l ↦ Fin.cases ?_ (fun m ↦ Fin.elim0 m) l) k
  · exact hi
  · exact hj

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem native_index_mem {n : ℕ} (i : Fin n) : ((i : ℕ) : V) ∈ (n : V) :=
  (mem_natCast_iff_exists_fin n _).mpr ⟨i, rfl⟩

/-- A proof compiler for one fixed external quantifier-free formula.
The presentation graph, its HF entries, the term assignment and resulting
native derivations can all be internally nonstandard. No native syntax
is decoded into external syntax, and no semantic completeness is invoked. -/
theorem internalSetZFNamedConsequences_hf_quantifierFree {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsSetQuantifierFree φ) (c : V)
    (hEval : V ⊧/(fun i : Fin n ↦ internalSetHFDecode (c ‘ ((i : ℕ) : V))) φ) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
      (internalSetHFNameAssignment (n : V) c)
      (SetSyntaxQuotation.quoteSetSemisentence φ) := by
  induction hφ with
  | verum =>
    exact InternalSetNamedConsequences.verum _ _ _
  | falsum =>
    exact False.elim hEval
  | rel r v =>
    cases r with
    | eq =>
      obtain ⟨i, j, rfl⟩ := setTerm_pair_bvars v
      have hi := native_index_mem (V := V) i
      have hj := native_index_mem (V := V) j
      change internalSetHFDecode (c ‘ ((i : ℕ) : V)) =
        internalSetHFDecode (c ‘ ((j : ℕ) : V)) at hEval
      have hAtom := internalSetZFNameRel_hfName_eq hEval
      rw [← internalSetHFNameAssignment_value (c := c) hi,
        ← internalSetHFNameAssignment_value (c := c) hj] at hAtom
      exact InternalSetNamedConsequences.rel hi hj hAtom
    | mem =>
      obtain ⟨i, j, rfl⟩ := setTerm_pair_bvars v
      have hi := native_index_mem (V := V) i
      have hj := native_index_mem (V := V) j
      change internalSetHFDecode (c ‘ ((i : ℕ) : V)) ∈
        internalSetHFDecode (c ‘ ((j : ℕ) : V)) at hEval
      have hAtom := internalSetZFNameRel_hfName_mem hEval
      rw [← internalSetHFNameAssignment_value (c := c) hi,
        ← internalSetHFNameAssignment_value (c := c) hj] at hAtom
      exact InternalSetNamedConsequences.rel hi hj hAtom
  | nrel r v =>
    cases r with
    | eq =>
      obtain ⟨i, j, rfl⟩ := setTerm_pair_bvars v
      have hi := native_index_mem (V := V) i
      have hj := native_index_mem (V := V) j
      change internalSetHFDecode (c ‘ ((i : ℕ) : V)) ≠
        internalSetHFDecode (c ‘ ((j : ℕ) : V)) at hEval
      have hAtom := internalSetZFNameNRel_hfName_ne hEval
      rw [← internalSetHFNameAssignment_value (c := c) hi,
        ← internalSetHFNameAssignment_value (c := c) hj] at hAtom
      exact InternalSetNamedConsequences.nrel hi hj hAtom
    | mem =>
      obtain ⟨i, j, rfl⟩ := setTerm_pair_bvars v
      have hi := native_index_mem (V := V) i
      have hj := native_index_mem (V := V) j
      change internalSetHFDecode (c ‘ ((i : ℕ) : V)) ∉
        internalSetHFDecode (c ‘ ((j : ℕ) : V)) at hEval
      have hAtom := internalSetZFNameNRel_hfName_not_mem hEval
      rw [← internalSetHFNameAssignment_value (c := c) hi,
        ← internalSetHFNameAssignment_value (c := c) hj] at hAtom
      exact InternalSetNamedConsequences.nrel hi hj hAtom
  | and _ _ ihφ ihψ =>
    exact (ihφ hEval.1).and (ihψ hEval.2)
  | or hφ hψ ihφ ihψ =>
    rcases hEval with hEval | hEval
    · exact (ihφ hEval).or_left (isInternalSetFormula_quoteSetSemisentence (∅ : V) _)
    · exact (ihψ hEval).or_right (isInternalSetFormula_quoteSetSemisentence (∅ : V) _)

/-- Falsehood of the fixed external quantifier-free formula compiles to
an actual native proof of its literal negation. -/
theorem internalSetZFNamedConsequences_hf_quantifierFree_neg {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsSetQuantifierFree φ) (c : V)
    (hEval : ¬ V ⊧/(fun i : Fin n ↦ internalSetHFDecode (c ‘ ((i : ℕ) : V))) φ) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
      (internalSetHFNameAssignment (n : V) c)
      (internalSetNeg (SetSyntaxQuotation.quoteSetSemisentence φ)) := by
  change InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
    (internalSetHFNameAssignment (n : V) c)
    (internalSetNeg (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode Empty.elim φ))
  rw [internalSetNeg_quoteFormula]
  apply internalSetZFNamedConsequences_hf_quantifierFree hφ.neg c
  simpa using hEval

private theorem unary_instances {φ : Semisentence ℒₛₑₜ 1}
    (hφ : IsSetQuantifierFree φ) (c : V)
    (hEval : V ⊧/![internalSetHFDecode c] φ) :
    ∀ t, IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable (internalSetZFAxioms : V)
        (insert (internalSetNeg (internalSetSyntacticSubst t (internalSetHFName c)))
          ({internalSetSyntacticSubst t (SetSyntaxQuotation.quoteSetSemisentence φ)} : V)) := by
  let C : V := quoteInternalAssignment ({c} : V) ![c]
  have hC : C ‘ (0 : V) = c := by
    simpa only [C, Fin.val_zero, SetSyntaxQuotation.natCode, cast_zero_def,
      Matrix.cons_val_zero] using
      quoteInternalAssignment_value ![c] (by simp : ∀ i : Fin 1, (![c] i) ∈ ({c} : V)) (0 : Fin 1)
  have he : (fun i : Fin 1 ↦ internalSetHFDecode (C ‘ ((i : ℕ) : V))) =
      ![internalSetHFDecode c] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp only [Fin.val_zero, cast_zero_def, hC, Matrix.cons_val_zero]
  have hNamed := internalSetZFNamedConsequences_hf_quantifierFree hφ C
    (by simpa only [he] using hEval)
  intro t ht
  let b : V := quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) ![t]
  let A : V := internalSetSyntacticSubst t (internalSetHFName c)
  let P : V := internalSetSyntacticSubst t (SetSyntaxQuotation.quoteSetSemisentence φ)
  let Γ : V := {internalSetNeg A}
  have hA : IsInternalSetOpenFormula A :=
    ((internalSetHFName_formula c).mono_free (empty_subset _)).syntacticSubst ht
  have hP : IsInternalSetOpenFormula P :=
    ((isInternalSetFormula_quoteSetSemisentence (∅ :
      V) φ).mono_free (empty_subset _)).syntacticSubst ht
  have hΓ : IsInternalSetSequent Γ := isInternalSetSequent_singleton_iff.mpr hA.neg
  have hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (1 : V) :=
    (quoteInternalAssignment_valid ![t] (by simp [mem_internalSetTerms, ht])).2
  have hB : b ‘ (0 : V) = t := by
    simpa only [b, Fin.val_zero, SetSyntaxQuotation.natCode, cast_zero_def,
      Matrix.cons_val_zero] using
      quoteInternalAssignment_value ![t] (by simp [mem_internalSetTerms, ht]) (0 : Fin 1)
  have hNames : ∀ i ∈ (1 : V), internalSetNeg
      (internalSetSyntacticSubst (b ‘ i) ((internalSetHFNameAssignment (1 : V) C) ‘ i)) ∈ Γ := by
    intro i hi
    have hi0 : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
    subst i
    rw [hB, internalSetHFNameAssignment_value hi, hC]
    simp [Γ, A]
  have hProof := hNamed b Γ hb hΓ hNames
  rw [← internalSetSyntacticSubst_eq_quoteAssignment ht] at hProof
  exact hProof.weaken ((isInternalSetSequent_singleton_iff.mpr hP).insert hA.neg)
    (by intro q hq; simpa only [Γ, P, mem_insert, mem_singleton_iff, or_comm] using hq)

/-- Truth of a fixed quantifier-free unary predicate at any decoded HF
presentation gives an actual native proof of its named application. -/
theorem internalSetZFProvable_hfNamedApply_quantifierFree
    {φ : Semisentence ℒₛₑₜ 1} (hφ : IsSetQuantifierFree φ) (c : V)
    (hEval : V ⊧/![internalSetHFDecode c] φ) :
    InternalSetZFProvable (internalSetHFNamedApply φ c) := by
  exact internalSetTaitProvable_apply_of_exists_instances
    (internalSetZFProvable_hfName_exists c) (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ)
    (unary_instances hφ c hEval)
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))

/-- Falsehood yields an actual native refutation of named application.
This uses signed instances, not a semantic-to-proof reflection principle
or a hypothesis asserting that the native syntax is externally standard. -/
theorem internalSetZFProvable_hfNamedApply_quantifierFree_neg
    {φ : Semisentence ℒₛₑₜ 1} (hφ : IsSetQuantifierFree φ) (c : V)
    (hEval : ¬ V ⊧/![internalSetHFDecode c] φ) :
    InternalSetZFProvable (internalSetNeg (internalSetHFNamedApply φ c)) := by
  apply internalSetTaitProvable_not_apply_of_instances (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ)
  · intro t ht
    have hNeg := unary_instances hφ.neg c (by simpa using hEval) t ht
    change InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetNeg (internalSetSyntacticSubst t (internalSetHFName c)))
        (Singleton.singleton (internalSetSyntacticSubst t
          (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
            SetSyntaxQuotation.setRelCode Empty.elim (∼φ))))) at hNeg
    rw [← internalSetNeg_quoteFormula] at hNeg
    have hSubNeg := internalSetSyntacticSubst_neg t
      (p := SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (Empty.elim : Empty → V) φ)
      (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ)
    rw [hSubNeg] at hNeg
    exact hNeg
  · exact quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRawAssignmentPrepend -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Restrict total raw graph reads to the specified native domain. The
source need not be a function, and no source value is filtered by a
term grammar, HF bound, or externally standard presentation. -/
noncomputable def internalSetRawAssignmentRestriction (n c : V) : V :=
  classFunctionRestriction (fun i ↦ c ‘ i) (by zdef) n

instance internalSetRawAssignmentRestriction.definable :
    ℒₛₑₜ-function₂[V] internalSetRawAssignmentRestriction := by
  have hd : ℒₛₑₜ-relation₃[V] (fun r n c ↦ ∀ p,
      p ∈ r ↔ ∃ i ∈ n, p = ⟨i, c ‘ i⟩ₖ) := by zdef
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff, internalSetRawAssignmentRestriction, mem_classFunctionRestriction]
  rfl

theorem mem_internalSetRawAssignmentRestriction {n c p : V} :
    p ∈ internalSetRawAssignmentRestriction n c ↔ ∃ i ∈ n, p = ⟨i, c ‘ i⟩ₖ :=
  mem_classFunctionRestriction

instance internalSetRawAssignmentRestriction.isFunction (n c : V) :
    IsFunction (internalSetRawAssignmentRestriction n c) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem internalSetRawAssignmentRestriction_domain (n c : V) :
    domain (internalSetRawAssignmentRestriction n c) = n :=
  domain_classFunctionRestriction _ _ _

theorem internalSetRawAssignmentRestriction_value {n c i : V} (hi : i ∈ n) :
    (internalSetRawAssignmentRestriction n c) ‘ i = c ‘ i :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩)

theorem internalSetRawAssignmentRestriction_mem_function (n c : V) :
    internalSetRawAssignmentRestriction n c ∈
      range (internalSetRawAssignmentRestriction n c) ^ n := by
  simpa only [internalSetRawAssignmentRestriction_domain] using
    IsFunction.mem_function (internalSetRawAssignmentRestriction n c)

/-- Prepend a raw value using a carrier which contains every old raw
read. In contrast to a typed term tuple constructor, arbitrary values
cannot disappear through the carrier restriction of assignmentPrepend. -/
noncomputable def internalSetRawAssignmentPrepend (n d c : V) : V :=
  let r := internalSetRawAssignmentRestriction n c
  assignmentPrepend (insert d (range r)) n d r

instance internalSetRawAssignmentPrepend.definable :
    ℒₛₑₜ-function₃[V] internalSetRawAssignmentPrepend := by
  change ℒₛₑₜ-function₃[V] (fun n d c ↦
    assignmentPrepend (insert d (range (internalSetRawAssignmentRestriction n c))) n d
      (internalSetRawAssignmentRestriction n c))
  have hR : ℒₛₑₜ-function₃[V] (fun n _d c ↦ internalSetRawAssignmentRestriction n c) :=
    Language.DefinableFunction₂.comp (F := internalSetRawAssignmentRestriction)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 2)
  exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
    (Language.DefinableFunction₂.comp (F := insert)
      (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction₁.comp (F := range) hR))
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1) hR

private theorem raw_prepend_old_valid {n d c : V} (hn : n ∈ (ω : V)) :
    IsInternalAssignment (insert d (range (internalSetRawAssignmentRestriction n c))) n
      (internalSetRawAssignmentRestriction n c) := by
  refine ⟨hn, mem_function_of_mem_function_of_subset
    (internalSetRawAssignmentRestriction_mem_function n c) ?_⟩
  intro x hx
  exact mem_insert.mpr (Or.inr hx)

theorem internalSetRawAssignmentPrepend_valid {n d c : V} (hn : n ∈ (ω : V)) :
    IsInternalAssignment (insert d (range (internalSetRawAssignmentRestriction n c))) (succ n)
      (internalSetRawAssignmentPrepend n d c) :=
  (raw_prepend_old_valid hn).prepend (by simp)

theorem internalSetRawAssignmentPrepend_mem_function {n d c : V} (hn : n ∈ (ω : V)) :
    internalSetRawAssignmentPrepend n d c ∈
      (insert d (range (internalSetRawAssignmentRestriction n c))) ^ (succ n) :=
  (internalSetRawAssignmentPrepend_valid hn).2

theorem internalSetRawAssignmentPrepend_isFunction {n d c : V} (hn : n ∈ (ω : V)) :
    IsFunction (internalSetRawAssignmentPrepend n d c) :=
  (internalSetRawAssignmentPrepend_valid hn).isFunction

theorem internalSetRawAssignmentPrepend_domain {n d c : V} (hn : n ∈ (ω : V)) :
    domain (internalSetRawAssignmentPrepend n d c) = succ n :=
  (internalSetRawAssignmentPrepend_valid hn).domain_eq

theorem internalSetRawAssignmentPrepend_zero {n d c : V} (hn : n ∈ (ω : V)) :
    (internalSetRawAssignmentPrepend n d c) ‘ (0 : V) = d :=
  assignmentPrepend_zero (raw_prepend_old_valid hn) (by simp)

theorem internalSetRawAssignmentPrepend_succ {n d c i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    (internalSetRawAssignmentPrepend n d c) ‘ (succ i) = c ‘ i := by
  change (assignmentPrepend (insert d (range (internalSetRawAssignmentRestriction n c))) n d
    (internalSetRawAssignmentRestriction n c)) ‘ (succ i) = _
  rw [assignmentPrepend_succ (raw_prepend_old_valid hn) (by simp) hi,
    internalSetRawAssignmentRestriction_value hi]

private theorem raw_zero_mem_succ {n : V} (hn : n ∈ (ω : V)) : (0 : V) ∈ succ n := by
  have := IsOrdinal.nat hn
  have hZero : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using hZero

private theorem raw_succ_mem_succ {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    succ i ∈ succ n := by
  have hOrdN := IsOrdinal.nat hn
  have hOrdI := hOrdN.of_mem hi
  have hSub : succ i ⊆ n := fun x hx ↦
    (mem_succ_iff.mp hx).elim (fun h ↦ h ▸ hi) (fun h ↦ hOrdN.transitive _ hi _ h)
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp hSub)

/-- Name assignments read the new presentation at zero. -/
theorem internalSetHFNameAssignment_rawPrepend_zero {n d c : V} (hn : n ∈ (ω : V)) :
    (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) ‘ (0 : V) =
      internalSetHFName d := by
  rw [internalSetHFNameAssignment_value (raw_zero_mem_succ hn),
    internalSetRawAssignmentPrepend_zero hn]

/-- Old raw presentations keep their names at successor positions. -/
theorem internalSetHFNameAssignment_rawPrepend_succ {n d c i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) ‘ (succ i) =
      internalSetHFName (c ‘ i) := by
  rw [internalSetHFNameAssignment_value (raw_succ_mem_succ hn hi),
    internalSetRawAssignmentPrepend_succ hn hi]

theorem internalSetHFDecodeAssignment_rawPrepend_zero {n d c : V} (hn : n ∈ (ω : V)) :
    (internalSetHFDecodeAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) ‘ (0 : V) =
      internalSetHFDecode d := by
  rw [internalSetHFDecodeAssignment_value (raw_zero_mem_succ hn),
    internalSetRawAssignmentPrepend_zero hn]

theorem internalSetHFDecodeAssignment_rawPrepend_succ {n d c i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    (internalSetHFDecodeAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) ‘ (succ i) =
      internalSetHFDecode (c ‘ i) := by
  rw [internalSetHFDecodeAssignment_value (raw_succ_mem_succ hn hi),
    internalSetRawAssignmentPrepend_succ hn hi]
end
end FFL.FirstOrder.SetTheory
