module

public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.NameProofs
public import Foundation.FirstOrder.SetTheory.Provability.NamedInsert
public import Foundation.FirstOrder.SetTheory.Provability.ZFProvability

/-!
# Internal Proofs for Named Function Application

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetNamedApplicationFromInstances -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem succ_zero_eq_one : succ (0 : V) = (1 : V) := by
  simp [one_def, zero_def, succ]

private theorem fresh_term :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩

/-- An actual name witness and actual signed instance proofs suffice
for named application. The body need not be universally true, and no
semantic denotation or uniqueness premise is used. The original side
context is shifted in its entirety when the name witness is opened. -/
theorem InternalSetTaitProvable.apply_of_exists_instances {T Γ a p : V}
    (hA : InternalSetTaitProvable T (insert (internalSetExs a) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hAP : ∀ t, IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T
        (insert (internalSetNeg (internalSetSyntacticSubst t a))
          ({internalSetSyntacticSubst t p} : V)))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply a p) Γ) := by
  let G : V := internalSetApply a p
  let t : V := internalSetFvar (0 : V)
  let Θ : V := insert G Γ
  let Δ : V := insert (internalSetNeg (internalSetSyntacticSubst t a))
    (internalSetShiftSequent Θ)
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hG : IsInternalSetSentence G := internalSetApply_sentence ha hp
  have hΘ : IsInternalSetSequent Θ := hΓ.insert (hG.mono_free (empty_subset _))
  have hAt := (ha.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  have hPt := (hp.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  have hΔ : IsInternalSetSequent Δ := hΘ.shift.insert hAt.neg
  have hApos : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Δ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst t a)
      (hΔ.insert hAt) (by simp) (by simp [Δ])
  have hPpos : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Δ) :=
    (hAP t fresh_term).weaken (hΔ.insert hPt) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp [Δ]
      · simp [mem_singleton_iff.mp hq])
  have hGΔ : G ∈ Δ := by
    simp [Δ, Θ, internalSetShiftSequent_insert, internalSetSyntacticShift_eq_self_of_sentence hG]
  have hCase : InternalSetTaitProvable T Δ :=
    (InternalSetTaitProvable.apply_intro ha hp fresh_term hApos hPpos
      hRefl hSymm hRel).weaken hΔ (by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact hGΔ
        · exact hq)
  have hExists := hA.weaken
    (hΘ.insert (isInternalSetFormula_exs_iff.mpr
      ⟨zero_mem_ω, by simpa only [succ_zero_eq_one]
        using ha.mono_free (empty_subset (ω : V))⟩))
    (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · simp [Θ, hq])
  apply hExists.exs_elim (ha.mono_free (empty_subset _)) hΘ
  rw [internalSetSyntacticFree_eq_subst_of_closed ha]
  exact hCase

/-- The singleton specialization is the terminal witness-introduction
step for fixed external formula proof compilation at a named value. -/
theorem internalSetTaitProvable_apply_of_exists_instances {T a p : V}
    (hA : InternalSetTaitProvable T ({internalSetExs a} : V))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hAP : ∀ t, IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T
        (insert (internalSetNeg (internalSetSyntacticSubst t a))
          ({internalSetSyntacticSubst t p} : V)))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetApply a p} : V) := by
  have hA' : InternalSetTaitProvable T (insert (internalSetExs a) (∅ : V)) := by
    simpa only [insert_empty_eq] using hA
  simpa only [insert_empty_eq] using hA'.apply_of_exists_instances ha hp hAP hRefl hSymm hRel

/-- Uniform signed refutations of the predicate at every name instance
refute application itself. There is no name-existence or name-uniqueness
hypothesis: the two negative instance guards already exclude a common
application witness. -/
theorem internalSetTaitProvable_not_apply_of_instances {T a p : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hAP : ∀ t, IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T
        (insert (internalSetNeg (internalSetSyntacticSubst t a))
          ({internalSetNeg (internalSetSyntacticSubst t p)} : V)))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T ({internalSetNeg (internalSetApply a p)} : V) := by
  let G : V := internalSetApply a p
  let Γ : V := {internalSetNeg G}
  have hG : IsInternalSetSentence G := internalSetApply_sentence ha hp
  have hΓ : IsInternalSetSequent Γ :=
    isInternalSetSequent_singleton_iff.mpr ((hG.mono_free (empty_subset _)).neg)
  have hId : InternalSetTaitProvable T (insert G Γ) :=
    internalSetTaitProvable_closed (p := G)
      (hΓ.insert (hG.mono_free (empty_subset _))) (by simp) (by simp [Γ])
  apply hId.apply_elim ha hp hRefl
  have hAt := (ha.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  have hPt := (hp.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  exact (hAP _ fresh_term).weaken ((hΓ.shift.insert hPt.neg).insert hAt.neg) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [mem_singleton_iff.mp hq])
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNamedApplicationTransport -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A directed native name implication at the same arbitrary native
witness. This is a family of actual signed derivations, not a claim
about semantic denotations, existence, or uniqueness of either name. -/
def InternalSetNameImp (T a b : V) : Prop :=
  ∀ t, IsInternalSetTerm (ω : V) (0 : V) t →
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst t a))
        ({internalSetSyntacticSubst t b} : V))

instance InternalSetNameImp.definable : ℒₛₑₜ-relation₃[V] InternalSetNameImp := by
  unfold InternalSetNameImp
  zdef

theorem InternalSetNameImp.mono {T U a b : V}
    (h : InternalSetNameImp T a b) (hTU : T ⊆ U) : InternalSetNameImp U a b := by
  intro t ht
  exact (h t ht).mono hTU

theorem InternalSetNameImp.refl {T a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a) : InternalSetNameImp T a a := by
  intro t ht
  have hA := (ha.mono_free (empty_subset (ω : V))).syntacticSubst ht
  exact internalSetTaitProvable_closed (p := internalSetSyntacticSubst t a)
    ((isInternalSetSequent_singleton_iff.mpr hA).insert hA.neg) (by simp) (by simp)

/-- Composition is an actual native cut at the middle name instance. -/
theorem InternalSetNameImp.trans {T a b c : V}
    (hAB : InternalSetNameImp T a b) (hBC : InternalSetNameImp T b c) :
    InternalSetNameImp T a c := by
  intro t ht
  have hABt := hAB t ht
  have hBCt := hBC t ht
  let Γ : V := insert (internalSetNeg (internalSetSyntacticSubst t a))
    ({internalSetSyntacticSubst t c} : V)
  have hAneg := hABt.sequent.2 (internalSetNeg (internalSetSyntacticSubst t a)) (by simp)
  have hB := hABt.sequent.2 (internalSetSyntacticSubst t b) (by simp)
  have hBneg := hBCt.sequent.2 (internalSetNeg (internalSetSyntacticSubst t b)) (by simp)
  have hC := hBCt.sequent.2 (internalSetSyntacticSubst t c) (by simp)
  have hΓ : IsInternalSetSequent Γ := (isInternalSetSequent_singleton_iff.mpr hC).insert hAneg
  have hPos := hABt.weaken (hΓ.insert hB) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp [Γ]
    · simp [mem_singleton_iff.mp hq])
  have hNeg := hBCt.weaken (hΓ.insert hBneg) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [Γ, mem_singleton_iff.mp hq])
  exact hPos.cut hNeg hΓ hB

theorem InternalSetNameImp.context {T a b t Γ : V}
    (h : InternalSetNameImp T a b)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst t a))
        (insert (internalSetSyntacticSubst t b) Γ)) := by
  have hSigned := h t ht
  have hAneg := hSigned.sequent.2 (internalSetNeg (internalSetSyntacticSubst t a)) (by simp)
  have hB := hSigned.sequent.2 (internalSetSyntacticSubst t b) (by simp)
  exact hSigned.weaken ((hΓ.insert hB).insert hAneg) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [mem_singleton_iff.mp hq])

/-- Discharge the single signed guard with an actual name instance. -/
theorem InternalSetNameImp.of_instance {T a b t Γ : V}
    (h : InternalSetNameImp T a b)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hAf := hA.sequent.2 (internalSetSyntacticSubst t a) (by simp)
  have hBf := (h t ht).sequent.2 (internalSetSyntacticSubst t b) (by simp)
  have hA' := hA.weaken ((hΓ.insert hBf).insert hAf) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [hq])
  exact hA'.cut (h.context ht hΓ) (hΓ.insert hBf) hAf

theorem InternalSetNameImp.of_context_rule {T a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hRule : ∀ t Γ, IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ)) :
    InternalSetNameImp T a b := by
  intro t ht
  let Γ : V := insert (internalSetNeg (internalSetSyntacticSubst t a))
    ({internalSetSyntacticSubst t b} : V)
  have hA := (ha.mono_free (empty_subset _)).syntacticSubst ht
  have hB := (hb.mono_free (empty_subset _)).syntacticSubst ht
  have hΓ : IsInternalSetSequent Γ := (isInternalSetSequent_singleton_iff.mpr hB).insert hA.neg
  have hApos : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst t a)
      (hΓ.insert hA) (by simp) (by simp [Γ])
  exact (hRule t Γ ht hApos).weaken hΓ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · exact hq)

/-- Open an actual singleton name-existence proof in an arbitrary open
native context. Its entirety is shifted, with no closed-context shortcut. -/
theorem InternalSetTaitProvable.exists_name_elim_context {T a Γ : V}
    (hExists : InternalSetTaitProvable T ({internalSetExs a} : V))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hΓ : IsInternalSetSequent Γ)
    (hCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) a))
        (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T Γ := by
  have hInput := hExists.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hExists.sequent)) (by simp)
  apply hInput.exs_elim (ha.mono_free (empty_subset _)) hΓ
  rw [internalSetSyntacticFree_eq_subst_of_closed ha]
  exact hCase

/-- A cross-name equality diagram and an actual target-name witness
give a directed same-witness name implication. Equality transports the
fresh target-name instance back to the shifted original witness. -/
theorem InternalSetNameImp.of_eq {T a b : V}
    (hEq : InternalSetNameRel T (0 : V) a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hExists : InternalSetTaitProvable T ({internalSetExs b} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetNameImp T a b := by
  apply InternalSetNameImp.of_context_rule ha hb
  intro t Γ ht hA
  let R : V := internalSetSyntacticSubst t b
  let Θ : V := insert R Γ
  let B : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) b
  let Δ : V := insert (internalSetNeg B) (internalSetShiftSequent Θ)
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hR : IsInternalSetOpenFormula R := (hb.mono_free (empty_subset _)).syntacticSubst ht
  have hΘ : IsInternalSetSequent Θ := hΓ.insert hR
  apply InternalSetTaitProvable.exists_name_elim_context hExists hb hΘ
  change InternalSetTaitProvable T Δ
  have hB : IsInternalSetOpenFormula B := (hb.mono_free (empty_subset _)).syntacticSubst fresh_term
  have hΔ : IsInternalSetSequent Δ := hΘ.shift.insert hB.neg
  have hBpos : InternalSetTaitProvable T (insert B Δ) :=
    internalSetTaitProvable_closed (p := B) (hΔ.insert hB) (by simp) (by simp [Δ])
  have hOldIncl : internalSetShiftSequent Γ ⊆ Δ := by
    have hΓΘ : Γ ⊆ Θ := by intro q hq; simp [Θ, hq]
    intro q hq
    exact mem_insert.mpr (.inr (internalSetShiftSequent_mono hΓΘ q hq))
  have hAshift := hA.shift
  rw [internalSetShiftSequent_insert, internalSetSyntacticShift_subst_of_closed ha ht] at hAshift
  have hAf := (ha.mono_free (empty_subset _)).syntacticSubst ht.termFreeShift
  have hApos := hAshift.weaken (hΔ.insert hAf) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · exact mem_insert.mpr (.inr (hOldIncl q hq)))
  have hEqPos := hEq.of_instances ht.termFreeShift fresh_term hApos hBpos
  have hEqRev := hEqPos.eq_symm_context hSymm
  have hSubst := internalSetTaitProvable_eq_substitution_imp hRefl hSymm hRel
    (hb.mono_free (empty_subset _)) fresh_term ht.termFreeShift
  have hSubstΔ := hSubst.weaken
    (hΔ.insert (isInternalSetSequent_singleton_iff.mp hSubst.sequent))
    (fun _ hq ↦ mem_insert.mpr (.inl (mem_singleton_iff.mp hq)))
  have hOut := (hSubstΔ.modusPonens_context hEqRev).modusPonens_context hBpos
  have hPresent : internalSetSyntacticSubst (internalSetTermFreeShift t) b ∈ Δ := by
    have hh : internalSetSyntacticShift R ∈ internalSetShiftSequent Θ :=
      mem_internalSetShiftSequent.mpr ⟨R, by simp [Θ], rfl⟩
    rw [internalSetSyntacticShift_subst_of_closed hb ht] at hh
    exact mem_insert.mpr (.inr hh)
  exact hOut.weaken hΔ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hPresent
    · exact hq)

/-- Same-witness application transport uses genuine witness elimination,
the directed name proof at fresh zero, and genuine application introduction.
The entire old context is shifted; the target application is closed. -/
theorem InternalSetNameImp.apply_context {T a b p Γ : V}
    (h : InternalSetNameImp T a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hApply : InternalSetTaitProvable T (insert (internalSetApply a p) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply b p) Γ) := by
  let G : V := internalSetApply b p
  let Θ : V := insert G Γ
  let A : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) a
  let P : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) p
  let Δ : V := insert (internalSetNeg A)
    (insert (internalSetNeg P) (internalSetShiftSequent Θ))
  have hΓ : IsInternalSetSequent Γ := hApply.sequent.subset (by intro q hq; simp [hq])
  have hG : IsInternalSetSentence G := internalSetApply_sentence hb hp
  have hΘ : IsInternalSetSequent Θ := hΓ.insert (hG.mono_free (empty_subset _))
  have hAf : IsInternalSetOpenFormula A := (ha.mono_free (empty_subset _)).syntacticSubst fresh_term
  have hPf : IsInternalSetOpenFormula P := (hp.mono_free (empty_subset _)).syntacticSubst fresh_term
  have hΔ : IsInternalSetSequent Δ := (hΘ.shift.insert hPf.neg).insert hAf.neg
  have hApos : InternalSetTaitProvable T (insert A Δ) :=
    internalSetTaitProvable_closed (p := A) (hΔ.insert hAf) (by simp) (by simp [Δ])
  have hPpos : InternalSetTaitProvable T (insert P Δ) :=
    internalSetTaitProvable_closed (p := P) (hΔ.insert hPf) (by simp) (by simp [Δ])
  have hBpos := h.of_instance fresh_term hApos
  have hOut := InternalSetTaitProvable.apply_intro hb hp fresh_term hBpos hPpos hRefl hSymm hRel
  have hGΔ : G ∈ Δ := by
    simp [Δ, Θ, internalSetShiftSequent_insert, internalSetSyntacticShift_eq_self_of_sentence hG]
  have hCase : InternalSetTaitProvable T Δ := hOut.weaken hΔ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hGΔ
    · exact hq)
  have hInput := hApply.weaken
    (hΘ.insert ((internalSetApply_sentence ha hp).mono_free (empty_subset _))) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · simp [Θ, hq])
  exact hInput.apply_elim ha hp hRefl hCase

/-- The signed implication between applications is itself an actual
native derivation. No application-existence premise is added. -/
theorem InternalSetNameImp.apply {T a b p : V}
    (h : InternalSetNameImp T a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetApply a p)) ({internalSetApply b p} : V)) := by
  have hA := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hΓ : IsInternalSetSequent ({internalSetNeg (internalSetApply a p)} : V) :=
    isInternalSetSequent_singleton_iff.mpr hA.neg
  have hId : InternalSetTaitProvable T
      (insert (internalSetApply a p) ({internalSetNeg (internalSetApply a p)} : V)) :=
    internalSetTaitProvable_closed (p := internalSetApply a p) (hΓ.insert hA) (by simp) (by simp)
  have hOut := h.apply_context ha hb hp hId hRefl hSymm hRel
  have hSwap : insert (internalSetApply b p) ({internalSetNeg (internalSetApply a p)} : V) =
      insert (internalSetNeg (internalSetApply a p)) ({internalSetApply b p} : V) := by
    ext q
    simp [or_comm]
  exact hSwap ▸ hOut

/-- Refutations transfer contravariantly by an actual native cut against
the signed application implication. Existence and uniqueness are unused. -/
theorem InternalSetNameImp.not_apply_context {T a b p Γ : V}
    (h : InternalSetNameImp T a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hNotB : InternalSetTaitProvable T (insert (internalSetNeg (internalSetApply b p)) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetApply a p)) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hNotB.sequent.subset (by intro q hq; simp [hq])
  have hA := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hB := (internalSetApply_sentence hb hp).mono_free (empty_subset (ω : V))
  let Δ : V := insert (internalSetNeg (internalSetApply a p)) Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hA.neg
  have hPos := (h.apply ha hb hp hRefl hSymm hRel).weaken (hΔ.insert hB) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp [Δ]
    · simp [mem_singleton_iff.mp hq])
  have hNeg := hNotB.weaken (hΔ.insert hB.neg) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [Δ, hq])
  exact hPos.cut hNeg hΔ hB

/-- Two directed same-witness bridges give a literal native conjunction
of the two application implications, without semantic extensionality. -/
theorem InternalSetNameImp.apply_equivalence {T a b p : V}
    (hAB : InternalSetNameImp T a b) (hBA : InternalSetNameImp T b a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (Singleton.singleton (internalSetAnd
      (internalSetImp (internalSetApply a p) (internalSetApply b p))
      (internalSetImp (internalSetApply b p) (internalSetApply a p)))) :=
  ((hAB.apply ha hb hp hRefl hSymm hRel).imp_intro
    ((internalSetApply_sentence ha hp).mono_free (empty_subset _))).and_intro
    ((hBA.apply hb ha hp hRefl hSymm hRel).imp_intro
      ((internalSetApply_sentence hb hp).mono_free (empty_subset _)))

/-- Transfer a concrete HF-named application through a supplied actual
same-witness bridge to the code-name used by NamedApply. -/
theorem internalSetTaitProvable_namedApply_of_hfNamedApply {T c q Γ : V}
    (ψ : Semisentence ℒₛₑₜ 1)
    (hBridge : InternalSetNameImp T (internalSetHFName c) (internalSetCodeName q))
    (hApply : InternalSetTaitProvable T (insert (internalSetHFNamedApply ψ c) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNamedApply ψ q) Γ) :=
  hBridge.apply_context (internalSetHFName_formula c) (internalSetCodeName_formula q)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ) hApply hRefl hSymm hRel

theorem internalSetTaitProvable_hfNamedApply_of_namedApply {T c q Γ : V}
    (ψ : Semisentence ℒₛₑₜ 1)
    (hBridge : InternalSetNameImp T (internalSetCodeName q) (internalSetHFName c))
    (hApply : InternalSetTaitProvable T (insert (internalSetNamedApply ψ q) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetHFNamedApply ψ c) Γ) :=
  hBridge.apply_context (internalSetCodeName_formula q) (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ) hApply hRefl hSymm hRel

/-- Negative transfer uses the opposite directed name bridge. -/
theorem internalSetTaitProvable_not_namedApply_of_not_hfNamedApply {T c q Γ : V}
    (ψ : Semisentence ℒₛₑₜ 1)
    (hBridge : InternalSetNameImp T (internalSetCodeName q) (internalSetHFName c))
    (hNot : InternalSetTaitProvable T (insert (internalSetNeg (internalSetHFNamedApply ψ c)) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetNamedApply ψ q)) Γ) :=
  hBridge.not_apply_context (internalSetCodeName_formula q) (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ) hNot hRefl hSymm hRel

theorem internalSetTaitProvable_not_hfNamedApply_of_not_namedApply {T c q Γ : V}
    (ψ : Semisentence ℒₛₑₜ 1)
    (hBridge : InternalSetNameImp T (internalSetHFName c) (internalSetCodeName q))
    (hNot : InternalSetTaitProvable T (insert (internalSetNeg (internalSetNamedApply ψ q)) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetHFNamedApply ψ c)) Γ) :=
  hBridge.not_apply_context (internalSetHFName_formula c) (internalSetCodeName_formula q)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) ψ) hNot hRefl hSymm hRel
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNamedApplicationUniqueness -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem identity_of_neg_mem {T Γ p : V} (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetOpenFormula p) (hn : internalSetNeg p ∈ Γ) :
    InternalSetTaitProvable T (insert p Γ) :=
  internalSetTaitProvable_closed (p := p) (hΓ.insert hp) (by simp) (by simp [hn])

/-- A unique native name lets an actual named-application proof be read
at any actual instance of that name. The fresh witness, the old witness
term and the entire context are transported by the native eigenvariable
rule. No existence or semantic denotation premise is required. -/
theorem InternalSetNameUnique.apply_instance_context {T Γ a p s : V}
    (hUnique : InternalSetNameUnique T a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hApply : InternalSetTaitProvable T (insert (internalSetApply a p) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst s p) Γ) := by
  let t : V := internalSetFvar (0 : V)
  let Δ : V := insert (internalSetSyntacticSubst s p) Γ
  let K : V := insert (internalSetNeg (internalSetSyntacticSubst t a))
    (insert (internalSetNeg (internalSetSyntacticSubst t p))
      (insert (internalSetSyntacticSubst (internalSetTermFreeShift s) p)
        (internalSetShiftSequent Γ)))
  have ha' := ha.mono_free (empty_subset (ω : V))
  have hp' := hp.mono_free (empty_subset (ω : V))
  have ht : IsInternalSetTerm (ω : V) (0 : V) t :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hPold := hp'.syntacticSubst hs
  have hAnew := ha'.syntacticSubst ht
  have hPnew := hp'.syntacticSubst ht
  have hAshiftForm := ha'.syntacticSubst hs.termFreeShift
  have hPshiftForm := hp'.syntacticSubst hs.termFreeShift
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hPold
  have hK : IsInternalSetSequent K :=
    ((hΓ.shift.insert hPshiftForm).insert hPnew.neg).insert hAnew.neg
  have hApplyForm := hApply.sequent.2 (internalSetApply a p) (by simp)
  have hApply' : InternalSetTaitProvable T (insert (internalSetApply a p) Δ) :=
    hApply.weaken (hΔ.insert hApplyForm) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hq))))
  have hShiftΔ : internalSetShiftSequent Δ =
      insert (internalSetSyntacticSubst (internalSetTermFreeShift s) p)
        (internalSetShiftSequent Γ) := by
    rw [internalSetShiftSequent_insert, internalSetSyntacticShift_subst_of_closed hp hs]
  apply hApply'.apply_elim ha hp hRefl
  rw [hShiftΔ]
  change InternalSetTaitProvable T K
  have hFreshA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) K) :=
    identity_of_neg_mem hK hAnew (by simp [K])
  have hFreshP : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) K) :=
    identity_of_neg_mem hK hPnew (by simp [K])
  have hOldA := hA.shift
  rw [internalSetShiftSequent_insert, internalSetSyntacticShift_subst_of_closed ha hs] at hOldA
  have hOldA' : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetTermFreeShift s) a) K) :=
    hOldA.weaken (hK.insert hAshiftForm) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr
          (mem_insert.mpr (.inr hq))))))))
  have hTransport := hUnique.subst_apply_context hp' ht hs.termFreeShift
    hFreshA hOldA' hFreshP hRefl hSymm hRel
  apply hTransport.weaken hK
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · simp [K]
  · exact hq

/-- Applications of a unique name to complementary native predicates
are incompatible. This is the negative-negative signed sequent; it does
not assert that either application exists or select a denoted witness. -/
theorem internalSetTaitProvable_apply_neg_incompatible {T a p : V}
    (hUnique : InternalSetNameUnique T a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetApply a (internalSetNeg p)))
        ({internalSetNeg (internalSetApply a p)} : V)) := by
  let t : V := internalSetFvar (0 : V)
  let Γ : V := insert (internalSetNeg (internalSetApply a (internalSetNeg p)))
    ({internalSetNeg (internalSetApply a p)} : V)
  let K : V := insert (internalSetNeg (internalSetSyntacticSubst t a))
    (insert (internalSetNeg (internalSetSyntacticSubst t p)) Γ)
  have ht : IsInternalSetTerm (ω : V) (0 : V) t :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have ha' := ha.mono_free (empty_subset (ω : V))
  have hp' := hp.mono_free (empty_subset (ω : V))
  have hApp := internalSetApply_sentence ha hp
  have hNApp := internalSetApply_sentence ha hp.neg
  have hApp' := hApp.mono_free (empty_subset (ω : V))
  have hNApp' := hNApp.mono_free (empty_subset (ω : V))
  have hΓ : IsInternalSetSequent Γ :=
    (isInternalSetSequent_singleton_iff.mpr hApp'.neg).insert hNApp'.neg
  have hK : IsInternalSetSequent K :=
    (hΓ.insert (hp'.syntacticSubst ht).neg).insert (ha'.syntacticSubst ht).neg
  have hShiftΓ : internalSetShiftSequent Γ = Γ := by
    apply internalSetShiftSequent_eq_self_of_sentences
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hNApp.neg
    · exact (mem_singleton_iff.mp hq) ▸ hApp.neg
  have hApply : InternalSetTaitProvable T (insert (internalSetApply a p) Γ) :=
    identity_of_neg_mem hΓ hApp' (by simp [Γ])
  apply hApply.apply_elim ha hp hRefl
  rw [hShiftΓ]
  change InternalSetTaitProvable T K
  have hFreshA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) K) :=
    identity_of_neg_mem hK (ha'.syntacticSubst ht) (by simp [K])
  have hOther : InternalSetTaitProvable T
      (insert (internalSetApply a (internalSetNeg p)) K) :=
    identity_of_neg_mem hK hNApp' (by simp [K, Γ])
  have hNotP := hUnique.apply_instance_context ha hp.neg ht hFreshA hOther hRefl hSymm hRel
  rw [internalSetSyntacticSubst_neg t hp'] at hNotP
  apply hNotP.weaken hK
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · simp [K]
  · exact hq
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNamedApplicationExistence -/

namespace FFL.FirstOrder.SetTheory
section
/-- One fixed external predicate, used below only through the equality
reflexivity axiom. This is not a bounded truth-to-provability principle. -/
def setReflexiveUnary : Semisentence ℒₛₑₜ 1 := “x. x = x”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Actual native existence of a name and an actual universally quantified
native proof of a predicate yield its named application. The fresh witness
is introduced by proof rules, not by selecting or quoting a denoted set. -/
theorem InternalSetTaitProvable.apply_of_exists_all {T a p : V}
    (hA : InternalSetTaitProvable T ({internalSetExs a} : V))
    (hP : InternalSetTaitProvable T ({internalSetAll p} : V))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetApply a p} : V) := by
  let G : V := internalSetApply a p
  let t : V := internalSetFvar (0 : V)
  let Δ : V := insert (internalSetNeg (internalSetSyntacticSubst t a)) ({G} : V)
  have hG : IsInternalSetSentence G := internalSetApply_sentence ha hp
  have hG' := hG.mono_free (empty_subset (ω : V))
  have ht : IsInternalSetTerm (ω : V) (0 : V) t :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have ha' := ha.mono_free (empty_subset (ω : V))
  have hp' := hp.mono_free (empty_subset (ω : V))
  have hAt := ha'.syntacticSubst ht
  have hPt := hp'.syntacticSubst ht
  have hΔ : IsInternalSetSequent Δ :=
    (isInternalSetSequent_singleton_iff.mpr hG').insert hAt.neg
  have hApos : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Δ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst t a)
      (hΔ.insert hAt) (by simp) (by simp [Δ])
  have hPpos : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Δ) :=
    (hP.all_elim hp' ht).weaken (hΔ.insert hPt) (by simp)
  have hCase : InternalSetTaitProvable T Δ :=
    (InternalSetTaitProvable.apply_intro ha hp ht hApos hPpos hRefl hSymm hRel).weaken
      hΔ (by simp [Δ, G])
  have hA' := hA.weaken ((isInternalSetSequent_singleton_iff.mpr hG').insert
    (isInternalSetSequent_singleton_iff.mp hA.sequent)) (by simp)
  apply hA'.exs_elim ha' (isInternalSetSequent_singleton_iff.mpr hG')
  rw [internalSetSyntacticFree_eq_subst_of_closed ha,
    internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
      (by intro q hq; exact (mem_singleton_iff.mp hq) ▸ hG)]
  exact hCase

/-- A concrete first named-application proof for every raw HF presentation.
The predicate is the fixed reflexivity formula and the proof uses its
actual native equality axiom. Nothing is inferred from semantic evaluation. -/
theorem internalSetZFProvable_hfNamedApply_refl (c : V) :
    InternalSetZFProvable (internalSetHFNamedApply setReflexiveUnary c) := by
  have hRefl := quoteSetSentence_mem_internalSetZFAxioms (V := V)
    (zf_mem_of_eq _ Theory.IsEqAxiom.refl)
  have hAll : InternalSetTaitProvable (internalSetZFAxioms : V)
      ({internalSetAll (SetSyntaxQuotation.quoteSetSemisentence setReflexiveUnary)} : V) :=
    internalSetTaitProvable_axiom
      (isInternalSetSequent_singleton_iff.mpr
        (isInternalSetFormula_quoteSetSemisentence (ω : V) (Theory.Eq.refl ℒₛₑₜ)))
      (by exact mem_singleton_iff.mpr rfl) hRefl
  exact (internalSetZFProvable_hfName_exists c).apply_of_exists_all hAll
    (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) setReflexiveUnary)
    hRefl
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))

/-- Theory monotonicity, not an ambient choice assumption. -/
theorem internalSetZFCProvable_hfNamedApply_refl (c : V) :
    InternalSetZFCProvable (internalSetHFNamedApply setReflexiveUnary c) :=
  (internalSetZFProvable_hfNamedApply_refl c).to_zfc

/-- The inaccessible extension inherits the same actual native proof. -/
theorem internalSetZFIProvable_hfNamedApply_refl (c : V) :
    InternalSetZFIProvable (internalSetHFNamedApply setReflexiveUnary c) :=
  (internalSetZFProvable_hfNamedApply_refl c).to_zfi

/-- No inaccessible cardinal or choice is assumed in the ambient model. -/
theorem internalSetZFCIProvable_hfNamedApply_refl (c : V) :
    InternalSetZFCIProvable (internalSetHFNamedApply setReflexiveUnary c) :=
  (internalSetZFProvable_hfNamedApply_refl c).to_zfi.to_zfci
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNamedApplicationConnectives -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A single systematic existential-elimination construction for closed
consequences. The callback sees actual instances in a context containing
the shifted original context. -/
private theorem apply_to_sentence_context {T Γ a p r : V}
    (h : InternalSetTaitProvable T (insert (internalSetApply a p) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hr : IsInternalSetSentence r)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hBuild : ∀ Δ, IsInternalSetSequent Δ → internalSetShiftSequent Γ ⊆ Δ →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) a) Δ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) p) Δ) →
      InternalSetTaitProvable T (insert r Δ)) :
    InternalSetTaitProvable T (insert r Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro q hq; simp [hq])
  have hr' := hr.mono_free (empty_subset (ω : V))
  have hAform := (ha.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  have hPform := (hp.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  let Δ : V := insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) a))
    (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) p))
      (internalSetShiftSequent (insert r Γ)))
  have hΔ : IsInternalSetSequent Δ :=
    (((hΓ.insert hr').shift).insert hPform.neg).insert hAform.neg
  have hA : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) a) Δ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst (internalSetFvar (0 :
      V)) a) (hΔ.insert hAform) (by simp) (by simp [Δ])
  have hP : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) p) Δ) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst (internalSetFvar (0 :
      V)) p) (hΔ.insert hPform) (by simp) (by simp [Δ])
  have hShift : internalSetShiftSequent Γ ⊆ Δ := by
    intro q hq
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr
      (internalSetShiftSequent_mono (by intro u hu; simp [hu]) q hq))))
  have hResult := hBuild Δ hΔ hShift hA hP
  have hrΔ : r ∈ Δ := by
    simp only [Δ, internalSetShiftSequent_insert, internalSetSyntacticShift_eq_self_of_sentence hr]
    simp
  have hCase : InternalSetTaitProvable T Δ :=
    hResult.weaken hΔ (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact hrΔ
      · exact hq)
  have hApp := internalSetApply_sentence ha hp
  have hInput := h.weaken ((hΓ.insert hr').insert (hApp.mono_free (empty_subset _))) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [hq])
  exact hInput.apply_elim ha hp hRefl hCase

private theorem signed_of_context {T Γ p q : V}
    (hp : IsInternalSetOpenFormula p) (hq : IsInternalSetOpenFormula q)
    (hΓ : IsInternalSetSequent Γ)
    (hTransport : ∀ Δ, InternalSetTaitProvable T (insert p Δ) →
      InternalSetTaitProvable T (insert q Δ)) :
    InternalSetTaitProvable T (insert (internalSetNeg p) (insert q Γ)) := by
  let Δ : V := insert (internalSetNeg p) (insert q Γ)
  have hΔ : IsInternalSetSequent Δ := (hΓ.insert hq).insert hp.neg
  have hId : InternalSetTaitProvable T (insert p Δ) :=
    internalSetTaitProvable_closed (p := p) (hΔ.insert hp) (by simp) (by simp [Δ])
  exact (hTransport Δ hId).weaken hΔ (by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · simp
    · exact hu)

/-- Pointwise actual signed implication of native instances lifts to
named application, preserving any side context and without uniqueness. -/
theorem InternalSetTaitProvable.apply_congr_context {T Γ a p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetApply a p) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hPQ : ∀ t, IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticSubst t p))
        ({internalSetSyntacticSubst t q} : V)))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply a q) Γ) := by
  apply apply_to_sentence_context h ha hp (internalSetApply_sentence ha hq) hRefl
  intro Δ hΔ _hShift hA hP
  have hpF := (hp.mono_free (empty_subset _)).syntacticSubst fresh_term
  have hqF := (hq.mono_free (empty_subset _)).syntacticSubst fresh_term
  have hNeg : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) p))
        (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) q) Δ)) :=
    (hPQ _ fresh_term).weaken ((hΔ.insert hqF).insert hpF.neg) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · simp [mem_singleton_iff.mp hu])
  have hP' := hP.weaken ((hΔ.insert hqF).insert hpF) (by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · simp
    · simp [hu])
  have hQ := hP'.cut hNeg (hΔ.insert hqF) hpF
  exact InternalSetTaitProvable.apply_intro ha hq fresh_term hA hQ hRefl hSymm hRel

/-- A shared witness for a conjunction gives both named applications;
no uniqueness or separate existence premise is required. -/
theorem InternalSetTaitProvable.apply_and_elim_context {T Γ a p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetApply a (internalSetAnd p q)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert
      (internalSetAnd (internalSetApply a p) (internalSetApply a q)) Γ) := by
  have hAnd := isInternalSetFormula_and_iff.mpr ⟨hp, hq⟩
  have hAp := internalSetApply_sentence ha hp
  have hAq := internalSetApply_sentence ha hq
  apply apply_to_sentence_context h ha hAnd
    (isInternalSetFormula_and_iff.mpr ⟨hAp, hAq⟩) hRefl
  intro Δ _hΔ _hShift hA hBoth
  have hBoth' : InternalSetTaitProvable T
      (insert (internalSetAnd
        (internalSetSyntacticSubst (internalSetFvar (0 : V)) p)
        (internalSetSyntacticSubst (internalSetFvar (0 : V)) q)) Δ) := by
    simpa only [internalSetSyntacticSubst, internalSetSubst,
      internalSetSubstAt_and zero_mem_ω] using hBoth
  have hP := InternalSetTaitProvable.apply_intro ha hp fresh_term hA
    hBoth'.and_elim_left_context hRefl hSymm hRel
  have hQ := InternalSetTaitProvable.apply_intro ha hq fresh_term hA
    hBoth'.and_elim_right_context hRefl hSymm hRel
  exact hP.and_intro_context hQ

/-- Uniqueness aligns the two application witnesses, allowing conjunction
introduction without any additional existence premise. -/
theorem InternalSetTaitProvable.apply_and_intro_context {T Γ a p q : V}
    (hUnique : InternalSetNameUnique T a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hP : InternalSetTaitProvable T (insert (internalSetApply a p) Γ))
    (hQ : InternalSetTaitProvable T (insert (internalSetApply a q) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply a (internalSetAnd p q)) Γ) := by
  have hAnd := isInternalSetFormula_and_iff.mpr ⟨hp, hq⟩
  apply apply_to_sentence_context hP ha hp (internalSetApply_sentence ha hAnd) hRefl
  intro Δ hΔ hShift hA hPV
  have hQshift :
    InternalSetTaitProvable T (insert (internalSetApply a q) (internalSetShiftSequent Γ)) := by
    simpa only [internalSetShiftSequent_insert,
      internalSetSyntacticShift_eq_self_of_sentence (internalSetApply_sentence ha hq)]
        using hQ.shift
  have hQΔ := hQshift.weaken (hΔ.insert
    ((internalSetApply_sentence ha hq).mono_free (empty_subset _))) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · exact mem_insert.mpr (.inr (hShift u hu)))
  have hQV := hUnique.apply_instance_context ha hq fresh_term hA hQΔ hRefl hSymm hRel
  have hBoth := hPV.and_intro_context hQV
  have hBoth' : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) (internalSetAnd p q)) Δ) := by
    simpa only [internalSetSyntacticSubst, internalSetSubst,
      internalSetSubstAt_and zero_mem_ω] using hBoth
  exact InternalSetTaitProvable.apply_intro ha hAnd fresh_term hA hBoth' hRefl hSymm hRel

private theorem or_cases_context {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetOr p q) Γ))
    (hP : InternalSetTaitProvable T (insert (internalSetNeg p) Γ))
    (hQ : InternalSetTaitProvable T (insert (internalSetNeg q) Γ)) :
    InternalSetTaitProvable T Γ := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro u hu; simp [hu])
  have hForm := h.sequent.2 (internalSetOr p q) (by simp)
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg (internalSetOr p q)) Γ) := by
    simpa only [internalSetNeg_or] using hP.and_intro_context hQ
  exact h.cut hNeg hΓ hForm

private theorem drop_present {T Γ p : V} (h : InternalSetTaitProvable T (insert p Γ))
    (hΓ : IsInternalSetSequent Γ) (hp : p ∈ Γ) : InternalSetTaitProvable T Γ :=
  h.weaken hΓ (by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact hp
    · exact hu)

/-- Disjunction of predicates distributes through named application.
Each disjunct supplies its own witness, so uniqueness is unnecessary. -/
theorem InternalSetTaitProvable.apply_or_elim_context {T Γ a p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetApply a (internalSetOr p q)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert
      (internalSetOr (internalSetApply a p) (internalSetApply a q)) Γ) := by
  have hOr := isInternalSetFormula_or_iff.mpr ⟨hp, hq⟩
  have hAp := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hAq := (internalSetApply_sentence ha hq).mono_free (empty_subset (ω : V))
  apply apply_to_sentence_context h ha hOr
    (isInternalSetFormula_or_iff.mpr
      ⟨internalSetApply_sentence ha hp, internalSetApply_sentence ha hq⟩) hRefl
  intro Δ hΔ _hShift hA hBoth
  let R : V := internalSetOr (internalSetApply a p) (internalSetApply a q)
  have hR : IsInternalSetOpenFormula R := isInternalSetFormula_or_iff.mpr ⟨hAp, hAq⟩
  have hAf := (ha.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  have hPf := (hp.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  have hQf := (hq.mono_free (empty_subset (ω : V))).syntacticSubst fresh_term
  have hBoth' : InternalSetTaitProvable T (insert
      (internalSetOr (internalSetSyntacticSubst (internalSetFvar (0 : V)) p)
        (internalSetSyntacticSubst (internalSetFvar (0 : V)) q)) (insert R Δ)) := by
    have hh := hBoth.weaken
      ((hΔ.insert hR).insert
        ((hOr.mono_free (empty_subset _)).syntacticSubst fresh_term)) (by
          intro u hu
          rcases mem_insert.mp hu with rfl | hu
          · simp
          · simp [hu])
    simpa only [internalSetSyntacticSubst, internalSetSubst,
      internalSetSubstAt_or zero_mem_ω] using hh
  have hLeft : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 :
        V)) p)) (insert R Δ)) := by
    let Θ : V := insert (internalSetNeg
      (internalSetSyntacticSubst (internalSetFvar (0 : V)) p)) (insert R Δ)
    have hΘ : IsInternalSetSequent Θ := (hΔ.insert hR).insert hPf.neg
    have hA' := hA.weaken (hΘ.insert hAf) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · simp [Θ, hu])
    have hP' : InternalSetTaitProvable T
        (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) p) Θ) :=
      internalSetTaitProvable_closed
        (p := internalSetSyntacticSubst (internalSetFvar (0 : V)) p)
        (hΘ.insert hPf) (by simp) (by simp [Θ])
    have hApp := InternalSetTaitProvable.apply_intro ha hp fresh_term hA' hP' hRefl hSymm hRel
    exact drop_present (hApp.or_intro_left_context hAq) hΘ (by simp [R])
  have hRight : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 :
        V)) q)) (insert R Δ)) := by
    let Θ : V := insert (internalSetNeg
      (internalSetSyntacticSubst (internalSetFvar (0 : V)) q)) (insert R Δ)
    have hΘ : IsInternalSetSequent Θ := (hΔ.insert hR).insert hQf.neg
    have hA' := hA.weaken (hΘ.insert hAf) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · simp [Θ, hu])
    have hQ' : InternalSetTaitProvable T
        (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) q) Θ) :=
      internalSetTaitProvable_closed
        (p := internalSetSyntacticSubst (internalSetFvar (0 : V)) q)
        (hΘ.insert hQf) (by simp) (by simp [Θ])
    have hApp := InternalSetTaitProvable.apply_intro ha hq fresh_term hA' hQ' hRefl hSymm hRel
    exact drop_present (hApp.or_intro_right_context hAp) hΘ (by simp [R])
  exact or_cases_context hBoth' hLeft hRight

/-- Either named application gives application of the disjunction,
again without any uniqueness or extra existence premise. -/
theorem InternalSetTaitProvable.apply_or_intro_context {T Γ a p q : V}
    (h : InternalSetTaitProvable T
      (insert (internalSetOr (internalSetApply a p) (internalSetApply a q)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply a (internalSetOr p q)) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro u hu; simp [hu])
  have hOr := isInternalSetFormula_or_iff.mpr ⟨hp, hq⟩
  have hAp := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hAq := (internalSetApply_sentence ha hq).mono_free (empty_subset (ω : V))
  have hR := (internalSetApply_sentence ha hOr).mono_free (empty_subset (ω : V))
  have hLeft : ∀ Δ, InternalSetTaitProvable T (insert (internalSetApply a p) Δ) →
      InternalSetTaitProvable T (insert (internalSetApply a (internalSetOr p q)) Δ) := by
    intro Δ hP
    apply hP.apply_congr_context ha hp hOr _ hRefl hSymm hRel
    intro t ht
    have hPf := (hp.mono_free (empty_subset _)).syntacticSubst ht
    have hQf := (hq.mono_free (empty_subset _)).syntacticSubst ht
    have hId : InternalSetTaitProvable T
        (insert (internalSetSyntacticSubst t p)
          (Singleton.singleton (internalSetNeg (internalSetSyntacticSubst t p)))) :=
      internalSetTaitProvable_closed (p := internalSetSyntacticSubst t p)
        ((isInternalSetSequent_singleton_iff.mpr hPf.neg).insert hPf) (by simp) (by simp)
    have hh := hId.or_intro_left_context hQf
    have hEq : internalSetSyntacticSubst t (internalSetOr p q) =
        internalSetOr (internalSetSyntacticSubst t p) (internalSetSyntacticSubst t q) := by
      exact internalSetSubstAt_or zero_mem_ω
    rw [← hEq] at hh
    have hSwap : insert (internalSetSyntacticSubst t (internalSetOr p q))
        ({internalSetNeg (internalSetSyntacticSubst t p)} : V) =
        insert (internalSetNeg (internalSetSyntacticSubst t p))
          ({internalSetSyntacticSubst t (internalSetOr p q)} : V) := by
      ext u
      simp [or_comm]
    exact hSwap ▸ hh
  have hRight : ∀ Δ, InternalSetTaitProvable T (insert (internalSetApply a q) Δ) →
      InternalSetTaitProvable T (insert (internalSetApply a (internalSetOr p q)) Δ) := by
    intro Δ hQ
    apply hQ.apply_congr_context ha hq hOr _ hRefl hSymm hRel
    intro t ht
    have hPf := (hp.mono_free (empty_subset _)).syntacticSubst ht
    have hQf := (hq.mono_free (empty_subset _)).syntacticSubst ht
    have hId : InternalSetTaitProvable T
        (insert (internalSetSyntacticSubst t q)
          (Singleton.singleton (internalSetNeg (internalSetSyntacticSubst t q)))) :=
      internalSetTaitProvable_closed (p := internalSetSyntacticSubst t q)
        ((isInternalSetSequent_singleton_iff.mpr hQf.neg).insert hQf) (by simp) (by simp)
    have hh := hId.or_intro_right_context hPf
    have hEq : internalSetSyntacticSubst t (internalSetOr p q) =
        internalSetOr (internalSetSyntacticSubst t p) (internalSetSyntacticSubst t q) := by
      exact internalSetSubstAt_or zero_mem_ω
    rw [← hEq] at hh
    have hSwap : insert (internalSetSyntacticSubst t (internalSetOr p q))
        ({internalSetNeg (internalSetSyntacticSubst t q)} : V) =
        insert (internalSetNeg (internalSetSyntacticSubst t q))
          ({internalSetSyntacticSubst t (internalSetOr p q)} : V) := by
      ext u
      simp [or_comm]
    exact hSwap ▸ hh
  have hCaseP := signed_of_context hAp hR hΓ hLeft
  have hCaseQ := signed_of_context hAq hR hΓ hRight
  have h' := h.weaken ((hΓ.insert hR).insert
    (isInternalSetFormula_or_iff.mpr ⟨hAp, hAq⟩)) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · simp [hu])
  exact or_cases_context h' hCaseP hCaseQ

/-- Actual native signed forward and-application law in any side context. -/
theorem internalSetTaitProvable_apply_and_forward {T Γ a p q : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetApply a (internalSetAnd p q)))
      (insert (internalSetAnd (internalSetApply a p) (internalSetApply a q)) Γ)) := by
  have hPred := isInternalSetFormula_and_iff.mpr ⟨hp, hq⟩
  have hL := (internalSetApply_sentence ha hPred).mono_free (empty_subset (ω : V))
  have hR := (isInternalSetFormula_and_iff.mpr
    ⟨internalSetApply_sentence ha hp,
      internalSetApply_sentence ha hq⟩).mono_free (empty_subset (ω : V))
  apply signed_of_context hL hR hΓ
  intro Δ h
  exact h.apply_and_elim_context ha hp hq hRefl hSymm hRel

/-- Actual native signed backward and-application law in any side context. -/
theorem internalSetTaitProvable_apply_and_backward {T Γ a p q : V}
    (hUnique : InternalSetNameUnique T a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetAnd (internalSetApply a p)
      (internalSetApply a q))) (insert (internalSetApply a (internalSetAnd p q)) Γ)) := by
  have hPred := isInternalSetFormula_and_iff.mpr ⟨hp, hq⟩
  have hL := (internalSetApply_sentence ha hPred).mono_free (empty_subset (ω : V))
  have hR := (isInternalSetFormula_and_iff.mpr
    ⟨internalSetApply_sentence ha hp,
      internalSetApply_sentence ha hq⟩).mono_free (empty_subset (ω : V))
  apply signed_of_context hR hL hΓ
  intro Δ h
  exact InternalSetTaitProvable.apply_and_intro_context hUnique ha hp hq
      h.and_elim_left_context h.and_elim_right_context hRefl hSymm hRel

/-- Actual native signed forward or-application law in any side context. -/
theorem internalSetTaitProvable_apply_or_forward {T Γ a p q : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetApply a (internalSetOr p q)))
      (insert (internalSetOr (internalSetApply a p) (internalSetApply a q)) Γ)) := by
  have hPred := isInternalSetFormula_or_iff.mpr ⟨hp, hq⟩
  have hL := (internalSetApply_sentence ha hPred).mono_free (empty_subset (ω : V))
  have hR := (isInternalSetFormula_or_iff.mpr
    ⟨internalSetApply_sentence ha hp,
      internalSetApply_sentence ha hq⟩).mono_free (empty_subset (ω : V))
  apply signed_of_context hL hR hΓ
  intro Δ h
  exact h.apply_or_elim_context ha hp hq hRefl hSymm hRel

/-- Actual native signed backward or-application law in any side context. -/
theorem internalSetTaitProvable_apply_or_backward {T Γ a p q : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetOr (internalSetApply a p)
      (internalSetApply a q))) (insert (internalSetApply a (internalSetOr p q)) Γ)) := by
  have hPred := isInternalSetFormula_or_iff.mpr ⟨hp, hq⟩
  have hL := (internalSetApply_sentence ha hPred).mono_free (empty_subset (ω : V))
  have hR := (isInternalSetFormula_or_iff.mpr
    ⟨internalSetApply_sentence ha hp,
      internalSetApply_sentence ha hq⟩).mono_free (empty_subset (ω : V))
  apply signed_of_context hR hL hΓ
  intro Δ h
  exact h.apply_or_intro_context ha hp hq hRefl hSymm hRel

private theorem equivalence_of_signed {T p q : V}
    (hp : IsInternalSetOpenFormula p) (hq : IsInternalSetOpenFormula q)
    (hPQ : InternalSetTaitProvable T (insert (internalSetNeg p) ({q} : V)))
    (hQP : InternalSetTaitProvable T (insert (internalSetNeg q) ({p} : V))) :
    InternalSetTaitProvable T
      ({internalSetAnd (internalSetImp p q) (internalSetImp q p)} : V) :=
  (InternalSetTaitProvable.imp_intro hp hPQ).and_intro
    (InternalSetTaitProvable.imp_intro hq hQP)

/-- Both and-application implications packaged as one actual native
derivation. Uniqueness aligns the conjunction witnesses. -/
theorem internalSetTaitProvable_apply_and_equivalence {T a p q : V}
    (hUnique : InternalSetNameUnique T a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (Singleton.singleton (internalSetAnd
      (internalSetImp (internalSetApply a (internalSetAnd p q)) (internalSetAnd
        (internalSetApply a p) (internalSetApply a q)))
      (internalSetImp (internalSetAnd (internalSetApply a p) (internalSetApply a q))
        (internalSetApply a (internalSetAnd p q))))) := by
  have hPred := isInternalSetFormula_and_iff.mpr ⟨hp, hq⟩
  have hL := (internalSetApply_sentence ha hPred).mono_free (empty_subset (ω : V))
  have hR := (isInternalSetFormula_and_iff.mpr
    ⟨internalSetApply_sentence ha hp,
      internalSetApply_sentence ha hq⟩).mono_free (empty_subset (ω : V))
  apply equivalence_of_signed hL hR
  · simpa only [insert_empty_eq] using internalSetTaitProvable_apply_and_forward
      ha hp hq (Γ := (∅ : V)) isInternalSetSequent_empty hRefl hSymm hRel
  · simpa only [insert_empty_eq] using internalSetTaitProvable_apply_and_backward
      hUnique ha hp hq (Γ := (∅ : V)) isInternalSetSequent_empty hRefl hSymm hRel

/-- Both or-application implications packaged as one actual native
derivation. No uniqueness premise is needed. -/
theorem internalSetTaitProvable_apply_or_equivalence {T a p q : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (Singleton.singleton (internalSetAnd
      (internalSetImp (internalSetApply a (internalSetOr p q)) (internalSetOr
        (internalSetApply a p) (internalSetApply a q)))
      (internalSetImp (internalSetOr (internalSetApply a p) (internalSetApply a q))
        (internalSetApply a (internalSetOr p q))))) := by
  have hPred := isInternalSetFormula_or_iff.mpr ⟨hp, hq⟩
  have hL := (internalSetApply_sentence ha hPred).mono_free (empty_subset (ω : V))
  have hR := (isInternalSetFormula_or_iff.mpr
    ⟨internalSetApply_sentence ha hp,
      internalSetApply_sentence ha hq⟩).mono_free (empty_subset (ω : V))
  apply equivalence_of_signed hL hR
  · simpa only [insert_empty_eq] using internalSetTaitProvable_apply_or_forward
      ha hp hq (Γ := (∅ : V)) isInternalSetSequent_empty hRefl hSymm hRel
  · simpa only [insert_empty_eq] using internalSetTaitProvable_apply_or_backward
      ha hp hq (Γ := (∅ : V)) isInternalSetSequent_empty hRefl hSymm hRel
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNamedApplicationNegation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Actual name existence gives the positive-positive application cases
sequent. This is the direction not-Apply(p) implies Apply(not-p), and
does not require name uniqueness. All original side formulas are retained. -/
theorem InternalSetTaitProvable.apply_cases {T Γ a p : V}
    (hA : InternalSetTaitProvable T (insert (internalSetExs a) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetApply a p) (insert (internalSetApply a (internalSetNeg p)) Γ)) := by
  let G : V := internalSetApply a p
  let H : V := internalSetApply a (internalSetNeg p)
  let Δ : V := insert G (insert H Γ)
  let t : V := internalSetFvar (0 : V)
  let A : V := internalSetSyntacticSubst t a
  let P : V := internalSetSyntacticSubst t p
  let Ξ : V := insert (internalSetNeg A) (internalSetShiftSequent Δ)
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hG : IsInternalSetSentence G := internalSetApply_sentence ha hp
  have hH : IsInternalSetSentence H := internalSetApply_sentence ha hp.neg
  have hΔ : IsInternalSetSequent Δ :=
    (hΓ.insert (hH.mono_free (empty_subset _))).insert (hG.mono_free (empty_subset _))
  have ht : IsInternalSetTerm (ω : V) (0 : V) t :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have hAf : IsInternalSetOpenFormula A := (ha.mono_free (empty_subset _)).syntacticSubst ht
  have hPf : IsInternalSetOpenFormula P := (hp.mono_free (empty_subset _)).syntacticSubst ht
  have hΞ : IsInternalSetSequent Ξ := hΔ.shift.insert hAf.neg
  have hGmem : G ∈ internalSetShiftSequent Δ := by
    rw [← internalSetSyntacticShift_eq_self_of_sentence hG]
    exact mem_internalSetShiftSequent.mpr ⟨G, by simp [Δ], rfl⟩
  have hHmem : H ∈ internalSetShiftSequent Δ := by
    rw [← internalSetSyntacticShift_eq_self_of_sentence hH]
    exact mem_internalSetShiftSequent.mpr ⟨H, by simp [Δ], rfl⟩
  have hApos : InternalSetTaitProvable T (insert A Ξ) :=
    internalSetTaitProvable_closed (p := A) (hΞ.insert hAf) (by simp) (by simp [Ξ])
  have hNegP : InternalSetTaitProvable T (insert (internalSetNeg P) Ξ) := by
    let Θ : V := insert (internalSetNeg P) Ξ
    have hΘ : IsInternalSetSequent Θ := hΞ.insert hPf.neg
    have hAΘ : InternalSetTaitProvable T (insert A Θ) :=
      hApos.weaken (hΘ.insert hAf) (by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · simp
        · simp [Θ, hq])
    have hPΘ : InternalSetTaitProvable T (insert P Θ) :=
      internalSetTaitProvable_closed (p := P) (hΘ.insert hPf) (by simp) (by simp [Θ])
    have hApply := InternalSetTaitProvable.apply_intro ha hp ht hAΘ hPΘ hRefl hSymm hRel
    apply hApply.weaken hΘ
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp only [Θ, Ξ, mem_insert]
      exact Or.inr (Or.inr hGmem)
    · exact hq
  have hPosP : InternalSetTaitProvable T (insert P Ξ) := by
    let Θ : V := insert P Ξ
    have hΘ : IsInternalSetSequent Θ := hΞ.insert hPf
    have hAΘ : InternalSetTaitProvable T (insert A Θ) :=
      hApos.weaken (hΘ.insert hAf) (by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · simp
        · simp [Θ, hq])
    have hPΘ : InternalSetTaitProvable T
        (insert (internalSetSyntacticSubst t (internalSetNeg p)) Θ) := by
      rw [internalSetSyntacticSubst_neg t hp]
      exact internalSetTaitProvable_closed (p := P) (hΘ.insert hPf.neg)
        (by simp [Θ]) (mem_insert.mpr (.inl rfl))
    have hApply := InternalSetTaitProvable.apply_intro ha hp.neg ht hAΘ hPΘ hRefl hSymm hRel
    apply hApply.weaken hΘ
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp only [Θ, Ξ, mem_insert]
      exact Or.inr (Or.inr hHmem)
    · exact hq
  have hCase : InternalSetTaitProvable T Ξ := hPosP.cut hNegP hΞ hPf
  have hAΔ : InternalSetTaitProvable T (insert (internalSetExs a) Δ) :=
    hA.weaken (hΔ.insert (isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω,
      by simpa only [succ_zero_eq_one] using ha.mono_free (empty_subset (ω : V))⟩))
      (by intro q hq; rcases mem_insert.mp hq with rfl | hq
          · simp
          · simp [Δ, hq])
  apply hAΔ.exs_elim (ha.mono_free (empty_subset _)) hΔ
  rw [internalSetSyntacticFree_eq_subst_of_closed ha]
  exact hCase

/-- Cut the positive-positive cases sequent against an actual negative
application proof. Name existence, but not uniqueness, is needed here. -/
theorem InternalSetTaitProvable.apply_neg_of_not_apply {T Γ a p : V}
    (hA : InternalSetTaitProvable T (insert (internalSetExs a) Γ))
    (hNot : InternalSetTaitProvable T (insert (internalSetNeg (internalSetApply a p)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply a (internalSetNeg p)) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hG := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hH := (internalSetApply_sentence ha hp.neg).mono_free (empty_subset (ω : V))
  have hNot' : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetApply a p))
        (insert (internalSetApply a (internalSetNeg p)) Γ)) :=
    hNot.weaken ((hΓ.insert hH).insert hG.neg) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · simp [hq])
  exact (hA.apply_cases ha hp hRefl hSymm hRel).cut hNot' (hΓ.insert hH) hG

/-- Uniqueness gives the opposite negation direction, without requiring
existence: two applications to complementary predicates cannot coexist. -/
theorem InternalSetTaitProvable.not_apply_of_apply_neg {T Γ a p : V}
    (hN : InternalSetTaitProvable T (insert (internalSetApply a (internalSetNeg p)) Γ))
    (hUnique : InternalSetNameUnique T a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetApply a p)) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hN.sequent.subset (by intro q hq; simp [hq])
  have hG := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hH := (internalSetApply_sentence ha hp.neg).mono_free (empty_subset (ω : V))
  let Δ : V := insert (internalSetNeg (internalSetApply a p)) Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hG.neg
  have hN' : InternalSetTaitProvable T (insert (internalSetApply a (internalSetNeg p)) Δ) :=
    hN.weaken (hΔ.insert hH) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · simp [Δ, hq])
  have hIncomp := internalSetTaitProvable_apply_neg_incompatible
    hUnique ha hp hRefl hSymm hRel
  have hIncomp' : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetApply a (internalSetNeg p))) Δ) :=
    hIncomp.weaken (hΔ.insert hH.neg) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · simp [Δ, mem_singleton_iff.mp hq])
  exact hN'.cut hIncomp' hΔ hH

/-- Actual existence and uniqueness produce both implication proofs as
one native conjunction. This is syntax-level Boolean negation transport,
not an equality of raw formula codes or a semantic truth-reflection rule. -/
theorem internalSetTaitProvable_apply_negation_equivalence {T a p : V}
    (hExists : InternalSetTaitProvable T ({internalSetExs a} : V))
    (hUnique : InternalSetNameUnique T a)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (Singleton.singleton (internalSetAnd
      (internalSetImp (internalSetApply a (internalSetNeg p)) (internalSetNeg
        (internalSetApply a p)))
      (internalSetImp (internalSetNeg (internalSetApply a p)) (internalSetApply a
        (internalSetNeg p))))) := by
  have hG := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hH := (internalSetApply_sentence ha hp.neg).mono_free (empty_subset (ω : V))
  have hForward := InternalSetTaitProvable.imp_intro hH
    (internalSetTaitProvable_apply_neg_incompatible hUnique ha hp hRefl hSymm hRel)
  have hExists' : InternalSetTaitProvable T (insert (internalSetExs a) (∅ : V)) := by
    simpa only [insert_empty_eq] using hExists
  have hCases := hExists'.apply_cases ha hp hRefl hSymm hRel
  have hCases' : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetNeg (internalSetApply a p)))
        ({internalSetApply a (internalSetNeg p)} : V)) := by
    simpa only [internalSetNeg_neg hG, insert_empty_eq] using hCases
  exact hForward.and_intro (InternalSetTaitProvable.imp_intro hG.neg hCases')
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNamedPredicateTransport -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An actual native universal implication transports a named predicate.
The name, predicates, proofs and side context may all be internally
nonstandard. No name existence or uniqueness premise is required. -/
theorem InternalSetTaitProvable.apply_of_all_imp {T Γ a p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetApply a p) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hAll : InternalSetTaitProvable T ({internalSetAll (internalSetImp p q)} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply a q) Γ) := by
  apply h.apply_congr_context ha hp hq ?_ hRefl hSymm hRel
  intro t ht
  have hInst := hAll.all_elim ((hp.imp hq).mono_free (empty_subset (ω : V))) ht
  have hCode : internalSetSyntacticSubst t (internalSetImp p q) =
      internalSetImp (internalSetSyntacticSubst t p) (internalSetSyntacticSubst t q) := by
    unfold internalSetSyntacticSubst internalSetSubst internalSetImp
    rw [internalSetSubstAt_or zero_mem_ω, internalSetSubstAt_neg hp zero_mem_ω]
  rw [hCode] at hInst
  have hInst' : InternalSetTaitProvable T
      (insert (internalSetImp (internalSetSyntacticSubst t p)
        (internalSetSyntacticSubst t q)) ∅) := by
    simpa only [insert_empty_eq] using hInst
  simpa only [insert_empty_eq] using
    hInst'.imp_expand_context ((hp.mono_free (empty_subset _)).syntacticSubst ht)

/-- The implication between the two literal application sentences has
an actual native derivation, not merely a metalevel proof transformation. -/
theorem internalSetTaitProvable_apply_imp_of_all_imp {T a p q : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (hAll : InternalSetTaitProvable T ({internalSetAll (internalSetImp p q)} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      ({internalSetImp (internalSetApply a p) (internalSetApply a q)} : V) := by
  have hAp := (internalSetApply_sentence ha hp).mono_free (empty_subset (ω : V))
  have hAq := (internalSetApply_sentence ha hq).mono_free (empty_subset (ω : V))
  let Γ : V := {internalSetNeg (internalSetApply a p)}
  have hΓ : IsInternalSetSequent Γ := isInternalSetSequent_singleton_iff.mpr hAp.neg
  have hId : InternalSetTaitProvable T (insert (internalSetApply a p) Γ) :=
    internalSetTaitProvable_closed (p := internalSetApply a p)
      (hΓ.insert hAp) (by simp) (by simp [Γ])
  have hOut := hId.apply_of_all_imp ha hp hq hAll hRefl hSymm hRel
  have hSigned : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetApply a p)) (insert (internalSetApply a q) ∅)) := by
    apply hOut.weaken ((isInternalSetSequent_empty.insert hAq).insert hAp.neg)
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · simp
    · simp only [Γ, mem_singleton_iff] at hr
      simp [hr]
  simpa only [insert_empty_eq] using
    InternalSetTaitProvable.imp_intro_context hAp hSigned

/-- Only the fixed external implication is quoted. The closed native
name and every supplied native proof remain arbitrary. -/
theorem InternalSetTaitProvable.apply_of_quote_imp
    {T Γ a : V} {φ ψ : Semisentence ℒₛₑₜ 1}
    (h : InternalSetTaitProvable T
      (insert (internalSetApply a (SetSyntaxQuotation.quoteSetSemisentence φ)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hImp : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) (∀¹ (φ 🡒 ψ))} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetApply a (SetSyntaxQuotation.quoteSetSemisentence ψ)) Γ) := by
  have hCode : SetSyntaxQuotation.quoteSetSentence (V := V) (∀¹ (φ 🡒 ψ)) =
      internalSetAll (internalSetImp (SetSyntaxQuotation.quoteSetSemisentence φ)
        (SetSyntaxQuotation.quoteSetSemisentence ψ)) :=
    congrArg internalSetAll (internalSetImp_quoteFormula Empty.elim φ ψ).symm
  rw [hCode] at hImp
  exact h.apply_of_all_imp ha
    (isInternalSetFormula_quoteSetSemisentence _ φ)
    (isInternalSetFormula_quoteSetSemisentence _ ψ) hImp hRefl hSymm hRel

/-- HF-named predicate transport preserves any native side context.
The raw presentation need not be a canonical code tree. -/
theorem internalSetTaitProvable_hfNamedApply_of_imp
    {T Γ : V} {φ ψ : Semisentence ℒₛₑₜ 1}
    (hImp : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) (∀¹ (φ 🡒 ψ))} : V))
    (c : V)
    (h : InternalSetTaitProvable T (insert (internalSetHFNamedApply φ c) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetHFNamedApply ψ c) Γ) :=
  h.apply_of_quote_imp (internalSetHFName_formula c) hImp hRefl hSymm hRel

/-- Predicate transport does not assert that CodeName denotes the raw
input: only its unconditional closed-unary grammar is used here. -/
theorem internalSetTaitProvable_namedApply_of_imp
    {T Γ : V} {φ ψ : Semisentence ℒₛₑₜ 1}
    (hImp : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) (∀¹ (φ 🡒 ψ))} : V))
    (p : V)
    (h : InternalSetTaitProvable T (insert (internalSetNamedApply φ p) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetNamedApply ψ p) Γ) :=
  h.apply_of_quote_imp (internalSetCodeName_formula p) hImp hRefl hSymm hRel

theorem internalSetZFProvable_hfNamedApply_of_imp
    {φ ψ : Semisentence ℒₛₑₜ 1}
    (hImp : InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) (∀¹ (φ 🡒 ψ))))
    (c : V) (h : InternalSetZFProvable (internalSetHFNamedApply φ c)) :
    InternalSetZFProvable (internalSetHFNamedApply ψ c) := by
  have hInput : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetHFNamedApply φ c) ∅) := by
    simpa only [InternalSetZFProvable, insert_empty_eq] using h
  have hOut := internalSetTaitProvable_hfNamedApply_of_imp hImp c hInput
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))
  simpa only [InternalSetZFProvable, insert_empty_eq] using hOut

theorem internalSetZFProvable_namedApply_of_imp
    {φ ψ : Semisentence ℒₛₑₜ 1}
    (hImp : InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) (∀¹ (φ 🡒 ψ))))
    (p : V) (h : InternalSetZFProvable (internalSetNamedApply φ p)) :
    InternalSetZFProvable (internalSetNamedApply ψ p) := by
  have hInput : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetNamedApply φ p) ∅) := by
    simpa only [InternalSetZFProvable, insert_empty_eq] using h
  have hOut := internalSetTaitProvable_namedApply_of_imp hImp p hInput
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))
  simpa only [InternalSetZFProvable, insert_empty_eq] using hOut
end
end FFL.FirstOrder.SetTheory
