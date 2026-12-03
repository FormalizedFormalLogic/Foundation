module

public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Substitution
public import Foundation.FirstOrder.SetTheory.Provability.SyntacticOps
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Foundation.FirstOrder.SetTheory.Provability.Tait

/-!
# Internal ZF Axioms and Tait Soundness

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))


/-! ### InternalSetTaitPropositionalClosure -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem succ_zero_eq_one : succ (0 : V) = (1 : V) := by
  simp [one_def, zero_def, succ]

/-- Conjunction introduction with a shared arbitrary native context.
Proofs and formula codes need not be externally standard. -/
theorem InternalSetTaitProvable.and_intro_context {T Γ p q : V}
    (hp : InternalSetTaitProvable T (insert p Γ))
    (hq : InternalSetTaitProvable T (insert q Γ)) :
    InternalSetTaitProvable T (insert (internalSetAnd p q) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hp.sequent.subset (by intro x hx; simp [hx])
  have hP := hp.sequent.2 p (by simp)
  have hQ := hq.sequent.2 q (by simp)
  have hAnd := isInternalSetFormula_and_iff.mpr ⟨hP, hQ⟩
  have hTarget := hΓ.insert hAnd
  have hP' : InternalSetTaitProvable T (insert p (insert (internalSetAnd p q) Γ)) :=
    hp.weaken (hTarget.insert hP) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))
  have hQ' : InternalSetTaitProvable T (insert q (insert (internalSetAnd p q) Γ)) :=
    hq.weaken (hTarget.insert hQ) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))
  exact hP'.and_rule hQ' hTarget (by simp)

/-- Eliminate a conjunction by a native identity, disjunction step and
cut, retaining the entire original context. -/
theorem InternalSetTaitProvable.and_elim_left_context {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetAnd p q) Γ)) :
    InternalSetTaitProvable T (insert p Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hAnd := h.sequent.2 (internalSetAnd p q) (by simp)
  obtain ⟨hP, hQ⟩ := isInternalSetFormula_and_iff.mp hAnd
  let Δ : V := insert p Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hP
  have hTarget := hΔ.insert hAnd.neg
  have hIdentity : InternalSetTaitProvable T
      (insert (internalSetNeg p) (insert (internalSetNeg q)
        (insert (internalSetNeg (internalSetAnd p q)) Δ))) :=
    internalSetTaitProvable_closed (p := p)
      ((hTarget.insert hQ.neg).insert hP.neg) (by simp [Δ]) (by simp)
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg (internalSetAnd p q)) Δ) :=
    hIdentity.or_rule hTarget (by simp)
  apply InternalSetTaitProvable.cut (hn := hNeg) (hΓ := hΔ) (hOpen := hAnd)
  exact h.weaken (hΔ.insert hAnd) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))

theorem InternalSetTaitProvable.and_elim_right_context {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetAnd p q) Γ)) :
    InternalSetTaitProvable T (insert q Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hAnd := h.sequent.2 (internalSetAnd p q) (by simp)
  obtain ⟨hP, hQ⟩ := isInternalSetFormula_and_iff.mp hAnd
  let Δ : V := insert q Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hQ
  have hTarget := hΔ.insert hAnd.neg
  have hIdentity : InternalSetTaitProvable T
      (insert (internalSetNeg p) (insert (internalSetNeg q)
        (insert (internalSetNeg (internalSetAnd p q)) Δ))) :=
    internalSetTaitProvable_closed (p := q)
      ((hTarget.insert hQ.neg).insert hP.neg) (by simp [Δ]) (by simp)
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg (internalSetAnd p q)) Δ) :=
    hIdentity.or_rule hTarget (by simp)
  apply InternalSetTaitProvable.cut (hn := hNeg) (hΓ := hΔ) (hOpen := hAnd)
  exact h.weaken (hΔ.insert hAnd) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))

theorem InternalSetTaitProvable.or_intro_left_context {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert p Γ)) (hq : IsInternalSetOpenFormula q) :
    InternalSetTaitProvable T (insert (internalSetOr p q) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hp := h.sequent.2 p (by simp)
  have hTarget := hΓ.insert (isInternalSetFormula_or_iff.mpr ⟨hp, hq⟩)
  apply InternalSetTaitProvable.or_rule (p := p) (q := q) (hΓ := hTarget) (hpq := by simp)
  exact h.weaken ((hTarget.insert hq).insert hp) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))) )

theorem InternalSetTaitProvable.or_intro_right_context {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert q Γ)) (hp : IsInternalSetOpenFormula p) :
    InternalSetTaitProvable T (insert (internalSetOr p q) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hq := h.sequent.2 q (by simp)
  have hTarget := hΓ.insert (isInternalSetFormula_or_iff.mpr ⟨hp, hq⟩)
  apply InternalSetTaitProvable.or_rule (p := p) (q := q) (hΓ := hTarget) (hpq := by simp)
  exact h.weaken ((hTarget.insert hq).insert hp) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))) )

/-- This is sequent-level implication introduction, not a deduction
theorem changing the native axiom set. -/
theorem InternalSetTaitProvable.imp_intro_context {T Γ p q : V}
    (hp : IsInternalSetOpenFormula p)
    (h : InternalSetTaitProvable T (insert (internalSetNeg p) (insert q Γ))) :
    InternalSetTaitProvable T (insert (internalSetImp p q) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hq := h.sequent.2 q (by simp)
  have hTarget := hΓ.insert (hp.imp hq)
  apply InternalSetTaitProvable.or_rule (p := internalSetNeg p) (q := q)
    (hΓ := hTarget) (hpq := by simp [internalSetImp])
  exact h.weaken ((hTarget.insert hq).insert hp.neg) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · rcases mem_insert.mp hx with rfl | hx
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))) )

theorem InternalSetTaitProvable.and_intro {T p q : V}
    (hp : InternalSetTaitProvable T ({p} : V))
    (hq : InternalSetTaitProvable T ({q} : V)) :
    InternalSetTaitProvable T ({internalSetAnd p q} : V) := by
  have hp' : InternalSetTaitProvable T (insert p ∅) := by simpa only [insert_empty_eq] using hp
  have hq' : InternalSetTaitProvable T (insert q ∅) := by simpa only [insert_empty_eq] using hq
  simpa only [insert_empty_eq] using hp'.and_intro_context hq'

theorem InternalSetTaitProvable.and_elim_left {T p q : V}
    (h : InternalSetTaitProvable T ({internalSetAnd p q} : V)) :
    InternalSetTaitProvable T ({p} : V) := by
  have h' : InternalSetTaitProvable T (insert (internalSetAnd p q) ∅) := by
    simpa only [insert_empty_eq] using h
  simpa only [insert_empty_eq] using h'.and_elim_left_context

theorem InternalSetTaitProvable.and_elim_right {T p q : V}
    (h : InternalSetTaitProvable T ({internalSetAnd p q} : V)) :
    InternalSetTaitProvable T ({q} : V) := by
  have h' : InternalSetTaitProvable T (insert (internalSetAnd p q) ∅) := by
    simpa only [insert_empty_eq] using h
  simpa only [insert_empty_eq] using h'.and_elim_right_context

theorem InternalSetTaitProvable.or_intro_left {T p q : V}
    (h : InternalSetTaitProvable T ({p} : V)) (hq : IsInternalSetOpenFormula q) :
    InternalSetTaitProvable T ({internalSetOr p q} : V) := by
  have h' : InternalSetTaitProvable T (insert p ∅) := by simpa only [insert_empty_eq] using h
  simpa only [insert_empty_eq] using h'.or_intro_left_context hq

theorem InternalSetTaitProvable.or_intro_right {T p q : V}
    (h : InternalSetTaitProvable T ({q} : V)) (hp : IsInternalSetOpenFormula p) :
    InternalSetTaitProvable T ({internalSetOr p q} : V) := by
  have h' : InternalSetTaitProvable T (insert q ∅) := by simpa only [insert_empty_eq] using h
  simpa only [insert_empty_eq] using h'.or_intro_right_context hp

theorem InternalSetTaitProvable.imp_intro {T p q : V}
    (hp : IsInternalSetOpenFormula p)
    (h : InternalSetTaitProvable T (insert (internalSetNeg p) ({q} : V))) :
    InternalSetTaitProvable T ({internalSetImp p q} : V) := by
  have h' : InternalSetTaitProvable T (insert (internalSetNeg p) (insert q ∅)) := by
    simpa only [insert_empty_eq] using h
  simpa only [insert_empty_eq] using h'.imp_intro_context hp

theorem internalSetTaitProvable_imp_refl {T p : V} (hp : IsInternalSetOpenFormula p) :
    InternalSetTaitProvable T ({internalSetImp p p} : V) := by
  apply InternalSetTaitProvable.imp_intro hp
  exact internalSetTaitProvable_closed (p := p)
    ((isInternalSetSequent_singleton_iff.mpr hp).insert hp.neg) (by simp) (by simp)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitQuantifierClosure -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Shifting preserves inclusion of native sequent contexts. -/
theorem internalSetShiftSequent_mono {Γ Δ : V} (h : Γ ⊆ Δ) :
    internalSetShiftSequent Γ ⊆ internalSetShiftSequent Δ := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_internalSetShiftSequent.mp hq
  exact mem_internalSetShiftSequent.mpr ⟨p, h p hp, rfl⟩

/-- Universal introduction with a shared native context. Weakening adds
the principal formula only after shifting the original context. -/
theorem InternalSetTaitProvable.all_intro_context {T Γ p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T
      (insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T (insert (internalSetAll p) Γ) := by
  have hAll : IsInternalSetOpenFormula (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hp⟩
  have hTarget := hΓ.insert hAll
  apply InternalSetTaitProvable.all_rule (p := p) (hΓ := hTarget) (hp := by simp)
  apply h.weaken (hTarget.shift.insert hp.syntacticFree)
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · simp
  · exact mem_insert.mpr (Or.inr
      (internalSetShiftSequent_mono (by intro r hr; exact mem_insert.mpr (Or.inr hr)) q hq))

/-- Existential introduction with a shared arbitrary native sequent. -/
theorem InternalSetTaitProvable.exs_intro_context {T Γ p t : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ)) :
    InternalSetTaitProvable T (insert (internalSetExs p) Γ) := by
  have hExs : IsInternalSetOpenFormula (internalSetExs p) :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hp⟩
  have hTarget := hΓ.insert hExs
  apply InternalSetTaitProvable.exs_rule (p := p) (hΓ := hTarget) (hp := by simp) (ht := ht)
  apply h.weaken (hTarget.insert (hp.syntacticSubst ht))
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · simp
  · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hq)))

/-- Universal introduction for an arbitrary native body. The premise uses
the checker's actual fresh-variable operation, not an external quotation. -/
theorem InternalSetTaitProvable.all_intro {T p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (h : InternalSetTaitProvable T ({internalSetSyntacticFree p} : V)) :
    InternalSetTaitProvable T ({internalSetAll p} : V) := by
  have hAll : IsInternalSetOpenFormula (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hp⟩
  have hΓ := isInternalSetSequent_singleton_iff.mpr hAll
  exact (h.weaken (hΓ.shift.insert hp.syntacticFree) (by simp)).all_rule hΓ (by simp)

/-- Existential introduction uses a valid native term and the literal
capture-avoiding substitution from the proof checker. -/
theorem InternalSetTaitProvable.exs_intro {T p t : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (h : InternalSetTaitProvable T ({internalSetSyntacticSubst t p} : V)) :
    InternalSetTaitProvable T ({internalSetExs p} : V) := by
  have hExs : IsInternalSetOpenFormula (internalSetExs p) :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hp⟩
  have hΓ := isInternalSetSequent_singleton_iff.mpr hExs
  exact (h.weaken (hΓ.insert (hp.syntacticSubst ht)) (by simp)).exs_rule hΓ (by simp) ht

/-- The native universal-instantiation sequent is derivable without any
theory axioms, including for internally nonstandard bodies and terms. -/
theorem internalSetTaitProvable_all_instance {T p t : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetAll p)) ({internalSetSyntacticSubst t p} : V)) := by
  have hAll : IsInternalSetOpenFormula (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hp⟩
  have hSub := hp.syntacticSubst ht
  let Γ : V := insert (internalSetNeg (internalSetAll p)) ({internalSetSyntacticSubst t p} : V)
  have hΓ : IsInternalSetSequent Γ :=
    (isInternalSetSequent_singleton_iff.mpr hSub).insert hAll.neg
  have hClosed : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst t (internalSetNeg p)) Γ) := by
    apply internalSetTaitProvable_closed (p := internalSetSyntacticSubst t p)
      (hΓ.insert (hp.neg.syntacticSubst ht))
    · simp [Γ]
    · rw [← internalSetSyntacticSubst_neg t hp]
      simp
  exact hClosed.exs_rule hΓ (by simp [Γ]) ht

/-- Universal elimination is a genuine cut with the native instantiation
sequent; it does not assume that the supplied proof has standard length. -/
theorem InternalSetTaitProvable.all_elim {T p t : V}
    (h : InternalSetTaitProvable T ({internalSetAll p} : V))
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T ({internalSetSyntacticSubst t p} : V) := by
  have hAll : IsInternalSetOpenFormula (internalSetAll p) :=
    isInternalSetSequent_singleton_iff.mp h.sequent
  have hΓ := isInternalSetSequent_singleton_iff.mpr (hp.syntacticSubst ht)
  exact (h.weaken (hΓ.insert hAll) (by simp)).cut
    (internalSetTaitProvable_all_instance hp ht) hΓ hAll

/-- Universal elimination also retains any surrounding native context. -/
theorem InternalSetTaitProvable.all_elim_context {T Γ p t : V}
    (h : InternalSetTaitProvable T (insert (internalSetAll p) Γ))
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro q hq; simp [hq])
  have hAll := h.sequent.2 (internalSetAll p) (by simp)
  let Δ : V := insert (internalSetSyntacticSubst t p) Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert (hp.syntacticSubst ht)
  have hPos : InternalSetTaitProvable T (insert (internalSetAll p) Δ) :=
    h.weaken (hΔ.insert hAll) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hq))))
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg (internalSetAll p)) Δ) :=
    (internalSetTaitProvable_all_instance (T := T) hp ht).weaken (hΔ.insert hAll.neg) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (mem_singleton_iff.mp hq)))))
  exact hPos.cut hNeg hΔ hAll

/-- Existential elimination into any native sequent. The case proof is
checked in the actual shifted eigenvariable context. -/
theorem InternalSetTaitProvable.exs_elim {T p Γ : V}
    (h : InternalSetTaitProvable T (insert (internalSetExs p) Γ))
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hΓ : IsInternalSetSequent Γ)
    (hCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticFree p)) (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T Γ := by
  have hExs : IsInternalSetOpenFormula (internalSetExs p) :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hp⟩
  let Δ : V := insert (internalSetNeg (internalSetExs p)) Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hExs.neg
  have hShift : internalSetShiftSequent Γ ⊆ internalSetShiftSequent Δ := by
    exact internalSetShiftSequent_mono (by intro q hq; exact mem_insert.mpr (Or.inr hq))
  have hPrem : InternalSetTaitProvable T
      (insert (internalSetSyntacticFree (internalSetNeg p)) (internalSetShiftSequent Δ)) := by
    rw [internalSetSyntacticFree_neg hp]
    apply hCase.weaken (hΔ.shift.insert hp.syntacticFree.neg)
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · exact mem_insert.mpr (Or.inr (hShift q hq))
  have hNeg : InternalSetTaitProvable T Δ :=
    hPrem.all_rule hΔ (by simp [Δ])
  exact h.cut hNeg hΓ hExs
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetExistentialTupleSubstitution -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Prepend a zero-context term to a native simultaneous substitution.
The graph is the existing bounded de Bruijn assignment prepend. -/
noncomputable def internalSetBoundCons (n t b : V) : V :=
  assignmentPrepend (internalSetTerms (ω : V) (0 : V)) n t b

instance internalSetBoundCons.definable :
    ℒₛₑₜ-function₃[V] internalSetBoundCons := by
  unfold internalSetBoundCons
  exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
    (Language.DefinableFunction.const (internalSetTerms (ω : V) (0 : V)))
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.projection 2)

theorem internalSetBoundCons_mem_function {n t b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetBoundCons n t b ∈ internalSetTerms (ω : V) (0 : V) ^ succ n :=
  (IsInternalAssignment.prepend ⟨hn, hb⟩ (mem_internalSetTerms.mpr ht)).2

theorem internalSetBoundCons_zero {n t b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    (internalSetBoundCons n t b) ‘ (0 : V) = t :=
  assignmentPrepend_zero ⟨hn, hb⟩ (mem_internalSetTerms.mpr ht)

theorem internalSetBoundCons_succ {n t b i : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hi : i ∈ n) :
    (internalSetBoundCons n t b) ‘ (succ i) = b ‘ i :=
  assignmentPrepend_succ ⟨hn, hb⟩ (mem_internalSetTerms.mpr ht) hi

/-- Fixed external tuple notation agrees literally with the native cons;
this does not identify arbitrary native naturals with external ones. -/
theorem internalSetBoundCons_quoteAssignment (n : ℕ) (t : V) (b : Fin n → V) :
    internalSetBoundCons (n : V) t
      (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b) =
      quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) (t :> b) := rfl

private theorem termSubst_zero_eq_self {t s : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetTermSubst (internalSetBoundSingletonMap s) internalSetFreeIdentityMap t = t := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · simp only [zero_def, not_mem_empty] at hi
  · rw [internalSetTermSubst_fvar, internalSetFreeIdentityMap_value hx]

private theorem termShift_zero_eq_self {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) : internalSetTermShift t = t := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, _hx, rfl⟩
  · simp only [zero_def, not_mem_empty] at hi
  · exact internalSetTermShift_fvar x


/-- Instantiating the body of a simultaneous substituted existential is
exactly simultaneous substitution by the cons tuple. The proof fuses
native substitution at independently chosen depths 1, 0 and 0. -/
theorem internalSetSyntacticSubst_substBody {n p b t : V}
    (hp : IsInternalSetFormula (ω : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticSubst t
        (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V) p) =
      internalSetSubst (ω : V) 0 (internalSetBoundCons n t b) internalSetFreeIdentityMap p := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hLift := internalSetBoundLift_mem_function hn zero_mem_ω hb
  have hShift := internalSetShiftMap_mem_function (internalSetFreeIdentityMap_mem_function (V := V))
  have hCompose : InternalSetSubstMapsComposeOn
      (ω : V) (succ n) (ω : V) (1 : V)
      (internalSetBoundLift (ω : V) 0 b)
      (internalSetShiftMap (ω : V) 0 internalSetFreeIdentityMap) ω
      (ω : V) 0 (internalSetBoundSingletonMap t) internalSetFreeIdentityMap ω
      0 (internalSetBoundCons n t b) internalSetFreeIdentityMap ω := by
    refine ⟨ofNat_mem_ω 1, zero_mem_ω, zero_mem_ω, ?_, ?_,
      internalSetBoundSingletonMap_mem_function ht, internalSetFreeIdentityMap_mem_function,
      internalSetBoundCons_mem_function hn hb ht, internalSetFreeIdentityMap_mem_function,
      subset_refl _, subset_refl _, subset_refl _, ?_, ?_⟩
    · simpa only [succ_zero_eq_one] using hLift
    · simpa only [succ_zero_eq_one] using hShift
    · intro i hi
      rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
      · rw [internalSetBoundLift_zero hn zero_mem_ω hb, internalSetTermSubst_bvar,
          internalSetBoundSingletonMap_value, internalSetBoundCons_zero hn hb ht]
      · have hjTerm : IsInternalSetTerm (ω : V) (0 : V) (b ‘ j) :=
          mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hj))
        rw [internalSetBoundLift_succ hn zero_mem_ω hb hj,
          termShift_zero_eq_self hjTerm, termSubst_zero_eq_self hjTerm,
          internalSetBoundCons_succ hn hb ht hj]
    · intro x hx
      rw [internalSetShiftMap_value internalSetFreeIdentityMap_mem_function hx,
        internalSetFreeIdentityMap_value hx, internalSetTermShift_fvar,
        internalSetTermSubst_fvar, internalSetFreeIdentityMap_value hx]
  change internalSetSubstAt (ω : V) 0 (internalSetBoundSingletonMap t) internalSetFreeIdentityMap 0
      (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V) p) =
    internalSetSubstAt (ω : V) 0 (internalSetBoundCons n t b) internalSetFreeIdentityMap 0 p
  apply internalSetSubstAt_comp (D₁ := (ω : V)) (D₂ := (ω : V)) (D₃ := (ω : V))
    hp (ofNat_mem_ω 1) zero_mem_ω zero_mem_ω
  rw [num_succ_def, cast_zero_def,
    internalSetSubstContextAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω]
  simpa only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero, succ_zero_eq_one] using hCompose

/-- Existential introduction after simultaneous substitution, with an
arbitrary native context and native body, term and tuple. -/
theorem InternalSetTaitProvable.exs_intro_subst {T Γ n p b t : V}
    (hp : IsInternalSetFormula (ω : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 (internalSetBoundCons n t b)
        internalSetFreeIdentityMap p) Γ)) :
    InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetExs p)) Γ) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hExs : IsInternalSetFormula (ω : V) n (internalSetExs p) :=
    isInternalSetFormula_exs_iff.mpr ⟨hn, hp⟩
  have hSub := hExs.subst zero_mem_ω hb internalSetFreeIdentityMap_mem_function
  have hEq : internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetExs p) =
      internalSetExs (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V) p) := by
    unfold internalSetSubst
    simpa only [succ_zero_eq_one] using internalSetSubstAt_exs (Y := (ω : V))
      (m := (0 : V)) (b := b) (f := internalSetFreeIdentityMap) (p := p) zero_mem_ω
  rw [hEq] at hSub ⊢
  have hBody := (isInternalSetFormula_exs_iff.mp hSub).2
  apply InternalSetTaitProvable.exs_intro_context
    (by simpa only [succ_zero_eq_one] using hBody) ht hΓ
  simpa only [internalSetSyntacticSubst_substBody hp hb ht] using h

/-- Convenience form for fixed external arity; the formula itself and
its native proof can still be internally nonstandard. -/
theorem InternalSetTaitProvable.exs_intro_subst_quote {T Γ p t : V} {n : ℕ} {b : Fin n → V}
    (hp : IsInternalSetFormula (ω : V) ((n + 1 : ℕ) : V) p)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i))
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T (insert (internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) (t :> b))
      internalSetFreeIdentityMap p) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b)
      internalSetFreeIdentityMap (internalSetExs p)) Γ) := by
  apply InternalSetTaitProvable.exs_intro_subst hp
    (quoteInternalAssignment_valid b (fun i ↦ mem_internalSetTerms.mpr (hb i))).2 ht hΓ
  exact h
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitClosedQuantifiers -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Opening a closed unary native body agrees with substitution of free
name zero. Agreement is needed only on its empty free-variable support. -/
theorem internalSetSyntacticFree_eq_subst_of_closed {p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) :
    internalSetSyntacticFree p = internalSetSyntacticSubst (internalSetFvar (0 : V)) p := by
  have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  apply internalSetSubst_eq_of_agree hp zero_mem_ω zero_mem_ω
    (internalSetBoundSingletonMap_mem_function ht) (internalSetBoundSingletonMap_mem_function ht)
    internalSetFreeShiftMap_mem_function internalSetFreeIdentityMap_mem_function
    (empty_subset _) (empty_subset _)
  · intro i _hi
    rfl
  · intro x hx
    exact (not_mem_empty hx).elim

/-- Every set of closed native sentences is fixed by free-name shifting;
finiteness is unnecessary for this set-theoretic identity. -/
theorem internalSetShiftSequent_eq_self_of_sentences {Γ : V}
    (hΓ : ∀ p ∈ Γ, IsInternalSetSentence p) : internalSetShiftSequent Γ = Γ := by
  ext q
  constructor
  · intro hq
    obtain ⟨p, hp, rfl⟩ := mem_internalSetShiftSequent.mp hq
    simpa only [internalSetSyntacticShift_eq_self_of_sentence (hΓ p hp)] using hp
  · intro hq
    exact mem_internalSetShiftSequent.mpr
      ⟨q, hq, (internalSetSyntacticShift_eq_self_of_sentence (hΓ q hq)).symm⟩

/-- Universal monotonicity for arbitrary closed unary native bodies.
The case proof is transported by actual instantiation, cut and the
checker's eigenvariable rule, not by semantic equivalence. -/
theorem InternalSetTaitProvable.all_congr_closed {T p q : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticFree p)) ({internalSetSyntacticFree q} : V))) :
    InternalSetTaitProvable T ({internalSetImp (internalSetAll p) (internalSetAll q)} : V) := by
  have hP : IsInternalSetFormula (ω : V) (1 : V) p := hp.mono_free (empty_subset _)
  have hQ : IsInternalSetFormula (ω : V) (1 : V) q := hq.mono_free (empty_subset _)
  have hAllP : IsInternalSetSentence (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hp⟩
  have hAllQ : IsInternalSetSentence (internalSetAll q) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hq⟩
  have hOpenP : IsInternalSetOpenFormula (internalSetAll p) := hAllP.mono_free (empty_subset _)
  have hOpenQ : IsInternalSetOpenFormula (internalSetAll q) := hAllQ.mono_free (empty_subset _)
  let Γ : V := insert (internalSetNeg (internalSetAll p)) ({internalSetAll q} : V)
  have hΓ : IsInternalSetSequent Γ :=
    (isInternalSetSequent_singleton_iff.mpr hOpenQ).insert hOpenP.neg
  have hShift : internalSetShiftSequent Γ = Γ := by
    apply internalSetShiftSequent_eq_self_of_sentences
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact hAllP.neg
    · exact (mem_singleton_iff.mp hr) ▸ hAllQ
  let Δ : V := insert (internalSetSyntacticFree q) Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hQ.syntacticFree
  have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have hInst : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetAll p)) ({internalSetSyntacticFree p} : V)) := by
    rw [internalSetSyntacticFree_eq_subst_of_closed hp]
    exact internalSetTaitProvable_all_instance hP ht
  have hPos : InternalSetTaitProvable T (insert (internalSetSyntacticFree p) Δ) :=
    hInst.weaken (hΔ.insert hP.syntacticFree) (by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · simp [Δ, Γ]
      · have hrp := mem_singleton_iff.mp hr
        subst r
        simp)
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticFree p)) Δ) :=
    h.weaken (hΔ.insert hP.syntacticFree.neg) (by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · simp
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (mem_singleton_iff.mp hr)))))
  have hCase : InternalSetTaitProvable T Δ := hPos.cut hNeg hΔ hP.syntacticFree
  have hPrem : InternalSetTaitProvable T
      (insert (internalSetSyntacticFree q) (internalSetShiftSequent Γ)) := by
    simpa only [hShift] using hCase
  exact (hPrem.all_rule hΓ (by simp [Γ])).imp_intro hOpenP

/-- Existential monotonicity follows from the universal construction by
native NNF duality, preserving the exact arbitrary native body codes. -/
theorem InternalSetTaitProvable.exs_congr_closed {T p q : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hq : IsInternalSetFormula (∅ : V) (1 : V) q)
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticFree p)) ({internalSetSyntacticFree q} : V))) :
    InternalSetTaitProvable T ({internalSetImp (internalSetExs p) (internalSetExs q)} : V) := by
  have hP : IsInternalSetFormula (ω : V) (1 : V) p := hp.mono_free (empty_subset _)
  have hQ : IsInternalSetFormula (ω : V) (1 : V) q := hq.mono_free (empty_subset _)
  have hDual : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticFree (internalSetNeg q)))
        ({internalSetSyntacticFree (internalSetNeg p)} : V)) := by
    rw [internalSetSyntacticFree_neg hq, internalSetNeg_neg hQ.syntacticFree,
      internalSetSyntacticFree_neg hp]
    have hSwap : insert (internalSetSyntacticFree q)
        ({internalSetNeg (internalSetSyntacticFree p)} : V) =
        insert (internalSetNeg (internalSetSyntacticFree p))
          ({internalSetSyntacticFree q} : V) := by
      ext r
      simp [or_comm]
    rw [hSwap]
    exact h
  have hAll := hDual.all_congr_closed hq.neg hp.neg
  have hExP : IsInternalSetOpenFormula (internalSetExs p) :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hP⟩
  have hExQ : IsInternalSetOpenFormula (internalSetExs q) :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hQ⟩
  have hA : IsInternalSetOpenFormula (internalSetAll (internalSetNeg q)) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hQ.neg⟩
  let Γ : V := insert (internalSetNeg (internalSetExs p)) ({internalSetExs q} : V)
  have hΓ : IsInternalSetSequent Γ :=
    (isInternalSetSequent_singleton_iff.mpr hExQ).insert hExP.neg
  have hAllOpen := isInternalSetSequent_singleton_iff.mp hAll.sequent
  have hEq : internalSetNeg
      (internalSetImp (internalSetAll (internalSetNeg q)) (internalSetAll (internalSetNeg p))) =
      internalSetAnd (internalSetAll (internalSetNeg q)) (internalSetExs p) := by
    rw [internalSetNeg_imp hA, internalSetNeg_all, internalSetNeg_neg hp]
  have hLeft : InternalSetTaitProvable T (insert (internalSetNeg
      (internalSetImp (internalSetAll (internalSetNeg q))
        (internalSetAll (internalSetNeg p)))) Γ) := by
    rw [hEq]
    have hIdQ : InternalSetTaitProvable T (insert (internalSetAll (internalSetNeg q)) Γ) :=
      internalSetTaitProvable_closed (p := internalSetExs q) (hΓ.insert hA) (by simp [Γ]) (by simp)
    have hIdP : InternalSetTaitProvable T (insert (internalSetExs p) Γ) :=
      internalSetTaitProvable_closed (p := internalSetExs p)
        (hΓ.insert hExP) (by simp) (by simp [Γ])
    exact hIdQ.and_intro_context hIdP
  have hRight := hAll.weaken (hΓ.insert hAllOpen) (by simp)
  exact (hRight.cut hLeft hΓ hAllOpen).imp_intro hExP
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitPatternInstantiation -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A native zero-context term has a native natural free-name index.
The index need not be the quotation of any external natural number. -/
theorem IsInternalSetTerm.exists_fvar_of_zero {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    ∃ i ∈ (ω : V), t = internalSetFvar i := by
  rcases ht.2 with ⟨i, hi, _he⟩ | h
  · exact (not_mem_empty (by simpa only [zero_def] using hi)).elim
  · exact h

/-- Singleton substitution on a fixed external pattern with arbitrary
native free-name codes. No standardness or injectivity of those codes is
required, unlike the natCode-only syntactic specialization. -/
theorem internalSetSyntacticSubst_quoteFormulaWithCode {ξ : Type*}
    (c : ξ → V) (hc : ∀ x, c x ∈ (ω : V))
    (t : Semiterm ℒₛₑₜ ξ 0) (φ : Semiformula ℒₛₑₜ ξ 1) :
    internalSetSyntacticSubst
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode c t)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (φ/[t]) := by
  have ht := IsInternalSetTerm.quoteTerm c hc t
  have hR : IsInternalSetRewQuotation (ω : V) (ω : V) (0 : V) c c
      (Rew.subst ![t]) (internalSetBoundSingletonMap
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode c t))
      internalSetFreeIdentityMap := by
    refine ⟨hc, internalSetBoundSingletonMap_mem_function ht,
      internalSetFreeIdentityMap_mem_function, ?_, ?_⟩
    · intro i
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst i
      simp only [Fin.val_zero, cast_zero_def, internalSetBoundSingletonMap_value,
        Rew.subst_bvar, Matrix.cons_val_zero]
    · intro i
      rw [internalSetFreeIdentityMap_value (hc i), Rew.subst_fvar, quoteSetTerm_fvar]
  exact internalSetSubst_quoteFormula c c (Rew.subst ![t]) zero_mem_ω hR φ

/-- Actual native universal elimination on a fixed external pattern.
Only the pattern is external; its native free indices may be nonstandard. -/
theorem InternalSetTaitProvable.all_elim_quote {ξ : Type*} {T : V}
    (c : ξ → V) (hc : ∀ x, c x ∈ (ω : V))
    {φ : Semiformula ℒₛₑₜ ξ 1}
    (h : InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀¹ φ))))
    (t : Semiterm ℒₛₑₜ ξ 0) :
    InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (φ/[t]))) := by
  rw [← internalSetSyntacticSubst_quoteFormulaWithCode c hc t φ]
  exact h.all_elim (IsInternalSetFormula.quoteFormula c hc φ)
    (IsInternalSetTerm.quoteTerm c hc t)

/-- Instantiate every binder of a fixed external-arity pattern using
actual native Tait universal elimination. The recursion is on the fixed
external arity, never on an allegedly standard native formula or proof. -/
theorem InternalSetTaitProvable.allClosure_elim_quote {ξ : Type*} {T : V}
    (c : ξ → V) (hc : ∀ x, c x ∈ (ω : V)) {n : ℕ}
    (φ : Semiformula ℒₛₑₜ ξ n) (u : Fin n → Semiterm ℒₛₑₜ ξ 0)
    (h : InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀¹* φ)))) :
    InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (φ ⇜ u))) := by
  induction n with
  | zero =>
      simpa only [allClosure_zero, Rewriting.subst, Rew.subst_zero,
        ReflectiveRewriting.id_app] using h
  | succ n ih =>
      have hRest := ih (∀¹ φ) (fun i ↦ u i.succ) h
      change InternalSetTaitProvable T
        (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode c
          (∀¹ ((Rew.subst (fun i : Fin n ↦ u i.succ)).q ▹ φ)))) at hRest
      have hLast := hRest.all_elim_quote c hc (u 0)
      have hComp : (Rew.subst ![u 0]).comp (Rew.subst (fun i : Fin n ↦ u i.succ)).q =
          Rew.subst u := by
        ext i
        · cases i using Fin.cases <;> simp [Rew.comp_app]
        · simp [Rew.comp_app]
      simpa only [Rewriting.subst, ← TransitiveRewriting.comp_app, hComp] using hLast
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitQuantifierCongruence -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Universal proof transport in an arbitrary native side context. The
case proof uses the checker's shifted eigenvariable context, so old free
names need not be absent or standard. -/
theorem InternalSetTaitProvable.all_congr_context {T Γ p q : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hq : IsInternalSetFormula (ω : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticFree p))
        (insert (internalSetSyntacticFree q) (internalSetShiftSequent Γ)))) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetAll p)) (insert (internalSetAll q) Γ)) := by
  have hAllP : IsInternalSetOpenFormula (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hp⟩
  have hAllQ : IsInternalSetOpenFormula (internalSetAll q) :=
    isInternalSetFormula_all_iff.mpr ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hq⟩
  let Δ : V := insert (internalSetNeg (internalSetAll p)) (insert (internalSetAll q) Γ)
  have hΔ : IsInternalSetSequent Δ := (hΓ.insert hAllQ).insert hAllP.neg
  let pShift : V := internalSetSubstAt (ω : V) (0 : V) ∅ internalSetFreeShiftMap (1 : V) p
  have hShiftAll : internalSetSyntacticShift (internalSetAll p) = internalSetAll pShift := by
    unfold internalSetSyntacticShift internalSetSubst
    rw [internalSetSubstAt_all zero_mem_ω]
    rfl
  have hPShift : IsInternalSetFormula (ω : V) (1 : V) pShift := by
    have hh := hAllP.syntacticShift
    rw [hShiftAll] at hh
    simpa only [succ_zero_eq_one] using (isInternalSetFormula_all_iff.mp hh).2
  have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have hInst : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetAll pShift)) ({internalSetSyntacticFree p} : V)) := by
    have hh := internalSetTaitProvable_all_instance (T := T) hPShift ht
    simpa only [pShift, internalSetSyntacticSubst_shiftBody_eq_free hp] using hh
  have hNegShift : internalSetNeg (internalSetAll pShift) ∈ internalSetShiftSequent Δ := by
    apply mem_internalSetShiftSequent.mpr
    refine ⟨internalSetNeg (internalSetAll p), by simp [Δ], ?_⟩
    rw [internalSetSyntacticShift_neg hAllP, hShiftAll]
  let Θ : V := insert (internalSetSyntacticFree q) (internalSetShiftSequent Δ)
  have hΘ : IsInternalSetSequent Θ := hΔ.shift.insert hq.syntacticFree
  have hPos : InternalSetTaitProvable T (insert (internalSetSyntacticFree p) Θ) :=
    hInst.weaken (hΘ.insert hp.syntacticFree) (by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hNegShift)))
      · exact mem_insert.mpr (Or.inl (mem_singleton_iff.mp hr)))
  have hΓΔ : Γ ⊆ Δ := by
    intro r hr
    exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hr)))
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticFree p)) Θ) :=
    h.weaken (hΘ.insert hp.syntacticFree.neg) (by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · simp
      · rcases mem_insert.mp hr with rfl | hr
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl rfl)))
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
            (internalSetShiftSequent_mono hΓΔ r hr)))))
  have hCase : InternalSetTaitProvable T Θ := hPos.cut hNeg hΘ hp.syntacticFree
  exact hCase.all_rule hΔ (by simp [Δ])

/-- Existential proof transport in the same arbitrary native context,
derived by NNF duality from universal transport. -/
theorem InternalSetTaitProvable.exs_congr_context {T Γ p q : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hq : IsInternalSetFormula (ω : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticFree p))
        (insert (internalSetSyntacticFree q) (internalSetShiftSequent Γ)))) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetExs p)) (insert (internalSetExs q) Γ)) := by
  have hDual : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticFree (internalSetNeg q)))
        (insert (internalSetSyntacticFree (internalSetNeg p)) (internalSetShiftSequent Γ))) := by
    rw [internalSetSyntacticFree_neg hq, internalSetNeg_neg hq.syntacticFree,
      internalSetSyntacticFree_neg hp]
    have hSwap : insert (internalSetSyntacticFree q)
        (insert (internalSetNeg (internalSetSyntacticFree p)) (internalSetShiftSequent Γ)) =
        insert (internalSetNeg (internalSetSyntacticFree p))
          (insert (internalSetSyntacticFree q) (internalSetShiftSequent Γ)) := by
      ext r
      simp [or_left_comm]
    rw [hSwap]
    exact h
  have hAll := hDual.all_congr_context hq.neg hp.neg hΓ
  have hEq : insert (internalSetNeg (internalSetAll (internalSetNeg q)))
        (insert (internalSetAll (internalSetNeg p)) Γ) =
      insert (internalSetNeg (internalSetExs p)) (insert (internalSetExs q) Γ) := by
    rw [internalSetNeg_all, internalSetNeg_neg hq, internalSetNeg_exs]
    ext r
    simp [or_left_comm]
  rw [hEq] at hAll
  exact hAll
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitExternalConsequences -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem quoteClosedTerm_emb {ξ : Type*} (freeCode : ξ → V) {n : ℕ}
    (t : ClosedSemiterm ℒₛₑₜ n) :
    SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode (Rew.emb t) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode (Empty.elim : Empty → V) t := by
  cases t with
  | bvar i => rfl
  | fvar x => exact Empty.elim x
  | func f _ => exact Empty.elim f

private theorem quoteSemisentence_emb {ξ : Type*} (freeCode : ξ → V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (Rewriting.emb φ) =
      SetSyntaxQuotation.quoteSetSemisentence (V := V) φ := by
  unfold SetSyntaxQuotation.quoteSetSemisentence
  induction φ with
  | rel r v =>
    cases r <;> simp only [Semiformula.coe_rel, quoteSetFormula_rel, quoteClosedTerm_emb]
  | nrel r v =>
    cases r <;> simp only [Semiformula.coe_nrel, quoteSetFormula_nrel, quoteClosedTerm_emb]
  | verum => rfl
  | falsum => rfl
  | and φ ψ ihφ ihψ =>
    change internalSetAnd _ _ = internalSetAnd _ _
    exact congrArg₂ internalSetAnd ihφ ihψ
  | or φ ψ ihφ ihψ =>
    change internalSetOr _ _ = internalSetOr _ _
    exact congrArg₂ internalSetOr ihφ ihψ
  | all φ ih =>
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (Rew.emb ▹ (∀¹ φ)) = internalSetAll _
    rw [Rewriting.app_all, Rew.q_emb]
    exact congrArg internalSetAll ih
  | exs φ ih =>
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (Rew.emb ▹ (∃¹ φ)) = internalSetExs _
    rw [Rewriting.app_exs, Rew.q_emb]
    exact congrArg internalSetExs ih

/-- Embedding a closed sentence among syntactic formulas introduces no
free-name leaves, so both existing quotation conventions agree literally. -/
@[simp] theorem SetSyntaxQuotation.quoteFormula_coe_sentence (σ : Sentence ℒₛₑₜ) :
    quoteFormula setFuncCode setRelCode (natCode (V := V)) (σ : Proposition ℒₛₑₜ) =
      quoteSetSentence (V := V) σ :=
  quoteSemisentence_emb natCode σ

/-- External sentence proofs yield native finite Tait proofs when every
external axiom has its quoted code in the supplied native axiom set.
This is a conditional quotation theorem, not an internal D1 assertion. -/
theorem internalSetTaitProvable_quoteSentence_of_provable {S : Theory ℒₛₑₜ} {T : V}
    (hCodes : ∀ σ ∈ S, SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ T)
    {σ : Sentence ℒₛₑₜ} (hσ : S ⊢ σ) :
    InternalSetTaitProvable T ({SetSyntaxQuotation.quoteSetSentence (V := V) σ} : V) := by
  obtain ⟨d⟩ := provable_iff_derivable2.mp hσ
  have hNative := internalSetTaitProvable_of_derivation2 (T := T) (fun τ hτ ↦ by
    simpa only [SetSyntaxQuotation.quoteFormula_coe_sentence] using hCodes τ hτ) d
  have hQuote : quoteInternalSetSequent (V := V) {(σ : Proposition ℒₛₑₜ)} =
      ({SetSyntaxQuotation.quoteSetSentence (V := V) σ} : V) := by
    have hIns : ({(σ : Proposition ℒₛₑₜ)} : Finset (Proposition ℒₛₑₜ)) =
        insert (σ : Proposition ℒₛₑₜ) ∅ := rfl
    rw [hIns]
    simpa only [SetSyntaxQuotation.quoteFormula_coe_sentence,
      quoteInternalSetSequent_empty, insert_empty_eq] using
      quoteInternalSetSequent_insert (V := V) (σ : Proposition ℒₛₑₜ) ∅
  simpa only [hQuote] using hNative

/-- Native Tait consistency implies external syntactic consistency under
the explicit axiom-code inclusion. No identification with a native ZF
recognizer, arithmetized consistency sentence, or provability operator is
implicit in this implication. -/
theorem consistent_of_internalSetTaitConsistent {S : Theory ℒₛₑₜ} {T : V}
    (hCodes : ∀ σ ∈ S, SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ T)
    (hCon : InternalSetTaitConsistent T) : Entailment.Consistent S := by
  apply Entailment.not_inconsistent_iff_consistent.mp
  intro hBad
  have hBot : S ⊢ (⊥ : Sentence ℒₛₑₜ) := Entailment.inconsistent_iff_provable_bot.mp hBad
  have hNative := internalSetTaitProvable_quoteSentence_of_provable hCodes hBot
  have hFalsum : SetSyntaxQuotation.quoteSetSentence (V := V) (⊥ : Sentence ℒₛₑₜ) =
      (internalSetFalsum : V) := by
    simp [SetSyntaxQuotation.quoteSetSentence, SetSyntaxQuotation.quoteSetSemisentence,
      internalSetFalsum]
  exact internalSetTaitConsistent_iff_not_provable_falsum.mp hCon (hFalsum ▸ hNative)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetExistentialTupleOpening -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Shift free names pointwise in a native zero-context tuple. Its domain
is unchanged, and need not be externally finite or standard. -/
noncomputable def internalSetFreeShiftTuple (b : V) : V :=
  internalSetTermSubstMap ∅ internalSetFreeShiftMap b

instance internalSetFreeShiftTuple.definable :
    ℒₛₑₜ-function₁[V] internalSetFreeShiftTuple := by
  unfold internalSetFreeShiftTuple
  exact Language.DefinableFunction₃.comp (F := internalSetTermSubstMap)
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.const (internalSetFreeShiftMap : V))
    (Language.DefinableFunction.projection 0)

theorem internalSetFreeShiftTuple_mem_function {b D : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ D) :
    internalSetFreeShiftTuple b ∈ internalSetTerms (ω : V) (0 : V) ^ D :=
  internalSetTermSubstMap_mem_function hb
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    internalSetFreeShiftMap_mem_function

theorem internalSetFreeShiftTuple_value {b D i : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ D) (hi : i ∈ D) :
    (internalSetFreeShiftTuple b) ‘ i = internalSetTermFreeShift (b ‘ i) :=
  internalSetTermSubstMap_value ((domain_eq_of_mem_function hb).symm ▸ hi)

private theorem function_ext_values {D A f g : V}
    (hf : f ∈ A ^ D) (hg : g ∈ A ^ D) (h : ∀ i ∈ D, f ‘ i = g ‘ i) : f = g := by
  have := IsFunction.of_mem hg
  apply function_ext hf hg
  intro i hi t _ht hit
  apply (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hg).symm ▸ hi)).mp
  exact (h i hi).symm.trans (value_eq_of_kpair_mem hf hit)

theorem internalSetFreeShiftTuple_quoteAssignment {n : ℕ} (b : Fin n → V)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i)) :
    internalSetFreeShiftTuple (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b) =
      quoteInternalAssignment (internalSetTerms (ω : V) (0 : V))
        (fun i ↦ internalSetTermFreeShift (b i)) := by
  have hB := (quoteInternalAssignment_valid b (fun i ↦ mem_internalSetTerms.mpr (hb i))).2
  have hShift : ∀ i, internalSetTermFreeShift (b i) ∈ internalSetTerms (ω : V) (0 : V) :=
    fun i ↦ mem_internalSetTerms.mpr (hb i).termFreeShift
  apply function_ext_values (internalSetFreeShiftTuple_mem_function hB)
    (quoteInternalAssignment_valid _ hShift).2
  intro i hi
  obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
  rw [internalSetFreeShiftTuple_value hB hi]
  change internalSetTermFreeShift
      ((quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b) ‘
        (SetSyntaxQuotation.natCode (j : ℕ))) =
    (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V))
      (fun i ↦ internalSetTermFreeShift (b i))) ‘ (SetSyntaxQuotation.natCode (j : ℕ))
  rw [quoteInternalAssignment_value b (fun i ↦ mem_internalSetTerms.mpr (hb i)) j,
    quoteInternalAssignment_value _ hShift j]

/-- A binder is opened as fresh free name zero, while all old tuple
entries are shifted to avoid capturing that name. -/
noncomputable def internalSetEigenTuple (n b : V) : V :=
  internalSetBoundCons n (internalSetFvar (0 : V)) (internalSetFreeShiftTuple b)

instance internalSetEigenTuple.definable :
    ℒₛₑₜ-function₂[V] internalSetEigenTuple := by
  unfold internalSetEigenTuple
  zdef

private theorem fresh_term : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩

theorem internalSetEigenTuple_mem_function {n b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetEigenTuple n b ∈ internalSetTerms (ω : V) (0 : V) ^ succ n :=
  internalSetBoundCons_mem_function hn (internalSetFreeShiftTuple_mem_function hb) fresh_term

theorem internalSetEigenTuple_zero {n b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    (internalSetEigenTuple n b) ‘ (0 : V) = internalSetFvar (0 : V) :=
  internalSetBoundCons_zero hn (internalSetFreeShiftTuple_mem_function hb) fresh_term

theorem internalSetEigenTuple_succ {n b i : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hi : i ∈ n) :
    (internalSetEigenTuple n b) ‘ (succ i) = internalSetTermFreeShift (b ‘ i) := by
  rw [internalSetEigenTuple, internalSetBoundCons_succ hn
    (internalSetFreeShiftTuple_mem_function hb) fresh_term hi,
    internalSetFreeShiftTuple_value hb hi]

theorem internalSetEigenTuple_quoteAssignment {n : ℕ} (b : Fin n → V)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i)) :
    internalSetEigenTuple (n : V) (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b) =
      quoteInternalAssignment (internalSetTerms (ω : V) (0 : V))
        (internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (b i)) := by
  rw [internalSetEigenTuple, internalSetFreeShiftTuple_quoteAssignment b hb,
    internalSetBoundCons_quoteAssignment]

/-- The generic binder-opening action agrees with the eigenvariable
tuple, on every native zero or successor index. -/
theorem internalSetOpenedBoundMap_eq_eigenTuple {n b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetOpenedBoundMap b = internalSetEigenTuple n b := by
  apply function_ext_values (internalSetOpenedBoundMap_mem_function hn hb)
    (internalSetEigenTuple_mem_function hn hb)
  intro i hi
  rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
  · rw [internalSetOpenedBoundMap_zero hn hb, internalSetEigenTuple_zero hn hb]
  · rw [internalSetOpenedBoundMap_succ hn hb hj, internalSetEigenTuple_succ hn hb hj]

theorem internalSetBoundSingletonMap_eq_quoteAssignment {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetBoundSingletonMap t =
      quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) ![t] := by
  have hb : ∀ i : Fin 1, (![t] : Fin 1 → V) i ∈ internalSetTerms (ω : V) (0 : V) := by
    intro i
    simpa only [Fin.eq_zero i, Matrix.cons_val_zero] using mem_internalSetTerms.mpr ht
  apply function_ext_values (internalSetBoundSingletonMap_mem_function ht)
    (quoteInternalAssignment_valid ![t] hb).2
  intro i hi
  have hi0 : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
  subst i
  rw [internalSetBoundSingletonMap_value]
  exact (quoteInternalAssignment_value ![t] hb (0 : Fin 1)).symm

/-- Scalar substitution is represented by the canonical one-entry
tuple, even when the native term or formula is internally nonstandard. -/
theorem internalSetSyntacticSubst_eq_quoteAssignment {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (p : V) :
    internalSetSyntacticSubst t p = internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) ![t])
      internalSetFreeIdentityMap p := by
  rw [internalSetSyntacticSubst, internalSetBoundSingletonMap_eq_quoteAssignment ht]

/-- Raw existential construction commutes with substitution at depth zero. -/
theorem internalSetSubst_exs (Y m b f p : V) :
    internalSetSubst Y m b f (internalSetExs p) =
      internalSetExs (internalSetSubstAt Y m b f (1 : V) p) := by
  unfold internalSetSubst
  simpa only [succ_zero_eq_one] using
    internalSetSubstAt_exs (Y := Y) (m := m) (b := b) (f := f) (p := p) zero_mem_ω

/-- For a closed-free native body, opening a substituted binder is
exactly substitution by the eigenvariable tuple with the identity free
map. This support-based identity avoids repeatedly nested raw actions. -/
theorem internalSetSyntacticFree_substBody_of_closed {n p b : V}
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetSyntacticFree
      (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V) p) =
      internalSetSubst (ω : V) 0 (internalSetEigenTuple n b) internalSetFreeIdentityMap p := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  rw [internalSetSyntacticFree_substBody (hp.mono_free (empty_subset (ω : V))) hb
    internalSetFreeIdentityMap_mem_function, internalSetOpenedBoundMap_eq_eigenTuple hn hb]
  apply internalSetSubst_eq_of_agree hp zero_mem_ω zero_mem_ω
    (internalSetEigenTuple_mem_function hn hb) (internalSetEigenTuple_mem_function hn hb)
    (internalSetOpenedFreeMap_mem_function internalSetFreeIdentityMap_mem_function)
    internalSetFreeIdentityMap_mem_function (empty_subset _) (empty_subset _)
  · intro i _hi
    rfl
  · intro x hx
    exact (not_mem_empty hx).elim

/-- Fixed external tuple notation for the same native opening identity;
only the tuple arity is external, never the body or its binder depth. -/
theorem internalSetSyntacticFree_substBody_quote {n : ℕ} {p : V} (b : Fin n → V)
    (hp : IsInternalSetFormula (∅ : V) ((n + 1 : ℕ) : V) p)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i)) :
    internalSetSyntacticFree (internalSetSubstAt (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b)
      internalSetFreeIdentityMap (1 : V) p) =
      internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V))
          (internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (b i)))
        internalSetFreeIdentityMap p := by
  rw [internalSetSyntacticFree_substBody_of_closed (n := (n : V))
    (by simpa only [num_succ_def] using hp)
    (quoteInternalAssignment_valid b (fun i ↦ mem_internalSetTerms.mpr (hb i))).2,
    internalSetEigenTuple_quoteAssignment b hb]

/-- Free-name shifting of a substituted closed-free native body is the
same as shifting its tuple pointwise. Composition uses only the native
source support, which has no free names. -/
theorem internalSetSyntacticShift_subst_closed {n p b : V}
    (hp : IsInternalSetFormula (∅ : V) n p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetSyntacticShift (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p) =
      internalSetSubst (ω : V) 0 (internalSetFreeShiftTuple b) internalSetFreeIdentityMap p := by
  have hCompose : InternalSetSubstMapsComposeOn
      (∅ : V) n (ω : V) 0 b internalSetFreeIdentityMap ω
      (ω : V) 0 ∅ internalSetFreeShiftMap ω
      0 (internalSetFreeShiftTuple b) internalSetFreeIdentityMap ω := by
    refine ⟨zero_mem_ω, zero_mem_ω, zero_mem_ω, hb, internalSetFreeIdentityMap_mem_function,
      (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2,
      internalSetFreeShiftMap_mem_function, internalSetFreeShiftTuple_mem_function hb,
      internalSetFreeIdentityMap_mem_function, empty_subset _, subset_refl _,
      empty_subset _, ?_, ?_⟩
    · intro i hi
      exact (internalSetFreeShiftTuple_value hb hi).symm
    · intro x hx
      exact (not_mem_empty hx).elim
  exact internalSetSubst_comp hp hCompose

/-- Fixed tuple notation for the same general free-shift fusion. -/
theorem internalSetSyntacticShift_subst_quote {n : ℕ} {p : V} (b : Fin n → V)
    (hp : IsInternalSetFormula (∅ : V) (n : V) p)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i)) :
    internalSetSyntacticShift (internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b)
      internalSetFreeIdentityMap p) =
      internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V))
          (fun i ↦ internalSetTermFreeShift (b i))) internalSetFreeIdentityMap p := by
  rw [internalSetSyntacticShift_subst_closed hp
    (quoteInternalAssignment_valid b (fun i ↦ mem_internalSetTerms.mpr (hb i))).2,
    internalSetFreeShiftTuple_quoteAssignment b hb]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetUnivClosure -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "qf" => SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
  SetSyntaxQuotation.setRelCode (SetSyntaxQuotation.natCode (V := V))

/-- Close exactly the least native free-name context. Choosing a larger
bound would add vacuous quantifiers and would not agree literally with the
existing external universal-closure syntax. -/
def IsInternalSetUnivClosure (q p : V) : Prop :=
  ∃ k, IsInternalSetLeastFreeBound (0 : V) p k ∧
    q = internalSetAllClosure (internalSetFreeClosureBody p k) k

/-- One fixed formula for native universal closure, not a family indexed
by external formulas or an arbitrary model-specific syntax predicate. -/
def IsInternalSetUnivClosure.dfn : Semisentence ℒₛₑₜ 2 := f“q p.
  ∃ e k t, !(SetCodeExpr.empty.name) e ∧
    !IsInternalSetLeastFreeBound.dfn e p k ∧
    !internalSetFreeClosureBody.dfn t p k ∧ !IsInternalSetAllClosure.dfn q t k”

instance IsInternalSetUnivClosure.defined :
    ℒₛₑₜ-relation[V] IsInternalSetUnivClosure via IsInternalSetUnivClosure.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hEval : V ⊧/v IsInternalSetUnivClosure.dfn ↔
      ∃ k, IsInternalSetLeastFreeBound (0 : V) (v 1) k ∧ k ∈ (ω : V) ∧
        v 0 = internalSetAllClosure (internalSetFreeClosureBody (v 1) k) k := by
    simp [IsInternalSetUnivClosure.dfn, IsInternalSetAllClosure, SetCodeExpr.value, zero_def]
  rw [hEval]
  constructor
  · rintro ⟨k, hk, _, hq⟩
    exact ⟨k, hk, hq⟩
  · rintro ⟨k, hk, hq⟩
    exact ⟨k, hk, hk.1, hq⟩

instance IsInternalSetUnivClosure.definable :
    ℒₛₑₜ-relation[V] IsInternalSetUnivClosure :=
  IsInternalSetUnivClosure.defined.to_definable

theorem IsInternalSetUnivClosure.unique {q r p : V}
    (hq : IsInternalSetUnivClosure q p) (hr : IsInternalSetUnivClosure r p) : q = r := by
  obtain ⟨k, hk, rfl⟩ := hq
  obtain ⟨l, hl, rfl⟩ := hr
  rw [hk.unique hl]

/-- A native universal closure is a sentence, for all native codes and
internally finite contexts, not merely for quotations of external syntax. -/
theorem IsInternalSetUnivClosure.sentence {q p : V}
    (hq : IsInternalSetUnivClosure q p) : IsInternalSetSentence q := by
  obtain ⟨k, hk, rfl⟩ := hq
  exact (hk.2.1.freeClosureBody hk.1).allClosure

theorem IsInternalSetFormula.existsUnique_univClosure {p : V}
    (hp : IsInternalSetFormula (ω : V) (0 : V) p) :
    ∃! q, IsInternalSetUnivClosure q p := by
  obtain ⟨k, hk, _⟩ := hp.existsUnique_leastFreeBound
  refine ⟨internalSetAllClosure (internalSetFreeClosureBody p k) k,
    ⟨k, hk, rfl⟩, ?_⟩
  intro q hq
  exact hq.unique ⟨k, hk, rfl⟩

/-- Closing a sufficient finite free-name context agrees with fixitr.
Compatibility is required only on names occurring in the formula; unused
natural names do not have to belong to the finite native context. -/
theorem internalSetFreeClosureBody_quoteFormula (φ : Proposition ℒₛₑₜ)
    (k : ℕ) (hφ : φ.fvSup ≤ k) :
    internalSetFreeClosureBody (qf φ) (k : V) = qf (Rew.fixitr 0 k ▹ φ) := by
  have hSupport (i : ℕ) (hi : i ∈ φ.freeVariables) : i < k :=
    (φ.fvSup_le_iff k).mp hφ i hi
  have hR : IsInternalSetRewQuotationOn φ.freeVariables (k : V) (∅ : V) (k : V)
      SetSyntaxQuotation.natCode SetSyntaxQuotation.natCode
      (Rew.fixitr 0 k : SyntacticRew ℒₛₑₜ 0 (0 + k))
      (∅ : V) (internalSetFreeClosureMap (k : V)) := by
    refine ⟨?_, (IsInternalAssignment.empty (internalSetTerms (∅ : V) (k : V))).2,
      internalSetFreeClosureMap_mem_function (ofNat_mem_ω k), ?_, ?_⟩
    · intro i hi
      exact (SetSyntaxQuotation.natCode_mem_iff i k).mpr (hSupport i hi)
    · intro i
      exact Fin.elim0 i
    · intro i hi
      have hiCast : (i : V) ∈ (k : V) :=
        (SetSyntaxQuotation.natCode_mem_iff i k).mpr (hSupport i hi)
      change (internalSetFreeClosureMap (k : V)) ‘ (i : V) = _
      rw [internalSetFreeClosureMap_value hiCast]
      simp [Rew.fixitr_fvar, hSupport i hi, internalSetBvar]
  exact internalSetSubst_quoteFormula_on _ _ (Rew.fixitr 0 k)
    (ofNat_mem_ω k) hR φ (by rfl)

/-- Literal quotation compatibility with the repository's universal closure. -/
theorem IsInternalSetUnivClosure.quoteFormula (φ : Proposition ℒₛₑₜ) :
    IsInternalSetUnivClosure (SetSyntaxQuotation.quoteSetSentence (V := V) φ.univCl) (qf φ) := by
  refine ⟨(φ.fvSup : V), isInternalSetLeastFreeBound_quoteFormula φ, ?_⟩
  rw [internalSetFreeClosureBody_quoteFormula φ φ.fvSup le_rfl]
  have hClose := internalSetAllClosure_quoteFormula (SetSyntaxQuotation.natCode (V := V))
    (Rew.fixitr 0 φ.fvSup ▹ φ)
  simp only [Nat.zero_add] at hClose
  rw [hClose]
  change SetSyntaxQuotation.quoteSetSentence (V := V) φ.univCl = qf φ.univCl'
  rw [← Semiformula.coe_univCl_eq_univCl', SetSyntaxQuotation.quoteFormula_coe_sentence]

theorem isInternalSetUnivClosure_quoteFormula_iff (φ : Proposition ℒₛₑₜ) (q : V) :
    IsInternalSetUnivClosure q (qf φ) ↔
      q = SetSyntaxQuotation.quoteSetSentence (V := V) φ.univCl := by
  constructor
  · intro hq
    exact hq.unique (IsInternalSetUnivClosure.quoteFormula φ)
  · rintro rfl
    exact IsInternalSetUnivClosure.quoteFormula φ
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetQuantifierTupleRules -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Simultaneous substitution commutes with the universal constructor.
This is a raw syntactic identity, not an evaluation equivalence. -/
theorem internalSetSubst_all (Y m b f p : V) :
    internalSetSubst Y m b f (internalSetAll p) =
      internalSetAll (internalSetSubstAt Y m b f (1 : V) p) := by
  unfold internalSetSubst
  simpa only [succ_zero_eq_one] using
    internalSetSubstAt_all (Y := Y) (m := m) (b := b) (f := f) (p := p) zero_mem_ω

/-- Universal introduction after a simultaneous substitution. The
premise uses the actual opened bound and free maps; all syntax, maps,
contexts, and proof lengths may be internally nonstandard. -/
theorem InternalSetTaitProvable.all_intro_subst {T Γ n p b f : V}
    (hp : IsInternalSetFormula (ω : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V))
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b)
        (internalSetOpenedFreeMap f) p) (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 b f (internalSetAll p)) Γ) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hAll : IsInternalSetFormula (ω : V) n (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨hn, hp⟩
  have hSub := hAll.subst zero_mem_ω hb hf
  rw [internalSetSubst_all] at hSub ⊢
  have hBody := (isInternalSetFormula_all_iff.mp hSub).2
  apply InternalSetTaitProvable.all_intro_context
    (by simpa only [succ_zero_eq_one] using hBody) hΓ
  simpa only [internalSetSyntacticFree_substBody hp hb hf] using h

/-- Universal elimination substitutes an arbitrary native term in the
first position of the original simultaneous substitution tuple. -/
theorem InternalSetTaitProvable.all_elim_subst {T Γ n p b t : V}
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetAll p)) Γ))
    (hp : IsInternalSetFormula (ω : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 (internalSetBoundCons n t b)
        internalSetFreeIdentityMap p) Γ) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hAll : IsInternalSetFormula (ω : V) n (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨hn, hp⟩
  have hSub := hAll.subst zero_mem_ω hb internalSetFreeIdentityMap_mem_function
  rw [internalSetSubst_all] at hSub h
  have hBody := (isInternalSetFormula_all_iff.mp hSub).2
  have hInst := h.all_elim_context
    (by simpa only [succ_zero_eq_one] using hBody) ht
  simpa only [internalSetSyntacticSubst_substBody hp hb ht] using hInst

/-- Existential elimination after simultaneous substitution. The case
proof retains the entire shifted native context and uses both opened
maps, including the action on pre-existing free names. -/
theorem InternalSetTaitProvable.exs_elim_subst {T Γ n p b f : V}
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 b f (internalSetExs p)) Γ))
    (hp : IsInternalSetFormula (ω : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V))
    (hΓ : IsInternalSetSequent Γ)
    (hCase : InternalSetTaitProvable T (insert (internalSetNeg
      (internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b)
        (internalSetOpenedFreeMap f) p)) (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T Γ := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hExs : IsInternalSetFormula (ω : V) n (internalSetExs p) :=
    isInternalSetFormula_exs_iff.mpr ⟨hn, hp⟩
  have hSub := hExs.subst zero_mem_ω hb hf
  rw [internalSetSubst_exs] at hSub h
  have hBody := (isInternalSetFormula_exs_iff.mp hSub).2
  apply h.exs_elim (by simpa only [succ_zero_eq_one] using hBody) hΓ
  simpa only [internalSetSyntacticFree_substBody hp hb hf] using hCase

/-- A closed-free body permits the opened free map to be replaced by
the identity. The bound action is the native eigenvariable tuple. -/
theorem InternalSetTaitProvable.all_intro_subst_closed {T Γ n p b : V}
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 (internalSetEigenTuple n b) internalSetFreeIdentityMap p)
      (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetAll p)) Γ) := by
  apply InternalSetTaitProvable.all_intro_subst (hp.mono_free (empty_subset _)) hb
    internalSetFreeIdentityMap_mem_function hΓ
  rw [← internalSetSyntacticFree_substBody (hp.mono_free (empty_subset _)) hb
    internalSetFreeIdentityMap_mem_function, internalSetSyntacticFree_substBody_of_closed hp hb]
  exact h

/-- The closed-free existential case rule has the same literal
eigenvariable tuple as the corresponding universal introduction. -/
theorem InternalSetTaitProvable.exs_elim_subst_closed {T Γ n p b : V}
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetExs p)) Γ))
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hΓ : IsInternalSetSequent Γ)
    (hCase : InternalSetTaitProvable T (insert (internalSetNeg
      (internalSetSubst (ω : V) 0 (internalSetEigenTuple n b) internalSetFreeIdentityMap p))
      (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T Γ := by
  apply h.exs_elim_subst (hp.mono_free (empty_subset _)) hb
    internalSetFreeIdentityMap_mem_function hΓ
  rw [← internalSetSyntacticFree_substBody (hp.mono_free (empty_subset _)) hb
    internalSetFreeIdentityMap_mem_function, internalSetSyntacticFree_substBody_of_closed hp hb]
  exact hCase

/-- Fixed external tuple notation for universal introduction. Only the
tuple arity is external; the body, terms, and derivation remain native. -/
theorem InternalSetTaitProvable.all_intro_subst_quote {T Γ p : V} {n : ℕ} {b : Fin n → V}
    (hp : IsInternalSetFormula (∅ : V) ((n + 1 : ℕ) : V) p)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i))
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V))
          (internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (b i)))
        internalSetFreeIdentityMap p) (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b)
        internalSetFreeIdentityMap (internalSetAll p)) Γ) := by
  apply InternalSetTaitProvable.all_intro_subst_closed
    (by simpa only [num_succ_def] using hp)
    (quoteInternalAssignment_valid b (fun i ↦ mem_internalSetTerms.mpr (hb i))).2 hΓ
  simpa only [internalSetEigenTuple_quoteAssignment b hb] using h

/-- Fixed external tuple notation for native universal elimination. -/
theorem InternalSetTaitProvable.all_elim_subst_quote {T Γ p t : V} {n : ℕ} {b : Fin n → V}
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b)
        internalSetFreeIdentityMap (internalSetAll p)) Γ))
    (hp : IsInternalSetFormula (ω : V) ((n + 1 : ℕ) : V) p)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i))
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) (t :> b))
        internalSetFreeIdentityMap p) Γ) := by
  have hInst := h.all_elim_subst
    (by simpa only [num_succ_def] using hp)
    (quoteInternalAssignment_valid b (fun i ↦ mem_internalSetTerms.mpr (hb i))).2 ht
  simpa only [internalSetBoundCons_quoteAssignment] using hInst

/-- Fixed external tuple notation for existential elimination with an
explicitly shifted native surrounding context. -/
theorem InternalSetTaitProvable.exs_elim_subst_quote {T Γ p : V} {n : ℕ} {b : Fin n → V}
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b)
        internalSetFreeIdentityMap (internalSetExs p)) Γ))
    (hp : IsInternalSetFormula (∅ : V) ((n + 1 : ℕ) : V) p)
    (hb : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i))
    (hΓ : IsInternalSetSequent Γ)
    (hCase : InternalSetTaitProvable T (insert (internalSetNeg
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V))
          (internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (b i)))
        internalSetFreeIdentityMap p)) (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T Γ := by
  apply h.exs_elim_subst_closed
    (by simpa only [num_succ_def] using hp)
    (quoteInternalAssignment_valid b (fun i ↦ mem_internalSetTerms.mpr (hb i))).2 hΓ
  simpa only [internalSetEigenTuple_quoteAssignment b hb] using hCase
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetAxiomSchemas -/

namespace FFL.FirstOrder.SetTheory
section
/-- Exact separation matrix, before closing its free natural names. -/
def separationTemplate : InternalSetFormulaTemplate 1 0 :=
  .all (.exs (.all (.iff (.rel .mem 0 1)
    (.and (.rel .mem 0 2) (.hole ![0])))))

/-- Exact replacement matrix. In particular the functionality premise
is global (∀ x, ∃! y), as in Axiom.replacementSchema, not restricted to X. -/
def replacementTemplate : InternalSetFormulaTemplate 2 0 :=
  .imp
    (.all (.exs (.and (.hole ![1, 0])
      (.all (.imp (.hole ![2, 0]) (.rel .eq 0 1))))))
    (.all (.exs (.all (.iff (.rel .mem 0 1)
      (.exs (.and (.rel .mem 0 3) (.hole ![0, 1])))))))

def internalSetSeparationMatrix.dfn : Semisentence ℒₛₑₜ 2 := separationTemplate.dfn
def internalSetReplacementMatrix.dfn : Semisentence ℒₛₑₜ 2 := replacementTemplate.dfn

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def internalSetSeparationMatrix (p : V) : V := separationTemplate.nativeValue p
noncomputable def internalSetReplacementMatrix (p : V) : V := replacementTemplate.nativeValue p

instance internalSetSeparationMatrix.defined :
    ℒₛₑₜ-function₁[V] internalSetSeparationMatrix via internalSetSeparationMatrix.dfn :=
  InternalSetFormulaTemplate.defined separationTemplate

instance internalSetReplacementMatrix.defined :
    ℒₛₑₜ-function₁[V] internalSetReplacementMatrix via internalSetReplacementMatrix.dfn :=
  InternalSetFormulaTemplate.defined replacementTemplate

instance internalSetSeparationMatrix.definable :
    ℒₛₑₜ-function₁[V] internalSetSeparationMatrix :=
  internalSetSeparationMatrix.defined.to_definable

instance internalSetReplacementMatrix.definable :
    ℒₛₑₜ-function₁[V] internalSetReplacementMatrix :=
  internalSetReplacementMatrix.defined.to_definable

theorem IsInternalSetFormula.separationMatrix {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    IsInternalSetFormula (ω : V) (0 : V) (internalSetSeparationMatrix p) :=
  separationTemplate.formula hp

theorem IsInternalSetFormula.replacementMatrix {p : V}
    (hp : IsInternalSetFormula (ω : V) (2 : V) p) :
    IsInternalSetFormula (ω : V) (0 : V) (internalSetReplacementMatrix p) :=
  replacementTemplate.formula hp

/-- An actual native schema instance. The source formula is a native set,
not an element of an external enumeration of Lean syntax. -/
def IsInternalSetSeparationAxiom (q : V) : Prop :=
  ∃ p, IsInternalSetFormula (ω : V) (1 : V) p ∧
    IsInternalSetUnivClosure q (internalSetSeparationMatrix p)

def IsInternalSetReplacementAxiom (q : V) : Prop :=
  ∃ p, IsInternalSetFormula (ω : V) (2 : V) p ∧
    IsInternalSetUnivClosure q (internalSetReplacementMatrix p)

def IsInternalSetSeparationAxiom.dfn : Semisentence ℒₛₑₜ 1 := f“q.
  ∃ p m, !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat 1).name)) p ∧
    !internalSetSeparationMatrix.dfn m p ∧ !IsInternalSetUnivClosure.dfn q m”

def IsInternalSetReplacementAxiom.dfn : Semisentence ℒₛₑₜ 1 := f“q.
  ∃ p m, !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat 2).name)) p ∧
    !internalSetReplacementMatrix.dfn m p ∧ !IsInternalSetUnivClosure.dfn q m”

instance IsInternalSetSeparationAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetSeparationAxiom via IsInternalSetSeparationAxiom.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetSeparationAxiom.dfn, IsInternalSetSeparationAxiom]⟩

instance IsInternalSetReplacementAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetReplacementAxiom via IsInternalSetReplacementAxiom.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetReplacementAxiom.dfn, IsInternalSetReplacementAxiom]⟩

instance IsInternalSetSeparationAxiom.definable :
    ℒₛₑₜ-predicate[V] IsInternalSetSeparationAxiom :=
  IsInternalSetSeparationAxiom.defined.to_definable

instance IsInternalSetReplacementAxiom.definable :
    ℒₛₑₜ-predicate[V] IsInternalSetReplacementAxiom :=
  IsInternalSetReplacementAxiom.defined.to_definable

theorem IsInternalSetSeparationAxiom.sentence {q : V}
    (hq : IsInternalSetSeparationAxiom q) : IsInternalSetSentence q := hq.choose_spec.2.sentence

theorem IsInternalSetReplacementAxiom.sentence {q : V}
    (hq : IsInternalSetReplacementAxiom q) : IsInternalSetSentence q := hq.choose_spec.2.sentence

def IsInternalSetZFAxiom (q : V) : Prop :=
  IsInternalSetFixedZFAxiom q ∨ IsInternalSetSeparationAxiom q ∨ IsInternalSetReplacementAxiom q

def IsInternalSetZFCAxiom (q : V) : Prop :=
  IsInternalSetFixedZFCAxiom q ∨ IsInternalSetSeparationAxiom q ∨ IsInternalSetReplacementAxiom q

def IsInternalSetZFAxiom.dfn : Semisentence ℒₛₑₜ 1 := f“q.
  !IsInternalSetFixedZFAxiom.dfn q ∨ !IsInternalSetSeparationAxiom.dfn q ∨
    !IsInternalSetReplacementAxiom.dfn q”

def IsInternalSetZFCAxiom.dfn : Semisentence ℒₛₑₜ 1 := f“q.
  !IsInternalSetFixedZFCAxiom.dfn q ∨ !IsInternalSetSeparationAxiom.dfn q ∨
    !IsInternalSetReplacementAxiom.dfn q”

instance IsInternalSetZFAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetZFAxiom via IsInternalSetZFAxiom.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetZFAxiom.dfn, IsInternalSetZFAxiom]⟩

instance IsInternalSetZFCAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetZFCAxiom via IsInternalSetZFCAxiom.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetZFCAxiom.dfn, IsInternalSetZFCAxiom]⟩

instance IsInternalSetZFAxiom.definable : ℒₛₑₜ-predicate[V] IsInternalSetZFAxiom :=
  IsInternalSetZFAxiom.defined.to_definable

instance IsInternalSetZFCAxiom.definable : ℒₛₑₜ-predicate[V] IsInternalSetZFCAxiom :=
  IsInternalSetZFCAxiom.defined.to_definable

theorem IsInternalSetZFAxiom.sentence {q : V} (hq : IsInternalSetZFAxiom q) :
    IsInternalSetSentence q := hq.elim (·.sentence) (fun h ↦ h.elim (·.sentence) (·.sentence))

theorem IsInternalSetZFCAxiom.sentence {q : V} (hq : IsInternalSetZFCAxiom q) :
    IsInternalSetSentence q := hq.elim (·.sentence) (fun h ↦ h.elim (·.sentence) (·.sentence))

theorem IsInternalSetZFAxiom.to_zfc {q : V} (hq : IsInternalSetZFAxiom q) :
    IsInternalSetZFCAxiom q := hq.elim (fun h ↦ Or.inl h.to_zfc) Or.inr

theorem IsInternalSetFormula.exists_separationAxiom {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    ∃ q, IsInternalSetUnivClosure q (internalSetSeparationMatrix p) ∧
      IsInternalSetSeparationAxiom q := by
  obtain ⟨q, hq, _⟩ := hp.separationMatrix.existsUnique_univClosure
  exact ⟨q, hq, p, hp, hq⟩

theorem IsInternalSetFormula.exists_replacementAxiom {p : V}
    (hp : IsInternalSetFormula (ω : V) (2 : V) p) :
    ∃ q, IsInternalSetUnivClosure q (internalSetReplacementMatrix p) ∧
      IsInternalSetReplacementAxiom q := by
  obtain ⟨q, hq, _⟩ := hp.replacementMatrix.existsUnique_univClosure
  exact ⟨q, hq, p, hp, hq⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetUnivClosureSemantics -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private instance fixedFreeEval_definable (A X ε : V) :
    ℒₛₑₜ-relation[V] (fun v p ↦ InternalSetEval A X ε v p) :=
  Language.DefinableRel₅.comp (P := InternalSetEval)
    (Language.DefinableFunction.const A) (Language.DefinableFunction.const X)
    (Language.DefinableFunction.const ε) (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1)

/-- Extend one native assignment by a single default value. This is
bounded Separation on Y × A, not a choice of extensions for a family. -/
theorem exists_internalSetAssignment_extension {A X Y ε : V}
    (hXY : X ⊆ Y) (hε : ε ∈ A ^ X) (hA : IsNonempty A) :
    ∃ ζ ∈ A ^ Y, ∀ i ∈ X, ζ ‘ i = ε ‘ i := by
  obtain ⟨a, ha⟩ := hA
  let ζ := {r ∈ Y ×ˢ A ;
    (kpair.π₁ r ∈ X ∧ kpair.π₂ r = ε ‘ (kpair.π₁ r)) ∨
    (kpair.π₁ r ∉ X ∧ kpair.π₂ r = a)}
  have hspec (i y : V) : ⟨i, y⟩ₖ ∈ ζ ↔ i ∈ Y ∧ y ∈ A ∧
      ((i ∈ X ∧ y = ε ‘ i) ∨ (i ∉ X ∧ y = a)) := by
    simp only [ζ, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, and_assoc]
  have hζ : ζ ∈ A ^ Y := by
    apply mem_function.intro sep_subset
    intro i hi
    by_cases hiX : i ∈ X
    · have hy := range_subset_of_mem_function hε _ (value_mem_range hε hiX)
      refine ⟨ε ‘ i, (hspec _ _).mpr ⟨hi, hy, .inl ⟨hiX, rfl⟩⟩, ?_⟩
      intro y hy
      rcases (hspec _ _).mp hy |>.2.2 with h | h
      · exact h.2
      · exact (h.1 hiX).elim
    · refine ⟨a, (hspec _ _).mpr ⟨hi, ha, .inr ⟨hiX, rfl⟩⟩, ?_⟩
      intro y hy
      rcases (hspec _ _).mp hy |>.2.2 with h | h
      · exact (hiX h.1).elim
      · exact h.2
  refine ⟨ζ, hζ, ?_⟩
  intro i hi
  exact value_eq_of_kpair_mem hζ ((hspec _ _).mpr
    ⟨hXY i hi, range_subset_of_mem_function hε _ (value_mem_range hε hi), .inl ⟨hi, rfl⟩⟩)

/-- Evaluating the native free-to-bound closure map gives precisely the
bound assignment, even at an internally nonstandard finite length. -/
theorem internalSetSubstitutionValues_freeClosureMap {A k v : V}
    (hv : IsInternalAssignment A k v) :
    internalSetSubstitutionValues A (∅ : V) v (internalSetFreeClosureMap k) = v := by
  have hf := internalSetFreeClosureMap_mem_function hv.1
  have he := (IsInternalAssignment.empty A).2
  have hResult := internalSetSubstitutionValues_mem_function hf he hv
  have := hv.isFunction
  apply function_ext hResult hv.2
  intro i hi y _hy hiy
  apply (IsFunction.value_eq_iff_kpair_mem (hv.domain_eq.symm ▸ hi)).mp
  have hRead : (internalSetSubstitutionValues A (∅ : V) v
      (internalSetFreeClosureMap k)) ‘ i = v ‘ i := by
    rw [internalSetSubstitutionValues_value hf he hv hi,
      internalSetFreeClosureMap_value hi, internalSetTermValue_bvar]
  exact hRead.symm.trans (value_eq_of_kpair_mem hResult hiy)

/-- Uniform truth of a native formula under all its bound assignments
implies truth of its native universal closure. The number of binders is
handled by definable native induction, not external iteration. -/
theorem internalSetEval_allClosure_intro {A X ε k p : V}
    (hp : IsInternalSetFormula X k p)
    (hValid : ∀ v, IsInternalAssignment A k v → InternalSetEval A X ε v p) :
    InternalSetEval A X ε (∅ : V) (internalSetAllClosure p k) := by
  have hAll : ∀ k ∈ (ω : V), ∀ p, IsInternalSetFormula X k p →
      (∀ v, IsInternalAssignment A k v → InternalSetEval A X ε v p) →
      InternalSetEval A X ε (∅ : V) (internalSetAllClosure p k) := by
    apply naturalNumber_induction
      (P := fun k ↦ ∀ p, IsInternalSetFormula X k p →
        (∀ v, IsInternalAssignment A k v → InternalSetEval A X ε v p) →
        InternalSetEval A X ε (∅ : V) (internalSetAllClosure p k)) (by zdef)
    · intro q _hq hqValid
      rw [internalSetAllClosure_zero]
      exact hqValid ∅ (IsInternalAssignment.empty A)
    · intro n hn ih q hq hqValid
      rw [internalSetAllClosure_succ_commute q hn]
      apply ih (internalSetAll q) (isInternalSetFormula_all_iff.mpr ⟨hn, hq⟩)
      intro v hv
      apply (internalSetEval_all hv hq).mpr
      intro a ha
      exact hqValid _ (hv.prepend ha)
  exact hAll k hp.context_mem_omega p hp hValid

/-- A native universal closure is satisfied whenever its open body is
valid under every native omega assignment. The least free bound is an
internal natural, and no formula or assignment is externally enumerated. -/
theorem IsInternalSetUnivClosure.satisfies_of_open_valid {A q p : V}
    (hq : IsInternalSetUnivClosure q p) (hA : IsNonempty A)
    (hValid : ∀ ε ∈ A ^ (ω : V), InternalSetEval A (ω : V) ε (∅ : V) p) :
    internalSetSatisfies A q := by
  obtain ⟨k, hk, rfl⟩ := hq
  apply internalSetEval_allClosure_intro (hk.2.1.freeClosureBody hk.1)
  intro v hv
  change InternalSetEval A (∅ : V) (∅ : V) v
    (internalSetSubst ∅ k ∅ (internalSetFreeClosureMap k) p)
  rw [internalSetEval_subst hk.2.1 hk.1
    (IsInternalAssignment.empty (internalSetTerms (∅ : V) k)).2
    (internalSetFreeClosureMap_mem_function hk.1)
    (IsInternalAssignment.empty A).2 hv,
    internalSetSubstitutionValues_freeClosureMap hv]
  have hEmpty : internalSetSubstitutionValues A (∅ : V) v (∅ : V) = ∅ := by
    ext r
    simp [internalSetSubstitutionValues]
  rw [hEmpty]
  have hSub : k ⊆ (ω : V) := fun i hi ↦ IsOrdinal.ω.transitive k hk.1 i hi
  obtain ⟨ζ, hζ, hAgree⟩ := exists_internalSetAssignment_extension hSub hv.2 hA
  exact (internalSetEval_mono_free hk.2.1 hSub (IsInternalAssignment.empty A)
    (fun i hi ↦ (hAgree i hi).symm)).mpr (hValid ζ hζ)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetAxiomSchemaQuotation -/

namespace FFL.FirstOrder.SetTheory
section
private theorem bvars_one {m : ℕ} (i : Fin m) :
    (fun x : Fin 1 ↦ (.bvar ((![i]) x) : SyntacticSemiterm ℒₛₑₜ m)) = ![#i] := by
  funext x
  exact Fin.cases rfl (fun z ↦ Fin.elim0 z) x

private theorem bvars_two {m : ℕ} (i j : Fin m) :
    (fun x : Fin 2 ↦ (.bvar ((![i, j]) x) : SyntacticSemiterm ℒₛₑₜ m)) = ![#i, #j] := by
  funext x
  exact Fin.cases rfl (fun y ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) y) x

/-- The separation pattern is the literal external matrix, including its
bound-index convention and the NNF expansion of the biconditional. -/
theorem separationTemplate_instantiate (φ : Semiproposition ℒₛₑₜ 1) :
    separationTemplate.instantiate φ =
      “∀ x, ∃ y, ∀ z, z ∈ y ↔ z ∈ x ∧ !φ z” := by
  simp only [separationTemplate, InternalSetFormulaTemplate.instantiate,
    InternalSetFormulaTemplate.iff, InternalSetFormulaTemplate.imp, bvars_one]
  rfl

/-- Exact syntax, not logical equivalence: uniqueness expands by its
actual bound substitutions, and bounded existence uses the repository's
membership convention. No source formula is enumerated or inspected. -/
theorem replacementTemplate_instantiate (φ : Semiproposition ℒₛₑₜ 2) :
    replacementTemplate.instantiate φ =
      “(∀ x, ∃! y, !φ x y) → ∀ X, ∃ Y, ∀ y, y ∈ Y ↔ ∃ x ∈ X, !φ x y” := by
  have hId :
      (Rew.subst (#0 :> fun i : Fin 1 ↦ #(BinderNotation.finSuccItr i 1)) :
        SyntacticRew ℒₛₑₜ 2 2) = Rew.id := by
    ext i
    · exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) j) i
    · rfl
  have hComp :
      (Rew.subst (#0 :> fun i : Fin 1 ↦ #(BinderNotation.finSuccItr i 2)) :
        SyntacticRew ℒₛₑₜ 2 3).comp (Rew.subst ![#1, #0]) = Rew.subst ![#2, #0] := by
    ext i
    · exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) j) i
    · rfl
  simp only [replacementTemplate, InternalSetFormulaTemplate.instantiate,
    InternalSetFormulaTemplate.iff, InternalSetFormulaTemplate.imp, bvars_two]
  unfold Semiformula.existsUnique Semiformula.bexsMem
  simp only [← TransitiveRewriting.comp_app, hId, Rew.id_comp, hComp]
  rfl

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "qf" => SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
  SetSyntaxQuotation.setRelCode (SetSyntaxQuotation.natCode (V := V))

theorem internalSetSeparationMatrix_quoteFormula (φ : Semiproposition ℒₛₑₜ 1) :
    internalSetSeparationMatrix (qf φ) =
      qf (“∀ x, ∃ y, ∀ z, z ∈ y ↔ z ∈ x ∧ !φ z” : Proposition ℒₛₑₜ) := by
  change separationTemplate.nativeValue (qf φ) = _
  rw [InternalSetFormulaTemplate.quoteFormula, separationTemplate_instantiate]

theorem internalSetReplacementMatrix_quoteFormula (φ : Semiproposition ℒₛₑₜ 2) :
    internalSetReplacementMatrix (qf φ) =
      qf (“(∀ x, ∃! y, !φ x y) → ∀ X, ∃ Y, ∀ y, y ∈ Y ↔ ∃ x ∈ X, !φ x y” :
        Proposition ℒₛₑₜ) := by
  change replacementTemplate.nativeValue (qf φ) = _
  rw [InternalSetFormulaTemplate.quoteFormula, replacementTemplate_instantiate]

/-- Every external separation instance is recognized by the native
schema predicate, using its exact least-bound universal closure. -/
theorem IsInternalSetSeparationAxiom.of_schema (φ : Semiproposition ℒₛₑₜ 1) :
    IsInternalSetSeparationAxiom
      (SetSyntaxQuotation.quoteSetSentence (V := V) (Axiom.separationSchema φ)) := by
  refine ⟨qf φ, IsInternalSetFormula.quoteFormula SetSyntaxQuotation.natCode ofNat_mem_ω φ, ?_⟩
  rw [internalSetSeparationMatrix_quoteFormula]
  exact IsInternalSetUnivClosure.quoteFormula _

theorem IsInternalSetReplacementAxiom.of_schema (φ : Semiproposition ℒₛₑₜ 2) :
    IsInternalSetReplacementAxiom
      (SetSyntaxQuotation.quoteSetSentence (V := V) (Axiom.replacementSchema φ)) := by
  refine ⟨qf φ, IsInternalSetFormula.quoteFormula SetSyntaxQuotation.natCode ofNat_mem_ω φ, ?_⟩
  rw [internalSetReplacementMatrix_quoteFormula]
  exact IsInternalSetUnivClosure.quoteFormula _

/-- Quotation inclusion for the full external ZF theory, including
equality and both schemas. No converse decoding of nonstandard witnesses
or internal provability assertion is implicit in this theorem. -/
theorem IsInternalSetZFAxiom.of_axiom {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    IsInternalSetZFAxiom (SetSyntaxQuotation.quoteSetSentence (V := V) σ) := by
  rcases hσ with (hBST | hSep) | hRepl
  · cases hBST with
    | equality _ hEq => exact Or.inl (IsInternalSetFixedZFAxiom.of_equality hEq)
    | empty_set =>
      exact Or.inl (IsInternalSetFixedZFAxiom.of_core (by simp [setCoreAxioms]))
    | extensionality =>
      exact Or.inl (IsInternalSetFixedZFAxiom.of_core (by simp [setCoreAxioms]))
    | pairing =>
      exact Or.inl (IsInternalSetFixedZFAxiom.of_core (by simp [setCoreAxioms]))
    | union =>
      exact Or.inl (IsInternalSetFixedZFAxiom.of_core (by simp [setCoreAxioms]))
    | power_set =>
      exact Or.inl (IsInternalSetFixedZFAxiom.of_core (by simp [setCoreAxioms]))
    | infinity =>
      exact Or.inl (IsInternalSetFixedZFAxiom.of_core (by simp [setCoreAxioms]))
    | foundation =>
      exact Or.inl (IsInternalSetFixedZFAxiom.of_core (by simp [setCoreAxioms]))
  · cases hSep with
    | separation φ => exact Or.inr (Or.inl (IsInternalSetSeparationAxiom.of_schema φ))
  · cases hRepl with
    | replacement φ => exact Or.inr (Or.inr (IsInternalSetReplacementAxiom.of_schema φ))

/-- Recognition of external ZFC syntax does not require ambient choice. -/
theorem IsInternalSetZFCAxiom.of_axiom {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙𝗖) :
    IsInternalSetZFCAxiom (SetSyntaxQuotation.quoteSetSentence (V := V) σ) := by
  rcases hσ with hZF | hAC
  · exact (IsInternalSetZFAxiom.of_axiom hZF).to_zfc
  · have hEq : σ = Axiom.choice := by simpa [AxiomOfChoice] using hAC
    subst σ
    exact Or.inl IsInternalSetFixedZFCAxiom.choice
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetAxiomSets -/

namespace FFL.FirstOrder.SetTheory
section
/-! Actual native sets of all recognized axioms. The fixed naming formulas
use the guarded hierarchy graph at native omega; they contain no native
parameters or externally indexed family of formula codes. -/

def internalSetZFAxioms.dfn : Semisentence ℒₛₑₜ 1 := f“T.
  ∃ w H, !isω w ∧ !IsCumulativeHierarchyValue.dfn H w ∧
    ∀ p, p ∈ T ↔ p ∈ H ∧ !IsInternalSetZFAxiom.dfn p”

def internalSetZFCAxioms.dfn : Semisentence ℒₛₑₜ 1 := f“T.
  ∃ w H, !isω w ∧ !IsCumulativeHierarchyValue.dfn H w ∧
    ∀ p, p ∈ T ↔ p ∈ H ∧ !IsInternalSetZFCAxiom.dfn p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Separation on Vω includes every native ZF axiom code, including
internally nonstandard schema instances. This definition makes no
assertion about a carrier modeling the resulting native theory. -/
noncomputable def internalSetZFAxioms : V :=
  {p ∈ cumulativeHierarchy (ω : V) ; IsInternalSetZFAxiom p}

/-- The ZFC axiom set is constructed in ambient ZF, without assuming
object-level choice. Membership recognizes the choice code syntactically. -/
noncomputable def internalSetZFCAxioms : V :=
  {p ∈ cumulativeHierarchy (ω : V) ; IsInternalSetZFCAxiom p}

theorem internalSetZFAxioms_subset_cumulativeHierarchy_omega :
    (internalSetZFAxioms : V) ⊆ cumulativeHierarchy (ω : V) := sep_subset

theorem internalSetZFCAxioms_subset_cumulativeHierarchy_omega :
    (internalSetZFCAxioms : V) ⊆ cumulativeHierarchy (ω : V) := sep_subset

/-- The Vω bound is automatic from sentencehood, so membership is exactly
the unrestricted native recognizer, not just its bounded fragment. -/
@[simp] theorem mem_internalSetZFAxioms {p : V} :
    p ∈ (internalSetZFAxioms : V) ↔ IsInternalSetZFAxiom p := by
  constructor
  · exact fun hp ↦ (mem_sep_iff.mp hp).2
  · intro hp
    exact mem_sep_iff.mpr ⟨hp.sentence.mem_cumulativeHierarchy_omega, hp⟩

@[simp] theorem mem_internalSetZFCAxioms {p : V} :
    p ∈ (internalSetZFCAxioms : V) ↔ IsInternalSetZFCAxiom p := by
  constructor
  · exact fun hp ↦ (mem_sep_iff.mp hp).2
  · intro hp
    exact mem_sep_iff.mpr ⟨hp.sentence.mem_cumulativeHierarchy_omega, hp⟩

instance internalSetZFAxioms.defined :
    ℒₛₑₜ-function₀[V] (internalSetZFAxioms : V) via internalSetZFAxioms.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hEval : V ⊧/v internalSetZFAxioms.dfn ↔
      ∀ p, p ∈ v 0 ↔ p ∈ cumulativeHierarchy (ω : V) ∧ IsInternalSetZFAxiom p := by
    simp [internalSetZFAxioms.dfn, IsCumulativeHierarchyValue]
  rw [hEval]
  simp only [mem_ext_iff, internalSetZFAxioms, mem_sep_iff]

instance internalSetZFCAxioms.defined :
    ℒₛₑₜ-function₀[V] (internalSetZFCAxioms : V) via internalSetZFCAxioms.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hEval : V ⊧/v internalSetZFCAxioms.dfn ↔
      ∀ p, p ∈ v 0 ↔ p ∈ cumulativeHierarchy (ω : V) ∧ IsInternalSetZFCAxiom p := by
    simp [internalSetZFCAxioms.dfn, IsCumulativeHierarchyValue]
  rw [hEval]
  simp only [mem_ext_iff, internalSetZFCAxioms, mem_sep_iff]

instance internalSetZFAxioms.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetZFAxioms : V) :=
  internalSetZFAxioms.defined.to_definable

instance internalSetZFCAxioms.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetZFCAxioms : V) :=
  internalSetZFCAxioms.defined.to_definable

theorem internalSetZFAxioms_subset_internalSetZFCAxioms :
    (internalSetZFAxioms : V) ⊆ internalSetZFCAxioms := by
  intro p hp
  exact mem_internalSetZFCAxioms.mpr (mem_internalSetZFAxioms.mp hp).to_zfc

theorem internalSetZFAxioms_sentences :
    ∀ p ∈ (internalSetZFAxioms : V), IsInternalSetSentence p :=
  fun _ hp ↦ (mem_internalSetZFAxioms.mp hp).sentence

theorem internalSetZFCAxioms_sentences :
    ∀ p ∈ (internalSetZFCAxioms : V), IsInternalSetSentence p :=
  fun _ hp ↦ (mem_internalSetZFCAxioms.mp hp).sentence
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSchemaEvaluation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem schema_function_ext {D A f g : V}
    (hf : f ∈ A ^ D) (hg : g ∈ A ^ D) (h : ∀ x ∈ D, f ‘ x = g ‘ x) : f = g := by
  have := IsFunction.of_mem hg
  apply function_ext hf hg
  intro x hx y _ hxy
  apply (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hg).symm ▸ hx)).mp
  exact (h x hx).symm.trans (value_eq_of_kpair_mem hf hxy)

/-- Evaluating the native free identity map leaves a valid free
assignment unchanged in every native bound context. -/
theorem internalSetSubstitutionValues_freeIdentity_context {A ε n v : V}
    (hε : ε ∈ A ^ (ω : V)) (hv : IsInternalAssignment A n v) :
    internalSetSubstitutionValues A ε v internalSetFreeIdentityMap = ε := by
  have hf := internalSetFreeIdentityMap_mem_function_context hv.1
  apply schema_function_ext
    (internalSetSubstitutionValues_mem_function hf hε hv) hε
  intro i hi
  rw [internalSetSubstitutionValues_value hf hε hv hi,
    internalSetFreeIdentityMap_value hi, internalSetTermValue_fvar]

/-- Native bound-renaming semantics preserves all free natural names.
Only the finite renaming tuple is external; the formula code is arbitrary. -/
theorem internalSetEval_boundRename {A ε p : V} {n m : ℕ}
    (σ : Fin n → Fin m) (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hε : ε ∈ A ^ (ω : V)) (e : Fin m → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A (ω : V) ε (quoteInternalAssignment A e)
      (internalSetBoundRename σ p) ↔
    InternalSetEval A (ω : V) ε
      (quoteInternalAssignment A (fun i ↦ e (σ i))) p := by
  have hv := quoteInternalAssignment_valid e he
  have hb := internalSetBoundRenamingMap_mem_function (V := V) σ
  have hValues : internalSetSubstitutionValues A ε (quoteInternalAssignment A e)
      (internalSetBoundRenamingMap σ) =
      quoteInternalAssignment A (fun i ↦ e (σ i)) := by
    apply (internalSetSubstitutionValues_assignment (ofNat_mem_ω n) hb hε hv).ext_fin
      (quoteInternalAssignment_valid _ (fun i ↦ he (σ i)))
    intro i
    rw [internalSetSubstitutionValues_value hb hε hv
      ((mem_natCast_iff_exists_fin n _).mpr ⟨i, rfl⟩),
      internalSetBoundRenamingMap_value σ i, internalSetTermValue_bvar,
      quoteInternalAssignment_value_fin e he,
      quoteInternalAssignment_value_fin _ (fun i ↦ he (σ i))]
  unfold internalSetBoundRename
  rw [internalSetEval_subst hp (ofNat_mem_ω m) hb
    (internalSetFreeIdentityMap_mem_function_context (ofNat_mem_ω m)) hε hv,
    internalSetSubstitutionValues_freeIdentity_context hε hv, hValues]

namespace InternalSetFormulaTemplate

/-- Semantic interpretation of a fixed finite template with an arbitrary
relation in its hole. This recursion is on the template, not on a native
formula code or its internally finite depth. -/
def EvalWith {n : ℕ} (A : V) (P : (Fin n → V) → Prop) :
    {m : ℕ} → InternalSetFormulaTemplate n m → (Fin m → V) → Prop
  | _, .rel .eq i j, e => e i = e j
  | _, .rel .mem i j, e => e i ∈ e j
  | _, .hole σ, e => P (fun i ↦ e (σ i))
  | _, .neg a, e => ¬ EvalWith A P a e
  | _, .and a b, e => EvalWith A P a e ∧ EvalWith A P b e
  | _, .or a b, e => EvalWith A P a e ∨ EvalWith A P b e
  | _, .all a, e => ∀ x ∈ A, EvalWith A P a (x :> e)
  | _, .exs a, e => ∃ x ∈ A, EvalWith A P a (x :> e)

/-- Uniform interpretation of an instantiated native template. The
source formula can be nonstandard; only its grammar is used. -/
theorem eval_nativeValue {n m : ℕ} (a : InternalSetFormulaTemplate n m)
    {A ε p : V} (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hε : ε ∈ A ^ (ω : V)) (e : Fin m → V) (he : ∀ i, e i ∈ A) :
    InternalSetEval A (ω : V) ε (quoteInternalAssignment A e) (a.nativeValue p) ↔
      a.EvalWith A (fun u ↦ InternalSetEval A (ω : V) ε
        (quoteInternalAssignment A u) p) e := by
  induction a with
  | @rel m r i j =>
    have hi : IsInternalSetTerm (ω : V) (m : V) (internalSetBvar (i.val : V)) :=
      isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω m,
        (mem_natCast_iff_exists_fin m _).mpr ⟨i, rfl⟩⟩
    have hj : IsInternalSetTerm (ω : V) (m : V) (internalSetBvar (j.val : V)) :=
      isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω m,
        (mem_natCast_iff_exists_fin m _).mpr ⟨j, rfl⟩⟩
    cases r <;>
      simp only [nativeValue, SetSyntaxQuotation.setRelCode, EvalWith,
        internalSetEval_rel (quoteInternalAssignment_valid e he)
          (by simp : (0 : V) ∈ (2 : V)) hi hj,
        internalSetEval_rel (quoteInternalAssignment_valid e he)
          (by simp : (1 : V) ∈ (2 : V)) hi hj,
        internalSetAtomicTruth_eq, internalSetAtomicTruth_mem, internalSetTermValue_bvar,
        quoteInternalAssignment_value_fin e he]
  | hole σ => exact internalSetEval_boundRename σ hp hε e he
  | neg a ih =>
    rw [nativeValue, internalSetEval_neg (quoteInternalAssignment_valid e he)
      (a.formula hp), ih e he]
    rfl
  | and a b iha ihb =>
    rw [nativeValue, internalSetEval_and (quoteInternalAssignment_valid e he)
      (a.formula hp) (b.formula hp),
      iha e he, ihb e he]
    rfl
  | or a b iha ihb =>
    rw [nativeValue, internalSetEval_or (quoteInternalAssignment_valid e he)
      (a.formula hp) (b.formula hp),
      iha e he, ihb e he]
    rfl
  | @all m a ih =>
    rw [nativeValue, internalSetEval_all (quoteInternalAssignment_valid e he)
      (by simpa only [num_succ_def] using a.formula hp)]
    change (∀ x ∈ A, InternalSetEval A (ω : V) ε
      (quoteInternalAssignment A (x :> e)) (a.nativeValue p)) ↔ _
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    exact ih (x :> e) (fun i ↦ Fin.cases hx (fun j ↦ he j) i)
  | @exs m a ih =>
    rw [nativeValue, internalSetEval_exs (quoteInternalAssignment_valid e he)
      (by simpa only [num_succ_def] using a.formula hp)]
    change (∃ x ∈ A, InternalSetEval A (ω : V) ε
      (quoteInternalAssignment A (x :> e)) (a.nativeValue p)) ↔ _
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    exact ih (x :> e) (fun i ↦ Fin.cases hx (fun j ↦ he j) i)

end InternalSetFormulaTemplate

/-- Exact semantic separation matrix for an arbitrary native formula
and a valid native free-parameter assignment. -/
theorem internalSetEval_separationMatrix {A ε p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hε : ε ∈ A ^ (ω : V)) :
    InternalSetEval A (ω : V) ε ∅ (internalSetSeparationMatrix p) ↔
      ∀ X ∈ A, ∃ Y ∈ A, ∀ z ∈ A,
        z ∈ Y ↔ z ∈ X ∧
          InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![z]) p := by
  have h := separationTemplate.eval_nativeValue hp hε (![] : Fin 0 → V) (fun i ↦ Fin.elim0 i)
  have hVec (z Y X : V) : (fun i : Fin 1 ↦ ![z, Y, X] (![0] i)) = ![z] := by
    funext i; fin_cases i; rfl
  simpa only [internalSetSeparationMatrix, separationTemplate, InternalSetFormulaTemplate.iff,
    InternalSetFormulaTemplate.imp, InternalSetFormulaTemplate.EvalWith,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons,
    quoteInternalAssignment_empty, hVec, ← imp_iff_not_or, iff_def] using h

/-- Exact semantic replacement matrix, retaining the global functionality
premise of the literal native replacement schema. -/
theorem internalSetEval_replacementMatrix {A ε p : V}
    (hp : IsInternalSetFormula (ω : V) (2 : V) p) (hε : ε ∈ A ^ (ω : V)) :
    InternalSetEval A (ω : V) ε ∅ (internalSetReplacementMatrix p) ↔
      ((∀ x ∈ A, ∃ y ∈ A,
          InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x, y]) p ∧
          ∀ z ∈ A, InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x, z]) p → z = y) →
        ∀ X ∈ A, ∃ Y ∈ A, ∀ y ∈ A,
          y ∈ Y ↔ ∃ x ∈ A, x ∈ X ∧
            InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x, y]) p) := by
  have h := replacementTemplate.eval_nativeValue hp hε (![] : Fin 0 → V) (fun i ↦ Fin.elim0 i)
  have hVec1 (y x : V) : (fun i : Fin 2 ↦ ![y, x] (![1, 0] i)) = ![x, y] := by
    funext i; fin_cases i <;> rfl
  have hVec2 (z y x : V) : (fun i : Fin 2 ↦ ![z, y, x] (![2, 0] i)) = ![x, z] := by
    funext i; fin_cases i <;> rfl
  have hVec3 (x y Y X : V) : (fun i : Fin 2 ↦ ![x, y, Y, X] (![0, 1] i)) = ![x, y] := by
    funext i; fin_cases i <;> rfl
  simpa only [internalSetReplacementMatrix, replacementTemplate, InternalSetFormulaTemplate.iff,
    InternalSetFormulaTemplate.imp, InternalSetFormulaTemplate.EvalWith,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons,
    quoteInternalAssignment_empty, hVec1, hVec2, hVec3, ← imp_iff_not_or, iff_def] using h
end
end FFL.FirstOrder.SetTheory
