module

public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.NameProofs
public import Foundation.FirstOrder.SetTheory.Provability.TaitAxioms
public import Foundation.FirstOrder.SetTheory.Provability.TaitEquality
public import Foundation.FirstOrder.SetTheory.Provability.ZFProvability

/-!
# Internal Proofs for Named Insertion and Pairing

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetInsertMembership -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Four-variable matrix: the insertion call keeps its literal wrappers,
while equality and membership outside the call are direct atoms. -/
def setInsertMembershipMatrix : Semisentence ℒₛₑₜ 4 :=
  “!!(f“y x z w. !isInsert z x y” : Semisentence ℒₛₑₜ 4) →
    (#3 ∈ #2 ↔ (#3 = #1 ∨ #3 ∈ #0))”

def setInsertMembershipSentence : Sentence ℒₛₑₜ := ∀¹* setInsertMembershipMatrix

/-- Only this fixed external insertion theorem is established by ordinary
ZF model completeness. No arbitrary native formula is reflected. -/
theorem zf_provable_insertMembershipSentence : 𝗭𝗙 ⊢ setInsertMembershipSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  have hEval : M↓[ℒₛₑₜ] ⊧ setInsertMembershipSentence ↔
      ∀ e : Fin 4 → M, e 2 = insert (e 1) (e 0) → (e 3 ∈ e 2 ↔ e 3 = e 1 ∨ e 3 ∈ e 0) := by
    simp [setInsertMembershipSentence, setInsertMembershipMatrix, models_iff]
  refine hEval.mpr fun e hI ↦ ?_
  rw [hI]
  simp

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem succ_zero_eq_one : succ (0 : V) = (1 : V) := by
  simp [one_def, zero_def, succ]

/-- A concrete native ZF derivation of the fixed membership seed. -/
theorem internalSetZFProvable_insertMembershipSentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence) :=
  internalSetZFProvable_of_provable zf_provable_insertMembershipSentence

private def insertGraphPattern : Semisentence ℒₛₑₜ 3 :=
  f“y x z. !isInsert z x y”

private def freeIsInsert : Semiformula ℒₛₑₜ (Fin 4) 3 := Rewriting.emb isInsert

private theorem insertGraph_quote {ξ : Type*} (c : ξ → V)
    (hc : ∀ i, c i ∈ (ω : V)) (z x y : ξ) :
    internalSetInsertGraph (internalSetFvar (c z))
      (internalSetFvar (c x)) (internalSetFvar (c y)) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c
        (Rew.embSubsts ![(Semiterm.fvar y : Semiterm ℒₛₑₜ ξ 0),
          Semiterm.fvar x, Semiterm.fvar z] ▹ insertGraphPattern) := by
  let u : Fin 3 → Semiterm ℒₛₑₜ ξ 0 :=
    ![Semiterm.fvar y, Semiterm.fvar x, Semiterm.fvar z]
  have hθ := isInternalSetFormula_quoteSetSemisentence (∅ : V) insertGraphPattern
  have hu := quoteInternalBoundSubstitution_mem_function c hc u
  unfold internalSetInsertGraph
  rw [internalSetClosedGraphCall_quote]
  change internalSetSubst (ω : V) 0
    (quoteInternalBoundSubstitution c (ω : V) u) internalSetFreeIdentityMap
    (SetSyntaxQuotation.quoteSetSemisentence insertGraphPattern) = _
  rw [internalSetSubst_eq_of_agree hθ zero_mem_ω zero_mem_ω hu hu
    internalSetFreeIdentityMap_mem_function
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    (empty_subset _) (empty_subset _) (fun _ _ ↦ rfl)
    (fun _ h ↦ (not_mem_empty h).elim)]
  simpa only [cast_zero_def] using
    internalSetSubst_quoteSetSemisentence_embSubsts c hc u insertGraphPattern

/-- Instantiate the single fixed seed at arbitrary valid native terms,
including native free labels with no external natural-number decoder. -/
theorem internalSetTaitProvable_insert_membership_instance {T w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    InternalSetTaitProvable T (singleton (internalSetImp (internalSetInsertGraph z x y)
      (internalSetAnd
        (internalSetImp (internalSetRel (1 : V) w z)
          (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y)))
        (internalSetImp
          (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y))
          (internalSetRel (1 : V) w z))))) := by
  obtain ⟨wi, hwi, rfl⟩ := hw.exists_fvar_of_zero
  obtain ⟨zi, hzi, rfl⟩ := hz.exists_fvar_of_zero
  obtain ⟨xi, hxi, rfl⟩ := hx.exists_fvar_of_zero
  obtain ⟨yi, hyi, rfl⟩ := hy.exists_fvar_of_zero
  let c : Fin 4 → V := ![wi, zi, xi, yi]
  have hc : ∀ i, c i ∈ (ω : V) := by
    simp [c, Fin.forall_fin_succ, hwi, hzi, hxi, hyi]
  let φ : Semiformula ℒₛₑₜ (Fin 4) 4 :=
    “!!(f“y x z w. !freeIsInsert z x y” : Semiformula ℒₛₑₜ (Fin 4) 4) →
      (#3 ∈ #2 ↔ (#3 = #1 ∨ #3 ∈ #0))”
  have hSeed' : InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀¹* φ))) := hSeed
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&3 : Semiterm ℒₛₑₜ (Fin 4) 0), &2, &1, &0]) hSeed'
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      (φ ⇜ ![(&3 : Semiterm ℒₛₑₜ (Fin 4) 0), &2, &1, &0]) =
      internalSetImp
        (internalSetInsertGraph (internalSetFvar zi) (internalSetFvar xi) (internalSetFvar yi))
        (internalSetAnd
          (internalSetImp (internalSetRel (1 : V) (internalSetFvar wi) (internalSetFvar zi))
            (internalSetOr
              (internalSetRel (0 : V) (internalSetFvar wi) (internalSetFvar xi))
              (internalSetRel (1 : V) (internalSetFvar wi) (internalSetFvar yi))))
          (internalSetImp
            (internalSetOr
              (internalSetRel (0 : V) (internalSetFvar wi) (internalSetFvar xi))
              (internalSetRel (1 : V) (internalSetFvar wi) (internalSetFvar yi)))
            (internalSetRel (1 : V) (internalSetFvar wi) (internalSetFvar zi)))) := by
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      ((Rew.embSubsts ![(&3 : Semiterm ℒₛₑₜ (Fin 4) 0), &2, &1] ▹ insertGraphPattern) 🡒
        (“&0 ∈ &1 ↔ (&0 = &2 ∨ &0 ∈ &3)” : Semiformula ℒₛₑₜ (Fin 4) 0)) = _
    rw [← internalSetImp_quoteFormula, ← insertGraph_quote c hc (1 : Fin 4) 2 3]
    change internalSetImp
      (internalSetInsertGraph (internalSetFvar zi) (internalSetFvar xi) (internalSetFvar yi))
      (internalSetAnd
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode c
          ((“&0 ∈ &1” : Semiformula ℒₛₑₜ (Fin 4) 0) 🡒 “&0 = &2 ∨ &0 ∈ &3”))
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode c
          ((“&0 = &2 ∨ &0 ∈ &3” : Semiformula ℒₛₑₜ (Fin 4) 0) 🡒 “&0 ∈ &1”))) = _
    rw [← internalSetImp_quoteFormula, ← internalSetImp_quoteFormula]
    rfl
  exact hCode ▸ hInst

private theorem insert_membership_context {T Γ w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ)) :
    InternalSetTaitProvable T (insert
      (internalSetAnd
        (internalSetImp (internalSetRel (1 : V) w z)
          (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y)))
        (internalSetImp
          (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y))
          (internalSetRel (1 : V) w z))) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hI.sequent.subset (by intro p hp; simp [hp])
  have hInst := internalSetTaitProvable_insert_membership_instance hSeed hw hz hx hy
  have hInstΓ := hInst.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hInst.sequent))
    (fun _ hq ↦ mem_insert.mpr (.inl (mem_singleton_iff.mp hq)))
  exact hInstΓ.modusPonens_context hI

/-- Equality to the inserted point gives membership in the insertion,
by actual native contextual rules and the fixed membership seed. -/
theorem InternalSetTaitProvable.insert_mem_of_eq {T Γ w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ))
    (hEq : InternalSetTaitProvable T (insert (internalSetRel (0 : V) w x) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRel (1 : V) w z) Γ) := by
  have hBack := (insert_membership_context hSeed hw hz hx hy hI).and_elim_right_context
  have hMem : IsInternalSetOpenFormula (internalSetRel (1 : V) w y) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hw, hy⟩
  exact hBack.modusPonens_context (hEq.or_intro_left_context hMem)

/-- Membership in the old set gives membership after insertion. -/
theorem InternalSetTaitProvable.insert_mem_of_mem {T Γ w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ))
    (hMem : InternalSetTaitProvable T (insert (internalSetRel (1 : V) w y) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRel (1 : V) w z) Γ) := by
  have hBack := (insert_membership_context hSeed hw hz hx hy hI).and_elim_right_context
  have hEq : IsInternalSetOpenFormula (internalSetRel (0 : V) w x) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hw, hx⟩
  exact hBack.modusPonens_context (hMem.or_intro_right_context hEq)

/-- Disequality from the inserted point and nonmembership in the old
set give nonmembership in the insertion. All three premises are actual
native proofs with the same arbitrary native side context. -/
theorem InternalSetTaitProvable.insert_not_mem {T Γ w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ))
    (hNEq : InternalSetTaitProvable T (insert (internalSetNRel (0 : V) w x) Γ))
    (hNMem : InternalSetTaitProvable T (insert (internalSetNRel (1 : V) w y) Γ)) :
    InternalSetTaitProvable T (insert (internalSetNRel (1 : V) w z) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hI.sequent.subset (by intro p hp; simp [hp])
  have hMem : IsInternalSetOpenFormula (internalSetRel (1 : V) w z) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hw, hz⟩
  have hEq : IsInternalSetOpenFormula (internalSetRel (0 : V) w x) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hw, hx⟩
  have hOld : IsInternalSetOpenFormula (internalSetRel (1 : V) w y) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hw, hy⟩
  have hOr := isInternalSetFormula_or_iff.mpr ⟨hEq, hOld⟩
  have hForw := (insert_membership_context hSeed hw hz hx hy hI).and_elim_left_context
  have hExpanded := hForw.imp_expand_context hMem
  have hPositive : InternalSetTaitProvable T (insert
      (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y))
      (insert (internalSetNeg (internalSetRel (1 : V) w z)) Γ)) := by
    have hSwap : ∀ p q : V, insert p (insert q Γ) = insert q (insert p Γ) := by
      intro p q
      ext u
      simp [or_left_comm]
    exact hSwap _ _ ▸ hExpanded
  have hNegative : InternalSetTaitProvable T (insert
      (internalSetNeg (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y)))
      (insert (internalSetNeg (internalSetRel (1 : V) w z)) Γ)) := by
    have hNeg : InternalSetTaitProvable T (insert
        (internalSetNeg (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 :
          V) w y))) Γ) := by
      simpa only [internalSetNeg_or, internalSetNeg_rel] using hNEq.and_intro_context hNMem
    exact hNeg.weaken ((hΓ.insert hMem.neg).insert hOr.neg) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      · simp [hp])
  simpa only [internalSetNeg_rel] using hPositive.cut hNegative (hΓ.insert hMem.neg) hOr
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubsetProofs -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
def setSubsetAt4 (i j : Fin 4) : Semisentence ℒₛₑₜ 4 :=
  isSubsetOf ⇜ ![Semiterm.bvar i, Semiterm.bvar j]
def setEmptyAt4 : Semisentence ℒₛₑₜ 4 :=
  isEmpty ⇜ ![(Semiterm.bvar 3 : Semiterm ℒₛₑₜ Empty 4)]
def setInsertAt4 : Semisentence ℒₛₑₜ 4 :=
  f“l h t s. !isInsert s h l”

/-- One fixed six-law subset matrix. Subset and empty predicates are direct
rewritings, whereas the insertion graph retains its literal call wrapper. -/
def setSubsetProofMatrix : Semisentence ℒₛₑₜ 4 :=
  (setEmptyAt4 🡒 setSubsetAt4 3 2) ⋏
    ((setInsertAt4 🡒 (“#1 ∈ #2” : Semisentence ℒₛₑₜ 4) 🡒 setSubsetAt4 0 2 🡒 setSubsetAt4 3 2) ⋏
    ((setInsertAt4 🡒 (“#1 ∉ #2” : Semisentence ℒₛₑₜ 4) 🡒 ∼(setSubsetAt4 3 2)) ⋏
    ((setInsertAt4 🡒 ∼(setSubsetAt4 0 2) 🡒 ∼(setSubsetAt4 3 2)) ⋏
    ((setSubsetAt4 3 2 🡒 setSubsetAt4 2 3 🡒 (“#3 = #2” : Semisentence ℒₛₑₜ 4)) ⋏
    (∼(setSubsetAt4 3 2) 🡒 (“#3 ≠ #2” : Semisentence ℒₛₑₜ 4))))))

def setSubsetProofSentence : Sentence ℒₛₑₜ := ∀¹* setSubsetProofMatrix

/-- Completeness supplies only this fixed external theorem, not a
truth-to-proof principle for native formulas or native HF parameters. -/
theorem zf_provable_subsetProofSentence : 𝗭𝗙 ⊢ setSubsetProofSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  have hEval : M↓[ℒₛₑₜ] ⊧ setSubsetProofSentence ↔
      ∀ e : Fin 4 → M,
        (e 3 = ∅ → e 3 ⊆ e 2) ∧
        (e 3 = insert (e 1) (e 0) → e 1 ∈ e 2 → e 0 ⊆ e 2 → e 3 ⊆ e 2) ∧
        (e 3 = insert (e 1) (e 0) → e 1 ∉ e 2 → ¬ e 3 ⊆ e 2) ∧
        (e 3 = insert (e 1) (e 0) → ¬ e 0 ⊆ e 2 → ¬ e 3 ⊆ e 2) ∧
        (e 3 ⊆ e 2 → e 2 ⊆ e 3 → e 3 = e 2) ∧
        (¬ e 3 ⊆ e 2 → e 3 ≠ e 2) := by
    simp [setSubsetProofSentence, setSubsetProofMatrix, setSubsetAt4, setEmptyAt4, setInsertAt4,
      models_iff]
  refine hEval.mpr fun e ↦ ?_
  constructor
  · intro hs w hw
    rw [hs] at hw
    exact (not_mem_empty hw).elim
  constructor
  · intro hs hh hl w hw
    rw [hs] at hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hh
    · exact hl w hw
  constructor
  · intro hs hh hSub
    exact hh (hSub _ (by rw [hs]; simp))
  constructor
  · intro hs hl hSub
    apply hl
    intro w hw
    exact hSub w (by rw [hs]; exact mem_insert.mpr (.inr hw))
  constructor
  · intro hst hts
    exact subset_antisymm hst hts
  · intro hst he
    apply hst
    rw [he]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Direct native universal subset formula, not a formula-call wrapper. -/
noncomputable def internalSetSubsetInstance (s t : V) : V :=
  internalSetSubst (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![s, t])
    internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence isSubsetOf)

instance internalSetSubsetInstance.definable :
    ℒₛₑₜ-function₂[V] internalSetSubsetInstance := by
  have hTail : ℒₛₑₜ-function₂[V] (fun (_s : V) t ↦
      assignmentPrepend (internalSetTerms (ω : V) (0 : V)) 0 t ∅) :=
    Language.DefinableFunction₄.comp (F := assignmentPrepend)
      (Language.DefinableFunction.const _) (Language.DefinableFunction.const _)
      (Language.DefinableFunction.projection 1) (Language.DefinableFunction.const _)
  have hTuple : ℒₛₑₜ-function₂[V] (fun s t ↦
      assignmentPrepend (internalSetTerms (ω : V) (0 : V)) 1 s
        (assignmentPrepend (internalSetTerms (ω : V) (0 : V)) 0 t ∅)) :=
    Language.DefinableFunction₄.comp (F := assignmentPrepend)
      (Language.DefinableFunction.const _) (Language.DefinableFunction.const _)
      (Language.DefinableFunction.projection 0) hTail
  exact Language.DefinableFunction₅.comp (F := internalSetSubst)
    (Language.DefinableFunction.const _) (Language.DefinableFunction.const _)
    hTuple (Language.DefinableFunction.const _) (Language.DefinableFunction.const _)

theorem internalSetSubsetInstance_formula {s t : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    IsInternalSetOpenFormula (internalSetSubsetInstance s t) := by
  apply ((isInternalSetFormula_quoteSetSemisentence (∅ : V) isSubsetOf).mono_free
    (empty_subset (ω : V))).subst zero_mem_ω _
      internalSetFreeIdentityMap_mem_function
  exact (quoteInternalAssignment_valid ![s, t]
    (by simp [Fin.forall_fin_succ, mem_internalSetTerms, hs, ht])).2

/-- Native eigenvariable shifting acts on both subset terms. -/
theorem internalSetSyntacticShift_subsetInstance {s t : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticShift (internalSetSubsetInstance s t) =
      internalSetSubsetInstance (internalSetTermFreeShift s) (internalSetTermFreeShift t) := by
  have hTerms : ∀ i : Fin 2, IsInternalSetTerm (ω : V) (0 : V) (![s, t] i) := by
    simp [Fin.forall_fin_succ, hs, ht]
  have hTuple : (fun i : Fin 2 ↦ internalSetTermFreeShift (![s, t] i)) =
      ![internalSetTermFreeShift s, internalSetTermFreeShift t] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  unfold internalSetSubsetInstance
  rw [internalSetSyntacticShift_subst_quote ![s, t]
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isSubsetOf) hTerms, hTuple]

theorem internalSetZFProvable_subsetProofSentence :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence) :=
  internalSetZFProvable_of_provable zf_provable_subsetProofSentence

private theorem direct_quote {ξ : Type*} (c : ξ → V) (hc : ∀ i, c i ∈ (ω : V))
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (u : Fin n → Semiterm ℒₛₑₜ ξ 0) :
    internalSetSubst (ω : V) 0 (quoteInternalBoundSubstitution c (ω : V) u)
      internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (Rew.embSubsts u ▹ φ) := by
  have hφ := isInternalSetFormula_quoteSetSemisentence (∅ : V) φ
  have hu := quoteInternalBoundSubstitution_mem_function c hc u
  rw [internalSetSubst_eq_of_agree hφ zero_mem_ω zero_mem_ω hu hu
    internalSetFreeIdentityMap_mem_function
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    (empty_subset _) (empty_subset _) (fun _ _ ↦ rfl)
    (fun _ h ↦ (not_mem_empty h).elim)]
  simpa only [cast_zero_def] using
    internalSetSubst_quoteSetSemisentence_embSubsts c hc u φ

private theorem subset_quote {ξ : Type*} (c : ξ → V)
    (hc : ∀ i, c i ∈ (ω : V)) (s t : ξ) :
    internalSetSubsetInstance (internalSetFvar (c s)) (internalSetFvar (c t)) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c
        (Rew.embSubsts ![(Semiterm.fvar s : Semiterm ℒₛₑₜ ξ 0), Semiterm.fvar t] ▹ isSubsetOf) :=
  direct_quote c hc isSubsetOf ![Semiterm.fvar s, Semiterm.fvar t]

private theorem empty_quote {ξ : Type*} (c : ξ → V)
    (hc : ∀ i, c i ∈ (ω : V)) (s : ξ) :
    internalSetSyntacticSubst (internalSetFvar (c s)) (internalSetEmptyName : V) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c
        (Rew.embSubsts ![(Semiterm.fvar s : Semiterm ℒₛₑₜ ξ 0)] ▹ isEmpty) := by
  rw [internalSetSyntacticSubst_eq_quoteAssignment
    (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, hc s⟩)]
  exact direct_quote c hc isEmpty ![Semiterm.fvar s]

private def insertPattern : Semisentence ℒₛₑₜ 3 := f“l h s. !isInsert s h l”
private theorem insert_quote {ξ : Type*} (c : ξ → V)
    (hc : ∀ i, c i ∈ (ω : V)) (s h l : ξ) :
    internalSetInsertGraph (internalSetFvar (c s)) (internalSetFvar (c h)) (internalSetFvar (c l)) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c
        (Rew.embSubsts ![(Semiterm.fvar l : Semiterm ℒₛₑₜ ξ 0), Semiterm.fvar h,
          Semiterm.fvar s] ▹ insertPattern) := by
  unfold internalSetInsertGraph
  rw [internalSetClosedGraphCall_quote]
  exact direct_quote c hc insertPattern ![Semiterm.fvar l, Semiterm.fvar h, Semiterm.fvar s]

/-- The six fixed laws after instantiation at native terms. -/
noncomputable def internalSetSubsetProofBundle (s t h l : V) : V :=
  internalSetAnd
    (internalSetImp (internalSetSyntacticSubst s internalSetEmptyName)
      (internalSetSubsetInstance s t))
    (internalSetAnd
      (internalSetImp (internalSetInsertGraph s h l) (internalSetImp (internalSetRel 1 h t)
        (internalSetImp (internalSetSubsetInstance l t) (internalSetSubsetInstance s t))))
      (internalSetAnd
        (internalSetImp (internalSetInsertGraph s h l) (internalSetImp (internalSetNRel 1 h t)
          (internalSetNeg (internalSetSubsetInstance s t))))
        (internalSetAnd
          (internalSetImp (internalSetInsertGraph s h l)
            (internalSetImp (internalSetNeg (internalSetSubsetInstance l t))
              (internalSetNeg (internalSetSubsetInstance s t))))
          (internalSetAnd
            (internalSetImp (internalSetSubsetInstance s t)
              (internalSetImp (internalSetSubsetInstance t s) (internalSetRel 0 s t)))
            (internalSetImp (internalSetNeg (internalSetSubsetInstance s t))
              (internalSetNRel 0 s t))))))

/-- One native fixed-pattern instantiation supplies all six laws. The
four native free indices may be nonstandard or coincide. -/
theorem internalSetTaitProvable_subset_instance {T s t h l : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hh : IsInternalSetTerm (ω : V) (0 : V) h)
    (hl : IsInternalSetTerm (ω : V) (0 : V) l) :
    InternalSetTaitProvable T ({internalSetSubsetProofBundle s t h l} : V) := by
  obtain ⟨si, hsi, rfl⟩ := hs.exists_fvar_of_zero
  obtain ⟨ti, hti, rfl⟩ := ht.exists_fvar_of_zero
  obtain ⟨hi, hhi, rfl⟩ := hh.exists_fvar_of_zero
  obtain ⟨li, hli, rfl⟩ := hl.exists_fvar_of_zero
  let c : Fin 4 → V := ![si, ti, hi, li]
  have hc : ∀ i, c i ∈ (ω : V) := by simp [c, Fin.forall_fin_succ, hsi, hti, hhi, hli]
  let φ : Semiformula ℒₛₑₜ (Fin 4) 4 := Rewriting.emb setSubsetProofMatrix
  have hSeed' : InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀¹* φ))) := hSeed
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&3 : Semiterm ℒₛₑₜ (Fin 4) 0), &2, &1, &0]) hSeed'
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      (φ ⇜ ![(&3 : Semiterm ℒₛₑₜ (Fin 4) 0), &2, &1, &0]) =
      internalSetSubsetProofBundle (internalSetFvar si) (internalSetFvar ti)
        (internalSetFvar hi) (internalSetFvar li) := by
    let E : Semiformula ℒₛₑₜ (Fin 4) 0 :=
      Rew.embSubsts ![(&0 : Semiterm ℒₛₑₜ (Fin 4) 0)] ▹ isEmpty
    let S : Semiformula ℒₛₑₜ (Fin 4) 0 :=
      Rew.embSubsts ![(&0 : Semiterm ℒₛₑₜ (Fin 4) 0), &1] ▹ isSubsetOf
    let L : Semiformula ℒₛₑₜ (Fin 4) 0 :=
      Rew.embSubsts ![(&3 : Semiterm ℒₛₑₜ (Fin 4) 0), &1] ▹ isSubsetOf
    let R : Semiformula ℒₛₑₜ (Fin 4) 0 :=
      Rew.embSubsts ![(&1 : Semiterm ℒₛₑₜ (Fin 4) 0), &0] ▹ isSubsetOf
    let I : Semiformula ℒₛₑₜ (Fin 4) 0 :=
      Rew.embSubsts ![(&3 : Semiterm ℒₛₑₜ (Fin 4) 0), &2, &0] ▹ insertPattern
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      ((E 🡒 S) ⋏
        ((I 🡒 (“&2 ∈ &1” : Semiformula ℒₛₑₜ (Fin 4) 0) 🡒 L 🡒 S) ⋏
        ((I 🡒 (“&2 ∉ &1” : Semiformula ℒₛₑₜ (Fin 4) 0) 🡒 ∼S) ⋏
        ((I 🡒 ∼L 🡒 ∼S) ⋏
        ((S 🡒 R 🡒 (“&0 = &1” : Semiformula ℒₛₑₜ (Fin 4) 0)) ⋏
        (∼S 🡒 (“&0 ≠ &1” : Semiformula ℒₛₑₜ (Fin 4) 0))))))) = _
    change internalSetAnd _ (internalSetAnd _ (internalSetAnd _
      (internalSetAnd _ (internalSetAnd _ _)))) = _
    simp only [← internalSetImp_quoteFormula, ← internalSetNeg_quoteFormula]
    rw [← empty_quote c hc (0 : Fin 4),
      ← subset_quote c hc (0 : Fin 4) 1,
      ← subset_quote c hc (3 : Fin 4) 1,
      ← subset_quote c hc (1 : Fin 4) 0,
      ← insert_quote c hc (0 : Fin 4) 2 3]
    unfold internalSetSubsetProofBundle
    apply congrArg₂ internalSetAnd
    · rfl
    · apply congrArg₂ internalSetAnd
      · rfl
      · apply congrArg₂ internalSetAnd
        · apply congrArg₂ internalSetImp
          · rfl
          · apply congrArg₂ internalSetImp
            · exact internalSetNeg_rel 1 (internalSetFvar hi) (internalSetFvar ti)
            · rfl
        · apply congrArg₂ internalSetAnd
          · rfl
          · apply congrArg₂ internalSetAnd
            · rfl
            · apply congrArg₂ internalSetImp
              · rfl
              · exact internalSetNeg_rel 0 (internalSetFvar si) (internalSetFvar ti)
  exact hCode ▸ hInst

private theorem subset_bundle_context {T Γ s t h l : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hh : IsInternalSetTerm (ω : V) (0 : V) h)
    (hl : IsInternalSetTerm (ω : V) (0 : V) l)
    (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T (insert (internalSetSubsetProofBundle s t h l) Γ) := by
  have hInst := internalSetTaitProvable_subset_instance hSeed hs ht hh hl
  exact hInst.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hInst.sequent)) (by simp)

/-- The empty set is a subset of every native term. All premises use
the same arbitrary native side context. -/
theorem InternalSetTaitProvable.subset_empty_context {T Γ s t : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hEmpty : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst s internalSetEmptyName) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSubsetInstance s t) Γ) := by
  have hΓ := hEmpty.sequent.subset (show Γ ⊆ insert
    (internalSetSyntacticSubst s internalSetEmptyName) Γ by intro p hp; simp [hp])
  have h := (subset_bundle_context hSeed hs ht hs hs hΓ).and_elim_left_context
  exact h.modusPonens_context hEmpty

/-- Inserting a member of the upper set preserves a subset proof. -/
theorem InternalSetTaitProvable.subset_insert_context {T Γ s t h l : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hh : IsInternalSetTerm (ω : V) (0 : V) h)
    (hl : IsInternalSetTerm (ω : V) (0 : V) l)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph s h l) Γ))
    (hMem : InternalSetTaitProvable T (insert (internalSetRel 1 h t) Γ))
    (hSub : InternalSetTaitProvable T (insert (internalSetSubsetInstance l t) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSubsetInstance s t) Γ) := by
  have hΓ := hI.sequent.subset (show Γ ⊆ insert (internalSetInsertGraph s h l) Γ by
    intro p hp; simp [hp])
  have h :=
    (subset_bundle_context hSeed hs ht hh hl hΓ).and_elim_right_context.and_elim_left_context
  exact ((h.modusPonens_context hI).modusPonens_context hMem).modusPonens_context hSub

/-- An inserted point outside the upper set refutes inclusion. -/
theorem InternalSetTaitProvable.not_subset_insert_head_context {T Γ s t h l : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hh : IsInternalSetTerm (ω : V) (0 : V) h)
    (hl : IsInternalSetTerm (ω : V) (0 : V) l)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph s h l) Γ))
    (hNMem : InternalSetTaitProvable T (insert (internalSetNRel 1 h t) Γ)) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetSubsetInstance s t)) Γ) := by
  have hΓ := hI.sequent.subset (show Γ ⊆ insert (internalSetInsertGraph s h l) Γ by
    intro p hp; simp [hp])
  have h :=
    (subset_bundle_context hSeed hs ht hh hl
      hΓ).and_elim_right_context.and_elim_right_context.and_elim_left_context
  exact (h.modusPonens_context hI).modusPonens_context hNMem

/-- A failed inclusion for the old set also refutes inclusion after insertion. -/
theorem InternalSetTaitProvable.not_subset_insert_tail_context {T Γ s t h l : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hh : IsInternalSetTerm (ω : V) (0 : V) h)
    (hl : IsInternalSetTerm (ω : V) (0 : V) l)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph s h l) Γ))
    (hNSub :
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSubsetInstance l t)) Γ)) :
    InternalSetTaitProvable T (insert (internalSetNeg (internalSetSubsetInstance s t)) Γ) := by
  have hΓ := hI.sequent.subset (show Γ ⊆ insert (internalSetInsertGraph s h l) Γ by
    intro p hp; simp [hp])
  have h :=
    (subset_bundle_context hSeed hs ht hh hl
      hΓ).and_elim_right_context.and_elim_right_context.and_elim_right_context.and_elim_left_context
  exact (h.modusPonens_context hI).modusPonens_context hNSub

/-- Extensional equality follows from the two direct subset proofs. -/
theorem InternalSetTaitProvable.eq_of_subsets_context {T Γ s t : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hST : InternalSetTaitProvable T (insert (internalSetSubsetInstance s t) Γ))
    (hTS : InternalSetTaitProvable T (insert (internalSetSubsetInstance t s) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRel 0 s t) Γ) := by
  have hΓ := hST.sequent.subset (show Γ ⊆ insert (internalSetSubsetInstance s t) Γ by
    intro p hp; simp [hp])
  have h1 := (subset_bundle_context hSeed hs ht hs hs
    hΓ).and_elim_right_context.and_elim_right_context
  have h := h1.and_elim_right_context.and_elim_right_context.and_elim_left_context
  exact (h.modusPonens_context hST).modusPonens_context hTS

/-- Failure of inclusion gives a signed native disequality proof. -/
theorem InternalSetTaitProvable.neq_of_not_subset_context {T Γ s t : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSubsetProofSentence} : V))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hNST : InternalSetTaitProvable T (insert (internalSetNeg (internalSetSubsetInstance s t)) Γ)) :
    InternalSetTaitProvable T (insert (internalSetNRel 0 s t) Γ) := by
  have hΓ := hNST.sequent.subset (show Γ
    ⊆ insert (internalSetNeg (internalSetSubsetInstance s t)) Γ by
    intro p hp; simp [hp])
  have h1 := (subset_bundle_context hSeed hs ht hs hs
    hΓ).and_elim_right_context.and_elim_right_context
  have h := h1.and_elim_right_context.and_elim_right_context.and_elim_right_context
  exact h.modusPonens_context hNST
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFNameExistence -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native ZF proves existence of the value denoted by every native HF
name. Rank induction is internal and definable; the raw input, its name,
and the resulting derivation need not be externally standard or finite. -/
theorem internalSetZFProvable_hfName_exists (c : V) :
    InternalSetZFProvable (internalSetExs (internalSetHFName c)) := by
  have hAll : ∀ c : V, True →
      InternalSetZFProvable (internalSetExs (internalSetHFName c)) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ InternalSetZFProvable (internalSetExs (internalSetHFName c))) (by zdef)
    intro c _ ih
    by_cases hc : IsKPair c
    · obtain ⟨x, y, rfl⟩ := hc
      rw [internalSetHFName_kpair]
      exact internalSetZFProvable_insertName_exists
        (internalSetHFName_formula x) (internalSetHFName_formula y)
        (ih x trivial (rank_lt_kpair_left x y)) (ih y trivial (rank_lt_kpair_right x y))
    · rw [internalSetHFName_of_not_pair hc]
      exact internalSetZFProvable_emptyName_exists
  exact hAll c trivial

/-- The actual native name-existence derivation remains valid in any
native theory containing the concrete native ZF axiom set. -/
theorem internalSetTaitProvable_hfName_exists {T : V}
    (hT : (internalSetZFAxioms : V) ⊆ T) (c : V) :
    InternalSetTaitProvable T ({internalSetExs (internalSetHFName c)} : V) :=
  (internalSetZFProvable_hfName_exists c).mono hT

/-- Choice is not used in the construction; this is theory monotonicity. -/
theorem internalSetZFCProvable_hfName_exists (c : V) :
    InternalSetZFCProvable (internalSetExs (internalSetHFName c)) :=
  (internalSetZFProvable_hfName_exists c).to_zfc

/-- The inaccessible extension inherits the same concrete derivation. -/
theorem internalSetZFIProvable_hfName_exists (c : V) :
    InternalSetZFIProvable (internalSetExs (internalSetHFName c)) :=
  (internalSetZFProvable_hfName_exists c).to_zfi

/-- The combined extension inherits name existence without assuming
choice or an inaccessible cardinal in the ambient model. -/
theorem internalSetZFCIProvable_hfName_exists (c : V) :
    InternalSetZFCIProvable (internalSetExs (internalSetHFName c)) :=
  (internalSetZFProvable_hfName_exists c).to_zfi.to_zfci
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetPairGraphCompatibility -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Closed renaming followed by a valid native tuple is substitution
by the selected tuple. The native body itself need not be a quotation. -/
theorem internalSetSubst_closedBoundRename_tuple {n m : ℕ} (σ : Fin n → Fin m)
    {p b : V} (hp : IsInternalSetFormula (∅ : V) (n : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V)) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
      (internalSetClosedBoundRename σ p) =
    internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) 0)
        (fun i ↦ b ‘ ((σ i).val : V))) internalSetFreeIdentityMap p := by
  have hEntries : ∀ i : Fin n, b ‘ ((σ i).val : V) ∈ internalSetTerms (ω : V) 0 := by
    intro i
    exact range_subset_of_mem_function hb _
      (value_mem_range hb ((mem_natCast_iff_exists_fin m _).mpr ⟨σ i, rfl⟩))
  have hCompose : InternalSetSubstMapsComposeOn
      (∅ : V) (n : V) ∅ (m : V) (internalSetClosedBoundRenamingMap σ) ∅ ∅
      (ω : V) 0 b internalSetFreeIdentityMap ω
      0 (quoteInternalAssignment (internalSetTerms (ω : V) 0)
        (fun i ↦ b ‘ ((σ i).val : V))) internalSetFreeIdentityMap ω := by
    refine ⟨ofNat_mem_ω m, zero_mem_ω, zero_mem_ω,
      internalSetClosedBoundRenamingMap_mem_function σ,
      (IsInternalAssignment.empty (internalSetTerms (∅ : V) (m : V))).2,
      hb, internalSetFreeIdentityMap_mem_function,
      (quoteInternalAssignment_valid _ hEntries).2,
      internalSetFreeIdentityMap_mem_function, empty_subset _, empty_subset _, empty_subset _,
        ?_, ?_⟩
    · intro i hi
      obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
      rw [internalSetClosedBoundRenamingMap_value σ j, internalSetTermSubst_bvar]
      exact (quoteInternalAssignment_value _ hEntries j).symm
    · intro i hi
      exact (not_mem_empty hi).elim
  exact internalSetSubst_comp hp hCompose

private theorem subst_empty_sentence {p : V} (hp : IsInternalSetSentence p) :
    internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) 0) (![] : Fin 0 → V))
      internalSetFreeIdentityMap p = p := by
  apply internalSetSubst_eq_self hp
  refine ⟨zero_mem_ω, ?_, internalSetFreeIdentityMap_mem_function, empty_subset _, ?_, ?_⟩
  · exact (quoteInternalAssignment_valid ![] (fun i ↦ Fin.elim0 i)).2
  · intro i hi
    exact (not_mem_empty hi).elim
  · intro i hi
    exact (not_mem_empty hi).elim

/-- The fixed compatibility theorem is instantiated by native tuple
universal elimination. No externally enumerated native terms, large
free-variable embedding, or semantic proof reflection is used. -/
theorem internalSetTaitProvable_pairGraph_compatibility_instance {T z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setBoundedPairCompatibilitySentence} : V))
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    InternalSetTaitProvable T (singleton (internalSetImp
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![z, x, y])
        internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence boundedKPair))
      (internalSetPairGraph z x y))) := by
  let P : V := SetSyntaxQuotation.quoteSetSemisentence boundedKPair
  let Q : V := internalSetClosedGraphCall (n := 3) (m := 3) ![2, 1, 0]
    (SetSyntaxQuotation.quoteSetSemisentence (V := V) kpair.dfn)
  let M : V := SetSyntaxQuotation.quoteSetSemisentence setBoundedPairCompatibilityMatrix
  let σ : Fin 3 → Fin 3 := ![2, 1, 0]
  have hP : IsInternalSetFormula (∅ : V) (3 : V) P :=
    isInternalSetFormula_quoteSetSemisentence _ _
  have hQ : IsInternalSetFormula (∅ : V) (3 : V) Q :=
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) kpair.dfn).closedGraphCall ![2, 1, 0]
  have hM : IsInternalSetFormula (ω : V) (3 : V) M :=
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) setBoundedPairCompatibilityMatrix).mono_free
      (empty_subset _)
  have hMcode : M = internalSetImp P (internalSetClosedBoundRename σ Q) := by
    have hCall : Q = SetSyntaxQuotation.quoteSetSemisentence (V := V) setPairGraphPattern :=
      internalSetClosedGraphCall_quote (V := V) (![(2 : Fin 3), 1, 0]) kpair.dfn
    have hRename := internalSetClosedBoundRename_quote (V := V) σ setPairGraphPattern
    have hσ : (fun i : Fin 3 ↦ (Semiterm.bvar (σ i) : Semiterm ℒₛₑₜ Empty 3)) =
        ![#2, #1, #0] := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl
        (fun k ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) k) j) i
    rw [hσ] at hRename
    change SetSyntaxQuotation.quoteSetSemisentence setBoundedPairCompatibilityMatrix = _
    unfold setBoundedPairCompatibilityMatrix
    rw [show SetSyntaxQuotation.quoteSetSemisentence (V := V)
        (boundedKPair 🡒 Rew.subst ![(#2 : Semiterm ℒₛₑₜ Empty 3), #1, #0] ▹ setPairGraphPattern) =
        internalSetImp P
          (SetSyntaxQuotation.quoteSetSemisentence
            (Rew.subst ![(#2 : Semiterm ℒₛₑₜ Empty 3), #1, #0] ▹ setPairGraphPattern)) from
      (internalSetImp_quoteFormula Empty.elim boundedKPair _).symm]
    rw [← hRename, ← hCall]
  have hAll1 : IsInternalSetFormula (ω : V) (2 : V) (internalSetAll M) :=
    isInternalSetFormula_all_iff.mpr ⟨ofNat_mem_ω 2, hM⟩
  have hAll2 : IsInternalSetFormula (ω : V) (1 : V) (internalSetAll (internalSetAll M)) :=
    isInternalSetFormula_all_iff.mpr ⟨ofNat_mem_ω 1, hAll1⟩
  have hSentence : IsInternalSetSentence (internalSetAll (internalSetAll (internalSetAll M))) := by
    exact isInternalSetFormula_quoteSetSemisentence (∅ : V) setBoundedPairCompatibilitySentence
  have hSeed0 : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) 0) (![] : Fin 0 → V))
        internalSetFreeIdentityMap (internalSetAll (internalSetAll (internalSetAll M)))) ∅) := by
    rw [subst_empty_sentence hSentence, insert_empty_eq]
    exact hSeed
  have hY := hSeed0.all_elim_subst_quote hAll2 (fun i ↦ Fin.elim0 i) hy
  have hX := hY.all_elim_subst_quote hAll1 (by simpa using hy) hx
  have hZ := hX.all_elim_subst_quote hM
    (by simp [Fin.forall_fin_succ, hx, hy]) hz
  have hTuple : (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![z, x, y]) ∈
      internalSetTerms (ω : V) 0 ^ (3 : V) :=
    (quoteInternalAssignment_valid ![z, x, y]
      (by simp [Fin.forall_fin_succ, mem_internalSetTerms, hz, hx, hy])).2
  have hRename := internalSetSubst_closedBoundRename_tuple σ hQ hTuple
  have hSelected : (fun i : Fin 3 ↦
      (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![z, x, y]) ‘ ((σ i).val : V)) =
      ![y, x, z] := by
    funext i
    exact Fin.cases (quoteInternalAssignment_value _ (by
      simp [Fin.forall_fin_succ, mem_internalSetTerms, hz, hx, hy]) (2 : Fin 3))
      (fun j ↦ Fin.cases
        (quoteInternalAssignment_value _ (by
          simp [Fin.forall_fin_succ, mem_internalSetTerms, hz, hx, hy]) (1 : Fin 3))
        (fun k ↦ Fin.cases
          (quoteInternalAssignment_value _ (by
            simp [Fin.forall_fin_succ, mem_internalSetTerms, hz, hx, hy]) (0 : Fin 3))
          (fun l ↦ Fin.elim0 l) k) j) i
  rw [hSelected] at hRename
  rw [hMcode] at hZ
  unfold internalSetImp at hZ ⊢
  simp only [internalSetSubst, internalSetSubstAt_or zero_mem_ω,
    internalSetSubstAt_neg hP zero_mem_ω] at hZ
  change InternalSetTaitProvable T (insert
    (internalSetOr
      (internalSetNeg (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![z, x, y])
        internalSetFreeIdentityMap P))
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![z, x, y])
        internalSetFreeIdentityMap (internalSetClosedBoundRename σ Q))) ∅) at hZ
  rw [hRename, insert_empty_eq] at hZ
  exact hZ

/-- Convert a direct bounded ordered-pair proof into the literal graph
conjunct needed by PairName, without changing its native context. -/
theorem InternalSetTaitProvable.pairGraph_of_bounded {T Γ z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setBoundedPairCompatibilitySentence} : V))
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (h : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![z, x, y])
        internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence boundedKPair)) Γ)) :
    InternalSetTaitProvable T (insert (internalSetPairGraph z x y) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro p hp; simp [hp])
  have hInst := internalSetTaitProvable_pairGraph_compatibility_instance hSeed hz hx hy
  have hInstΓ := hInst.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hInst.sequent))
    (fun _ hq ↦ mem_insert.mpr (.inl (mem_singleton_iff.mp hq)))
  exact hInstΓ.modusPonens_context h
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetPairNameExistence -/

namespace FFL.FirstOrder.SetTheory
section
/-- One fixed external ordered-pair existence seed, retaining the
formula-call wrapper that occurs in the native PairName constructor. -/
def setPairingExistenceSentence : Sentence ℒₛₑₜ :=
  f“∀ x y, ∃ z, !kpair.dfn z x y”

theorem zf_provable_pairingExistenceSentence : 𝗭𝗙 ⊢ setPairingExistenceSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simp [setPairingExistenceSentence, models_iff]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem internalSetZFProvable_pairingExistenceSentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setPairingExistenceSentence) :=
  internalSetZFProvable_of_provable zf_provable_pairingExistenceSentence

private theorem fresh_term (n : ℕ) :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (n : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, ofNat_mem_ω n⟩

private def syntacticKPair : Semiproposition ℒₛₑₜ 3 := kpair.dfn

private def pairingBody : Semiproposition ℒₛₑₜ 1 :=
  ⤫formula(faf)[ z | y x | !syntacticKPair z x y ]

private theorem pairing_instance {T : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setPairingExistenceSentence} : V)) :
    InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V))
          (f“y x | ∃ z, !syntacticKPair z x y” : Proposition ℒₛₑₜ))) := by
  let c : ℕ → V := fun i ↦ (i : V)
  let φ : Semiproposition ℒₛₑₜ 2 := f“y x. ∃ z, !syntacticKPair z x y”
  have hSeed' : InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀¹* φ))) := hSeed
  exact InternalSetTaitProvable.allClosure_elim_quote c ofNat_mem_ω φ ![&0, &1] hSeed'

private theorem pairGraph_fresh :
    internalSetPairGraph (internalSetFvar (0 : V))
      (internalSetFvar (2 : V)) (internalSetFvar (1 : V)) =
      internalSetSyntacticFree
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) pairingBody) := by
  let θ : Semisentence ℒₛₑₜ 3 := f“y x z. !kpair.dfn z x y”
  unfold internalSetPairGraph
  rw [internalSetClosedGraphCall_quote]
  change internalSetSubst (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0)
      (fun i : Fin 3 ↦ internalSetFvar (((![1, 2, 0] : Fin 3 → ℕ) i : ℕ) : V)))
    internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence θ) = _
  rw [internalSetSubst_quoteSetSemisentence_fvars (fun i : ℕ ↦ (i : V))
    ofNat_mem_ω (![1, 2, 0] : Fin 3 → ℕ) θ]
  exact (internalSetSyntacticFree_quoteFormula pairingBody).symm

private theorem shift_instance {p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) (n : ℕ) :
    internalSetSyntacticShift (internalSetSyntacticSubst (internalSetFvar (n : V)) p) =
      internalSetSyntacticSubst (internalSetFvar ((n + 1 : ℕ) : V)) p := by
  simpa only [internalSetTermFreeShift_fvar (ofNat_mem_ω n), num_succ_def, cast_zero_def] using
    internalSetSyntacticShift_subst_of_closed hp (fresh_term (V := V) n)

/-- Actual native PairName existence from arbitrary native child
existence proofs. Only a fixed external pairing theorem is quoted.
The three witness eliminations shift every pre-existing assumption. -/
theorem internalSetTaitProvable_pairName_exists {T a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hA : InternalSetTaitProvable T ({internalSetExs a} : V))
    (hB : InternalSetTaitProvable T ({internalSetExs b} : V))
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setPairingExistenceSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetExs (internalSetPairName a b)} : V) := by
  let G : V := internalSetExs (internalSetPairName a b)
  let A : ℕ → V := fun n ↦ internalSetSyntacticSubst (internalSetFvar (n : V)) a
  let B : ℕ → V := fun n ↦ internalSetSyntacticSubst (internalSetFvar (n : V)) b
  let j : V := SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
    SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) pairingBody
  let I : V := internalSetSyntacticFree j
  have ha' := ha.mono_free (empty_subset (ω : V))
  have hb' := hb.mono_free (empty_subset (ω : V))
  have hAform (n : ℕ) : IsInternalSetOpenFormula (A n) := ha'.syntacticSubst (fresh_term n)
  have hBform (n : ℕ) : IsInternalSetOpenFormula (B n) := hb'.syntacticSubst (fresh_term n)
  have hG : IsInternalSetSentence G :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω, by
      simpa only [succ_zero_eq_one] using ha.pairName hb⟩
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hj : IsInternalSetFormula (ω : V) (1 : V) j :=
    IsInternalSetFormula.quoteFormula _ ofNat_mem_ω pairingBody
  have hI : IsInternalSetOpenFormula I := hj.syntacticFree
  let ΓA : V := insert (internalSetNeg (A 0)) ({G} : V)
  let ΓB : V := insert (internalSetNeg (B 0))
    (insert (internalSetNeg (A 1)) ({G} : V))
  let ΓZ : V := insert (internalSetNeg I)
    (insert (internalSetNeg (B 1)) (insert (internalSetNeg (A 2)) ({G} : V)))
  have hΓA : IsInternalSetSequent ΓA :=
    (isInternalSetSequent_singleton_iff.mpr hG').insert (hAform 0).neg
  have hΓB : IsInternalSetSequent ΓB :=
    ((isInternalSetSequent_singleton_iff.mpr hG').insert (hAform 1).neg).insert (hBform 0).neg
  have hΓZ : IsInternalSetSequent ΓZ :=
    (((isInternalSetSequent_singleton_iff.mpr hG').insert (hAform 2).neg).insert
      (hBform 1).neg).insert hI.neg
  have hPosA : InternalSetTaitProvable T (insert (A 2) ΓZ) :=
    internalSetTaitProvable_closed (p := A 2) (hΓZ.insert (hAform 2))
      (by simp [ΓZ]) (by simp [ΓZ])
  have hPosB : InternalSetTaitProvable T (insert (B 1) ΓZ) :=
    internalSetTaitProvable_closed (p := B 1) (hΓZ.insert (hBform 1))
      (by simp [ΓZ]) (by simp [ΓZ])
  have hPosI : InternalSetTaitProvable T (insert I ΓZ) :=
    internalSetTaitProvable_closed (p := I) (hΓZ.insert hI)
      (by simp [ΓZ]) (by simp [ΓZ])
  have hCaseZ : InternalSetTaitProvable T ΓZ := by
    have hGraph : InternalSetTaitProvable T (insert
        (internalSetPairGraph (internalSetFvar (0 : V))
          (internalSetFvar (2 : V)) (internalSetFvar (1 : V))) ΓZ) := by
      rw [pairGraph_fresh]
      exact hPosI
    have hPair := InternalSetTaitProvable.pairName_intro ha hb
      (fresh_term 0) (fresh_term 2) (fresh_term 1) hPosA hPosB hGraph hRefl hSymm hRel
    have hEx := InternalSetTaitProvable.exs_intro_context
      ((ha.pairName hb).mono_free (empty_subset _)) (fresh_term 0) hΓZ hPair
    exact hEx.weaken hΓZ (by simp [ΓZ, G])
  have hCaseB : InternalSetTaitProvable T ΓB := by
    have hJ := pairing_instance hSeed
    have hJ' : InternalSetTaitProvable T (insert (internalSetExs j) ΓB) :=
      hJ.weaken (hΓB.insert (isInternalSetFormula_exs_iff.mpr
        ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hj⟩))
        (fun _ hq ↦ mem_insert.mpr (.inl (mem_singleton_iff.mp hq)))
    apply hJ'.exs_elim hj hΓB
    simpa only [ΓB, ΓZ, I, internalSetShiftSequent_insert,
      internalSetSyntacticShift_neg (hBform 0), internalSetSyntacticShift_neg (hAform 1),
      shift_instance hb 0, shift_instance ha 1, A, B,
      internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
        (by intro p hp; exact (mem_singleton_iff.mp hp) ▸ hG)] using hCaseZ
  have hCaseA : InternalSetTaitProvable T ΓA := by
    have hB' := hB.weaken
      (hΓA.insert (isInternalSetSequent_singleton_iff.mp hB.sequent)) (by simp)
    apply hB'.exs_elim hb' hΓA
    rw [internalSetSyntacticFree_eq_subst_of_closed hb]
    have hShiftA : internalSetSyntacticShift (internalSetNeg (A 0)) = internalSetNeg (A 1) := by
      rw [internalSetSyntacticShift_neg (hAform 0)]
      simpa only [A, Nat.zero_add] using congrArg internalSetNeg (shift_instance ha 0)
    have hEqSeq : insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) b))
        (internalSetShiftSequent ΓA) = ΓB := by
      dsimp only [ΓA, ΓB, B]
      rw [internalSetShiftSequent_insert, hShiftA,
        internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
          (by intro p hp; exact (mem_singleton_iff.mp hp) ▸ hG)]
      rfl
    exact hEqSeq.symm ▸ hCaseB
  have hA' := hA.weaken ((isInternalSetSequent_singleton_iff.mpr hG').insert
    (isInternalSetSequent_singleton_iff.mp hA.sequent)) (by simp)
  apply hA'.exs_elim ha' (isInternalSetSequent_singleton_iff.mpr hG')
  rw [internalSetSyntacticFree_eq_subst_of_closed ha,
    internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
      (by intro p hp; exact (mem_singleton_iff.mp hp) ▸ hG)]
  exact hCaseA

/-- ZF PairName existence uses actual native proofs for both children. -/
theorem internalSetZFProvable_pairName_exists {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hA : InternalSetZFProvable (internalSetExs a))
    (hB : InternalSetZFProvable (internalSetExs b)) :
    InternalSetZFProvable (internalSetExs (internalSetPairName a b)) :=
  internalSetTaitProvable_pairName_exists ha hb hA hB
    internalSetZFProvable_pairingExistenceSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSuccGraphCompatibility -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- A genuinely membership-bounded successor graph, output first. -/
def boundedSuccessor : Semisentence ℒₛₑₜ 2 := boundedInsertGraph #0 #1 #1

theorem boundedSuccessor_membershipBounded : IsMembershipBounded boundedSuccessor :=
  boundedInsertGraph_membershipBounded _ _ _

/-- Fixed compatibility with the literal graph call, in child,output order. -/
def setSuccessorCompatibilityMatrix : Semisentence ℒₛₑₜ 2 :=
  boundedInsertGraph #1 #0 #0 🡒 (f“x z. !isSucc z x” : Semisentence ℒₛₑₜ 2)

def setSuccessorCompatibilitySentence : Sentence ℒₛₑₜ :=
  ∀¹* setSuccessorCompatibilityMatrix

theorem zf_provable_successorCompatibilitySentence :
    𝗭𝗙 ⊢ setSuccessorCompatibilitySentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simp [setSuccessorCompatibilitySentence, setSuccessorCompatibilityMatrix,
    models_iff, eval_boundedInsertGraph_iff, SetTheory.succ]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The direct bounded graph instance uses output,child order. It is not
identified definitionally with the unbounded literal graph-call code. -/
noncomputable def internalSetBoundedSuccGraph (z x : V) : V :=
  internalSetSubst (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![z, x])
    internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence boundedSuccessor)

theorem internalSetBoundedSuccGraph_formula {z x : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x) :
    IsInternalSetOpenFormula (internalSetBoundedSuccGraph z x) := by
  apply ((isInternalSetFormula_quoteSetSemisentence (∅ : V) boundedSuccessor).mono_free
    (empty_subset (ω : V))).subst zero_mem_ω _ internalSetFreeIdentityMap_mem_function
  exact (quoteInternalAssignment_valid ![z, x]
    (by simp [Fin.forall_fin_succ, mem_internalSetTerms, hz, hx])).2

theorem internalSetZFProvable_successorCompatibilitySentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setSuccessorCompatibilitySentence) :=
  internalSetZFProvable_of_provable zf_provable_successorCompatibilitySentence

private def freeIsSucc : Semiformula ℒₛₑₜ (Fin 2) 2 := Rewriting.emb isSucc

private theorem boundedSuccGraph_quote {ξ : Type*} (c : ξ → V)
    (hc : ∀ i, c i ∈ (ω : V)) (z x : ξ) :
    internalSetBoundedSuccGraph (internalSetFvar (c z)) (internalSetFvar (c x)) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c
        (Rew.embSubsts ![(Semiterm.fvar z : Semiterm ℒₛₑₜ ξ 0),
          Semiterm.fvar x] ▹ boundedSuccessor) := by
  let u : Fin 2 → Semiterm ℒₛₑₜ ξ 0 := ![Semiterm.fvar z, Semiterm.fvar x]
  have hφ := isInternalSetFormula_quoteSetSemisentence (∅ : V) boundedSuccessor
  have hu := quoteInternalBoundSubstitution_mem_function c hc u
  unfold internalSetBoundedSuccGraph
  change internalSetSubst (ω : V) 0
    (quoteInternalBoundSubstitution c (ω : V) u) internalSetFreeIdentityMap
    (SetSyntaxQuotation.quoteSetSemisentence boundedSuccessor) = _
  rw [internalSetSubst_eq_of_agree hφ zero_mem_ω zero_mem_ω hu hu
    internalSetFreeIdentityMap_mem_function
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    (empty_subset _) (empty_subset _) (fun _ _ ↦ rfl)
    (fun _ h ↦ (not_mem_empty h).elim)]
  simpa only [cast_zero_def] using
    internalSetSubst_quoteSetSemisentence_embSubsts c hc u boundedSuccessor

/-- The actual fixed theorem is instantiated at arbitrary native terms.
The two free labels may coincide; no injectivity or standardness is used. -/
theorem internalSetTaitProvable_boundedSuccGraph_to_succGraph {T z x : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSuccessorCompatibilitySentence} : V))
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x) :
    InternalSetTaitProvable T
      ({internalSetImp (internalSetBoundedSuccGraph z x) (internalSetSuccGraph z x)} : V) := by
  obtain ⟨zi, hzi, rfl⟩ := hz.exists_fvar_of_zero
  obtain ⟨xi, hxi, rfl⟩ := hx.exists_fvar_of_zero
  let c : Fin 2 → V := ![zi, xi]
  have hc : ∀ i, c i ∈ (ω : V) := by
    simp [c, Fin.forall_fin_succ, hzi, hxi]
  let φ : Semiformula ℒₛₑₜ (Fin 2) 2 :=
    boundedInsertGraph #1 #0 #0 🡒 (f“x z. !freeIsSucc z x” : Semiformula ℒₛₑₜ (Fin 2) 2)
  have hSeed' : InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀¹* φ))) := hSeed
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    ![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0), &0] hSeed'
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      (φ ⇜ ![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0), &0]) =
      internalSetImp
        (internalSetBoundedSuccGraph (internalSetFvar zi) (internalSetFvar xi))
        (internalSetSuccGraph (internalSetFvar zi) (internalSetFvar xi)) := by
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      ((Rew.embSubsts ![(&0 : Semiterm ℒₛₑₜ (Fin 2) 0), &1] ▹ boundedSuccessor) 🡒
        (Rew.embSubsts ![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0), &0] ▹
          (f“x z. !isSucc z x” : Semisentence ℒₛₑₜ 2))) = _
    rw [← internalSetImp_quoteFormula,
      ← boundedSuccGraph_quote c hc (0 : Fin 2) 1,
      ← internalSetSuccGraph_quote c hc (0 : Fin 2) 1]
    rfl
  exact hCode ▸ hInst

/-- Contextual modus ponens retains every supplied side formula while
changing only the bounded graph proof to the literal successor graph. -/
theorem InternalSetTaitProvable.succGraph_of_bounded {T Γ z x : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSuccessorCompatibilitySentence} : V))
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hB : InternalSetTaitProvable T (insert (internalSetBoundedSuccGraph z x) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSuccGraph z x) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hB.sequent.subset (by intro p hp; simp [hp])
  have h := internalSetTaitProvable_boundedSuccGraph_to_succGraph hSeed hz hx
  have h' := h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent)) (by simp)
  exact h'.modusPonens_context hB

theorem internalSetZFTaitProvable_succGraph_of_bounded {Γ z x : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hB : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetBoundedSuccGraph z x) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSuccGraph z x) Γ) :=
  .succGraph_of_bounded internalSetZFProvable_successorCompatibilitySentence hz hx hB
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetInsertNameUniqueness -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem fvar_term (n : ℕ) :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (n : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, ofNat_mem_ω n⟩

private noncomputable def insertBody (a b : V) : V :=
  internalSetAnd (internalSetClosedGraphCall (m := 3) ![1] a)
    (internalSetAnd (internalSetClosedGraphCall (m := 3) ![0] b)
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2, 1, 0]
        (SetSyntaxQuotation.quoteSetSemisentence (V := V) isInsert)))

private theorem insertBody_formula {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) :
    IsInternalSetFormula (∅ : V) (3 : V) (insertBody a b) :=
  isInternalSetFormula_and_iff.mpr ⟨ha.closedGraphCall ![1],
    isInternalSetFormula_and_iff.mpr ⟨hb.closedGraphCall ![0],
      (isInternalSetFormula_quoteSetSemisentence (∅ : V) isInsert).closedGraphCall ![2, 1, 0]⟩⟩

private theorem identity_of_neg_mem {T Γ p : V} (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetOpenFormula p) (hn : internalSetNeg p ∈ Γ) :
    InternalSetTaitProvable T (insert p Γ) :=
  internalSetTaitProvable_closed (p := p) (hΓ.insert hp) (by simp) (by simp [hn])

private theorem cut_three {T Γ p q r : V}
    (hP : InternalSetTaitProvable T (insert p Γ))
    (hQ : InternalSetTaitProvable T (insert q Γ))
    (hR : InternalSetTaitProvable T (insert r Γ))
    (hCase : InternalSetTaitProvable T
      (insert (internalSetNeg p) (insert (internalSetNeg q) (insert (internalSetNeg r) Γ)))) :
    InternalSetTaitProvable T Γ := by
  have hΓ : IsInternalSetSequent Γ := hP.sequent.subset (by intro u hu; simp [hu])
  have hp := hP.sequent.2 p (by simp)
  have hq := hQ.sequent.2 q (by simp)
  have hr := hR.sequent.2 r (by simp)
  let Δ : V := insert (internalSetNeg q) (insert (internalSetNeg r) Γ)
  have hΔ : IsInternalSetSequent Δ := (hΓ.insert hr.neg).insert hq.neg
  have hP' : InternalSetTaitProvable T (insert p Δ) :=
    hP.weaken (hΔ.insert hp) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hu))))))
  have hQR : InternalSetTaitProvable T Δ := hP'.cut hCase hΔ hp
  have hQ' : InternalSetTaitProvable T (insert q (insert (internalSetNeg r) Γ)) :=
    hQ.weaken ((hΓ.insert hr.neg).insert hq) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hu))))
  have hR' : InternalSetTaitProvable T (insert (internalSetNeg r) Γ) :=
    hQ'.cut hQR (hΓ.insert hr.neg) hq
  exact hR.cut hR' hΓ hr

/-- Genuine two-witness elimination for an insertion name instance. Its
case sees both direct native child bodies and the exact wrapped insertion
graph, after shifting every original free term and side formula twice. -/
theorem InternalSetTaitProvable.insertName_elim {T Γ a b s : V}
    (h : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst s (internalSetInsertName a b)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (1 : V)) a))
        (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) b))
          (insert (internalSetNeg (internalSetInsertGraph
            (internalSetTermFreeShift (internalSetTermFreeShift s))
            (internalSetFvar (1 : V)) (internalSetFvar (0 : V))))
            (internalSetShiftSequent (internalSetShiftSequent Γ)))))) :
    InternalSetTaitProvable T Γ := by
  let C : V := insertBody a b
  let Q : V := internalSetSubstAt (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![s])
    internalSetFreeIdentityMap (1 : V) (internalSetExs C)
  let R : V := internalSetSubstAt (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0)
      ![internalSetFvar (0 : V), internalSetTermFreeShift s])
    internalSetFreeIdentityMap (1 : V) C
  let β : V := quoteInternalAssignment (internalSetTerms (ω : V) 0)
    ![internalSetFvar (0 : V), internalSetFvar (1 : V),
      internalSetTermFreeShift (internalSetTermFreeShift s)]
  have hC : IsInternalSetFormula (∅ : V) (3 : V) C := insertBody_formula ha hb
  have hExC : IsInternalSetFormula (∅ : V) (2 : V) (internalSetExs C) :=
    isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 2, hC⟩
  have hMain : internalSetSyntacticSubst s (internalSetInsertName a b) =
      internalSetExs Q := by
    rw [internalSetSyntacticSubst_eq_quoteAssignment hs]
    exact internalSetSubst_exs _ _ _ _ _
  have hOpenQ : internalSetSyntacticFree Q = internalSetExs R := by
    rw [internalSetSyntacticFree_substBody_quote ![s] hExC (by simpa using hs),
      internalSetSubst_exs]
    rfl
  have hOpenR : internalSetSyntacticFree R =
      internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap C := by
    rw [internalSetSyntacticFree_substBody_quote
      ![internalSetFvar (0 : V), internalSetTermFreeShift s] hC
      (by simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.forall_fin_zero, and_true]; exact ⟨fvar_term 0, hs.termFreeShift⟩)]
    congr 2
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · change internalSetTermFreeShift (internalSetFvar (0 : V)) = internalSetFvar (1 : V)
        rw [internalSetTermFreeShift_fvar zero_mem_ω]
        exact congrArg internalSetFvar (num_succ_def (V := V) 0).symm
      · exact Fin.cases rfl (fun z ↦ Fin.elim0 z) k
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro p hp; simp [hp])
  have hSource := h.sequent.2
    (internalSetSyntacticSubst s (internalSetInsertName a b)) (by simp)
  rw [hMain] at hSource
  have hQ : IsInternalSetFormula (ω : V) (1 : V) Q := by
    simpa only [succ_zero_eq_one] using (isInternalSetFormula_exs_iff.mp hSource).2
  have hR : IsInternalSetFormula (ω : V) (1 : V) R := by
    have hQR := hQ.syntacticFree
    rw [hOpenQ] at hQR
    simpa only [succ_zero_eq_one] using (isInternalSetFormula_exs_iff.mp hQR).2
  let Δ : V := insert (internalSetNeg (internalSetSyntacticFree R))
    (internalSetShiftSequent (internalSetShiftSequent Γ))
  have hΔ : IsInternalSetSequent Δ := hΓ.shift.shift.insert hR.syntacticFree.neg
  have hId := identity_of_neg_mem (T := T) hΔ hR.syntacticFree (by simp [Δ])
  rw [hOpenR] at hId
  have hId' : InternalSetTaitProvable T
      (insert (internalSetAnd
        (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
          (internalSetClosedGraphCall (m := 3) ![1] a))
        (internalSetAnd (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
          (internalSetClosedGraphCall (m := 3) ![0] b))
          (internalSetInsertGraph (internalSetTermFreeShift (internalSetTermFreeShift s))
            (internalSetFvar (1 : V)) (internalSetFvar (0 : V))))) Δ) := by
    simpa only [C, insertBody, internalSetInsertGraph, internalSetSubst,
      internalSetSubstAt_and zero_mem_ω] using hId
  have hβentries : ∀ i : Fin 3,
      (![internalSetFvar (0 : V), internalSetFvar (1 : V),
        internalSetTermFreeShift (internalSetTermFreeShift s)] i) ∈
          internalSetTerms (ω : V) 0 := by
    simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.forall_fin_zero, and_true]
    exact ⟨mem_internalSetTerms.mpr (fvar_term 0),
      mem_internalSetTerms.mpr (fvar_term 1),
        mem_internalSetTerms.mpr hs.termFreeShift.termFreeShift⟩
  have hβ : β ∈ internalSetTerms (ω : V) 0 ^ (3 : V) :=
    (quoteInternalAssignment_valid _ hβentries).2
  have hA : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetFvar (1 : V)) a) Δ) := by
    have hAc := hId'.and_elim_left_context
    have hA' := hAc.closedGraphCall_elim (m := 3) ![1] ha hβ hRefl
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (1 : V)) a) Δ) at hA'
    rw [show β ‘ (1 : V) = internalSetFvar (1 : V) from
      quoteInternalAssignment_value_fin _ hβentries (1 : Fin 3)] at hA'
    exact hA'
  have hB : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) b) Δ) := by
    have hBc := hId'.and_elim_right_context.and_elim_left_context
    have hB' := hBc.closedGraphCall_elim (m := 3) ![0] hb hβ hRefl
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (0 : V)) b) Δ) at hB'
    rw [show β ‘ (0 : V) = internalSetFvar (0 : V) from
      quoteInternalAssignment_value_fin _ hβentries (0 : Fin 3)] at hB'
    exact hB'
  have hI := hId'.and_elim_right_context.and_elim_right_context
  have hCase' : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (1 : V)) a))
        (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) b))
          (insert (internalSetNeg (internalSetInsertGraph
            (internalSetTermFreeShift (internalSetTermFreeShift s))
            (internalSetFvar (1 : V)) (internalSetFvar (0 : V)))) Δ))) := by
    have hAf : IsInternalSetOpenFormula
        (internalSetSyntacticSubst (internalSetFvar (1 : V)) a) := hA.sequent.2 _ (by simp)
    have hBf : IsInternalSetOpenFormula
        (internalSetSyntacticSubst (internalSetFvar (0 : V)) b) := hB.sequent.2 _ (by simp)
    have hIf : IsInternalSetOpenFormula (internalSetInsertGraph
        (internalSetTermFreeShift (internalSetTermFreeShift s))
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))) := hI.sequent.2 _ (by simp)
    apply hCase.weaken (((hΔ.insert hIf.neg).insert hBf.neg).insert hAf.neg)
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · simp
    rcases mem_insert.mp hp with rfl | hp
    · simp
    rcases mem_insert.mp hp with rfl | hp
    · simp
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr
      (mem_insert.mpr (.inr hp)))))))
  have hCaseR : InternalSetTaitProvable T Δ := cut_three hA hB hI hCase'
  have hNegR : InternalSetTaitProvable T
      (insert (internalSetAll (internalSetNeg R)) (internalSetShiftSequent Γ)) := by
    apply InternalSetTaitProvable.all_intro_context hR.neg hΓ.shift
    rw [internalSetSyntacticFree_neg hR]
    exact hCaseR
  rw [hMain] at h
  apply h.exs_elim hQ hΓ
  rw [hOpenQ, internalSetNeg_exs]
  exact hNegR

private theorem mem_shift_twice {p Γ : V} (hp : p ∈ Γ) :
    internalSetSyntacticShift (internalSetSyntacticShift p) ∈
      internalSetShiftSequent (internalSetShiftSequent Γ) :=
  mem_internalSetShiftSequent.mpr
    ⟨internalSetSyntacticShift p, mem_internalSetShiftSequent.mpr ⟨p, hp, rfl⟩, rfl⟩

private noncomputable def shiftTerm2 (t : V) : V :=
  internalSetTermFreeShift (internalSetTermFreeShift t)

private theorem shiftTerm2_fvar (n : ℕ) :
    shiftTerm2 (internalSetFvar (n : V)) = internalSetFvar ((n + 2 : ℕ) : V) := by
  unfold shiftTerm2
  rw [internalSetTermFreeShift_fvar (ofNat_mem_ω n),
    internalSetTermFreeShift_fvar (ω_succ_closed (ofNat_mem_ω n))]
  simp only [num_succ_def]

private theorem shift_instance_twice {p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetSyntacticSubst t p)) =
      internalSetSyntacticSubst (shiftTerm2 t) p := by
  rw [internalSetSyntacticShift_subst_of_closed hp ht,
    internalSetSyntacticShift_subst_of_closed hp ht.termFreeShift]
  rfl

private theorem shift_neg_twice {p : V} (hp : IsInternalSetOpenFormula p) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetNeg p)) =
      internalSetNeg (internalSetSyntacticShift (internalSetSyntacticShift p)) := by
  rw [internalSetSyntacticShift_neg hp, internalSetSyntacticShift_neg hp.syntacticShift]

private theorem shift_graph_twice {z x y : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetInsertGraph z x y)) =
      internalSetInsertGraph (shiftTerm2 z) (shiftTerm2 x) (shiftTerm2 y) := by
  rw [internalSetSyntacticShift_insertGraph hz hx hy,
    internalSetSyntacticShift_insertGraph hz.termFreeShift hx.termFreeShift hy.termFreeShift]
  rfl

private theorem shift_rel_twice (r s t : V) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetRel r s t)) =
      internalSetRel r (shiftTerm2 s) (shiftTerm2 t) := by
  rw [internalSetSyntacticShift_rel, internalSetSyntacticShift_rel]
  rfl

/-- Insertion preserves proof-theoretic uniqueness. Four genuine child
witnesses are opened; child uniqueness and the fixed six-term insertion
congruence proof then identify the two outputs. No existence premise or
semantic identification of native name formulas is used. -/
theorem InternalSetNameUnique.insertName {T a b : V}
    (hUa : InternalSetNameUnique T a) (hUb : InternalSetNameUnique T b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertCongruenceSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetNameUnique T (internalSetInsertName a b) := by
  intro s t hs ht
  let N : V := internalSetInsertName a b
  let Γ : V := insert (internalSetNeg (internalSetSyntacticSubst s N))
    (insert (internalSetNeg (internalSetSyntacticSubst t N))
      ({internalSetRel (0 : V) s t} : V))
  let Ξ : V := insert
    (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (1 : V)) a))
    (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) b))
      (insert (internalSetNeg (internalSetInsertGraph (shiftTerm2 s)
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))))
        (internalSetShiftSequent (internalSetShiftSequent Γ))))
  let Ω : V := insert
    (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (1 : V)) a))
    (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) b))
      (insert (internalSetNeg (internalSetInsertGraph (shiftTerm2 (shiftTerm2 t))
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))))
        (internalSetShiftSequent (internalSetShiftSequent Ξ))))
  have hN : IsInternalSetFormula (∅ : V) (1 : V) N := ha.insertName hb
  have hS := (hN.mono_free (empty_subset (ω : V))).syntacticSubst hs
  have hT := (hN.mono_free (empty_subset (ω : V))).syntacticSubst ht
  have hE : IsInternalSetOpenFormula (internalSetRel (0 : V) s t) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hs, ht⟩
  have hΓ : IsInternalSetSequent Γ :=
    ((isInternalSetSequent_singleton_iff.mpr hE).insert hT.neg).insert hS.neg
  have haF (n : ℕ) : IsInternalSetOpenFormula
      (internalSetSyntacticSubst (internalSetFvar (n : V)) a) :=
    (ha.mono_free (empty_subset _)).syntacticSubst (fvar_term n)
  have hbF (n : ℕ) : IsInternalSetOpenFormula
      (internalSetSyntacticSubst (internalSetFvar (n : V)) b) :=
    (hb.mono_free (empty_subset _)).syntacticSubst (fvar_term n)
  have hs2 : IsInternalSetTerm (ω : V) (0 : V) (shiftTerm2 s) := hs.termFreeShift.termFreeShift
  have ht2 : IsInternalSetTerm (ω : V) (0 : V) (shiftTerm2 t) := ht.termFreeShift.termFreeShift
  have hs4 : IsInternalSetTerm (ω : V) (0 : V) (shiftTerm2 (shiftTerm2 s)) :=
    hs2.termFreeShift.termFreeShift
  have ht4 : IsInternalSetTerm (ω : V) (0 : V) (shiftTerm2 (shiftTerm2 t)) :=
    ht2.termFreeShift.termFreeShift
  have hIs := internalSetInsertGraph_formula hs2 (fvar_term (V := V) 1) (fvar_term (V := V) 0)
  have hIt := internalSetInsertGraph_formula ht4 (fvar_term (V := V) 1) (fvar_term (V := V) 0)
  have hΞ : IsInternalSetSequent Ξ :=
    ((hΓ.shift.shift.insert hIs.neg).insert (hbF 0).neg).insert (haF 1).neg
  have hΩ : IsInternalSetSequent Ω :=
    ((hΞ.shift.shift.insert hIt.neg).insert (hbF 0).neg).insert (haF 1).neg
  have hSpos := identity_of_neg_mem (T := T) hΓ hS (by simp [Γ])
  have hTpos := identity_of_neg_mem (T := T) hΓ hT (by simp [Γ])
  have hTshift := hTpos.shift.shift
  rw [internalSetShiftSequent_insert, internalSetShiftSequent_insert,
    shift_instance_twice hN ht] at hTshift
  have hTinner : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (shiftTerm2 t) N) Ξ) :=
    hTshift.weaken (hΞ.insert ((hN.mono_free (empty_subset _)).syntacticSubst ht2)) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr
          (mem_insert.mpr (.inr hp))))))))
  apply hSpos.insertName_elim ha hb hs hRefl
  change InternalSetTaitProvable T Ξ
  apply hTinner.insertName_elim ha hb ht2 hRefl
  change InternalSetTaitProvable T Ω
  have hNegA3 : internalSetNeg
      (internalSetSyntacticSubst (internalSetFvar (3 : V)) a) ∈ Ω := by
    have hh := mem_shift_twice (Γ := Ξ)
      (p := internalSetNeg (internalSetSyntacticSubst (internalSetFvar (1 : V)) a))
      (by simp [Ξ])
    change internalSetSyntacticShift (internalSetSyntacticShift
      (internalSetNeg (internalSetSyntacticSubst (internalSetFvar ((1 : ℕ) : V)) a))) ∈
        internalSetShiftSequent (internalSetShiftSequent Ξ) at hh
    rw [shift_neg_twice (haF 1), shift_instance_twice ha (fvar_term 1), shiftTerm2_fvar] at hh
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hh)))))
  have hNegB2 : internalSetNeg
      (internalSetSyntacticSubst (internalSetFvar (2 : V)) b) ∈ Ω := by
    have hh := mem_shift_twice (Γ := Ξ)
      (p := internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) b))
      (by simp [Ξ])
    change internalSetSyntacticShift (internalSetSyntacticShift
      (internalSetNeg (internalSetSyntacticSubst (internalSetFvar ((0 : ℕ) : V)) b))) ∈
        internalSetShiftSequent (internalSetShiftSequent Ξ) at hh
    rw [shift_neg_twice (hbF 0), shift_instance_twice hb (fvar_term 0), shiftTerm2_fvar] at hh
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hh)))))
  have hNegIs : internalSetNeg (internalSetInsertGraph (shiftTerm2 (shiftTerm2 s))
      (internalSetFvar (3 : V)) (internalSetFvar (2 : V))) ∈ Ω := by
    have hh := mem_shift_twice (Γ := Ξ)
      (p := internalSetNeg (internalSetInsertGraph (shiftTerm2 s)
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V)))) (by simp [Ξ])
    change internalSetSyntacticShift (internalSetSyntacticShift
      (internalSetNeg (internalSetInsertGraph (shiftTerm2 s)
        (internalSetFvar ((1 : ℕ) : V)) (internalSetFvar ((0 : ℕ) : V))))) ∈
          internalSetShiftSequent (internalSetShiftSequent Ξ) at hh
    rw [shift_neg_twice hIs, shift_graph_twice hs2 (fvar_term 1) (fvar_term 0),
      shiftTerm2_fvar, shiftTerm2_fvar] at hh
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hh)))))
  have hA3 := identity_of_neg_mem (T := T) hΩ (haF 3) hNegA3
  have hA1 := identity_of_neg_mem (T := T) hΩ (haF 1) (by simp [Ω])
  have hB2 := identity_of_neg_mem (T := T) hΩ (hbF 2) hNegB2
  have hB0 := identity_of_neg_mem (T := T) hΩ (hbF 0) (by simp [Ω])
  have hI : InternalSetTaitProvable T (insert
      (internalSetInsertGraph (shiftTerm2 (shiftTerm2 s))
        (internalSetFvar (3 : V)) (internalSetFvar (2 : V))) Ω) :=
    identity_of_neg_mem hΩ (internalSetInsertGraph_formula hs4 (fvar_term 3) (fvar_term 2)) hNegIs
  have hJ : InternalSetTaitProvable T (insert
      (internalSetInsertGraph (shiftTerm2 (shiftTerm2 t))
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))) Ω) :=
    identity_of_neg_mem hΩ hIt (by simp [Ω])
  have hX := hUa.eq_of_instances (fvar_term 3) (fvar_term 1) hA3 hA1
  have hY := hUb.eq_of_instances (fvar_term 2) (fvar_term 0) hB2 hB0
  have hEq := InternalSetTaitProvable.insert_congr_context hSeed hs4 ht4
    (fvar_term 3) (fvar_term 1) (fvar_term 2) (fvar_term 0) hX hY hI hJ
  have hEqMem : internalSetRel (0 : V) (shiftTerm2 (shiftTerm2 s))
      (shiftTerm2 (shiftTerm2 t)) ∈ Ω := by
    have hh := mem_shift_twice (mem_shift_twice (Γ := Γ) (p := internalSetRel (0 : V) s t)
      (by simp [Γ]))
    rw [shift_rel_twice, shift_rel_twice] at hh
    have hSub : internalSetShiftSequent (internalSetShiftSequent Γ) ⊆ Ξ := by
      intro q hq
      exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hq)))))
    have hLift := internalSetShiftSequent_mono (internalSetShiftSequent_mono hSub) _ hh
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hLift)))))
  apply hEq.weaken hΩ
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · exact hEqMem
  · exact hq

/-- Concrete ZF insertion-name uniqueness. Child uniqueness is enough:
child existence, syntax standardness and semantic name correctness are
not additional premises. -/
theorem internalSetZFNameUnique_insertName {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hUa : InternalSetNameUnique (internalSetZFAxioms : V) a)
    (hUb : InternalSetNameUnique (internalSetZFAxioms : V) b) :
    InternalSetNameUnique (internalSetZFAxioms : V) (internalSetInsertName a b) :=
  hUa.insertName hUb ha hb internalSetZFProvable_insertCongruenceSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetInsertMembershipCases -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Extract the forward half of the fixed insertion-membership seed in
an arbitrary native context. Only the fixed sentence is instantiated;
there is no reflection of arbitrary native formulas. -/
theorem InternalSetTaitProvable.insert_mem_cases_imp {T Γ w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ)) :
    InternalSetTaitProvable T (insert
      (internalSetImp (internalSetRel (1 : V) w z)
        (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y))) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hI.sequent.subset (by intro p hp; simp [hp])
  have hInst := internalSetTaitProvable_insert_membership_instance hSeed hw hz hx hy
  have hInstΓ := hInst.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hInst.sequent))
    (fun _ hq ↦ mem_insert.mpr (.inl (mem_singleton_iff.mp hq)))
  exact (hInstΓ.modusPonens_context hI).and_elim_left_context

/-- Membership in an insertion gives the literal native disjunction:
equality to its inserted point or membership in its previous set. -/
theorem InternalSetTaitProvable.insert_mem_cases {T Γ w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ))
    (hMem : InternalSetTaitProvable T (insert (internalSetRel (1 : V) w z) Γ)) :
    InternalSetTaitProvable T (insert
      (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y)) Γ) :=
  (insert_mem_cases_imp hSeed hw hz hx hy hI).modusPonens_context hMem

/-- The two signed native case derivations discharge the insertion
membership. These are actual branch proofs in the same entire context,
not a host-level case distinction on semantic membership. -/
theorem InternalSetTaitProvable.insert_mem_cases_elim {T Γ w z x y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ))
    (hMem : InternalSetTaitProvable T (insert (internalSetRel (1 : V) w z) Γ))
    (hEqCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetRel (0 : V) w x)) Γ))
    (hOldCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetRel (1 : V) w y)) Γ)) :
    InternalSetTaitProvable T Γ := by
  have hΓ : IsInternalSetSequent Γ := hI.sequent.subset (by intro p hp; simp [hp])
  have hCases := insert_mem_cases hSeed hw hz hx hy hI hMem
  have hCasesFormula : IsInternalSetOpenFormula
      (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y)) :=
    hCases.sequent.2 _ (by simp)
  have hNotCases : InternalSetTaitProvable T (insert
      (internalSetNeg (internalSetOr (internalSetRel (0 : V) w x)
        (internalSetRel (1 : V) w y))) Γ) := by
    simpa only [internalSetNeg_or] using hEqCase.and_intro_context hOldCase
  exact hCases.cut hNotCases hΓ hCasesFormula

/-- The concrete ZF case rule uses the existing actual derivation of
the single fixed seed; terms and the surrounding context remain native. -/
theorem internalSetZFTaitProvable_insert_mem_cases {Γ w z x y : V}
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hI : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetInsertGraph z x y) Γ))
    (hMem : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetRel (1 : V) w z) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (internalSetOr (internalSetRel (0 : V) w x) (internalSetRel (1 : V) w y)) Γ) :=
  InternalSetTaitProvable.insert_mem_cases internalSetZFProvable_insertMembershipSentence
    hw hz hx hy hI hMem
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetCodeNameExistence -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Actual native name existence for every native natural leaf, by
definable omega induction, including internally nonstandard naturals. -/
theorem internalSetZFProvable_codeName_exists_of_nat {n : V} (hn : n ∈ (ω : V)) :
    InternalSetZFProvable (internalSetExs (internalSetCodeName n)) := by
  have hAll : ∀ n ∈ (ω : V),
      InternalSetZFProvable (internalSetExs (internalSetCodeName n)) := by
    apply naturalNumber_induction
      (P := fun n ↦ InternalSetZFProvable (internalSetExs (internalSetCodeName n)))
      (by zdef)
    · change InternalSetZFProvable (internalSetExs (internalSetCodeName (∅ : V)))
      rw [internalSetCodeName_empty]
      exact internalSetZFProvable_emptyName_exists
    · intro i hi ih
      rw [internalSetCodeName_succ hi]
      exact internalSetZFProvable_succName_exists (internalSetCodeName_formula i) ih
  exact hAll n hn

/-- The total code-name compiler always has an actual native witness,
including on malformed raw inputs, where its documented default names
the empty set. This does not assert that it names the raw input: that
denotation and its HF-name refinement still require the CodeTree guard. -/
theorem internalSetZFProvable_codeName_exists (p : V) :
    InternalSetZFProvable (internalSetExs (internalSetCodeName p)) := by
  have hAll : ∀ p : V, True →
      InternalSetZFProvable (internalSetExs (internalSetCodeName p)) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ InternalSetZFProvable (internalSetExs (internalSetCodeName p))) (by zdef)
    intro p _ ih
    by_cases hn : p ∈ (ω : V)
    · exact internalSetZFProvable_codeName_exists_of_nat hn
    · by_cases hp : IsKPair p
      · obtain ⟨x, y, rfl⟩ := hp
        rw [internalSetCodeName_kpair]
        exact internalSetZFProvable_pairName_exists
          (internalSetCodeName_formula x) (internalSetCodeName_formula y)
          (ih x trivial (rank_lt_kpair_left x y)) (ih y trivial (rank_lt_kpair_right x y))
      · have h0 : p ≠ ∅ := by
          intro he
          subst p
          exact hn empty_mem_ω
        rw [internalSetCodeName_of_invalid h0 hn hp]
        exact internalSetZFProvable_emptyName_exists
  exact hAll p trivial

theorem internalSetTaitProvable_codeName_exists {T : V}
    (hT : (internalSetZFAxioms : V) ⊆ T) (p : V) :
    InternalSetTaitProvable T ({internalSetExs (internalSetCodeName p)} : V) :=
  (internalSetZFProvable_codeName_exists p).mono hT

/-- Native formula codes are not decoded into external formulas. -/
theorem IsInternalSetFormula.codeName_exists {X n p : V}
    (_hp : IsInternalSetFormula X n p) :
    InternalSetZFProvable (internalSetExs (internalSetCodeName p)) :=
  internalSetZFProvable_codeName_exists p

theorem internalSetZFCProvable_codeName_exists (p : V) :
    InternalSetZFCProvable (internalSetExs (internalSetCodeName p)) :=
  (internalSetZFProvable_codeName_exists p).to_zfc

theorem internalSetZFIProvable_codeName_exists (p : V) :
    InternalSetZFIProvable (internalSetExs (internalSetCodeName p)) :=
  (internalSetZFProvable_codeName_exists p).to_zfi

theorem internalSetZFCIProvable_codeName_exists (p : V) :
    InternalSetZFCIProvable (internalSetExs (internalSetCodeName p)) :=
  (internalSetZFProvable_codeName_exists p).to_zfi.to_zfci
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFNameUniqueness -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every raw native HF presentation has an actual native uniqueness proof.
The induction is on native rank, not an external enumeration of codes.
Malformed nonpair presentations use the same empty-name branch as HFName. -/
theorem internalSetZFNameUnique_hfName (c : V) :
    InternalSetNameUnique (internalSetZFAxioms : V) (internalSetHFName c) := by
  have hAll : ∀ c : V, True →
      InternalSetNameUnique (internalSetZFAxioms : V) (internalSetHFName c) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ InternalSetNameUnique (internalSetZFAxioms : V) (internalSetHFName c))
      (by zdef)
    intro c _ ih
    by_cases hc : IsKPair c
    · obtain ⟨x, y, rfl⟩ := hc
      rw [internalSetHFName_kpair]
      exact internalSetZFNameUnique_insertName
        (internalSetHFName_formula x) (internalSetHFName_formula y)
        (ih x trivial (rank_lt_kpair_left x y)) (ih y trivial (rank_lt_kpair_right x y))
    · rw [internalSetHFName_of_not_pair hc]
      exact internalSetZFNameUnique_emptyName
  exact hAll c trivial

/-- Uniqueness survives every native theory extension of ZF. -/
theorem internalSetNameUnique_hfName_of_zf_subset {T : V}
    (hT : (internalSetZFAxioms : V) ⊆ T) (c : V) :
    InternalSetNameUnique T (internalSetHFName c) :=
  (internalSetZFNameUnique_hfName c).mono hT

/-- This extension uses monotonicity, not ambient choice. -/
theorem internalSetZFCNameUnique_hfName (c : V) :
    InternalSetNameUnique (internalSetZFCAxioms : V) (internalSetHFName c) :=
  (internalSetZFNameUnique_hfName c).mono internalSetZFAxioms_subset_internalSetZFCAxioms

/-- The inaccessible extension inherits the same actual uniqueness derivations. -/
theorem internalSetZFINameUnique_hfName (c : V) :
    InternalSetNameUnique (internalSetZFIAxioms : V) (internalSetHFName c) :=
  (internalSetZFNameUnique_hfName c).mono internalSetZFAxioms_subset_internalSetZFIAxioms

/-- No ambient choice or inaccessible-cardinal hypothesis is used. -/
theorem internalSetZFCINameUnique_hfName (c : V) :
    InternalSetNameUnique (internalSetZFCIAxioms : V) (internalSetHFName c) :=
  (internalSetZFINameUnique_hfName c).mono internalSetZFIAxioms_subset_internalSetZFCIAxioms
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetInsertNameElimination -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Eliminate an insertion name into an arbitrary open conclusion.
The callback receives actual child and insertion-graph proofs, together
with the inclusion of the twice-shifted old context. Both fresh witnesses
shift the entire old conclusion, not just selected parameters. -/
theorem InternalSetTaitProvable.insertName_elim_into {T Γ a b s R : V}
    (h : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst s (internalSetInsertName a b)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hR : IsInternalSetOpenFormula R)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hBuild : ∀ Δ, IsInternalSetSequent Δ →
      internalSetShiftSequent (internalSetShiftSequent Γ) ⊆ Δ →
      InternalSetTaitProvable T
        (insert (internalSetSyntacticSubst (internalSetFvar (1 : V)) a) Δ) →
      InternalSetTaitProvable T
        (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) b) Δ) →
      InternalSetTaitProvable T (insert
        (internalSetInsertGraph (internalSetTermFreeShift (internalSetTermFreeShift s))
          (internalSetFvar (1 : V)) (internalSetFvar (0 : V))) Δ) →
      InternalSetTaitProvable T
        (insert (internalSetSyntacticShift (internalSetSyntacticShift R)) Δ)) :
    InternalSetTaitProvable T (insert R Γ) := by
  let Θ : V := insert R Γ
  let I : V := internalSetInsertGraph (internalSetTermFreeShift (internalSetTermFreeShift s))
    (internalSetFvar (1 : V)) (internalSetFvar (0 : V))
  let A : V := internalSetSyntacticSubst (internalSetFvar (1 : V)) a
  let B : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) b
  let Δ : V := insert (internalSetNeg A) (insert (internalSetNeg B)
    (insert (internalSetNeg I) (internalSetShiftSequent (internalSetShiftSequent Θ))))
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro p hp; simp [hp])
  have hΘ : IsInternalSetSequent Θ := hΓ.insert hR
  have hA : IsInternalSetOpenFormula A :=
    (ha.mono_free (empty_subset _)).syntacticSubst (fresh_term 1)
  have hB : IsInternalSetOpenFormula B :=
    (hb.mono_free (empty_subset _)).syntacticSubst (fresh_term 0)
  have hI : IsInternalSetOpenFormula I :=
    internalSetInsertGraph_formula hs.termFreeShift.termFreeShift (fresh_term 1) (fresh_term 0)
  have hΔ : IsInternalSetSequent Δ :=
    ((hΘ.shift.shift.insert hI.neg).insert hB.neg).insert hA.neg
  have hInput := h.weaken
    (hΘ.insert (h.sequent.2 (internalSetSyntacticSubst s (internalSetInsertName a b)) (by simp)))
    (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      · simp [Θ, hp])
  apply hInput.insertName_elim ha hb hs hRefl
  change InternalSetTaitProvable T Δ
  have hApos : InternalSetTaitProvable T (insert A Δ) :=
    internalSetTaitProvable_closed (p := A) (hΔ.insert hA) (by simp) (by simp [Δ])
  have hBpos : InternalSetTaitProvable T (insert B Δ) :=
    internalSetTaitProvable_closed (p := B) (hΔ.insert hB) (by simp) (by simp [Δ])
  have hIpos : InternalSetTaitProvable T (insert I Δ) :=
    internalSetTaitProvable_closed (p := I) (hΔ.insert hI) (by simp) (by simp [Δ])
  have hOld : internalSetShiftSequent (internalSetShiftSequent Γ) ⊆ Δ := by
    intro p hp
    have hIncl : Γ ⊆ Θ := by intro q hq; simp [Θ, hq]
    have hh := internalSetShiftSequent_mono (internalSetShiftSequent_mono hIncl) p hp
    simp [Δ, hh]
  have hOut := hBuild Δ hΔ hOld hApos hBpos hIpos
  have hRΔ : internalSetSyntacticShift (internalSetSyntacticShift R) ∈ Δ := by
    have hh : internalSetSyntacticShift (internalSetSyntacticShift R) ∈
        internalSetShiftSequent (internalSetShiftSequent Θ) :=
      mem_internalSetShiftSequent.mpr ⟨internalSetSyntacticShift R,
        mem_internalSetShiftSequent.mpr ⟨R, by simp [Θ], rfl⟩, rfl⟩
    simp [Δ, hh]
  exact hOut.weaken hΔ (by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hRΔ
    · exact hp)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNameMembership -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem fresh_zero : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩

private theorem fresh_one : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (1 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, ofNat_mem_ω 1⟩

private theorem shift_nrel_twice (r s t : V) :
    internalSetSyntacticShift (internalSetSyntacticShift (internalSetNRel r s t)) =
      internalSetNRel r (shiftTerm2 s) (shiftTerm2 t) := by
  rw [internalSetSyntacticShift_nrel, internalSetSyntacticShift_nrel]
  rfl

/-- One uniform proof construction handles both signed atomic outputs.
The callback sees genuine child instances after the two native witnesses
are opened; all old terms and all original side formulas shift twice. -/
private theorem insert_relation_context {T Γ a c b s t : V} (R : V → V → V)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hInsert : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst t (internalSetInsertName c b)) Γ))
    (hR : IsInternalSetOpenFormula (R s t))
    (hShift : internalSetSyntacticShift (internalSetSyntacticShift (R s t)) =
      R (shiftTerm2 s) (shiftTerm2 t))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hBuild : ∀ Δ, IsInternalSetSequent Δ →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (shiftTerm2 s) a) Δ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (internalSetFvar (1 : V)) c) Δ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) b) Δ) →
      InternalSetTaitProvable T (insert (internalSetInsertGraph (shiftTerm2 t)
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))) Δ) →
      InternalSetTaitProvable T (insert (R (shiftTerm2 s) (shiftTerm2 t)) Δ)) :
    InternalSetTaitProvable T (insert (R s t) Γ) := by
  let Δ : V := insert (R s t) Γ
  let K : V := insert
    (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (1 : V)) c))
    (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) b))
      (insert (internalSetNeg (internalSetInsertGraph (shiftTerm2 t)
        (internalSetFvar (1 : V)) (internalSetFvar (0 : V))))
        (internalSetShiftSequent (internalSetShiftSequent Δ))))
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro p hp; simp [hp])
  have hΔ : IsInternalSetSequent Δ := hΓ.insert hR
  have hC := (hc.mono_free (empty_subset (ω : V))).syntacticSubst fresh_one
  have hB := (hb.mono_free (empty_subset (ω : V))).syntacticSubst fresh_zero
  have hI : IsInternalSetOpenFormula (internalSetInsertGraph (shiftTerm2 t)
      (internalSetFvar (1 : V)) (internalSetFvar (0 : V))) :=
    internalSetInsertGraph_formula ht.termFreeShift.termFreeShift fresh_one fresh_zero
  have hK : IsInternalSetSequent K :=
    ((hΔ.shift.shift.insert hI.neg).insert hB.neg).insert hC.neg
  have hInsertForm := hInsert.sequent.2
    (internalSetSyntacticSubst t (internalSetInsertName c b)) (by simp)
  have hInsert' : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst t (internalSetInsertName c b)) Δ) :=
    hInsert.weaken (hΔ.insert hInsertForm) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hp))))
  apply hInsert'.insertName_elim hc hb ht hRefl
  change InternalSetTaitProvable T K
  have hCpos := identity_of_neg_mem (T := T) hK hC (by simp [K])
  have hBpos := identity_of_neg_mem (T := T) hK hB (by simp [K])
  have hIpos := identity_of_neg_mem (T := T) hK hI (by simp [K])
  have hAshift := hA.shift.shift
  rw [internalSetShiftSequent_insert, internalSetShiftSequent_insert,
    shift_instance_twice ha hs] at hAshift
  have hSub : Γ ⊆ Δ := by intro p hp; simp [Δ, hp]
  have hSub2 := internalSetShiftSequent_mono (internalSetShiftSequent_mono hSub)
  have hApos : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (shiftTerm2 s) a) K) :=
    hAshift.weaken (hK.insert
      ((ha.mono_free (empty_subset _)).syntacticSubst hs.termFreeShift.termFreeShift)) (by
        intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · simp
        · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr
            (mem_insert.mpr (.inr (hSub2 p hp)))))))))
  have hOut := hBuild K hK hApos hCpos hBpos hIpos
  have hOutMem : R (shiftTerm2 s) (shiftTerm2 t) ∈ K := by
    have hh := mem_shift_twice (Γ := Δ) (p := R s t) (by simp [Δ])
    rw [hShift] at hh
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hh)))))
  apply hOut.weaken hK
  intro p hp
  rcases mem_insert.mp hp with rfl | hp
  · exact hOutMem
  · exact hp

/-- Equality with the inserted child yields membership in the insertion
name, by actual native atom and witness derivations. -/
theorem InternalSetNameRel.mem_insert_of_eq {T a c b : V}
    (hEq : InternalSetNameRel T (0 : V) a c)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetNameRel T (1 : V) a (internalSetInsertName c b) := by
  apply InternalSetNameRel.of_context_rule ha (hc.insertName hb) (by simp)
  intro s t Γ hs ht hA hInsert
  apply insert_relation_context (fun s t ↦ internalSetRel (1 : V) s t)
    ha hc hb hs ht hA hInsert
    (isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hs, ht⟩)
    (shift_rel_twice 1 s t) hRefl
  intro Δ _hΔ hA2 hC _hB hI
  exact InternalSetTaitProvable.insert_mem_of_eq hSeed hs.termFreeShift.termFreeShift
    ht.termFreeShift.termFreeShift fresh_one fresh_zero hI
    (hEq.of_instances hs.termFreeShift.termFreeShift fresh_one hA2 hC)

/-- Existing membership in the second child is preserved by insertion. -/
theorem InternalSetNameRel.mem_insert_of_mem {T a c b : V}
    (hMem : InternalSetNameRel T (1 : V) a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetNameRel T (1 : V) a (internalSetInsertName c b) := by
  apply InternalSetNameRel.of_context_rule ha (hc.insertName hb) (by simp)
  intro s t Γ hs ht hA hInsert
  apply insert_relation_context (fun s t ↦ internalSetRel (1 : V) s t)
    ha hc hb hs ht hA hInsert
    (isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hs, ht⟩)
    (shift_rel_twice 1 s t) hRefl
  intro Δ _hΔ hA2 _hC hB hI
  exact InternalSetTaitProvable.insert_mem_of_mem hSeed hs.termFreeShift.termFreeShift
    ht.termFreeShift.termFreeShift fresh_one fresh_zero hI
    (hMem.of_instances hs.termFreeShift.termFreeShift fresh_zero hA2 hB)

/-- Inequality with the inserted child and nonmembership in the second
child give nonmembership in the insertion name. -/
theorem InternalSetNameNRel.not_mem_insert {T a c b : V}
    (hNEq : InternalSetNameNRel T (0 : V) a c)
    (hNMem : InternalSetNameNRel T (1 : V) a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertMembershipSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetNameNRel T (1 : V) a (internalSetInsertName c b) := by
  apply InternalSetNameNRel.of_context_rule ha (hc.insertName hb) (by simp)
  intro s t Γ hs ht hA hInsert
  apply insert_relation_context (fun s t ↦ internalSetNRel (1 : V) s t)
    ha hc hb hs ht hA hInsert
    (isInternalSetFormula_nrel_iff.mpr ⟨zero_mem_ω, by simp, hs, ht⟩)
    (shift_nrel_twice 1 s t) hRefl
  intro Δ _hΔ hA2 hC hB hI
  exact InternalSetTaitProvable.insert_not_mem hSeed hs.termFreeShift.termFreeShift
    ht.termFreeShift.termFreeShift fresh_one fresh_zero hI
    (hNEq.of_instances hs.termFreeShift.termFreeShift fresh_one hA2 hC)
    (hNMem.of_instances hs.termFreeShift.termFreeShift fresh_zero hA2 hB)

/-- Every grammatical native name is disjoint from the empty name in
the membership relation. No denotation or existence premise is needed. -/
theorem internalSetNameNRel_emptyName_right {T a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setEmptyMembershipSentence} : V)) :
    InternalSetNameNRel T (1 : V) a (internalSetEmptyName : V) := by
  apply InternalSetNameNRel.of_context_rule ha internalSetEmptyName_formula (by simp)
  intro s t Γ hs ht _hA hEmpty
  exact InternalSetTaitProvable.empty_not_mem_context hSeed hs ht hEmpty

/-- Concrete ZF equality-to-inserted-child membership rule. -/
theorem internalSetZFNameRel_mem_insert_of_eq {a c b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hEq : InternalSetNameRel (internalSetZFAxioms : V) (0 : V) a c) :
    InternalSetNameRel (internalSetZFAxioms : V) (1 : V) a (internalSetInsertName c b) :=
  hEq.mem_insert_of_eq ha hc hb internalSetZFProvable_insertMembershipSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))

/-- Concrete ZF membership-preservation rule for insertion. -/
theorem internalSetZFNameRel_mem_insert_of_mem {a c b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hMem : InternalSetNameRel (internalSetZFAxioms : V) (1 : V) a b) :
    InternalSetNameRel (internalSetZFAxioms : V) (1 : V) a (internalSetInsertName c b) :=
  hMem.mem_insert_of_mem ha hc hb internalSetZFProvable_insertMembershipSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))

/-- Concrete ZF nonmembership constructor rule. -/
theorem internalSetZFNameNRel_not_mem_insert {a c b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hc : IsInternalSetFormula (∅ : V) (1 : V) c)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hNEq : InternalSetNameNRel (internalSetZFAxioms : V) (0 : V) a c)
    (hNMem : InternalSetNameNRel (internalSetZFAxioms : V) (1 : V) a b) :
    InternalSetNameNRel (internalSetZFAxioms : V) (1 : V) a (internalSetInsertName c b) :=
  hNEq.not_mem_insert hNMem ha hc hb internalSetZFProvable_insertMembershipSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))

/-- Concrete native ZF nonmembership in the empty name. -/
theorem internalSetZFNameNRel_emptyName_right {a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a) :
    InternalSetNameNRel (internalSetZFAxioms : V) (1 : V) a (internalSetEmptyName : V) :=
  internalSetNameNRel_emptyName_right ha internalSetZFProvable_emptyMembershipSentence
end
end FFL.FirstOrder.SetTheory
