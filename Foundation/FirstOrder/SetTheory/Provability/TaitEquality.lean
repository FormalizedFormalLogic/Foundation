module

public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.SyntacticOps
public import Foundation.FirstOrder.SetTheory.Provability.Tait
public import Foundation.FirstOrder.SetTheory.Provability.TaitAxioms
public import Foundation.FirstOrder.SetTheory.Provability.ZFProvability

/-!
# Internal Tait Equality Admissibility and Congruence

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetNameExistenceSeeds -/

namespace FFL.FirstOrder.SetTheory
section
/-- One fixed closed adjunction theorem. The formula-call wrappers on
isInsert are retained literally, not normalized to a direct membership
graph or a semantically equivalent bound substitution. -/
def setAdjunctionExistenceSentence : Sentence ℒₛₑₜ :=
  f“∀ x y, ∃ z, !isInsert z x y”

/-- The empty-name existence seed is the actual empty-set axiom. -/
theorem zf_provable_emptyName_exists : 𝗭𝗙 ⊢ (∃¹ isEmpty) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  have hEval : M↓[ℒₛₑₜ] ⊧ (∃¹ isEmpty) ↔ ∃ x : M, ∀ y : M, y ∉ x := by
    simp [models_iff, isEmpty]
  exact hEval.mpr ⟨∅, fun _ ↦ not_mem_empty⟩

/-- Completeness is used only to obtain this one fixed external theorem
from the ordinary ZF insertion construction. Its conclusion is a proof,
not merely truth of its native code in an HF carrier. -/
theorem zf_provable_adjunctionExistenceSentence : 𝗭𝗙 ⊢ setAdjunctionExistenceSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simp [setAdjunctionExistenceSentence, models_iff]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem succ_zero_eq_one : succ (0 : V) = (1 : V) := by
  simp [one_def, zero_def, succ]

/-- The fixed adjunction seed uses the exact graph-call AST. Inside its
three outer binders the assignment is z, y, x, hence the vector 0, 2, 1. -/
theorem quote_setAdjunctionExistenceSentence :
    SetSyntaxQuotation.quoteSetSentence (V := V) setAdjunctionExistenceSentence =
      internalSetAll (internalSetAll (internalSetExs
        (internalSetClosedGraphCall (n := 3) (m := 3) ![0, 2, 1]
          (SetSyntaxQuotation.quoteSetSemisentence isInsert)))) := by
  exact congrArg (fun p : V ↦ internalSetAll (internalSetAll (internalSetExs p)))
    (internalSetClosedGraphCall_quote (V := V) (![(0 : Fin 3), 2, 1]) isInsert).symm

/-- A real native finite ZF derivation of the empty-name existential.
No assertion about arbitrary native child-name formulas is implicit. -/
theorem internalSetZFProvable_emptyName_exists :
    InternalSetZFProvable (internalSetExs (internalSetEmptyName : V)) := by
  exact internalSetZFProvable_of_provable zf_provable_emptyName_exists

/-- A real native finite ZF derivation of the fixed adjunction seed,
including its literal graph-call wrappers. Only this fixed closed
external theorem is quoted; native child codes are not enumerated. -/
theorem internalSetZFProvable_adjunction_exists :
    InternalSetZFProvable (internalSetAll (internalSetAll (internalSetExs
      (internalSetClosedGraphCall (n := 3) (m := 3) ![0, 2, 1]
        (SetSyntaxQuotation.quoteSetSemisentence (V := V) isInsert))))) := by
  rw [← quote_setAdjunctionExistenceSentence]
  exact internalSetZFProvable_of_provable zf_provable_adjunctionExistenceSentence
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitEquality -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The actual singleton-bound substitution on the diagonal atomic
body. This identity is total: neither t nor r needs to be a valid code. -/
theorem internalSetSyntacticSubst_rel_bvarZero (r t : V) :
    internalSetSyntacticSubst t
      (internalSetRel r (internalSetBvar (0 : V)) (internalSetBvar (0 : V))) =
      internalSetRel r t t := by
  unfold internalSetSyntacticSubst internalSetSubst
  rw [internalSetSubstAt_rel zero_mem_ω]
  simp only [internalSetSubstBoundAt_zero, internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar, internalSetBoundSingletonMap_value]

/-- Exact substitution into the equality-reflexivity axiom's body. -/
theorem internalSetSyntacticSubst_refl (t : V) :
    internalSetSyntacticSubst t
      (internalSetRel (0 : V) (internalSetBvar (0 : V)) (internalSetBvar (0 : V))) =
      internalSetRel (0 : V) t t :=
  internalSetSyntacticSubst_rel_bvarZero 0 t

/-- Reflexivity for any valid native zero-context term, including a
nonstandard free-name index. The proof instantiates the actual quoted
reflexivity axiom; it does not quote an external syntax tree for t. -/
theorem internalSetTaitProvable_eq_refl {T t : V}
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T ({internalSetRel (0 : V) t t} : V) := by
  have hb : IsInternalSetTerm (ω : V) (1 : V) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω 1, by simp⟩
  have hp : IsInternalSetFormula (ω : V) (1 : V)
      (internalSetRel (0 : V) (internalSetBvar (0 : V)) (internalSetBvar (0 : V))) :=
    isInternalSetFormula_rel_iff.mpr ⟨ofNat_mem_ω 1, by simp, hb, hb⟩
  have hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (Theory.Eq.refl ℒₛₑₜ)} : V) :=
    internalSetTaitProvable_axiom
      (isInternalSetSequent_singleton_iff.mpr
        (isInternalSetFormula_quoteSetSemisentence (ω : V) (Theory.Eq.refl ℒₛₑₜ)))
      (by simp) hRefl
  have hAll : InternalSetTaitProvable T
      ({internalSetAll (internalSetRel (0 : V)
        (internalSetBvar (0 : V)) (internalSetBvar (0 : V)))} : V) := hSeed
  simpa only [internalSetSyntacticSubst_refl] using hAll.all_elim hp ht

/-- Concrete native ZF proves reflexivity of every valid native term.
Only the fixed reflexivity axiom, not the supplied term, is quoted. -/
theorem internalSetZFProvable_eq_refl {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetZFProvable (internalSetRel (0 : V) t t) :=
  internalSetTaitProvable_eq_refl
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl)) ht
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetEqualityEnvironment -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A contextual equality is an actual native proof of the side sequent
together with the equality, not an equality of ambient denotations. -/
def InternalSetContextualEquality (T Γ t u : V) : Prop :=
  InternalSetTaitProvable T (insert (internalSetRel (0 : V) t u) Γ)

instance InternalSetContextualEquality.definable :
    ℒₛₑₜ-relation₄[V] InternalSetContextualEquality := by
  unfold InternalSetContextualEquality
  zdef

/-- Free-name shifting distributes over sequent insertion even on raw
objects. No grammar or finiteness premise is needed for this identity. -/
theorem internalSetShiftSequent_insert (p Γ : V) :
    internalSetShiftSequent (insert p Γ) =
      insert (internalSetSyntacticShift p) (internalSetShiftSequent Γ) := by
  ext q
  simp only [mem_internalSetShiftSequent, mem_insert]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases hr with rfl | hr
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr, rfl⟩
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨p, Or.inl rfl, rfl⟩
    · exact ⟨r, Or.inr hr, rfl⟩

theorem InternalSetContextualEquality.shift {T Γ t u : V}
    (h : InternalSetContextualEquality T Γ t u) :
    InternalSetContextualEquality T (internalSetShiftSequent Γ)
      (internalSetTermFreeShift t) (internalSetTermFreeShift u) := by
  have hProof : InternalSetTaitProvable T (insert (internalSetRel (0 : V) t u) Γ) := h
  have hh := hProof.shift
  rw [internalSetShiftSequent_insert, internalSetSyntacticShift_rel] at hh
  exact hh

/-- Two typed actions into open native terms, with pointwise equality
proofs in one common native context. No family of chosen proof graphs is
part of the data, even though the free-name domain is all of omega. -/
def InternalSetEqualityEnvironment (T n b₀ f₀ b₁ f₁ Γ : V) : Prop :=
  b₀ ∈ internalSetTerms (ω : V) (0 : V) ^ n ∧
  f₀ ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V) ∧
  b₁ ∈ internalSetTerms (ω : V) (0 : V) ^ n ∧
  f₁ ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V) ∧
  IsInternalSetSequent Γ ∧
  (∀ i ∈ n, InternalSetContextualEquality T Γ (b₀ ‘ i) (b₁ ‘ i)) ∧
  ∀ x ∈ (ω : V), InternalSetContextualEquality T Γ (f₀ ‘ x) (f₁ ‘ x)

instance InternalSetEqualityEnvironment.definable :
    Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
      InternalSetEqualityEnvironment (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold InternalSetEqualityEnvironment
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  · zdef

theorem InternalSetEqualityEnvironment.bound_left {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) :
    b₀ ∈ internalSetTerms (ω : V) (0 : V) ^ n := h.1

theorem InternalSetEqualityEnvironment.free_left {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) :
    f₀ ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V) := h.2.1

theorem InternalSetEqualityEnvironment.bound_right {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) :
    b₁ ∈ internalSetTerms (ω : V) (0 : V) ^ n := h.2.2.1

theorem InternalSetEqualityEnvironment.free_right {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) :
    f₁ ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V) := h.2.2.2.1

theorem InternalSetEqualityEnvironment.sequent {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) :
    IsInternalSetSequent Γ := h.2.2.2.2.1

theorem InternalSetEqualityEnvironment.bound_eq {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) {i : V} (hi : i ∈ n) :
    InternalSetContextualEquality T Γ (b₀ ‘ i) (b₁ ‘ i) := h.2.2.2.2.2.1 i hi

theorem InternalSetEqualityEnvironment.free_eq {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) {x : V} (hx : x ∈ (ω : V)) :
    InternalSetContextualEquality T Γ (f₀ ‘ x) (f₁ ‘ x) := h.2.2.2.2.2.2 x hx

/-- The pointwise premise is used only at the variable actually read by
the given native term; there is no simultaneous proof selection. -/
theorem InternalSetEqualityEnvironment.term {T n b₀ f₀ b₁ f₁ Γ t : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ)
    (ht : IsInternalSetTerm (ω : V) n t) :
    InternalSetContextualEquality T Γ
      (internalSetTermSubst b₀ f₀ t) (internalSetTermSubst b₁ f₁ t) := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · simpa only [internalSetTermSubst_bvar] using h.bound_eq hi
  · simpa only [internalSetTermSubst_fvar] using h.free_eq hx

/-- Opening a binder preserves the equality environment. Existing proof
premises are shifted by the native checker; the fresh variable uses the
one fixed reflexivity axiom. -/
theorem InternalSetEqualityEnvironment.q {T n b₀ f₀ b₁ f₁ Γ : V}
    (h : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ)
    (hn : n ∈ (ω : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetEqualityEnvironment T (succ n)
      (internalSetOpenedBoundMap b₀) (internalSetOpenedFreeMap f₀)
      (internalSetOpenedBoundMap b₁) (internalSetOpenedFreeMap f₁)
      (internalSetShiftSequent Γ) := by
  refine ⟨internalSetOpenedBoundMap_mem_function hn h.bound_left,
    internalSetOpenedFreeMap_mem_function h.free_left,
    internalSetOpenedBoundMap_mem_function hn h.bound_right,
    internalSetOpenedFreeMap_mem_function h.free_right, h.sequent.shift, ?_, ?_⟩
  · intro i hi
    rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
    · rw [internalSetOpenedBoundMap_zero hn h.bound_left,
        internalSetOpenedBoundMap_zero hn h.bound_right]
      have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
        isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
      have hh := internalSetTaitProvable_eq_refl hRefl ht
      exact hh.weaken (h.sequent.shift.insert
        (isInternalSetSequent_singleton_iff.mp hh.sequent)) (by simp)
    · rw [internalSetOpenedBoundMap_succ hn h.bound_left hj,
        internalSetOpenedBoundMap_succ hn h.bound_right hj]
      exact (h.bound_eq hj).shift
  · intro x hx
    rw [internalSetOpenedFreeMap_value h.free_left hx,
      internalSetOpenedFreeMap_value h.free_right hx]
    exact (h.free_eq hx).shift
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitEqualityCongruence -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem quoted_axiom {T : V} {σ : Sentence ℒₛₑₜ}
    (hσ : SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ T) :
    InternalSetTaitProvable T ({SetSyntaxQuotation.quoteSetSentence σ} : V) :=
  internalSetTaitProvable_axiom
    (isInternalSetSequent_singleton_iff.mpr
      (isInternalSetFormula_quoteSetSemisentence (ω : V) σ)) (by simp) hσ

/-- Instantiate the fixed symmetry axiom at arbitrary native terms. -/
theorem internalSetTaitProvable_eq_symm_instance {T t u : V}
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hu : IsInternalSetTerm (ω : V) (0 : V) u) :
    InternalSetTaitProvable T
      ({internalSetImp (internalSetRel (0 : V) t u) (internalSetRel (0 : V) u t)} : V) := by
  obtain ⟨i, hi, rfl⟩ := ht.exists_fvar_of_zero
  obtain ⟨j, hj, rfl⟩ := hu.exists_fvar_of_zero
  let c : Fin 2 → V := ![i, j]
  have hc : ∀ x, c x ∈ (ω : V) := by simp [c, Fin.forall_fin_succ, hi, hj]
  let φ : Semiformula ℒₛₑₜ (Fin 2) 2 := “#1 = #0 → #0 = #1”
  have hSeed : InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀¹* φ))) := quoted_axiom hAx
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0), &0]) hSeed
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c (φ ⇜ ![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0), &0]) =
      internalSetImp (internalSetRel (0 : V) (internalSetFvar i) (internalSetFvar j))
        (internalSetRel (0 : V) (internalSetFvar j) (internalSetFvar i)) := by
    exact (internalSetImp_quoteFormula c
      (“&0 = &1” : Semiformula ℒₛₑₜ (Fin 2) 0) (“&1 = &0” : Semiformula ℒₛₑₜ (Fin 2) 0)).symm
  exact hCode ▸ hInst

/-- Instantiate the fixed transitivity axiom at arbitrary native terms. -/
theorem internalSetTaitProvable_eq_trans_instance {T t u v : V}
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.trans ℒₛₑₜ) ∈ T)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hu : IsInternalSetTerm (ω : V) (0 : V) u)
    (hv : IsInternalSetTerm (ω : V) (0 : V) v) :
    InternalSetTaitProvable T (singleton (internalSetImp (internalSetRel (0 : V) t u)
      (internalSetImp (internalSetRel (0 : V) u v) (internalSetRel (0 : V) t v)))) := by
  obtain ⟨i, hi, rfl⟩ := ht.exists_fvar_of_zero
  obtain ⟨j, hj, rfl⟩ := hu.exists_fvar_of_zero
  obtain ⟨k, hk, rfl⟩ := hv.exists_fvar_of_zero
  let c : Fin 3 → V := ![i, j, k]
  have hc : ∀ x, c x ∈ (ω : V) := by simp [c, Fin.forall_fin_succ, hi, hj, hk]
  let φ : Semiformula ℒₛₑₜ (Fin 3) 3 := “#2 = #1 → #1 = #0 → #2 = #0”
  have hSeed : InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀¹* φ))) := quoted_axiom hAx
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&2 : Semiterm ℒₛₑₜ (Fin 3) 0), &1, &0]) hSeed
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c (φ ⇜ ![(&2 : Semiterm ℒₛₑₜ (Fin 3) 0), &1, &0]) =
      internalSetImp (internalSetRel (0 : V) (internalSetFvar i) (internalSetFvar j))
        (internalSetImp (internalSetRel (0 : V) (internalSetFvar j) (internalSetFvar k))
          (internalSetRel (0 : V) (internalSetFvar i) (internalSetFvar k))) := by
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
        ((“&0 = &1” : Semiformula ℒₛₑₜ (Fin 3) 0) 🡒
          ((“&1 = &2” : Semiformula ℒₛₑₜ (Fin 3) 0) 🡒 (“&0 = &2” : Semiformula ℒₛₑₜ (Fin 3) 0))) = _
    rw [← internalSetImp_quoteFormula, ← internalSetImp_quoteFormula]
    rfl
  exact hCode ▸ hInst

/-- Native symmetry as a proof rule, not semantic equality of values. -/
theorem InternalSetTaitProvable.eq_symm {T t u : V}
    (h : InternalSetTaitProvable T ({internalSetRel (0 : V) t u} : V))
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T ({internalSetRel (0 : V) u t} : V) := by
  have hForm := isInternalSetSequent_singleton_iff.mp h.sequent
  obtain ⟨_, _, ht, hu⟩ := isInternalSetFormula_rel_iff.mp hForm
  exact (internalSetTaitProvable_eq_symm_instance hAx ht hu).modusPonens h

/-- Native transitivity combines actual derivations by modus ponens. -/
theorem InternalSetTaitProvable.eq_trans {T t u v : V}
    (h : InternalSetTaitProvable T ({internalSetRel (0 : V) t u} : V))
    (h' : InternalSetTaitProvable T ({internalSetRel (0 : V) u v} : V))
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.trans ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T ({internalSetRel (0 : V) t v} : V) := by
  obtain ⟨_, _, ht, hu⟩ := isInternalSetFormula_rel_iff.mp
    (isInternalSetSequent_singleton_iff.mp h.sequent)
  obtain ⟨_, _, _, hv⟩ := isInternalSetFormula_rel_iff.mp
    (isInternalSetSequent_singleton_iff.mp h'.sequent)
  exact ((internalSetTaitProvable_eq_trans_instance hAx ht hu hv).modusPonens h).modusPonens h'

/-- A literal relation-extensionality instance. The trailing verum in
the fixed two-term equality conjunction is preserved exactly. -/
theorem internalSetTaitProvable_rel_congr_instance (r : Language.Set.Rel 2)
    {T t u v w : V}
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hu : IsInternalSetTerm (ω : V) (0 : V) u)
    (hv : IsInternalSetTerm (ω : V) (0 : V) v)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w) :
    InternalSetTaitProvable T (singleton (internalSetImp
      (internalSetAnd (internalSetRel (0 : V) t u)
        (internalSetAnd (internalSetRel (0 : V) v w) internalSetVerum))
      (internalSetImp (internalSetRel (SetSyntaxQuotation.setRelCode 2 r) t v)
        (internalSetRel (SetSyntaxQuotation.setRelCode 2 r) u w)))) := by
  obtain ⟨i, hi, rfl⟩ := ht.exists_fvar_of_zero
  obtain ⟨j, hj, rfl⟩ := hu.exists_fvar_of_zero
  obtain ⟨k, hk, rfl⟩ := hv.exists_fvar_of_zero
  obtain ⟨l, hl, rfl⟩ := hw.exists_fvar_of_zero
  let c : Fin 4 → V := ![i, j, k, l]
  have hc : ∀ x, c x ∈ (ω : V) := by simp [c, Fin.forall_fin_succ, hi, hj, hk, hl]
  let φ : Semiformula ℒₛₑₜ (Fin 4) 4 :=
    (Matrix.conj fun a : Fin 2 ↦
      (“#(a.addCast 2) = #(a.addNat 2)” : Semiformula ℒₛₑₜ (Fin 4) 4)) 🡒
      Semiformula.rel r ![#0, #1] 🡒 Semiformula.rel r ![#2, #3]
  have hSeed : InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀¹* φ))) := quoted_axiom hAx
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&0 : Semiterm ℒₛₑₜ (Fin 4) 0), &2, &1, &3]) hSeed
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c (φ ⇜ ![(&0 : Semiterm ℒₛₑₜ (Fin 4) 0), &2, &1, &3]) =
      internalSetImp
        (internalSetAnd (internalSetRel (0 : V) (internalSetFvar i) (internalSetFvar j))
          (internalSetAnd (internalSetRel (0 : V) (internalSetFvar k) (internalSetFvar l))
            internalSetVerum))
        (internalSetImp (internalSetRel (SetSyntaxQuotation.setRelCode 2 r)
            (internalSetFvar i) (internalSetFvar k))
          (internalSetRel (SetSyntaxQuotation.setRelCode 2 r)
            (internalSetFvar j) (internalSetFvar l))) := by
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
        (((“&0 = &1” : Semiformula ℒₛₑₜ (Fin 4) 0) ⋏
          ((“&2 = &3” : Semiformula ℒₛₑₜ (Fin 4) 0) ⋏ ⊤)) 🡒
            (Semiformula.rel r ![&0, &2] 🡒 Semiformula.rel r ![&1, &3])) = _
    rw [← internalSetImp_quoteFormula, ← internalSetImp_quoteFormula]
    rfl
  exact hCode ▸ hInst

/-- Atomic congruence for either equality or membership, with arbitrary
valid native terms supplied by the equality premise derivations. -/
theorem InternalSetTaitProvable.rel_congr (r : Language.Set.Rel 2) {T t u v w : V}
    (h : InternalSetTaitProvable T ({internalSetRel (0 : V) t u} : V))
    (h' : InternalSetTaitProvable T ({internalSetRel (0 : V) v w} : V))
    (hAtom : InternalSetTaitProvable T
      ({internalSetRel (SetSyntaxQuotation.setRelCode 2 r) t v} : V))
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetRel (SetSyntaxQuotation.setRelCode 2 r) u w} : V) := by
  obtain ⟨_, _, ht, hu⟩ := isInternalSetFormula_rel_iff.mp
    (isInternalSetSequent_singleton_iff.mp h.sequent)
  obtain ⟨_, _, hv, hw⟩ := isInternalSetFormula_rel_iff.mp
    (isInternalSetSequent_singleton_iff.mp h'.sequent)
  have hTop : InternalSetTaitProvable T ({internalSetVerum} : V) :=
    internalSetTaitProvable_verum
      (isInternalSetSequent_singleton_iff.mpr
        (isInternalSetFormula_verum_iff.mpr zero_mem_ω)) (by simp)
  exact ((internalSetTaitProvable_rel_congr_instance r hAx ht hu hv hw).modusPonens
    (h.and_intro (h'.and_intro hTop))).modusPonens hAtom

theorem InternalSetTaitProvable.eq_congr {T t u v w : V}
    (h : InternalSetTaitProvable T ({internalSetRel (0 : V) t u} : V))
    (h' : InternalSetTaitProvable T ({internalSetRel (0 : V) v w} : V))
    (hEq : InternalSetTaitProvable T ({internalSetRel (0 : V) t v} : V))
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V)
      (Theory.Eq.relExt Language.Set.Rel.eq) ∈ T) :
    InternalSetTaitProvable T ({internalSetRel (0 : V) u w} : V) :=
  h.rel_congr Language.Set.Rel.eq h' hEq hAx

theorem InternalSetTaitProvable.mem_congr {T t u v w : V}
    (h : InternalSetTaitProvable T ({internalSetRel (0 : V) t u} : V))
    (h' : InternalSetTaitProvable T ({internalSetRel (0 : V) v w} : V))
    (hMem : InternalSetTaitProvable T ({internalSetRel (1 : V) t v} : V))
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V)
      (Theory.Eq.relExt Language.Set.Rel.mem) ∈ T) :
    InternalSetTaitProvable T ({internalSetRel (1 : V) u w} : V) :=
  h.rel_congr Language.Set.Rel.mem h' hMem hAx

theorem InternalSetZFProvable.eq_symm {t u : V}
    (h : InternalSetZFProvable (internalSetRel (0 : V) t u)) :
    InternalSetZFProvable (internalSetRel (0 : V) u t) :=
  InternalSetTaitProvable.eq_symm h (quoteSetSentence_mem_internalSetZFAxioms
    (zf_mem_of_eq _ Theory.IsEqAxiom.symm))

theorem InternalSetZFProvable.eq_trans {t u v : V}
    (h : InternalSetZFProvable (internalSetRel (0 : V) t u))
    (h' : InternalSetZFProvable (internalSetRel (0 : V) u v)) :
    InternalSetZFProvable (internalSetRel (0 : V) t v) :=
  InternalSetTaitProvable.eq_trans h h' (quoteSetSentence_mem_internalSetZFAxioms
    (zf_mem_of_eq _ Theory.IsEqAxiom.trans))

theorem InternalSetZFProvable.eq_congr {t u v w : V}
    (h : InternalSetZFProvable (internalSetRel (0 : V) t u))
    (h' : InternalSetZFProvable (internalSetRel (0 : V) v w))
    (hEq : InternalSetZFProvable (internalSetRel (0 : V) t v)) :
    InternalSetZFProvable (internalSetRel (0 : V) u w) :=
  InternalSetTaitProvable.eq_congr h h' hEq (quoteSetSentence_mem_internalSetZFAxioms
    (zf_mem_of_eq _
      (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) Language.Set.Rel.eq)))

theorem InternalSetZFProvable.mem_congr {t u v w : V}
    (h : InternalSetZFProvable (internalSetRel (0 : V) t u))
    (h' : InternalSetZFProvable (internalSetRel (0 : V) v w))
    (hMem : InternalSetZFProvable (internalSetRel (1 : V) t v)) :
    InternalSetZFProvable (internalSetRel (1 : V) u w) :=
  InternalSetTaitProvable.mem_congr h h' hMem (quoteSetSentence_mem_internalSetZFAxioms
    (zf_mem_of_eq _
      (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) Language.Set.Rel.mem)))
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitContextualTransport -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem insert_comm_native (p q Γ : V) :
    insert p (insert q Γ) = insert q (insert p Γ) := by
  ext x
  simp [or_left_comm]

/-- Expand a proved implication into its two signed sequent entries by
actual native identity steps and cut. The antecedent guard is necessary
because NNF negation is totalized on malformed raw objects. -/
theorem InternalSetTaitProvable.imp_expand_context {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert (internalSetImp p q) Γ))
    (hp : IsInternalSetOpenFormula p) :
    InternalSetTaitProvable T (insert (internalSetNeg p) (insert q Γ)) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hImp := h.sequent.2 (internalSetImp p q) (by simp)
  have hq := (isInternalSetFormula_or_iff.mp hImp).2
  let Δ : V := insert (internalSetNeg p) (insert q Γ)
  have hΔ : IsInternalSetSequent Δ := (hΓ.insert hq).insert hp.neg
  let Θ : V := insert (internalSetNeg (internalSetImp p q)) Δ
  have hΘ : IsInternalSetSequent Θ := hΔ.insert hImp.neg
  have hPos : InternalSetTaitProvable T (insert p Θ) :=
    internalSetTaitProvable_closed (p := p) (hΘ.insert hp) (by simp) (by simp [Θ, Δ])
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg q) Θ) :=
    internalSetTaitProvable_closed (p := q) (hΘ.insert hq.neg) (by simp [Θ, Δ]) (by simp)
  have hPrincipal : internalSetAnd p (internalSetNeg q) ∈ Θ := by
    rw [← internalSetNeg_imp hp]
    simp [Θ]
  have hNegImp : InternalSetTaitProvable T Θ := hPos.and_rule hNeg hΘ hPrincipal
  have hPosImp : InternalSetTaitProvable T (insert (internalSetImp p q) Δ) :=
    h.weaken (hΔ.insert hImp) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))))
  exact hPosImp.cut hNegImp hΔ hImp

/-- Modus ponens retaining an arbitrary common native side context. -/
theorem InternalSetTaitProvable.modusPonens_context {T Γ p q : V}
    (hpq : InternalSetTaitProvable T (insert (internalSetImp p q) Γ))
    (h : InternalSetTaitProvable T (insert p Γ)) :
    InternalSetTaitProvable T (insert q Γ) := by
  have hp := h.sequent.2 p (by simp)
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hq := (isInternalSetFormula_or_iff.mp
    (hpq.sequent.2 (internalSetImp p q) (by simp))).2
  have hNeg := hpq.imp_expand_context hp
  have hPos : InternalSetTaitProvable T (insert p (insert q Γ)) :=
    h.weaken ((hΓ.insert hq).insert hp) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))
  exact hPos.cut hNeg (hΓ.insert hq) hp

/-- Symmetry preserves every formula in the side context. -/
theorem InternalSetTaitProvable.eq_symm_context {T Γ t u : V}
    (h : InternalSetTaitProvable T (insert (internalSetRel (0 : V) t u) Γ))
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetRel (0 : V) u t) Γ) := by
  obtain ⟨_, _, ht, hu⟩ := isInternalSetFormula_rel_iff.mp
    (h.sequent.2 (internalSetRel (0 : V) t u) (by simp))
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hInst := internalSetTaitProvable_eq_symm_instance hAx ht hu
  have hForm := isInternalSetSequent_singleton_iff.mp hInst.sequent
  have hInstΓ : InternalSetTaitProvable T
      (insert (internalSetImp (internalSetRel (0 : V) t u) (internalSetRel (0 : V) u t)) Γ) :=
    hInst.weaken (hΓ.insert hForm) (by simp)
  exact hInstΓ.modusPonens_context h

/-- Positive atomic proof transport under two contextual equality guards. -/
theorem InternalSetTaitProvable.rel_congr_context (r : Language.Set.Rel 2)
    {T Γ t u v w : V}
    (h : InternalSetTaitProvable T (insert (internalSetRel (0 : V) t u) Γ))
    (h' : InternalSetTaitProvable T (insert (internalSetRel (0 : V) v w) Γ))
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetRel (SetSyntaxQuotation.setRelCode 2 r) t v))
        (insert (internalSetRel (SetSyntaxQuotation.setRelCode 2 r) u w) Γ)) := by
  obtain ⟨_, _, ht, hu⟩ := isInternalSetFormula_rel_iff.mp
    (h.sequent.2 (internalSetRel (0 : V) t u) (by simp))
  obtain ⟨_, _, hv, hw⟩ := isInternalSetFormula_rel_iff.mp
    (h'.sequent.2 (internalSetRel (0 : V) v w) (by simp))
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hTop : InternalSetTaitProvable T (insert (internalSetVerum : V) Γ) :=
    internalSetTaitProvable_verum
      (hΓ.insert (isInternalSetFormula_verum_iff.mpr zero_mem_ω)) (by simp)
  have hGuard := h.and_intro_context (h'.and_intro_context hTop)
  have hInst := internalSetTaitProvable_rel_congr_instance r hAx ht hu hv hw
  have hInstΓ := hInst.weaken (hΓ.insert
    (isInternalSetSequent_singleton_iff.mp hInst.sequent))
    (fun _ hq ↦ mem_insert.mpr (Or.inl (mem_singleton_iff.mp hq)))
  have hImp := hInstΓ.modusPonens_context hGuard
  have hr : SetSyntaxQuotation.setRelCode (V := V) 2 r ∈ (2 : V) := by
    cases r <;> simp [SetSyntaxQuotation.setRelCode]
  exact hImp.imp_expand_context (isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, hr, ht, hv⟩)

/-- Negative atoms are transported by reversing the positive instance
using the fixed symmetry axiom. -/
theorem InternalSetTaitProvable.nrel_congr_context (r : Language.Set.Rel 2)
    {T Γ t u v w : V}
    (h : InternalSetTaitProvable T (insert (internalSetRel (0 : V) t u) Γ))
    (h' : InternalSetTaitProvable T (insert (internalSetRel (0 : V) v w) Γ))
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hAx : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetNRel (SetSyntaxQuotation.setRelCode 2 r) t v))
        (insert (internalSetNRel (SetSyntaxQuotation.setRelCode 2 r) u w) Γ)) := by
  have hReverse := (h.eq_symm_context hSymm).rel_congr_context r
    (h'.eq_symm_context hSymm) hAx
  simpa only [internalSetNeg_rel, internalSetNeg_nrel, insert_comm_native] using hReverse

/-- Conjunction transport from signed transports of both children with
a shared context. Only the signed formulas occurring in the given
derivations need to be grammatical. -/
theorem InternalSetTaitProvable.and_congr_context {T Γ p p' q q' : V}
    (hP : InternalSetTaitProvable T (insert (internalSetNeg p) (insert p' Γ)))
    (hQ : InternalSetTaitProvable T (insert (internalSetNeg q) (insert q' Γ))) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetAnd p q)) (insert (internalSetAnd p' q') Γ)) := by
  have hnp := hP.sequent.2 (internalSetNeg p) (by simp)
  have hnq := hQ.sequent.2 (internalSetNeg q) (by simp)
  have hP' : InternalSetTaitProvable T
      (insert (internalSetOr (internalSetNeg p) (internalSetNeg q)) (insert p' Γ)) :=
    hP.or_intro_left_context hnq
  have hQ' : InternalSetTaitProvable T
      (insert (internalSetOr (internalSetNeg p) (internalSetNeg q)) (insert q' Γ)) :=
    hQ.or_intro_right_context hnp
  have hP'' : InternalSetTaitProvable T
      (insert p' (insert (internalSetNeg (internalSetAnd p q)) Γ)) := by
    simpa only [internalSetNeg_and, insert_comm_native] using hP'
  have hQ'' : InternalSetTaitProvable T
      (insert q' (insert (internalSetNeg (internalSetAnd p q)) Γ)) := by
    simpa only [internalSetNeg_and, insert_comm_native] using hQ'
  simpa only [insert_comm_native] using hP''.and_intro_context hQ''

/-- Disjunction transport in the same arbitrary native context. -/
theorem InternalSetTaitProvable.or_congr_context {T Γ p p' q q' : V}
    (hP : InternalSetTaitProvable T (insert (internalSetNeg p) (insert p' Γ)))
    (hQ : InternalSetTaitProvable T (insert (internalSetNeg q) (insert q' Γ))) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetOr p q)) (insert (internalSetOr p' q') Γ)) := by
  have hp' := hP.sequent.2 p' (by simp)
  have hq' := hQ.sequent.2 q' (by simp)
  have hP' : InternalSetTaitProvable T (insert p' (insert (internalSetNeg p) Γ)) := by
    simpa only [insert_comm_native] using hP
  have hQ' : InternalSetTaitProvable T (insert q' (insert (internalSetNeg q) Γ)) := by
    simpa only [insert_comm_native] using hQ
  have hP'' : InternalSetTaitProvable T
      (insert (internalSetNeg p) (insert (internalSetOr p' q') Γ)) := by
    simpa only [insert_comm_native] using hP'.or_intro_left_context hq'
  have hQ'' : InternalSetTaitProvable T
      (insert (internalSetNeg q) (insert (internalSetOr p' q') Γ)) := by
    simpa only [insert_comm_native] using hQ'.or_intro_right_context hp'
  simpa only [internalSetNeg_or] using hP''.and_intro_context hQ''

/-- Native relation-code version, covering both members of the internal
two-element relation language without assuming an external code decoder. -/
theorem InternalSetTaitProvable.rel_congr_context_native {T Γ r t u v w : V}
    (h : InternalSetTaitProvable T (insert (internalSetRel (0 : V) t u) Γ))
    (hr : r ∈ (2 : V))
    (h' : InternalSetTaitProvable T (insert (internalSetRel (0 : V) v w) Γ))
    (hAx : ∀ s : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt s) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetRel r t v)) (insert (internalSetRel r u w) Γ)) := by
  rcases (mem_two_iff r).mp hr with rfl | rfl
  · exact h.rel_congr_context Language.Set.Rel.eq h' (hAx Language.Set.Rel.eq)
  · exact h.rel_congr_context Language.Set.Rel.mem h' (hAx Language.Set.Rel.mem)

/-- Native negative relation-code transport with the same shared context. -/
theorem InternalSetTaitProvable.nrel_congr_context_native {T Γ r t u v w : V}
    (h : InternalSetTaitProvable T (insert (internalSetRel (0 : V) t u) Γ))
    (hr : r ∈ (2 : V))
    (h' : InternalSetTaitProvable T (insert (internalSetRel (0 : V) v w) Γ))
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hAx : ∀ s : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt s) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetNRel r t v)) (insert (internalSetNRel r u w) Γ)) := by
  rcases (mem_two_iff r).mp hr with rfl | rfl
  · exact h.nrel_congr_context Language.Set.Rel.eq h' hSymm (hAx Language.Set.Rel.eq)
  · exact h.nrel_congr_context Language.Set.Rel.mem h' hSymm (hAx Language.Set.Rel.mem)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetEmptyMembership -/

namespace FFL.FirstOrder.SetTheory
section
/-- Fixed direct empty-set membership theorem. The empty predicate is
literal, so the equality/membership atoms carry no extra graph wrappers. -/
def setEmptyMembershipSentence : Sentence ℒₛₑₜ :=
  “∀ x y, (∀ w, w ∉ y) → x ∉ y”

theorem zf_provable_emptyMembershipSentence : 𝗭𝗙 ⊢ setEmptyMembershipSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  have hEval : M↓[ℒₛₑₜ] ⊧ setEmptyMembershipSentence ↔
      ∀ x y : M, (∀ w : M, w ∉ y) → x ∉ y := by
    simp [setEmptyMembershipSentence, models_iff]
  exact hEval.mpr (fun _ _ hy ↦ hy _)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An actual native derivation of this one fixed external theorem. -/
theorem internalSetZFProvable_emptyMembershipSentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setEmptyMembershipSentence) :=
  internalSetZFProvable_of_provable zf_provable_emptyMembershipSentence

/-- Fixed-pattern native instantiation at arbitrary native term indices;
the supplied terms need not be externally quoted syntax. -/
theorem internalSetTaitProvable_empty_not_mem_instance {T w y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setEmptyMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    InternalSetTaitProvable T (singleton (internalSetImp
      (internalSetSyntacticSubst y internalSetEmptyName)
      (internalSetNRel (1 : V) w y))) := by
  obtain ⟨i, hi, rfl⟩ := hw.exists_fvar_of_zero
  obtain ⟨j, hj, rfl⟩ := hy.exists_fvar_of_zero
  let c : Fin 2 → V := ![i, j]
  have hc : ∀ x, c x ∈ (ω : V) := by simp [c, Fin.forall_fin_succ, hi, hj]
  let φ : Semiformula ℒₛₑₜ (Fin 2) 2 := “y x. (∀ w, w ∉ y) → x ∉ y”
  let ψ : Semiformula ℒₛₑₜ (Fin 2) 1 := “y. ∀ w, w ∉ y”
  have hSeed' : InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀¹* φ))) := hSeed
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0), &0]) hSeed'
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      (φ ⇜ ![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0), &0]) =
      internalSetImp
        (internalSetSyntacticSubst (internalSetFvar j) (internalSetEmptyName : V))
        (internalSetNRel (1 : V) (internalSetFvar i) (internalSetFvar j)) := by
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      ((ψ/[(&1 : Semiterm ℒₛₑₜ (Fin 2) 0)]) 🡒
        (“&0 ∉ &1” : Semiformula ℒₛₑₜ (Fin 2) 0)) = _
    rw [← internalSetImp_quoteFormula,
      ← internalSetSyntacticSubst_quoteFormulaWithCode c hc
        (&1 : Semiterm ℒₛₑₜ (Fin 2) 0) ψ]
    rfl
  exact hCode ▸ hInst

/-- An actual contextual empty-name instance gives nonmembership by
native modus ponens, not by evaluating a name in a semantic carrier. -/
theorem InternalSetTaitProvable.empty_not_mem_context {T Γ w y : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setEmptyMembershipSentence} : V))
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hEmpty : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst y internalSetEmptyName) Γ)) :
    InternalSetTaitProvable T (insert (internalSetNRel (1 : V) w y) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hEmpty.sequent.subset (by intro p hp; simp [hp])
  have hInst := internalSetTaitProvable_empty_not_mem_instance hSeed hw hy
  have hInst' := hInst.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hInst.sequent))
    (fun _ hq ↦ mem_insert.mpr (Or.inl (mem_singleton_iff.mp hq)))
  exact hInst'.modusPonens_context hEmpty
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetMembershipQuantifiers -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Membership-bounded universal quantification over a native term.
The inserted binder shifts the bound indices of the bounding term. -/
noncomputable def internalSetMembershipBall (s p : V) : V :=
  internalSetAll (internalSetOr
    (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p)

/-- Membership-bounded existential quantification over a native term. -/
noncomputable def internalSetMembershipBex (s p : V) : V :=
  internalSetExs (internalSetAnd
    (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p)

instance internalSetMembershipBall.definable :
    ℒₛₑₜ-function₂[V] internalSetMembershipBall := by
  unfold internalSetMembershipBall
  zdef

instance internalSetMembershipBex.definable :
    ℒₛₑₜ-function₂[V] internalSetMembershipBex := by
  unfold internalSetMembershipBex
  zdef

private theorem bound_zero_term :
    IsInternalSetTerm (ω : V) (1 : V) (internalSetBvar (0 : V)) :=
  isInternalSetTerm_bvar_iff.mpr ⟨one_mem_ω, by simp [one_def, zero_def]⟩

private theorem ball_body_formula {s p : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    IsInternalSetFormula (ω : V) (1 : V) (internalSetOr
      (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p) := by
  exact isInternalSetFormula_or_iff.mpr
    ⟨isInternalSetFormula_nrel_iff.mpr
      ⟨one_mem_ω, by simp, bound_zero_term,
        by simpa only [succ_zero_eq_one] using hs.shift⟩, hp⟩

private theorem bex_body_formula {s p : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    IsInternalSetFormula (ω : V) (1 : V) (internalSetAnd
      (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p) := by
  exact isInternalSetFormula_and_iff.mpr
    ⟨isInternalSetFormula_rel_iff.mpr
      ⟨one_mem_ω, by simp, bound_zero_term,
        by simpa only [succ_zero_eq_one] using hs.shift⟩, hp⟩

theorem internalSetMembershipBall_formula {s p : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    IsInternalSetOpenFormula (internalSetMembershipBall s p) := by
  exact isInternalSetFormula_all_iff.mpr
    ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using ball_body_formula hs hp⟩

theorem internalSetMembershipBex_formula {s p : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    IsInternalSetOpenFormula (internalSetMembershipBex s p) := by
  exact isInternalSetFormula_exs_iff.mpr
    ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using bex_body_formula hs hp⟩

/-- Literal NNF duality holds even before grammar is supplied. -/
theorem internalSetNeg_membershipBall (s p : V) :
    internalSetNeg (internalSetMembershipBall s p) =
      internalSetMembershipBex s (internalSetNeg p) := by
  simp only [internalSetMembershipBall, internalSetMembershipBex,
    internalSetNeg_all, internalSetNeg_or, internalSetNeg_nrel]

theorem internalSetNeg_membershipBex (s p : V) :
    internalSetNeg (internalSetMembershipBex s p) =
      internalSetMembershipBall s (internalSetNeg p) := by
  simp only [internalSetMembershipBall, internalSetMembershipBex,
    internalSetNeg_exs, internalSetNeg_and, internalSetNeg_rel]

private theorem term_action_shift_zero {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (b : V) :
    internalSetTermSubst b internalSetFreeIdentityMap (internalSetTermShift s) = s := by
  obtain ⟨i, hi, rfl⟩ := hs.exists_fvar_of_zero
  rw [internalSetTermShift_fvar, internalSetTermSubst_fvar, internalSetFreeIdentityMap_value hi]

private theorem term_action_open_zero {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (b : V) :
    internalSetTermSubst b internalSetFreeShiftMap (internalSetTermShift s) =
      internalSetTermFreeShift s := by
  obtain ⟨i, _hi, rfl⟩ := hs.exists_fvar_of_zero
  rw [internalSetTermShift_fvar, internalSetTermFreeShift, internalSetTermSubst_fvar,
    internalSetTermSubst_fvar]

/-- A scalar instance of the bounded universal body has the literal
membership guard and the ordinary capture-avoiding body instance. -/
theorem internalSetSyntacticSubst_membershipBallBody {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (t p : V) :
    internalSetSyntacticSubst t (internalSetOr
      (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p) =
      internalSetOr (internalSetNRel (1 : V) t s) (internalSetSyntacticSubst t p) := by
  simp only [internalSetSyntacticSubst, internalSetSubst,
    internalSetSubstAt_or zero_mem_ω, internalSetSubstAt_nrel zero_mem_ω,
    internalSetSubstBoundAt_zero, internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar, internalSetBoundSingletonMap_value, term_action_shift_zero hs]

theorem internalSetSyntacticSubst_membershipBexBody {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (t p : V) :
    internalSetSyntacticSubst t (internalSetAnd
      (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p) =
      internalSetAnd (internalSetRel (1 : V) t s) (internalSetSyntacticSubst t p) := by
  simp only [internalSetSyntacticSubst, internalSetSubst,
    internalSetSubstAt_and zero_mem_ω, internalSetSubstAt_rel zero_mem_ω,
    internalSetSubstBoundAt_zero, internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar, internalSetBoundSingletonMap_value, term_action_shift_zero hs]

/-- Fresh opening shifts all old free labels, including the bound term. -/
theorem internalSetSyntacticFree_membershipBallBody {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (p : V) :
    internalSetSyntacticFree (internalSetOr
      (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p) =
      internalSetOr (internalSetNRel (1 : V) (internalSetFvar (0 : V))
        (internalSetTermFreeShift s)) (internalSetSyntacticFree p) := by
  simp only [internalSetSyntacticFree, internalSetSubst,
    internalSetSubstAt_or zero_mem_ω, internalSetSubstAt_nrel zero_mem_ω,
    internalSetSubstBoundAt_zero, internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar, internalSetBoundSingletonMap_value, term_action_open_zero hs]

theorem internalSetSyntacticFree_membershipBexBody {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (p : V) :
    internalSetSyntacticFree (internalSetAnd
      (internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift s)) p) =
      internalSetAnd (internalSetRel (1 : V) (internalSetFvar (0 : V))
        (internalSetTermFreeShift s)) (internalSetSyntacticFree p) := by
  simp only [internalSetSyntacticFree, internalSetSubst,
    internalSetSubstAt_and zero_mem_ω, internalSetSubstAt_rel zero_mem_ω,
    internalSetSubstBoundAt_zero, internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar, internalSetBoundSingletonMap_value, term_action_open_zero hs]

/-- Shift free labels while retaining the one existing bound variable.
This is substitution at depth one, not the zero-context shift operation. -/
noncomputable def internalSetBinderFreeShift (p : V) : V :=
  internalSetSubstAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V) p

instance internalSetBinderFreeShift.definable :
    ℒₛₑₜ-function₁[V] internalSetBinderFreeShift := by
  unfold internalSetBinderFreeShift
  exact Language.DefinableFunction₂.comp
    (F := internalSetSubstAt (ω : V) 0 ∅ internalSetFreeShiftMap)
    (Language.DefinableFunction.const (1 : V)) (Language.DefinableFunction.projection 0)

theorem IsInternalSetFormula.binderFreeShift {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    IsInternalSetFormula (ω : V) (1 : V) (internalSetBinderFreeShift p) := by
  have hAll : IsInternalSetOpenFormula (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr
      ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hp⟩
  have hShift := hAll.syntacticShift
  rw [internalSetSyntacticShift, internalSetSubst_all] at hShift
  simpa only [internalSetBinderFreeShift, succ_zero_eq_one] using
    (isInternalSetFormula_all_iff.mp hShift).2

theorem internalSetBinderFreeShift_neg {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    internalSetBinderFreeShift (internalSetNeg p) =
      internalSetNeg (internalSetBinderFreeShift p) :=
  internalSetSubstAt_neg hp one_mem_ω

private theorem one_bound_action :
    internalSetTermSubst
      (internalSetSubstBoundAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V))
      (internalSetSubstFreeAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V))
      (internalSetBvar (0 : V)) = internalSetBvar (0 : V) := by
  rw [internalSetTermSubst_bvar]
  change (internalSetSubstBoundAt (ω : V) 0 ∅ internalSetFreeShiftMap (succ (0 : V))) ‘ 0 = _
  rw [internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero]
  exact internalSetBoundLift_zero zero_mem_ω zero_mem_ω
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2

private theorem one_free_action {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) :
    internalSetTermSubst
      (internalSetSubstBoundAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V))
      (internalSetSubstFreeAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V))
      (internalSetTermShift s) = internalSetTermShift (internalSetTermFreeShift s) := by
  obtain ⟨i, hi, rfl⟩ := hs.exists_fvar_of_zero
  simp only [internalSetTermShift_fvar, internalSetTermSubst_fvar]
  change (internalSetSubstFreeAt (ω : V) 0 ∅ internalSetFreeShiftMap (succ (0 : V))) ‘ i = _
  simp only [internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero, internalSetSubstFreeAt_zero,
    internalSetShiftMap_value internalSetFreeShiftMap_mem_function hi,
    internalSetFreeShiftMap_value hi, internalSetTermShift_fvar,
    internalSetTermFreeShift, internalSetTermSubst_fvar]

theorem internalSetSyntacticShift_membershipBall {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (p : V) :
    internalSetSyntacticShift (internalSetMembershipBall s p) =
      internalSetMembershipBall (internalSetTermFreeShift s) (internalSetBinderFreeShift p) := by
  unfold internalSetSyntacticShift internalSetMembershipBall internalSetSubst
  rw [internalSetSubstAt_all zero_mem_ω]
  have hOne : succ (0 : V) = (1 : V) := rfl
  rw [hOne, internalSetSubstAt_or one_mem_ω, internalSetSubstAt_nrel one_mem_ω,
    one_bound_action, one_free_action hs]
  rfl

theorem internalSetSyntacticShift_membershipBex {s : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s) (p : V) :
    internalSetSyntacticShift (internalSetMembershipBex s p) =
      internalSetMembershipBex (internalSetTermFreeShift s) (internalSetBinderFreeShift p) := by
  unfold internalSetSyntacticShift internalSetMembershipBex internalSetSubst
  rw [internalSetSubstAt_exs zero_mem_ω]
  have hOne : succ (0 : V) = (1 : V) := rfl
  rw [hOne, internalSetSubstAt_and one_mem_ω, internalSetSubstAt_rel one_mem_ω,
    one_bound_action, one_free_action hs]
  rfl

/-- Bounded existential introduction is an actual native conjunction
step followed by existential introduction, retaining the common context. -/
theorem InternalSetTaitProvable.membershipBex_intro_context {T Γ s p t : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hMem : InternalSetTaitProvable T (insert (internalSetRel (1 : V) t s) Γ))
    (hP : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ)) :
    InternalSetTaitProvable T (insert (internalSetMembershipBex s p) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hMem.sequent.subset (by intro q hq; simp [hq])
  apply InternalSetTaitProvable.exs_intro_context (bex_body_formula hs hp) ht hΓ
  rw [internalSetSyntacticSubst_membershipBexBody hs]
  exact hMem.and_intro_context hP

/-- Bounded universal elimination uses the supplied membership proof;
no semantic interpretation of either premise replaces a native cut. -/
theorem InternalSetTaitProvable.membershipBall_elim_context {T Γ s p t : V}
    (h : InternalSetTaitProvable T (insert (internalSetMembershipBall s p) Γ))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hMem : InternalSetTaitProvable T (insert (internalSetRel (1 : V) t s) Γ)) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ) := by
  have hInst := h.all_elim_context (ball_body_formula hs hp) ht
  rw [internalSetSyntacticSubst_membershipBallBody hs] at hInst
  have hImp : InternalSetTaitProvable T (insert
      (internalSetImp (internalSetRel (1 : V) t s) (internalSetSyntacticSubst t p)) Γ) := by
    simpa only [internalSetImp, internalSetNeg_rel] using hInst
  exact hImp.modusPonens_context hMem

/-- Fresh bounded universal introduction shifts the entire old context,
the bounding term, and the body's pre-existing free names. -/
theorem InternalSetTaitProvable.membershipBall_intro_context {T Γ s p : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T (insert
      (internalSetOr (internalSetNRel (1 : V) (internalSetFvar (0 : V))
        (internalSetTermFreeShift s)) (internalSetSyntacticFree p))
      (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T (insert (internalSetMembershipBall s p) Γ) := by
  apply InternalSetTaitProvable.all_intro_context (ball_body_formula hs hp) hΓ
  simpa only [internalSetSyntacticFree_membershipBallBody hs] using h

/-- The dual bounded existential case rule uses its actual opened body
in the same shifted eigenvariable context as ordinary existential elimination. -/
theorem InternalSetTaitProvable.membershipBex_elim_context {T Γ s p : V}
    (h : InternalSetTaitProvable T (insert (internalSetMembershipBex s p) Γ))
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hΓ : IsInternalSetSequent Γ)
    (hCase : InternalSetTaitProvable T (insert (internalSetNeg
      (internalSetAnd (internalSetRel (1 : V) (internalSetFvar (0 : V))
        (internalSetTermFreeShift s)) (internalSetSyntacticFree p)))
      (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T Γ := by
  apply h.exs_elim (bex_body_formula hs hp) hΓ
  simpa only [internalSetSyntacticFree_membershipBexBody hs] using hCase
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitEqualitySubstitution -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The definable induction invariant for equality substitution. Its two
actions and shared context are native sets; no proof family is selected. -/
def InternalSetSubstitutionCongruent (T n p : V) : Prop :=
  ∀ b₀ f₀ b₁ f₁ Γ,
    InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ →
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSubst (ω : V) 0 b₀ f₀ p))
        (insert (internalSetSubst (ω : V) 0 b₁ f₁ p) Γ))

instance InternalSetSubstitutionCongruent.definable :
    ℒₛₑₜ-relation₃[V] InternalSetSubstitutionCongruent := by
  unfold InternalSetSubstitutionCongruent
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.all
  apply Language.Definable.imp
  · zdef
  · zdef

private theorem substBody_formula {n p b f : V} (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula (ω : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V)) :
    IsInternalSetFormula (ω : V) (1 : V)
      (internalSetSubstAt (ω : V) 0 b f (1 : V) p) := by
  have hAll : IsInternalSetFormula (ω : V) n (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨hn, hp⟩
  have h := hAll.subst zero_mem_ω hb hf
  rw [internalSetSubst, internalSetSubstAt_all zero_mem_ω] at h
  simpa only [succ_zero_eq_one] using (isInternalSetFormula_all_iff.mp h).2

/-- Equality substitution for arbitrary native formulas by definable
native formula induction. Bound contexts, formula trees and input proof
lengths may all be internally nonstandard. -/
theorem internalSetTaitProvable_subst_congr {T n p b₀ f₀ b₁ f₁ Γ : V}
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T)
    (hp : IsInternalSetFormula (ω : V) n p)
    (hEnv : InternalSetEqualityEnvironment T n b₀ f₀ b₁ f₁ Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSubst (ω : V) 0 b₀ f₀ p))
        (insert (internalSetSubst (ω : V) 0 b₁ f₁ p) Γ)) := by
  have hAll : InternalSetSubstitutionCongruent T n p := by
    refine hp.induction (fun n p ↦ InternalSetSubstitutionCongruent T n p)
      (by zdef) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro n r t u _hn hr ht hu b₀ f₀ b₁ f₁ Γ hEnv
      have hT : InternalSetTaitProvable T
          (insert (internalSetRel (0 : V) (internalSetTermSubst b₀ f₀ t)
            (internalSetTermSubst b₁ f₁ t)) Γ) := hEnv.term ht
      have hU : InternalSetTaitProvable T
          (insert (internalSetRel (0 : V) (internalSetTermSubst b₀ f₀ u)
            (internalSetTermSubst b₁ f₁ u)) Γ) := hEnv.term hu
      simpa only [internalSetSubst, internalSetSubstAt_rel zero_mem_ω,
        internalSetSubstBoundAt_zero, internalSetSubstFreeAt_zero] using
        hT.rel_congr_context_native hr hU hRel
    · intro n r t u _hn hr ht hu b₀ f₀ b₁ f₁ Γ hEnv
      have hT : InternalSetTaitProvable T
          (insert (internalSetRel (0 : V) (internalSetTermSubst b₀ f₀ t)
            (internalSetTermSubst b₁ f₁ t)) Γ) := hEnv.term ht
      have hU : InternalSetTaitProvable T
          (insert (internalSetRel (0 : V) (internalSetTermSubst b₀ f₀ u)
            (internalSetTermSubst b₁ f₁ u)) Γ) := hEnv.term hu
      simpa only [internalSetSubst, internalSetSubstAt_nrel zero_mem_ω,
        internalSetSubstBoundAt_zero, internalSetSubstFreeAt_zero] using
        hT.nrel_congr_context_native hr hU hSymm hRel
    · intro n _hn b₀ f₀ b₁ f₁ Γ hEnv
      have hTop : IsInternalSetOpenFormula (internalSetVerum : V) :=
        isInternalSetFormula_verum_iff.mpr zero_mem_ω
      simpa only [internalSetSubst, internalSetSubstAt_verum zero_mem_ω] using
        (internalSetTaitProvable_verum (T := T)
          ((hEnv.sequent.insert hTop).insert hTop.neg) (by simp))
    · intro n _hn b₀ f₀ b₁ f₁ Γ hEnv
      have hBot : IsInternalSetOpenFormula (internalSetFalsum : V) :=
        isInternalSetFormula_falsum_iff.mpr zero_mem_ω
      simpa only [internalSetSubst, internalSetSubstAt_falsum zero_mem_ω] using
        (internalSetTaitProvable_verum (T := T)
          ((hEnv.sequent.insert hBot).insert hBot.neg) (by simp))
    · intro n p q _hp _hq ihp ihq b₀ f₀ b₁ f₁ Γ hEnv
      have hP := ihp b₀ f₀ b₁ f₁ Γ hEnv
      have hQ := ihq b₀ f₀ b₁ f₁ Γ hEnv
      simpa only [internalSetSubst, internalSetSubstAt_and zero_mem_ω] using
        hP.and_congr_context hQ
    · intro n p q _hp _hq ihp ihq b₀ f₀ b₁ f₁ Γ hEnv
      have hP := ihp b₀ f₀ b₁ f₁ Γ hEnv
      have hQ := ihq b₀ f₀ b₁ f₁ Γ hEnv
      simpa only [internalSetSubst, internalSetSubstAt_or zero_mem_ω] using
        hP.or_congr_context hQ
    · intro n p hn hp ih b₀ f₀ b₁ f₁ Γ hEnv
      have hCase := ih (internalSetOpenedBoundMap b₀) (internalSetOpenedFreeMap f₀)
        (internalSetOpenedBoundMap b₁) (internalSetOpenedFreeMap f₁)
        (internalSetShiftSequent Γ) (hEnv.q hn hRefl)
      rw [← internalSetSyntacticFree_substBody hp hEnv.bound_left hEnv.free_left,
        ← internalSetSyntacticFree_substBody hp hEnv.bound_right hEnv.free_right] at hCase
      have hOut := hCase.all_congr_context
        (substBody_formula hn hp hEnv.bound_left hEnv.free_left)
        (substBody_formula hn hp hEnv.bound_right hEnv.free_right) hEnv.sequent
      simpa only [internalSetSubst, internalSetSubstAt_all zero_mem_ω, succ_zero_eq_one] using hOut
    · intro n p hn hp ih b₀ f₀ b₁ f₁ Γ hEnv
      have hCase := ih (internalSetOpenedBoundMap b₀) (internalSetOpenedFreeMap f₀)
        (internalSetOpenedBoundMap b₁) (internalSetOpenedFreeMap f₁)
        (internalSetShiftSequent Γ) (hEnv.q hn hRefl)
      rw [← internalSetSyntacticFree_substBody hp hEnv.bound_left hEnv.free_left,
        ← internalSetSyntacticFree_substBody hp hEnv.bound_right hEnv.free_right] at hCase
      have hOut := hCase.exs_congr_context
        (substBody_formula hn hp hEnv.bound_left hEnv.free_left)
        (substBody_formula hn hp hEnv.bound_right hEnv.free_right) hEnv.sequent
      simpa only [internalSetSubst, internalSetSubstAt_exs zero_mem_ω, succ_zero_eq_one] using hOut
  exact hAll b₀ f₀ b₁ f₁ Γ hEnv

/-- The signed scalar equality-substitution sequent for a genuinely
arbitrary native unary formula. Only the fixed equality axioms are quoted. -/
theorem internalSetTaitProvable_eq_substitution {T p s t : V}
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s p))
        (insert (internalSetSyntacticSubst t p)
          ({internalSetNeg (internalSetRel (0 : V) s t)} : V))) := by
  let Γ : V := {internalSetNeg (internalSetRel (0 : V) s t)}
  have hEq : IsInternalSetOpenFormula (internalSetRel (0 : V) s t) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hs, ht⟩
  have hΓ : IsInternalSetSequent Γ := isInternalSetSequent_singleton_iff.mpr hEq.neg
  have hEnv : InternalSetEqualityEnvironment T (1 : V)
      (internalSetBoundSingletonMap s) internalSetFreeIdentityMap
      (internalSetBoundSingletonMap t) internalSetFreeIdentityMap Γ := by
    refine ⟨internalSetBoundSingletonMap_mem_function hs, internalSetFreeIdentityMap_mem_function,
      internalSetBoundSingletonMap_mem_function ht,
      internalSetFreeIdentityMap_mem_function, hΓ, ?_, ?_⟩
    · intro i hi
      have hiZero : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
      subst i
      rw [internalSetBoundSingletonMap_value, internalSetBoundSingletonMap_value]
      exact internalSetTaitProvable_closed (p := internalSetRel (0 : V) s t)
        (hΓ.insert hEq) (by simp) (by simp [Γ])
    · intro x hx
      rw [internalSetFreeIdentityMap_value hx]
      have hxTerm : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar x) :=
        isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, hx⟩
      have hh := internalSetTaitProvable_eq_refl hRefl hxTerm
      exact hh.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp hh.sequent)) (by simp)
  exact internalSetTaitProvable_subst_congr hRefl hSymm hRel hp hEnv

/-- Package scalar substitution as the actual native implication code. -/
theorem internalSetTaitProvable_eq_substitution_imp {T p s t : V}
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetTaitProvable T (singleton (internalSetImp (internalSetRel (0 : V) s t)
      (internalSetImp (internalSetSyntacticSubst s p) (internalSetSyntacticSubst t p)))) := by
  have hEq : IsInternalSetOpenFormula (internalSetRel (0 : V) s t) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hs, ht⟩
  have hSigned := internalSetTaitProvable_eq_substitution hRefl hSymm hRel hp hs ht
  have hImp := hSigned.imp_intro_context (hp.syntacticSubst hs)
  have hSwap : insert (internalSetImp
      (internalSetSyntacticSubst s p) (internalSetSyntacticSubst t p))
      ({internalSetNeg (internalSetRel (0 : V) s t)} : V) =
      insert (internalSetNeg (internalSetRel (0 : V) s t))
        ({internalSetImp (internalSetSyntacticSubst s p) (internalSetSyntacticSubst t p)} : V) := by
    ext r
    simp [or_comm]
  rw [hSwap] at hImp
  exact hImp.imp_intro hEq

/-- Native ZF proves equality substitution for every native unary body;
this is not quotation of a theorem with an externally standard body. -/
theorem internalSetZFProvable_eq_substitution {p s t : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetZFProvable (internalSetImp (internalSetRel (0 : V) s t)
      (internalSetImp (internalSetSyntacticSubst s p) (internalSetSyntacticSubst t p))) :=
  internalSetTaitProvable_eq_substitution_imp
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r))) hp hs ht
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetMembershipQuantifierSubstitution -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The native bounded universal constructor works in every native
source context, not only the zero-target context of its proof rules. -/
theorem internalSetMembershipBall_source_formula {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (succ n) p) :
    IsInternalSetFormula X n (internalSetMembershipBall t p) := by
  have hZero : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
    apply isInternalSetTerm_bvar_iff.mpr
    refine ⟨ω_succ_closed ht.1, ?_⟩
    have := IsOrdinal.nat ht.1
    have hh : (∅ : V) ∈ succ n :=
      IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
    simpa only [zero_def] using hh
  exact isInternalSetFormula_all_iff.mpr ⟨ht.1,
    isInternalSetFormula_or_iff.mpr
      ⟨isInternalSetFormula_nrel_iff.mpr
        ⟨ω_succ_closed ht.1, by simp, hZero, ht.shift⟩, hp⟩⟩

theorem internalSetMembershipBex_source_formula {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalSetFormula X (succ n) p) :
    IsInternalSetFormula X n (internalSetMembershipBex t p) := by
  have hNeg := (internalSetMembershipBall_source_formula ht hp.neg).neg
  simpa only [internalSetNeg_membershipBall, internalSetNeg_neg hp] using hNeg

/-- Simultaneously substituting all old parameters leaves precisely one
bound variable in the body, at any native source arity. -/
theorem internalSetSubstBody_formula {n p b : V}
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    IsInternalSetFormula (ω : V) (1 : V)
      (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V) p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hAll : IsInternalSetFormula (ω : V) n (internalSetAll p) :=
    isInternalSetFormula_all_iff.mpr ⟨hn, hp.mono_free (empty_subset _)⟩
  have hSub := hAll.subst zero_mem_ω hb internalSetFreeIdentityMap_mem_function
  rw [internalSetSubst_all] at hSub
  simpa only [succ_zero_eq_one] using (isInternalSetFormula_all_iff.mp hSub).2

/-- Raw simultaneous substitution commutes with bounded universal
quantification. Only the bounding term needs source grammar here; the
body may be an arbitrary raw native object. -/
theorem internalSetSubst_membershipBall {n t b : V}
    (ht : IsInternalSetTerm (∅ : V) n t)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (p : V) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetMembershipBall t p) =
      internalSetMembershipBall (internalSetTermSubst b internalSetFreeIdentityMap t)
        (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V) p) := by
  unfold internalSetMembershipBall internalSetSubst
  rw [internalSetSubstAt_all zero_mem_ω]
  rw [internalSetSubstAt_or (ω_succ_closed zero_mem_ω),
    internalSetSubstAt_nrel (ω_succ_closed zero_mem_ω)]
  simp only [internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero, internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar, internalSetBoundLift_zero ht.1 zero_mem_ω hb,
    internalSetTermSubst_lift_shift ht zero_mem_ω hb
      internalSetFreeIdentityMap_mem_function (empty_subset (ω : V))]
  rfl

theorem internalSetSubst_membershipBex {n t b : V}
    (ht : IsInternalSetTerm (∅ : V) n t)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (p : V) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetMembershipBex t p) =
      internalSetMembershipBex (internalSetTermSubst b internalSetFreeIdentityMap t)
        (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V) p) := by
  unfold internalSetMembershipBex internalSetSubst
  rw [internalSetSubstAt_exs zero_mem_ω]
  rw [internalSetSubstAt_and (ω_succ_closed zero_mem_ω),
    internalSetSubstAt_rel (ω_succ_closed zero_mem_ω)]
  simp only [internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero, internalSetSubstFreeAt_zero,
    internalSetTermSubst_bvar, internalSetBoundLift_zero ht.1 zero_mem_ω hb,
    internalSetTermSubst_lift_shift ht zero_mem_ω hb
      internalSetFreeIdentityMap_mem_function (empty_subset (ω : V))]
  rfl

/-- Quotation of the external bounded constructor is its literal native
constructor. Free-name codes can be arbitrary and noninjective. -/
theorem quoteFormula_membershipBall {ξ : Type*} (freeCode : ξ → V) {n : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode (membershipBall t φ) =
      internalSetMembershipBall
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode t)
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode freeCode φ) := by
  simp only [membershipBall, quoteSetFormula_all, quoteSetFormula_or,
    quoteSetFormula_nrel, Matrix.cons_val_zero, Matrix.cons_val_one,
    quoteSetTerm_bvar, Fin.val_zero, cast_zero_def,
    ← internalSetTermShift_quoteTerm, internalSetMembershipBall]
  rfl

theorem quoteFormula_membershipBex {ξ : Type*} (freeCode : ξ → V) {n : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode (membershipBex t φ) =
      internalSetMembershipBex
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode t)
        (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode freeCode φ) := by
  simp only [membershipBex, quoteSetFormula_exs, quoteSetFormula_and,
    quoteSetFormula_rel, Matrix.cons_val_zero, Matrix.cons_val_one,
    quoteSetTerm_bvar, Fin.val_zero, cast_zero_def,
    ← internalSetTermShift_quoteTerm, internalSetMembershipBex]
  rfl

theorem quoteSetSemisentence_membershipBall {n : ℕ}
    (t : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ (n + 1)) :
    SetSyntaxQuotation.quoteSetSemisentence (V := V) (membershipBall t φ) =
      internalSetMembershipBall
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode (Empty.elim : Empty → V) t)
        (SetSyntaxQuotation.quoteSetSemisentence φ) :=
  quoteFormula_membershipBall Empty.elim t φ

theorem quoteSetSemisentence_membershipBex {n : ℕ}
    (t : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ (n + 1)) :
    SetSyntaxQuotation.quoteSetSemisentence (V := V) (membershipBex t φ) =
      internalSetMembershipBex
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode (Empty.elim : Empty → V) t)
        (SetSyntaxQuotation.quoteSetSemisentence φ) :=
  quoteFormula_membershipBex Empty.elim t φ

/-- The fixed external bounded formula compiles to the native bounded
constructor at arbitrary native term assignments, not just quoted terms. -/
theorem internalSetSubst_quoteSetSemisentence_membershipBall {n : ℕ} {b : V}
    (t : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ (n + 1))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V)) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (SetSyntaxQuotation.quoteSetSemisentence (membershipBall t φ)) =
      internalSetMembershipBall
        (internalSetTermSubst b internalSetFreeIdentityMap
          (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode (Empty.elim : Empty → V) t))
        (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V)
          (SetSyntaxQuotation.quoteSetSemisentence φ)) := by
  rw [quoteSetSemisentence_membershipBall]
  exact internalSetSubst_membershipBall
    (IsInternalSetTerm.quoteTerm Empty.elim (fun x ↦ x.elim) t) hb _

theorem internalSetSubst_quoteSetSemisentence_membershipBex {n : ℕ} {b : V}
    (t : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ (n + 1))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V)) :
    internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (SetSyntaxQuotation.quoteSetSemisentence (membershipBex t φ)) =
      internalSetMembershipBex
        (internalSetTermSubst b internalSetFreeIdentityMap
          (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode (Empty.elim : Empty → V) t))
        (internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap (1 : V)
          (SetSyntaxQuotation.quoteSetSemisentence φ)) := by
  rw [quoteSetSemisentence_membershipBex]
  exact internalSetSubst_membershipBex
    (IsInternalSetTerm.quoteTerm Empty.elim (fun x ↦ x.elim) t) hb _

/-- Shift every old name guard pointwise with its term assignment.
Closed unary names are retained; native free labels in their instances
are shifted by the proof checker's actual context operation. -/
theorem internalSetShiftSequent_name_guards {n a b Γ : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ha : ∀ i ∈ n, IsInternalSetFormula (∅ : V) (1 : V) (a ‘ i))
    (hNames : ∀ i ∈ n, internalSetNeg (internalSetSyntacticSubst (b ‘ i) (a ‘ i)) ∈ Γ) :
    ∀ i ∈ n, internalSetNeg
      (internalSetSyntacticSubst ((internalSetFreeShiftTuple b) ‘ i) (a ‘ i)) ∈
        internalSetShiftSequent Γ := by
  intro i hi
  have ht : IsInternalSetTerm (ω : V) (0 : V) (b ‘ i) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  have hGuard := ((ha i hi).mono_free (empty_subset (ω : V))).syntacticSubst ht
  have hShift : internalSetSyntacticShift
      (internalSetNeg (internalSetSyntacticSubst (b ‘ i) (a ‘ i))) ∈
        internalSetShiftSequent Γ :=
    mem_internalSetShiftSequent.mpr ⟨_, hNames i hi, rfl⟩
  rw [internalSetSyntacticShift_neg hGuard,
    internalSetSyntacticShift_subst_of_closed (ha i hi) ht] at hShift
  simpa only [internalSetFreeShiftTuple_value hb hi] using hShift

/-- After adding the fresh head, old names occupy the native successor
positions. No term-valued constructor is applied to a raw HF code. -/
theorem internalSetShiftSequent_eigen_name_guards {n a b Γ : V}
    (hn : n ∈ (ω : V))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (ha : ∀ i ∈ n, IsInternalSetFormula (∅ : V) (1 : V) (a ‘ i))
    (hNames : ∀ i ∈ n, internalSetNeg (internalSetSyntacticSubst (b ‘ i) (a ‘ i)) ∈ Γ) :
    ∀ i ∈ n, internalSetNeg
      (internalSetSyntacticSubst ((internalSetEigenTuple n b) ‘ (succ i)) (a ‘ i)) ∈
        internalSetShiftSequent Γ := by
  intro i hi
  have hOld := internalSetShiftSequent_name_guards hb ha hNames i hi
  simpa only [internalSetEigenTuple_succ hn hb hi, internalSetFreeShiftTuple_value hb hi] using hOld
end
end FFL.FirstOrder.SetTheory
