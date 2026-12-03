module

public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.Substitution
public import Foundation.FirstOrder.SetTheory.Provability.Tait
public import Foundation.FirstOrder.SetTheory.Provability.TaitAxioms
public import Foundation.FirstOrder.SetTheory.Provability.TaitEquality
public import Foundation.FirstOrder.SetTheory.Provability.ZFProvability

/-!
# Internal Proofs for Named Set Code Expressions

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetNameUniqueness -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem succ_zero_eq_one : succ (0 : V) = (1 : V) := by
  simp [one_def, zero_def, succ]

/-- Proof-theoretic uniqueness of a native unary name. Every valid native
zero-context pair of terms has an actual signed equality derivation.
There is no quotation, standardness, or semantic truth premise. -/
def InternalSetNameUnique (T a : V) : Prop :=
  ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
    IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T
        (insert (internalSetNeg (internalSetSyntacticSubst s a))
          (insert (internalSetNeg (internalSetSyntacticSubst t a))
            ({internalSetRel (0 : V) s t} : V)))

instance InternalSetNameUnique.definable :
    ℒₛₑₜ-relation[V] InternalSetNameUnique := by
  unfold InternalSetNameUnique
  zdef

/-- Uniqueness proofs survive extending the native axiom set. -/
theorem InternalSetNameUnique.mono {T U a : V}
    (h : InternalSetNameUnique T a) (hTU : T ⊆ U) : InternalSetNameUnique U a := by
  intro s t hs ht
  exact (h s t hs ht).mono hTU

/-- The signed uniqueness sequent can retain any grammatical native
side context. Its name need not be a quotation of an external formula. -/
theorem InternalSetNameUnique.context {T a s t Γ : V}
    (h : InternalSetNameUnique T a)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t a))
          (insert (internalSetRel (0 : V) s t) Γ))) := by
  have hh := h s t hs ht
  have hS := hh.sequent.2 (internalSetNeg (internalSetSyntacticSubst s a)) (by simp)
  have hT := hh.sequent.2 (internalSetNeg (internalSetSyntacticSubst t a)) (by simp)
  have hE := hh.sequent.2 (internalSetRel (0 : V) s t) (by simp)
  exact hh.weaken (((hΓ.insert hE).insert hT).insert hS) (by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · simp
    rcases mem_insert.mp hp with rfl | hp
    · simp
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr
      (mem_insert.mpr (.inl (mem_singleton_iff.mp hp)))))))

/-- Two contextual instances of a unique name yield equality by two
actual native cuts. Formula grammar is obtained from the supplied
derivations, so no redundant syntactic assumption on the raw name is needed. -/
theorem InternalSetNameUnique.eq_of_instances {T a s t Γ : V}
    (h : InternalSetNameUnique T a)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hS : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hT : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRel (0 : V) s t) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hS.sequent.subset (by intro p hp; simp [hp])
  have hSform := hS.sequent.2 (internalSetSyntacticSubst s a) (by simp)
  have hTform := hT.sequent.2 (internalSetSyntacticSubst t a) (by simp)
  have hEform : IsInternalSetOpenFormula (internalSetRel (0 : V) s t) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hs, ht⟩
  let Δ : V := insert (internalSetNeg (internalSetSyntacticSubst t a))
    (insert (internalSetRel (0 : V) s t) Γ)
  have hΔ : IsInternalSetSequent Δ := (hΓ.insert hEform).insert hTform.neg
  have hS' : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Δ) :=
    hS.weaken (hΔ.insert hSform) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      · simp [Δ, hp])
  have hNegS : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s a)) Δ) := h.context hs ht hΓ
  have hNegT : InternalSetTaitProvable T Δ := hS'.cut hNegS hΔ hSform
  have hT' : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst t a) (insert (internalSetRel (0 : V) s t) Γ)) :=
    hT.weaken ((hΓ.insert hEform).insert hTform) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      · simp [hp])
  exact hT'.cut hNegT (hΓ.insert hEform) hTform

/-- Uniqueness is inherited by any name whose instances provably imply
instances of the unique name. Only actual signed proof transport is used. -/
theorem InternalSetNameUnique.of_refinement {T a b : V}
    (h : InternalSetNameUnique T b)
    (hRefine : ∀ t, IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T
        (insert (internalSetNeg (internalSetSyntacticSubst t a))
          ({internalSetSyntacticSubst t b} : V))) :
    InternalSetNameUnique T a := by
  intro s t hs ht
  have hS := hRefine s hs
  have hT := hRefine t ht
  have hns := hS.sequent.2 (internalSetNeg (internalSetSyntacticSubst s a)) (by simp)
  have hnt := hT.sequent.2 (internalSetNeg (internalSetSyntacticSubst t a)) (by simp)
  have hbs := hS.sequent.2 (internalSetSyntacticSubst s b) (by simp)
  have hbt := hT.sequent.2 (internalSetSyntacticSubst t b) (by simp)
  have he : IsInternalSetOpenFormula (internalSetRel (0 : V) s t) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hs, ht⟩
  let Γ : V := insert (internalSetNeg (internalSetSyntacticSubst s a))
    (insert (internalSetNeg (internalSetSyntacticSubst t a))
      ({internalSetRel (0 : V) s t} : V))
  have hΓ : IsInternalSetSequent Γ :=
    ((isInternalSetSequent_singleton_iff.mpr he).insert hnt).insert hns
  let Δ : V := insert (internalSetNeg (internalSetSyntacticSubst t b)) Γ
  have hΔ := hΓ.insert hbt.neg
  have hS' : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s b) Δ) :=
    hS.weaken (hΔ.insert hbs) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp [Δ, Γ]
      · simp [mem_singleton_iff.mp hp])
  have hNegS : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s b)) Δ) := by
    exact (h s t hs ht).weaken ((hΔ.insert hbs.neg)) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp
      rcases mem_insert.mp hp with rfl | hp
      · simp [Δ]
      · simp [Δ, Γ, mem_singleton_iff.mp hp])
  have hNegT : InternalSetTaitProvable T Δ := hS'.cut hNegS hΔ hbs
  have hT' : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) :=
    hT.weaken (hΓ.insert hbt) (by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp [Γ]
      · simp [mem_singleton_iff.mp hp])
  exact hT'.cut hNegT hΓ hbt

/-- Two instances of a unique name can be substituted into any native
unary formula with an actual signed congruence derivation in the same
context. The transported formula can be internally nonstandard. -/
theorem InternalSetNameUnique.subst_congr_context {T a p s t Γ : V}
    (h : InternalSetNameUnique T a)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hS : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hT : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s p))
        (insert (internalSetSyntacticSubst t p) Γ)) := by
  have hEq := h.eq_of_instances hs ht hS hT
  have hΓ : IsInternalSetSequent Γ := hEq.sequent.subset (by intro q hq; simp [hq])
  have hCongr := internalSetTaitProvable_eq_substitution_imp hRefl hSymm hRel hp hs ht
  have hCongr' := hCongr.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hCongr.sequent))
    (fun _ hq ↦ mem_insert.mpr (.inl (mem_singleton_iff.mp hq)))
  exact (hCongr'.modusPonens_context hEq).imp_expand_context (hp.syntacticSubst hs)

/-- Positive instance transport is a second contextual modus ponens,
not a semantic replacement of equal values. -/
theorem InternalSetNameUnique.subst_apply_context {T a p s t Γ : V}
    (h : InternalSetNameUnique T a)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hS : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hT : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ))
    (hP : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s p) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hP.sequent.subset (by intro q hq; simp [hq])
  have hsForm := hp.syntacticSubst hs
  have htForm := hp.syntacticSubst ht
  have hSigned := h.subst_congr_context hp hs ht hS hT hRefl hSymm hRel
  have hP' := hP.weaken ((hΓ.insert htForm).insert hsForm) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [hq])
  exact hP'.cut hSigned (hΓ.insert htForm) hsForm
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitUnaryGraphCall -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The normalized literal unary graph wrapper. The argument term is not
free-name-shifted until the quantifier is opened; the trailing verum from
the original finite conjunction is retained. -/
noncomputable def internalSetUnaryGraphCall (t p : V) : V :=
  internalSetAll (internalSetImp
    (internalSetAnd (internalSetRel (0 : V) (internalSetBvar (0 : V)) t) internalSetVerum) p)

instance internalSetUnaryGraphCall.definable :
    ℒₛₑₜ-function₂[V] internalSetUnaryGraphCall := by
  unfold internalSetUnaryGraphCall
  zdef

private theorem insert_comm_native (p q Γ : V) :
    insert p (insert q Γ) = insert q (insert p Γ) := by
  ext x
  simp [or_left_comm]

private theorem unary_graph_guard_formula {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    IsInternalSetFormula (ω : V) (1 : V)
      (internalSetAnd (internalSetRel (0 : V) (internalSetBvar (0 : V)) t) internalSetVerum) := by
  obtain ⟨i, hi, rfl⟩ := ht.exists_fvar_of_zero
  exact isInternalSetFormula_and_iff.mpr
    ⟨isInternalSetFormula_rel_iff.mpr ⟨ofNat_mem_ω 1, by simp,
      isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω 1, by simp⟩,
      isInternalSetTerm_fvar_iff.mpr ⟨ofNat_mem_ω 1, hi⟩⟩,
      isInternalSetFormula_verum_iff.mpr (ofNat_mem_ω 1)⟩

private theorem unary_graph_body_formula {p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    IsInternalSetFormula (ω : V) (1 : V)
      (internalSetImp
        (internalSetAnd (internalSetRel (0 : V) (internalSetBvar (0 : V)) t) internalSetVerum) p) :=
  (unary_graph_guard_formula ht).imp (hp.mono_free (empty_subset _))

/-- Grammar preservation for the normalized graph wrapper with an
arbitrary native closed unary body. -/
theorem IsInternalSetFormula.unaryGraphCall {p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    IsInternalSetOpenFormula (internalSetUnaryGraphCall t p) := by
  apply isInternalSetFormula_all_iff.mpr
  refine ⟨zero_mem_ω, ?_⟩
  simpa only [succ_zero_eq_one] using unary_graph_body_formula hp ht

/-- Eliminate the literal graph wrapper by native universal
instantiation, equality reflexivity, conjunction introduction and cut. -/
theorem InternalSetTaitProvable.unaryGraphCall_elim {T Γ p t : V}
    (h : InternalSetTaitProvable T (insert (internalSetUnaryGraphCall t p) Γ))
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hInst := h.all_elim_context (unary_graph_body_formula hp ht) ht
  rw [internalSetSyntacticSubst_unaryGraphBody t ht] at hInst
  have hEq := internalSetTaitProvable_eq_refl hRefl ht
  have hEqΓ := hEq.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp hEq.sequent)) (by simp)
  have hTop : InternalSetTaitProvable T (insert (internalSetVerum : V) Γ) :=
    internalSetTaitProvable_verum
      (hΓ.insert (isInternalSetFormula_verum_iff.mpr zero_mem_ω)) (by simp)
  exact hInst.modusPonens_context (hEqΓ.and_intro_context hTop)

/-- Introduce the graph wrapper in the checker's shifted eigenvariable
context. The arbitrary native body is handled by equality substitution,
not by quotation of an external formula. -/
theorem InternalSetTaitProvable.unaryGraphCall_intro {T Γ p t : V}
    (h : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ))
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetUnaryGraphCall t p) Γ) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hpω : IsInternalSetFormula (ω : V) (1 : V) p := hp.mono_free (empty_subset _)
  have hz : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have hSource := h.shift
  rw [internalSetShiftSequent_insert, internalSetSyntacticShift_subst_of_closed hp ht] at hSource
  let G : V := internalSetAnd
    (internalSetRel (0 : V) (internalSetFvar (0 : V)) (internalSetTermFreeShift t)) internalSetVerum
  have hG : IsInternalSetOpenFormula G :=
    isInternalSetFormula_and_iff.mpr
      ⟨isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hz, ht.termFreeShift⟩,
        isInternalSetFormula_verum_iff.mpr zero_mem_ω⟩
  let Δ : V := insert (internalSetNeg G) (internalSetShiftSequent Γ)
  have hΔ : IsInternalSetSequent Δ := hΓ.shift.insert hG.neg
  have hGuard : InternalSetTaitProvable T (insert G Δ) :=
    internalSetTaitProvable_closed (p := G) (hΔ.insert hG) (by simp) (by simp [Δ])
  have hEq : InternalSetTaitProvable T
      (insert (internalSetRel (0 : V) (internalSetTermFreeShift t) (internalSetFvar (0 : V))) Δ) :=
    hGuard.and_elim_left_context.eq_symm_context hSymm
  have hSourceΔ : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetTermFreeShift t) p) Δ) :=
    hSource.weaken
      (hΔ.insert (hpω.syntacticSubst ht.termFreeShift)) (by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · simp
        · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))
  have hScalar := internalSetTaitProvable_eq_substitution_imp
    hRefl hSymm hRel hpω ht.termFreeShift hz
  have hScalarΔ := hScalar.weaken
    (hΔ.insert (isInternalSetSequent_singleton_iff.mp hScalar.sequent))
    (fun _ hq ↦ mem_insert.mpr (.inl (mem_singleton_iff.mp hq)))
  have hTarget := (hScalarΔ.modusPonens_context hEq).modusPonens_context hSourceΔ
  have hTarget' : InternalSetTaitProvable T
      (insert (internalSetNeg G)
        (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) p)
          (internalSetShiftSequent Γ))) := by
    simpa only [Δ, insert_comm_native] using hTarget
  have hImp := hTarget'.imp_intro_context hG
  have hCase : InternalSetTaitProvable T
      (insert (internalSetSyntacticFree
        (internalSetImp
          (internalSetAnd (internalSetRel (0 : V) (internalSetBvar (0 : V)) t) internalSetVerum) p))
        (internalSetShiftSequent Γ)) := by
    rw [internalSetSyntacticFree_unaryGraphBody ht, internalSetSyntacticFree_eq_subst_of_closed hp]
    exact hImp
  exact hCase.all_intro_context (unary_graph_body_formula hp ht) hΓ

/-- A native signed sequent witnessing elimination of the normalized
wrapper, retaining any typed native side context. -/
theorem internalSetTaitProvable_unaryGraphCall_elim {T Γ p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetUnaryGraphCall t p))
        (insert (internalSetSyntacticSubst t p) Γ)) := by
  have hC := hp.unaryGraphCall ht
  have hId : InternalSetTaitProvable T
      (insert (internalSetUnaryGraphCall t p) (insert (internalSetNeg
        (internalSetUnaryGraphCall t p)) Γ)) :=
    internalSetTaitProvable_closed (p := internalSetUnaryGraphCall t p)
      ((hΓ.insert hC.neg).insert hC) (by simp) (by simp)
  simpa only [insert_comm_native] using hId.unaryGraphCall_elim hp ht hRefl

/-- A native signed sequent witnessing introduction of the normalized
wrapper. No standardness of the body, term names or proof length is used. -/
theorem internalSetTaitProvable_unaryGraphCall_intro {T Γ p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst t p))
        (insert (internalSetUnaryGraphCall t p) Γ)) := by
  have hD := (hp.mono_free (empty_subset (ω : V))).syntacticSubst ht
  have hId : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst t p) (insert (internalSetNeg
        (internalSetSyntacticSubst t p)) Γ)) :=
    internalSetTaitProvable_closed (p := internalSetSyntacticSubst t p)
      ((hΓ.insert hD.neg).insert hD) (by simp) (by simp)
  simpa only [insert_comm_native] using hId.unaryGraphCall_intro hp ht hRefl hSymm hRel
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNameRelations -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Actual signed positive atomic diagrams between two native unary names.
All native term labels are quantified, not just externally quoted labels. -/
def InternalSetNameRel (T r a b : V) : Prop :=
  ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
    IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b))
          ({internalSetRel r s t} : V)))

/-- The corresponding negative atom is native NRel, not a host negation
of the assertion that a positive proof exists. -/
def InternalSetNameNRel (T r a b : V) : Prop :=
  ∀ s t, IsInternalSetTerm (ω : V) (0 : V) s →
    IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b))
          ({internalSetNRel r s t} : V)))

instance InternalSetNameRel.definable : ℒₛₑₜ-relation₄[V] InternalSetNameRel := by
  unfold InternalSetNameRel
  zdef

instance InternalSetNameNRel.definable : ℒₛₑₜ-relation₄[V] InternalSetNameNRel := by
  unfold InternalSetNameNRel
  zdef

/-- Add a common grammatical context to a two-guard signed derivation. -/
theorem InternalSetTaitProvable.signed_binary_context {T A B P Γ : V}
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg A) (insert (internalSetNeg B) ({P} : V))))
    (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg A) (insert (internalSetNeg B) (insert P Γ))) := by
  have hA := h.sequent.2 (internalSetNeg A) (by simp)
  have hB := h.sequent.2 (internalSetNeg B) (by simp)
  have hP := h.sequent.2 P (by simp)
  apply h.weaken (((hΓ.insert hP).insert hB).insert hA)
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · simp
  rcases mem_insert.mp hq with rfl | hq
  · simp
  · simp [mem_singleton_iff.mp hq]

/-- Two actual positive guard proofs discharge a signed binary diagram
by two native cuts. No backwards grammar inference on raw guards is used. -/
theorem InternalSetTaitProvable.signed_binary_of_instances {T A B P Γ : V}
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg A) (insert (internalSetNeg B) ({P} : V))))
    (hA : InternalSetTaitProvable T (insert A Γ))
    (hB : InternalSetTaitProvable T (insert B Γ)) :
    InternalSetTaitProvable T (insert P Γ) := by
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hAf := hA.sequent.2 A (by simp)
  have hBf := hB.sequent.2 B (by simp)
  have hPf := h.sequent.2 P (by simp)
  let Δ : V := insert (internalSetNeg B) (insert P Γ)
  have hΔ : IsInternalSetSequent Δ := (hΓ.insert hPf).insert hBf.neg
  have hA' := hA.weaken (hΔ.insert hAf) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [Δ, hq])
  have hNotB : InternalSetTaitProvable T Δ :=
    hA'.cut (h.signed_binary_context hΓ) hΔ hAf
  have hB' := hB.weaken ((hΓ.insert hPf).insert hBf) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [hq])
  exact hB'.cut hNotB (hΓ.insert hPf) hBf

theorem InternalSetNameRel.mono {T U r a b : V}
    (h : InternalSetNameRel T r a b) (hTU : T ⊆ U) : InternalSetNameRel U r a b := by
  intro s t hs ht
  exact (h s t hs ht).mono hTU

theorem InternalSetNameNRel.mono {T U r a b : V}
    (h : InternalSetNameNRel T r a b) (hTU : T ⊆ U) : InternalSetNameNRel U r a b := by
  intro s t hs ht
  exact (h s t hs ht).mono hTU

theorem InternalSetNameRel.context {T r a b s t Γ : V}
    (h : InternalSetNameRel T r a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b)) (insert
          (internalSetRel r s t) Γ))) :=
  (h s t hs ht).signed_binary_context hΓ

theorem InternalSetNameNRel.context {T r a b s t Γ : V}
    (h : InternalSetNameNRel T r a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst s a))
        (insert (internalSetNeg (internalSetSyntacticSubst t b)) (insert
          (internalSetNRel r s t) Γ))) :=
  (h s t hs ht).signed_binary_context hΓ

theorem InternalSetNameRel.of_instances {T r a b s t Γ : V}
    (h : InternalSetNameRel T r a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hB : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRel r s t) Γ) :=
  (h s t hs ht).signed_binary_of_instances hA hB

theorem InternalSetNameNRel.of_instances {T r a b s t Γ : V}
    (h : InternalSetNameNRel T r a b)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ))
    (hB : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ)) :
    InternalSetTaitProvable T (insert (internalSetNRel r s t) Γ) :=
  (h s t hs ht).signed_binary_of_instances hA hB

private theorem signed_binary_of_context_rule {T a b : V} (P : V → V → V)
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

/-- Build a signed positive diagram from an actual contextual proof rule.
The grammar hypotheses are essential: malformed name-instance premises
could otherwise make the contextual rule vacuous. -/
theorem InternalSetNameRel.of_context_rule {T r a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) (hr : r ∈ (2 : V))
    (hRule : ∀ s t Γ, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) →
      InternalSetTaitProvable T (insert (internalSetRel r s t) Γ)) :
    InternalSetNameRel T r a b :=
  signed_binary_of_context_rule (fun s t ↦ internalSetRel r s t) ha hb
    (fun _ _ hs ht ↦ isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, hr, hs, ht⟩) hRule

theorem InternalSetNameNRel.of_context_rule {T r a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b) (hr : r ∈ (2 : V))
    (hRule : ∀ s t Γ, IsInternalSetTerm (ω : V) (0 : V) s →
      IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst s a) Γ) →
      InternalSetTaitProvable T (insert (internalSetSyntacticSubst t b) Γ) →
      InternalSetTaitProvable T (insert (internalSetNRel r s t) Γ)) :
    InternalSetNameNRel T r a b :=
  signed_binary_of_context_rule (fun s t ↦ internalSetNRel r s t) ha hb
    (fun _ _ hs ht ↦ isInternalSetFormula_nrel_iff.mpr ⟨zero_mem_ω, hr, hs, ht⟩) hRule

/-- Existing name uniqueness is exactly its positive equality diagram. -/
theorem InternalSetNameRel.of_unique {T a : V} (h : InternalSetNameUnique T a) :
    InternalSetNameRel T (0 : V) a a := h

/-- Equality diagrams reverse using the actual native symmetry axiom. -/
theorem InternalSetNameRel.eq_symm {T a b : V}
    (h : InternalSetNameRel T (0 : V) a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T) :
    InternalSetNameRel T (0 : V) b a := by
  apply InternalSetNameRel.of_context_rule hb ha (by simp)
  intro s t Γ hs ht hB hA
  exact (h.of_instances ht hs hA hB).eq_symm_context hSymm

/-- Negative equality diagrams reverse by identity, symmetry and cut;
this is not a host-level contraposition of provability. -/
theorem InternalSetNameNRel.eq_symm {T a b : V}
    (h : InternalSetNameNRel T (0 : V) a b)
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T) :
    InternalSetNameNRel T (0 : V) b a := by
  apply InternalSetNameNRel.of_context_rule hb ha (by simp)
  intro s t Γ hs ht hB hA
  have hΓ : IsInternalSetSequent Γ := hB.sequent.subset (by intro q hq; simp [hq])
  have hEq : IsInternalSetOpenFormula (internalSetRel (0 : V) s t) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, hs, ht⟩
  have hEqRev : IsInternalSetOpenFormula (internalSetRel (0 : V) t s) :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, ht, hs⟩
  let Δ : V := insert (internalSetNRel (0 : V) s t) Γ
  have hΔ : IsInternalSetSequent Δ := hΓ.insert
    (isInternalSetFormula_nrel_iff.mpr ⟨zero_mem_ω, by simp, hs, ht⟩)
  have hPos : InternalSetTaitProvable T (insert (internalSetRel (0 : V) s t) Δ) :=
    internalSetTaitProvable_closed (p := internalSetRel (0 : V) s t)
      (hΔ.insert hEq) (by simp) (by simp [Δ, internalSetNeg_rel])
  have hPosRev := hPos.eq_symm_context hSymm
  have hNeg := h.of_instances ht hs hA hB
  have hNeg' : InternalSetTaitProvable T (insert (internalSetNeg (internalSetRel (0 :
    V) t s)) Δ) := by
    rw [internalSetNeg_rel]
    have hNegF : IsInternalSetOpenFormula (internalSetNRel (0 : V) t s) := by
      have hN := hEqRev.neg
      rw [internalSetNeg_rel] at hN
      exact hN
    exact hNeg.weaken (hΔ.insert hNegF) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · simp [Δ, hq])
  exact hPosRev.cut hNeg' hΔ hEqRev
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNameUniquenessSeeds -/

namespace FFL.FirstOrder.SetTheory
section
/-- A fixed direct empty-set uniqueness theorem. Direct bounded variables
avoid introducing additional graph-call wrappers in this seed. -/
def setEmptyNameUniquenessSentence : Sentence ℒₛₑₜ :=
  “∀ x y, (∀ w, w ∉ x) → (∀ w, w ∉ y) → x = y”

/-- The fixed insertion functionality theorem retains the actual formula
calls. It will be used with native child-name uniqueness, not as a
semantic shortcut for arbitrary native names. -/
def setInsertFunctionalitySentence : Sentence ℒₛₑₜ :=
  f“∀ x y z w, !isInsert z x y → !isInsert w x y → z = w”

theorem zf_provable_emptyNameUniquenessSentence :
    𝗭𝗙 ⊢ setEmptyNameUniquenessSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  have hEval : M↓[ℒₛₑₜ] ⊧ setEmptyNameUniquenessSentence ↔
      ∀ x y : M, (∀ w : M, w ∉ x) → (∀ w : M, w ∉ y) → x = y := by
    simp [setEmptyNameUniquenessSentence, models_iff]
  refine hEval.mpr fun x y hx hy ↦ mem_ext_iff.mpr fun w ↦ by simp [hx w, hy w]

theorem zf_provable_insertFunctionalitySentence :
    𝗭𝗙 ⊢ setInsertFunctionalitySentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simp [setInsertFunctionalitySentence, models_iff]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An actual native proof of the single fixed empty-uniqueness seed. -/
theorem internalSetZFProvable_emptyNameUniquenessSentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setEmptyNameUniquenessSentence) :=
  internalSetZFProvable_of_provable zf_provable_emptyNameUniquenessSentence

/-- An actual native proof of the single fixed insertion-functionality seed. -/
theorem internalSetZFProvable_insertFunctionalitySentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setInsertFunctionalitySentence) :=
  internalSetZFProvable_of_provable zf_provable_insertFunctionalitySentence

private theorem empty_unique_instance {s t : V}
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetZFProvable (internalSetImp (internalSetSyntacticSubst s internalSetEmptyName)
      (internalSetImp (internalSetSyntacticSubst t internalSetEmptyName)
        (internalSetRel (0 : V) s t))) := by
  obtain ⟨i, hi, rfl⟩ := hs.exists_fvar_of_zero
  obtain ⟨j, hj, rfl⟩ := ht.exists_fvar_of_zero
  let c : Fin 2 → V := ![i, j]
  have hc : ∀ x, c x ∈ (ω : V) := by simp [c, Fin.forall_fin_succ, hi, hj]
  let φ : Semiformula ℒₛₑₜ (Fin 2) 2 :=
    “y x. (∀ w, w ∉ x) → (∀ w, w ∉ y) → x = y”
  let ψ : Semiformula ℒₛₑₜ (Fin 2) 1 := “x. ∀ w, w ∉ x”
  have hSeed : InternalSetTaitProvable (internalSetZFAxioms : V)
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀¹* φ))) :=
    internalSetZFProvable_emptyNameUniquenessSentence
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0), &0]) hSeed
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c (φ ⇜ ![(&1 : Semiterm ℒₛₑₜ (Fin 2) 0), &0]) =
      internalSetImp
        (internalSetSyntacticSubst (internalSetFvar i) (internalSetEmptyName : V))
        (internalSetImp
          (internalSetSyntacticSubst (internalSetFvar j) (internalSetEmptyName : V))
          (internalSetRel (0 : V) (internalSetFvar i) (internalSetFvar j))) := by
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
        ((ψ/[(&0 : Semiterm ℒₛₑₜ (Fin 2) 0)]) 🡒
          ((ψ/[(&1 : Semiterm ℒₛₑₜ (Fin 2) 0)]) 🡒
            (“&0 = &1” : Semiformula ℒₛₑₜ (Fin 2) 0))) = _
    rw [← internalSetImp_quoteFormula, ← internalSetImp_quoteFormula,
      ← internalSetSyntacticSubst_quoteFormulaWithCode c hc
        (&0 : Semiterm ℒₛₑₜ (Fin 2) 0) ψ,
      ← internalSetSyntacticSubst_quoteFormulaWithCode c hc
        (&1 : Semiterm ℒₛₑₜ (Fin 2) 0) ψ]
    rfl
  exact hCode ▸ hInst

/-- Native empty-name uniqueness for arbitrary native term labels,
including labels not represented by an external natural number. -/
theorem internalSetZFNameUnique_emptyName :
    InternalSetNameUnique (internalSetZFAxioms : V) (internalSetEmptyName : V) := by
  intro s t hs ht
  have ha := internalSetEmptyName_formula.mono_free (empty_subset (ω : V))
  have hS := ha.syntacticSubst hs
  have hT := ha.syntacticSubst ht
  have hInst := empty_unique_instance hs ht
  have hInst' : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetImp (internalSetSyntacticSubst s internalSetEmptyName)
        (internalSetImp (internalSetSyntacticSubst t internalSetEmptyName)
          (internalSetRel (0 : V) s t))) ∅) := by
    simpa only [InternalSetZFProvable, insert_empty_eq] using hInst
  have hFirst := hInst'.imp_expand_context hS
  have hSwap : insert (internalSetNeg (internalSetSyntacticSubst s internalSetEmptyName))
      (insert (internalSetImp (internalSetSyntacticSubst t internalSetEmptyName)
        (internalSetRel (0 : V) s t)) (∅ : V)) =
      insert (internalSetImp (internalSetSyntacticSubst t internalSetEmptyName)
        (internalSetRel (0 : V) s t))
        ({internalSetNeg (internalSetSyntacticSubst s internalSetEmptyName)} : V) := by
    ext q
    simp [or_comm]
  rw [hSwap] at hFirst
  have hSecond := hFirst.imp_expand_context hT
  have hPerm : insert (internalSetNeg (internalSetSyntacticSubst t internalSetEmptyName))
      (insert (internalSetRel (0 : V) s t)
        ({internalSetNeg (internalSetSyntacticSubst s internalSetEmptyName)} : V)) =
      insert (internalSetNeg (internalSetSyntacticSubst s internalSetEmptyName))
        (insert (internalSetNeg (internalSetSyntacticSubst t internalSetEmptyName))
          ({internalSetRel (0 : V) s t} : V)) := by
    ext q
    simp [or_comm, or_left_comm, or_assoc]
  exact hPerm ▸ hSecond

/-- Native theory extensions inherit the same empty-name uniqueness
derivations; no ambient choice assumption is needed. -/
theorem internalSetNameUnique_emptyName_of_zf_subset {T : V}
    (hT : (internalSetZFAxioms : V) ⊆ T) :
    InternalSetNameUnique T (internalSetEmptyName : V) :=
  internalSetZFNameUnique_emptyName.mono hT
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitClosedGraphCall -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem graphArgument_term {m : ℕ} (σ : Fin 1 → Fin m) {b : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V)) :
    IsInternalSetTerm (ω : V) (0 : V) (b ‘ ((σ 0).val : V)) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function hb _
    (value_mem_range hb ((mem_natCast_iff_exists_fin m _).mpr ⟨σ 0, rfl⟩)))

/-- Eliminate the literal graph-call wrapper after a valid native tuple
substitution, retaining any side context. The native body is not quoted. -/
theorem InternalSetTaitProvable.closedGraphCall_elim {T Γ p b : V} {m : ℕ}
    (σ : Fin 1 → Fin m)
    (h : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall σ p)) Γ))
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p) Γ) := by
  rw [internalSetSubst_closedGraphCall_unary σ hp hb] at h
  exact h.unaryGraphCall_elim hp (graphArgument_term σ hb) hRefl

/-- Introduce the exact graph-call AST by actual native equality and
quantifier proof rules, including the guard's trailing verum. -/
theorem InternalSetTaitProvable.closedGraphCall_intro {T Γ p b : V} {m : ℕ}
    (σ : Fin 1 → Fin m)
    (h : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p) Γ))
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall σ p)) Γ) := by
  rw [internalSetSubst_closedGraphCall_unary σ hp hb]
  exact h.unaryGraphCall_intro hp (graphArgument_term σ hb) hRefl hSymm hRel

/-- Mutual derivability is not literal equality of the graph-call and
direct substitution codes. No grammatical assumption on Γ is needed:
each direction obtains it from its supplied actual native proof. -/
theorem internalSetTaitProvable_closedGraphCall_iff {T Γ p b : V} {m : ℕ}
    (σ : Fin 1 → Fin m)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall σ p)) Γ) ↔
    InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p) Γ) :=
  ⟨fun h ↦ h.closedGraphCall_elim σ hp hb hRefl,
    fun h ↦ h.closedGraphCall_intro σ hp hb hRefl hSymm hRel⟩

/-- The signed elimination sequent is itself natively derivable, not
merely an implication between external proof-existence statements. -/
theorem internalSetTaitProvable_closedGraphCall_elim {T Γ p b : V} {m : ℕ}
    (σ : Fin 1 → Fin m)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall σ p)))
        (insert (internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p) Γ)) := by
  rw [internalSetSubst_closedGraphCall_unary σ hp hb]
  exact internalSetTaitProvable_unaryGraphCall_elim hp (graphArgument_term σ hb) hΓ hRefl

/-- The reverse signed sequent supports transport inside larger native
proof constructions with arbitrary internally finite side contexts. -/
theorem internalSetTaitProvable_closedGraphCall_intro {T Γ p b : V} {m : ℕ}
    (σ : Fin 1 → Fin m)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (hΓ : IsInternalSetSequent Γ)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p))
        (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
          (internalSetClosedGraphCall σ p)) Γ)) := by
  rw [internalSetSubst_closedGraphCall_unary σ hp hb]
  exact internalSetTaitProvable_unaryGraphCall_intro hp
    (graphArgument_term σ hb) hΓ hRefl hSymm hRel

/-- Direct closed bound-renaming is another exact syntax presentation of
the same argument substitution, after applying the target tuple. -/
theorem internalSetTaitProvable_closedGraphCall_closedBoundRename_iff
    {T Γ p b : V} {m : ℕ} (σ : Fin 1 → Fin m)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall σ p)) Γ) ↔
    InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedBoundRename σ p)) Γ) := by
  rw [internalSetSubst_closedBoundRename_unary σ hp hb]
  exact internalSetTaitProvable_closedGraphCall_iff σ hp hb hRefl hSymm hRel

/-- Concrete ZF proves the implication from the literal substituted
graph-call code to direct scalar substitution for every native body. -/
theorem internalSetZFProvable_closedGraphCall_elim {p b : V} {m : ℕ}
    (σ : Fin 1 → Fin m)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V)) :
    InternalSetZFProvable (internalSetImp
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall σ p))
      (internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p)) := by
  have hC := ((hp.closedGraphCall σ).mono_free (empty_subset (ω : V))).subst
    zero_mem_ω hb internalSetFreeIdentityMap_mem_function
  have h := internalSetTaitProvable_closedGraphCall_elim
    (Γ := (∅ : V)) σ hp hb isInternalSetSequent_empty
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
  simpa only [InternalSetZFProvable, insert_empty_eq] using h.imp_intro_context hC

/-- Concrete ZF proves the reverse implication, without quoting the
arbitrary native body or assuming its internal syntax length standard. -/
theorem internalSetZFProvable_closedGraphCall_intro {p b : V} {m : ℕ}
    (σ : Fin 1 → Fin m)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V)) :
    InternalSetZFProvable (internalSetImp
      (internalSetSyntacticSubst (b ‘ ((σ 0).val : V)) p)
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall σ p))) := by
  have hD := (hp.mono_free (empty_subset (ω : V))).syntacticSubst (graphArgument_term σ hb)
  have h := internalSetTaitProvable_closedGraphCall_intro
    (Γ := (∅ : V)) σ hp hb isInternalSetSequent_empty
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))
  simpa only [InternalSetZFProvable, insert_empty_eq] using h.imp_intro_context hD
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNamedConsequences -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A native formula follows from a native family of unary names. All
term assignments, contexts, and parameter indices are native sets; there
is no external enumeration of the possibly nonstandard parameter set.
The negative name instances are already members of the supplied context.
This is a relation of actual derivability, not a truth predicate. -/
def InternalSetNamedConsequences (T n a p : V) : Prop :=
  ∀ b Γ, b ∈ internalSetTerms (ω : V) (0 : V) ^ n →
    IsInternalSetSequent Γ →
    (∀ i ∈ n, internalSetNeg (internalSetSyntacticSubst (b ‘ i) (a ‘ i)) ∈ Γ) →
      InternalSetTaitProvable T
        (insert (internalSetSubst (ω : V) (0 : V) b internalSetFreeIdentityMap p) Γ)

instance InternalSetNamedConsequences.definable :
    ℒₛₑₜ-relation₄[V] InternalSetNamedConsequences := by
  unfold InternalSetNamedConsequences
  zdef

theorem InternalSetNamedConsequences.mono {T U n a p : V}
    (h : InternalSetNamedConsequences T n a p) (hTU : T ⊆ U) :
    InternalSetNamedConsequences U n a p := by
  intro b Γ hb hΓ hNames
  exact (h b Γ hb hΓ hNames).mono hTU

/-- Truth is derived by the native verum rule, independently of the
number or grammaticality of the unused name guards. -/
theorem InternalSetNamedConsequences.verum (T n a : V) :
    InternalSetNamedConsequences T n a internalSetVerum := by
  intro b Γ _hb hΓ _hNames
  rw [internalSetSubst, internalSetSubstAt_verum zero_mem_ω]
  exact internalSetTaitProvable_verum
    (hΓ.insert (isInternalSetFormula_verum_iff.mpr zero_mem_ω)) (by simp)

/-- Conjunction retains the same arbitrary native parameter assignment
and side context in its two actual premise derivations. -/
theorem InternalSetNamedConsequences.and {T n a p q : V}
    (hp : InternalSetNamedConsequences T n a p)
    (hq : InternalSetNamedConsequences T n a q) :
    InternalSetNamedConsequences T n a (internalSetAnd p q) := by
  intro b Γ hb hΓ hNames
  rw [internalSetSubst, internalSetSubstAt_and zero_mem_ω]
  exact (hp b Γ hb hΓ hNames).and_intro_context (hq b Γ hb hΓ hNames)

theorem InternalSetNamedConsequences.or_left {T n a p q : V}
    (hp : InternalSetNamedConsequences T n a p)
    (hq : IsInternalSetFormula (∅ : V) n q) :
    InternalSetNamedConsequences T n a (internalSetOr p q) := by
  intro b Γ hb hΓ hNames
  rw [internalSetSubst, internalSetSubstAt_or zero_mem_ω]
  exact (hp b Γ hb hΓ hNames).or_intro_left_context
    ((hq.mono_free (empty_subset (ω : V))).subst zero_mem_ω hb
      internalSetFreeIdentityMap_mem_function)

theorem InternalSetNamedConsequences.or_right {T n a p q : V}
    (hq : InternalSetNamedConsequences T n a q)
    (hp : IsInternalSetFormula (∅ : V) n p) :
    InternalSetNamedConsequences T n a (internalSetOr p q) := by
  intro b Γ hb hΓ hNames
  rw [internalSetSubst, internalSetSubstAt_or zero_mem_ω]
  exact (hq b Γ hb hΓ hNames).or_intro_right_context
    ((hp.mono_free (empty_subset (ω : V))).subst zero_mem_ω hb
      internalSetFreeIdentityMap_mem_function)

/-- Import a genuine signed positive atomic diagram. Its two guards
are absorbed into the context by weakening, not by backwards inference
of grammar or by a semantic claim about the names. -/
theorem InternalSetNamedConsequences.rel {T n a r i j : V}
    (hi : i ∈ n) (hj : j ∈ n)
    (h : InternalSetNameRel T r (a ‘ i) (a ‘ j)) :
    InternalSetNamedConsequences T n a
      (internalSetRel r (internalSetBvar i) (internalSetBvar j)) := by
  intro b Γ hb hΓ hNames
  have hsi := mem_internalSetTerms.mp
    (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  have hsj := mem_internalSetTerms.mp
    (range_subset_of_mem_function hb _ (value_mem_range hb hj))
  have hAtom := h (b ‘ i) (b ‘ j) hsi hsj
  rw [internalSetSubst, internalSetSubstAt_rel zero_mem_ω,
    internalSetSubstBoundAt_zero, internalSetTermSubst_bvar, internalSetTermSubst_bvar]
  apply hAtom.weaken (hΓ.insert (hAtom.sequent.2 _ (by simp)))
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact mem_insert.mpr (Or.inr (hNames i hi))
  rcases mem_insert.mp hz with rfl | hz
  · exact mem_insert.mpr (Or.inr (hNames j hj))
  · exact mem_insert.mpr (Or.inl (mem_singleton_iff.mp hz))

/-- Negative diagrams produce the literal native negative atom, not a
host negation of provability. Native bound indices may be nonstandard. -/
theorem InternalSetNamedConsequences.nrel {T n a r i j : V}
    (hi : i ∈ n) (hj : j ∈ n)
    (h : InternalSetNameNRel T r (a ‘ i) (a ‘ j)) :
    InternalSetNamedConsequences T n a
      (internalSetNRel r (internalSetBvar i) (internalSetBvar j)) := by
  intro b Γ hb hΓ hNames
  have hsi := mem_internalSetTerms.mp
    (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  have hsj := mem_internalSetTerms.mp
    (range_subset_of_mem_function hb _ (value_mem_range hb hj))
  have hAtom := h (b ‘ i) (b ‘ j) hsi hsj
  rw [internalSetSubst, internalSetSubstAt_nrel zero_mem_ω,
    internalSetSubstBoundAt_zero, internalSetTermSubst_bvar, internalSetTermSubst_bvar]
  apply hAtom.weaken (hΓ.insert (hAtom.sequent.2 _ (by simp)))
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact mem_insert.mpr (Or.inr (hNames i hi))
  rcases mem_insert.mp hz with rfl | hz
  · exact mem_insert.mpr (Or.inr (hNames j hj))
  · exact mem_insert.mpr (Or.inl (mem_singleton_iff.mp hz))
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetInsertFunctionality -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Six-variable matrix with direct equality atoms and literal insertion calls. -/
def setInsertCongruenceMatrix : Semisentence ℒₛₑₜ 6 :=
  “#3 = #2 → #1 = #0 →
    !!(f“v y u x w z. !isInsert z x y” : Semisentence ℒₛₑₜ 6) →
    !!(f“v y u x w z. !isInsert w u v” : Semisentence ℒₛₑₜ 6) → #5 = #4”

/-- Fixed insertion congruence, with direct equality atoms and the exact
graph-call wrappers used by the native insertion-name constructor. -/
def setInsertCongruenceSentence : Sentence ℒₛₑₜ := ∀¹* setInsertCongruenceMatrix

theorem zf_provable_insertCongruenceSentence :
    𝗭𝗙 ⊢ setInsertCongruenceSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  have hEval : M↓[ℒₛₑₜ] ⊧ setInsertCongruenceSentence ↔
      ∀ e : Fin 6 → M, e 3 = e 2 → e 1 = e 0 →
        e 5 = insert (e 3) (e 1) → e 4 = insert (e 2) (e 0) → e 5 = e 4 := by
    simp [setInsertCongruenceSentence, setInsertCongruenceMatrix, models_iff]
  refine hEval.mpr fun e hX hY hI hJ ↦ by rw [hI, hJ, hX, hY]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The exact insertion graph conjunct after replacing its three bound terms.
The order of the replacement tuple is y, x, z, as in InsertName. -/
noncomputable def internalSetInsertGraph (z x y : V) : V :=
  internalSetSubst (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![y, x, z])
    internalSetFreeIdentityMap
    (internalSetClosedGraphCall (n := 3) (m := 3) ![2, 1, 0]
      (SetSyntaxQuotation.quoteSetSemisentence isInsert))

/-- Grammar of the literal graph after substituting any three native terms. -/
theorem internalSetInsertGraph_formula {z x y : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    IsInternalSetOpenFormula (internalSetInsertGraph z x y) := by
  have hp := ((isInternalSetFormula_quoteSetSemisentence (∅ : V) isInsert).closedGraphCall
    (m := 3) ![2, 1, 0]).mono_free (empty_subset (ω : V))
  apply hp.subst zero_mem_ω _ internalSetFreeIdentityMap_mem_function
  exact (quoteInternalAssignment_valid ![y, x, z]
    (by simp [Fin.forall_fin_succ, mem_internalSetTerms, hz, hx, hy])).2

/-- An actual native proof of the fixed congruence seed. -/
theorem internalSetZFProvable_insertCongruenceSentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setInsertCongruenceSentence) :=
  internalSetZFProvable_of_provable zf_provable_insertCongruenceSentence

private def insertGraphPattern : Semisentence ℒₛₑₜ 3 :=
  f“y x z. !isInsert z x y”

private def freeIsInsert : Semiformula ℒₛₑₜ (Fin 6) 3 := Rewriting.emb isInsert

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

/-- Instantiate the fixed congruence seed at arbitrary valid native terms.
Only the six-term external pattern is quoted, never any native child name. -/
theorem internalSetTaitProvable_insert_congr_instance {T z w x u y v : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertCongruenceSentence} : V))
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hu : IsInternalSetTerm (ω : V) (0 : V) u)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hv : IsInternalSetTerm (ω : V) (0 : V) v) :
    InternalSetTaitProvable T (singleton (internalSetImp (internalSetRel (0 : V) x u)
      (internalSetImp (internalSetRel (0 : V) y v)
        (internalSetImp (internalSetInsertGraph z x y)
          (internalSetImp (internalSetInsertGraph w u v)
            (internalSetRel (0 : V) z w)))))) := by
  obtain ⟨zi, hzi, rfl⟩ := hz.exists_fvar_of_zero
  obtain ⟨wi, hwi, rfl⟩ := hw.exists_fvar_of_zero
  obtain ⟨xi, hxi, rfl⟩ := hx.exists_fvar_of_zero
  obtain ⟨ui, hui, rfl⟩ := hu.exists_fvar_of_zero
  obtain ⟨yi, hyi, rfl⟩ := hy.exists_fvar_of_zero
  obtain ⟨vi, hvi, rfl⟩ := hv.exists_fvar_of_zero
  let c : Fin 6 → V := ![zi, wi, xi, ui, yi, vi]
  have hc : ∀ i, c i ∈ (ω : V) := by
    simp [c, Fin.forall_fin_succ, hzi, hwi, hxi, hui, hyi, hvi]
  let φ : Semiformula ℒₛₑₜ (Fin 6) 6 :=
    “#3 = #2 → #1 = #0 →
      !!(f“v y u x w z. !freeIsInsert z x y” : Semiformula ℒₛₑₜ (Fin 6) 6) →
      !!(f“v y u x w z. !freeIsInsert w u v” : Semiformula ℒₛₑₜ (Fin 6) 6) → #5 = #4”
  have hSeed' : InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀¹* φ))) := hSeed
  have hInst := InternalSetTaitProvable.allClosure_elim_quote c hc φ
    (![(&5 : Semiterm ℒₛₑₜ (Fin 6) 0), &4, &3, &2, &1, &0]) hSeed'
  have hCode : SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      (φ ⇜ ![(&5 : Semiterm ℒₛₑₜ (Fin 6) 0), &4, &3, &2, &1, &0]) =
      internalSetImp (internalSetRel (0 : V) (internalSetFvar xi) (internalSetFvar ui))
        (internalSetImp (internalSetRel (0 : V) (internalSetFvar yi) (internalSetFvar vi))
          (internalSetImp (internalSetInsertGraph (internalSetFvar zi)
            (internalSetFvar xi) (internalSetFvar yi))
            (internalSetImp (internalSetInsertGraph (internalSetFvar wi)
              (internalSetFvar ui) (internalSetFvar vi))
              (internalSetRel (0 : V) (internalSetFvar zi) (internalSetFvar wi))))) := by
    change SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      ((“&2 = &3” : Semiformula ℒₛₑₜ (Fin 6) 0) 🡒
        ((“&4 = &5” : Semiformula ℒₛₑₜ (Fin 6) 0) 🡒
          ((Rew.embSubsts ![(&4 : Semiterm ℒₛₑₜ (Fin 6) 0), &2, &0] ▹ insertGraphPattern) 🡒
            ((Rew.embSubsts ![(&5 : Semiterm ℒₛₑₜ (Fin 6) 0), &3, &1] ▹ insertGraphPattern) 🡒
              (“&0 = &1” : Semiformula ℒₛₑₜ (Fin 6) 0))))) = _
    rw [← internalSetImp_quoteFormula, ← internalSetImp_quoteFormula,
      ← internalSetImp_quoteFormula, ← internalSetImp_quoteFormula,
      ← insertGraph_quote c hc (0 : Fin 6) 2 4,
      ← insertGraph_quote c hc (1 : Fin 6) 3 5]
    rfl
  exact hCode ▸ hInst

/-- Insertion congruence combines actual contextual equality and graph proofs. -/
theorem InternalSetTaitProvable.insert_congr_context {T Γ z w x u y v : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setInsertCongruenceSentence} : V))
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hu : IsInternalSetTerm (ω : V) (0 : V) u)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hv : IsInternalSetTerm (ω : V) (0 : V) v)
    (hX : InternalSetTaitProvable T (insert (internalSetRel (0 : V) x u) Γ))
    (hY : InternalSetTaitProvable T (insert (internalSetRel (0 : V) y v) Γ))
    (hI : InternalSetTaitProvable T (insert (internalSetInsertGraph z x y) Γ))
    (hJ : InternalSetTaitProvable T (insert (internalSetInsertGraph w u v) Γ)) :
    InternalSetTaitProvable T (insert (internalSetRel (0 : V) z w) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hX.sequent.subset (by intro p hp; simp [hp])
  have hInst := internalSetTaitProvable_insert_congr_instance hSeed hz hw hx hu hy hv
  have hInstΓ := hInst.weaken
    (hΓ.insert (isInternalSetSequent_singleton_iff.mp hInst.sequent))
    (fun _ hq ↦ mem_insert.mpr (.inl (mem_singleton_iff.mp hq)))
  exact (((hInstΓ.modusPonens_context hX).modusPonens_context hY).modusPonens_context
    hI).modusPonens_context hJ
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetInsertNameExistence -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem fvar_term (n : ℕ) :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (n : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, ofNat_mem_ω n⟩

private def syntacticIsInsert : Semiproposition ℒₛₑₜ 3 := isInsert

private theorem insertGraph_instance :
    internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) 0)
        ![internalSetFvar (1 : V), internalSetFvar (2 : V), internalSetFvar (0 : V)])
      internalSetFreeIdentityMap
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2, 1, 0]
        (SetSyntaxQuotation.quoteSetSemisentence (V := V) isInsert)) =
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V))
        (f“z y x | !syntacticIsInsert z x y” : Proposition ℒₛₑₜ) := by
  let u : Fin 3 → SyntacticTerm ℒₛₑₜ := ![&1, &2, &0]
  let θ : Semisentence ℒₛₑₜ 3 := f“y x z. !isInsert z x y”
  have hb := quoteInternalBoundSubstitution_mem_function
    (V := V) (fun i : ℕ ↦ (i : V)) (Y := (ω : V)) ofNat_mem_ω u
  have hθ := isInternalSetFormula_quoteSetSemisentence (∅ : V) θ
  rw [internalSetClosedGraphCall_quote]
  change internalSetSubst (ω : V) 0
      (quoteInternalBoundSubstitution (fun i : ℕ ↦ (i : V)) (ω : V) u)
      internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence θ) = _
  rw [internalSetSubst_eq_of_agree hθ zero_mem_ω zero_mem_ω hb hb
    internalSetFreeIdentityMap_mem_function
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    (empty_subset _) (empty_subset _) (fun _ _ ↦ rfl)
    (fun _ h ↦ (not_mem_empty h).elim)]
  exact internalSetSubst_quoteSetSemisentence_embSubsts (fun i : ℕ ↦ (i : V)) ofNat_mem_ω u θ

private theorem adjunction_instance {T : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setAdjunctionExistenceSentence} : V)) :
    InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V))
          (f“y x | ∃ z, !syntacticIsInsert z x y” : Proposition ℒₛₑₜ))) := by
  let c : ℕ → V := fun i ↦ (i : V)
  let φ : Semiproposition ℒₛₑₜ 2 := f“y x. ∃ z, !syntacticIsInsert z x y”
  have hSeed' : InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀¹* φ))) := hSeed
  exact InternalSetTaitProvable.allClosure_elim_quote c ofNat_mem_ω φ ![&0, &1] hSeed'

private def adjunctionBody : Semiproposition ℒₛₑₜ 1 :=
  ⤫formula(faf)[ z | y x | !syntacticIsInsert z x y ]

private theorem shift_subst_fvar {p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) (n : ℕ) :
    internalSetSyntacticShift (internalSetSyntacticSubst (internalSetFvar (n : V)) p) =
      internalSetSyntacticSubst (internalSetFvar ((n + 1 : ℕ) : V)) p := by
  simpa only [internalSetTermFreeShift_fvar (ofNat_mem_ω n), num_succ_def, cast_zero_def] using
    internalSetSyntacticShift_subst_of_closed hp (fvar_term (V := V) n)

/-- Two actual native child-name existence proofs yield a native proof
of insertion-name existence. Only the fixed adjunction pattern and fixed
equality axioms are quoted; the native child syntax and proofs are arbitrary. -/
theorem internalSetTaitProvable_insertName_exists {T a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hA : InternalSetTaitProvable T ({internalSetExs a} : V))
    (hB : InternalSetTaitProvable T ({internalSetExs b} : V))
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setAdjunctionExistenceSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetExs (internalSetInsertName a b)} : V) := by
  let G : V := internalSetExs (internalSetInsertName a b)
  let A : ℕ → V := fun n ↦ internalSetSyntacticSubst (internalSetFvar (n : V)) a
  let B : ℕ → V := fun n ↦ internalSetSyntacticSubst (internalSetFvar (n : V)) b
  let j : V := SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
    SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) adjunctionBody
  let I : V := internalSetSyntacticFree j
  let β : V := quoteInternalAssignment (internalSetTerms (ω : V) 0)
    ![internalSetFvar (1 : V), internalSetFvar (2 : V), internalSetFvar (0 : V)]
  have ha' := ha.mono_free (empty_subset (ω : V))
  have hb' := hb.mono_free (empty_subset (ω : V))
  have hAform (n : ℕ) : IsInternalSetOpenFormula (A n) := ha'.syntacticSubst (fvar_term n)
  have hBform (n : ℕ) : IsInternalSetOpenFormula (B n) := hb'.syntacticSubst (fvar_term n)
  have hG : IsInternalSetSentence G :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω, by
      simpa only [succ_zero_eq_one] using ha.insertName hb⟩
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hGshift : internalSetSyntacticShift G = G :=
    internalSetSyntacticShift_eq_self_of_sentence hG
  have hj : IsInternalSetFormula (ω : V) (1 : V) j :=
    IsInternalSetFormula.quoteFormula _ ofNat_mem_ω adjunctionBody
  have hI : IsInternalSetOpenFormula I := hj.syntacticFree
  have hβentries : ∀ i : Fin 3,
      (![internalSetFvar (1 : V), internalSetFvar (2 : V), internalSetFvar (0 : V)] i) ∈
        internalSetTerms (ω : V) 0 := by
    simp [Fin.forall_fin_succ]
  have hβ : β ∈ internalSetTerms (ω : V) 0 ^ (3 : V) :=
    (quoteInternalAssignment_valid _ hβentries).2
  have hIeq : internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2, 1, 0]
        (SetSyntaxQuotation.quoteSetSemisentence (V := V) isInsert)) = I := by
    rw [insertGraph_instance]
    exact (internalSetSyntacticFree_quoteFormula adjunctionBody).symm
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
  have hPosA' : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
        (internalSetClosedGraphCall (m := 3) ![1] a)) ΓZ) := by
    apply InternalSetTaitProvable.closedGraphCall_intro ![1] (b := β) _ ha hβ hRefl hSymm hRel
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (1 : V)) a) ΓZ)
    have hLookup : β ‘ (1 : V) = internalSetFvar (2 : V) :=
      quoteInternalAssignment_value_fin _ hβentries (1 : Fin 3)
    rw [hLookup]
    exact hPosA
  have hPosB' : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
        (internalSetClosedGraphCall (m := 3) ![0] b)) ΓZ) := by
    apply InternalSetTaitProvable.closedGraphCall_intro ![0] (b := β) _ hb hβ hRefl hSymm hRel
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (0 : V)) b) ΓZ)
    have hLookup : β ‘ (0 : V) = internalSetFvar (1 : V) :=
      quoteInternalAssignment_value_fin _ hβentries (0 : Fin 3)
    rw [hLookup]
    exact hPosB
  have hPosI' := hIeq.symm ▸ hPosI
  let body : V := internalSetAnd (internalSetClosedGraphCall (m := 3) ![1] a)
    (internalSetAnd (internalSetClosedGraphCall (m := 3) ![0] b)
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2, 1, 0]
        (SetSyntaxQuotation.quoteSetSemisentence (V := V) isInsert)))
  have hbody : IsInternalSetFormula (ω : V) (3 : V) body :=
    isInternalSetFormula_and_iff.mpr ⟨(ha.closedGraphCall ![1]).mono_free (empty_subset _),
      isInternalSetFormula_and_iff.mpr ⟨(hb.closedGraphCall ![0]).mono_free (empty_subset _),
        ((isInternalSetFormula_quoteSetSemisentence (∅ : V) isInsert).closedGraphCall
          ![2, 1, 0]).mono_free (empty_subset _)⟩⟩
  have hbodyProof : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap body) ΓZ) := by
    simpa only [body, internalSetSubst, internalSetSubstAt_and zero_mem_ω] using
      hPosA'.and_intro_context (hPosB'.and_intro_context hPosI')
  have hy := InternalSetTaitProvable.exs_intro_subst_quote (n := 2) (b :=
    ![internalSetFvar (2 : V), internalSetFvar (0 : V)]) hbody
    (by simp [Fin.forall_fin_succ]) (fvar_term 1) hΓZ hbodyProof
  have hx := InternalSetTaitProvable.exs_intro_subst_quote (n := 1) (b :=
    ![internalSetFvar (0 : V)])
    (isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 2, hbody⟩)
    (by simp) (fvar_term 2) hΓZ hy
  have hz := InternalSetTaitProvable.exs_intro_subst_quote (n := 0) (b := ![])
    (isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 1,
      isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 2, hbody⟩⟩)
    (fun i ↦ Fin.elim0 i) (fvar_term 0) hΓZ hx
  have hGid : internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) 0) (![] : Fin 0 → V))
      internalSetFreeIdentityMap G = G := by
    apply internalSetSubst_eq_self hG
    refine ⟨zero_mem_ω, ?_, internalSetFreeIdentityMap_mem_function, empty_subset _, ?_, ?_⟩
    · exact (quoteInternalAssignment_valid ![] (fun i ↦ Fin.elim0 i)).2
    · intro i hi
      simp only [zero_def, not_mem_empty] at hi
    · intro x hx
      exact (not_mem_empty hx).elim
  have hCaseZ : InternalSetTaitProvable T ΓZ := by
    rw [show internalSetExs (internalSetExs (internalSetExs body)) = G from rfl, hGid] at hz
    exact hz.weaken hΓZ (by simp [ΓZ])
  have hCaseB : InternalSetTaitProvable T ΓB := by
    have hJ := adjunction_instance hSeed
    have hJ' : InternalSetTaitProvable T (insert (internalSetExs j) ΓB) :=
      hJ.weaken (hΓB.insert (isInternalSetFormula_exs_iff.mpr
        ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hj⟩))
        (fun _ hq ↦ mem_insert.mpr (.inl (mem_singleton_iff.mp hq)))
    apply hJ'.exs_elim hj hΓB
    simpa only [ΓB, ΓZ, I, internalSetShiftSequent_insert,
      internalSetSyntacticShift_neg (hBform 0), internalSetSyntacticShift_neg (hAform 1),
      shift_subst_fvar hb 0, shift_subst_fvar ha 1, A, B,
      internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
        (by intro p hp; exact (mem_singleton_iff.mp hp) ▸ hG)] using hCaseZ
  have hCaseA : InternalSetTaitProvable T ΓA := by
    have hB' := hB.weaken (hΓA.insert
      (isInternalSetSequent_singleton_iff.mp hB.sequent)) (by simp)
    apply hB'.exs_elim hb' hΓA
    rw [internalSetSyntacticFree_eq_subst_of_closed hb]
    have hShiftA : internalSetSyntacticShift (internalSetNeg (A 0)) = internalSetNeg (A 1) := by
      rw [internalSetSyntacticShift_neg (hAform 0)]
      simpa only [A, Nat.zero_add] using congrArg internalSetNeg (shift_subst_fvar ha 0)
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

/-- Concrete native ZF insertion-name existence, with no standardness
assumption on either child formula or either supplied proof. -/
theorem internalSetZFProvable_insertName_exists {a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hA : InternalSetZFProvable (internalSetExs a))
    (hB : InternalSetZFProvable (internalSetExs b)) :
    InternalSetZFProvable (internalSetExs (internalSetInsertName a b)) := by
  exact internalSetTaitProvable_insertName_exists ha hb hA hB
    (by rw [quote_setAdjunctionExistenceSentence]; exact internalSetZFProvable_adjunction_exists)
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetPairNameIntroduction -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Simultaneously substitute native free names into a fixed closed
pattern. Their indices may be nonstandard or repeated. -/
theorem internalSetSubst_quoteSetSemisentence_fvars {ξ : Type*} {n : ℕ}
    (c : ξ → V) (hc : ∀ i, c i ∈ (ω : V)) (u : Fin n → ξ)
    (φ : Semisentence ℒₛₑₜ n) :
    internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) 0)
        (fun i ↦ internalSetFvar (c (u i))))
      internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence φ) =
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode c
      (Rew.embSubsts (fun i ↦ (Semiterm.fvar (u i) : Semiterm ℒₛₑₜ ξ 0)) ▹ φ) := by
  let v : Fin n → Semiterm ℒₛₑₜ ξ 0 := fun i ↦ .fvar (u i)
  have hφ := isInternalSetFormula_quoteSetSemisentence (∅ : V) φ
  have hv := quoteInternalBoundSubstitution_mem_function c hc v
  change internalSetSubst (ω : V) 0
    (quoteInternalBoundSubstitution c (ω : V) v) internalSetFreeIdentityMap
    (SetSyntaxQuotation.quoteSetSemisentence φ) = _
  rw [internalSetSubst_eq_of_agree hφ zero_mem_ω zero_mem_ω hv hv
    internalSetFreeIdentityMap_mem_function
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    (empty_subset _) (empty_subset _) (fun _ _ ↦ rfl)
    (fun _ h ↦ (not_mem_empty h).elim)]
  simpa only [cast_zero_def] using
    internalSetSubst_quoteSetSemisentence_embSubsts c hc v φ

/-- The literal wrapped ordered-pair graph inside PairName. The
replacement tuple is y, x, z, following its two child binders. -/
noncomputable def internalSetPairGraph (z x y : V) : V :=
  internalSetSubst (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![y, x, z])
    internalSetFreeIdentityMap
    (internalSetClosedGraphCall (n := 3) (m := 3) ![2, 1, 0]
      (SetSyntaxQuotation.quoteSetSemisentence kpair.dfn))

theorem internalSetPairGraph_formula {z x y : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    IsInternalSetOpenFormula (internalSetPairGraph z x y) := by
  have hp := ((isInternalSetFormula_quoteSetSemisentence (∅ : V) kpair.dfn).closedGraphCall
    (m := 3) ![2, 1, 0]).mono_free (empty_subset (ω : V))
  apply hp.subst zero_mem_ω _ internalSetFreeIdentityMap_mem_function
  exact (quoteInternalAssignment_valid ![y, x, z]
    (by simp [Fin.forall_fin_succ, mem_internalSetTerms, hz, hx, hy])).2

theorem internalSetSyntacticShift_pairGraph {z x y : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    internalSetSyntacticShift (internalSetPairGraph z x y) =
      internalSetPairGraph (internalSetTermFreeShift z)
        (internalSetTermFreeShift x) (internalSetTermFreeShift y) := by
  have hBody := (isInternalSetFormula_quoteSetSemisentence (∅ : V) kpair.dfn).closedGraphCall
    (m := 3) ![2, 1, 0]
  have hTerms : ∀ i : Fin 3, IsInternalSetTerm (ω : V) (0 : V) (![y, x, z] i) := by
    intro i
    exact Fin.cases hy (fun j ↦ Fin.cases hx
      (fun k ↦ Fin.cases hz (fun l ↦ Fin.elim0 l) k) j) i
  have hTuple : (fun i : Fin 3 ↦ internalSetTermFreeShift (![y, x, z] i)) =
      ![internalSetTermFreeShift y, internalSetTermFreeShift x, internalSetTermFreeShift z] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl
      (fun k ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) k) j) i
  unfold internalSetPairGraph
  rw [internalSetSyntacticShift_subst_quote ![y, x, z] hBody hTerms, hTuple]

/-- Build the exact PairName instance from actual native child and graph
proofs, preserving their common context. No child syntax is quoted. -/
theorem InternalSetTaitProvable.pairName_intro {T Γ a b z x y : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst x a) Γ))
    (hB : InternalSetTaitProvable T (insert (internalSetSyntacticSubst y b) Γ))
    (hGraph : InternalSetTaitProvable T (insert (internalSetPairGraph z x y) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst z (internalSetPairName a b)) Γ) := by
  let β : V := quoteInternalAssignment (internalSetTerms (ω : V) 0) ![y, x, z]
  let C : V := internalSetAnd (internalSetClosedGraphCall (m := 3) ![1] a)
    (internalSetAnd (internalSetClosedGraphCall (m := 3) ![0] b)
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2, 1, 0]
        (SetSyntaxQuotation.quoteSetSemisentence (V := V) kpair.dfn)))
  have hEntries : ∀ i : Fin 3, (![y, x, z] i) ∈ internalSetTerms (ω : V) 0 := by
    simp [Fin.forall_fin_succ, mem_internalSetTerms, hz, hx, hy]
  have hβ : β ∈ internalSetTerms (ω : V) 0 ^ (3 : V) :=
    (quoteInternalAssignment_valid _ hEntries).2
  have hC : IsInternalSetFormula (ω : V) (3 : V) C :=
    (isInternalSetFormula_and_iff.mpr ⟨ha.closedGraphCall ![1],
      isInternalSetFormula_and_iff.mpr ⟨hb.closedGraphCall ![0],
        (isInternalSetFormula_quoteSetSemisentence (∅ : V) kpair.dfn).closedGraphCall
          ![2, 1, 0]⟩⟩).mono_free (empty_subset _)
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro p hp; simp [hp])
  have hAc : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
        (internalSetClosedGraphCall (m := 3) ![1] a)) Γ) := by
    apply InternalSetTaitProvable.closedGraphCall_intro ![1] _ ha hβ hRefl hSymm hRel
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (1 : V)) a) Γ)
    rw [show β ‘ (1 : V) = x from quoteInternalAssignment_value _ hEntries (1 : Fin 3)]
    exact hA
  have hBc : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
        (internalSetClosedGraphCall (m := 3) ![0] b)) Γ) := by
    apply InternalSetTaitProvable.closedGraphCall_intro ![0] _ hb hβ hRefl hSymm hRel
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (0 : V)) b) Γ)
    rw [show β ‘ (0 : V) = y from quoteInternalAssignment_value _ hEntries (0 : Fin 3)]
    exact hB
  have hBody : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap C) Γ) := by
    simpa only [C, internalSetPairGraph, internalSetSubst, internalSetSubstAt_and zero_mem_ω] using
      hAc.and_intro_context (hBc.and_intro_context hGraph)
  have hY := InternalSetTaitProvable.exs_intro_subst_quote (n := 2) (b := ![x, z])
    hC (by simp [Fin.forall_fin_succ, hx, hz]) hy hΓ hBody
  have hX := InternalSetTaitProvable.exs_intro_subst_quote (n := 1) (b := ![z])
    (isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 2, hC⟩)
    (by simpa using hz) hx hΓ hY
  rw [internalSetSyntacticSubst_eq_quoteAssignment hz]
  exact hX

def setPairGraphPattern : Semisentence ℒₛₑₜ 3 :=
  f“y x z. !kpair.dfn z x y”

/-- Fixed external compatibility with the exact graph-call wrapper.
The old unbounded kpair graph itself is not declared bounded. -/
def setBoundedPairCompatibilityMatrix : Semisentence ℒₛₑₜ 3 :=
  boundedKPair 🡒
    Rew.subst ![(#2 : Semiterm ℒₛₑₜ Empty 3), #1, #0] ▹ setPairGraphPattern

def setBoundedPairCompatibilitySentence : Sentence ℒₛₑₜ :=
  ∀¹* setBoundedPairCompatibilityMatrix

theorem zf_provable_boundedPairCompatibility :
    𝗭𝗙 ⊢ setBoundedPairCompatibilitySentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simp [setBoundedPairCompatibilitySentence, setBoundedPairCompatibilityMatrix,
    setPairGraphPattern, models_iff]

theorem internalSetZFProvable_boundedPairCompatibility :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setBoundedPairCompatibilitySentence) :=
  internalSetZFProvable_of_provable zf_provable_boundedPairCompatibility
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSuccNameProofs -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- One fixed successor-existence theorem with exactly the literal graph
call used by the successor-name constructor. -/
def setSuccessorExistenceSentence : Sentence ℒₛₑₜ :=
  f“∀ x, ∃ z, !isSucc z x”

theorem zf_provable_successorExistenceSentence :
    𝗭𝗙 ⊢ setSuccessorExistenceSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simp [setSuccessorExistenceSentence, models_iff]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The literal binary successor-graph instance, with substitution tuple
child, output in the context of the constructor's existential body. -/
noncomputable def internalSetSuccGraph (z x : V) : V :=
  internalSetSubst (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![x, z])
    internalSetFreeIdentityMap
    (internalSetClosedGraphCall (n := 2) (m := 2) ![1, 0]
      (SetSyntaxQuotation.quoteSetSemisentence isSucc))

theorem internalSetSuccGraph_formula {z x : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x) :
    IsInternalSetOpenFormula (internalSetSuccGraph z x) := by
  have hp := ((isInternalSetFormula_quoteSetSemisentence (∅ : V) isSucc).closedGraphCall
    (m := 2) ![1, 0]).mono_free (empty_subset (ω : V))
  apply hp.subst zero_mem_ω _ internalSetFreeIdentityMap_mem_function
  exact (quoteInternalAssignment_valid ![x, z]
    (by simp [Fin.forall_fin_succ, mem_internalSetTerms, hz, hx])).2

theorem internalSetSyntacticShift_succGraph {z x : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x) :
    internalSetSyntacticShift (internalSetSuccGraph z x) =
      internalSetSuccGraph (internalSetTermFreeShift z) (internalSetTermFreeShift x) := by
  have hp := (isInternalSetFormula_quoteSetSemisentence (∅ : V) isSucc).closedGraphCall
    (m := 2) ![1, 0]
  have hTerms : ∀ i : Fin 2, IsInternalSetTerm (ω : V) (0 : V) (![x, z] i) := by
    intro i
    exact Fin.cases hx (fun j ↦ Fin.cases hz (fun k ↦ Fin.elim0 k) j) i
  have hTuple : (fun i : Fin 2 ↦ internalSetTermFreeShift (![x, z] i)) =
      ![internalSetTermFreeShift x, internalSetTermFreeShift z] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  unfold internalSetSuccGraph
  rw [internalSetSyntacticShift_subst_quote ![x, z] hp hTerms, hTuple]

private noncomputable def succBody (a : V) : V :=
  internalSetAnd (internalSetClosedGraphCall (m := 2) ![0] a)
    (internalSetClosedGraphCall (n := 2) (m := 2) ![1, 0]
      (SetSyntaxQuotation.quoteSetSemisentence isSucc))

private theorem succBody_formula {a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a) :
    IsInternalSetFormula (∅ : V) (2 : V) (succBody a) :=
  isInternalSetFormula_and_iff.mpr ⟨ha.closedGraphCall ![0],
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isSucc).closedGraphCall ![1, 0]⟩

/-- Introduce the exact successor-name syntax from actual child and
literal successor-graph derivations in the same arbitrary side context. -/
theorem InternalSetTaitProvable.succName_intro {T Γ a x z : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst x a) Γ))
    (hGraph : InternalSetTaitProvable T (insert (internalSetSuccGraph z x) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst z (internalSetSuccName a)) Γ) := by
  let β : V := quoteInternalAssignment (internalSetTerms (ω : V) 0) ![x, z]
  have hEntries : ∀ i : Fin 2, (![x, z] i) ∈ internalSetTerms (ω : V) 0 := by
    simp [Fin.forall_fin_succ, mem_internalSetTerms, hx, hz]
  have hβ : β ∈ internalSetTerms (ω : V) 0 ^ (2 : V) :=
    (quoteInternalAssignment_valid _ hEntries).2
  have hA' : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
        (internalSetClosedGraphCall (m := 2) ![0] a)) Γ) := by
    apply InternalSetTaitProvable.closedGraphCall_intro ![0] (b := β) _ ha hβ hRefl hSymm hRel
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (0 : V)) a) Γ)
    rw [show β ‘ (0 : V) = x from quoteInternalAssignment_value_fin _ hEntries (0 : Fin 2)]
    exact hA
  have hBody : InternalSetTaitProvable T (insert
      (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap (succBody a)) Γ) := by
    simpa only [succBody, internalSetSuccGraph, internalSetSubst,
      internalSetSubstAt_and zero_mem_ω] using
      hA'.and_intro_context hGraph
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro u hu; simp [hu])
  have hOut := InternalSetTaitProvable.exs_intro_subst_quote (n := 1) (b := ![z])
    ((succBody_formula ha).mono_free (empty_subset _)) (by simpa using hz) hx hΓ hBody
  rw [← internalSetSyntacticSubst_eq_quoteAssignment hz] at hOut
  exact hOut

/-- Concrete native ZF uses actual equality axiom codes for the child
graph wrapper; neither name nor native term is externally quoted. -/
theorem internalSetZFTaitProvable_succName_intro {Γ a x z : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hA : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst x a) Γ))
    (hGraph : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSuccGraph z x) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst z (internalSetSuccName a)) Γ) :=
  .succName_intro ha hx hz hA hGraph
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))

/-- Actual native proof quotation of the one fixed successor seed. -/
theorem internalSetZFProvable_successorExistenceSentence :
    InternalSetZFProvable
      (SetSyntaxQuotation.quoteSetSentence (V := V) setSuccessorExistenceSentence) :=
  internalSetZFProvable_of_provable zf_provable_successorExistenceSentence

private theorem identity_of_neg_mem {T Γ p : V} (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetOpenFormula p) (hn : internalSetNeg p ∈ Γ) :
    InternalSetTaitProvable T (insert p Γ) :=
  internalSetTaitProvable_closed (p := p) (hΓ.insert hp) (by simp) (by simp [hn])

private theorem cut_two {T Γ p q : V}
    (hP : InternalSetTaitProvable T (insert p Γ))
    (hQ : InternalSetTaitProvable T (insert q Γ))
    (hCase : InternalSetTaitProvable T
      (insert (internalSetNeg p) (insert (internalSetNeg q) Γ))) :
    InternalSetTaitProvable T Γ := by
  have hΓ : IsInternalSetSequent Γ := hP.sequent.subset (by intro u hu; simp [hu])
  have hp := hP.sequent.2 p (by simp)
  have hq := hQ.sequent.2 q (by simp)
  have hP' : InternalSetTaitProvable T (insert p (insert (internalSetNeg q) Γ)) :=
    hP.weaken ((hΓ.insert hq.neg).insert hp) (by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · simp
      · simp [hu])
  have hNegQ := hP'.cut hCase (hΓ.insert hq.neg) hp
  exact hQ.cut hNegQ hΓ hq

/-- Actual one-witness elimination. The child instance and literal graph
use the fresh variable, while every old term and side formula is shifted. -/
theorem InternalSetTaitProvable.succName_elim {T Γ a s : V}
    (h : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst s (internalSetSuccName a)) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hs : IsInternalSetTerm (ω : V) (0 : V) s)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) a))
        (insert (internalSetNeg (internalSetSuccGraph (internalSetTermFreeShift s)
          (internalSetFvar (0 : V)))) (internalSetShiftSequent Γ)))) :
    InternalSetTaitProvable T Γ := by
  let Q : V := internalSetSubstAt (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) ![s])
    internalSetFreeIdentityMap (1 : V) (succBody a)
  let β : V := quoteInternalAssignment (internalSetTerms (ω : V) 0)
    ![internalSetFvar (0 : V), internalSetTermFreeShift s]
  have hC := succBody_formula ha
  have hMain : internalSetSyntacticSubst s (internalSetSuccName a) = internalSetExs Q := by
    rw [internalSetSyntacticSubst_eq_quoteAssignment hs]
    exact internalSetSubst_exs _ _ _ _ _
  have hOpen : internalSetSyntacticFree Q =
      internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap (succBody a) := by
    rw [internalSetSyntacticFree_substBody_quote ![s] hC (by simpa using hs)]
    rfl
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro p hp; simp [hp])
  have hSource := h.sequent.2
    (internalSetSyntacticSubst s (internalSetSuccName a)) (by simp)
  rw [hMain] at hSource
  have hQ : IsInternalSetFormula (ω : V) (1 : V) Q := by
    simpa only [succ_zero_eq_one] using (isInternalSetFormula_exs_iff.mp hSource).2
  let Δ : V := insert (internalSetNeg (internalSetSyntacticFree Q)) (internalSetShiftSequent Γ)
  have hΔ : IsInternalSetSequent Δ := hΓ.shift.insert hQ.syntacticFree.neg
  have hId := identity_of_neg_mem (T := T) hΔ hQ.syntacticFree (by simp [Δ])
  rw [hOpen] at hId
  have hId' : InternalSetTaitProvable T
      (insert (internalSetAnd
        (internalSetSubst (ω : V) 0 β internalSetFreeIdentityMap
          (internalSetClosedGraphCall (m := 2) ![0] a))
        (internalSetSuccGraph (internalSetTermFreeShift s) (internalSetFvar (0 : V)))) Δ) := by
    simpa only [succBody, internalSetSuccGraph, internalSetSubst,
      internalSetSubstAt_and zero_mem_ω] using hId
  have hEntries : ∀ i : Fin 2,
      (![internalSetFvar (0 : V), internalSetTermFreeShift s] i) ∈
        internalSetTerms (ω : V) 0 := by
    simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.forall_fin_zero, and_true]
    exact ⟨mem_internalSetTerms.mpr (fvar_term 0), mem_internalSetTerms.mpr hs.termFreeShift⟩
  have hβ : β ∈ internalSetTerms (ω : V) 0 ^ (2 : V) :=
    (quoteInternalAssignment_valid _ hEntries).2
  have hA : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetFvar (0 : V)) a) Δ) := by
    have hA' := hId'.and_elim_left_context.closedGraphCall_elim (m := 2) ![0] ha hβ hRefl
    change InternalSetTaitProvable T (insert (internalSetSyntacticSubst (β ‘ (0 : V)) a) Δ) at hA'
    rw [show β ‘ (0 : V) = internalSetFvar (0 : V) from
      quoteInternalAssignment_value_fin _ hEntries (0 : Fin 2)] at hA'
    exact hA'
  have hGraph := hId'.and_elim_right_context
  have hCaseΔ : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) a))
        (insert (internalSetNeg (internalSetSuccGraph (internalSetTermFreeShift s)
          (internalSetFvar (0 : V)))) Δ)) := by
    apply hCase.weaken
      ((hΔ.insert (internalSetSuccGraph_formula hs.termFreeShift (fvar_term 0)).neg).insert
        (((ha.mono_free (empty_subset _)).syntacticSubst (fvar_term 0)).neg))
    intro p hp
    simp only [mem_insert] at hp ⊢
    rcases hp with hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (mem_insert.mpr (.inr hp)))
  have hBranch : InternalSetTaitProvable T Δ := cut_two hA hGraph hCaseΔ
  rw [hMain] at h
  exact h.exs_elim hQ hΓ hBranch

private theorem subst_closed_quote {ξ : Type*} {n : ℕ} (c : ξ → V)
    (hc : ∀ i, c i ∈ (ω : V)) (u : Fin n → Semiterm ℒₛₑₜ ξ 0)
    (φ : Semisentence ℒₛₑₜ n) :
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

private def succGraphPattern : Semisentence ℒₛₑₜ 2 :=
  f“x z. !isSucc z x”

/-- Exact quotation compatibility permits arbitrary, noninjective native
free-name labels; no raw native formula is being externally decoded. -/
theorem internalSetSuccGraph_quote {ξ : Type*} (c : ξ → V)
    (hc : ∀ i, c i ∈ (ω : V)) (z x : ξ) :
    internalSetSuccGraph (internalSetFvar (c z)) (internalSetFvar (c x)) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c
        (Rew.embSubsts ![(Semiterm.fvar x : Semiterm ℒₛₑₜ ξ 0), Semiterm.fvar z] ▹
          (f“x z. !isSucc z x” : Semisentence ℒₛₑₜ 2)) := by
  unfold internalSetSuccGraph
  rw [internalSetClosedGraphCall_quote]
  exact subst_closed_quote c hc ![Semiterm.fvar x, Semiterm.fvar z] succGraphPattern

private def syntacticIsSucc : Semiproposition ℒₛₑₜ 2 := isSucc

private def successorBody : Semiproposition ℒₛₑₜ 1 :=
  ⤫formula(faf)[ z | x | !syntacticIsSucc z x ]

private theorem successor_instance {T : V}
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSuccessorExistenceSentence} : V)) :
    InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V))
          (f“x | ∃ z, !syntacticIsSucc z x” : Proposition ℒₛₑₜ))) := by
  let c : ℕ → V := fun i ↦ (i : V)
  let φ : Semiproposition ℒₛₑₜ 1 := f“x. ∃ z, !syntacticIsSucc z x”
  have hSeed' : InternalSetTaitProvable T
      (singleton (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode c (∀¹* φ))) := hSeed
  exact InternalSetTaitProvable.allClosure_elim_quote c ofNat_mem_ω φ ![&0] hSeed'

/-- Actual child-name existence and a fixed successor seed yield actual
successor-name existence, by two native witness eliminations. -/
theorem internalSetTaitProvable_succName_exists {T a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hA : InternalSetTaitProvable T ({internalSetExs a} : V))
    (hSeed : InternalSetTaitProvable T
      ({SetSyntaxQuotation.quoteSetSentence (V := V) setSuccessorExistenceSentence} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T ({internalSetExs (internalSetSuccName a)} : V) := by
  let G : V := internalSetExs (internalSetSuccName a)
  let A : ℕ → V := fun n ↦ internalSetSyntacticSubst (internalSetFvar (n : V)) a
  let j : V := SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
    SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) successorBody
  let I : V := internalSetSyntacticFree j
  have ha' := ha.mono_free (empty_subset (ω : V))
  have hAform (n : ℕ) : IsInternalSetOpenFormula (A n) := ha'.syntacticSubst (fvar_term n)
  have hG : IsInternalSetSentence G := isInternalSetFormula_exs_iff.mpr
    ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using ha.succName⟩
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hj : IsInternalSetFormula (ω : V) (1 : V) j :=
    IsInternalSetFormula.quoteFormula _ ofNat_mem_ω successorBody
  have hI := hj.syntacticFree
  have hGraph : internalSetSuccGraph (internalSetFvar (0 : V)) (internalSetFvar (1 : V)) = I := by
    have hQuote := internalSetSuccGraph_quote (fun i : ℕ ↦ (i : V)) ofNat_mem_ω 0 1
    simp only [cast_zero_def, cast_one_def] at hQuote
    rw [hQuote]
    exact (internalSetSyntacticFree_quoteFormula successorBody).symm
  let ΓA : V := insert (internalSetNeg (A 0)) ({G} : V)
  let ΓZ : V := insert (internalSetNeg I) (insert (internalSetNeg (A 1)) ({G} : V))
  have hΓA : IsInternalSetSequent ΓA :=
    (isInternalSetSequent_singleton_iff.mpr hG').insert (hAform 0).neg
  have hΓZ : IsInternalSetSequent ΓZ :=
    ((isInternalSetSequent_singleton_iff.mpr hG').insert (hAform 1).neg).insert hI.neg
  have hPosA : InternalSetTaitProvable T (insert (A 1) ΓZ) :=
    identity_of_neg_mem hΓZ (hAform 1) (by simp [ΓZ])
  have hPosI : InternalSetTaitProvable T (insert I ΓZ) :=
    identity_of_neg_mem hΓZ hI (by simp [ΓZ])
  have hSucc := InternalSetTaitProvable.succName_intro ha (fvar_term 1) (fvar_term 0)
    hPosA (hGraph.symm ▸ hPosI) hRefl hSymm hRel
  have hExists := hSucc.exs_intro_context (ha.succName.mono_free (empty_subset _))
    (fvar_term 0) hΓZ
  have hCaseZ : InternalSetTaitProvable T ΓZ :=
    hExists.weaken hΓZ (by simp [G, ΓZ])
  have hCaseA : InternalSetTaitProvable T ΓA := by
    have hJ := successor_instance hSeed
    have hJ' : InternalSetTaitProvable T (insert (internalSetExs j) ΓA) :=
      hJ.weaken (hΓA.insert (isInternalSetFormula_exs_iff.mpr
        ⟨zero_mem_ω, by simpa only [succ_zero_eq_one] using hj⟩))
        (fun _ hq ↦ mem_insert.mpr (.inl (mem_singleton_iff.mp hq)))
    apply hJ'.exs_elim hj hΓA
    simpa only [ΓA, ΓZ, I, internalSetShiftSequent_insert,
      internalSetSyntacticShift_neg (hAform 0), shift_subst_fvar ha 0, A,
      internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
        (by intro p hp; exact (mem_singleton_iff.mp hp) ▸ hG)] using hCaseZ
  have hA' := hA.weaken ((isInternalSetSequent_singleton_iff.mpr hG').insert
    (isInternalSetSequent_singleton_iff.mp hA.sequent)) (by simp)
  apply hA'.exs_elim ha' (isInternalSetSequent_singleton_iff.mpr hG')
  rw [internalSetSyntacticFree_eq_subst_of_closed ha,
    internalSetShiftSequent_eq_self_of_sentences (Γ := ({G} : V))
      (by intro p hp; exact (mem_singleton_iff.mp hp) ▸ hG)]
  exact hCaseA

theorem internalSetZFProvable_succName_exists {a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hA : InternalSetZFProvable (internalSetExs a)) :
    InternalSetZFProvable (internalSetExs (internalSetSuccName a)) :=
  internalSetTaitProvable_succName_exists ha hA internalSetZFProvable_successorExistenceSentence
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitNamedApplication -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem subst_empty_sentence {q : V} (hq : IsInternalSetSentence q) :
    internalSetSubst (ω : V) 0
      (quoteInternalAssignment (internalSetTerms (ω : V) 0) (![] : Fin 0 → V))
      internalSetFreeIdentityMap q = q := by
  apply internalSetSubst_eq_self hq
  refine ⟨zero_mem_ω, ?_, internalSetFreeIdentityMap_mem_function, empty_subset _, ?_, ?_⟩
  · exact (quoteInternalAssignment_valid ![] (fun i ↦ Fin.elim0 i)).2
  · intro i hi
    simp only [zero_def, not_mem_empty] at hi
  · intro x hx
    exact (not_mem_empty hx).elim

/-- Introduce the literal named-application AST from an actual common
witness and two actual native contextual proofs. No uniqueness premise,
external quotation of either body, or semantic truth-to-proof step is used. -/
theorem InternalSetTaitProvable.apply_intro {T Γ a p t : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hA : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ))
    (hP : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T (insert (internalSetApply a p) Γ) := by
  let b : V := quoteInternalAssignment (internalSetTerms (ω : V) 0) ![t]
  have hb : b ∈ internalSetTerms (ω : V) 0 ^ (1 : V) :=
    (quoteInternalAssignment_valid ![t] (by simp [mem_internalSetTerms.mpr ht])).2
  have hValue : b ‘ (0 : V) = t :=
    quoteInternalAssignment_value_fin ![t] (by simp [mem_internalSetTerms.mpr ht]) (0 : Fin 1)
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro q hq; simp [hq])
  have hAc : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall (m := 1) ![0] a)) Γ) := by
    apply InternalSetTaitProvable.closedGraphCall_intro ![0] (b := b) _ ha hb hRefl hSymm hRel
    simpa only [Matrix.cons_val_zero, Fin.val_zero, cast_zero_def, hValue] using hA
  have hPc : InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetClosedGraphCall (m := 1) ![0] p)) Γ) := by
    apply InternalSetTaitProvable.closedGraphCall_intro ![0] (b := b) _ hp hb hRefl hSymm hRel
    simpa only [Matrix.cons_val_zero, Fin.val_zero, cast_zero_def, hValue] using hP
  have hbody : IsInternalSetFormula (ω : V) (1 : V)
      (internalSetAnd (internalSetClosedGraphCall (m := 1) ![0] a)
        (internalSetClosedGraphCall (m := 1) ![0] p)) :=
    (isInternalSetFormula_and_iff.mpr
      ⟨ha.closedGraphCall ![0], hp.closedGraphCall ![0]⟩).mono_free (empty_subset _)
  have hAnd := hAc.and_intro_context hPc
  have hAnd' : InternalSetTaitProvable T (insert (internalSetSubst (ω : V) 0 b
      internalSetFreeIdentityMap (internalSetAnd
        (internalSetClosedGraphCall (m := 1) ![0] a)
        (internalSetClosedGraphCall (m := 1) ![0] p))) Γ) := by
    simpa only [internalSetSubst, internalSetSubstAt_and zero_mem_ω] using hAnd
  have hEx := InternalSetTaitProvable.exs_intro_subst_quote (n := 0) (b := ![])
    hbody (fun i ↦ Fin.elim0 i) ht hΓ hAnd'
  change InternalSetTaitProvable T (insert (internalSetSubst (ω : V) 0
    (quoteInternalAssignment (internalSetTerms (ω : V) 0) (![] : Fin 0 → V))
    internalSetFreeIdentityMap (internalSetApply a p)) Γ) at hEx
  rw [subst_empty_sentence (internalSetApply_sentence ha hp)] at hEx
  exact hEx

/-- Eliminate named application through a genuine fresh-witness case.
The entire side context is shifted exactly as required by the native
eigenvariable rule. The supplied case sees both direct native bodies;
neither a unique denotation nor any truth-reflection premise is assumed. -/
theorem InternalSetTaitProvable.apply_elim {T Γ a p : V}
    (h : InternalSetTaitProvable T (insert (internalSetApply a p) Γ))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hCase : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) a))
        (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) p))
          (internalSetShiftSequent Γ)))) :
    InternalSetTaitProvable T Γ := by
  let t : V := internalSetFvar (0 : V)
  let b : V := internalSetBoundSingletonMap t
  let C : V := internalSetClosedGraphCall (m := 1) ![0] a
  let D : V := internalSetClosedGraphCall (m := 1) ![0] p
  let body : V := internalSetAnd C D
  have ht : IsInternalSetTerm (ω : V) (0 : V) t :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have hb := internalSetBoundSingletonMap_mem_function ht
  have hC : IsInternalSetFormula (∅ : V) (1 : V) C := ha.closedGraphCall ![0]
  have hD : IsInternalSetFormula (∅ : V) (1 : V) D := hp.closedGraphCall ![0]
  have hbody : IsInternalSetFormula (∅ : V) (1 : V) body :=
    isInternalSetFormula_and_iff.mpr ⟨hC, hD⟩
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro q hq; simp [hq])
  have hAf : IsInternalSetOpenFormula (internalSetSyntacticSubst t a) :=
    (ha.mono_free (empty_subset _)).syntacticSubst ht
  have hPf : IsInternalSetOpenFormula (internalSetSyntacticSubst t p) :=
    (hp.mono_free (empty_subset _)).syntacticSubst ht
  let Δ : V := insert (internalSetNeg (internalSetSyntacticFree body))
    (internalSetShiftSequent Γ)
  have hΔ : IsInternalSetSequent Δ := hΓ.shift.insert
    (hbody.mono_free (empty_subset _)).syntacticFree.neg
  have hId : InternalSetTaitProvable T
      (insert (internalSetSyntacticFree body) Δ) :=
    internalSetTaitProvable_closed
      (p := internalSetSyntacticFree body)
      (hΔ.insert (hbody.mono_free (empty_subset _)).syntacticFree)
      (by simp) (by simp [Δ])
  have hOpened : internalSetSyntacticFree body =
      internalSetAnd (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap C)
        (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap D) := by
    rw [internalSetSyntacticFree_eq_subst_of_closed hbody]
    exact internalSetSubstAt_and zero_mem_ω
  rw [hOpened] at hId
  have hAc := hId.and_elim_left_context
  have hPc := hId.and_elim_right_context
  have hA : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst t a) Δ) := by
    have hA' := hAc.closedGraphCall_elim (m := 1) ![0] ha hb hRefl
    simpa only [b, Matrix.cons_val_zero, Fin.val_zero, cast_zero_def,
      internalSetBoundSingletonMap_value] using hA'
  have hP : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst t p) Δ) := by
    have hP' := hPc.closedGraphCall_elim (m := 1) ![0] hp hb hRefl
    simpa only [b, Matrix.cons_val_zero, Fin.val_zero, cast_zero_def,
      internalSetBoundSingletonMap_value] using hP'
  let Θ : V := insert (internalSetNeg (internalSetSyntacticSubst t p)) Δ
  have hΘ : IsInternalSetSequent Θ := hΔ.insert hPf.neg
  have hCase' : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst t a)) Θ) :=
    hCase.weaken (hΘ.insert hAf.neg) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp [t]
      · rcases mem_insert.mp hq with rfl | hq
        · simp [Θ, t]
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
            (mem_insert.mpr (Or.inr hq))))))
  have hA' : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Θ) :=
    hA.weaken (hΘ.insert hAf) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hq))))
  have hNotP : InternalSetTaitProvable T Θ := hA'.cut hCase' hΘ hAf
  have hCaseBody : InternalSetTaitProvable T Δ := hP.cut hNotP hΔ hPf
  exact h.exs_elim (hbody.mono_free (empty_subset _)) hΓ hCaseBody
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNamedConsequencesInstances -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Discharge an internally finite family of side formulas by actual
native cuts. Induction is over a definable native predicate, not over an
external enumeration or a choice of proofs for the family. -/
theorem InternalSetTaitProvable.discharge_finite_context {T Γ Δ : V}
    (h : InternalSetTaitProvable T (Γ ∪ Δ)) (hΔ : IsFinite Δ)
    (hNeg : ∀ p ∈ Δ, InternalSetTaitProvable T (insert (internalSetNeg p) Γ)) :
    InternalSetTaitProvable T Γ := by
  have hAll := finiteSet_induction
    (P := fun Δ : V ↦ InternalSetTaitProvable T (Γ ∪ Δ) →
      (∀ p ∈ Δ, InternalSetTaitProvable T (insert (internalSetNeg p) Γ)) →
      InternalSetTaitProvable T Γ) (by zdef) ?_ ?_ hΔ
  · exact hAll h hNeg
  · intro h _
    simpa only [union_empty] using h
  · intro p S ih h hNeg
    have hΓS : IsInternalSetSequent (Γ ∪ S) := h.sequent.subset (by
      intro q hq
      rcases mem_union_iff.mp hq with hq | hq
      · exact mem_union_iff.mpr (.inl hq)
      · exact mem_union_iff.mpr (.inr (mem_insert.mpr (.inr hq))))
    have hp : IsInternalSetOpenFormula p := h.sequent.2 p
      (mem_union_iff.mpr (.inr (by simp)))
    have hP : InternalSetTaitProvable T (insert p (Γ ∪ S)) := by
      have he : Γ ∪ insert p S = insert p (Γ ∪ S) := by
        ext q
        simp [or_left_comm]
      exact he ▸ h
    have hN := (hNeg p (by simp)).weaken (hΓS.insert hp.neg) (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · simp
      · exact mem_insert.mpr (.inr (mem_union_iff.mpr (.inl hq))))
    exact ih (hP.cut hN hΓS hp)
      (fun q hq ↦ hNeg q (mem_insert.mpr (.inr hq)))

/-- The full negative name-guard family on a native parameter domain.
Raw assignments need not be functions; their total reads are preserved. -/
noncomputable def internalSetNameGuards (n a b : V) : V :=
  range (classFunctionRestriction
    (fun i ↦ internalSetNeg (internalSetSyntacticSubst (b ‘ i) (a ‘ i)))
    (by zdef) n)

theorem mem_internalSetNameGuards {n a b p : V} :
    p ∈ internalSetNameGuards n a b ↔
      ∃ i ∈ n, p = internalSetNeg (internalSetSyntacticSubst (b ‘ i) (a ‘ i)) := by
  simp only [internalSetNameGuards, mem_range_iff, kpair_mem_classFunctionRestriction]

instance internalSetNameGuards.definable :
    ℒₛₑₜ-function₃[V] internalSetNameGuards := by
  have hd : ℒₛₑₜ-relation₄[V] (fun G n a b ↦ ∀ p,
      p ∈ G ↔ ∃ i ∈ n,
        p = internalSetNeg (internalSetSyntacticSubst (b ‘ i) (a ‘ i))) := by zdef
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff, mem_internalSetNameGuards]
  rfl

theorem internalSetNameGuards_isFinite {n a b : V} (hn : n ∈ (ω : V)) :
    IsFinite (internalSetNameGuards n a b) := by
  apply (classFunctionRestriction.isFunction _ _ _).range_isFinite
  simpa only [domain_classFunctionRestriction] using IsFinite.of_mem_ω hn

theorem internalSetNameGuards_sequent {n a b : V} (hn : n ∈ (ω : V))
    (ha : ∀ i ∈ n, IsInternalSetFormula (∅ : V) (1 : V) (a ‘ i))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    IsInternalSetSequent (internalSetNameGuards n a b) := by
  refine ⟨internalSetNameGuards_isFinite hn, ?_⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := mem_internalSetNameGuards.mp hp
  have ht : IsInternalSetTerm (ω : V) (0 : V) (b ‘ i) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  exact (((ha i hi).mono_free (empty_subset (ω : V))).syntacticSubst ht).neg

/-- Positive native name instances discharge all guards of a compiled
consequence at once. This works at every native finite arity and uses
neither an external list of parameters nor a family choice of proofs. -/
theorem InternalSetNamedConsequences.of_instances {T n a p b Γ : V}
    (h : InternalSetNamedConsequences T n a p) (hn : n ∈ (ω : V))
    (ha : ∀ i ∈ n, IsInternalSetFormula (∅ : V) (1 : V) (a ‘ i))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hΓ : IsInternalSetSequent Γ)
    (hNames : ∀ i ∈ n, InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (b ‘ i) (a ‘ i)) Γ)) :
    InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p) Γ) := by
  let Δ : V := internalSetNameGuards n a b
  let P : V := internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p
  have hΔ : IsInternalSetSequent Δ := internalSetNameGuards_sequent hn ha hb
  have hCompiled : InternalSetTaitProvable T (insert P (Γ ∪ Δ)) := h b (Γ ∪ Δ)
    hb (hΓ.union hΔ) (by
      intro i hi
      exact mem_union_iff.mpr (.inr (mem_internalSetNameGuards.mpr ⟨i, hi, rfl⟩)))
  have hP : IsInternalSetOpenFormula P := hCompiled.sequent.2 P (by simp)
  have he : insert P (Γ ∪ Δ) = insert P Γ ∪ Δ := by
    ext q
    simp
  apply (he ▸ hCompiled).discharge_finite_context (internalSetNameGuards_isFinite hn)
  intro q hq
  obtain ⟨i, hi, rfl⟩ := mem_internalSetNameGuards.mp hq
  have ht : IsInternalSetTerm (ω : V) (0 : V) (b ‘ i) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  have hA := ((ha i hi).mono_free (empty_subset (ω : V))).syntacticSubst ht
  rw [internalSetNeg_neg hA]
  exact (hNames i hi).weaken ((hΓ.insert hP).insert hA) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [hq])
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetInsertGraphOpening -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Eigenvariable shifting preserves the literal three-argument insertion
graph, shifting its three native terms and retaining every graph wrapper. -/
theorem internalSetSyntacticShift_insertGraph {z x y : V}
    (hz : IsInternalSetTerm (ω : V) (0 : V) z)
    (hx : IsInternalSetTerm (ω : V) (0 : V) x)
    (hy : IsInternalSetTerm (ω : V) (0 : V) y) :
    internalSetSyntacticShift (internalSetInsertGraph z x y) =
      internalSetInsertGraph (internalSetTermFreeShift z)
        (internalSetTermFreeShift x) (internalSetTermFreeShift y) := by
  have hBody := (isInternalSetFormula_quoteSetSemisentence (∅ : V) isInsert).closedGraphCall
    (m := 3) ![2, 1, 0]
  have hTerms : ∀ i : Fin 3, IsInternalSetTerm (ω : V) (0 : V) (![y, x, z] i) := by
    intro i
    exact Fin.cases hy (fun j ↦ Fin.cases hx
      (fun k ↦ Fin.cases hz (fun l ↦ Fin.elim0 l) k) j) i
  have hTuple : (fun i : Fin 3 ↦ internalSetTermFreeShift (![y, x, z] i)) =
      ![internalSetTermFreeShift y, internalSetTermFreeShift x, internalSetTermFreeShift z] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl
      (fun k ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) k) j) i
  unfold internalSetInsertGraph
  rw [internalSetSyntacticShift_subst_quote ![y, x, z] hBody hTerms, hTuple]
end
end FFL.FirstOrder.SetTheory
