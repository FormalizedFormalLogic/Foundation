module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-!
# Shifted-above-$m$ term and formula operations and closed sentences

The arithmetized threshold-shift constructions in this module are original to
this formalization. They provide coding primitives for LK derivations.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open FirstOrder Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-! ### Term shifting above a threshold -/

namespace TermShiftAt

def blueprint : Language.TermRec.Blueprint 1 where
  bvar := .mkSigma “y z m. !qqBvarDef y z”
  fvar := .mkSigma “y x m. (x < m ∧ !qqFvarDef y x) ∨ (¬x < m ∧ !qqFvarDef y (x + 1))”
  func := .mkSigma “y k f v v' m. !qqFuncDef y k f v'”

open Classical in
noncomputable def construction : Language.TermRec.Construction V blueprint where
  bvar (_ z)        := ^#z
  fvar (param x)    := if x < param 0 then ^&x else ^&(x + 1)
  func (_ k f _ v') := ^func k f v'
  bvar_defined := .mk fun v ↦ by simp [blueprint]
  fvar_defined := .mk fun v ↦ by
    by_cases h : v 1 < v 2 <;> simp [blueprint, h]
  func_defined := .mk fun v ↦ by simp [blueprint]

end TermShiftAt

section termShiftAt

open TermShiftAt

variable (L)

noncomputable def termShiftAt (m t : V) : V := construction.result L ![m] t

noncomputable def termShiftAtVec (m k v : V) : V := construction.resultVec L ![m] k v

noncomputable def termShiftAtGraph : 𝚺ᴬ₁.Semisentence 3 :=
  (blueprint.result L).rew <| Rew.subst ![#0, #2, #1]

noncomputable def termShiftAtVecGraph : 𝚺ᴬ₁.Semisentence 4 :=
  (blueprint.resultVec L).rew <| Rew.subst ![#0, #2, #3, #1]

variable {L} {m k f v ts i t t₁ t₂ n w v₁ v₂ : V}

@[simp] lemma termShiftAt_bvar (m z : V) :
    termShiftAt L m ^#z = ^#z := by simp [termShiftAt, construction]

open Classical in
@[simp] lemma termShiftAt_fvar (m x : V) :
    termShiftAt L m ^&x = if x < m then ^&x else ^&(x + 1) := by
  simp [termShiftAt, construction]

@[simp] lemma termShiftAt_func (hkf : L.IsFunc k f) (hv : IsUTermVec L k v) :
    termShiftAt L m (^func k f v) = ^func k f (termShiftAtVec L m k v) := by
  simp [termShiftAt, construction, hkf, hv]; rfl

section

instance termShiftAt.defined : 𝚺ᴬ₁-Function₂ termShiftAt (V := V) L via termShiftAtGraph L :=
  .mk fun v ↦ by
    simpa [termShiftAtGraph, termShiftAt, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using! construction.result_defined.defined ![v 0, v 2, v 1]

instance termShiftAt.definable : 𝚺ᴬ₁-Function₂ termShiftAt (V := V) L :=
  termShiftAt.defined.to_definable

instance termShiftAt.definable' (Γ i) : Γᴬ_[i + 1]-Function₂ termShiftAt (V := V) L :=
  termShiftAt.definable.of_sigmaOne

instance termShiftAtVec.defined :
    𝚺ᴬ₁-Function₃ termShiftAtVec (V := V) L via termShiftAtVecGraph L :=
  .mk fun v ↦ by
    simpa [termShiftAtVecGraph, termShiftAtVec, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using! construction.resultVec_defined.defined ![v 0, v 2, v 3, v 1]

instance termShiftAtVec.definable : 𝚺ᴬ₁-Function₃ termShiftAtVec (V := V) L :=
  termShiftAtVec.defined.to_definable

instance termShiftAtVec.definable' (Γ i) : Γᴬ_[i + 1]-Function₃ termShiftAtVec (V := V) L :=
  termShiftAtVec.definable.of_sigmaOne

end

@[simp] lemma len_termShiftAtVec (hts : IsUTermVec L k ts) :
    len (termShiftAtVec L m k ts) = k := construction.resultVec_lh L _ hts

@[simp] lemma nth_termShiftAtVec (hts : IsUTermVec L k ts) (hi : i < k) :
    (termShiftAtVec L m k ts).[i] = termShiftAt L m ts.[i] := construction.nth_resultVec L _ hts hi

@[simp] lemma termShiftAtVec_nil (m : V) : termShiftAtVec (V := V) L m 0 0 = 0 :=
  construction.resultVec_nil L ![m]

lemma termShiftAtVec_cons (ht : IsUTerm L t) (hts : IsUTermVec L k ts) :
    termShiftAtVec L m (k + 1) (t ∷ ts) = termShiftAt L m t ∷ termShiftAtVec L m k ts :=
  construction.resultVec_cons L ![m] hts ht

@[simp] lemma termShiftAtVec_cons₁ (ht₁ : IsUTerm L t₁) :
    termShiftAtVec L m 1 (?[t₁] : V) = ?[termShiftAt L m t₁] := by
  rw [show (1 : V) = 0 + 1 by simp, termShiftAtVec_cons] <;> simp [*]

@[simp] lemma IsUTerm.termShiftAt (ht : IsUTerm L t) :
    IsUTerm L (Bootstrapping.termShiftAt L m t) := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z; simp
  · intro x; by_cases h : x < m <;> simp [h]
  · intro k f v hkf hv ih
    simp only [hkf, hv, termShiftAt_func, func_iff, true_and]
    exact ⟨by simp [hv], fun i hi ↦ by rw [nth_termShiftAtVec hv hi]; exact ih i hi⟩

@[simp] lemma IsSemiterm.termShiftAt (ht : IsSemiterm L n t) :
    IsSemiterm L n (Bootstrapping.termShiftAt L m t) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z hz; simp [hz]
  · intro x; by_cases h : x < m <;> simp [h]
  · intro k f v hkf hv ih
    simp only [hkf, hv.isUTerm, termShiftAt_func, func, true_and]
    exact IsSemitermVec.iff.mpr ⟨by simp [hv.isUTerm], fun i hi ↦ by
      rw [nth_termShiftAtVec hv.isUTerm hi]; exact ih i hi⟩

@[simp] lemma IsUTermVec.termShiftAtVec (hv : IsUTermVec L k v) :
    IsUTermVec L k (Bootstrapping.termShiftAtVec L m k v) :=
  ⟨by simp [hv], fun i hi ↦ by rw [nth_termShiftAtVec hv hi]; exact (hv.nth hi).termShiftAt⟩

@[simp] lemma IsSemitermVec.termShiftAtVec (hv : IsSemitermVec L k n v) :
    IsSemitermVec L k n (Bootstrapping.termShiftAtVec L m k v) :=
  IsSemitermVec.iff.mpr
    ⟨by simp [hv.isUTerm], fun i hi ↦ by
      rw [nth_termShiftAtVec hv.isUTerm hi]; exact (hv.nth hi).termShiftAt⟩

lemma termShiftAt_zero (ht : IsUTerm L t) : termShiftAt L 0 t = termShift L t := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z; simp
  · intro x; simp
  · intro k f v hf hv ih
    rw [termShiftAt_func hf hv, termShift_func hf hv]
    simp only [qqFunc_inj, true_and]
    apply nth_ext' k (by simp [hv]) (by simp [hv])
    intro i hi
    rw [nth_termShiftAtVec hv hi, nth_termShiftVec hv hi, ih i hi]

lemma termShiftAtVec_zero (hv : IsUTermVec L k v) :
    termShiftAtVec L 0 k v = termShiftVec L k v := by
  apply nth_ext' k (by simp [hv]) (by simp [hv])
  intro i hi
  rw [nth_termShiftAtVec hv hi, nth_termShiftVec hv hi, termShiftAt_zero (hv.nth hi)]

lemma termShiftAt_succ_termShift (ht : IsUTerm L t) :
    termShiftAt L (m + 1) (termShift L t) = termShift L (termShiftAt L m t) := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z; simp
  · intro x; by_cases h : x < m <;> simp [h]
  · intro k f v hf hv ih
    rw [termShift_func hf hv, termShiftAt_func hf hv.termShiftVec,
      termShiftAt_func hf hv, termShift_func hf hv.termShiftAtVec]
    simp only [qqFunc_inj, true_and]
    apply nth_ext' k (by simp [hv.termShiftVec]) (by simp [hv.termShiftAtVec])
    intro i hi
    rw [nth_termShiftAtVec hv.termShiftVec hi, nth_termShiftVec hv hi,
      nth_termShiftVec hv.termShiftAtVec hi, nth_termShiftAtVec hv hi, ih i hi]

lemma termShiftAtVec_succ_termShiftVec (hv : IsUTermVec L k v) :
    termShiftAtVec L (m + 1) k (termShiftVec L k v) =
      termShiftVec L k (termShiftAtVec L m k v) := by
  apply nth_ext' k (by simp [hv.termShiftVec]) (by simp [hv.termShiftAtVec])
  intro i hi
  rw [nth_termShiftAtVec hv.termShiftVec hi, nth_termShiftVec hv hi,
    nth_termShiftVec hv.termShiftAtVec hi, nth_termShiftAtVec hv hi,
    termShiftAt_succ_termShift (hv.nth hi)]

lemma termShiftAt_termBShift (ht : IsUTerm L t) :
    termShiftAt L m (termBShift L t) = termBShift L (termShiftAt L m t) := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z; simp
  · intro x; by_cases h : x < m <;> simp [h]
  · intro k f v hf hv ih
    rw [termBShift_func hf hv, termShiftAt_func hf hv.termBShiftVec,
      termShiftAt_func hf hv, termBShift_func hf hv.termShiftAtVec]
    simp only [qqFunc_inj, true_and]
    apply nth_ext' k (by simp [hv.termBShiftVec]) (by simp [hv.termShiftAtVec])
    intro i hi
    rw [nth_termShiftAtVec hv.termBShiftVec hi, nth_termBShiftVec hv hi,
      nth_termBShiftVec hv.termShiftAtVec hi, nth_termShiftAtVec hv hi, ih i hi]

lemma termShiftAt_qVec (hw : IsSemitermVec L n k w) :
    termShiftAtVec L m (n + 1) (qVec L w) = qVec L (termShiftAtVec L m n w) := by
  apply nth_ext' (n + 1)
    (by rw [len_termShiftAtVec hw.qVec.isUTerm])
    (by rw [len_qVec hw.termShiftAtVec.isUTerm])
  intro i hi
  rw [nth_termShiftAtVec hw.qVec.isUTerm hi]
  unfold qVec
  rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
  · simp
  · rcases hw.lh
    rw [nth_adjoin_succ, nth_adjoin_succ,
      nth_termBShiftVec hw.isUTerm (by simpa using hi),
      nth_termBShiftVec (by simp [hw.isUTerm]) (by simpa [hw.isUTerm] using hi),
      nth_termShiftAtVec hw.isUTerm (by simpa using hi),
      termShiftAt_termBShift (hw.isUTerm.nth (by simpa using hi))]

lemma termShiftAt_termSubst (ht : IsSemiterm L n t) (hw : IsSemitermVec L n k w) :
    termShiftAt L m (termSubst L w t) =
      termSubst L (termShiftAtVec L m n w) (termShiftAt L m t) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z hz; simp [nth_termShiftAtVec hw.isUTerm hz]
  · intro x; by_cases h : x < m <;> simp [h]
  · intro l f v hf hv ih
    rw [termSubst_func hf hv.isUTerm,
      termShiftAt_func hf (hw.termSubstVec hv).isUTerm,
      termShiftAt_func hf hv.isUTerm,
      termSubst_func hf hv.termShiftAtVec.isUTerm]
    simp only [qqFunc_inj, true_and]
    apply nth_ext' l
      (by rw [len_termShiftAtVec (hw.termSubstVec hv).isUTerm])
      (by rw [len_termSubstVec hv.termShiftAtVec.isUTerm])
    intro i hi
    rw [nth_termShiftAtVec (hw.termSubstVec hv).isUTerm hi,
      nth_termSubstVec hv.isUTerm hi,
      nth_termSubstVec hv.termShiftAtVec.isUTerm hi,
      nth_termShiftAtVec hv.isUTerm hi, ih i hi]

variable {x y : V}

private lemma shiftAt_fvar_inj
    (h : termShiftAt L m ^&x = termShiftAt L m ^&y) : ^&x = ^&y := by
  by_cases hx : x < m <;> by_cases hy : y < m <;>
    simp only [termShiftAt_fvar, hx, hy, ↓reduceIte, qqFvar_inj] at h ⊢
  · exact h
  · exact absurd (lt_trans (by simp : y < y + 1) (h ▸ hx)) hy
  · exact absurd (lt_trans (by simp : x < x + 1) (h.symm ▸ hy)) hx
  · exact add_right_cancel h

lemma termShiftAt_inj (ht₁ : IsUTerm L t₁) (ht₂ : IsUTerm L t₂)
    (heq : termShiftAt L m t₁ = termShiftAt L m t₂) : t₁ = t₂ := by
  revert t₂
  apply IsUTerm.induction 𝚷
    (P := fun t ↦ ∀ u, IsUTerm L u → termShiftAt L m t = termShiftAt L m u → t = u)
    ?_ ?_ ?_ ?_ t₁ ht₁
  · definability
  · intro z t₂ ht₂ heq
    rcases IsUTerm.case_iff.mp ht₂ with ⟨z', rfl⟩ | ⟨x', rfl⟩ | ⟨k', f', v', hf', hv', rfl⟩
    · simpa using heq
    · simp only [termShiftAt_bvar, termShiftAt_fvar] at heq
      split at heq <;> simp [qqBvar, qqFvar] at heq
    · rw [termShiftAt_bvar, termShiftAt_func hf' hv'] at heq
      simp [qqBvar, qqFunc] at heq
  · intro x t₂ ht₂ heq
    rcases IsUTerm.case_iff.mp ht₂ with ⟨z', rfl⟩ | ⟨x', rfl⟩ | ⟨k', f', v', hf', hv', rfl⟩
    · rw [termShiftAt_fvar, termShiftAt_bvar] at heq
      split at heq <;> simp [qqBvar, qqFvar] at heq
    · exact shiftAt_fvar_inj heq
    · rw [termShiftAt_fvar, termShiftAt_func hf' hv'] at heq
      split at heq <;> simp [qqFvar, qqFunc] at heq
  · intro k f v hf hv ih t₂ ht₂ heq
    rcases IsUTerm.case_iff.mp ht₂ with ⟨z', rfl⟩ | ⟨x', rfl⟩ | ⟨k', f', v', hf', hv', rfl⟩
    · rw [termShiftAt_func hf hv, termShiftAt_bvar] at heq
      simp [qqBvar, qqFunc] at heq
    · rw [termShiftAt_func hf hv, termShiftAt_fvar] at heq
      split at heq <;> simp [qqFvar, qqFunc] at heq
    · simp only [termShiftAt_func hf hv, termShiftAt_func hf' hv', qqFunc_inj] at heq
      obtain ⟨rfl, rfl, h⟩ := heq
      congr 1
      apply nth_ext' k hv.lh.symm hv'.lh.symm
      intro i hi
      apply ih i hi _ (hv'.nth hi)
      rw [← nth_termShiftAtVec hv hi, ← nth_termShiftAtVec hv' hi, h]

lemma termShiftAtVec_inj (hv₁ : IsUTermVec L k v₁) (hv₂ : IsUTermVec L k v₂)
    (heq : termShiftAtVec L m k v₁ = termShiftAtVec L m k v₂) : v₁ = v₂ := by
  apply nth_ext' k hv₁.lh.symm hv₂.lh.symm
  intro i hi
  have hni : (termShiftAtVec L m k v₁).[i] = (termShiftAtVec L m k v₂).[i] := by rw [heq]
  rw [nth_termShiftAtVec hv₁ hi, nth_termShiftAtVec hv₂ hi] at hni
  exact termShiftAt_inj (hv₁.nth hi) (hv₂.nth hi) hni

lemma termShift_inj (ht₁ : IsUTerm L t₁) (ht₂ : IsUTerm L t₂)
    (heq : termShift L t₁ = termShift L t₂) : t₁ = t₂ :=
  termShiftAt_inj (m := 0) ht₁ ht₂ (by rwa [termShiftAt_zero ht₁, termShiftAt_zero ht₂])

lemma termShiftVec_inj (hv₁ : IsUTermVec L k v₁) (hv₂ : IsUTermVec L k v₂)
    (heq : termShiftVec L k v₁ = termShiftVec L k v₂) : v₁ = v₂ :=
  termShiftAtVec_inj (m := 0) hv₁ hv₂ (by rwa [termShiftAtVec_zero hv₁, termShiftAtVec_zero hv₂])

end termShiftAt

/-! ### Formula shifting above a threshold -/

section shiftAt

namespace ShiftAt

variable (L)

noncomputable def blueprint : UformulaRec1.Blueprint where
  rel := .mkSigma
    “y param k R v. ∃ v', !(termShiftAtVecGraph L) v' param k v ∧ !qqRelDef y k R v'”
  nrel := .mkSigma
    “y param k R v. ∃ v', !(termShiftAtVecGraph L) v' param k v ∧ !qqNRelDef y k R v'”
  verum := .mkSigma “y param. !qqVerumDef y”
  falsum := .mkSigma “y param. !qqFalsumDef y”
  and := .mkSigma “y param p₁ p₂ y₁ y₂. !qqAndDef y y₁ y₂”
  or := .mkSigma “y param p₁ p₂ y₁ y₂. !qqOrDef y y₁ y₂”
  all := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqAllDef y y₁”
  exs := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqExsDef y y₁”

noncomputable def construction : UformulaRec1.Construction V (blueprint L) where
  rel m := fun k R v ↦ ^rel k R (termShiftAtVec L m k v)
  nrel m := fun k R v ↦ ^nrel k R (termShiftAtVec L m k v)
  verum {_} := ^⊤
  falsum {_} := ^⊥
  and {_} := fun _ _ y₁ y₂ ↦ y₁ ^⋏ y₂
  or {_} := fun _ _ y₁ y₂ ↦ y₁ ^⋎ y₂
  all {_} := fun _ ys ↦ ^∀ ys.[0]
  exs {_} := fun _ ys ↦ ^∃ ys.[0]
  rel_defined := .mk fun v ↦ by simp [blueprint]
  nrel_defined := .mk fun v ↦ by simp [blueprint]
  verum_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end ShiftAt

open ShiftAt

variable (L)

noncomputable def shiftAt (m p : V) : V := (construction L).result L m p

noncomputable def shiftAtGraph : 𝚺ᴬ₁.Semisentence 3 := blueprint L |>.result L

variable {L} {m k R v p q n w t p₁ p₂ : V}

section

instance shiftAt.defined : 𝚺ᴬ₁-Function₂[V] shiftAt L via shiftAtGraph L := .mk fun v ↦ by
  simpa [shiftAtGraph, shiftAt] using! (construction L).result_defined.defined v

instance shiftAt.definable : 𝚺ᴬ₁-Function₂[V] shiftAt L := shiftAt.defined.to_definable

instance shiftAt.definable' (Γ k) : Γᴬ_[k + 1]-Function₂[V] shiftAt L :=
  shiftAt.definable.of_sigmaOne

end

@[simp] lemma shiftAt_rel (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    shiftAt L m (^rel k R v) = ^rel k R (termShiftAtVec L m k v) := by
  simp [shiftAt, hR, hv, construction]

@[simp] lemma shiftAt_nrel (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    shiftAt L m (^nrel k R v) = ^nrel k R (termShiftAtVec L m k v) := by
  simp [shiftAt, hR, hv, construction]

@[simp] lemma shiftAt_verum (m : V) : shiftAt L m (^⊤ : V) = ^⊤ := by
  simp [shiftAt, construction]

@[simp] lemma shiftAt_falsum (m : V) : shiftAt L m (^⊥ : V) = ^⊥ := by
  simp [shiftAt, construction]

@[simp] lemma shiftAt_and (hp : IsUFormula L p) (hq : IsUFormula L q) :
    shiftAt L m (p ^⋏ q) = shiftAt L m p ^⋏ shiftAt L m q := by
  simp [shiftAt, hp, hq, construction]

@[simp] lemma shiftAt_or (hp : IsUFormula L p) (hq : IsUFormula L q) :
    shiftAt L m (p ^⋎ q) = shiftAt L m p ^⋎ shiftAt L m q := by
  simp [shiftAt, hp, hq, construction]

@[simp] lemma shiftAt_all (hp : IsUFormula L p) :
    shiftAt L m (^∀ p) = ^∀ (shiftAt L m p) := by
  simp [shiftAt, hp, construction]

@[simp] lemma shiftAt_exs (hp : IsUFormula L p) :
    shiftAt L m (^∃ p) = ^∃ (shiftAt L m p) := by
  simp [shiftAt, hp, construction]

lemma IsUFormula.shiftAt :
    IsUFormula L p → IsUFormula L (Bootstrapping.shiftAt L m p) := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · definability
  · intro k r v hr hv; simp [hr, hv]
  · intro k r v hr hv; simp [hr, hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq; simp [hp, hq, ihp, ihq]
  · intro p q hp hq ihp ihq; simp [hp, hq, ihp, ihq]
  · intro p hp ihp; simp [hp, ihp]
  · intro p hp ihp; simp [hp, ihp]

lemma IsSemiformula.shiftAt :
    IsSemiformula L n p → IsSemiformula L n (Bootstrapping.shiftAt L m p) := by
  apply IsSemiformula.sigma1_structural_induction
  · definability
  · intro n k r v hr hv; simp [hr, hv.isUTerm, hv.termShiftAtVec]
  · intro n k r v hr hv; simp [hr, hv.isUTerm, hv.termShiftAtVec]
  · simp
  · simp
  · intro n p q hp hq ihp ihq; simp [hp.isUFormula, hq.isUFormula, ihp, ihq]
  · intro n p q hp hq ihp ihq; simp [hp.isUFormula, hq.isUFormula, ihp, ihq]
  · intro n p hp ihp; simp [hp.isUFormula, ihp]
  · intro n p hp ihp; simp [hp.isUFormula, ihp]

lemma shiftAt_zero : IsUFormula L p → shiftAt L 0 p = shift L p := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · definability
  · intro k r v hr hv; simp [hr, hv, termShiftAtVec_zero hv]
  · intro k r v hr hv; simp [hr, hv, termShiftAtVec_zero hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq; simp [hp, hq, ihp, ihq]
  · intro p q hp hq ihp ihq; simp [hp, hq, ihp, ihq]
  · intro p hp ihp; simp [hp, ihp]
  · intro p hp ihp; simp [hp, ihp]

lemma shiftAt_neg (hp : IsUFormula L p) :
    shiftAt L m (neg L p) = neg L (shiftAt L m p) := by
  revert hp
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · definability
  · intro k R v hR hv; simp [hR, hv, hv.termShiftAtVec]
  · intro k R v hR hv; simp [hR, hv, hv.termShiftAtVec]
  · simp
  · simp
  · intro p q hp hq ihp ihq; simp [hp, hq, hp.shiftAt, hq.shiftAt, ihp, ihq]
  · intro p q hp hq ihp ihq; simp [hp, hq, hp.shiftAt, hq.shiftAt, ihp, ihq]
  · intro p hp ih; simp [hp, hp.shiftAt, ih]
  · intro p hp ih; simp [hp, hp.shiftAt, ih]

lemma shiftAt_succ_shift :
    IsUFormula L p → shiftAt L (m + 1) (shift L p) = shift L (shiftAt L m p) := by
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · definability
  · intro k r v hr hv
    simp [hr, hv, hv.termShiftVec, hv.termShiftAtVec, termShiftAtVec_succ_termShiftVec hv]
  · intro k r v hr hv
    simp [hr, hv, hv.termShiftVec, hv.termShiftAtVec, termShiftAtVec_succ_termShiftVec hv]
  · simp
  · simp
  · intro p q hp hq ihp ihq; simp [hp, hq, hp.shift, hq.shift, hp.shiftAt, hq.shiftAt, ihp, ihq]
  · intro p q hp hq ihp ihq; simp [hp, hq, hp.shift, hq.shift, hp.shiftAt, hq.shiftAt, ihp, ihq]
  · intro p hp ih; simp [hp, hp.shift, hp.shiftAt, ih]
  · intro p hp ih; simp [hp, hp.shift, hp.shiftAt, ih]

variable {l : V}

lemma termShiftAtVec_termSubstVec (hv : IsSemitermVec L l n v)
    (hw : IsSemitermVec L n k w) :
    termShiftAtVec L m l (termSubstVec L l w v) =
      termSubstVec L l (termShiftAtVec L m n w) (termShiftAtVec L m l v) := by
  apply nth_ext' l (by rw [len_termShiftAtVec (hw.termSubstVec hv).isUTerm])
    (by rw [len_termSubstVec hv.termShiftAtVec.isUTerm])
  intro i hi
  rw [nth_termShiftAtVec (hw.termSubstVec hv).isUTerm hi,
    nth_termSubstVec hv.isUTerm hi, nth_termSubstVec hv.termShiftAtVec.isUTerm hi,
    nth_termShiftAtVec hv.isUTerm hi, termShiftAt_termSubst (hv.nth hi) hw]

lemma shiftAt_subst (hp : IsSemiformula L n p) :
    IsSemitermVec L n k w →
    shiftAt L m (subst L w p) = subst L (termShiftAtVec L m n w) (shiftAt L m p) := by
  revert k w
  apply IsSemiformula.pi1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n l R v hR hv k w hw
    simp [hR, hv.isUTerm, (hw.termSubstVec hv).isUTerm, hv.termShiftAtVec.isUTerm,
      termShiftAtVec_termSubstVec hv hw]
  · intro n l R v hR hv k w hw
    simp [hR, hv.isUTerm, (hw.termSubstVec hv).isUTerm, hv.termShiftAtVec.isUTerm,
      termShiftAtVec_termSubstVec hv hw]
  · intros; simp
  · intros; simp
  · intro n p q hp hq ihp ihq k w hw
    rw [substs_and hp.isUFormula hq.isUFormula,
      shiftAt_and (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      shiftAt_and hp.isUFormula hq.isUFormula,
      substs_and hp.shiftAt.isUFormula hq.shiftAt.isUFormula,
      ihp hw, ihq hw]
  · intro n p q hp hq ihp ihq k w hw
    rw [substs_or hp.isUFormula hq.isUFormula,
      shiftAt_or (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      shiftAt_or hp.isUFormula hq.isUFormula,
      substs_or hp.shiftAt.isUFormula hq.shiftAt.isUFormula,
      ihp hw, ihq hw]
  · intro n p hp ih k w hw
    rw [substs_all hp.isUFormula, shiftAt_all (hp.subst hw.qVec).isUFormula,
      shiftAt_all hp.isUFormula, substs_all hp.shiftAt.isUFormula,
      ih hw.qVec, termShiftAt_qVec hw]
  · intro n p hp ih k w hw
    rw [substs_ex hp.isUFormula, shiftAt_exs (hp.subst hw.qVec).isUFormula,
      shiftAt_exs hp.isUFormula, substs_ex hp.shiftAt.isUFormula,
      ih hw.qVec, termShiftAt_qVec hw]

lemma shiftAt_substs1 (hp : IsSemiformula L 1 p) (ht : IsSemiterm L k t) :
    shiftAt L m (substs1 L t p) = substs1 L (termShiftAt L m t) (shiftAt L m p) := by
  simpa [substs1, termShiftAtVec_cons₁ ht.isUTerm] using
    shiftAt_subst (m := m) hp (IsSemitermVec.singleton.mpr ht)

lemma shiftAt_succ_free (hp : IsSemiformula L 1 p) :
    shiftAt L (m + 1) (free L p) = free L (shiftAt L m p) := by
  simp only [free]
  rw [shiftAt_substs1 (k := 0) hp.shift (by simp), shiftAt_succ_shift hp.isUFormula]
  simp

lemma shiftAt_inj (hp₁ : IsUFormula L p₁) (hp₂ : IsUFormula L p₂)
    (heq : shiftAt L m p₁ = shiftAt L m p₂) : p₁ = p₂ := by
  revert p₂
  revert hp₁
  apply IsUFormula.ISigma1.pi1_succ_induction
    (P := fun p ↦ ∀ q, IsUFormula L q → shiftAt L m p = shiftAt L m q → p = q)
  · definability
  case' hrel | hnrel => intro k r v hr hv
  case' hand | hor => intro p q hp hq ihp ihq
  case' hall | hexs => intro p hp ih
  all_goals
    intro p₂ hp₂ heq
    rcases IsUFormula.case_iff.mp hp₂ with
      ⟨k', r', v', hr', hv', rfl⟩ | ⟨k', r', v', hr', hv', rfl⟩ | rfl | rfl |
      ⟨p', q', hp', hq', rfl⟩ | ⟨p', q', hp', hq', rfl⟩ | ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
    all_goals try rfl
    all_goals
      simp (disch := assumption) only [shiftAt_rel, shiftAt_nrel, shiftAt_verum, shiftAt_falsum,
        shiftAt_and, shiftAt_or, shiftAt_all, shiftAt_exs] at heq
      first
      | simp only [qqRel_inj, qqNRel_inj, qqAnd_inj, qqOr_inj, qqAll_inj, qqExs_inj] at heq
      | simp [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at heq
  all_goals
    first
    | rw [ih p' hp' heq]
    | rw [ihp p' hp' heq.1, ihq q' hq' heq.2]
    | obtain ⟨rfl, rfl, h⟩ := heq
      rw [termShiftAtVec_inj hv hv' h]

lemma shift_inj (hp₁ : IsUFormula L p₁) (hp₂ : IsUFormula L p₂)
    (heq : shift L p₁ = shift L p₂) : p₁ = p₂ :=
  shiftAt_inj (m := 0) hp₁ hp₂ (by rwa [shiftAt_zero hp₁, shiftAt_zero hp₂])

end shiftAt

/-! ### Closed sentences (`shift L p = p`) -/

section sentence

variable (L)

def IsSentence (p : V) : Prop := IsFormula L p ∧ shift L p = p

noncomputable def isSentence : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “p. !(isSemiformula L).sigma 0 p ∧ !(shiftGraph L) p p”)
  (.mkPi “p. !(isSemiformula L).pi 0 p ∧ ∀ q, !(shiftGraph L) q p → q = p”)

variable {L}

namespace IsSentence

variable {p : V}

instance defined : 𝚫ᴬ₁-Predicate[V] IsSentence L via isSentence L := .mk
  ⟨fun v ↦ by simp [isSentence, eq_comm], fun v ↦ by simp [isSentence, IsSentence, eq_comm]⟩

instance definable : 𝚫ᴬ₁-Predicate[V] IsSentence L := defined.to_definable

instance definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Predicate[V] IsSentence L :=
  .of_deltaOne definable

lemma isFormula (h : IsSentence L p) : IsFormula L p := h.1

lemma shift_eq (h : IsSentence L p) : shift L p = p := h.2

@[simp] lemma neg_iff : IsSentence L (neg L p) ↔ IsSentence L p := by
  constructor
  · intro h
    have hp : IsFormula L p := IsSemiformula.neg_iff.mp h.1
    have hshift : neg L (shift L p) = neg L p := by
      simpa [shift_neg hp] using h.2
    exact ⟨hp, (neg_inj_iff hp.shift.isUFormula hp.isUFormula).mp hshift⟩
  · intro h
    exact ⟨by simp [h.1], by rw [shift_neg h.1, h.2]⟩

end IsSentence

end sentence

end FFL.FirstOrder.Arithmetic.Bootstrapping
