module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.General

/-!
# The Tarski conditions and disquotation over `𝗣𝗔⁻`

The finite theory `tarski` of Tarski conditions for $\Delta_0$ satisfaction, provable in `𝗜𝚺₁`.
In a model of `𝗣𝗔⁻ ∪ tarski`, the partial satisfaction `prenexSatisfied Γ s` holds
of the code of a prenex formula with a $\Delta_0$ matrix exactly when the formula holds.

## References

- [HP98]
-/

@[expose] public section

open FFL.FirstOrder.Bounding (HierarchySymbol)
open FFL.FirstOrder.Bounding.HierarchySymbol.Semiformula (on_iff₂ on_iff₃)

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## The Tarski conditions -/

namespace Tarski

noncomputable def boundedSatisfiedVerum : ArithmeticSentence :=
  “∀ z e, !qqVerumDef.val z → !boundedSatisfied.val e z”

noncomputable def boundedSatisfiedFalsum : ArithmeticSentence :=
  “∀ z e, !qqFalsumDef.val z → ¬!boundedSatisfied.val e z”

noncomputable def boundedSatisfiedEq : ArithmeticSentence :=
  “∀ t u z e vt vu, !(isUTerm ℒₒᵣ).val t → !(isUTerm ℒₒᵣ).val u →
    !qqEQDef.val z t u → !termValGraph.val vt e t → !termValGraph.val vu e u →
    (!boundedSatisfied.val e z ↔ vt = vu)”

noncomputable def boundedSatisfiedNeq : ArithmeticSentence :=
  “∀ t u z e vt vu, !(isUTerm ℒₒᵣ).val t → !(isUTerm ℒₒᵣ).val u →
    !qqNEQDef.val z t u → !termValGraph.val vt e t → !termValGraph.val vu e u →
    (!boundedSatisfied.val e z ↔ vt ≠ vu)”

noncomputable def boundedSatisfiedLt : ArithmeticSentence :=
  “∀ t u z e vt vu, !(isUTerm ℒₒᵣ).val t → !(isUTerm ℒₒᵣ).val u →
    !qqLTDef.val z t u → !termValGraph.val vt e t → !termValGraph.val vu e u →
    (!boundedSatisfied.val e z ↔ vt < vu)”

noncomputable def boundedSatisfiedNlt : ArithmeticSentence :=
  “∀ t u z e vt vu, !(isUTerm ℒₒᵣ).val t → !(isUTerm ℒₒᵣ).val u →
    !qqNLTDef.val z t u → !termValGraph.val vt e t → !termValGraph.val vu e u →
    (!boundedSatisfied.val e z ↔ ¬(vt < vu))”

noncomputable def boundedSatisfiedAnd : ArithmeticSentence := “∀ p q z e, !qqAndDef.val z p q →
    (!boundedSatisfied.val e z ↔ !boundedSatisfied.val e p ∧ !boundedSatisfied.val e q)”

noncomputable def boundedSatisfiedOr : ArithmeticSentence :=
  “∀ p q z e, !isBounded.val p → !(isUFormula ℒₒᵣ).val p → !isBounded.val q →
    !(isUFormula ℒₒᵣ).val q → !qqOrDef.val z p q →
    (!boundedSatisfied.val e z ↔ !boundedSatisfied.val e p ∨ !boundedSatisfied.val e q)”

noncomputable def boundedSatisfiedBall : ArithmeticSentence :=
  “∀ t u q z e v, !(isUTerm ℒₒᵣ).val t → !isBounded.val q → !(isUFormula ℒₒᵣ).val q →
    !(termBShiftGraph ℒₒᵣ).val u t →
    !qqBallDef.val z u q → !termValGraph.val v e t →
    (!boundedSatisfied.val e z ↔ ∀ x < v, ∀ e', !adjoinDef.val e' x e →
      !boundedSatisfied.val e' q)”

noncomputable def boundedSatisfiedBex : ArithmeticSentence :=
  “∀ t u q z e v, !(isUTerm ℒₒᵣ).val t → !(termBShiftGraph ℒₒᵣ).val u t →
    !qqBexDef.val z u q → !termValGraph.val v e t →
    (!boundedSatisfied.val e z ↔ ∃ x < v, ∃ e', !adjoinDef.val e' x e ∧
      !boundedSatisfied.val e' q)”

noncomputable def termValBvar : ArithmeticSentence :=
  “∀ e z t v, !qqBvarDef.val t z → (!termValGraph.val v e t ↔ !nthDef.val v e z)”

noncomputable def termValZero : ArithmeticSentence :=
  “∀ e v, !termValGraph.val v e ↑Arithmetic.zero ↔ v = 0”

noncomputable def termValOne : ArithmeticSentence :=
  “∀ e v, !termValGraph.val v e ↑Arithmetic.one ↔ v = 1”

noncomputable def termValAdd : ArithmeticSentence :=
  “∀ e t u s vt vu v, !(isUTerm ℒₒᵣ).val t → !(isUTerm ℒₒᵣ).val u →
    !Arithmetic.qqAddGraph.val s t u → !termValGraph.val vt e t →
    !termValGraph.val vu e u →
    (!termValGraph.val v e s ↔ v = vt + vu)”

noncomputable def termValMul : ArithmeticSentence :=
  “∀ e t u s vt vu v, !(isUTerm ℒₒᵣ).val t → !(isUTerm ℒₒᵣ).val u →
    !Arithmetic.qqMulGraph.val s t u → !termValGraph.val vt e t →
    !termValGraph.val vu e u →
    (!termValGraph.val v e s ↔ v = vt * vu)”

noncomputable def adjoinTotal : ArithmeticSentence := “∀ x v, ∃ e, !adjoinDef.val e x v”

noncomputable def nthAdjoinZero : ArithmeticSentence :=
  “∀ x v e y, !adjoinDef.val e x v → (!nthDef.val y e 0 ↔ y = x)”

noncomputable def nthAdjoinSucc : ArithmeticSentence := “∀ x v e i y, !adjoinDef.val e x v →
    (!nthDef.val y e (i + 1) ↔ !nthDef.val y v i)”

noncomputable def boundedSatisfiedProper : ArithmeticSentence :=
  “∀ z e, !boundedSatisfied.sigma.val e z ↔ !boundedSatisfied.pi.val e z”

end Tarski

open Bootstrapping.Tarski in
noncomputable def tarski : ArithmeticTheory := {
  boundedSatisfiedVerum,
  boundedSatisfiedFalsum,
  boundedSatisfiedEq,
  boundedSatisfiedNeq,
  boundedSatisfiedLt,
  boundedSatisfiedNlt,
  boundedSatisfiedAnd,
  boundedSatisfiedOr,
  boundedSatisfiedBall,
  boundedSatisfiedBex,
  boundedSatisfiedProper,
  termValBvar,
  termValZero,
  termValOne,
  termValAdd,
  termValMul,
  adjoinTotal,
  nthAdjoinZero,
  nthAdjoinSucc
}

lemma tarski_finite : tarski.Finite := by simp [tarski]

/-! ## `𝗜𝚺₁` proves the Tarski conditions -/

open Bootstrapping.Tarski in
instance models_tarski {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    V↓[ℒₒᵣ] ⊧* tarski := by
  simp_all [tarski, models_iff, boundedSatisfiedVerum, boundedSatisfiedFalsum,
    boundedSatisfiedEq, boundedSatisfiedNeq, boundedSatisfiedLt, boundedSatisfiedNlt,
    boundedSatisfiedAnd, boundedSatisfiedOr, boundedSatisfiedBall, boundedSatisfiedBex,
    boundedSatisfiedProper, termValBvar, termValZero, termValOne, termValAdd, termValMul,
    adjoinTotal, nthAdjoinZero, nthAdjoinSucc, numeral_eq_natCast];

theorem _root_.FFL.FirstOrder.Arithmetic.ISigma1.provable_tarski : 𝗜𝚺₁ ⊢* tarski :=
  fun {_} hσ ↦ Arithmetic.complete.{0} _ _ fun _ _ _ ↦ Semantics.ModelsSet.models _ hσ

/-! ## The Tarski conditions in models of `tarski` -/

namespace Tarski

variable {V : Type*} [ORingStructure V] {z e t u p q x v y i w vt vu : V}

lemma prenexSatisfied_sigma_zero_iff :
    (prenexSatisfied 𝚺 0)⟬_⟭ e p ↔ ∃ x e', adjoinDef⟬_⟭ e' x e ∧ boundedSatisfied⟬_⟭ e' p := by
  simp [prenexSatisfied, HierarchySymbol.Semiformula.val_sigma];

lemma prenexSatisfied_sigma_succ_iff (s : ℕ) :
    (prenexSatisfied 𝚺 (s + 1))⟬_⟭ e p ↔
      ∃ x e', adjoinDef⟬_⟭ e' x e ∧ (prenexSatisfied 𝚷 s)⟬_⟭ e' p := by
  simp only [on_iff₂, on_iff₃];
  simp [prenexSatisfied];

lemma prenexSatisfied_pi_succ_iff (s : ℕ) :
    (prenexSatisfied 𝚷 (s + 1))⟬_⟭ e p ↔
      ∀ x e', adjoinDef⟬_⟭ e' x e → (prenexSatisfied 𝚺 s)⟬_⟭ e' p := by
  simp only [on_iff₂, on_iff₃];
  simp [prenexSatisfied];

variable [V↓[ℒₒᵣ] ⊧* tarski]

attribute [local simp] models_iff

variable (V) in
private lemma models_of_mem (σ : ArithmeticSentence) (hσ : σ ∈ tarski := by simp [tarski]) :
    V↓[ℒₒᵣ] ⊧ σ :=
  Semantics.ModelsSet.models _ hσ

lemma boundedSatisfied_verum (hz : qqVerumDef⟬_⟭ z) : boundedSatisfied⟬_⟭ e z := by
  have h := models_of_mem V boundedSatisfiedVerum;
  simp_all [boundedSatisfiedVerum];

lemma not_boundedSatisfied_falsum (hz : qqFalsumDef⟬_⟭ z) : ¬boundedSatisfied⟬_⟭ e z := by
  have h := models_of_mem V boundedSatisfiedFalsum;
  simp_all [boundedSatisfiedFalsum];

section

variable (ht : (isUTerm ℒₒᵣ)⟬_⟭ t) (hu : (isUTerm ℒₒᵣ)⟬_⟭ u)
  (hvt : termValGraph⟬_⟭ vt e t) (hvu : termValGraph⟬_⟭ vu e u)
include ht hu hvt hvu

lemma boundedSatisfied_eq_iff (hz : qqEQDef⟬_⟭ z t u) : boundedSatisfied⟬_⟭ e z ↔ vt = vu := by
  have h := models_of_mem V boundedSatisfiedEq;
  simp_all [boundedSatisfiedEq];
  simpa using h t u z e vt vu ht hu hz hvt hvu;

lemma boundedSatisfied_neq_iff (hz : qqNEQDef⟬_⟭ z t u) : boundedSatisfied⟬_⟭ e z ↔ vt ≠ vu := by
  have h := models_of_mem V boundedSatisfiedNeq;
  simp_all [boundedSatisfiedNeq];
  simpa using h t u z e vt vu ht hu hz hvt hvu;

lemma boundedSatisfied_lt_iff (hz : qqLTDef⟬_⟭ z t u) : boundedSatisfied⟬_⟭ e z ↔ vt < vu := by
  have h := models_of_mem V boundedSatisfiedLt;
  simp_all [boundedSatisfiedLt];
  simpa using h t u z e vt vu ht hu hz hvt hvu;

lemma boundedSatisfied_nlt_iff (hz : qqNLTDef⟬_⟭ z t u) : boundedSatisfied⟬_⟭ e z ↔ ¬(vt < vu) := by
  have h := models_of_mem V boundedSatisfiedNlt;
  simp_all [boundedSatisfiedNlt];
  simpa using h t u z e vt vu ht hu hz hvt hvu;

lemma termVal_add_iff (hw : Arithmetic.qqAddGraph⟬_⟭ w t u) :
    termValGraph⟬_⟭ v e w ↔ v = vt + vu := by
  have h := models_of_mem V termValAdd;
  simp_all [termValAdd];
  simpa using h e t u w vt vu v ht hu hw hvt hvu;

lemma termVal_mul_iff (hw : Arithmetic.qqMulGraph⟬_⟭ w t u) :
    termValGraph⟬_⟭ v e w ↔ v = vt * vu := by
  have h := models_of_mem V termValMul;
  simp_all [termValMul];
  simpa using h e t u w vt vu v ht hu hw hvt hvu;

end

lemma boundedSatisfied_and_iff (hz : qqAndDef⟬_⟭ z p q) :
    boundedSatisfied⟬_⟭ e z ↔ boundedSatisfied⟬_⟭ e p ∧ boundedSatisfied⟬_⟭ e q := by
  have h := models_of_mem V boundedSatisfiedAnd;
  simp_all [boundedSatisfiedAnd];
  simpa using h p q z e hz;

lemma boundedSatisfied_or_iff (hp : isBounded⟬_⟭ p) (hp' : (isUFormula ℒₒᵣ)⟬_⟭ p)
    (hq : isBounded⟬_⟭ q) (hq' : (isUFormula ℒₒᵣ)⟬_⟭ q) (hz : qqOrDef⟬_⟭ z p q) :
    boundedSatisfied⟬_⟭ e z ↔ boundedSatisfied⟬_⟭ e p ∨ boundedSatisfied⟬_⟭ e q := by
  have h := models_of_mem V boundedSatisfiedOr;
  simp_all [boundedSatisfiedOr];
  simpa using h p q z e hp hp' hq hq' hz;

lemma boundedSatisfied_ball_iff (ht : (isUTerm ℒₒᵣ)⟬_⟭ t) (hq : isBounded⟬_⟭ q)
    (hq' : (isUFormula ℒₒᵣ)⟬_⟭ q) (hu : (termBShiftGraph ℒₒᵣ)⟬_⟭ u t) (hz : qqBallDef⟬_⟭ z u q)
    (hv : termValGraph⟬_⟭ v e t) :
    boundedSatisfied⟬_⟭ e z ↔ ∀ x < v, ∀ e', adjoinDef⟬_⟭ e' x e → boundedSatisfied⟬_⟭ e' q := by
  have h := models_of_mem V boundedSatisfiedBall;
  simp_all [boundedSatisfiedBall];
  simpa using h t u q z e v ht hq hq' hu hz hv;

lemma boundedSatisfied_bex_iff (ht : (isUTerm ℒₒᵣ)⟬_⟭ t) (hu : (termBShiftGraph ℒₒᵣ)⟬_⟭ u t)
    (hz : qqBexDef⟬_⟭ z u q) (hv : termValGraph⟬_⟭ v e t) :
    boundedSatisfied⟬_⟭ e z ↔ ∃ x < v, ∃ e', adjoinDef⟬_⟭ e' x e ∧ boundedSatisfied⟬_⟭ e' q := by
  have h := models_of_mem V boundedSatisfiedBex;
  simp_all [boundedSatisfiedBex];
  simpa using h t u q z e v ht hu hz hv;

lemma termVal_bvar_iff (ht : qqBvarDef⟬_⟭ t z) : termValGraph⟬_⟭ v e t ↔ nthDef⟬_⟭ v e z := by
  have h := models_of_mem V termValBvar;
  simp_all [termValBvar];
  simpa using h e z t v ht;

lemma termVal_zero_iff [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : termValGraph⟬_⟭ v e ((𝟎 : ℕ) : V) ↔ v = 0 := by
  have h := models_of_mem V termValZero;
  simp_all [termValZero, numeral_eq_natCast];

lemma termVal_one_iff [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : termValGraph⟬_⟭ v e ((𝟏 : ℕ) : V) ↔ v = 1 := by
  have h := models_of_mem V termValOne;
  simp_all [termValOne, numeral_eq_natCast];

variable (x v) in
lemma exists_adjoin : ∃ e, adjoinDef⟬_⟭ e x v := by
  have h := models_of_mem V adjoinTotal;
  simp_all [adjoinTotal];

lemma nth_adjoin_zero_iff (he : adjoinDef⟬_⟭ e x v) : nthDef⟬_⟭ y e 0 ↔ y = x := by
  have h := models_of_mem V nthAdjoinZero;
  simp_all [nthAdjoinZero];
  simpa using h x v e y he;

lemma nth_adjoin_succ_iff (he : adjoinDef⟬_⟭ e x v) : nthDef⟬_⟭ y e (i + 1) ↔ nthDef⟬_⟭ y v i := by
  have h := models_of_mem V nthAdjoinSucc;
  simp_all [nthAdjoinSucc];
  simpa using h x v e i y he;

lemma prenexSatisfied_pi_zero_iff :
    (prenexSatisfied 𝚷 0)⟬_⟭ e p ↔ ∀ x e', adjoinDef⟬_⟭ e' x e → boundedSatisfied⟬_⟭ e' p := by
  have := models_of_mem V boundedSatisfiedProper;
  simp_all [boundedSatisfiedProper, prenexSatisfied,
    HierarchySymbol.Semiformula.val_sigma];

end Tarski

/-! ## Disquotation in models of `𝗣𝗔⁻ ∪ tarski` -/

section disquotation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

def Codes {m : ℕ} (v : Fin m → V) (ev : V) : Prop :=
  ∀ i : Fin m, nthDef⟬_⟭ (v i) ev (i.val : V)

section

variable {Γ : HierarchySymbol ℬ[<, ℒₒᵣ]}

private lemma natCast_on₁ {φ : Γ.Semisentence 1} {a : ℕ} (h : φ⟬_⟭ a)
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ.val := by simp) : φ⟬_⟭ (a : V) := by
  simpa [Empty.eq_elim] using
    Bounding.sigma_one_upward (natCastEmbedding V) hφ ![a] Empty.elim (by simpa using h)

private lemma natCast_on₂ {φ : Γ.Semisentence 2} {a b : ℕ} (h : φ⟬_⟭ a b)
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ.val := by simp) : φ⟬_⟭ (a : V) (b : V) := by
  simpa [Empty.eq_elim] using
    Bounding.sigma_one_upward (natCastEmbedding V) hφ ![a, b] Empty.elim (by simpa using h)

private lemma natCast_on₃ {φ : Γ.Semisentence 3} {a b c : ℕ} (h : φ⟬_⟭ a b c)
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ.val := by simp) : φ⟬_⟭ (a : V) (b : V) (c : V) := by
  simpa [Empty.eq_elim] using
    Bounding.sigma_one_upward (natCastEmbedding V) hφ ![a, b, c] Empty.elim (by simpa using h)

end

private lemma termBShift_quote_cast {k : ℕ} (t : ClosedSemiterm ℒₒᵣ k) :
    (termBShiftGraph ℒₒᵣ)⟬_⟭ ((termBShift ℒₒᵣ (⌜t⌝ : ℕ) : ℕ) : V) ((⌜t⌝ : ℕ) : V) :=
  natCast_on₂ (by simp)

private lemma uTerm_quote_cast {k : ℕ} (t : ClosedSemiterm ℒₒᵣ k) :
    (isUTerm ℒₒᵣ)⟬_⟭ ((⌜t⌝ : ℕ) : V) := by
  simpa using deltaOne_upward_absolute V (isUTerm ℒₒᵣ) ![⌜t⌝] (by simp)

private lemma uFormula_quote_cast {k : ℕ} (φ : ArithmeticSemisentence k) :
    (isUFormula ℒₒᵣ)⟬_⟭ ((⌜φ⌝ : ℕ) : V) := by
  simpa using deltaOne_upward_absolute V (isUFormula ℒₒᵣ) ![⌜φ⌝] (by simp)

private lemma bounded_quote_cast {k : ℕ} {φ : ArithmeticSemisentence k}
    (h : ℬ[<, ℒₒᵣ].Closure φ) : isBounded⟬_⟭ ((⌜φ⌝ : ℕ) : V) := by
  simpa using deltaOne_upward_absolute V isBounded ![⌜φ⌝]
    (by simpa using (isBounded_quote_iff (V := ℕ) φ).mpr h)

variable [V↓[ℒₒᵣ] ⊧* tarski]

lemma Codes.cons {m : ℕ} {v : Fin m → V} {ev ev' x : V} (h : Codes v ev)
    (hadj : adjoinDef⟬_⟭ ev' x ev) : Codes (x :> v) ev' :=
  fun i ↦ Fin.cases (by simpa using (Tarski.nth_adjoin_zero_iff hadj).mpr rfl)
    (fun j ↦ by simpa using (Tarski.nth_adjoin_succ_iff hadj).mpr (h j)) i

lemma exists_codes : ∀ {m : ℕ} (v : Fin m → V), ∃ ev, Codes v ev
  | 0, _ => ⟨0, fun i ↦ i.elim0⟩
  | _ + 1, v =>
    have ⟨ev, hev⟩ := exists_codes (Matrix.vecTail v)
    have ⟨ev', hadj⟩ := Tarski.exists_adjoin (v 0) ev
    ⟨ev', Matrix.cons_head_tail v ▸ hev.cons hadj⟩

section

variable {m : ℕ} {v : Fin m → V} {ev x : V} {P : V → Prop} {R : (Fin (m + 1) → V) → Prop}
  (hev : Codes v ev) (h : ∀ w e', Codes w e' → (P e' ↔ R w))
include hev h

private lemma forall_adjoin_iff : (∀ e', adjoinDef⟬_⟭ e' x ev → P e') ↔ R (x :> v) := by
  obtain ⟨e', hadj⟩ := Tarski.exists_adjoin x ev;
  grind [Codes.cons];

private lemma exists_adjoin_iff : (∃ e', adjoinDef⟬_⟭ e' x ev ∧ P e') ↔ R (x :> v) := by
  obtain ⟨e', hadj⟩ := Tarski.exists_adjoin x ev;
  grind [Codes.cons];

end

private lemma termVal_quote_cast {k : ℕ} {v : Fin k → V} {ev : V} (hev : Codes v ev)
    (t : ClosedSemiterm ℒₒᵣ k) : termValGraph⟬_⟭ (t.valb v) ev ((⌜t⌝ : ℕ) : V) := by
  induction t with
  | bvar i =>
    exact (Tarski.termVal_bvar_iff (z := ((i : ℕ) : V)) <| natCast_on₂ <| by simp).mpr (hev i);
  | fvar x => exact x.elim;
  | func f w ih =>
    cases f with
    | zero =>
      rw [show (⌜(.func Language.ORing.Func.zero w : ClosedSemiterm ℒₒᵣ k)⌝ : ℕ) = 𝟎 from
        (Arithmetic.coe_zero_eq (V := ℕ)).symm];
      exact Tarski.termVal_zero_iff.mpr rfl;
    | one =>
      rw [show (⌜(.func Language.ORing.Func.one w : ClosedSemiterm ℒₒᵣ k)⌝ : ℕ) = 𝟏 from
        (Arithmetic.coe_one_eq (V := ℕ)).symm];
      exact Tarski.termVal_one_iff.mpr rfl;
    | add =>
      exact (Tarski.termVal_add_iff (uTerm_quote_cast (w 0)) (uTerm_quote_cast (w 1)) (ih 0) (ih 1)
        (natCast_on₃ (by simp; rfl))).mpr rfl;
    | mul =>
      exact (Tarski.termVal_mul_iff (uTerm_quote_cast (w 0)) (uTerm_quote_cast (w 1)) (ih 0) (ih 1)
        (natCast_on₃ (by simp; rfl))).mpr rfl;

private lemma Codes.boundedSatisfied_quote_iff {k : ℕ} {φ : ArithmeticSemisentence k}
    (hφ : ℬ[<, ℒₒᵣ].Closure φ) (v : Fin k → V) (ev : V) (hev : Codes v ev) :
    boundedSatisfied⟬_⟭ ev ((⌜φ⌝ : ℕ) : V) ↔ V ⊧/v φ := by
  induction hφ using Bounding.Closure.arithmetic_induction generalizing ev with
  | verum =>
    exact iff_of_true
      (Tarski.boundedSatisfied_verum <| natCast_on₁ <| by simp [Sentence.quote_verum]) (by simp);
  | falsum =>
    exact iff_of_false
      (Tarski.not_boundedSatisfied_falsum <| natCast_on₁ <| by simp [Sentence.quote_falsum])
      (by simp);
  | eq _ t u =>
    exact (Tarski.boundedSatisfied_eq_iff (uTerm_quote_cast t) (uTerm_quote_cast u)
      (termVal_quote_cast hev t) (termVal_quote_cast hev u)
      (natCast_on₃ (by simp))).trans (by simp);
  | neq _ t u =>
    exact (Tarski.boundedSatisfied_neq_iff (uTerm_quote_cast t) (uTerm_quote_cast u)
      (termVal_quote_cast hev t) (termVal_quote_cast hev u)
      (natCast_on₃ (by simp))).trans (by simp);
  | lt _ t u =>
    exact (Tarski.boundedSatisfied_lt_iff (uTerm_quote_cast t) (uTerm_quote_cast u)
      (termVal_quote_cast hev t) (termVal_quote_cast hev u)
      (natCast_on₃ (by simp))).trans (by simp);
  | nlt _ t u =>
    exact (Tarski.boundedSatisfied_nlt_iff (uTerm_quote_cast t) (uTerm_quote_cast u)
      (termVal_quote_cast hev t) (termVal_quote_cast hev u)
      (natCast_on₃ (by simp))).trans (by simp);
  | and _ φ ψ _ _ ihφ ihψ =>
    simpa using (Tarski.boundedSatisfied_and_iff (natCast_on₃ (by simp))).trans
      (and_congr (ihφ v ev hev) (ihψ v ev hev));
  | or _ φ ψ hφ hψ ihφ ihψ =>
    simpa using (Tarski.boundedSatisfied_or_iff (bounded_quote_cast hφ) (uFormula_quote_cast φ)
      (bounded_quote_cast hψ) (uFormula_quote_cast ψ)
      (natCast_on₃ (by simp))).trans
      (or_congr (ihφ v ev hev) (ihψ v ev hev));
  | ball _ t φ hφ ih =>
    exact (Tarski.boundedSatisfied_ball_iff (uTerm_quote_cast t) (bounded_quote_cast hφ)
      (uFormula_quote_cast φ) (termBShift_quote_cast t)
      (natCast_on₃ (by simpa using quote_ball_sentence (V := ℕ) t φ))
      (termVal_quote_cast hev t)).trans
      ((forall₂_congr fun _ _ ↦ forall_adjoin_iff hev ih).trans (by simp [Function.comp_def]));
  | bex _ t φ hφ ih =>
    exact (Tarski.boundedSatisfied_bex_iff (uTerm_quote_cast t) (termBShift_quote_cast t)
      (natCast_on₃ (by simpa using quote_bex_sentence (V := ℕ) t φ))
      (termVal_quote_cast hev t)).trans
      ((exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_adjoin_iff hev ih).trans
        (by simp [Function.comp_def]));

lemma Codes.prenexSatisfied_quote_iff : ∀ {Γ : Polarity} {s k : ℕ}
    {θ : ArithmeticSemisentence (k + (s + 1))}, ℬ[<, ℒₒᵣ].Closure θ →
    ∀ (v : Fin k → V) (ev : V), Codes v ev →
      ((prenexSatisfied Γ s)⟬_⟭ ev ((⌜θ⌝ : ℕ) : V) ↔ V ⊧/v (θ.toPrenex Γ (s + 1)))
  | 𝚺, 0, _, _, hθ, v, ev, hev => by
    rw [Tarski.prenexSatisfied_sigma_zero_iff];
    exact exists_congr fun x ↦ exists_adjoin_iff hev (Codes.boundedSatisfied_quote_iff hθ);
  | 𝚷, 0, _, _, hθ, v, ev, hev => by
    rw [Tarski.prenexSatisfied_pi_zero_iff];
    exact forall_congr' fun x ↦ forall_adjoin_iff hev (Codes.boundedSatisfied_quote_iff hθ);
  | 𝚺, s + 1, k, θ, hθ, v, ev, hev => by
    have ih := Codes.prenexSatisfied_quote_iff (Γ := 𝚷)
      (closure_cast (Nat.succ_add k (s + 1)).symm hθ);
    rw [Tarski.prenexSatisfied_sigma_succ_iff, quote_cast (Nat.succ_add k (s + 1)).symm] at *;
    simp only [Polarity.quantItr_succ, Polarity.quant_sigma, Semiformula.eval_ex];
    exact exists_congr fun x ↦ exists_adjoin_iff hev ih;
  | 𝚷, s + 1, k, θ, hθ, v, ev, hev => by
    have ih := Codes.prenexSatisfied_quote_iff (Γ := 𝚺)
      (closure_cast (Nat.succ_add k (s + 1)).symm hθ);
    rw [Tarski.prenexSatisfied_pi_succ_iff, quote_cast (Nat.succ_add k (s + 1)).symm] at *;
    simp only [Polarity.quantItr_succ, Polarity.quant_pi, Semiformula.eval_all];
    exact forall_congr' fun x ↦ forall_adjoin_iff hev ih;

end disquotation


end FFL.FirstOrder.Arithmetic.Bootstrapping
