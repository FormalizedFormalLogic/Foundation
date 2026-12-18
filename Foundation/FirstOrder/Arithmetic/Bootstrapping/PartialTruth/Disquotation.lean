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

lemma tarski_finite : tarski.Finite := by
  simp only [tarski, Set.finite_insert, Set.finite_singleton];

/-! ## `𝗜𝚺₁` proves the Tarski conditions -/

open Bootstrapping.Tarski LogicalConnective in
instance models_tarski {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    V↓[ℒₒᵣ] ⊧* tarski where
  models_set := by
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl) <;>
    simp_all only [boundedSatisfiedVerum, boundedSatisfiedFalsum, boundedSatisfiedEq,
      boundedSatisfiedNeq, boundedSatisfiedLt, boundedSatisfiedNlt, boundedSatisfiedAnd,
      boundedSatisfiedOr, boundedSatisfiedBall, boundedSatisfiedBex, boundedSatisfiedProper,
      termValBvar, termValZero, termValOne, termValAdd, termValMul, adjoinTotal, nthAdjoinZero,
      nthAdjoinSucc, models_iff, Semiformula.eval_all, HomClass.map_imply, Semiformula.eval_substs,
      Matrix.comp₁, Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_app_two, Matrix.cons_app_three, Matrix.cons_app_four, Matrix.cons_app_five,
      Matrix.cons_app_six, Matrix.cons_val_fin_one, Fin.Fin1.eq_one, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, HierarchySymbol.Defined.iff, Matrix.comp₂, Prop.arrow_eq,
      BoundedSatisfied.verum, implies_true, HomClass.map_neg, Prop.neg_eq, BoundedSatisfied.falsum,
      not_false_eq_true, Matrix.comp₃, HomClass.map_iff, Semiformula.eval_operator,
      Tarski.Structure.eq_iff_eq, Prop.iff_eq, BoundedSatisfied.eq_iff, BoundedSatisfied.neq_iff,
      ne_eq, Tarski.Structure.lt_iff_lt, BoundedSatisfied.lt_iff, not_lt, BoundedSatisfied.nlt_iff,
      HomClass.map_and, Prop.and_eq, BoundedSatisfied.and_iff, HomClass.map_or, Prop.or_eq,
      BoundedSatisfied.or_iff, Semiformula.eval_ballLT, forall_eq, BoundedSatisfied.ball_iff,
      Semiformula.eval_bexsLT, Semiformula.eval_ex, exists_eq_left, BoundedSatisfied.bex_iff,
      HierarchySymbol.Defined.iff_delta_sigma, HierarchySymbol.Defined.iff_delta_pi, termVal_bvar,
      Semiterm.val_operator, Matrix.comp₀, Tarski.Structure.numeral_eq_numeral, numeral_eq_natCast,
      termVal_zero, ORingStructure.zero_eq_zero, termVal_one, ORingStructure.one_eq_one,
      Tarski.Structure.Add.add, termVal_add, Tarski.Structure.Mul.mul, termVal_mul, exists_eq,
      nth_adjoin_zero, nth_adjoin_succ];

theorem _root_.FFL.FirstOrder.Arithmetic.ISigma1.provable_tarski : 𝗜𝚺₁ ⊢* tarski :=
  fun {_} hσ ↦ Arithmetic.complete.{0} _ _ fun _ _ _ ↦ Semantics.ModelsSet.models _ hσ

/-! ## The Tarski conditions in models of `tarski` -/

namespace Tarski

variable {V : Type*} [ORingStructure V] {z e t u p q x v y i w vt vu : V}

lemma prenexSatisfied_sigma_zero_iff :
    (prenexSatisfied 𝚺 0)ⱽ e p ↔ ∃ x e', adjoinDefⱽ e' x e ∧ boundedSatisfiedⱽ e' p := by
  simp [prenexSatisfied, HierarchySymbol.Semiformula.val_sigma];

lemma prenexSatisfied_sigma_succ_iff (s : ℕ) :
    (prenexSatisfied 𝚺 (s + 1))ⱽ e p ↔
      ∃ x e', adjoinDefⱽ e' x e ∧ (prenexSatisfied 𝚷 s)ⱽ e' p := by
  simp [prenexSatisfied];

lemma prenexSatisfied_pi_succ_iff (s : ℕ) :
    (prenexSatisfied 𝚷 (s + 1))ⱽ e p ↔
      ∀ x e', adjoinDefⱽ e' x e → (prenexSatisfied 𝚺 s)ⱽ e' p := by
  simp [prenexSatisfied];

variable [V↓[ℒₒᵣ] ⊧* tarski]

open LogicalConnective
open Bounding.HierarchySymbol.Semiformula (toRel_iff₁ toRel_iff₂ toRel_iff₃ toRel_iff₄)

variable (V) in
private lemma models_of_mem (σ : ArithmeticSentence) (hσ : σ ∈ tarski := by
      simp only [tarski, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]) :
    V↓[ℒₒᵣ] ⊧ σ :=
  Semantics.ModelsSet.models _ hσ

lemma boundedSatisfied_verum (hz : qqVerumDefⱽ z) : boundedSatisfiedⱽ e z := by
  have h := models_of_mem V boundedSatisfiedVerum;
  simp only [boundedSatisfiedVerum, models_iff, Semiformula.eval_all, HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₁, Semiterm.val_bvar, Matrix.cons_val, Matrix.comp₂,
    Prop.arrow_eq, ← toRel_iff₁, ← toRel_iff₂] at h;
  exact h z e hz;

lemma not_boundedSatisfied_falsum (hz : qqFalsumDefⱽ z) : ¬boundedSatisfiedⱽ e z := by
  have h := models_of_mem V boundedSatisfiedFalsum;
  simp only [boundedSatisfiedFalsum, models_iff, Semiformula.eval_all, HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₁, Semiterm.val_bvar, Matrix.cons_val, HomClass.map_neg,
    Matrix.comp₂, Prop.neg_eq, Prop.arrow_eq, ← toRel_iff₁, ← toRel_iff₂] at h;
  exact h z e hz;

section

variable (ht : (isUTerm ℒₒᵣ)ⱽ t) (hu : (isUTerm ℒₒᵣ)ⱽ u)
  (hvt : termValGraphⱽ vt e t) (hvu : termValGraphⱽ vu e u)
include ht hu hvt hvu

lemma boundedSatisfied_eq_iff (hz : qqEQDefⱽ z t u) : boundedSatisfiedⱽ e z ↔ vt = vu := by
  have h := models_of_mem V boundedSatisfiedEq;
  simp only [boundedSatisfiedEq, models_iff, Semiformula.eval_all, HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₁, Semiterm.val_bvar, Matrix.cons_val, Matrix.comp₃,
    HomClass.map_iff, Matrix.comp₂, Semiformula.eval_operator, Tarski.Structure.eq_iff_eq,
    Prop.iff_eq, Prop.arrow_eq, ← toRel_iff₁, ← toRel_iff₂, ← toRel_iff₃] at h;
  exact h t u z e vt vu ht hu hz hvt hvu;

lemma boundedSatisfied_neq_iff (hz : qqNEQDefⱽ z t u) : boundedSatisfiedⱽ e z ↔ vt ≠ vu := by
  have h := models_of_mem V boundedSatisfiedNeq;
  simp only [boundedSatisfiedNeq, models_iff, Semiformula.eval_all, HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₁, Semiterm.val_bvar, Matrix.cons_val, Matrix.comp₃,
    HomClass.map_iff, Matrix.comp₂, HomClass.map_neg, Semiformula.eval_operator,
    Tarski.Structure.eq_iff_eq, Prop.neg_eq, Prop.iff_eq, Prop.arrow_eq, ← toRel_iff₁, ← toRel_iff₂,
    ← toRel_iff₃] at h;
  exact h t u z e vt vu ht hu hz hvt hvu;

lemma boundedSatisfied_lt_iff (hz : qqLTDefⱽ z t u) : boundedSatisfiedⱽ e z ↔ vt < vu := by
  have h := models_of_mem V boundedSatisfiedLt;
  simp only [boundedSatisfiedLt, models_iff, Semiformula.eval_all, HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₁, Semiterm.val_bvar, Matrix.cons_val, Matrix.comp₃,
    HomClass.map_iff, Matrix.comp₂, Semiformula.eval_operator, Tarski.Structure.lt_iff_lt,
    Prop.iff_eq, Prop.arrow_eq, ← toRel_iff₁, ← toRel_iff₂, ← toRel_iff₃] at h;
  exact h t u z e vt vu ht hu hz hvt hvu;

lemma boundedSatisfied_nlt_iff (hz : qqNLTDefⱽ z t u) : boundedSatisfiedⱽ e z ↔ ¬(vt < vu) := by
  have h := models_of_mem V boundedSatisfiedNlt;
  simp only [boundedSatisfiedNlt, models_iff, Semiformula.eval_all, HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₁, Semiterm.val_bvar, Matrix.cons_val, Matrix.comp₃,
    HomClass.map_iff, Matrix.comp₂, HomClass.map_neg, Semiformula.eval_operator,
    Tarski.Structure.lt_iff_lt, Prop.neg_eq, Prop.iff_eq, Prop.arrow_eq, ← toRel_iff₁, ← toRel_iff₂,
    ← toRel_iff₃] at h;
  exact h t u z e vt vu ht hu hz hvt hvu;

lemma termVal_add_iff (hw : Arithmetic.qqAddGraphⱽ w t u) :
    termValGraphⱽ v e w ↔ v = vt + vu := by
  have h := models_of_mem V termValAdd;
  simp only [termValAdd, models_iff, Semiformula.eval_all, HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₁, Semiterm.val_bvar, Matrix.cons_val, Matrix.comp₃,
    HomClass.map_iff, Semiformula.eval_operator, Matrix.comp₂, Semiterm.val_operator,
    Tarski.Structure.Add.add, Tarski.Structure.eq_iff_eq, Prop.iff_eq, Prop.arrow_eq, ← toRel_iff₁,
    ← toRel_iff₃] at h;
  exact h e t u w vt vu v ht hu hw hvt hvu;

lemma termVal_mul_iff (hw : Arithmetic.qqMulGraphⱽ w t u) :
    termValGraphⱽ v e w ↔ v = vt * vu := by
  have h := models_of_mem V termValMul;
  simp only [termValMul, models_iff, Semiformula.eval_all, HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₁, Semiterm.val_bvar, Matrix.cons_val, Matrix.comp₃,
    HomClass.map_iff, Semiformula.eval_operator, Matrix.comp₂, Semiterm.val_operator,
    Tarski.Structure.Mul.mul, Tarski.Structure.eq_iff_eq, Prop.iff_eq, Prop.arrow_eq, ← toRel_iff₁,
    ← toRel_iff₃] at h;
  exact h e t u w vt vu v ht hu hw hvt hvu;

end

lemma boundedSatisfied_and_iff (hz : qqAndDefⱽ z p q) :
    boundedSatisfiedⱽ e z ↔ boundedSatisfiedⱽ e p ∧ boundedSatisfiedⱽ e q := by
  have h := models_of_mem V boundedSatisfiedAnd;
  simp only [boundedSatisfiedAnd, models_iff, Semiformula.eval_all, HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₃, Semiterm.val_bvar, Matrix.cons_val, HomClass.map_iff,
    Matrix.comp₂, HomClass.map_and, Prop.and_eq, Prop.iff_eq, Prop.arrow_eq, ← toRel_iff₂,
    ← toRel_iff₃] at h;
  exact h p q z e hz;

lemma boundedSatisfied_or_iff (hp : isBoundedⱽ p) (hp' : (isUFormula ℒₒᵣ)ⱽ p)
    (hq : isBoundedⱽ q) (hq' : (isUFormula ℒₒᵣ)ⱽ q) (hz : qqOrDefⱽ z p q) :
    boundedSatisfiedⱽ e z ↔ boundedSatisfiedⱽ e p ∨ boundedSatisfiedⱽ e q := by
  have h := models_of_mem V boundedSatisfiedOr;
  simp only [boundedSatisfiedOr, models_iff, Semiformula.eval_all, HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₁, Semiterm.val_bvar, Matrix.cons_val, Matrix.comp₃,
    HomClass.map_iff, Matrix.comp₂, HomClass.map_or, Prop.or_eq, Prop.iff_eq, Prop.arrow_eq,
    ← toRel_iff₁, ← toRel_iff₂, ← toRel_iff₃] at h;
  exact h p q z e hp hp' hq hq' hz;

lemma boundedSatisfied_ball_iff (ht : (isUTerm ℒₒᵣ)ⱽ t) (hq : isBoundedⱽ q)
    (hq' : (isUFormula ℒₒᵣ)ⱽ q) (hu : (termBShiftGraph ℒₒᵣ)ⱽ u t) (hz : qqBallDefⱽ z u q)
    (hv : termValGraphⱽ v e t) :
    boundedSatisfiedⱽ e z ↔ ∀ x < v, ∀ e', adjoinDefⱽ e' x e → boundedSatisfiedⱽ e' q := by
  have h := models_of_mem V boundedSatisfiedBall;
  simp only [boundedSatisfiedBall, models_iff, Semiformula.eval_all, HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₁, Semiterm.val_bvar, Matrix.cons_val, Matrix.comp₂,
    Matrix.comp₃, HomClass.map_iff, Semiformula.eval_ballLT, Prop.arrow_eq, Prop.iff_eq,
    ← toRel_iff₁, ← toRel_iff₂, ← toRel_iff₃] at h;
  exact h t u q z e v ht hq hq' hu hz hv;

lemma boundedSatisfied_bex_iff (ht : (isUTerm ℒₒᵣ)ⱽ t) (hu : (termBShiftGraph ℒₒᵣ)ⱽ u t)
    (hz : qqBexDefⱽ z u q) (hv : termValGraphⱽ v e t) :
    boundedSatisfiedⱽ e z ↔ ∃ x < v, ∃ e', adjoinDefⱽ e' x e ∧ boundedSatisfiedⱽ e' q := by
  have h := models_of_mem V boundedSatisfiedBex;
  simp only [boundedSatisfiedBex, models_iff, Semiformula.eval_all, HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₁, Semiterm.val_bvar, Matrix.cons_val, Matrix.comp₂,
    Matrix.comp₃, HomClass.map_iff, Semiformula.eval_bexsLT, Semiformula.eval_ex, HomClass.map_and,
    Prop.and_eq, Prop.iff_eq, Prop.arrow_eq, ← toRel_iff₁, ← toRel_iff₂, ← toRel_iff₃] at h;
  exact h t u q z e v ht hu hz hv;

lemma termVal_bvar_iff (ht : qqBvarDefⱽ t z) : termValGraphⱽ v e t ↔ nthDefⱽ v e z := by
  have h := models_of_mem V termValBvar;
  simp only [termValBvar, models_iff, Semiformula.eval_all, HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₂, Semiterm.val_bvar, Matrix.cons_val, HomClass.map_iff,
    Matrix.comp₃, Prop.iff_eq, Prop.arrow_eq, ← toRel_iff₂, ← toRel_iff₃] at h;
  exact h e z t v ht;

lemma termVal_zero_iff [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : termValGraphⱽ v e ((𝟎 : ℕ) : V) ↔ v = 0 := by
  have h := models_of_mem V termValZero;
  simp only [termValZero, models_iff, Semiformula.eval_all, HomClass.map_iff,
    Semiformula.eval_substs, Matrix.comp₃, Semiterm.val_bvar, Matrix.cons_val,
    Semiterm.val_operator, Matrix.comp₀, Tarski.Structure.numeral_eq_numeral, numeral_eq_natCast,
    Semiformula.eval_operator, Matrix.comp₂, ORingStructure.zero_eq_zero,
    Tarski.Structure.eq_iff_eq, Prop.iff_eq, ← toRel_iff₃] at h;
  exact h e v;

lemma termVal_one_iff [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : termValGraphⱽ v e ((𝟏 : ℕ) : V) ↔ v = 1 := by
  have h := models_of_mem V termValOne;
  simp only [termValOne, models_iff, Semiformula.eval_all, HomClass.map_iff,
    Semiformula.eval_substs, Matrix.comp₃, Semiterm.val_bvar, Matrix.cons_val,
    Semiterm.val_operator, Matrix.comp₀, Tarski.Structure.numeral_eq_numeral, numeral_eq_natCast,
    Semiformula.eval_operator, Matrix.comp₂, ORingStructure.one_eq_one, Tarski.Structure.eq_iff_eq,
    Prop.iff_eq, ← toRel_iff₃] at h;
  exact h e v;

variable (x v) in
lemma exists_adjoin : ∃ e, adjoinDefⱽ e x v := by
  have h := models_of_mem V adjoinTotal;
  simp only [adjoinTotal, models_iff, Semiformula.eval_all, Semiformula.eval_ex,
    Semiformula.eval_substs, Matrix.comp₃, Semiterm.val_bvar, Matrix.cons_val, ← toRel_iff₃] at h;
  exact h x v;

lemma nth_adjoin_zero_iff (he : adjoinDefⱽ e x v) : nthDefⱽ y e 0 ↔ y = x := by
  have h := models_of_mem V nthAdjoinZero;
  simp only [nthAdjoinZero, models_iff, Semiformula.eval_all, HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₃, Semiterm.val_bvar, Matrix.cons_val, HomClass.map_iff,
    Semiterm.val_operator, Matrix.comp₀, Tarski.Structure.numeral_eq_numeral,
    ORingStructure.zero_eq_zero, Semiformula.eval_operator, Matrix.comp₂,
    Tarski.Structure.eq_iff_eq, Prop.iff_eq, Prop.arrow_eq, ← toRel_iff₃] at h;
  exact h x v e y he;

lemma nth_adjoin_succ_iff (he : adjoinDefⱽ e x v) : nthDefⱽ y e (i + 1) ↔ nthDefⱽ y v i := by
  have h := models_of_mem V nthAdjoinSucc;
  simp only [nthAdjoinSucc, models_iff, Semiformula.eval_all, HomClass.map_imply,
    Semiformula.eval_substs, Matrix.comp₃, Semiterm.val_bvar, Matrix.cons_val, HomClass.map_iff,
    Semiterm.val_operator, Matrix.comp₂, Matrix.comp₀, Tarski.Structure.numeral_eq_numeral,
    ORingStructure.one_eq_one, Tarski.Structure.Add.add, Prop.iff_eq, Prop.arrow_eq,
    ← toRel_iff₃] at h;
  exact h x v e i y he;

lemma prenexSatisfied_pi_zero_iff :
    (prenexSatisfied 𝚷 0)ⱽ e p ↔ ∀ x e', adjoinDefⱽ e' x e → boundedSatisfiedⱽ e' p := by
  have := models_of_mem V boundedSatisfiedProper;
  simp_all [boundedSatisfiedProper, models_iff, prenexSatisfied,
    HierarchySymbol.Semiformula.val_sigma];

end Tarski

/-! ## Disquotation in models of `𝗣𝗔⁻ ∪ tarski` -/

section disquotation

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

def Codes {m : ℕ} (v : Fin m → V) (ev : V) : Prop :=
  ∀ i : Fin m, nthDefⱽ (v i) ev (i.val : V)

variable [V↓[ℒₒᵣ] ⊧* tarski]

lemma Codes.cons {m : ℕ} {v : Fin m → V} {ev ev' x : V} (h : Codes v ev)
    (hadj : adjoinDefⱽ ev' x ev) : Codes (x :> v) ev' :=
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
  (hev : Codes v ev) (h : ∀ {w e'}, Codes w e' → (P e' ↔ R w))
include hev h

private lemma forall_adjoin_iff : (∀ e', adjoinDefⱽ e' x ev → P e') ↔ R (x :> v) := by
  obtain ⟨e', hadj⟩ := Tarski.exists_adjoin x ev;
  grind [Codes.cons];

private lemma exists_adjoin_iff : (∃ e', adjoinDefⱽ e' x ev ∧ P e') ↔ R (x :> v) := by
  obtain ⟨e', hadj⟩ := Tarski.exists_adjoin x ev;
  grind [Codes.cons];

end

lemma Codes.termVal_quote {k : ℕ} {v : Fin k → V} {ev : V} (hev : Codes v ev)
    (t : ClosedSemiterm ℒₒᵣ k) : termValGraphⱽ (t.valb v) ev ((⌜t⌝ : ℕ) : V) := by
  induction t with
  | bvar i =>
    exact (Tarski.termVal_bvar_iff (z := ((i : ℕ) : V)) <| sigmaOne_upward_toRel₂ <| by simp).mpr
      (hev i);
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
      exact (Tarski.termVal_add_iff (isUTerm_natCast_quote (w 0)) (isUTerm_natCast_quote (w 1))
        (ih 0) (ih 1) (sigmaOne_upward_toRel₃ (by simp; rfl))).mpr rfl;
    | mul =>
      exact (Tarski.termVal_mul_iff (isUTerm_natCast_quote (w 0)) (isUTerm_natCast_quote (w 1))
        (ih 0) (ih 1) (sigmaOne_upward_toRel₃ (by simp; rfl))).mpr rfl;

lemma Codes.boundedSatisfied_quote_iff {k : ℕ} {v : Fin k → V} {ev : V}
    (hev : Codes v ev) {φ : ArithmeticSemisentence k} (hφ : ℬ[<, ℒₒᵣ].Closure φ) :
    boundedSatisfiedⱽ ev ((⌜φ⌝ : ℕ) : V) ↔ V ⊧/v φ := by
  induction hφ using Bounding.Closure.arithmetic_induction generalizing ev with
  | verum =>
    exact iff_of_true
      (Tarski.boundedSatisfied_verum <| sigmaOne_upward_toRel₁ <| by simp [Sentence.quote_verum])
      (by simp);
  | falsum =>
    exact iff_of_false
      (Tarski.not_boundedSatisfied_falsum <| sigmaOne_upward_toRel₁ <|
        by simp [Sentence.quote_falsum])
      (by simp);
  | eq _ t u =>
    exact (Tarski.boundedSatisfied_eq_iff (isUTerm_natCast_quote t) (isUTerm_natCast_quote u)
      (hev.termVal_quote t) (hev.termVal_quote u)
      (sigmaOne_upward_toRel₃ (by simp))).trans (by simp);
  | neq _ t u =>
    exact (Tarski.boundedSatisfied_neq_iff (isUTerm_natCast_quote t) (isUTerm_natCast_quote u)
      (hev.termVal_quote t) (hev.termVal_quote u)
      (sigmaOne_upward_toRel₃ (by simp))).trans (by simp);
  | lt _ t u =>
    exact (Tarski.boundedSatisfied_lt_iff (isUTerm_natCast_quote t) (isUTerm_natCast_quote u)
      (hev.termVal_quote t) (hev.termVal_quote u)
      (sigmaOne_upward_toRel₃ (by simp))).trans (by simp);
  | nlt _ t u =>
    exact (Tarski.boundedSatisfied_nlt_iff (isUTerm_natCast_quote t) (isUTerm_natCast_quote u)
      (hev.termVal_quote t) (hev.termVal_quote u)
      (sigmaOne_upward_toRel₃ (by simp))).trans (by simp);
  | and _ φ ψ _ _ ihφ ihψ =>
    simpa using (Tarski.boundedSatisfied_and_iff (sigmaOne_upward_toRel₃ (by simp))).trans
      (and_congr (ihφ hev) (ihψ hev));
  | or _ φ ψ hφ hψ ihφ ihψ =>
    simpa using (Tarski.boundedSatisfied_or_iff (isBounded_natCast_quote hφ)
      (isUFormula_natCast_quote φ) (isBounded_natCast_quote hψ) (isUFormula_natCast_quote ψ)
      (sigmaOne_upward_toRel₃ (by simp))).trans (or_congr (ihφ hev) (ihψ hev));
  | ball _ t φ hφ ih =>
    exact (Tarski.boundedSatisfied_ball_iff (isUTerm_natCast_quote t) (isBounded_natCast_quote hφ)
      (isUFormula_natCast_quote φ) (termBShiftGraph_natCast ⌜t⌝)
      (sigmaOne_upward_toRel₃ (by simpa using quote_ball_sentence (V := ℕ) t φ))
      (hev.termVal_quote t)).trans
      ((forall₂_congr fun _ _ ↦ forall_adjoin_iff hev ih).trans (by simp [Function.comp_def]));
  | bex _ t φ hφ ih =>
    exact (Tarski.boundedSatisfied_bex_iff (isUTerm_natCast_quote t) (termBShiftGraph_natCast ⌜t⌝)
      (sigmaOne_upward_toRel₃ (by simpa using quote_bex_sentence (V := ℕ) t φ))
      (hev.termVal_quote t)).trans
      ((exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_adjoin_iff hev ih).trans
        (by simp [Function.comp_def]));

lemma Codes.prenexSatisfied_quote_iff : ∀ {Γ : Polarity} {s k : ℕ} {v : Fin k → V} {ev : V},
    Codes v ev → ∀ {θ : ArithmeticSemisentence (k + (s + 1))}, ℬ[<, ℒₒᵣ].Closure θ →
      ((prenexSatisfied Γ s)ⱽ ev ((⌜θ⌝ : ℕ) : V) ↔ V ⊧/v (θ.toPrenex Γ (s + 1)))
  | 𝚺, 0, _, _, _, hev, _, hθ => by
    rw [Tarski.prenexSatisfied_sigma_zero_iff];
    exact exists_congr fun x ↦ exists_adjoin_iff hev (·.boundedSatisfied_quote_iff hθ);
  | 𝚷, 0, _, _, _, hev, _, hθ => by
    rw [Tarski.prenexSatisfied_pi_zero_iff];
    exact forall_congr' fun x ↦ forall_adjoin_iff hev (·.boundedSatisfied_quote_iff hθ);
  | 𝚺, s + 1, k, _, _, hev, _, hθ => by
    have ih {w e'} (h : Codes w e') :=
      h.prenexSatisfied_quote_iff (Γ := 𝚷) (closure_cast (Nat.succ_add k (s + 1)).symm hθ);
    rw [Tarski.prenexSatisfied_sigma_succ_iff, quote_cast (Nat.succ_add k (s + 1)).symm] at *;
    simp only [Polarity.quantItr_succ, Polarity.quant_sigma, Semiformula.eval_ex];
    exact exists_congr fun x ↦ exists_adjoin_iff hev ih;
  | 𝚷, s + 1, k, _, _, hev, _, hθ => by
    have ih {w e'} (h : Codes w e') :=
      h.prenexSatisfied_quote_iff (Γ := 𝚺) (closure_cast (Nat.succ_add k (s + 1)).symm hθ);
    rw [Tarski.prenexSatisfied_pi_succ_iff, quote_cast (Nat.succ_add k (s + 1)).symm] at *;
    simp only [Polarity.quantItr_succ, Polarity.quant_pi, Semiformula.eval_all];
    exact forall_congr' fun x ↦ forall_adjoin_iff hev ih;

end disquotation

end FFL.FirstOrder.Arithmetic.Bootstrapping
