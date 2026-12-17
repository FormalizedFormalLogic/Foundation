module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.General

/-!
# The Tarski conditions and disquotation over `𝗣𝗔⁻`

The finite theory `tarski` of Tarski conditions for $\Delta_0$ satisfaction, provable in `𝗜𝚺₁`.
In a model of `𝗣𝗔⁻ ∪ tarski`, the partial satisfaction `Reading.PrenexSatisfied Γ s` holds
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

/-! ## Readings in models of `𝗣𝗔⁻` -/

namespace Reading

variable {V : Type*} [ORingStructure V]

def BoundedSatisfied (e z : V) : Prop := V ⊧/![e, z] boundedSatisfied.val

def PrenexSatisfied : Polarity → ℕ → V → V → Prop
  | _, 0 => BoundedSatisfied
  | Γ, s + 1 => fun e z ↦ V ⊧/![e, z] (prenexSatisfied Γ s).val

def Bounded (z : V) : Prop := V ⊧/![z] isBounded.val

def UFormula (z : V) : Prop := V ⊧/![z] (isUFormula ℒₒᵣ).val

def UTerm (t : V) : Prop := V ⊧/![t] (isUTerm ℒₒᵣ).val

def Adjoin (e' x e : V) : Prop := V ⊧/![e', x, e] adjoinDef.val

def Nth (y e i : V) : Prop := V ⊧/![y, e, i] nthDef.val

def TermVal (y e t : V) : Prop := V ⊧/![y, e, t] termValGraph.val

end Reading

lemma read_prenexSatisfied_sigma_succ {V : Type*} [ORingStructure V] (s : ℕ) (e p : V) :
    Reading.PrenexSatisfied 𝚺 (s + 1) e p ↔
      ∃ x e', Reading.Adjoin e' x e ∧ Reading.PrenexSatisfied 𝚷 s e' p := by
  cases s <;> simp [Reading.PrenexSatisfied, Reading.BoundedSatisfied, Reading.Adjoin,
    prenexSatisfied, HierarchySymbol.Semiformula.val_sigma];

section readings

open Reading

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* tarski]

-- The readings are unfolded only here, to match them against the sentences of `tarski`.
attribute [local simp] models_iff Reading.BoundedSatisfied Reading.PrenexSatisfied
  Reading.Bounded Reading.UFormula Reading.UTerm Reading.Adjoin Reading.Nth
  Reading.TermVal

variable (V) in
private lemma models_of_mem (σ : ArithmeticSentence) (hσ : σ ∈ tarski := by simp [tarski]) :
    V↓[ℒₒᵣ] ⊧ σ :=
  Semantics.ModelsSet.models _ hσ

lemma read_boundedSatisfiedVerum : ∀ ⦃z e : V⦄, V ⊧/![z] qqVerumDef.val →
    Reading.BoundedSatisfied e z := by
  simpa [Tarski.boundedSatisfiedVerum] using models_of_mem V Tarski.boundedSatisfiedVerum;

lemma read_boundedSatisfiedFalsum : ∀ ⦃z e : V⦄, V ⊧/![z] qqFalsumDef.val →
    ¬Reading.BoundedSatisfied e z := by
  simpa [Tarski.boundedSatisfiedFalsum] using models_of_mem V Tarski.boundedSatisfiedFalsum;

lemma read_boundedSatisfiedEq : ∀ ⦃t u z e vt vu : V⦄, UTerm t → UTerm u →
    V ⊧/![z, t, u] qqEQDef.val → TermVal vt e t → TermVal vu e u →
      (Reading.BoundedSatisfied e z ↔ vt = vu) := by
  simpa [Tarski.boundedSatisfiedEq] using models_of_mem V Tarski.boundedSatisfiedEq;

lemma read_boundedSatisfiedNeq : ∀ ⦃t u z e vt vu : V⦄, UTerm t → UTerm u →
    V ⊧/![z, t, u] qqNEQDef.val → TermVal vt e t → TermVal vu e u →
      (Reading.BoundedSatisfied e z ↔ vt ≠ vu) := by
  simpa [Tarski.boundedSatisfiedNeq] using models_of_mem V Tarski.boundedSatisfiedNeq;

lemma read_boundedSatisfiedLt : ∀ ⦃t u z e vt vu : V⦄, UTerm t → UTerm u →
    V ⊧/![z, t, u] qqLTDef.val → TermVal vt e t → TermVal vu e u →
      (Reading.BoundedSatisfied e z ↔ vt < vu) := by
  simpa [Tarski.boundedSatisfiedLt] using models_of_mem V Tarski.boundedSatisfiedLt;

lemma read_boundedSatisfiedNlt : ∀ ⦃t u z e vt vu : V⦄, UTerm t → UTerm u →
    V ⊧/![z, t, u] qqNLTDef.val → TermVal vt e t → TermVal vu e u →
    (Reading.BoundedSatisfied e z ↔ ¬(vt < vu)) := by
  simpa [Tarski.boundedSatisfiedNlt] using models_of_mem V Tarski.boundedSatisfiedNlt;

lemma read_boundedSatisfiedAnd : ∀ ⦃p q z e : V⦄, V ⊧/![z, p, q] qqAndDef.val →
    (Reading.BoundedSatisfied e z ↔
      Reading.BoundedSatisfied e p ∧ Reading.BoundedSatisfied e q) := by
  simpa [Tarski.boundedSatisfiedAnd] using models_of_mem V Tarski.boundedSatisfiedAnd;

lemma read_boundedSatisfiedOr : ∀ ⦃p q z e : V⦄, Reading.Bounded p → UFormula p →
    Reading.Bounded q → UFormula q →
    V ⊧/![z, p, q] qqOrDef.val →
      (Reading.BoundedSatisfied e z ↔
        Reading.BoundedSatisfied e p ∨ Reading.BoundedSatisfied e q) := by
  simpa [Tarski.boundedSatisfiedOr] using models_of_mem V Tarski.boundedSatisfiedOr;

lemma read_boundedSatisfiedBall : ∀ ⦃t u q z e v : V⦄, UTerm t → Reading.Bounded q → UFormula q →
    V ⊧/![u, t] (termBShiftGraph ℒₒᵣ).val → V ⊧/![z, u, q] qqBallDef.val → TermVal v e t →
    (Reading.BoundedSatisfied e z ↔
      ∀ x < v, ∀ e', Adjoin e' x e → Reading.BoundedSatisfied e' q) := by
  simpa [Tarski.boundedSatisfiedBall] using models_of_mem V Tarski.boundedSatisfiedBall;

lemma read_boundedSatisfiedBex : ∀ ⦃t u q z e v : V⦄, UTerm t →
    V ⊧/![u, t] (termBShiftGraph ℒₒᵣ).val → V ⊧/![z, u, q] qqBexDef.val → TermVal v e t →
    (Reading.BoundedSatisfied e z ↔
      ∃ x < v, ∃ e', Adjoin e' x e ∧ Reading.BoundedSatisfied e' q) := by
  simpa [Tarski.boundedSatisfiedBex] using models_of_mem V Tarski.boundedSatisfiedBex;

lemma read_termValBvar : ∀ ⦃e z t v : V⦄, V ⊧/![t, z] qqBvarDef.val →
    (TermVal v e t ↔ Nth v e z) := by
  simpa [Tarski.termValBvar] using models_of_mem V Tarski.termValBvar;

lemma read_termValZero [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : ∀ e v : V, TermVal v e ((𝟎 : ℕ) : V) ↔ v = 0 := by
  simpa [Tarski.termValZero, numeral_eq_natCast] using models_of_mem V Tarski.termValZero;

lemma read_termValOne [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : ∀ e v : V, TermVal v e ((𝟏 : ℕ) : V) ↔ v = 1 := by
  simpa [Tarski.termValOne, numeral_eq_natCast] using models_of_mem V Tarski.termValOne;

lemma read_termValAdd : ∀ ⦃e t u s vt vu v : V⦄, UTerm t → UTerm u →
    V ⊧/![s, t, u] Arithmetic.qqAddGraph.val → TermVal vt e t → TermVal vu e u →
    (TermVal v e s ↔ v = vt + vu) := by
  simpa [Tarski.termValAdd] using models_of_mem V Tarski.termValAdd;

lemma read_termValMul : ∀ ⦃e t u s vt vu v : V⦄, UTerm t → UTerm u →
    V ⊧/![s, t, u] Arithmetic.qqMulGraph.val → TermVal vt e t → TermVal vu e u →
    (TermVal v e s ↔ v = vt * vu) := by
  simpa [Tarski.termValMul] using models_of_mem V Tarski.termValMul;

lemma read_adjoinTotal : ∀ x v : V, ∃ e, Adjoin e x v := by
  simpa [Tarski.adjoinTotal] using models_of_mem V Tarski.adjoinTotal;

lemma read_nthAdjoinZero : ∀ ⦃x v e y : V⦄, Adjoin e x v → (Nth y e 0 ↔ y = x) := by
  simpa [Tarski.nthAdjoinZero] using models_of_mem V Tarski.nthAdjoinZero;

lemma read_nthAdjoinSucc : ∀ ⦃x v e i y : V⦄, Adjoin e x v → (Nth y e (i + 1) ↔ Nth y v i) := by
  simpa [Tarski.nthAdjoinSucc] using models_of_mem V Tarski.nthAdjoinSucc;

lemma read_prenexSatisfied_pi_succ (s : ℕ) (e p : V) :
    Reading.PrenexSatisfied 𝚷 (s + 1) e p ↔
      ∀ x e', Adjoin e' x e → Reading.PrenexSatisfied 𝚺 s e' p := by
  have h := models_of_mem V Tarski.boundedSatisfiedProper;
  cases s <;> simp_all [Tarski.boundedSatisfiedProper, prenexSatisfied,
    HierarchySymbol.Semiformula.val_sigma];

end readings

/-! ## Disquotation in models of `𝗣𝗔⁻ ∪ tarski` -/

section disquotation

open Reading

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

def Reading.Codes {m : ℕ} (v : Fin m → V) (ev : V) : Prop :=
  ∀ i : Fin m, Nth (v i) ev (i.val : V)

private lemma uTerm_quote_cast {k : ℕ} (t : ClosedSemiterm ℒₒᵣ k) : UTerm ((⌜t⌝ : ℕ) : V) := by
  simpa [UTerm] using deltaOne_upward_absolute V (isUTerm ℒₒᵣ) ![⌜t⌝] (by simp)

private lemma uFormula_quote_cast {k : ℕ} (φ : ArithmeticSemisentence k) :
    UFormula ((⌜φ⌝ : ℕ) : V) := by
  simpa [UFormula] using deltaOne_upward_absolute V (isUFormula ℒₒᵣ) ![⌜φ⌝] (by simp)

private lemma bounded_quote_cast {k : ℕ} {φ : ArithmeticSemisentence k}
    (h : ℬ[<, ℒₒᵣ].Closure φ) : Reading.Bounded ((⌜φ⌝ : ℕ) : V) := by
  simpa [Reading.Bounded] using deltaOne_upward_absolute V isBounded ![⌜φ⌝]
    (by simpa using (isBounded_quote_iff (V := ℕ) φ).mpr h)

private lemma termBShift_quote_cast {k : ℕ} (t : ClosedSemiterm ℒₒᵣ k) :
    V ⊧/![((termBShift ℒₒᵣ (⌜t⌝ : ℕ) : ℕ) : V), ((⌜t⌝ : ℕ) : V)] (termBShiftGraph ℒₒᵣ).val := by
  simpa using sigmaOne_upward_absolute V (termBShiftGraph ℒₒᵣ) ![_, ⌜t⌝] (by simp)

variable [V↓[ℒₒᵣ] ⊧* tarski]

lemma codes_cons {m : ℕ} {v : Fin m → V} {ev ev' x : V} (h : Codes v ev)
    (hadj : Adjoin ev' x ev) : Codes (x :> v) ev' :=
  fun i ↦ Fin.cases (by simpa using (read_nthAdjoinZero hadj).mpr rfl)
    (fun j ↦ by simpa using (read_nthAdjoinSucc hadj).mpr (h j)) i

lemma exists_codes : ∀ {m : ℕ} (v : Fin m → V), ∃ ev, Codes v ev
  | 0, _ => ⟨0, fun i ↦ i.elim0⟩
  | _ + 1, v =>
    have ⟨ev, hev⟩ := exists_codes (Matrix.vecTail v)
    have ⟨ev', hadj⟩ := read_adjoinTotal (v 0) ev
    ⟨ev', Matrix.cons_head_tail v ▸ codes_cons hev hadj⟩

section

variable {m : ℕ} {v : Fin m → V} {ev x : V} {P : V → Prop} {R : (Fin (m + 1) → V) → Prop}
  (hev : Codes v ev) (h : ∀ w e', Codes w e' → (P e' ↔ R w))
include hev h

private lemma forall_adjoin_iff : (∀ e', Adjoin e' x ev → P e') ↔ R (x :> v) := by
  obtain ⟨e', hadj⟩ := read_adjoinTotal x ev;
  exact ⟨fun H ↦ (h _ e' (codes_cons hev hadj)).mp (H e' hadj),
    fun hR e'' hadj' ↦ (h _ e'' (codes_cons hev hadj')).mpr hR⟩

private lemma exists_adjoin_iff : (∃ e', Adjoin e' x ev ∧ P e') ↔ R (x :> v) := by
  obtain ⟨e', hadj⟩ := read_adjoinTotal x ev;
  exact ⟨fun ⟨e'', hadj', hP⟩ ↦ (h _ e'' (codes_cons hev hadj')).mp hP,
    fun hR ↦ ⟨e', hadj, (h _ e' (codes_cons hev hadj)).mpr hR⟩⟩

end

private lemma termVal_quote_cast {k : ℕ} {v : Fin k → V} {ev : V} (hev : Codes v ev)
    (t : ClosedSemiterm ℒₒᵣ k) : TermVal (t.valb v) ev ((⌜t⌝ : ℕ) : V) := by
  induction t with
  | bvar i =>
    exact (read_termValBvar (z := ((i : ℕ) : V)) <| by
      simpa using sigmaZero_upward_absolute V qqBvarDef ![_, i.val] (by simp)).mpr (hev i);
  | fvar x => exact x.elim;
  | func f w ih =>
    cases f with
    | zero =>
      rw [show (⌜(.func Language.ORing.Func.zero w : ClosedSemiterm ℒₒᵣ k)⌝ : ℕ) = 𝟎 from
        (Arithmetic.coe_zero_eq (V := ℕ)).symm];
      exact (read_termValZero ev 0).mpr rfl;
    | one =>
      rw [show (⌜(.func Language.ORing.Func.one w : ClosedSemiterm ℒₒᵣ k)⌝ : ℕ) = 𝟏 from
        (Arithmetic.coe_one_eq (V := ℕ)).symm];
      exact (read_termValOne ev 1).mpr rfl;
    | add =>
      exact (read_termValAdd (uTerm_quote_cast (w 0)) (uTerm_quote_cast (w 1))
        (by simpa using sigmaOne_upward_absolute V Arithmetic.qqAddGraph ![_, ⌜w 0⌝, ⌜w 1⌝]
              ((Arithmetic.qqAdd_defined.df _).mpr rfl)) (ih 0) (ih 1)).mpr rfl;
    | mul =>
      exact (read_termValMul (uTerm_quote_cast (w 0)) (uTerm_quote_cast (w 1))
        (by simpa using sigmaOne_upward_absolute V Arithmetic.qqMulGraph ![_, ⌜w 0⌝, ⌜w 1⌝]
              ((Arithmetic.qqMul_defined.df _).mpr rfl)) (ih 0) (ih 1)).mpr rfl;

private lemma boundedSatisfied_quote_reading {k : ℕ} {φ : ArithmeticSemisentence k}
    (hφ : ℬ[<, ℒₒᵣ].Closure φ) (v : Fin k → V) (ev : V) (hev : Codes v ev) :
    Reading.BoundedSatisfied ev ((⌜φ⌝ : ℕ) : V) ↔ V ⊧/v φ := by
  induction hφ using Bounding.Closure.arithmetic_induction generalizing ev with
  | verum =>
    exact iff_of_true (read_boundedSatisfiedVerum <| by
      simpa using sigmaZero_upward_absolute V qqVerumDef ![_] (by simp [Sentence.quote_verum]))
      (by simp);
  | falsum =>
    exact iff_of_false (read_boundedSatisfiedFalsum <| by
      simpa using sigmaZero_upward_absolute V qqFalsumDef ![_] (by simp [Sentence.quote_falsum]))
      (by simp);
  | eq _ t u =>
    exact (read_boundedSatisfiedEq (uTerm_quote_cast t) (uTerm_quote_cast u)
      (by simpa using sigmaOne_upward_absolute V qqEQDef ![_, ⌜t⌝, ⌜u⌝] (by simp))
      (termVal_quote_cast hev t) (termVal_quote_cast hev u)).trans (by simp);
  | neq _ t u =>
    exact (read_boundedSatisfiedNeq (uTerm_quote_cast t) (uTerm_quote_cast u)
      (by simpa using sigmaOne_upward_absolute V qqNEQDef ![_, ⌜t⌝, ⌜u⌝] (by simp))
      (termVal_quote_cast hev t) (termVal_quote_cast hev u)).trans (by simp);
  | lt _ t u =>
    exact (read_boundedSatisfiedLt (uTerm_quote_cast t) (uTerm_quote_cast u)
      (by simpa using sigmaOne_upward_absolute V qqLTDef ![_, ⌜t⌝, ⌜u⌝] (by simp))
      (termVal_quote_cast hev t) (termVal_quote_cast hev u)).trans (by simp);
  | nlt _ t u =>
    exact (read_boundedSatisfiedNlt (uTerm_quote_cast t) (uTerm_quote_cast u)
      (by simpa using sigmaOne_upward_absolute V qqNLTDef ![_, ⌜t⌝, ⌜u⌝] (by simp))
      (termVal_quote_cast hev t) (termVal_quote_cast hev u)).trans (by simp);
  | and _ φ ψ _ _ ihφ ihψ =>
    exact (read_boundedSatisfiedAnd
      (by simpa using sigmaZero_upward_absolute V qqAndDef ![_, ⌜φ⌝, ⌜ψ⌝] (by simp))).trans
      (by simp [ihφ v ev hev, ihψ v ev hev]);
  | or _ φ ψ hφ hψ ihφ ihψ =>
    exact (read_boundedSatisfiedOr (bounded_quote_cast hφ) (uFormula_quote_cast φ)
      (bounded_quote_cast hψ) (uFormula_quote_cast ψ)
      (by simpa using sigmaZero_upward_absolute V qqOrDef ![_, ⌜φ⌝, ⌜ψ⌝] (by simp))).trans
      (by simp [ihφ v ev hev, ihψ v ev hev]);
  | ball _ t φ hφ ih =>
    exact (read_boundedSatisfiedBall (uTerm_quote_cast t) (bounded_quote_cast hφ)
      (uFormula_quote_cast φ) (termBShift_quote_cast t)
      (by simpa using sigmaOne_upward_absolute V qqBallDef ![_, _, ⌜φ⌝]
            (by simpa using quote_ball_sentence (V := ℕ) t φ))
      (termVal_quote_cast hev t)).trans (by simp [forall_adjoin_iff hev ih, Function.comp_def]);
  | bex _ t φ hφ ih =>
    exact (read_boundedSatisfiedBex (uTerm_quote_cast t) (termBShift_quote_cast t)
      (by simpa using sigmaOne_upward_absolute V qqBexDef ![_, _, ⌜φ⌝]
            (by simpa using quote_bex_sentence (V := ℕ) t φ))
      (termVal_quote_cast hev t)).trans (by simp [exists_adjoin_iff hev ih, Function.comp_def]);

lemma prenexSatisfied_quote_reading : ∀ {Γ : Polarity} {s k : ℕ}
    {θ : ArithmeticSemisentence (k + s)}, ℬ[<, ℒₒᵣ].Closure θ →
    ∀ (v : Fin k → V) (ev : V), Codes v ev →
      (Reading.PrenexSatisfied Γ s ev ((⌜θ⌝ : ℕ) : V) ↔ V ⊧/v (θ.toPrenex Γ s))
  | _, 0, _, _, hθ, v, ev, hev => boundedSatisfied_quote_reading hθ v ev hev
  | 𝚺, s + 1, k, θ, hθ, v, ev, hev => by
    have ih := prenexSatisfied_quote_reading (Γ := 𝚷)
      (closure_cast (Nat.succ_add k s).symm hθ);
    rw [read_prenexSatisfied_sigma_succ, quote_cast (Nat.succ_add k s).symm] at *;
    simp only [Polarity.quantItr_succ, Polarity.quant_sigma, Semiformula.eval_ex];
    exact exists_congr fun x ↦ exists_adjoin_iff hev ih;
  | 𝚷, s + 1, k, θ, hθ, v, ev, hev => by
    have ih := prenexSatisfied_quote_reading (Γ := 𝚺)
      (closure_cast (Nat.succ_add k s).symm hθ);
    rw [read_prenexSatisfied_pi_succ, quote_cast (Nat.succ_add k s).symm] at *;
    simp only [Polarity.quantItr_succ, Polarity.quant_pi, Semiformula.eval_all];
    exact forall_congr' fun x ↦ forall_adjoin_iff hev ih;

end disquotation

end FFL.FirstOrder.Arithmetic.Bootstrapping
