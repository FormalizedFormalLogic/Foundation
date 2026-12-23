module

public import Foundation.FirstOrder.Incompleteness.First

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic

variable (T : ArithmeticTheory) [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] [T.SoundOnHierarchy 𝚺 1]

open FFL.Entailment

-- `ComputablePred.computable_iff_re_compl_re` needs decidability of an arbitrary predicate.
open scoped Classical in
lemma incomplete_of_REPred_not_ComputablePred_Nat' {P : ℕ → Prop} (hRE : REPred P)
    (hC : ¬ComputablePred P) :
  ∃ φ : ArithmeticSemisentence 1, ∃ a : ℕ, T ⊬ φ/[a] ∧ T ⊬ ∼φ/[a] := by
  let φ := codeOfREPred P
  have hP (n : ℕ) : P n ↔ T ⊢ φ/[n] := rePred_weak_representation hRE
  have hR : REPred fun a : ℕ ↦ T ⊢ ∼φ/[a] := by
    have : 𝚺ᴬ₁-Predicate fun b : ℕ ↦ Bootstrapping.Provable T
        (Bootstrapping.neg ℒₒᵣ
          <| Bootstrapping.subst ℒₒᵣ ?[Bootstrapping.Arithmetic.numeral b] ⌜φ⌝) := by
      definability
    apply REPred.of_eq (rePred_iff_sigma1.mpr this)
    intro a
    constructor
    · intro h
      apply Bootstrapping.Provable.sound
      simpa [Sentence.quote_def, Semiformula.quote_def, Rewriting.emb_subst_eq_subst_coe₁] using h
    · intro h
      simpa [Sentence.quote_def, Semiformula.quote_def, Rewriting.emb_subst_eq_subst_coe₁] using
        Bootstrapping.internalize_provability (V := ℕ) h
  by_contra! H
  have h (a : ℕ) : T ⊢ ∼φ/[a] ↔ ¬P a :=
    ⟨fun h ha ↦ Entailment.Consistent.not_bot (𝓢 := T) (by cl_prover [(hP a).mp ha, h]),
      fun ha ↦ H φ a ((hP a).not.mp ha)⟩
  exact hC <| ComputablePred.computable_iff_re_compl_re.mpr ⟨hRE, hR.of_eq h⟩

/-- If r.e. but not recursive predicate `P` on `ℕ` exists, then implies incompleteness. -/
lemma incomplete_of_REPred_not_ComputablePred_Nat
    {P : ℕ → Prop} (hRE : REPred P) (hC : ¬ComputablePred P) : Entailment.Incomplete T := by
  obtain ⟨φ, a, hφ₁, hφ₂⟩ := incomplete_of_REPred_not_ComputablePred_Nat' T hRE hC;
  exact incomplete_def.mpr ⟨φ/[⌜a⌝], hφ₁, hφ₂⟩

/-- Recursive enumerability of a predicate on a `Primcodable` type is equivalent to
the recursive enumerability of the corresponding predicate on `ℕ` obtained by decoding. -/
lemma _root_.REPred.iff_decoded_pred {α : Type*} [Primcodable α] {A : α → Prop} :
    REPred A ↔ REPred fun n : ℕ ↦ (Encodable.decode (α := α) n).elim False A := by
  constructor
  · intro hA
    have hbind : Partrec fun n : ℕ =>
        (Encodable.decode (α := α) n : Part α).bind
          fun a => Part.assert (A a) fun _ => Part.some () :=
      (Computable.ofOption Computable.decode).bind (hA.comp Computable.snd).to₂
    exact (Partrec.dom_re hbind).of_eq fun n ↦ by
      cases Encodable.decode (α := α) n <;> simp [Part.assert]
  · intro hg
    exact REPred.of_eq
      (p := fun a => (Encodable.decode (α := α) (Encodable.encode a)).elim False A)
      (hg.comp Computable.encode) fun a ↦ by simp [Encodable.encodek]

-- `computablePred_iff_computable_decide` needs decidability of an arbitrary predicate.
open scoped Classical in
/-- Computability of a predicate on a `Primcodable` type is equivalent to
the computability of the corresponding predicate on `ℕ` obtained by decoding. -/
lemma _root_.ComputablePred.iff_decoded_pred {α : Type*} [Primcodable α] {A : α → Prop} :
    ComputablePred A ↔ ComputablePred fun n : ℕ ↦ (Encodable.decode (α := α) n).elim False A := by
  constructor
  · intro hA
    have hcomp := Computable.option_casesOn (o := fun n : ℕ => Encodable.decode (α := α) n)
      (f := fun _ => false) (g := fun _ a => decide (A a))
      Computable.decode (Computable.const false) (hA.decide.comp Computable.snd)
    exact computablePred_iff_computable_decide.mpr <| hcomp.of_eq fun n ↦ by
      cases Encodable.decode (α := α) n
      · exact (decide_eq_false_iff_not.mpr not_false).symm
      · rfl
  · intro hg
    have hdec : Computable fun a : α =>
        decide ((Encodable.decode (α := α) (Encodable.encode a)).elim False A) :=
      hg.decide.comp Computable.encode
    exact ComputablePred.of_eq
      (p := fun a => (Encodable.decode (α := α) (Encodable.encode a)).elim False A)
      (computablePred_iff_computable_decide.mpr hdec) fun a ↦ by simp [Encodable.encodek]

/-- If an r.e. but not recursive predicate `P` on a `Primcodable` type exists,
then incompleteness follows. -/
lemma incomplete_of_REPred_not_ComputablePred {α : Type*} [Primcodable α] {P : α → Prop}
    (hRE : REPred P) (hC : ¬ComputablePred P) : Entailment.Incomplete T :=
  incomplete_of_REPred_not_ComputablePred_Nat T (REPred.iff_decoded_pred.mp hRE)
    (ComputablePred.iff_decoded_pred.not.mp hC)

/-- The halting problem is r.e. but not recursive, so Gödel's first incompleteness theorem
follows. -/
theorem incomplete_of_halting_problem : Entailment.Incomplete T :=
  incomplete_of_REPred_not_ComputablePred T
    (ComputablePred.halting_problem_re 0)
    (ComputablePred.halting_problem 0)

end FFL.FirstOrder.Arithmetic
