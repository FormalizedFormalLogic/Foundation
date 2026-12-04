module

public import Foundation.FirstOrder.LK.Interpretation
public import Foundation.FirstOrder.Arithmetic.R0.Undecidability

/-!
# The theory $\mathsf{R}$ of Tarski, Mostowski and Robinson

$\mathsf{R}$ is mutually interpretable with $\mathsf{R}_0$, and it is essentially undecidable.

## References

- [TMR53]
- [JS83]
- [Sve08]
- [Hor11]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open DirectTranslation ORingStructure

inductive IsRAxiom : ArithmeticSentence → Prop
  | r0 : ∀ φ ∈ 𝗥₀, IsRAxiom φ
  | Ω₅ (n : ℕ) : IsRAxiom “∀ x, x ≤ ↑n ∨ ↑n ≤ x”

abbrev R : ArithmeticTheory := Set.ofPred IsRAxiom

notation "𝗥" => R

namespace R

instance : 𝗥₀ ⪯ 𝗥 := Entailment.WeakerThan.ofSubset IsRAxiom.r0

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗥 := Entailment.WeakerThan.trans (𝓣 := 𝗥₀) inferInstance inferInstance

section

variable {M : Type*} [ORingStructure M]

lemma models_iff_models_R0 : M↓[ℒₒᵣ] ⊧* 𝗥 ↔
    M↓[ℒₒᵣ] ⊧* 𝗥₀ ∧ ∀ (n : ℕ) (x : M), x = numeral n ∨ x < numeral n ∨ numeral n < x := by
  have hΩ (n : ℕ) : M↓[ℒₒᵣ] ⊧ (“∀ x, x ≤ ↑n ∨ ↑n ≤ x” : ArithmeticSentence) ↔
      ∀ x : M, x = numeral n ∨ x < numeral n ∨ numeral n < x := by
    simp [models_iff, Semiformula.Operator.LE.sentence_eq, Semiformula.Operator.val,
      Semiformula.Operator.Eq.sentence_eq, Semiformula.Operator.LT.sentence_eq]
    grind
  constructor
  · intro h
    and_intros
    · exact models_of_ss h IsRAxiom.r0
    · exact fun n ↦ (hΩ n).mp <| Theory.models M _ (IsRAxiom.Ω₅ n)
  · rintro ⟨h₀, h⟩
    constructor
    rintro σ (⟨_, hσ⟩ | n)
    · exact models_theory_iff.mp h₀ _ hσ
    · exact (hΩ n).mpr (h n)

instance [M↓[ℒₒᵣ] ⊧* 𝗥] : M↓[ℒₒᵣ] ⊧* 𝗥₀ := (models_iff_models_R0.mp inferInstance).1

end

instance : ℕ↓[ℒₒᵣ] ⊧* 𝗥 := by
  apply models_iff_models_R0.mpr;
  and_intros
  · infer_instance
  · intro n x
    simpa using Nat.lt_trichotomy x n |>.elim (Or.inr ∘ Or.inl) (Or.imp_right Or.inr)

instance : Entailment.Consistent 𝗥 := Sound.consistent_of_satisfiable ⟨_,
  show ℕ↓[ℒₒᵣ] ⊧* 𝗥 by exact inferInstance
⟩

instance : 𝗥 ⪯ 𝗤 := weakerThan_of_models.{0} _ _ fun M _ _ ↦ by
  have succ_add (d : M) (n : ℕ) : d + 1 + numeral n = d + numeral n + 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [← numeral_add_one, Arithmetic.add_succ, ih, Arithmetic.add_succ]
  apply models_iff_models_R0.mpr;
  constructor;
  · infer_instance;
  · intro n x;
    induction n with
    | zero =>
      rcases zero_or_succ x with rfl | ⟨y, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr <| Or.inr <| Arithmetic.lt_def.mpr ⟨y, by simp⟩
    | succ n ih =>
      rcases ih with rfl | h | h
      · exact Or.inr <| Or.inl <| numeral_lt_of_lt (by omega)
      · obtain ⟨m, hm, rfl⟩ := iff_lt_numeral_exists_numeral.mp h
        exact Or.inr <| Or.inl <| numeral_lt_of_lt (by omega)
      · obtain ⟨c, rfl⟩ := Arithmetic.lt_def.mp h
        rcases zero_or_succ c with rfl | ⟨d, rfl⟩
        · exact Or.inl <| by rw [numeral_add_one, numeral_zero_add]
        · refine Or.inr <| Or.inr <| Arithmetic.lt_def.mpr ⟨d, ?_⟩
          rw [numeral_add_one n, succ_add, Arithmetic.add_succ]

instance : R0.Countermodel.OmegaAddOne↓[ℒₒᵣ] ⊧* 𝗥 :=
  models_iff_models_R0.mpr ⟨inferInstance, fun n x ↦ by
    cases x using R0.Countermodel.OmegaAddOne.cases' <;> simp; omega⟩

lemma unprovable_addZero : 𝗥 ⊬ “∀ x, x + 0 = x” :=
  unprovable_of_countermodel _ (M := R0.Countermodel.OmegaAddOne) <| by
    simpa [notModels_iff] using R0.Countermodel.OmegaAddOne.exists_add_zero_ne_self

instance : 𝗥 ⪱ 𝗤 :=
  Entailment.StrictlyWeakerThan.of_unprovable_provable
    unprovable_addZero (Entailment.by_axm IsRobinsonQAxiom.addZero)

namespace Countermodel

def NatIsolated := Option ℕ

namespace NatIsolated

instance : NatCast NatIsolated := ⟨fun i ↦ .some i⟩

instance (n : ℕ) : OfNat NatIsolated n := ⟨.some n⟩

instance : Top NatIsolated := ⟨.none⟩

instance : ORingStructure NatIsolated where
  add a b :=
    match a, b with
    | .some i, .some j => i + j
    |       _,       _ => ⊤
  mul a b :=
    match a, b with
    | .some i, .some j => (i * j)
    |       _,       _ => ⊤
  lt a b :=
    match a, b with
    | .some i, .some j => i < j
    |       _,       _ => False

@[simp] lemma coe_zero : (↑(0 : ℕ) : NatIsolated) = 0 := rfl

@[simp] lemma coe_one : (↑(1 : ℕ) : NatIsolated) = 1 := rfl

@[simp] lemma coe_add (a b : ℕ) : ↑(a + b) = ((↑a + ↑b) : NatIsolated) := rfl

@[simp] lemma coe_mul (a b : ℕ) : ↑(a * b) = ((↑a * ↑b) : NatIsolated) := rfl

@[simp] lemma lt_coe_iff (n m : ℕ) : (n : NatIsolated) < (m : NatIsolated) ↔ n < m := by rfl

@[simp] lemma not_top_lt (n : ℕ) : ¬⊤ < (n : NatIsolated) := by rintro ⟨⟩

@[simp] lemma top_ne_coe (n : ℕ) : (⊤ : NatIsolated) ≠ n := nofun

@[simp] lemma numeral_eq (n : ℕ) : (ORingStructure.numeral n : NatIsolated) = n :=
  match n with
  |     0 => rfl
  |     1 => rfl
  | n + 2 => by simp [ORingStructure.numeral, numeral_eq (n + 1)]; rfl

@[simp] lemma coe_inj_iff (n m : ℕ) :
    (↑n : NatIsolated) = (↑m : NatIsolated) ↔ n = m := Option.some_inj

def cases' {P : NatIsolated → Sort*}
    (nat : (n : ℕ) → P n)
    (top : P ⊤) : ∀ x : NatIsolated, P x
  | .some n => nat n
  |   .none => top

instance : NatIsolated↓[ℒₒᵣ] ⊧* 𝗥₀ := ⟨by
  intro σ h
  rcases h
  case equal h =>
    have : NatIsolated↓[ℒₒᵣ] ⊧* (𝗘𝗤 _ : ArithmeticTheory) := inferInstance
    exact models_theory_iff.mp this _ h
  case Ω₃ n =>
    suffices ∀ x : NatIsolated, x < ↑n ↔ ∃ i < n, x = ↑i by simpa [models_iff]
    intro x
    cases x using cases' <;> simp
  all_goals simp [models_iff]⟩

end NatIsolated

end Countermodel

end R

lemma R0.unprovable_comparable_zero : 𝗥₀ ⊬ “∀ x, x ≤ 0 ∨ 0 ≤ x” :=
  unprovable_of_countermodel _ (M := R.Countermodel.NatIsolated) <| by
    simpa [notModels_iff, Semiformula.Operator.LE.sentence_eq, Semiformula.Operator.val,
      Semiformula.Operator.Eq.sentence_eq, Semiformula.Operator.LT.sentence_eq]
      using ⟨⊤, by simpa using (⟨nofun, nofun⟩ :
        ¬(⊤ : R.Countermodel.NatIsolated) < 0 ∧ ¬0 < (⊤ : R.Countermodel.NatIsolated))⟩

instance : 𝗥₀ ⪱ 𝗥 :=
  Entailment.StrictlyWeakerThan.of_unprovable_provable
    R0.unprovable_comparable_zero (Entailment.by_axm (IsRAxiom.Ω₅ 0))

section

variable {M : Type*} [ORingStructure M]

lemma eq_numeral_or_lt_numeral_or_numeral_lt [M↓[ℒₒᵣ] ⊧* 𝗥] (n : ℕ) (x : M) :
    x = numeral n ∨ x < numeral n ∨ numeral n < x :=
  (R.models_iff_models_R0.mp inferInstance).2 n x

end

namespace R0

def cobhamTranslation : DirectTranslation 𝗥₀ ℒₒᵣ where
  domain := ⟨“x. ⊤”⟩
  rel
    | .eq => ⟨“x y. x = y”⟩
    | .lt => ⟨cobhamLTDef.val⟩
  func f := ⟨“z. z = !!(Semiterm.func f (#·.succ))”⟩
  domain_nonempty := complete.{0} _ _ fun M _ _ ↦ by
    simp [models_iff, Semiformula.Operator.val]
  func_defined f := complete.{0} _ _ fun M _ _ ↦ by
    simp [models_iff, Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq,
      Matrix.constant_eq_singleton, Function.comp_def]
  preserve_eq := complete.{0} _ _ fun M _ _ ↦ by
    simp [models_iff, Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]

namespace cobhamTranslation

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗥₀]

@[simp] private lemma val_eq {ξ n} {ε : ξ → cobhamTranslation.Model M}
    {e : Fin n → cobhamTranslation.Model M} {t : Semiterm ℒₒᵣ ξ n} :
    (t.val (M := cobhamTranslation.Model M) e ε : M) =
      t.val (M := M) (fun x ↦ e x) (fun x ↦ ε x) := by
  induction t with
  | bvar x => rfl
  | fvar x => rfl
  | func f v ih =>
    rw [Semiterm.val_func, Semiterm.val_func]
    simp only [Function.comp_def, ← ih]
    exact Model.eval_func (M := M) (π := cobhamTranslation) f _

@[simp] private lemma operator_val {k} (o : Semiterm.Operator ℒₒᵣ k)
    (v : Fin k → cobhamTranslation.Model M) :
    (Semiterm.Operator.val (M := cobhamTranslation.Model M) v o : M) =
      Semiterm.Operator.val (fun i ↦ (v i : M)) o := by
  simp [Semiterm.Operator.val, Empty.eq_elim]

@[simp] private lemma rel_lt_iff (v : Fin 2 → cobhamTranslation.Model M) :
    Tarski.Structure.rel (Language.LT.lt : Language.Rel ℒₒᵣ 2) v ↔ (v 0 : M) <ᶜ v 1 := by
  rw [Model.rel_iff, Matrix.fun_eq_vec_two (fun i ↦ (v i : M))]
  simp [cobhamTranslation, Semiformula.Operator.val]

end cobhamTranslation

end R0

instance : 𝗥₀ ⊳ 𝗥 where
  trln := R0.cobhamTranslation
  interpret_theory σ hσ := complete.{0} _ _ fun M _ _ ↦ by
    apply Model.translate_iff.mpr
    rcases hσ with ⟨_, hσ⟩ | n
    · cases hσ
      case equal hφ => exact models_theory_iff.mp inferInstance _ hφ
      case Ω₁ n m =>
        simpa [models_iff, ← Model.val_inj_iff, Matrix.comp_vecCons',
          Matrix.empty_eq, Matrix.constant_eq_singleton] using numeral_add_numeral (M := M) n m
      case Ω₂ n m =>
        simpa [models_iff, ← Model.val_inj_iff, Matrix.comp_vecCons',
          Matrix.empty_eq, Matrix.constant_eq_singleton] using numeral_mul_numeral (M := M) n m
      case Ω₃ n =>
        simpa [models_iff, ← Model.val_inj_iff, Matrix.comp_vecCons',
          Matrix.empty_eq, Semiformula.Operator.LT.sentence_eq,
          Semiformula.Operator.Eq.sentence_eq, Semiformula.Operator.val]
          using fun x : R0.cobhamTranslation.Model M ↦ cobhamLT_numeral_iff_exists (x := (x : M))
    · suffices ∀ x : R0.cobhamTranslation.Model M,
          ((x : M) = numeral n ∨ (x : M) <ᶜ numeral n) ∨
            numeral n = (x : M) ∨ numeral n <ᶜ (x : M) by
        simpa [models_iff, ← Model.val_inj_iff, Matrix.comp_vecCons',
          Matrix.empty_eq, Semiformula.Operator.LE.sentence_eq, Semiformula.Operator.LT.sentence_eq,
          Semiformula.Operator.Eq.sentence_eq, Semiformula.Operator.val]
      intro x
      by_cases h : (x : M) = numeral n
      · exact Or.inl <| Or.inl h
      · exact (cobhamLE_numeral_or n).imp (Or.inr ⟨·, h⟩) (Or.inr ⟨·, Ne.symm h⟩)

instance : 𝗥 ⊳ 𝗥₀ := DirectInterpretation.ofWeakerThan 𝗥 𝗥₀

instance : 𝗥₀ ⋈ 𝗥 := ⟨inferInstance, inferInstance⟩

instance : Entailment.EssentiallyUndecidable 𝗥 fun _ ↦ True :=
  .of_weakerThan 𝗥₀ 𝗥

end FFL.FirstOrder.Arithmetic
