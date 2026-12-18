module

public import Foundation.FirstOrder.Arithmetic.Basic
public import Foundation.FirstOrder.LK.FiniteModel

@[expose] public section
/-!
# Cobham's theory $\mathsf{R_0}$

$\mathsf{R_0}$ is locally finitely satisfiable but has no finite model, hence it is not finitely
axiomatizable.

## References

- [Vis14]
-/

noncomputable section

namespace FFL.FirstOrder.Arithmetic

inductive IsR0Axiom : Sentence ℒₒᵣ → Prop
  | equal : ∀ φ ∈ 𝗘𝗤 ℒₒᵣ, IsR0Axiom φ
  | Ω₁ (n m : ℕ) : IsR0Axiom “↑n + ↑m = ↑(n + m)”
  | Ω₂ (n m : ℕ) : IsR0Axiom “↑n * ↑m = ↑(n * m)”
  | Ω₃ (n : ℕ) : IsR0Axiom “∀ x, x < ↑n ↔ ⋁ i < n, x = ↑i”

abbrev R0 : ArithmeticTheory := Set.ofPred IsR0Axiom

notation "𝗥₀" => R0

namespace R0

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗥₀ :=
  Entailment.WeakerThan.ofSubset <| fun φ hp ↦ IsR0Axiom.equal φ hp

instance : ℕ↓[ℒₒᵣ] ⊧* 𝗥₀ := ⟨by
  intro σ h
  rcases h <;> try { simp [models_iff]; done }
  case equal h =>
    have : ℕ↓[ℒₒᵣ] ⊧* (𝗘𝗤 ℒₒᵣ : ArithmeticTheory) := inferInstance
    simpa [models_iff] using models_theory_iff.mp this _ h⟩

end R0

section model

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗥₀]

open Language ORingStructure

lemma numeral_add_numeral (n m : ℕ) : (numeral n : M) + numeral m = numeral (n + m) := by
  simpa [models_iff] using Theory.models M _ (IsR0Axiom.Ω₁ n m)

lemma numeral_mul_numeral (n m : ℕ) : (numeral n : M) * numeral m = numeral (n * m) := by
  simpa [models_iff] using Theory.models M _ (IsR0Axiom.Ω₂ n m)

lemma lt_numeral_iff {x : M} {n : ℕ} : x < numeral n ↔ ∃ i : Fin n, x = numeral i := by
  have := by simpa [models_iff] using Theory.models M _ (IsR0Axiom.Ω₃ n)
  constructor
  · intro hx
    rcases (this x).mp hx with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact (this (numeral i)).mpr ⟨i, by simp, rfl⟩

lemma not_numeral_lt_self (n : ℕ) : ¬(numeral n : M) < numeral n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases lt_numeral_iff.mp h with ⟨i, hi⟩
    exact ih i i.isLt (hi ▸ h)

lemma numeral_ne_numeral_of_ne {n m : ℕ} (h : n ≠ m) : (numeral n : M) ≠ numeral m := by
  rcases Nat.lt_or_gt_of_ne h with hnm | hnm
  · intro he
    exact not_numeral_lt_self n (he ▸ lt_numeral_iff.mpr ⟨⟨n, hnm⟩, by simp⟩)
  · intro he
    exact not_numeral_lt_self m (he ▸ lt_numeral_iff.mpr ⟨⟨m, hnm⟩, by simp⟩)

@[simp] lemma numeral_inj_iff {n m : ℕ} : (numeral n : M) = numeral m ↔ n = m :=
  ⟨by contrapose; exact numeral_ne_numeral_of_ne, by rintro rfl; rfl⟩

@[simp] lemma numeral_lt_numeral_iff {n m : ℕ} : (numeral n : M) < numeral m ↔ n < m :=
  ⟨by contrapose
      intro h H
      rcases lt_numeral_iff.mp H with ⟨i, hi⟩
      rcases numeral_inj_iff.mp hi
      exact (lt_self_iff_false m).mp (lt_of_le_of_lt (Nat.le_of_not_gt h) i.prop),
   fun h ↦ lt_numeral_iff.mpr ⟨⟨n, h⟩, by simp⟩⟩

lemma val_numeral {n : ℕ} {ξ : Type*} (bv : Fin n → ℕ) (fv : ξ → ℕ) (t : ArithmeticSemiterm ξ n) :
    t.val (M := M) (numeral ∘ bv) (numeral ∘ fv) = numeral (t.val bv fv) :=
  match t with
  |                         #_ => by simp
  |                         &_ => by simp
  | .func Language.Zero.zero _ => by simp [Matrix.empty_eq]
  |   .func Language.One.one _ => by simp [Matrix.empty_eq]
  |   .func Language.Add.add v => by
      simp [Semiterm.val_func, val_numeral _ _ (v 0), val_numeral _ _ (v 1), numeral_add_numeral]
  |   .func Language.Mul.mul v => by
      simp [Semiterm.val_func, val_numeral _ _ (v 0), val_numeral _ _ (v 1), numeral_mul_numeral]

lemma bold_sigma_one_completeness {ξ : Type*} {n : ℕ} {φ : ArithmeticSemiformula ξ n}
    (hp : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) {bv : Fin n → ℕ} {fv : ξ → ℕ} :
    φ.Eval bv fv → φ.Eval (M := M) (numeral ∘ bv) (numeral ∘ fv) := by
  revert bv
  induction hp using Bounding.Hierarchy.sigma₁_induction with
  | verum => simp
  | falsum => simp
  | rel _ _ r v =>
    cases r <;>
      obtain ⟨t₁, t₂, rfl⟩ : ∃ t₁ t₂, v = ![t₁, t₂] := ⟨v 0, v 1, Matrix.fun_eq_vec_two v⟩ <;>
      intro bv e <;> simp_all [val_numeral]
  | nrel _ _ r v =>
    cases r <;>
      obtain ⟨t₁, t₂, rfl⟩ : ∃ t₁ t₂, v = ![t₁, t₂] := ⟨v 0, v 1, Matrix.fun_eq_vec_two v⟩ <;>
      intro bv e <;> simp_all [val_numeral]
  | and _ _ _ _ _ ihφ ihψ => intro bv; simp; grind
  | or _ _ _ _ _ ihφ ihψ => intro bv; simp; grind
  | ball R hR n t φ _ ihp =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    intro bv
    suffices
      (∀ x < t.val bv fv, (φ.Eval (x :> bv) fv)) →
       ∀ x < numeral (t.val bv fv), (φ.Eval (x :> numeral ∘ bv) (numeral ∘ fv)) by
      simpa [Semiformula.Operator.lt_def, val_numeral]
    intro hp x hx
    rcases lt_numeral_iff.mp hx with ⟨x, rfl⟩
    simpa [Matrix.comp_vecCons''] using ihp (hp x (by simp))
  | exs n φ _ ihp =>
    simp only [Semiformula.eval_ex, Nat.succ_eq_add_one, forall_exists_index]
    intro e x hp
    exact ⟨numeral x, by simpa [Matrix.comp_vecCons''] using ihp hp⟩
  | operator R hR n t =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    intro bv e
    simp_all [Semiformula.Operator.lt_def, val_numeral]

lemma R0.model_complete {σ : ArithmeticSentence} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    ℕ↓[ℒₒᵣ] ⊧ σ → M↓[ℒₒᵣ] ⊧ σ := by
  suffices σ.Evalb (M := ℕ) ![] → σ.Evalb (M := M) ![] by simpa [models_iff]
  intro h
  simpa [Matrix.empty_eq, Empty.eq_elim] using bold_sigma_one_completeness hσ h

variable (M)

lemma nat_extention_sigmaOne {σ : ArithmeticSentence} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    ℕ↓[ℒₒᵣ] ⊧ σ → M↓[ℒₒᵣ] ⊧ σ := fun h ↦ by
  simpa [Matrix.empty_eq] using R0.model_complete (M := M) hσ h

lemma nat_extention_piOne {σ : ArithmeticSentence} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 σ) :
    M↓[ℒₒᵣ] ⊧ σ → ℕ↓[ℒₒᵣ] ⊧ σ := by
  contrapose
  simpa using nat_extention_sigmaOne M (σ := ∼σ) (by simpa using hσ)

variable {M}

lemma bold_sigma_one_completeness' {n} {σ : ArithmeticSemisentence n}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) {bv} :
    σ.Evalb (M := ℕ) bv → σ.Evalb (M := M) (numeral ∘ bv) := fun h ↦ by
  simpa [Empty.eq_elim] using
    bold_sigma_one_completeness (M := M) (φ := σ) hσ (fv := Empty.elim) (bv := bv) h

lemma R0.models_iff_of_Sigma0 {n} {σ : ArithmeticSemisentence n}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 σ) {bv : Fin n → ℕ} :
    σ.Evalb (M := M) (numeral ∘ bv) ↔ σ.Evalb (M := ℕ) bv := by
  constructor
  · intro h
    by_contra h'
    have := bold_sigma_one_completeness' (M := M) (σ := ∼σ) (by simpa using hσ.of_zero)
      (bv := bv) (by simpa using h')
    simp_all
  · exact bold_sigma_one_completeness' hσ.of_zero

instance consistent : Entailment.Consistent 𝗥₀ :=
  let : ℕ↓[ℒₒᵣ] ⊧* 𝗥₀ := inferInstance
  Sound.consistent_of_satisfiable ⟨_, this⟩

end model

variable {T : ArithmeticTheory} [𝗥₀ ⪯ T]

theorem sigma_one_completeness {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    ℕ↓[ℒₒᵣ] ⊧ σ → T ⊢ σ := fun H =>
  haveI : 𝗘𝗤 _ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗥₀) inferInstance inferInstance
  complete.{0} _ _ <| fun M _ _ ↦ by
    have : M↓[ℒₒᵣ] ⊧* 𝗥₀ := ModelsTheory.of_provably_subtheory M 𝗥₀ T inferInstance
    exact R0.model_complete hσ H

open Classical in
theorem sigma_one_completeness_iff [T.SoundOnHierarchy 𝚺 1] {σ : ArithmeticSentence}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    ℕ↓[ℒₒᵣ] ⊧ σ ↔ T ⊢ σ :=
  haveI : 𝗥₀ ⪯ T := Entailment.WeakerThan.trans (𝓣 := T) inferInstance inferInstance
  ⟨fun h ↦ sigma_one_completeness hσ h, fun h ↦ T.soundOnHierarchy 𝚺 1 h (by simp [hσ])⟩

/-!
## Unprovable theorems of $\mathsf{R}_0$

$\omega + 1$ (the structure of order type $\omega + 1$) is a models of $\mathsf{R}_0$.
-/

/-! ω + 1 models 𝗥₀ -/
namespace R0.Countermodel

def OmegaAddOne := Option ℕ

namespace OmegaAddOne

instance : NatCast OmegaAddOne := ⟨fun i ↦ .some i⟩

instance (n : ℕ) : OfNat OmegaAddOne n := ⟨.some n⟩

instance : Top OmegaAddOne := ⟨.none⟩

instance : ORingStructure OmegaAddOne where
  add a b :=
    match a, b with
    | .some i, .some j => i + j
    |   .none,       _ => 0
    |       _,   .none => 0
  mul a b :=
    match a, b with
    | .some i, .some j => (i * j)
    |   .none,       _ => 0
    |       _,   .none => 0
  lt a b :=
    match a, b with
    | .some i, .some j => i < j
    |   .none,       _ => False
    | .some _,   .none => True

@[simp] lemma coe_zero : (↑(0 : ℕ) : OmegaAddOne) = 0 := rfl

@[simp] lemma coe_one : (↑(1 : ℕ) : OmegaAddOne) = 1 := rfl

@[simp] lemma coe_add (a b : ℕ) : ↑(a + b) = ((↑a + ↑b) : OmegaAddOne) := rfl

@[simp] lemma coe_mul (a b : ℕ) : ↑(a * b) = ((↑a * ↑b) : OmegaAddOne) := rfl

@[simp] lemma lt_coe_iff (n m : ℕ) : (n : OmegaAddOne) < (m : OmegaAddOne) ↔ n < m := by rfl

@[simp] lemma not_top_lt (n : ℕ) : ¬⊤ < (n : OmegaAddOne) := by rintro ⟨⟩

@[simp] lemma lt_top (n : ℕ) : (n : OmegaAddOne) < ⊤ := by trivial

@[simp] lemma top_add_zero : (⊤ : OmegaAddOne) + 0 = 0 := by rfl

lemma exists_add_zero_ne_self : ∃ x : OmegaAddOne, x + 0 ≠ x :=
  ⟨⊤, by simp⟩

@[simp] lemma numeral_eq (n : ℕ) : (ORingStructure.numeral n : OmegaAddOne) = n :=
  match n with
  |     0 => rfl
  |     1 => rfl
  | n + 2 => by simp [ORingStructure.numeral, numeral_eq (n + 1)]; rfl

@[simp] lemma coe_inj_iff (n m : ℕ) :
    (↑n : OmegaAddOne) = (↑m : OmegaAddOne) ↔ n = m := Option.some_inj

def cases' {P : OmegaAddOne → Sort*}
    (nat : (n : ℕ) → P n)
    (top : P ⊤) : ∀ x : OmegaAddOne, P x
  | .some n => nat n
  |   .none => top

instance : OmegaAddOne↓[ℒₒᵣ] ⊧* 𝗥₀ := ⟨by
  intro σ h
  rcases h
  case equal h =>
    have : OmegaAddOne↓[ℒₒᵣ] ⊧* (𝗘𝗤 _ : ArithmeticTheory) := inferInstance
    exact models_theory_iff.mp this _ h
  case Ω₃ n =>
    suffices ∀ x : OmegaAddOne, x < ↑n ↔ ∃ i < n, x = ↑i by simpa [models_iff]
    intro x
    cases x using cases' <;> simp
  all_goals simp [models_iff]⟩

end OmegaAddOne

end Countermodel

lemma unprovable_addZero : 𝗥₀ ⊬ “∀ x, x + 0 = x” :=
  unprovable_of_countermodel _ (M := Countermodel.OmegaAddOne) <| by
    simpa [notModels_iff] using Countermodel.OmegaAddOne.exists_add_zero_ne_self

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

lemma unprovable_comparable_zero : 𝗥₀ ⊬ “∀ x, x ≤ 0 ∨ 0 ≤ x” :=
  unprovable_of_countermodel _ (M := Countermodel.NatIsolated) <| by
    simpa [notModels_iff, Semiformula.Operator.LE.sentence_eq, Semiformula.Operator.val,
      Semiformula.Operator.Eq.sentence_eq, Semiformula.Operator.LT.sentence_eq]
      using ⟨⊤, by simpa using (⟨nofun, nofun⟩ :
        ¬(⊤ : Countermodel.NatIsolated) < 0 ∧ ¬0 < (⊤ : Countermodel.NatIsolated))⟩

end R0

section finiteAxiomatizability

namespace R0

private lemma val_numeral {N : ℕ} :
    (n : ℕ) → (ORingStructure.numeral n : Fin (N + 1)).val = n % (N + 1)
  | 0 => by simp [ORingStructure.numeral]
  | 1 => by simp [ORingStructure.numeral]
  | n + 2 => by
    rw [ORingStructure.numeral, Fin.val_add, val_numeral (n + 1), Fin.val_one', ← Nat.add_mod]

lemma eventually_models {σ : ArithmeticSentence} (hσ : σ ∈ 𝗥₀) :
    ∀ᶠ N in Filter.atTop, (Fin (N + 1))↓[ℒₒᵣ] ⊧ σ := by
  cases hσ
  case equal h =>
    exact .of_forall fun N ↦ Theory.models (Fin (N + 1)) (𝗘𝗤 ℒₒᵣ : ArithmeticTheory) h
  case Ω₁ n m =>
    exact .of_forall fun N ↦ by
      simp [models_iff, Fin.ext_iff, Fin.val_add, val_numeral, Nat.add_mod]
  case Ω₂ n m =>
    exact .of_forall fun N ↦ by
      simp [models_iff, Fin.ext_iff, Fin.val_mul, val_numeral, Nat.mul_mod]
  case Ω₃ n =>
    filter_upwards [Filter.eventually_ge_atTop n] with N hN
    suffices ∀ x : Fin (N + 1), ↑x < n ↔ ∃ i < n, ↑x = i % (N + 1) by
      simpa [models_iff, Fin.ext_iff, Fin.lt_def, val_numeral,
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le hN)]
    intro x
    constructor
    · intro hx
      exact ⟨x, hx, (Nat.mod_eq_of_lt x.isLt).symm⟩
    · rintro ⟨i, hi, hx⟩
      rw [hx, Nat.mod_eq_of_lt (by omega)]
      exact hi

theorem locallyFinitelySatisfiable : (𝗥₀ : ArithmeticTheory).LocallyFinitelySatisfiable :=
  Theory.LocallyFinitelySatisfiable.of_eventually (fun N ↦ Fin (N + 1)) fun _ hσ ↦
    eventually_models hσ

lemma provable_numeral_ne {n m : ℕ} (h : n ≠ m) : 𝗥₀ ⊢ “↑n ≠ ↑m” :=
  complete.{0} _ _ fun W _ _ ↦ by simpa [models_iff] using numeral_ne_numeral_of_ne (M := W) h

lemma not_hasFiniteModel : ¬(𝗥₀ : ArithmeticTheory).HasFiniteModel := by
  intro h
  obtain ⟨V, _, _, _, _, hV⟩ := h.exists_eq
  apply not_injective_infinite_finite fun n : ℕ ↦ (Semiterm.Operator.numeral ℒₒᵣ n).val (M := V) ![]
  intro n m hnm
  by_contra h
  simpa [models_iff, hnm] using models_of_provable hV (provable_numeral_ne h)

theorem not_finiteAxiomatizable : ¬Entailment.FiniteAxiomatizable (𝗥₀ : ArithmeticTheory) :=
  locallyFinitelySatisfiable.{0}.not_finiteAxiomatizable not_hasFiniteModel

end R0

end finiteAxiomatizability

end FFL.FirstOrder.Arithmetic

end
