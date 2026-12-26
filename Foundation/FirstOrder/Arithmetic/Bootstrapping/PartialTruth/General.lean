module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Bounded
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Hierarchy
public import Foundation.FirstOrder.Arithmetic.Prenex
import Foundation.Meta.ClProver

/-!
# Satisfaction and partial truth for prenex formulas with a $\Delta_0$ matrix

`PrenexSatisfied Γ s e p` says that the formula coded by `p`, which consists of `s` alternating
blocks of like quantifiers starting with `Γ` and a $\Delta_0$ matrix, holds under the assignment
`e`. `PartialTrue Γ s` is the partial truth predicate for the codes of such sentences.

## References

- [HP98]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Bounding (HierarchySymbol)

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The assignment `e'` extends `e` by `k` entries. -/
def IsExtension (k e e' : V) : Prop := len e' = len e + k ∧ takeLast e' (len e) = e

def isExtension : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “k e e'. ∃ l, !lenDef l e ∧ !lenDef (l + k) e' ∧ !takeLastDef e e' l”

instance IsExtension.defined : 𝚺ᴬ₁-Relation₃ (IsExtension : V → V → V → Prop) via isExtension :=
  .mk fun v ↦ by
    simp [isExtension, IsExtension, eq_comm (a := v 1), eq_comm (a := len (v 1) + v 0)]

lemma isExtension_zero_iff {e e' : V} : IsExtension 0 e e' ↔ e' = e := by
  constructor;
  · rintro ⟨h₁, h₂⟩;
    simpa [show len e = len e' by simpa using h₁.symm] using h₂;
  · rintro rfl;
    simp [IsExtension];

lemma isExtension_succ_iff {k e e' : V} :
    IsExtension (k + 1) e e' ↔ ∃ x, IsExtension k (x ∷ e) e' := by
  have h (hlt : len e < len e') := takeLast_succ_of_lt hlt;
  constructor;
  · rintro ⟨h₁, h₂⟩;
    use e'.[len e' - (len e + 1)];
    exact ⟨by simp [h₁, add_assoc, add_comm k], by simp [h (by simp [h₁]), h₂]⟩;
  · rintro ⟨x, h₁, h₂⟩;
    have h₃ : len e' = len e + (k + 1) := by simpa [add_assoc, add_comm k] using h₁;
    have h₄ := (h (by simp [h₃])).symm.trans (by simpa using h₂);
    exact ⟨h₃, ((adjoin_inj _ _ _ _).mp h₄).2⟩;

def PrenexSatisfied : Polarity → ℕ → V → V → Prop
  | _, 0 => BoundedSatisfied
  | 𝚺, s + 1 => fun e p ↦ ∃ k < p, ∃ q < p, p = qqQuantItr 𝚺 (k + 1) q ∧
      IsPrenexHierarchy 𝚷 s q ∧ ∃ e', IsExtension (k + 1) e e' ∧ PrenexSatisfied 𝚷 s e' q
  | 𝚷, s + 1 => fun e p ↦ ∃ k < p, ∃ q < p, p = qqQuantItr 𝚷 (k + 1) q ∧
      IsPrenexHierarchy 𝚺 s q ∧ ∀ e', IsExtension (k + 1) e e' → PrenexSatisfied 𝚺 s e' q

@[simp] lemma PrenexSatisfied.zero_iff {Γ : Polarity} {e p : V} :
    PrenexSatisfied Γ 0 e p ↔ BoundedSatisfied e p := by
  cases Γ <;> rfl

/-- The formula defining satisfaction at level `s + 1`, from the formula `θ` defining it at
level `s`. -/
noncomputable def prenexSatisfiedSucc (s : ℕ) (θ : ArithmeticSemisentence 2) :
    Polarity → ArithmeticSemisentence 2
  | 𝚺 => “e p. ∃ k < p, ∃ q < p, !(qqQuantItrDef 𝚺) p (k + 1) q ∧
      !(isPrenexHierarchy 𝚷 s).sigma q ∧ ∃ e', !isExtension (k + 1) e e' ∧ !θ e' q”
  | 𝚷 => “e p. ∃ k < p, ∃ q < p, (∀ p', !(qqQuantItrDef 𝚷) p' (k + 1) q → p = p') ∧
      !(isPrenexHierarchy 𝚺 s).pi q ∧ ∀ e', !isExtension (k + 1) e e' → !θ e' q”

/-- The formula defining `PrenexSatisfied Γ (s + 1)`. Note the shift by one:
`prenexSatisfied Γ s` is at level `s + 1`, not `s`. -/
noncomputable def prenexSatisfied : (Γ : Polarity) → (s : ℕ) → Γᴬ_[s + 1].Semisentence 2
  | 𝚺, 0 => .mkSigma (prenexSatisfiedSucc 0 boundedSatisfied.sigma.val 𝚺)
      (by simp [prenexSatisfiedSucc])
  | 𝚷, 0 => .mkPi (prenexSatisfiedSucc 0 boundedSatisfied.pi.val 𝚷)
      (by simp [prenexSatisfiedSucc])
  | 𝚺, s + 1 => .mkSigma (prenexSatisfiedSucc (s + 1) (prenexSatisfied 𝚷 s).val 𝚺) (by
      have h : 1 ≤ s + 1 + 1 := by omega;
      simpa [prenexSatisfiedSucc, (qqQuantItrDef 𝚺).sigma_prop.mono h,
        (isPrenexHierarchy 𝚷 (s + 1)).sigma.sigma_prop.mono h, isExtension.sigma_prop.mono h] using
        (prenexSatisfied 𝚷 s).polarity_prop.accum 𝚺)
  | 𝚷, s + 1 => .mkPi (prenexSatisfiedSucc (s + 1) (prenexSatisfied 𝚺 s).val 𝚷) (by
      have h : 1 ≤ s + 1 + 1 := by omega;
      simpa [prenexSatisfiedSucc, (qqQuantItrDef 𝚷).sigma_prop.mono h,
        (isPrenexHierarchy 𝚺 (s + 1)).pi.pi_prop.mono h, isExtension.sigma_prop.mono h] using
        (prenexSatisfied 𝚺 s).polarity_prop.accum 𝚷)

mutual

instance PrenexSatisfied.sigma_defined : (s : ℕ) →
    𝚺ᴬ_[s + 1]-Relation (PrenexSatisfied 𝚺 (s + 1) : V → V → Prop) via prenexSatisfied 𝚺 s
  | 0 => .mk fun v ↦ by
    simp [prenexSatisfied, prenexSatisfiedSucc, PrenexSatisfied,
      HierarchySymbol.Semiformula.val_sigma]
  | s + 1 => .mk fun v ↦ by
    simp [prenexSatisfied, prenexSatisfiedSucc, PrenexSatisfied, (pi_defined s).df,
      HierarchySymbol.Semiformula.val_sigma]

instance PrenexSatisfied.pi_defined : (s : ℕ) →
    𝚷ᴬ_[s + 1]-Relation (PrenexSatisfied 𝚷 (s + 1) : V → V → Prop) via prenexSatisfied 𝚷 s
  | 0 => .mk fun v ↦ by
    simp [prenexSatisfied, prenexSatisfiedSucc, PrenexSatisfied]
  | s + 1 => .mk fun v ↦ by
    simp [prenexSatisfied, prenexSatisfiedSucc, PrenexSatisfied, (sigma_defined s).df]

end

instance PrenexSatisfied.sigma_definable (s : ℕ) :
    𝚺ᴬ_[s + 1]-Relation (PrenexSatisfied 𝚺 (s + 1) : V → V → Prop) :=
  (sigma_defined s).to_definable

instance PrenexSatisfied.pi_definable (s : ℕ) :
    𝚷ᴬ_[s + 1]-Relation (PrenexSatisfied 𝚷 (s + 1) : V → V → Prop) :=
  (pi_defined s).to_definable

/-! ## Partial truth -/

def PartialTrue (Γ : Polarity) (s : ℕ) (x : V) : Prop := PrenexSatisfied Γ s 0 x

/-- The formula defining `PartialTrue Γ (s + 1)`. As for `prenexSatisfied`, `partialTrue Γ s` is at
level `s + 1`, not `s`. -/
noncomputable def partialTrue (Γ : Polarity) (s : ℕ) : Γᴬ_[s + 1].Semisentence 1 :=
  .mkPolarity “x. !(prenexSatisfied Γ s).val 0 x” Γ (by simp)

instance PartialTrue.sigma_defined (s : ℕ) :
    𝚺ᴬ_[s + 1]-Predicate (PartialTrue 𝚺 (s + 1) : V → Prop) via partialTrue 𝚺 s :=
  .mk fun v ↦ by
    simp [partialTrue, PartialTrue, HierarchySymbol.Semiformula.mkPolarity,
      (PrenexSatisfied.sigma_defined s).df]

instance PartialTrue.pi_defined (s : ℕ) :
    𝚷ᴬ_[s + 1]-Predicate (PartialTrue 𝚷 (s + 1) : V → Prop) via partialTrue 𝚷 s :=
  .mk fun v ↦ by
    simp [partialTrue, PartialTrue, HierarchySymbol.Semiformula.mkPolarity,
      (PrenexSatisfied.pi_defined s).df]

instance PartialTrue.sigma_definable (s : ℕ) :
    𝚺ᴬ_[s + 1]-Predicate (PartialTrue 𝚺 (s + 1) : V → Prop) :=
  (PartialTrue.sigma_defined s).to_definable

instance PartialTrue.pi_definable (s : ℕ) :
    𝚷ᴬ_[s + 1]-Predicate (PartialTrue 𝚷 (s + 1) : V → Prop) :=
  (PartialTrue.pi_defined s).to_definable

@[simp] lemma PartialTrue.zero_iff {Γ : Polarity} {x : V} : PartialTrue Γ 0 x ↔ BoundedTrue x := by
  simp [PartialTrue, BoundedTrue]

/-! ## Agreement with truth in models of `𝗜𝚺₁` -/

private lemma exists_exs_of_quote_eq {n : ℕ} {φ : ArithmeticSemisentence n} {q : V}
    (h : (⌜φ⌝ : V) = ^∃ q) : ∃ ψ, φ = ∃¹ ψ ∧ q = ⌜ψ⌝ := by
  cases φ using Semiformula.cases' with
  | hexs ψ => exact ⟨ψ, rfl, by simpa using h.symm⟩;
  | _ =>
    simp [Sentence.quote_def, qqVerum, qqFalsum, qqRel, qqNRel, qqAnd, qqOr, qqAll, qqExs] at h;

private lemma exists_all_of_quote_eq {n : ℕ} {φ : ArithmeticSemisentence n} {q : V}
    (h : (⌜φ⌝ : V) = ^∀ q) : ∃ ψ, φ = ∀¹ ψ ∧ q = ⌜ψ⌝ := by
  cases φ using Semiformula.cases' with
  | hall ψ => exact ⟨ψ, rfl, by simpa using h.symm⟩;
  | _ =>
    simp [Sentence.quote_def, qqVerum, qqFalsum, qqRel, qqNRel, qqAnd, qqOr, qqAll, qqExs] at h;

section

variable {s : ℕ} {P : V → V → Prop} {Q : V → Prop}

private lemma exists_isExtension_iff {q : V}
    (H : ∀ {n : ℕ} (φ : ArithmeticSemisentence n), q = ⌜φ⌝ →
      ∀ v : Fin n → V, P (matrixToVec v) q ↔ V ⊧/v φ) :
    ∀ (k : ℕ) {n : ℕ} (φ : ArithmeticSemisentence n), (⌜φ⌝ : V) = qqQuantItr 𝚺 (k : V) q →
      ∀ v : Fin n → V, (∃ e, IsExtension (k : V) (matrixToVec v) e ∧ P e q) ↔ V ⊧/v φ
  | 0, n, φ, h, v => by
    simpa [isExtension_zero_iff] using H φ (by simpa using h.symm) v
  | k + 1, n, φ, h, v => by
    obtain ⟨ψ, rfl, hψ⟩ := exists_exs_of_quote_eq (q := qqQuantItr 𝚺 (k : V) q) (by simpa using h);
    have ih (x : V) := exists_isExtension_iff H k ψ hψ.symm (x :> v);
    simp only [matrixToVec_succ, Matrix.vecHead, Matrix.vecTail] at ih;
    simp [isExtension_succ_iff, ← ih, Function.comp_def];
    grind;

private lemma forall_isExtension_iff {q : V}
    (H : ∀ {n : ℕ} (φ : ArithmeticSemisentence n), q = ⌜φ⌝ →
      ∀ v : Fin n → V, P (matrixToVec v) q ↔ V ⊧/v φ) :
    ∀ (k : ℕ) {n : ℕ} (φ : ArithmeticSemisentence n), (⌜φ⌝ : V) = qqQuantItr 𝚷 (k : V) q →
      ∀ v : Fin n → V, (∀ e, IsExtension (k : V) (matrixToVec v) e → P e q) ↔ V ⊧/v φ
  | 0, n, φ, h, v => by
    simpa [isExtension_zero_iff] using H φ (by simpa using h.symm) v
  | k + 1, n, φ, h, v => by
    obtain ⟨ψ, rfl, hψ⟩ := exists_all_of_quote_eq (q := qqQuantItr 𝚷 (k : V) q) (by simpa using h);
    have ih (x : V) := forall_isExtension_iff H k ψ hψ.symm (x :> v);
    simp only [matrixToVec_succ, Matrix.vecHead, Matrix.vecTail] at ih;
    simpa [isExtension_succ_iff, ← ih, Function.comp_def] using forall_comm

end

section prenexHierarchy

variable {Γ : Polarity} {s : ℕ} {σ : ArithmeticSentence}

theorem prenexSatisfied_quote_iff {n : ℕ} {φ : ArithmeticSemisentence n}
    (h : ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s φ) (v : Fin n → V) :
    PrenexSatisfied Γ s (matrixToVec v) (⌜φ⌝ : V) ↔ V ⊧/v φ := by
  induction s generalizing Γ n with
  | zero =>
    simpa using boundedSatisfied_quote_iff (Bounding.PrenexHierarchy.zero_iff_bounded.mp h) v;
  | succ s ih =>
    have hnat {k : V} (hk : k < ⌜φ⌝) : ∃ m : ℕ, k = m :=
      eq_nat_of_lt_nat (n := ⌜φ⌝) (by simpa [Sentence.coe_quote_eq_quote] using hk);
    have H {q : V} (hq : IsPrenexHierarchy Γ.alt s q) {n : ℕ} (ψ : ArithmeticSemisentence n)
        (e : q = ⌜ψ⌝) (v : Fin n → V) : PrenexSatisfied Γ.alt s (matrixToVec v) q ↔ V ⊧/v ψ := by
      subst e;
      exact ih ((isPrenexHierarchy_quote_iff ψ).mp hq) v;
    have h₀ := ((isPrenexHierarchy_quote_iff (V := V) φ).mpr h).exists_eq_qqQuantItr;
    have h₁ {R : V → V → Prop}
        (hR : ∀ k < ⌜φ⌝, ∀ q, ⌜φ⌝ = qqQuantItr Γ (k + 1) q → IsPrenexHierarchy Γ.alt s q →
          (R k q ↔ V ⊧/v φ)) :
        (∃ k < ⌜φ⌝, ∃ q < ⌜φ⌝, ⌜φ⌝ = qqQuantItr Γ (k + 1) q ∧ IsPrenexHierarchy Γ.alt s q ∧
          R k q) ↔ V ⊧/v φ := by
      grind;
    cases Γ with
    | sigma =>
      apply h₁;
      intro k hk q e hq;
      obtain ⟨m, rfl⟩ := hnat hk;
      simpa using exists_isExtension_iff (H hq) (m + 1) φ (by simpa using e) v;
    | pi =>
      apply h₁;
      intro k hk q e hq;
      obtain ⟨m, rfl⟩ := hnat hk;
      simpa using forall_isExtension_iff (H hq) (m + 1) φ (by simpa using e) v;

theorem partialTrue_quote_iff (h : ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s σ) :
    PartialTrue Γ s (⌜σ⌝ : V) ↔ V↓[ℒₒᵣ] ⊧ σ := by
  simpa [PartialTrue, models_iff] using prenexSatisfied_quote_iff (V := V) h ![]

theorem _root_.FFL.FirstOrder.Arithmetic.ISigma1.provable_partialTrue_iff
    (h : ℬ[<, ℒₒᵣ].PrenexHierarchy Γ (s + 1) σ) :
    𝗜𝚺₁ ⊢ (partialTrue Γ s).val/[⌜σ⌝] 🡘 σ :=
  Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
    cases Γ <;> simpa [models_iff, (PartialTrue.sigma_defined s).df,
      (PartialTrue.pi_defined s).df] using partialTrue_quote_iff (V := V) h

theorem provable_partialTrue_iff_of_hierarchy (T : ArithmeticTheory) [𝗕𝚺(s + 1) ⪯ T] [𝗜𝚺₁ ⪯ T]
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ (s + 1) σ) :
    T ⊢ (partialTrue Γ s).val/[⌜h.alternatingPrenex.val⌝] 🡘 σ := by
  have h₁ : T ⊢ σ 🡘 h.alternatingPrenex.val := h.provable_alternatingPrenex T;
  have h₂ : T ⊢ (partialTrue Γ s).val/[⌜h.alternatingPrenex.val⌝] 🡘 h.alternatingPrenex.val :=
    Entailment.WeakerThan.pbl
      (ISigma1.provable_partialTrue_iff h.alternatingPrenex.val_prenexHierarchy);
  cl_prover [h₁, h₂]

lemma _root_.FFL.FirstOrder.Arithmetic.Peano.provable_partialTrue_iff_of_hierarchy
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ (s + 1) σ) :
    𝗣𝗔 ⊢ (partialTrue Γ s).val/[⌜h.alternatingPrenex.val⌝] 🡘 σ :=
  Bootstrapping.provable_partialTrue_iff_of_hierarchy 𝗣𝗔 h

lemma _root_.FFL.FirstOrder.Arithmetic.ISigma1.provable_partialTrue_iff_of_hierarchy
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ 1 σ) :
    𝗜𝚺₁ ⊢ (partialTrue Γ 0).val/[⌜h.alternatingPrenex.val⌝] 🡘 σ :=
  Bootstrapping.provable_partialTrue_iff_of_hierarchy 𝗜𝚺₁ h

theorem provable_boundedTrue_iff_of_hierarchy (T : ArithmeticTheory) [𝗜𝚺₁ ⪯ T]
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ 0 σ) : T ⊢ boundedTrue.val/[⌜σ⌝] 🡘 σ :=
  Entailment.WeakerThan.pbl <|
    ISigma1.provable_boundedTrue_iff (Bounding.Hierarchy.zero_iff_bounded.mp h)

end prenexHierarchy

end FFL.FirstOrder.Arithmetic.Bootstrapping
