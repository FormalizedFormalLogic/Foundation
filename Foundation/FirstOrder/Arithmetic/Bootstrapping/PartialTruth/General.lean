module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Bounded
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Hierarchy
public import Foundation.FirstOrder.Arithmetic.Prenex
import Foundation.Meta.ClProver

/-!
# Satisfaction and partial truth for prenex formulas with a $\Delta_0$ matrix

`AlternatingPrenexSatisfied Γ s e p` says that `Q₀ x₀ ⋯ Q_{s-1} x_{s-1} θ` holds under the
assignment `e`, where `p` codes the $\Delta_0$ matrix `θ` and the quantifiers alternate starting
with `Γ`. `PartialTrue Γ s` is the partial truth predicate for the codes of such sentences.

## References

- [HP98]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Bounding (HierarchySymbol)

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def AlternatingPrenexSatisfied : Polarity → ℕ → V → V → Prop
  | _, 0 => BoundedSatisfied
  | 𝚺, s + 1 => fun e p ↦ ∃ x, AlternatingPrenexSatisfied 𝚷 s (x ∷ e) p
  | 𝚷, s + 1 => fun e p ↦ ∀ x, AlternatingPrenexSatisfied 𝚺 s (x ∷ e) p

section
variable {Γ : Polarity} {s : ℕ} {e p : V}

@[simp] lemma AlternatingPrenexSatisfied.zero_iff :
    AlternatingPrenexSatisfied Γ 0 e p ↔ BoundedSatisfied e p := by
  cases Γ <;> rfl

@[simp] lemma AlternatingPrenexSatisfied.sigma_succ_iff :
    AlternatingPrenexSatisfied 𝚺 (s + 1) e p ↔ ∃ x, AlternatingPrenexSatisfied 𝚷 s (x ∷ e) p :=
  Iff.rfl

@[simp] lemma AlternatingPrenexSatisfied.pi_succ_iff :
    AlternatingPrenexSatisfied 𝚷 (s + 1) e p ↔ ∀ x, AlternatingPrenexSatisfied 𝚺 s (x ∷ e) p :=
  Iff.rfl

lemma not_alternatingPrenexSatisfied_of_not_isBounded (h : ¬IsBounded p) :
    ¬AlternatingPrenexSatisfied Γ s e p := by
  induction s generalizing Γ e with
  | zero => exact fun h' ↦ h (AlternatingPrenexSatisfied.zero_iff.mp h').dom.1;
  | succ s ih => cases Γ <;> simp [ih];

end

/-- The formula defining `AlternatingPrenexSatisfied Γ (s + 1)`. Note the shift by one:
`alternatingPrenexSatisfied Γ s` is at level `s + 1`, not `s`. -/
noncomputable def alternatingPrenexSatisfied :
    (Γ : Polarity) → (s : ℕ) → Γᴬ_[s + 1].Semisentence 2
  | 𝚺, 0 => .mkSigma “e p. ∃ x e', !adjoinDef e' x e ∧ !boundedSatisfied.sigma e' p”
  | 𝚷, 0 => .mkPi “e p. ∀ x e', !adjoinDef e' x e → !boundedSatisfied.pi e' p”
  | 𝚺, s + 1 => .mkSigma
      “e p. ∃ x e', !adjoinDef e' x e ∧ !(alternatingPrenexSatisfied 𝚷 s).val e' p”
      (by simpa using (alternatingPrenexSatisfied 𝚷 s).polarity_prop.accum 𝚺)
  | 𝚷, s + 1 => .mkPi
      “e p. ∀ x e', !adjoinDef e' x e → !(alternatingPrenexSatisfied 𝚺 s).val e' p”
      (by simpa using (alternatingPrenexSatisfied 𝚺 s).polarity_prop.accum 𝚷)

mutual

instance AlternatingPrenexSatisfied.sigma_defined : (s : ℕ) →
    𝚺ᴬ_[s + 1]-Relation (AlternatingPrenexSatisfied 𝚺 (s + 1) : V → V → Prop)
      via alternatingPrenexSatisfied 𝚺 s
  | 0 => .mk fun v ↦ by simp [alternatingPrenexSatisfied]
  | s + 1 => .mk fun v ↦ by simp [alternatingPrenexSatisfied, (pi_defined s).df]

instance AlternatingPrenexSatisfied.pi_defined : (s : ℕ) →
    𝚷ᴬ_[s + 1]-Relation (AlternatingPrenexSatisfied 𝚷 (s + 1) : V → V → Prop)
      via alternatingPrenexSatisfied 𝚷 s
  | 0 => .mk fun v ↦ by simp [alternatingPrenexSatisfied]
  | s + 1 => .mk fun v ↦ by simp [alternatingPrenexSatisfied, (sigma_defined s).df]

end

instance AlternatingPrenexSatisfied.sigma_definable (s : ℕ) :
    𝚺ᴬ_[s + 1]-Relation (AlternatingPrenexSatisfied 𝚺 (s + 1) : V → V → Prop) :=
  (sigma_defined s).to_definable

instance AlternatingPrenexSatisfied.pi_definable (s : ℕ) :
    𝚷ᴬ_[s + 1]-Relation (AlternatingPrenexSatisfied 𝚷 (s + 1) : V → V → Prop) :=
  (pi_defined s).to_definable

/-! ## Partial truth -/

def PartialTrue (Γ : Polarity) (s : ℕ) (x : V) : Prop :=
  ∃ θ ≤ x, x = qqToAlternatingPrenex Γ s θ ∧ AlternatingPrenexSatisfied Γ s 0 θ

/-- The formula defining `PartialTrue Γ (s + 1)`. As for `alternatingPrenexSatisfied`,
`partialTrue Γ s` is at level `s + 1`, not `s`. -/
noncomputable def partialTrue (Γ : Polarity) (s : ℕ) : Γᴬ_[s + 1].Semisentence 1 :=
  .mkPolarity
    “x. ∃ θ <⁺ x, !(qqToAlternatingPrenexDef Γ (s + 1)) x θ ∧
      !(alternatingPrenexSatisfied Γ s).val 0 θ” Γ
    (by simp)

instance PartialTrue.sigma_defined (s : ℕ) :
    𝚺ᴬ_[s + 1]-Predicate (PartialTrue 𝚺 (s + 1) : V → Prop) via partialTrue 𝚺 s :=
  .mk fun v ↦ by
    simp [partialTrue, PartialTrue, HierarchySymbol.Semiformula.mkPolarity,
      (AlternatingPrenexSatisfied.sigma_defined s).df]

instance PartialTrue.pi_defined (s : ℕ) :
    𝚷ᴬ_[s + 1]-Predicate (PartialTrue 𝚷 (s + 1) : V → Prop) via partialTrue 𝚷 s :=
  .mk fun v ↦ by
    simp [partialTrue, PartialTrue, HierarchySymbol.Semiformula.mkPolarity,
      (AlternatingPrenexSatisfied.pi_defined s).df]

instance PartialTrue.sigma_definable (s : ℕ) :
    𝚺ᴬ_[s + 1]-Predicate (PartialTrue 𝚺 (s + 1) : V → Prop) :=
  (PartialTrue.sigma_defined s).to_definable

instance PartialTrue.pi_definable (s : ℕ) :
    𝚷ᴬ_[s + 1]-Predicate (PartialTrue 𝚷 (s + 1) : V → Prop) :=
  (PartialTrue.pi_defined s).to_definable

@[simp] lemma PartialTrue.zero_iff {Γ : Polarity} {x : V} :
    PartialTrue Γ 0 x ↔ BoundedTrue x := by
  simp [PartialTrue, BoundedTrue]

/-! ## Agreement with truth in models of `𝗜𝚺₁` -/

private lemma alternatingPrenexSatisfied_quote_toAlternatingPrenex_iff : ∀ {Γ : Polarity} {s k : ℕ}
    {θ : ArithmeticSemisentence (k + s)}, ℬ[<, ℒₒᵣ].Closure θ → ∀ v : Fin k → V,
      AlternatingPrenexSatisfied Γ s (matrixToVec v) (⌜θ⌝ : V) ↔ V ⊧/v (θ.toAlternatingPrenex Γ s)
  | _, 0, _, _, hθ, v => by simpa using boundedSatisfied_quote_iff hθ v
  | Γ, s + 1, k, θ, hθ, v => by
    cases Γ <;> simp [Polarity.quantItr_succ, quote_cast (Nat.succ_add k s).symm,
      ← alternatingPrenexSatisfied_quote_toAlternatingPrenex_iff
        (closure_cast (Nat.succ_add k s).symm hθ)];

lemma quote_toAlternatingPrenex : ∀ {Γ : Polarity} {s n : ℕ} (θ : ArithmeticSemisentence (n + s)),
    (⌜θ.toAlternatingPrenex Γ s⌝ : V) = qqToAlternatingPrenex Γ s ⌜θ⌝
  | _, 0, _, _ => by simp
  | Γ, s + 1, n, θ => by
    cases Γ <;>
      simp [Polarity.quantItr_succ, quote_toAlternatingPrenex, quote_cast (Nat.succ_add n s).symm]

section alternatingPrenex

variable {Γ : Polarity} {s : ℕ} {σ : ArithmeticSentence}

theorem alternatingPrenexSatisfied_quote_iff {k : ℕ} (φ : ℬ[<, ℒₒᵣ].AlternatingPrenex Γ s Empty k)
    (v : Fin k → V) :
    AlternatingPrenexSatisfied Γ s (matrixToVec v) (⌜φ.matrix.val⌝ : V) ↔ V ⊧/v φ.val :=
  alternatingPrenexSatisfied_quote_toAlternatingPrenex_iff φ.matrix.bounded v

theorem partialTrue_quote_iff (φ : ℬ[<, ℒₒᵣ].AlternatingPrenex Γ s Empty 0) :
    PartialTrue Γ s (⌜φ.val⌝ : V) ↔ V↓[ℒₒᵣ] ⊧ φ.val := by
  simpa [PartialTrue, Bounding.AlternatingPrenex.val, quote_toAlternatingPrenex, models_iff] using
    alternatingPrenexSatisfied_quote_iff (V := V) φ ![]

theorem _root_.FFL.FirstOrder.Arithmetic.ISigma1.provable_partialTrue_iff
    (φ : ℬ[<, ℒₒᵣ].AlternatingPrenex Γ (s + 1) Empty 0) :
    𝗜𝚺₁ ⊢ (partialTrue Γ s).val/[⌜φ.val⌝] 🡘 φ.val :=
  Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
    cases Γ <;> simpa [models_iff, (PartialTrue.sigma_defined s).df,
      (PartialTrue.pi_defined s).df] using partialTrue_quote_iff (V := V) φ

theorem provable_partialTrue_iff_of_hierarchy (T : ArithmeticTheory) [𝗕𝚺(s + 1) ⪯ T] [𝗜𝚺₁ ⪯ T]
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ (s + 1) σ) :
    T ⊢ (partialTrue Γ s).val/[⌜h.alternatingPrenex.val⌝] 🡘 σ := by
  have h₁ : T ⊢ σ 🡘 h.alternatingPrenex.val := h.provable_alternatingPrenex T;
  have h₂ : T ⊢ (partialTrue Γ s).val/[⌜h.alternatingPrenex.val⌝] 🡘 h.alternatingPrenex.val :=
    Entailment.WeakerThan.pbl (ISigma1.provable_partialTrue_iff h.alternatingPrenex);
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

end alternatingPrenex

end FFL.FirstOrder.Arithmetic.Bootstrapping
