module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Bounded
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Hierarchy
public import Foundation.FirstOrder.Arithmetic.AUQF
import Foundation.Meta.ClProver

/-!
# Satisfaction and partial truth for formulas in alternating unbounded quantifier form

`AUQFSatisfied Γ s e p` says that `Q₀ x₀ ⋯ Q_{s-1} x_{s-1} θ` holds under the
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

def AUQFSatisfied : Polarity → ℕ → V → V → Prop
  | _, 0 => BoundedSatisfied
  | 𝚺, s + 1 => fun e p ↦ ∃ x, AUQFSatisfied 𝚷 s (x ∷ e) p
  | 𝚷, s + 1 => fun e p ↦ ∀ x, AUQFSatisfied 𝚺 s (x ∷ e) p

section
variable {Γ : Polarity} {s : ℕ} {e p : V}

@[simp] lemma AUQFSatisfied.zero_iff :
    AUQFSatisfied Γ 0 e p ↔ BoundedSatisfied e p := by
  cases Γ <;> rfl

@[simp] lemma AUQFSatisfied.sigma_succ_iff :
    AUQFSatisfied 𝚺 (s + 1) e p ↔ ∃ x, AUQFSatisfied 𝚷 s (x ∷ e) p :=
  Iff.rfl

@[simp] lemma AUQFSatisfied.pi_succ_iff :
    AUQFSatisfied 𝚷 (s + 1) e p ↔ ∀ x, AUQFSatisfied 𝚺 s (x ∷ e) p :=
  Iff.rfl

lemma not_AUQFSatisfied_of_not_isBounded (h : ¬IsBounded p) : ¬AUQFSatisfied Γ s e p := by
  induction s generalizing Γ e with
  | zero => exact fun h' ↦ h (AUQFSatisfied.zero_iff.mp h').dom.1;
  | succ s ih => cases Γ <;> simp [ih];

end

/-- The formula defining `AUQFSatisfied Γ (s + 1)`. Note the shift by one:
`AUQFSatisfiedDef Γ s` is at level `s + 1`, not `s`. -/
noncomputable def AUQFSatisfiedDef :
    (Γ : Polarity) → (s : ℕ) → Γᴬ_[s + 1].Semisentence 2
  | 𝚺, 0 => .mkSigma “e p. ∃ x e', !adjoinDef e' x e ∧ !boundedSatisfied.sigma e' p”
  | 𝚷, 0 => .mkPi “e p. ∀ x e', !adjoinDef e' x e → !boundedSatisfied.pi e' p”
  | 𝚺, s + 1 => .mkSigma
      “e p. ∃ x e', !adjoinDef e' x e ∧ !(AUQFSatisfiedDef 𝚷 s).val e' p”
      (by simpa using (AUQFSatisfiedDef 𝚷 s).polarity_prop.accum 𝚺)
  | 𝚷, s + 1 => .mkPi
      “e p. ∀ x e', !adjoinDef e' x e → !(AUQFSatisfiedDef 𝚺 s).val e' p”
      (by simpa using (AUQFSatisfiedDef 𝚺 s).polarity_prop.accum 𝚷)

mutual

instance AUQFSatisfied.sigma_defined : (s : ℕ) →
    𝚺ᴬ_[s + 1]-Relation (AUQFSatisfied 𝚺 (s + 1) : V → V → Prop) via AUQFSatisfiedDef 𝚺 s
  | 0 => .mk fun v ↦ by simp [AUQFSatisfiedDef]
  | s + 1 => .mk fun v ↦ by simp [AUQFSatisfiedDef, (pi_defined s).df]

instance AUQFSatisfied.pi_defined : (s : ℕ) →
    𝚷ᴬ_[s + 1]-Relation (AUQFSatisfied 𝚷 (s + 1) : V → V → Prop) via AUQFSatisfiedDef 𝚷 s
  | 0 => .mk fun v ↦ by simp [AUQFSatisfiedDef]
  | s + 1 => .mk fun v ↦ by simp [AUQFSatisfiedDef, (sigma_defined s).df]

end

instance AUQFSatisfied.sigma_definable (s : ℕ) :
    𝚺ᴬ_[s + 1]-Relation (AUQFSatisfied 𝚺 (s + 1) : V → V → Prop) :=
  (sigma_defined s).to_definable

instance AUQFSatisfied.pi_definable (s : ℕ) :
    𝚷ᴬ_[s + 1]-Relation (AUQFSatisfied 𝚷 (s + 1) : V → V → Prop) :=
  (pi_defined s).to_definable

/-! ## Partial truth -/

def PartialTrue (Γ : Polarity) (s : ℕ) (x : V) : Prop :=
  ∃ θ ≤ x, x = qqToAUQF Γ s θ ∧ AUQFSatisfied Γ s 0 θ

/-- The formula defining `PartialTrue Γ (s + 1)`. As for `AUQFSatisfiedDef`,
`partialTrue Γ s` is at level `s + 1`, not `s`. -/
noncomputable def partialTrue (Γ : Polarity) (s : ℕ) : Γᴬ_[s + 1].Semisentence 1 :=
  .mkPolarity
    “x. ∃ θ <⁺ x, !(qqToAUQFDef Γ (s + 1)) x θ ∧ !(AUQFSatisfiedDef Γ s).val 0 θ” Γ
    (by simp)

instance PartialTrue.sigma_defined (s : ℕ) :
    𝚺ᴬ_[s + 1]-Predicate (PartialTrue 𝚺 (s + 1) : V → Prop) via partialTrue 𝚺 s :=
  .mk fun v ↦ by
    simp [partialTrue, PartialTrue, HierarchySymbol.Semiformula.mkPolarity,
      (AUQFSatisfied.sigma_defined s).df]

instance PartialTrue.pi_defined (s : ℕ) :
    𝚷ᴬ_[s + 1]-Predicate (PartialTrue 𝚷 (s + 1) : V → Prop) via partialTrue 𝚷 s :=
  .mk fun v ↦ by
    simp [partialTrue, PartialTrue, HierarchySymbol.Semiformula.mkPolarity,
      (AUQFSatisfied.pi_defined s).df]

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

private lemma AUQFSatisfied_quote_toAUQF_iff : ∀ {Γ : Polarity} {s k : ℕ}
    {θ : ArithmeticSemisentence (k + s)}, ℬ[<, ℒₒᵣ].Closure θ → ∀ v : Fin k → V,
      AUQFSatisfied Γ s (matrixToVec v) (⌜θ⌝ : V) ↔ V ⊧/v (θ.toAUQF Γ s)
  | _, 0, _, _, hθ, v => by simpa using boundedSatisfied_quote_iff hθ v
  | Γ, s + 1, k, θ, hθ, v => by
    cases Γ <;> simp [Polarity.quantItr_succ, quote_cast (Nat.succ_add k s).symm,
      ← AUQFSatisfied_quote_toAUQF_iff (closure_cast (Nat.succ_add k s).symm hθ)];

lemma quote_toAUQF : ∀ {Γ : Polarity} {s n : ℕ} (θ : ArithmeticSemisentence (n + s)),
    (⌜θ.toAUQF Γ s⌝ : V) = qqToAUQF Γ s ⌜θ⌝
  | _, 0, _, _ => by simp
  | Γ, s + 1, n, θ => by
    cases Γ <;> simp [Polarity.quantItr_succ, quote_toAUQF, quote_cast (Nat.succ_add n s).symm]

section AUQF

variable {Γ : Polarity} {s : ℕ} {σ : ArithmeticSentence}

theorem AUQFSatisfied_quote_iff {k : ℕ} (φ : ℬ[<, ℒₒᵣ].AUQF Γ s Empty k) (v : Fin k → V) :
    AUQFSatisfied Γ s (matrixToVec v) (⌜φ.matrix.val⌝ : V) ↔ V ⊧/v φ.val :=
  AUQFSatisfied_quote_toAUQF_iff φ.matrix.bounded v

theorem partialTrue_quote_iff (φ : ℬ[<, ℒₒᵣ].AUQF Γ s Empty 0) :
    PartialTrue Γ s (⌜φ.val⌝ : V) ↔ V↓[ℒₒᵣ] ⊧ φ.val := by
  simpa [PartialTrue, Bounding.AUQF.val, quote_toAUQF, models_iff] using
    AUQFSatisfied_quote_iff (V := V) φ ![]

theorem _root_.FFL.FirstOrder.Arithmetic.ISigma1.provable_partialTrue_iff
    (φ : ℬ[<, ℒₒᵣ].AUQF Γ (s + 1) Empty 0) :
    𝗜𝚺₁ ⊢ (partialTrue Γ s).val/[⌜φ.val⌝] 🡘 φ.val :=
  Arithmetic.complete.{0} _ _ fun V _ _ ↦ by
    cases Γ <;> simpa [models_iff, (PartialTrue.sigma_defined s).df,
      (PartialTrue.pi_defined s).df] using partialTrue_quote_iff (V := V) φ

theorem provable_partialTrue_iff_of_hierarchy (T : ArithmeticTheory) [𝗕𝚺(s + 1) ⪯ T] [𝗜𝚺₁ ⪯ T]
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ (s + 1) σ) : T ⊢ (partialTrue Γ s).val/[⌜h.AUQF.val⌝] 🡘 σ := by
  have h₁ : T ⊢ σ 🡘 h.AUQF.val := h.provable_AUQF T;
  have h₂ : T ⊢ (partialTrue Γ s).val/[⌜h.AUQF.val⌝] 🡘 h.AUQF.val :=
    Entailment.WeakerThan.pbl (ISigma1.provable_partialTrue_iff h.AUQF);
  cl_prover [h₁, h₂]

lemma _root_.FFL.FirstOrder.Arithmetic.Peano.provable_partialTrue_iff_of_hierarchy
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ (s + 1) σ) : 𝗣𝗔 ⊢ (partialTrue Γ s).val/[⌜h.AUQF.val⌝] 🡘 σ :=
  Bootstrapping.provable_partialTrue_iff_of_hierarchy 𝗣𝗔 h

lemma _root_.FFL.FirstOrder.Arithmetic.ISigma1.provable_partialTrue_iff_of_hierarchy
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ 1 σ) : 𝗜𝚺₁ ⊢ (partialTrue Γ 0).val/[⌜h.AUQF.val⌝] 🡘 σ :=
  Bootstrapping.provable_partialTrue_iff_of_hierarchy 𝗜𝚺₁ h

theorem provable_boundedTrue_iff_of_hierarchy (T : ArithmeticTheory) [𝗜𝚺₁ ⪯ T]
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ 0 σ) : T ⊢ boundedTrue.val/[⌜σ⌝] 🡘 σ :=
  Entailment.WeakerThan.pbl <|
    ISigma1.provable_boundedTrue_iff (Bounding.Hierarchy.zero_iff_bounded.mp h)

end AUQF

end FFL.FirstOrder.Arithmetic.Bootstrapping
