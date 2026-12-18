module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax

/-!
# Hilbert-Bernays-Löb derivability condition $\mathbf{D2}$

## References

- [Jer73]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open FirstOrder

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable (T : Theory L) [T.Δ₁] {φ ψ : Proposition L} {σ τ : Sentence L}

/-- Hilbert–Bernays provability condition D2 -/
theorem modus_ponens
    (hφψ : Provable T (⌜φ 🡒 ψ⌝ : V)) (hφ : Provable T (⌜φ⌝ : V)) :
    Provable T (⌜ψ⌝ : V) := by
  have hs : IsSentence L (⌜ψ⌝ : V) := by
    have h := hφψ.isSentence.shift_eq
    rw [← Semiformula.quote_shift, Semiformula.quote_inj_iff] at h
    have h' : Rewriting.shift φ = φ ∧ Rewriting.shift ψ = ψ := by simpa using h
    exact ⟨Semiformula.quote_isSemiformula₀ ψ, by rw [← Semiformula.quote_shift, h'.2]⟩
  have h₁ : T.internalize V ⊢ ⌜φ⌝ 🡒 ⌜ψ⌝ := by
    simpa using tprovable_quote_iff_formulaProvable.mpr hφψ.formulaProvable
  have h₂ : T.internalize V ⊢ ⌜φ⌝ :=
    tprovable_quote_iff_formulaProvable.mpr hφ.formulaProvable
  exact FormulaProvable.provable hs (tprovable_quote_iff_formulaProvable.mp (h₁ ⨀ h₂))

theorem modus_ponens_sentence
    (hστ : Provable T (⌜σ 🡒 τ⌝ : V)) (hσ : Provable T (⌜σ⌝ : V)) :
    Provable T (⌜τ⌝ : V) := by
  have h : T.internalize V ⊢ ⌜σ⌝ 🡒 ⌜τ⌝ := by
    simpa using! tprovable_quote_iff_provable.mpr hστ
  exact tprovable_quote_iff_provable.mp (h ⨀ tprovable_quote_iff_provable.mpr hσ)

end FFL.FirstOrder.Arithmetic.Bootstrapping
