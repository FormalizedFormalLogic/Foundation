module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax

/-!
# Hilbert-Bernays-Löb derivability condition $\mathbf{D1}$ and soundness of internal
provability.

## References

- [Jer73]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open FirstOrder

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]
variable {T : Theory L} [T.Δ₁] {Γ : LK.Sequent L} {φ : Sentence L}

open Classical in
lemma derivable_quote (d : ⊢ᴸᴷ¹ Γ) : Derivable L (⌜Γ⌝ : V) :=
  ⟨⌜d⌝, derivation_of_quote_derivation d⟩

open Classical in
/-- Hilbert–Bernays provability condition D1 -/
theorem internalize_provability : T ⊢ φ → Provable T (⌜φ⌝ : V) := fun ⟨b⟩ ↦
  ⟨⌜b⌝, proof_of_quote_proof b⟩

open Classical in
theorem internal_provable_of_outer_provable : T ⊢ φ → T.internalize V ⊢ ⌜φ⌝ :=
  fun h ↦ tprovable_tquote_iff_provable_quote_sentence.mpr (internalize_provability h)

open Classical in
@[simp] lemma Provable.complete :
    T.internalize ℕ ⊢ ⌜φ⌝ ↔ T ⊢ φ :=
  ⟨fun h ↦ (tprovable_tquote_iff_provable_quote_sentence.mp h).sound,
    internal_provable_of_outer_provable⟩

open Classical in
@[simp] lemma provable_iff_provable :
    Provable T (⌜φ⌝ : ℕ) ↔ T ⊢ φ := ⟨Provable.sound, internalize_provability⟩

variable {n : ℕ}

open Classical in
lemma IsSentence.sound (h : IsSentence L n) : ∃ σ : Sentence L, ⌜σ⌝ = n := by
  obtain ⟨φ, rfl⟩ := h.isFormula.sound
  have hs := h.shift_eq
  rw [← Semiformula.quote_shift, Semiformula.quote_inj_iff] at hs
  exact ⟨φ.toEmpty (Semiformula.freeVariables_eq_empty_of_shift_eq hs),
    by simp [Sentence.quote_def]⟩

open Classical in
lemma provable_iff_exists_sentence :
    Provable T n ↔ ∃ σ : Sentence L, ⌜σ⌝ = n ∧ T ⊢ σ := by
  constructor
  · intro h
    obtain ⟨σ, rfl⟩ := h.isSentence.sound
    exact ⟨σ, rfl, h.sound⟩
  · rintro ⟨σ, rfl, h⟩
    exact internalize_provability h

end FFL.FirstOrder.Arithmetic.Bootstrapping
