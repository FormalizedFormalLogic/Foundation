module

public import Foundation.FirstOrder.Arithmetic.Prenex

/-!
# Prenex normal form theorem over $\mathsf{PA}$

Every `ℬ[<, ℒₒᵣ].Hierarchy Γ s` formula is `𝗣𝗔`-provably equivalent to an alternating
quantifier prefix over a bounded matrix.
-/

@[expose] public section

open FFL
open FFL.FirstOrder

namespace FFL.FirstOrder.Arithmetic.Peano

variable {Γ : Polarity} {s n : ℕ} {φ : ArithmeticSemisentence n} {σ : ArithmeticSentence}

lemma exists_alternatingPrenex (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
    ∃ φ' : ℬ[<, ℒₒᵣ].AlternatingPrenex Γ s Empty n, 𝗣𝗔 ⊢ ∀¹* (φ 🡘 φ'.val) :=
  exists_alternatingPrenex_of_hierarchy 𝗣𝗔 h

lemma exists_alternatingPrenex_matrix (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
    ∃ φ₀ : ℬ[<, ℒₒᵣ].Semisentence (n + s), 𝗣𝗔 ⊢ ∀¹* (φ 🡘 φ₀.val.toAlternatingPrenex Γ s) := by
  obtain ⟨φ', hφ'⟩ := exists_alternatingPrenex h;
  exact ⟨φ'.matrix, hφ'⟩

lemma exists_alternatingPrenex_matrix_of_sentence (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s σ) :
    ∃ φ₀ : ℬ[<, ℒₒᵣ].Semisentence (0 + s), 𝗣𝗔 ⊢ σ 🡘 φ₀.val.toAlternatingPrenex Γ s :=
  exists_alternatingPrenex_matrix h

lemma exists_exs_pi_of_sentence (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (s + 1) σ) :
    ∃ θ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].Hierarchy 𝚷 s θ ∧ 𝗣𝗔 ⊢ σ 🡘 ∃¹ θ := by
  obtain ⟨φ', hφ'⟩ := exists_alternatingPrenex h;
  exact ⟨φ'.sigmaInv.val, φ'.sigmaInv.val_hierarchy,
    Bounding.AlternatingPrenex.provable_iff_sigmaInv hφ'⟩

lemma exists_all_sigma_of_sentence (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (s + 1) σ) :
    ∃ θ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 s θ ∧ 𝗣𝗔 ⊢ σ 🡘 ∀¹ θ := by
  obtain ⟨φ', hφ'⟩ := exists_alternatingPrenex h;
  exact ⟨φ'.piInv.val, φ'.piInv.val_hierarchy, Bounding.AlternatingPrenex.provable_iff_piInv hφ'⟩

end FFL.FirstOrder.Arithmetic.Peano
