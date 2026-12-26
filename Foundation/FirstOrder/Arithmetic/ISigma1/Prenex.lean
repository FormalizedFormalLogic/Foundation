module

public import Foundation.FirstOrder.Arithmetic.Induction.Equiv

/-!
# Prenex normal form theorem over $\mathsf{I\Sigma_1}$

Every `ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1` formula is `𝗜𝚺₁`-provably equivalent to a formula of the form `∃¹ θ`
with `θ` bounded, and dually for `ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1` and `∀¹ θ`.
-/

@[expose] public section

open FFL
open FFL.FirstOrder

namespace FFL.FirstOrder.Arithmetic.ISigma1

variable {n : ℕ} {φ : ArithmeticSemisentence n} {σ : ArithmeticSentence}

lemma exists_alternatingPrenex (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) :
    ∃ φ' : ℬ[<, ℒₒᵣ].AlternatingPrenex 𝚺 1 Empty n, 𝗜𝚺₁ ⊢ ∀¹* (φ 🡘 φ'.val) :=
  exists_alternatingPrenex_of_hierarchy 𝗜𝚺₁ h

lemma exists_alternatingPrenex_matrix (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) :
    ∃ θ : ℬ[<, ℒₒᵣ].Semisentence (n + 1), 𝗜𝚺₁ ⊢ ∀¹* (φ 🡘 ∃¹ θ.val) := by
  obtain ⟨φ', hφ'⟩ := exists_alternatingPrenex h;
  exact ⟨φ'.sigmaInv.matrix, Bounding.AlternatingPrenex.provable_iff_sigmaInv hφ'⟩

lemma exists_alternatingPrenex_matrix_pi (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 φ) :
    ∃ θ : ℬ[<, ℒₒᵣ].Semisentence (n + 1), 𝗜𝚺₁ ⊢ ∀¹* (φ 🡘 ∀¹ θ.val) := by
  obtain ⟨φ', hφ'⟩ := exists_alternatingPrenex_of_hierarchy 𝗜𝚺₁ h
  exact ⟨φ'.piInv.matrix, Bounding.AlternatingPrenex.provable_iff_piInv hφ'⟩

lemma exists_alternatingPrenex_matrix_of_sentence (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    ∃ θ : ℬ[<, ℒₒᵣ].Semisentence 1, 𝗜𝚺₁ ⊢ σ 🡘 ∃¹ θ.val :=
  exists_alternatingPrenex_matrix h

end FFL.FirstOrder.Arithmetic.ISigma1
