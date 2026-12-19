module

public import Foundation.FirstOrder.Arithmetic.AUQF

/-!
# Alternating unbounded quantifier form over $\mathsf{PA}$

Every `ℬ[<, ℒₒᵣ].Hierarchy Γ s` formula is `𝗣𝗔`-provably equivalent to an alternating
quantifier prefix
over a bounded matrix.
-/

@[expose] public section

open FFL
open FFL.FirstOrder

namespace FFL.FirstOrder.Arithmetic.Peano

variable {Γ : Polarity} {s n : ℕ} {φ : ArithmeticSemisentence n} {σ : ArithmeticSentence}

lemma hasAUQF (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
    ∃ φ' : ℬ[<, ℒₒᵣ].AUQF Γ s Empty n, 𝗣𝗔 ⊢ ∀¹* (φ 🡘 φ'.val) :=
  exists_AUQF_of_hierarchy 𝗣𝗔 h

lemma exists_matrix_provable (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
    ∃ φ₀ : ℬ[<, ℒₒᵣ].Semisentence (n + s), 𝗣𝗔 ⊢ ∀¹* (φ 🡘 φ₀.val.toAUQF Γ s) := by
  obtain ⟨φ', hφ'⟩ := hasAUQF h;
  exact ⟨φ'.matrix, hφ'⟩

lemma exists_matrix_provable_of_sentence (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s σ) :
    ∃ φ₀ : ℬ[<, ℒₒᵣ].Semisentence (0 + s), 𝗣𝗔 ⊢ σ 🡘 φ₀.val.toAUQF Γ s :=
  exists_matrix_provable h

lemma exists_hierarchy_provable_of_sentence (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (s + 1) σ) :
    ∃ θ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].Hierarchy 𝚷 s θ ∧ 𝗣𝗔 ⊢ σ 🡘 ∃¹ θ := by
  obtain ⟨φ', hφ'⟩ := hasAUQF h;
  exact ⟨φ'.sigmaInv.val, φ'.sigmaInv.val_hierarchy, Bounding.AUQF.provable_iff_sigmaInv hφ'⟩

lemma exists_hierarchy_provable_of_sentence_pi (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (s + 1) σ) :
    ∃ θ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 s θ ∧ 𝗣𝗔 ⊢ σ 🡘 ∀¹ θ := by
  obtain ⟨φ', hφ'⟩ := hasAUQF h;
  exact ⟨φ'.piInv.val, φ'.piInv.val_hierarchy, Bounding.AUQF.provable_iff_piInv hφ'⟩

end FFL.FirstOrder.Arithmetic.Peano
