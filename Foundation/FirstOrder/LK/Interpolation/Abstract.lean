module

public import Foundation.FirstOrder.LK.Interpolation.Vocabulary

/-!
# Derivability and abstraction of free variables in `𝐋𝐊¹`
-/

@[expose] public section

namespace FFL.FirstOrder

variable {L : Language} {n : ℕ}

/-- A sequent is derivable in `𝐋𝐊¹`. -/
abbrev LK.Derivable (Γ : LK.Sequent L) : Prop := Nonempty (⊢ᴸᴷ¹ Γ)

namespace Semiformula

lemma shift_rewriteMap_pred {φ : Semiproposition L n} (h : ¬φ.FVar? 0) :
    shift (Rew.rewriteMap Nat.pred ▹ φ) = φ := by
  sorry

/-- Replaces the free variable `&x` by the bound variable `#0`. -/
def abstract (x : ℕ) (φ : Proposition L) : Semiproposition L 1 :=
  Rew.bind ![] (fun y ↦ if y = x then #0 else &y) ▹ φ

variable {x y : ℕ} {φ : Proposition L}

@[simp] lemma abstract_subst : (φ.abstract x)/[&x] = φ := by
  sorry

@[simp] lemma not_fvar?_abstract : ¬(φ.abstract x).FVar? x := by
  sorry

lemma fvar?_of_fvar?_abstract (h : (φ.abstract x).FVar? y) : φ.FVar? y := by
  sorry

@[simp] lemma abstract_neg : (∼φ).abstract x = ∼φ.abstract x := by
  sorry

@[simp] lemma functionSymbols_abstract [L.DecidableEq] :
    (φ.abstract x).functionSymbols = φ.functionSymbols := by
  sorry

@[simp] lemma posRels_abstract : (φ.abstract x).posRels = φ.posRels := by
  sorry

@[simp] lemma negRels_abstract : (φ.abstract x).negRels = φ.negRels := by
  sorry

end Semiformula

def LK.Derivation.unshift {Γ : LK.Sequent L} (d : ⊢ᴸᴷ¹ Γ⁺) : ⊢ᴸᴷ¹ Γ :=
  LK.Derivation.cast (d.map Nat.pred)
    (by simp [Rewriting.shifts, Multiset.map_map, Rewriting.rewriteMap_pred_shift])

namespace LK.Derivable

variable {Γ Δ : LK.Sequent L} {φ ψ C : Proposition L}

lemma of_subset [L.DecidableEq] (d : LK.Derivable Δ) (h : Δ ⊆ Γ) : LK.Derivable Γ := by
  sorry

lemma verum [L.DecidableEq] (h : ⊤ ∈ Γ) : LK.Derivable Γ := by
  sorry

lemma identity [L.DecidableEq] {k} (r : L.Rel k) (v : Fin k → SyntacticTerm L)
    (h₁ : .rel r v ∈ Γ) (h₂ : .nrel r v ∈ Γ) : LK.Derivable Γ := by
  sorry

lemma or : LK.Derivable (Γ + ⦃φ, ψ⦄) → LK.Derivable (Γ + ⦃φ ⋎ ψ⦄) := fun ⟨d⟩ ↦ ⟨d.or⟩

lemma and : LK.Derivable (Γ + ⦃φ⦄) → LK.Derivable (Γ + ⦃ψ⦄) → LK.Derivable (Γ + ⦃φ ⋏ ψ⦄) :=
  fun ⟨d₁⟩ ⟨d₂⟩ ↦ ⟨d₁.and d₂⟩

lemma all {φ : Semiproposition L 1} :
    LK.Derivable (Γ⁺ + ⦃φ.free⦄) → LK.Derivable (Γ + ⦃∀¹ φ⦄) := fun ⟨d⟩ ↦ ⟨d.all⟩

lemma exs {φ : Semiproposition L 1} (t : SyntacticTerm L) :
    LK.Derivable (Γ + ⦃φ/[t]⦄) → LK.Derivable (Γ + ⦃∃¹ φ⦄) := fun ⟨d⟩ ↦ ⟨d.exs⟩

lemma unshift : LK.Derivable Γ⁺ → LK.Derivable Γ := fun ⟨d⟩ ↦ ⟨d.unshift⟩

lemma all_abstract {x : ℕ} (hx : x ∉ Γ.fv) :
    LK.Derivable (Γ + ⦃C⦄) → LK.Derivable (Γ + ⦃∀¹ C.abstract x⦄) := by
  sorry

lemma exs_abstract (x : ℕ) :
    LK.Derivable (Γ + ⦃∼C⦄) → LK.Derivable (Γ + ⦃∼(∀¹ C.abstract x)⦄) := by
  sorry

end LK.Derivable

end FFL.FirstOrder

end
