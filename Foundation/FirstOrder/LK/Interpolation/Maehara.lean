module

public import Foundation.FirstOrder.LK.CutFree
public import Foundation.FirstOrder.LK.Interpolation.Vocabulary
public import Foundation.FirstOrder.LK.Interpolation.Abstract
public import Foundation.FirstOrder.LK.Interpolation.ConstReplace

/-!
# Maehara's method for `𝐋𝐊¹`

Every split of the end sequent of a cut-free derivation of `𝐋𝐊¹` has a Craig–Lyndon interpolant.
-/

@[expose] public section

namespace FFL.FirstOrder.LK

variable {L : Language} [L.DecidableEq]

/-- `C` is an interpolant of the sequent `Γ₁, Γ₂` along the split into `Γ₁` and `Γ₂`. -/
structure IsInterpolant (Γ₁ Γ₂ : LK.Sequent L) (C : Proposition L) : Prop where
  left : LK.Derivable (Γ₁ + ⦃C⦄)
  right : LK.Derivable (Γ₂ + ⦃∼C⦄)
  fvar : ↑C.freeVariables ⊆ Γ₁.fv ∩ Γ₂.fv
  const : ∀ c : L.Func 0, ⟨0, c⟩ ∈ C.functionSymbols → ⟨0, c⟩ ∈ Γ₁.funcs ∩ Γ₂.funcs
  posRel : C.posRels ⊆ Γ₁.negRels ∩ Γ₂.posRels
  negRel : C.negRels ⊆ Γ₁.posRels ∩ Γ₂.negRels

variable {Γ Γ₁ Γ₂ : LK.Sequent L} {C : Proposition L}

lemma IsInterpolant.swap (h : IsInterpolant Γ₂ Γ₁ C) : IsInterpolant Γ₁ Γ₂ (∼C) where
  left := h.right
  right := by simpa using h.left
  fvar := by simpa [Set.inter_comm] using h.fvar
  const c hc := by simpa [and_comm] using h.const c (by simpa using hc)
  posRel := by simpa [Set.inter_comm] using h.negRel
  negRel := by simpa [Set.inter_comm] using h.posRel

lemma exists_interpolant_of_swap (h : ∃ C, IsInterpolant Γ₂ Γ₁ C) :
    ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  obtain ⟨C, hC⟩ := h
  exact ⟨∼C, hC.swap⟩

lemma exists_abstract_fvar (h₁ : LK.Derivable (Γ₁ + ⦃C⦄)) (h₂ : LK.Derivable (Γ₂ + ⦃∼C⦄))
    (s : Finset ℕ) :
    ∃ C', LK.Derivable (Γ₁ + ⦃C'⦄) ∧ LK.Derivable (Γ₂ + ⦃∼C'⦄) ∧
      C'.freeVariables ⊆ C.freeVariables ∧ (∀ x ∈ s, C'.FVar? x → x ∈ Γ₁.fv) ∧
      C'.functionSymbols ⊆ C.functionSymbols ∧ C'.posRels = C.posRels ∧
      C'.negRels = C.negRels := by
  sorry

lemma exists_abstract_const (h₁ : LK.Derivable (Γ₁ + ⦃C⦄)) (h₂ : LK.Derivable (Γ₂ + ⦃∼C⦄))
    (s : Finset (Σ k, L.Func k)) :
    ∃ C', LK.Derivable (Γ₁ + ⦃C'⦄) ∧ LK.Derivable (Γ₂ + ⦃∼C'⦄) ∧
      C'.freeVariables ⊆ C.freeVariables ∧ C'.functionSymbols ⊆ C.functionSymbols ∧
      (∀ c : L.Func 0, ⟨0, c⟩ ∈ s → ⟨0, c⟩ ∈ C'.functionSymbols → ⟨0, c⟩ ∈ Γ₁.funcs) ∧
      C'.posRels = C.posRels ∧ C'.negRels = C.negRels := by
  sorry

private lemma exists_interpolant_identity {k} {r : L.Rel k} {v : Fin k → SyntacticTerm L}
    (h : ⦃.rel r v, .nrel r v⦄ ⊆ Γ₁ + Γ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  have hr : .rel r v ∈ Γ₁ + Γ₂ := h (by simp);
  have hn : .nrel r v ∈ Γ₁ + Γ₂ := h (by simp);
  clear h;
  wlog h₁ : .rel r v ∈ Γ₁ generalizing Γ₁ Γ₂;
  · exact exists_interpolant_of_swap <| this (by rwa [add_comm]) (by rwa [add_comm]) (by simp_all);
  by_cases h₂ : .nrel r v ∈ Γ₁;
  · exact ⟨⊥, .identity r v (by simp [h₁]) (by simp [h₂]), .verum (by simp), by simp, by simp,
      by simp, by simp⟩;
  replace h₂ : .nrel r v ∈ Γ₂ := by simp_all;
  refine ⟨.nrel r v, .identity r v (by simp [h₁]) (by simp), .identity r v (by simp) (by simp [h₂]),
    Set.subset_inter ?_ (Sequent.freeVariables_subset_fv h₂), fun c hc ↦
    ⟨?_, Sequent.functionSymbols_subset_funcs h₂ hc⟩, by simp, ?_⟩;
  · exact Sequent.freeVariables_subset_fv (φ := .rel r v) h₁;
  · exact Sequent.functionSymbols_subset_funcs (φ := .rel r v) h₁ hc;
  · simpa using ⟨⟨_, h₁, by simp⟩, ⟨_, h₂, by simp⟩⟩;

private lemma exists_interpolant_verum (h : ⦃⊤⦄ ⊆ Γ₁ + Γ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  wlog h₁ : ⊤ ∈ Γ₁ generalizing Γ₁ Γ₂;
  · exact exists_interpolant_of_swap <| this (by rwa [add_comm]) (by simp_all);
  exact ⟨⊥, .verum (by simp [h₁]), .verum (by simp), by simp, by simp, by simp, by simp⟩;

private lemma exists_interpolant_or {φ ψ : Proposition L}
    (ih : ∀ Θ₁ Θ₂ : LK.Sequent L, Γ + ⦃φ, ψ⦄ ⊆ Θ₁ + Θ₂ → ∃ C, IsInterpolant Θ₁ Θ₂ C)
    (h : Γ + ⦃φ ⋎ ψ⦄ ⊆ Γ₁ + Γ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  sorry

private lemma exists_interpolant_and {φ ψ : Proposition L}
    (ih₁ : ∀ Θ₁ Θ₂ : LK.Sequent L, Γ + ⦃φ⦄ ⊆ Θ₁ + Θ₂ → ∃ C, IsInterpolant Θ₁ Θ₂ C)
    (ih₂ : ∀ Θ₁ Θ₂ : LK.Sequent L, Γ + ⦃ψ⦄ ⊆ Θ₁ + Θ₂ → ∃ C, IsInterpolant Θ₁ Θ₂ C)
    (h : Γ + ⦃φ ⋏ ψ⦄ ⊆ Γ₁ + Γ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  sorry

private lemma exists_interpolant_all {φ : Semiproposition L 1}
    (ih : ∀ Θ₁ Θ₂ : LK.Sequent L, Γ⁺ + ⦃φ.free⦄ ⊆ Θ₁ + Θ₂ → ∃ C, IsInterpolant Θ₁ Θ₂ C)
    (h : Γ + ⦃∀¹ φ⦄ ⊆ Γ₁ + Γ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  sorry

private lemma exists_interpolant_exs {φ : Semiproposition L 1} {t : SyntacticTerm L}
    (ih : ∀ Θ₁ Θ₂ : LK.Sequent L, Γ + ⦃φ/[t]⦄ ⊆ Θ₁ + Θ₂ → ∃ C, IsInterpolant Θ₁ Θ₂ C)
    (h : Γ + ⦃∃¹ φ⦄ ⊆ Γ₁ + Γ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  sorry

/-- Maehara's lemma for cut-free derivations of `𝐋𝐊¹`. -/
theorem exists_interpolant_of_isCutFree {Δ : LK.Sequent L} {d : ⊢ᴸᴷ¹ Δ} (hd : d.IsCutFree)
    (h : Δ ⊆ Γ₁ + Γ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  induction hd generalizing Γ₁ Γ₂ with
  | identity => exact exists_interpolant_identity h;
  | verum => exact exists_interpolant_verum h;
  | or _ ih => exact exists_interpolant_or (fun _ _ ↦ ih) h;
  | and _ _ ih₁ ih₂ => exact exists_interpolant_and (fun _ _ ↦ ih₁) (fun _ _ ↦ ih₂) h;
  | all _ ih => exact exists_interpolant_all (fun _ _ ↦ ih) h;
  | exs _ _ ih => exact exists_interpolant_exs (fun _ _ ↦ ih) h;
  | contraction _ ih => exact ih (fun x hx ↦ h (by simp_all));
  | weakening _ ih => exact ih (fun x hx ↦ h (by simp_all));

end FFL.FirstOrder.LK

end
