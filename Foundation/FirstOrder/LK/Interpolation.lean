module

public import Foundation.FirstOrder.LK.Hauptsatz
public import Foundation.FirstOrder.LK.Interpolation.Maehara

/-!
# Craig–Lyndon interpolation theorem for `𝐋𝐊¹`
-/

@[expose] public section

namespace FFL.FirstOrder.LK

variable {L : Language} [L.DecidableEq]

theorem exists_interpolant {Γ₁ Γ₂ : LK.Sequent L} (d : ⊢ᴸᴷ¹ Γ₁ + Γ₂) :
    ∃ C, IsInterpolant Γ₁ Γ₂ C :=
  exists_interpolant_of_isCutFree (Derivation.Canonical.hauptsatz d).2 fun _ h ↦ h

/-- Craig–Lyndon interpolation theorem: the interpolant shares free variables, constants, and
positive and negative relation symbols with both sides. -/
theorem craig_lyndon_interpolation {φ ψ : Proposition L} (h : 𝐋𝐊¹ ⊢ φ 🡒 ψ) :
    ∃ C, 𝐋𝐊¹ ⊢ φ 🡒 C ∧ 𝐋𝐊¹ ⊢ C 🡒 ψ ∧
      C.freeVariables ⊆ φ.freeVariables ∩ ψ.freeVariables ∧
      (∀ c : L.Func 0, ⟨0, c⟩ ∈ C.functionSymbols →
        ⟨0, c⟩ ∈ φ.functionSymbols ∩ ψ.functionSymbols) ∧
      C.posRels ⊆ φ.posRels ∩ ψ.posRels ∧ C.negRels ⊆ φ.negRels ∩ ψ.negRels := by
  have e {χ ξ : Proposition L} : 𝐋𝐊¹ ⊢ χ 🡒 ξ ↔ LK.Derivable (⦃∼χ⦄ + ⦃ξ⦄) :=
    (OneSidedLK.PrincipalEntailment.derivable_iff_provable_disj (Γ := [∼χ, ξ])).symm;
  obtain ⟨d⟩ := e.mp h;
  obtain ⟨C, hC⟩ := exists_interpolant d;
  use C;
  and_intros;
  · exact e.mpr hC.left;
  · exact e.mpr <| by simpa [add_comm] using hC.right;
  · simpa using hC.fvar;
  · simpa using hC.const;
  · simpa using hC.posRel;
  · simpa using hC.negRel;

/-- Craig–Lyndon interpolation theorem for languages whose function symbols are constants. -/
theorem craig_lyndon_interpolation_of_isEmpty_func (hL : ∀ k, IsEmpty (L.Func (k + 1)))
    {φ ψ : Proposition L} (h : 𝐋𝐊¹ ⊢ φ 🡒 ψ) :
    ∃ C, 𝐋𝐊¹ ⊢ φ 🡒 C ∧ 𝐋𝐊¹ ⊢ C 🡒 ψ ∧
      C.freeVariables ⊆ φ.freeVariables ∩ ψ.freeVariables ∧
      C.functionSymbols ⊆ φ.functionSymbols ∩ ψ.functionSymbols ∧
      C.posRels ⊆ φ.posRels ∩ ψ.posRels ∧ C.negRels ⊆ φ.negRels ∩ ψ.negRels := by
  obtain ⟨C, h₁, h₂, hv, hc, hp, hn⟩ := craig_lyndon_interpolation h;
  exact ⟨C, h₁, h₂, hv, fun | ⟨0, f⟩, hf => hc f hf | ⟨k + 1, f⟩, _ => (hL k).elim f, hp, hn⟩;

end FFL.FirstOrder.LK

end
