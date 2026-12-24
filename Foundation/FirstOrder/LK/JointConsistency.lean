module

public import Foundation.FirstOrder.LK.Interpolation

/-! # Robinson's joint consistency theorem -/

@[expose] public section

namespace FFL.FirstOrder.Theory

open Entailment

/--
Robinson's joint consistency theorem.

- [Rob56]
-/
theorem joint_consistency {L₁ : Language} {L₂ : Language} {T₁ : Theory L₁} {T₂ : Theory L₂}
    (A : L₁.Amalgam L₂) (T : Theory A.inter) [Entailment.Complete T]
    [Consistent T₁] [Consistent T₂] [T.lMap A.pull₁ ⪯ T₁] [T.lMap A.pull₂ ⪯ T₂] :
    Consistent (T₁.lMap A.push₁ ∪ T₂.lMap A.push₂) := by
  by_contra h
  obtain ⟨χ, h₁, h₂⟩ := exists_interpolant A (φ₁ := (⊤ : Sentence L₁)) (φ₂ := ⊥)
    (not_consistent_iff_inconsistent.mp h _)
  rcases Complete.con (𝓢 := T) χ with h | h
  · have h₃ : T₂ ⊢ χ.lMap A.pull₂ := WeakerThan.pbl (Proof.lMap A.pull₂ h)
    exact ‹Consistent T₂›.not_bot (h₂ ⨀ h₃)
  · have h₃ : T₁ ⊢ ∼χ.lMap A.pull₁ := by
      simpa using WeakerThan.pbl (𝓣 := T₁) (Proof.lMap A.pull₁ h)
    exact ‹Consistent T₁›.not_bot (neg_mdp h₃ (h₁ ⨀ (by simp)))

end FFL.FirstOrder.Theory

end
