module

public import Foundation.FirstOrder.LK.Interpolation

/-! # Beth's definability theorem -/

@[expose] public section

namespace FFL.FirstOrder.Theory

open Entailment

universe u

variable {L₀ : Language} {L : Language.{u}} {k : ℕ}

/-- `ψ` has the same interpretation in any two models of `T` with the same domain and the same
reduct along `Φ`. -/
def ImplicitlyDefinable (T : Theory L) (Φ : L₀ →ᵥ L) (ψ : Semisentence L k) : Prop :=
  ∀ (M : Type u) [Nonempty M] (s₁ s₂ : Tarski.Structure L M),
    s₁.toStruc ⊧* T → s₂.toStruc ⊧* T → s₁.lMap Φ = s₂.lMap Φ →
      ∀ v : Fin k → M, ψ.Evalb (s := s₁) v ↔ ψ.Evalb (s := s₂) v

/-- `ψ` is equivalent over `T` to a formula of `L₀`. -/
def ExplicitlyDefinable (T : Theory L) (Φ : L₀ →ᵥ L) (ψ : Semisentence L k) : Prop :=
  ∃ θ : Semisentence L₀ k, T ⊢ ∀¹* (ψ 🡘 θ.lMap Φ)

/--
Beth's definability theorem.

- [Bet53]
-/
theorem beth_definability {T : Theory L} {Φ : L₀ →ᵥ L} {ψ : Semisentence L k} :
    T.ImplicitlyDefinable Φ ψ ↔ T.ExplicitlyDefinable Φ ψ := by
  constructor
  · intro h
    let A : L.Amalgam L := .double Φ
    have h₁ : T.lMap A.push₁ ∪ T.lMap A.push₂ ⊢ ∀¹* (ψ.lMap A.push₁ 🡒 ψ.lMap A.push₂) := by
      apply Proof.small_complete
      intro s hs
      have hs₁ : (s.struc.lMap A.push₁).toStruc ⊧* T :=
        ⟨fun _ h ↦ Semiformula.models_lMap.mp <|
          hs.models _ (Set.mem_union_left _ (Set.mem_image_of_mem _ h))⟩
      have hs₂ : (s.struc.lMap A.push₂).toStruc ⊧* T :=
        ⟨fun _ h ↦ Semiformula.models_lMap.mp <|
          hs.models _ (Set.mem_union_right _ (Set.mem_image_of_mem _ h))⟩
      have := h s.Dom _ _ hs₁ hs₂ (congrArg (s.struc.lMap ·) A.comm_sq)
      simpa [Semantics.Models, Semiformula.eval_lMap] using fun v ↦ (this v).mp
    obtain ⟨θ, hθ₁, hθ₂⟩ : ∃ θ : Semisentence L₀ k,
        T ⊢ ∀¹* (ψ 🡒 θ.lMap Φ) ∧ T ⊢ ∀¹* (θ.lMap Φ 🡒 ψ) := exists_interpolant A h₁
    use θ
    apply Proof.small_complete
    intro s hs
    have h₂ := Proof.sound_small hθ₁ hs
    have h₃ := Proof.sound_small hθ₂ hs
    simp_all [Semantics.Models, iff_def]
  · rintro ⟨θ, hθ⟩ M _ s₁ s₂ h₁ h₂ e v
    have H (s : Tarski.Structure L M) (hs : s.toStruc ⊧* T) :
        ∀ v : Fin k → M, ψ.Evalb (s := s) v ↔ θ.Evalb (s := s.lMap Φ) v := by
      simpa [Semantics.Models, Semiformula.eval_lMap] using Proof.sound_small hθ hs
    rw [H s₁ h₁, H s₂ h₂, e]

end FFL.FirstOrder.Theory

end
