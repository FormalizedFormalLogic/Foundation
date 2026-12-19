module

public import Foundation.FirstOrder.Syntax.Classical.Padding
public import Foundation.FirstOrder.Arithmetic.Basic.Model
public import Foundation.FirstOrder.Syntax.Classical.BoundingHierarchy

@[expose] public section

namespace FFL.FirstOrder.Bounding.Hierarchy

open FFL.FirstOrder.Arithmetic

variable {L : Language} [L.LT] {ξ : Type*}

@[simp] lemma arithmetic_ball_iff {Γ s n} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ (n + 1)} (ht : t.Positive) :
    ℬ[<, L].Hierarchy Γ s (∀¹[“x. x < !!t”] φ) ↔ ℬ[<, L].Hierarchy Γ s φ :=
  Hierarchy.ball_iff (R := Semiformula.Operator.LT.lt) (by rfl) ht

@[simp] lemma arithmetic_bexs_iff {Γ s n} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ (n + 1)} (ht : t.Positive) :
    ℬ[<, L].Hierarchy Γ s (∃¹[“x. x < !!t”] φ) ↔ ℬ[<, L].Hierarchy Γ s φ :=
  Hierarchy.bexs_iff (R := Semiformula.Operator.LT.lt) (by rfl) ht

@[simp] lemma arithmetic_ballLT_iff {Γ s n} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ n} :
    ℬ[<, L].Hierarchy Γ s (φ.ballLT t) ↔ ℬ[<, L].Hierarchy Γ s φ := by
  simp [Semiformula.ballLT]

@[simp] lemma arithmetic_bexsLT_iff {Γ s n} {φ : Semiformula L ξ (n + 1)}
    {t : Semiterm L ξ n} :
    ℬ[<, L].Hierarchy Γ s (φ.bexsLT t) ↔ ℬ[<, L].Hierarchy Γ s φ := by
  simp [Semiformula.bexsLT]

@[simp] lemma arithmetic_ballLTSucc_iff [L.Zero] [L.One] [L.Add] {Γ s n}
    {φ : Semiformula L ξ (n + 1)} {t : Semiterm L ξ n} :
    ℬ[<, L].Hierarchy Γ s (φ.ballLTSucc t) ↔ ℬ[<, L].Hierarchy Γ s φ := by
  simp [Semiformula.ballLTSucc]

@[simp] lemma arithmetic_bexsLTSucc_iff [L.Zero] [L.One] [L.Add] {Γ s n}
    {φ : Semiformula L ξ (n + 1)} {t : Semiterm L ξ n} :
    ℬ[<, L].Hierarchy Γ s (φ.bexsLTSucc t) ↔ ℬ[<, L].Hierarchy Γ s φ := by
  simp [Semiformula.bexsLTSucc]

end FFL.FirstOrder.Bounding.Hierarchy

namespace FFL.FirstOrder.Bounding.Closure

open FFL.FirstOrder.Arithmetic

section

variable {ξ : Type*}

@[elab_as_elim]
lemma arithmetic_induction
    {motive : (n : ℕ) → (φ : ArithmeticSemiformula ξ n) → ℬ[<, ℒₒᵣ].Closure φ → Prop}
    (verum : ∀ n, motive n ⊤ (.verum n))
    (falsum : ∀ n, motive n ⊥ (.falsum n))
    (eq : ∀ n t₁ t₂, motive n (.rel Language.Eq.eq ![t₁, t₂]) (.rel _ _))
    (neq : ∀ n t₁ t₂, motive n (.nrel Language.Eq.eq ![t₁, t₂]) (.nrel _ _))
    (lt : ∀ n t₁ t₂, motive n (.rel Language.LT.lt ![t₁, t₂]) (.rel _ _))
    (nlt : ∀ n t₁ t₂, motive n (.nrel Language.LT.lt ![t₁, t₂]) (.nrel _ _))
    (and : ∀ n φ ψ (hφ : ℬ[<, ℒₒᵣ].Closure φ) (hψ : ℬ[<, ℒₒᵣ].Closure ψ),
      motive n φ hφ → motive n ψ hψ → motive n (φ ⋏ ψ) (.and hφ hψ))
    (or : ∀ n φ ψ (hφ : ℬ[<, ℒₒᵣ].Closure φ) (hψ : ℬ[<, ℒₒᵣ].Closure ψ),
      motive n φ hφ → motive n ψ hψ → motive n (φ ⋎ ψ) (.or hφ hψ))
    (ball : ∀ n t φ (hφ : ℬ[<, ℒₒᵣ].Closure φ), motive (n + 1) φ hφ →
      motive n (∀¹[“#0 < !!(Rew.bShift t)”] φ)
        (.ball (R := Semiformula.Operator.LT.lt) rfl (Rew.positive_iff.mpr ⟨t, rfl⟩) hφ))
    (bex : ∀ n t φ (hφ : ℬ[<, ℒₒᵣ].Closure φ), motive (n + 1) φ hφ →
      motive n (∃¹[“#0 < !!(Rew.bShift t)”] φ)
        (.bexs (R := Semiformula.Operator.LT.lt) rfl (Rew.positive_iff.mpr ⟨t, rfl⟩) hφ))
    {n : ℕ} {φ : ArithmeticSemiformula ξ n} (h : ℬ[<, ℒₒᵣ].Closure φ) : motive n φ h := by
  induction h with
  | verum n => exact verum n;
  | falsum n => exact falsum n;
  | rel r v =>
    cases r <;> rw [Matrix.fun_eq_vec_two v];
    exacts [eq _ _ _, lt _ _ _];
  | nrel r v =>
    cases r <;> rw [Matrix.fun_eq_vec_two v];
    exacts [neq _ _ _, nlt _ _ _];
  | and hp hq ihp ihq => exact and _ _ _ hp hq ihp ihq;
  | or hp hq ihp ihq => exact or _ _ _ hp hq ihp ihq;
  | ball hR ht hp ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR;
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht;
    exact ball _ t _ hp ih;
  | bexs hR ht hp ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR;
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht;
    exact bex _ t _ hp ih;

end

end FFL.FirstOrder.Bounding.Closure

namespace FFL.FirstOrder

abbrev ArithmeticTheory.SoundOnHierarchy (T : ArithmeticTheory) (Γ : Polarity) (k : ℕ) :=
  T.SoundOn (ℬ[<, ℒₒᵣ].Hierarchy Γ k)

lemma ArithmeticTheory.soundOnHierarchy (T : ArithmeticTheory) (Γ : Polarity) (k : ℕ)
    [T.SoundOnHierarchy Γ k] {σ : ArithmeticSentence} :
    T ⊢ σ → ℬ[<, ℒₒᵣ].Hierarchy Γ k σ → ℕ↓[ℒₒᵣ] ⊧ σ := SoundOn.sound

instance (T : ArithmeticTheory) [T.SoundOnHierarchy 𝚺 1] : Entailment.Consistent T :=
  T.consistent_of_sound (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (by simp)

instance (T : ArithmeticTheory) [T.SoundOnHierarchy 𝚷 2] : Entailment.Consistent T :=
  T.consistent_of_sound (ℬ[<, ℒₒᵣ].Hierarchy 𝚷 2) (by simp)

end FFL.FirstOrder
