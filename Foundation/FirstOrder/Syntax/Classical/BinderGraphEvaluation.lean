module

public import Foundation.FirstOrder.Syntax.Classical.BinderNotation

/-!
# Evaluation of Nested Graph Formulas

Specializes the semantics of `Semiformula.nestFormulae` and `Semiformula.nestFormulaeFunc`
to families of graph formulas with explicit outputs and bound-variable projections.
-/

@[expose] public section

namespace FFL.FirstOrder.Semiformula

variable {L : Language} {ξ M : Type*} [Tarski.Structure L M]
  {n m : ℕ} {e : Fin m → M} {ε : ξ → M}

/-- A family of graph formulas can be evaluated at its supplied outputs at any arity. -/
theorem eval_nestFormulae_of_eq
    {φ : Semiformula L ξ n} {Ψ : Fin n → Semiformula L ξ (m + 1)}
    (a : Fin n → M)
    (hΨ : ∀ i x, Eval (x :> e) ε (Ψ i) ↔ x = a i) :
    Eval e ε (φ.nestFormulae Ψ) ↔ Eval a ε φ := by
  rw [eval_nestFormulae]
  constructor
  · intro h
    exact h a (fun i ↦ (hΨ i (a i)).mpr rfl)
  · intro h v hv
    have hva : v = a := funext (fun i ↦ (hΨ i (v i)).mp (hv i))
    simpa only [hva] using h

/-- Graph-family evaluation with an unchanged output coordinate. -/
theorem eval_nestFormulaeFunc_of_eq
    {φ : Semiformula L ξ (n + 1)} {Ψ : Fin n → Semiformula L ξ (m + 1)}
    {z : M} (a : Fin n → M)
    (hΨ : ∀ i x, Eval (x :> e) ε (Ψ i) ↔ x = a i) :
    Eval (z :> e) ε (φ.nestFormulaeFunc Ψ) ↔ Eval (z :> a) ε φ := by
  rw [eval_nestFormulaeFunc]
  constructor
  · intro h
    exact h a (fun i ↦ (hΨ i (a i)).mpr rfl)
  · intro h v hv
    have hva : v = a := funext (fun i ↦ (hΨ i (v i)).mp (hv i))
    simpa only [hva] using h

section EqualityGraphs

variable [L.Eq] [Tarski.Structure.Eq L M]

/-- Explicitly evaluate a graph-formula call on bound-variable projections. -/
theorem eval_nestFormulae_eqBvars {φ : Semiformula L ξ n}
    (ι : Fin n → Fin m) :
    Eval e ε (φ.nestFormulae (fun i ↦ “#0 = #(ι i).succ”)) ↔
      Eval (e ∘ ι) ε φ := by
  apply eval_nestFormulae_of_eq (e ∘ ι)
  intro i x
  simp

/-- Bound-variable projection specialization for function graphs. -/
theorem eval_nestFormulaeFunc_eqBvars {φ : Semiformula L ξ (n + 1)}
    {z : M} (ι : Fin n → Fin m) :
    Eval (z :> e) ε (φ.nestFormulaeFunc (fun i ↦ “#0 = #(ι i).succ”)) ↔
      Eval (z :> (e ∘ ι)) ε φ := by
  apply eval_nestFormulaeFunc_of_eq (e ∘ ι)
  intro i x
  simp

end EqualityGraphs

end FFL.FirstOrder.Semiformula
