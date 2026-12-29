module

public import Foundation.FirstOrder.Arithmetic.Definability.Definable
public import Foundation.FirstOrder.Tarski.HierarchicalDefinability.PrenexDefinable

/-!
# Definability by arithmetical prenex formulas
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] {k : ℕ} (Γ : Polarity) (s : ℕ)

abbrev PrenexDefinable (P : (Fin k → V) → Prop) : Prop := ℬ[<, ℒₒᵣ].PrenexDefinable Γ s P

abbrev PrenexDefinablePred (P : V → Prop) : Prop := ℬ[<, ℒₒᵣ].PrenexDefinablePred Γ s P

abbrev PrenexDefinableRel (R : V → V → Prop) : Prop := ℬ[<, ℒₒᵣ].PrenexDefinableRel Γ s R

abbrev PrenexDefinableRel₃ (R : V → V → V → Prop) : Prop := ℬ[<, ℒₒᵣ].PrenexDefinableRel₃ Γ s R

abbrev PrenexDefinableRel₄ (R : V → V → V → V → Prop) : Prop :=
  ℬ[<, ℒₒᵣ].PrenexDefinableRel₄ Γ s R

end FFL.FirstOrder.Arithmetic
