module

public import Foundation.FirstOrder.Incompleteness.RosserProvability
public import Foundation.Logic.LindenbaumAlgebra
public import Foundation.Vorspiel.Order.BooleanAlgebra.Iso

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic

namespace FFL

namespace Entailment.LindenbaumAlgebra

open Entailment LindenbaumAlgebra

variable {F S : Type*} [DecidableEq F] [LogicalConnective F] [LogicalNeutral F] [Entailment S F]
    [AdjunctiveSet F S] [Deduction S]
    (𝓢 : S) [Entailment.Cl 𝓢]

lemma dense_of_finite_extend_incomplete
    (hE : ∀ φ : F, Consistent (adjoin φ 𝓢) → Incomplete (adjoin φ 𝓢))
    {φ ψ : LindenbaumAlgebra 𝓢} (h : φ < ψ) : ∃ ξ : LindenbaumAlgebra 𝓢, φ < ξ ∧ ξ < ψ := by
  obtain ⟨φ, rfl⟩ := Quotient.exists_rep φ;
  obtain ⟨ψ, rfl⟩ := Quotient.exists_rep ψ;
  have h₁ : 𝓢 ⊢ φ 🡒 ψ := le_def _ |>.mp <| le_of_lt h;
  have h₂ : 𝓢 ⊬  ψ 🡒 φ := le_def _ |>.not.mp <| not_le_of_gt h;
  obtain ⟨ρ, hρ⟩ := incomplete_def.mp <| @hE (∼φ ⋏ ψ) <| by
    apply consistent_iff_exists_unprovable.mpr;
    use ⊥;
    apply deduction_iff.not.mpr;
    contrapose h₂;
    cl_prover [h₂];
  use ⟦φ ⋎ (ψ ⋏ ∼ρ)⟧
  and_intros
  · exact le_def _ |>.mpr (by cl_prover)
  · exact le_def _ |>.not.mpr fun hC ↦ hρ.1 <| deduction_iff.mpr (by cl_prover [h₁, hC])
  · exact le_def _ |>.mpr (by cl_prover [h₁])
  · exact le_def _ |>.not.mpr fun hC ↦ hρ.2 <| deduction_iff.mpr (by cl_prover [h₁, hC])

end Entailment.LindenbaumAlgebra

open Entailment LindenbaumAlgebra FirstOrder

/-- Lindenbuam algebra of `𝗜𝚺₁`-extension theory satisfies G1 is dense. -/
lemma FirstOrder.Arithmetic.dense (T : ArithmeticTheory) [𝗜𝚺₁ ⪯ T] [𝚺ᴬ₁-Numerable T]
    {φ ψ : LindenbaumAlgebra T} :
    φ < ψ → ∃ ξ, φ < ξ ∧ ξ < ψ := fun h ↦ by
  refine LindenbaumAlgebra.dense_of_finite_extend_incomplete T ?_ h
  intro σ con
  have : 𝗜𝚺₁ ⪯ T := inferInstance
  have : 𝗜𝚺₁ ⪯ insert σ T := WeakerThan.trans this
      (Axiomatized.le_of_subset (Set.subset_insert _ _))
  simpa using! Arithmetic.incomplete_GR (insert σ T)

instance (T : ArithmeticTheory) [𝗜𝚺₁ ⪯ T] [𝚺ᴬ₁-Numerable T] :
    DenselyOrdered (LindenbaumAlgebra T) where
  dense _ _ := FirstOrder.Arithmetic.dense T

theorem lindenbaum_iso (T U : ArithmeticTheory)
    [𝗜𝚺₁ ⪯ T] [𝚺ᴬ₁-Numerable T] [Consistent T] [𝗜𝚺₁ ⪯ U] [𝚺ᴬ₁-Numerable U] [Consistent U] :
    Nonempty (LindenbaumAlgebra T ≃o LindenbaumAlgebra U) :=
  iso_of_countable_atomless

end FFL
