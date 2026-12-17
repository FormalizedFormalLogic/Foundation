module

public import Foundation.FirstOrder.LK.Eq
public import Foundation.FirstOrder.Tarski.Model
public import Foundation.FirstOrder.LK.Axiomatizability
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite

/-!
# Finite models

Theories with finite models, and locally finitely satisfiable theories, i.e., those whose finite
subtheories all have finite models. A locally finitely satisfiable theory without finite models is
not finitely axiomatizable.

## References

- [Hor11]
-/

@[expose] public section

namespace FFL.FirstOrder.Theory

open _root_.FFL.Entailment

universe u

variable {L : Language} {T : Theory L}

def HasFiniteModel (T : Theory L) : Prop :=
  ∃ (V : Type u) (_ : Nonempty V) (_ : Finite V) (_ : Tarski.Structure L V), V↓[L] ⊧* T

/-- A finite model can be taken to interpret the equality symbol as equality. -/
lemma HasFiniteModel.exists_eq [L.Eq] [𝗘𝗤 L ⪯ T] (h : HasFiniteModel.{u} T) :
    ∃ (V : Type u) (_ : Nonempty V) (_ : Finite V) (_ : Tarski.Structure L V)
      (_ : Tarski.Structure.Eq L V), V↓[L] ⊧* T := by
  obtain ⟨V, hV, hf, s, hT⟩ := h
  have : V↓[L] ⊧* 𝗘𝗤 L := models_of_subtheory hT
  have : Finite (Tarski.Structure.Eq.QuotEq L V) :=
    inferInstanceAs (Finite (Quotient (Tarski.Structure.Eq.eqvSetoid L V)))
  use Tarski.Structure.Eq.QuotEq L V, inferInstance, inferInstance, inferInstance, inferInstance
  exact (Tarski.Structure.Eq.QuotEq.elementaryEquiv L V).modelsTheory.mpr hT

/-- Every finite subtheory of `T` has a finite model. -/
def LocallyFinitelySatisfiable (T : Theory L) : Prop :=
  ∀ F ⊆ T, F.Finite → HasFiniteModel.{u} F

lemma LocallyFinitelySatisfiable.of_eventually (V : ℕ → Type) [∀ n, Nonempty (V n)]
    [∀ n, Finite (V n)] [∀ n, Tarski.Structure L (V n)]
    (h : ∀ σ ∈ T, ∀ᶠ n in Filter.atTop, (V n)↓[L] ⊧ σ) :
    LocallyFinitelySatisfiable.{u} T := by
  intro F hF hfin
  obtain ⟨n, hn⟩ := ((Filter.eventually_all_finite hfin).mpr fun σ hσ ↦ h σ (hF hσ)).exists
  use ULift (V n), inferInstance, inferInstance, inferInstance
  exact (uLift_elementaryEquiv L (V n)).modelsTheory.mpr <| models_theory_iff.mpr hn

theorem LocallyFinitelySatisfiable.not_finiteAxiomatizable
    (hT : LocallyFinitelySatisfiable.{u} T) (h : ¬HasFiniteModel.{u} T) :
    ¬FiniteAxiomatizable T := by
  intro hfa
  obtain ⟨F, hFT, hfin, hequiv⟩ := finiteAxiomatizable_iff_exists_finite_subset.mp hfa
  obtain ⟨V, hV, hf, s, hVF⟩ := hT F hFT hfin
  exact h ⟨V, hV, hf, s, models_theory_iff.mpr fun σ hσ ↦
    models_of_provable hVF (hequiv.le.pbl <| by_axm hσ)⟩

end FFL.FirstOrder.Theory
