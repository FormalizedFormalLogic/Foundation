module

public import Foundation.FirstOrder.LK.Eq
public import Foundation.FirstOrder.Tarski.Model
public import Mathlib.Basic.Countable.Small
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite

/-!
# Finite models

Theories with finite models, and locally finitely satisfiable theories, i.e., those whose finite
subtheories all have finite models. A locally finitely satisfiable theory without finite models is
not finitely axiomatizable.

## References

- [Lin97]
- [HP98]
- [Vis14]
-/

@[expose] public section

namespace FFL.FirstOrder.Theory

open _root_.FFL.Entailment

universe u

variable {L : Language} {T : Theory L}

/-- Finitely many theorems of `T` follow from finitely many axioms of `T`. -/
lemma exists_finite_subset_weakerThan {U : Theory L} (hU : U.Finite) (h : U ⪯ T) :
    ∃ F ⊆ T, F.Finite ∧ U ⪯ F := by
  have (σ : U) : ∃ F : Theory L, F ⊆ T ∧ F.Finite ∧ F ⊢ σ.val := by
    obtain ⟨F, hF, hfin, hσ⟩ := Compact.finite_provable (h.pbl <| by_axm σ.prop)
    use F, hF, by simpa using hfin
  choose F hF hfin hσ using this
  have := hU.to_subtype
  use ⋃ σ, F σ, Set.iUnion_subset hF, Set.finite_iUnion hfin
  exact WeakerThan.ofAxm! fun {σ} hσU ↦
    Axiomatized.weakening (Set.subset_iUnion F ⟨σ, hσU⟩) (hσ ⟨σ, hσU⟩)

lemma finiteAxiomatizable_iff_exists_finite_subset :
    FiniteAxiomatizable T ↔ ∃ F : Theory L, F ⊆ T ∧ F.Finite ∧ T ≊ F := by
  constructor
  · rintro ⟨U, hU, hUT⟩
    obtain ⟨F, hFT, hF, hUF⟩ := exists_finite_subset_weakerThan hU hUT.le
    exact ⟨F, hFT, hF, Equiv.antisymm_iff.mpr ⟨hUT.symm.le.trans hUF, WeakerThan.ofSubset hFT⟩⟩
  · rintro ⟨F, -, hF, hTF⟩
    exact ⟨F, hF, hTF.symm⟩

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

lemma LocallyFinitelySatisfiable.of_eventually (V : ℕ → Type*) [∀ n, Nonempty (V n)]
    [∀ n, Finite (V n)] [∀ n, Tarski.Structure L (V n)]
    (h : ∀ σ ∈ T, ∀ᶠ n in Filter.atTop, (V n)↓[L] ⊧ σ) :
    LocallyFinitelySatisfiable.{u} T := by
  intro F hF hfin
  obtain ⟨n, hn⟩ := ((Filter.eventually_all_finite hfin).mpr fun σ hσ ↦ h σ (hF hσ)).exists
  let e := equivShrink.{u} (V n)
  let := Tarski.Structure.ofEquiv (L := L) e
  have : Nonempty (Shrink.{u} (V n)) := e.symm.nonempty
  have : Finite (Shrink.{u} (V n)) := Finite.of_equiv _ e
  use Shrink.{u} (V n), inferInstance, inferInstance, inferInstance
  apply models_theory_iff.mpr
  intro σ hσ
  apply models_iff.mpr
  exact (Tarski.Structure.evalf_ofEquiv_iff e).mpr <| by
    simpa [Matrix.empty_eq, Empty.eq_elim] using models_iff.mp (hn σ hσ)

theorem LocallyFinitelySatisfiable.not_finiteAxiomatizable
    (hT : LocallyFinitelySatisfiable.{u} T) (h : ¬HasFiniteModel.{u} T) :
    ¬FiniteAxiomatizable T := by
  intro hfa
  obtain ⟨F, hFT, hfin, hequiv⟩ := finiteAxiomatizable_iff_exists_finite_subset.mp hfa
  obtain ⟨V, hV, hf, s, hVF⟩ := hT F hFT hfin
  exact h ⟨V, hV, hf, s, models_theory_iff.mpr fun σ hσ ↦
    models_of_provable hVF (hequiv.le.pbl <| by_axm hσ)⟩

end FFL.FirstOrder.Theory
