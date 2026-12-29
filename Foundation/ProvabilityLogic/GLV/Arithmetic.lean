module

public import Foundation.ProvabilityLogic.GLV.Basic
public import Foundation.ProvabilityLogic.GL.Arithmetic

/-!
# Arithmetical completeness theorem for `GLV`

`𝐆𝐋𝐕` is the logic of provability under `𝚺₁` realizations.

## References

- [Vis81]
- [Boo94]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder Arithmetic ProvabilityAbstraction Bootstrapping.SolovaySentences
open Kripke Kripke.Model Kripke.Model.World

universe u

namespace Logic.GLV

variable {α : Type u} {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] {A : Formula α}

theorem arithmetical_soundness (h : 𝐆𝐋𝐕 ⊢ A) (f : Sigma1Realization α) :
    T ⊢ f.toRealization T A := by
  induction h with
  | axm hA =>
    rcases hA with hA | ⟨a, rfl⟩;
    · exact WeakerThan.pbl (GL.arithmetical_soundness (normalOf.axm hA));
    · exact WeakerThan.pbl (provable_sigma_one_complete (f.mem a));
  | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂;
  | nec _ ih => exact WeakerThan.pbl (T.standardProvability.D1 ih);
  | axiomK => exact WeakerThan.pbl T.standardProvability.D2;
  | _ => dsimp [Formula.standardInterpret, Formula.interpret]; cl_prover;

variable [DecidableEq α]

lemma GL_boxdot_persistenceAxiom_of_arithmetical (height : T.height = ⊤)
    (h : ∀ f : Sigma1Realization α, T ⊢ f.toRealization T A) :
    𝐆𝐋 ⊢ ⊡A.persistenceAxiom 🡒 A := by
  contrapose! h;
  obtain ⟨κ, _, M, _, hMA, hs⟩ := exists_countermodel h;
  have : Fintype M.World := Fintype.ofFinite _;
  use T.sigma1SolovayRealization M.extendRoot;
  intro h₁;
  have h₂ : 𝗜𝚺₁ ⊢ (T.sigma1SolovayRealization M.extendRoot).toRealization T A 🡘
      T.solovayRealization M.extendRoot T A :=
    Formula.interpret_iff_of_atoms fun a ha ↦
      provable_sigma1SolovayRealization_iff T (RootedModel.extendRoot.forces_atom_of_rel (hs a ha));
  simpa [height] using theory_height T (M := M.extendRoot)
    (forces_dia.mpr ⟨some M.root, trivial, RootedModel.extendRoot.forces_some.not.mpr hMA⟩)
    (K_left (WeakerThan.pbl h₂) ⨀ h₁);

/-- - [Vis81]
- [Boo94, Chapter 9]
-/
theorem provability_TFAE [T.SoundOnHierarchy 𝚺 1] : [
    𝐆𝐋𝐕 ⊢ A,
    𝐆𝐋 ⊢ ⊡A.persistenceAxiom 🡒 A,
    ∀ f : Sigma1Realization α, T ⊢ f.toRealization T A
  ].TFAE := by
  tfae_have 1 → 3 := arithmetical_soundness;
  tfae_have 3 → 2 :=
    GL_boxdot_persistenceAxiom_of_arithmetical (Arithmetic.height_eq_top_of_sigma1_sound T);
  tfae_have 2 → 1 := of_GL_boxdot_persistenceAxiom;
  tfae_finish;

lemma iff_provable_GL_boxdot_persistenceAxiom : 𝐆𝐋𝐕 ⊢ A ↔ 𝐆𝐋 ⊢ ⊡A.persistenceAxiom 🡒 A :=
  (provability_TFAE (T := 𝗜𝚺₁)).out 1 2

omit [DecidableEq α]

theorem arithmetical_completeness_iff [T.SoundOnHierarchy 𝚺 1] :
    𝐆𝐋𝐕 ⊢ A ↔ ∀ f : Sigma1Realization α, T ⊢ f.toRealization T A := by
  classical
  exact provability_TFAE.out 1 3

theorem eq_provabilityLogicOn_Sigma1 [T.SoundOnHierarchy 𝚺 1] :
    𝐆𝐋𝐕 = T.provabilityLogicOn (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) := by
  ext A;
  exact arithmetical_completeness_iff;

theorem equiv_provabilityLogicOn_Sigma1 [T.SoundOnHierarchy 𝚺 1] :
    𝐆𝐋𝐕 ≊ T.provabilityLogicOn (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) :=
  equiv_iff.mpr eq_provabilityLogicOn_Sigma1

end Logic.GLV

end FFL.ProvabilityLogic

end
