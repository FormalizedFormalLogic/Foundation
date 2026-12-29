module

public import Foundation.ProvabilityLogic.GLV.Arithmetic
public import Foundation.ProvabilityLogic.SV.Basic

/-!
# Arithmetical completeness theorem for `SV`

`𝐒𝐕` is the logic of true provability principles under `𝚺₁` realizations.

## References

- [Vis81]
- [Boo94]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder Arithmetic ProvabilityAbstraction Bootstrapping.SolovaySentences
open Kripke Kripke.Model Kripke.Model.World

universe u

namespace Logic.SV

variable {α : Type u} {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] [ℕ↓[ℒₒᵣ] ⊧* T]
         {A : Formula α}

theorem arithmetical_soundness (h : 𝐒𝐕 ⊢ A) (f : Sigma1Realization α) :
    ℕ↓[ℒₒᵣ] ⊧ f.toRealization T A := by
  induction h with
  | mem₁ h => exact models_of_provable inferInstance (GLV.arithmetical_soundness h f);
  | mem₂ h =>
    obtain ⟨B, rfl⟩ := h;
    simp only [Formula.standardInterpret, Formula.interpret, Semantics.Imp.models_imply];
    exact fun h ↦ models_of_provable inferInstance (T.standardProvability.sound_on h);
  | mdp _ _ ih₁ ih₂ => exact Semantics.Imp.models_imply.mp ih₁ ih₂;

variable [DecidableEq α]

lemma GLV_rflSubfmls_of_arithmetical
    (h : ∀ f : Sigma1Realization α, ℕ↓[ℒₒᵣ] ⊧ f.toRealization T A) :
    𝐆𝐋𝐕 ⊢ A.rflSubfmls.conj 🡒 A := by
  have : ℕ↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (inferInstance : ℕ↓[ℒₒᵣ] ⊧* T);
  contrapose! h;
  obtain ⟨κ, _, M, _, hM, hs⟩ := GLV.exists_countermodel (mt GLV.of_GL_boxdot_persistenceAxiom h);
  obtain ⟨hMrfl, hMA⟩ := not_forces_imp.mp hM;
  have : Fintype M.World := Fintype.ofFinite _;
  let f := T.sigma1SolovayRealization M.extendRoot;
  use f;
  have hroot (B : Formula α) (hB : □B ∈ A.subfmls) : M.root ⊩ □B 🡒 B :=
    forces_conj.mp hMrfl _ (Finset.mem_image.mpr ⟨B, by simpa using hB, rfl⟩);
  have h₁ : 𝗜𝚺₁ ⊢ T.solovay M.extendRoot none 🡒 ∼T.solovayRealization M.extendRoot T A :=
    (rfl_mainlemma T hroot Formula.mem_subfmls_self).2 hMA;
  have h₂ : 𝗜𝚺₁ ⊢ f.toRealization T A 🡘 T.solovayRealization M.extendRoot T A :=
    Formula.interpret_iff_of_atoms fun a ha ↦ provable_sigma1SolovayRealization_iff T
      (RootedModel.extendRoot.forces_atom_of_rel (hs a (by simp [ha])));
  have h₃ : ℕ↓[ℒₒᵣ] ⊧ T.solovay M.extendRoot none 🡒 ∼f.toRealization T A :=
    models_of_provable (T := 𝗜𝚺₁) inferInstance (by cl_prover [h₁, h₂]);
  have h₄ : ℕ↓[ℒₒᵣ] ⊧ T.solovay M.extendRoot none :=
    models_iff.mpr <| val_solovay.mpr <| solovay_root_sound T (M := M.extendRoot);
  simp_all

/-- - [Vis81]
- [Boo94, Chapter 9]
-/
theorem provability_TFAE : [
    𝐒𝐕 ⊢ A,
    𝐆𝐋𝐕 ⊢ A.rflSubfmls.conj 🡒 A,
    ∀ f : Sigma1Realization α, ℕ↓[ℒₒᵣ] ⊧ f.toRealization T A
  ].TFAE := by
  tfae_have 1 → 3 := arithmetical_soundness;
  tfae_have 3 → 2 := GLV_rflSubfmls_of_arithmetical;
  tfae_have 2 → 1 := of_GLV_rflSubfmls;
  tfae_finish;

lemma iff_provable_GLV_rflSubfmls : 𝐒𝐕 ⊢ A ↔ 𝐆𝐋𝐕 ⊢ A.rflSubfmls.conj 🡒 A :=
  (provability_TFAE (T := 𝗜𝚺₁)).out 1 2

omit [DecidableEq α]

theorem arithmetical_completeness_iff :
    𝐒𝐕 ⊢ A ↔ ∀ f : Sigma1Realization α, ℕ↓[ℒₒᵣ] ⊧ f.toRealization T A := by
  classical
  exact provability_TFAE.out 1 3

theorem eq_provabilityLogicRelativeToOn_TA_Sigma1 :
    𝐒𝐕 = T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) := by
  ext A;
  simpa [ArithmeticTheory.provabilityLogicRelativeToOn, Arithmetic.TA.provable_iff,
    Logic.provable_iff_mem] using arithmetical_completeness_iff;

theorem equiv_provabilityLogicRelativeToOn_TA_Sigma1 :
    𝐒𝐕 ≊ T.provabilityLogicRelativeToOn 𝗧𝗔 (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1) (α := α) :=
  equiv_iff.mpr eq_provabilityLogicRelativeToOn_TA_Sigma1

end Logic.SV

end FFL.ProvabilityLogic

end
