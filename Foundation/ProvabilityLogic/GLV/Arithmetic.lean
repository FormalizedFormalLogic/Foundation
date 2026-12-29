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

variable {α : Type u} {T : ArithmeticTheory} [T.Presentation 𝚺 1]

lemma exists_sigma1Realization {κ : Type*} [Nonempty κ] (M : RootedModel κ α) [Fintype M.World]
    [M.IsGL] (s : Finset α) (hs : ∀ a ∈ s, ∀ {x y : M.World}, x ≺ y → x ⊩ #a → y ⊩ #a) :
    ∃ f : Sigma1Realization α,
      ∀ a ∈ s, 𝗜𝚺₁ ⊢ f.val a 🡘 (T.solovayRealization M.extendRoot).val a := by
  classical
  set N := M.extendRoot;
  have hsN {a : α} (ha : a ∈ s) {x y : N.World} (hxy : x ≺ y) (hx : x ⊩ #a) : y ⊩ #a := by
    match x, y with
    | _, none => exact absurd hxy RootedModel.extendRoot.not_rel_none;
    | some x, some y => exact hs a ha hxy hx;
    | none, some y =>
      rcases eq_or_ne y M.root with rfl | hy;
      · exact hx;
      · exact hs a ha (M.root_rel y hy) hx;
  let f : Sigma1Realization α :=
    ⟨⟨fun a ↦ ⩖ i ∈ {i : N.World | i ⊩ #a}, θ T N i⟩, fun a ↦ by simp⟩;
  use f;
  intro a ha;
  apply complete _ _ fun (V : Type) _ _ ↦ ?_;
  suffices (∃ i : N.World, i ⊩ #a ∧ Θ T N V i) ↔ ∃ i : N.World, i ⊩ #a ∧ T.Solovay N V i by
    simpa [FirstOrder.models_iff, Theory.solovayRealization, f];
  grind [Θ.disjunction, Theory.Solovay];

variable [𝗜𝚺₁ ⪯ T] {A : Formula α}

theorem arithmetical_soundness (h : 𝐆𝐋𝐕 ⊢ A) (f : Sigma1Realization α) :
    T ⊢ f.toRealization T A := by
  induction h with
  | axm hA =>
    rcases hA with hA | ⟨a, rfl⟩;
    · exact WeakerThan.pbl (GL.arithmetical_soundness (normalOf.axm hA));
    · exact WeakerThan.pbl (provable_sigma_one_complete (f.sigma1 a));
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
  obtain ⟨f, hf⟩ := exists_sigma1Realization (T := T) M A.atoms hs;
  use f;
  intro hfA;
  have h₁ : T ⊢ T.solovayRealization M.extendRoot T A :=
    K_left (WeakerThan.pbl (Formula.interpret_iff_of_atoms (𝔅 := T.standardProvability) hf)) ⨀ hfA;
  simpa [height] using theory_height T (M := M.extendRoot)
    (forces_dia.mpr ⟨some M.root, trivial, RootedModel.extendRoot.forces_some.not.mpr hMA⟩) h₁;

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

omit [DecidableEq α] in
theorem arithmetical_completeness_iff [T.SoundOnHierarchy 𝚺 1] :
    𝐆𝐋𝐕 ⊢ A ↔ ∀ f : Sigma1Realization α, T ⊢ f.toRealization T A := by
  classical
  exact provability_TFAE.out 1 3

end Logic.GLV

end FFL.ProvabilityLogic

end
