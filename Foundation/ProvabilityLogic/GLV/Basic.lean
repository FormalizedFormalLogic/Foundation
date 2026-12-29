module

public import Foundation.ProvabilityLogic.S.Basic

/-!
# The logic `GLV`

## References

- [Boo94]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Kripke Kripke.Model Kripke.Model.World

abbrev Logic.GLV {α : Type*} : Logic α :=
  normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {#a 🡒 □#a | a})

notation "𝐆𝐋𝐕" => Logic.GLV

noncomputable def Formula.persistenceAxiom {α : Type*} [DecidableEq α] (A : Formula α) :
    Formula α :=
  (A.atoms.image fun a ↦ #a 🡒 □#a).conj

universe u

namespace Logic.GLV

variable {α : Type*} {A : Formula α}

lemma of_GL (h : 𝐆𝐋 ⊢ A) : 𝐆𝐋𝐕 ⊢ A := by
  induction h with
  | axm hA => exact normalOf.axm (Or.inl hA);
  | mdp _ _ ihAB ihA => exact normalOf.mdp ihAB ihA;
  | nec _ ih => exact normalOf.nec ih;
  | axiomK => exact normalOf.axiomK;
  | _ => simp;

lemma axiomPersistence (a : α) : 𝐆𝐋𝐕 ⊢ #a 🡒 □#a := normalOf.axm (Or.inr ⟨a, rfl⟩)

instance : (𝐆𝐋 : Logic α) ⪯ 𝐆𝐋𝐕 := ⟨fun _ ↦ of_GL⟩

instance [Nonempty α] : (𝐆𝐋 : Logic α) ⪱ 𝐆𝐋𝐕 :=
  .of_unprovable_provable (fun h ↦ S.not_axiomPersistence (S.of_GL h))
    (axiomPersistence (Classical.arbitrary α))

lemma not_axiomP : 𝐆𝐋𝐕 ⊬ (∼□⊥ : Formula α) := by
  intro h;
  apply normalOf.sound (M := pointModel fun _ ↦ True) _ h 0 fun _ h ↦ h.elim;
  rintro _ ((⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨a, rfl⟩) x <;> exact fun _ _ h ↦ h.elim;

variable [DecidableEq α]

lemma of_GL_boxdot_persistenceAxiom (h : 𝐆𝐋 ⊢ ⊡A.persistenceAxiom 🡒 A) : 𝐆𝐋𝐕 ⊢ A := by
  have hC : 𝐆𝐋𝐕 ⊢ A.persistenceAxiom := by
    simp [Formula.persistenceAxiom, FConj_iff_forall_provable, axiomPersistence];
  exact of_GL h ⨀ K_intro hC (normalOf.nec hC);

lemma persistent_of_forces_boxdot_persistenceAxiom {κ : Type*} [Nonempty κ]
    {M : RootedModel κ α} (h : M.root ⊩ ⊡A.persistenceAxiom) {a : α} (ha : a ∈ A.atoms)
    {x y : M.World} (hxy : x ≺ y) (hx : x ⊩ #a) : y ⊩ #a := by
  have hCx : x ⊩ A.persistenceAxiom := by
    rcases eq_or_ne x M.root with rfl | hx;
    · exact (forces_boxdot.mp h).1;
    · exact (forces_boxdot.mp h).2 x (M.root_rel x hx);
  exact forces_conj.mp hCx _ (Finset.mem_image_of_mem _ ha) hx y hxy;

lemma exists_countermodel {α : Type u} [DecidableEq α] {A : Formula α}
    (h : 𝐆𝐋 ⊬ ⊡A.persistenceAxiom 🡒 A) :
    ∃ (κ : Type u) (_ : Nonempty κ) (M : RootedModel κ α) (_ : M.IsFiniteGL),
      M.root ⊮ A ∧ ∀ a ∈ A.atoms, ∀ {x y : M.World}, x ≺ y → x ⊩ #a → y ⊩ #a := by
  obtain ⟨κ, _, M, _, hM⟩ :
      ∃ (κ : Type u) (_ : Nonempty κ) (M : RootedModel κ α) (_ : M.IsFiniteGL),
        M.root ⊮ ⊡A.persistenceAxiom 🡒 A := by
    simpa using GL.iff_root_forces.not.mp h;
  obtain ⟨h₁, h₂⟩ := not_forces_imp.mp hM;
  exact ⟨κ, inferInstance, M, inferInstance, h₂,
    fun _ ha _ _ ↦ persistent_of_forces_boxdot_persistenceAxiom h₁ ha⟩;

end Logic.GLV

end FFL.ProvabilityLogic

end
