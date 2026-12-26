module

public import Foundation.Propositional.Logic.Basic
public import Foundation.Logic.LindenbaumAlgebra
public import Foundation.Vorspiel.Order.Heyting

@[expose] public section
set_option autoImplicit true

namespace FFL.Propositional

universe u w

variable {α : Type u}

namespace Formula

def hVal {ℍ : Type*} [HeytingAlgebra ℍ] (v : α → ℍ) : Formula α → ℍ
  | atom a => v a
  | ⊥      => ⊥
  | φ ⋏ ψ  => φ.hVal v ⊓ ψ.hVal v
  | φ ⋎ ψ  => φ.hVal v ⊔ ψ.hVal v
  | φ 🡒 ψ  => φ.hVal v ⇨ ψ.hVal v

variable {ℍ : Type*} [HeytingAlgebra ℍ] (v : α → ℍ)

@[simp] lemma hVal_atom (a : α) : (atom a).hVal v = v a := rfl

@[simp] lemma hVal_falsum : (⊥ : Formula α).hVal v = ⊥ := rfl

@[simp] lemma hVal_and (φ ψ : Formula α) : (φ ⋏ ψ).hVal v = φ.hVal v ⊓ ψ.hVal v := rfl

@[simp] lemma hVal_or (φ ψ : Formula α) : (φ ⋎ ψ).hVal v = φ.hVal v ⊔ ψ.hVal v := rfl

@[simp] lemma hVal_imp (φ ψ : Formula α) : (φ 🡒 ψ).hVal v = φ.hVal v ⇨ ψ.hVal v := rfl

@[simp] lemma hVal_verum : (⊤ : Formula α).hVal v = ⊤ := by simp [Formula.top_def];

@[simp] lemma hVal_neg (φ : Formula α) : (∼φ).hVal v = (φ.hVal v)ᶜ := by simp [Formula.neg_def];

end Formula

structure Heyting.Model (α : Type*) where
  Algebra : Type*
  valAtom : α → Algebra
  [heyting : HeytingAlgebra Algebra]
  [nontrivial : Nontrivial Algebra]

namespace Heyting.Model

variable (ℍ : Heyting.Model α)

instance : CoeSort (Heyting.Model α) (Type _) := ⟨Algebra⟩

instance : HeytingAlgebra ℍ := ℍ.heyting

instance : Nontrivial ℍ := ℍ.nontrivial

def hVal (ℍ : Heyting.Model α) (φ : Formula α) : ℍ := φ.hVal ℍ.valAtom

scoped [FFL.Propositional] infix:45 " ⊧ₕ " => FFL.Propositional.Heyting.Model.hVal

@[simp] lemma hVal_falsum : (ℍ ⊧ₕ ⊥) = ⊥ := rfl

@[simp] lemma hVal_and (φ ψ : Formula α) : (ℍ ⊧ₕ φ ⋏ ψ) = (ℍ ⊧ₕ φ) ⊓ (ℍ ⊧ₕ ψ) := rfl

@[simp] lemma hVal_or (φ ψ : Formula α) : (ℍ ⊧ₕ φ ⋎ ψ) = (ℍ ⊧ₕ φ) ⊔ (ℍ ⊧ₕ ψ) := rfl

@[simp] lemma hVal_imply (φ ψ : Formula α) : (ℍ ⊧ₕ φ 🡒 ψ) = (ℍ ⊧ₕ φ) ⇨ (ℍ ⊧ₕ ψ) := rfl

@[simp] lemma hVal_iff (φ ψ : Formula α) : (ℍ ⊧ₕ φ 🡘 ψ) = bihimp (ℍ ⊧ₕ φ) (ℍ ⊧ₕ ψ) := by
  simp [LogicalConnective.iff, bihimp, inf_comm]

@[simp] lemma hVal_verum : (ℍ ⊧ₕ ⊤) = ⊤ := by simp [Formula.top_def];

@[simp] lemma hVal_not (φ : Formula α) : (ℍ ⊧ₕ ∼φ) = (ℍ ⊧ₕ φ)ᶜ := by simp [Formula.neg_def];

instance : Semantics (Heyting.Model α) (Formula α) := ⟨fun ℍ φ ↦ (ℍ ⊧ₕ φ) = ⊤⟩

lemma val_def {ℍ : Heyting.Model α} {φ : Formula α} : ℍ ⊧ φ ↔ φ.hVal ℍ.valAtom = ⊤ := by rfl

lemma val_def' {ℍ : Heyting.Model α} {φ : Formula α} : ℍ ⊧ φ ↔ (ℍ ⊧ₕ φ) = ⊤ := by rfl

instance : Semantics.Top (Heyting.Model α) := ⟨fun ℍ ↦ by simp [val_def]⟩

instance : Semantics.Bot (Heyting.Model α) := ⟨fun ℍ ↦ by simp [val_def]⟩

instance : Semantics.And (Heyting.Model α) := ⟨fun {ℍ φ ψ} ↦ by simp [val_def]⟩

@[simp] lemma val_imply {φ ψ : Formula α} : ℍ ⊧ φ 🡒 ψ ↔ (ℍ ⊧ₕ φ) ≤ (ℍ ⊧ₕ ψ) := by
  simp [val_def]; rfl

@[simp] lemma val_iff {φ ψ : Formula α} : ℍ ⊧ φ 🡘 ψ ↔ (ℍ ⊧ₕ φ) = (ℍ ⊧ₕ ψ) := by
  simp [LogicalConnective.iff, antisymm_iff]

lemma val_not (φ : Formula α) : ℍ ⊧ ∼φ ↔ (ℍ ⊧ₕ φ) = ⊥ := by
  simp only [val_def, Formula.hVal_neg];
  rw [←HeytingAlgebra.himp_bot, himp_eq_top_iff, le_bot_iff];
  rfl

@[simp] lemma val_or (φ ψ : Formula α) : ℍ ⊧ φ ⋎ ψ ↔ (ℍ ⊧ₕ φ) ⊔ (ℍ ⊧ₕ ψ) = ⊤ := by
  simp [val_def]; rfl

def mod (𝔸 : Set (Formula α)) : Set (Heyting.Model α) :=
  Semantics.models (Heyting.Model α) 𝔸

variable {𝔸 : Set (Formula α)} {L : Logic α} {φ : Formula α}

lemma mod_models_iff :
    mod.{_,w} 𝔸 ⊧ φ ↔ ∀ ℍ : Heyting.Model.{_,w} α, ℍ ⊧* 𝔸 → ℍ ⊧ φ := by
  simp [mod, Semantics.models, Semantics.set_models_iff]

lemma sound : Logic.minimalOf 𝔸 ⊢ φ → mod 𝔸 ⊧ φ := by
  intro d;
  apply mod_models_iff.mpr;
  intro ℍ hℍ;
  induction (d : Logic.MinimalOf 𝔸 φ) with
  | axm hφ => exact hℍ.models_set hφ;
  | @mdp φ ψ _ _ ihpq ihp =>
    have : (ℍ ⊧ₕ φ) ≤ (ℍ ⊧ₕ ψ) := by simpa using ihpq
    apply val_def'.mpr; simpa [val_def'.mp ihp] using this
  | _ => simp

instance : Sound (Logic.minimalOf 𝔸) (mod 𝔸) := ⟨sound⟩

instance : Sound L (mod L) := ⟨fun h ↦ mod_models_iff.mpr fun _ hℍ ↦ hℍ.models_set h⟩

section

open Entailment.LindenbaumAlgebra

variable [DecidableEq α] [Entailment.Consistent L] [Entailment.Int L]

def lindenbaum (L : Logic α) [Entailment.Consistent L] [Entailment.Int L] : Heyting.Model α where
  Algebra := Entailment.LindenbaumAlgebra L
  valAtom a := ⟦.atom a⟧
  heyting := Entailment.LindenbaumAlgebra.heyting _

lemma lindenbaum_val_eq : (lindenbaum L ⊧ₕ φ) = ⟦φ⟧ := by
  induction φ with
  | and φ ψ ihp ihq => simp_all; rfl;
  | or _ _ ihp ihq => simp_all; tauto;
  | imp _ _ ihp ihq => simp_all; tauto;
  | _ => rfl

lemma lindenbaum_complete_iff : lindenbaum L ⊧ φ ↔ L ⊢ φ := by
  rw [val_def', lindenbaum_val_eq]
  exact provable_iff_eq_top.symm

instance : Sound L (lindenbaum L) := ⟨lindenbaum_complete_iff.mpr⟩

instance : Complete L (lindenbaum L) := ⟨lindenbaum_complete_iff.mp⟩

end

lemma complete [Entailment.Int L] (h : mod.{_, u} L ⊧ φ) : L ⊢ φ := by
  classical
  wlog Con : Entailment.Consistent L
  · exact Entailment.not_consistent_iff_inconsistent.mp Con φ
  exact lindenbaum_complete_iff.mp <| mod_models_iff.mp h (lindenbaum L) <| by
    constructor;
    intro ψ hψ;
    exact lindenbaum_complete_iff.mpr hψ;

instance [Entailment.Int L] : Complete L (mod.{_,u} L) := ⟨complete⟩

instance [Entailment.Int (Logic.minimalOf 𝔸)] : Complete (Logic.minimalOf 𝔸) (mod.{_,u} 𝔸) :=
  ⟨fun h ↦ complete <| mod_models_iff.mpr fun ℍ hℍ ↦
    mod_models_iff.mp h ℍ ⟨fun _ hψ ↦ hℍ.models_set (Logic.minimalOf.axm hψ)⟩⟩

end Heyting.Model

end FFL.Propositional
end
