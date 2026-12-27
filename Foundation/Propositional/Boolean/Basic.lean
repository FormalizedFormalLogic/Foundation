module

public import Foundation.Propositional.Formula.Basic
public import Foundation.Logic.Semantics

@[expose] public section

namespace FFL.Propositional

variable {α : Type*}

abbrev Tarski.Valuation (α : Type*) := α → Prop

namespace Formula

open Propositional.Tarski (Valuation)

def val (v : Valuation α) : Formula α → Prop
  | atom a  => v a
  | ⊥       => False
  | φ 🡒 ψ   => val v φ → val v ψ
  | φ ⋏ ψ   => val v φ ∧ val v ψ
  | φ ⋎ ψ   => val v φ ∨ val v ψ

variable {v : Valuation α} {φ ψ : Formula α}

instance semantics : Semantics (Valuation α) (Formula α) := ⟨fun v ↦ val v⟩

lemma models_iff_val : v ⊧ φ ↔ val v φ := iff_of_eq rfl

instance : Semantics.Tarski (Valuation α) where
  models_verum := by simp [models_iff_val, val]
  models_falsum := by simp [models_iff_val, val]
  models_and := by simp [models_iff_val, val]
  models_or  := by simp [models_iff_val, val]
  models_not := by simp [models_iff_val, val]
  models_imply := by simp [models_iff_val, val]

@[simp] protected lemma models_atom {a : α} : v ⊧ (.atom a) ↔ v a := iff_of_eq rfl

lemma eq_fml_of_eq_atom {v u : Valuation α} (h : ∀ {a : α}, v a ↔ u a) :
    (∀ {φ : Formula α}, v ⊧ φ ↔ u ⊧ φ) := by
  intro φ;
  induction φ with
  | atom => apply h;
  | _ => simp [*]

lemma iff_subst_self {β} {v : Valuation β} (s : Substitution α β) :
    ((fun a ↦ val v ((.atom a)⟦s⟧)) : Valuation α) ⊧ φ ↔ v ⊧ (φ⟦s⟧) := by
  induction φ with
  | atom a => simp [val, models_iff_val];
  | falsum => simp;
  | imp φ ψ ihφ ihψ => grind
  | and φ ψ ihφ ihψ => grind
  | or φ ψ ihφ ihψ => grind

@[grind =>]
lemma equiv_of_letterless (hl : φ.Letterless) : ∀ v w : Valuation _, v ⊧ φ ↔ w ⊧ φ := by
  intro v w;
  induction φ with
  | atom a => grind;
  | falsum => grind;
  | imp φ ψ ihφ ihψ => grind
  | and φ ψ ihφ ihψ => grind
  | or φ ψ ihφ ihψ => grind

end Formula



namespace Formula

open Semantics (Valid)
open Formula (atom)
open _root_.FFL.Propositional.Tarski

variable {v : Tarski.Valuation α} {φ ψ : Formula α}

abbrev IsTautology (φ : Formula α) := Valid (Tarski.Valuation α) φ

@[grind <=]
lemma subst_isTautology {β} (h : φ.IsTautology) : ∀ s : Substitution α β, (φ⟦s⟧).IsTautology := by
  intro s v;
  apply Formula.iff_subst_self s |>.mp;
  apply h;

@[grind =]
lemma iff_and_isTautology : (φ ⋏ ψ).IsTautology ↔ (φ.IsTautology) ∧ (ψ.IsTautology) := by
  constructor;
  · intro h;
    constructor;
    · intro v; exact h v |>.1;
    · intro v; exact h v |>.2;
  · rintro ⟨hφ, hψ⟩ v;
    have := hφ v;
    have := hψ v;
    tauto;

@[grind <=]
lemma or_isTautology_of : φ.IsTautology ∨ ψ.IsTautology → (φ ⋎ ψ).IsTautology := by
  rintro (hφ | hψ) v;
  · left; exact hφ v;
  · right; exact hψ v;

@[grind <=]
lemma imp_isTautology_of : (ψ.IsTautology) → (φ 🡒 ψ).IsTautology := by
  intro hψ v h;
  apply hψ;
alias tautology_afortiori := imp_isTautology_of

@[simp, grind .]
lemma not_bot_isTautology : ¬((⊥ : Formula α).IsTautology) := by
  intro h;
  have := @h (fun _ => True);
  simp at this;

@[simp, grind .]
lemma top_isTautology : (⊤ : Formula α).IsTautology := by intro v; simp;

@[grind =>]
lemma tautology_of_letterless_of_not_neg_isTautology (hl : φ.Letterless) :
    ¬((∼φ).IsTautology) → φ.IsTautology := by
  intro h v;
  obtain ⟨w, hw⟩ : ∃ x : Tarski.Valuation _, x ⊧ φ := by simpa [IsTautology, Valid] using h;
  grind

@[grind =>]
lemma neg_isTautology_of_letterless_of_isTautology (hl : φ.Letterless) :
    ¬φ.IsTautology → (∼φ).IsTautology := by grind

end Formula


end FFL.Propositional
end
