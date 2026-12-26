module

public import Foundation.Logic.LogicSymbol
public import Mathlib.Logic.Encodable.Basic

@[expose]
public section

namespace FFL.Propositional

variable {α : Type*}

inductive Formula (α : Type*) : Type _
  | atom   : α → Formula α
  | falsum : Formula α
  | and    : Formula α → Formula α → Formula α
  | or     : Formula α → Formula α → Formula α
  | imp    : Formula α → Formula α → Formula α
  deriving DecidableEq

abbrev FormulaSet (α) := Set (Formula α)

abbrev FormulaFinset (α) := Finset (Formula α)

variable {φ ψ φ₁ ψ₁ φ₂ ψ₂ : Formula α} {a : α}


namespace Formula

prefix:max "#" => Formula.atom

abbrev neg (φ : Formula α) : Formula α := imp φ falsum

abbrev verum : Formula α := imp falsum falsum

instance : LogicalConnective (Formula α) where
  arrow := imp
  wedge := and
  vee := or
  tilde := neg

instance : LogicalNeutral (Formula α) where
  top := verum
  bot := falsum

instance : FFL.NegAbbrev (Formula α) := by tauto;

section ToString

variable [ToString α]

def toStr : Formula α → String
  | ⊤       => "\\top"
  | ⊥       => "\\bot"
  | atom a  => "{" ++ toString a ++ "}"
  | ∼φ      => "\\lnot " ++ toStr φ
  | φ ⋏ ψ   => "\\left(" ++ toStr φ ++ " \\land " ++ toStr ψ ++ "\\right)"
  | φ ⋎ ψ   => "\\left(" ++ toStr φ ++ " \\lor "  ++ toStr ψ ++ "\\right)"
  | φ 🡒 ψ   => "\\left(" ++ toStr φ ++ " \\rightarrow " ++ toStr ψ ++ "\\right)"

instance : Repr (Formula α) := ⟨fun t _ => toStr t⟩
instance : ToString (Formula α) := ⟨toStr⟩

end ToString

lemma and_inj : φ₁ ⋏ φ₂ = ψ₁ ⋏ ψ₂ ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ := Iff.of_eq <| and.injEq _ _ _ _
lemma or_inj : φ₁ ⋎ φ₂ = ψ₁ ⋎ ψ₂ ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ := Iff.of_eq <| or.injEq _ _ _ _
lemma imp_inj : φ₁ 🡒 φ₂ = ψ₁ 🡒 ψ₂ ↔ φ₁ = ψ₁ ∧ φ₂ = ψ₂ := Iff.of_eq <| imp.injEq _ _ _ _
lemma neg_inj : ∼φ = ∼ψ ↔ φ = ψ := by simp [NegAbbrev.neg, imp_inj]

lemma neg_def : ∼φ = φ 🡒 ⊥ := rfl
lemma top_def : (⊤ : Formula α) = ⊥ 🡒 ⊥ := rfl
lemma iff_def (φ ψ : Formula α) : φ 🡘 ψ = (φ 🡒 ψ) ⋏ (ψ 🡒 φ) := by rfl


@[grind]
def complexity : Formula α → ℕ
| atom _  => 0
| ⊥       => 0
| φ 🡒 ψ  => max φ.complexity ψ.complexity + 1
| φ ⋏ ψ   => max φ.complexity ψ.complexity + 1
| φ ⋎ ψ   => max φ.complexity ψ.complexity + 1

@[simp, grind =] lemma complexity_bot : (⊥ : Formula α).complexity = 0 := rfl
@[simp, grind =] lemma complexity_atom : (atom a).complexity = 0 := rfl
@[simp, grind =]
lemma complexity_imp : complexity (φ 🡒 ψ) = max φ.complexity ψ.complexity + 1 := rfl
@[simp, grind =]
lemma complexity_and : complexity (φ ⋏ ψ) = max φ.complexity ψ.complexity + 1 := rfl
@[simp, grind =] lemma complexity_or : complexity (φ ⋎ ψ) = max φ.complexity ψ.complexity + 1 := rfl


@[elab_as_elim, induction_eliminator]
def rec' {C : Formula α → Sort*}
    (atom : ∀ a, C (#a))
    (falsum : C ⊥)
    (and : ∀ φ ψ, C φ → C ψ → C (φ ⋏ ψ))
    (or : ∀ φ ψ, C φ → C ψ → C (φ ⋎ ψ))
    (imp : ∀ φ ψ, C φ → C ψ → C (φ 🡒 ψ)) :
    (φ : Formula α) → C φ
  | #a    => atom a
  | ⊥     => falsum
  | φ ⋏ ψ => and φ ψ (rec' atom falsum and or imp φ) (rec' atom falsum and or imp ψ)
  | φ ⋎ ψ => or φ ψ (rec' atom falsum and or imp φ) (rec' atom falsum and or imp ψ)
  | φ 🡒 ψ => imp φ ψ (rec' atom falsum and or imp φ) (rec' atom falsum and or imp ψ)

@[elab_as_elim, cases_eliminator]
def cases' {C : Formula α → Sort*}
    (atom : ∀ a, C (#a))
    (falsum : C ⊥)
    (and : ∀ φ ψ, C (φ ⋏ ψ))
    (or : ∀ φ ψ, C (φ ⋎ ψ))
    (imp : ∀ φ ψ, C (φ 🡒 ψ)) :
    (φ : Formula α) → C φ
  | #a    => atom a
  | ⊥     => falsum
  | φ ⋏ ψ => and φ ψ
  | φ ⋎ ψ => or φ ψ
  | φ 🡒 ψ => imp φ ψ

section Encodable

variable [Encodable α]
open Encodable

def toNat : Formula α → ℕ
  | ⊥       => (Nat.pair 0 0) + 1
  | atom a  => (Nat.pair 1 <| encode a) + 1
  | φ 🡒 ψ   => (Nat.pair 2 <| φ.toNat.pair ψ.toNat) + 1
  | φ ⋏ ψ   => (Nat.pair 3 <| φ.toNat.pair ψ.toNat) + 1
  | φ ⋎ ψ   => (Nat.pair 4 <| φ.toNat.pair ψ.toNat) + 1

def ofNat : ℕ → Option (Formula α)
  | 0 => none
  | e + 1 =>
    let idx := e.unpair.1
    let c := e.unpair.2
    match idx with
    | 0 => some ⊥
    | 1 => (decode c).map Formula.atom
    | 2 =>
      have : c.unpair.1 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_left_le _) <| Nat.unpair_right_le _
      have : c.unpair.2 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_right_le _) <| Nat.unpair_right_le _
      do
        let φ <- ofNat c.unpair.1
        let ψ <- ofNat c.unpair.2
        return φ 🡒 ψ
    | 3 =>
      have : c.unpair.1 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_left_le _) <| Nat.unpair_right_le _
      have : c.unpair.2 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_right_le _) <| Nat.unpair_right_le _
      do
        let φ <- ofNat c.unpair.1
        let ψ <- ofNat c.unpair.2
        return φ ⋏ ψ
    | 4 =>
      have : c.unpair.1 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_left_le _) <| Nat.unpair_right_le _
      have : c.unpair.2 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_right_le _) <| Nat.unpair_right_le _
      do
        let φ <- ofNat c.unpair.1
        let ψ <- ofNat c.unpair.2
        return φ ⋎ ψ
    | _ => none

lemma ofNat_toNat : ∀ (φ : Formula α), ofNat (toNat φ) = some φ
  | atom a  => by simp [toNat, ofNat, Nat.unpair_pair, encodek];
  | ⊥       => by simp [toNat, ofNat]
  | φ 🡒 ψ   => by simp [toNat, ofNat, ofNat_toNat φ, ofNat_toNat ψ]
  | φ ⋏ ψ   => by simp [toNat, ofNat, ofNat_toNat φ, ofNat_toNat ψ]
  | φ ⋎ ψ   => by simp [toNat, ofNat, ofNat_toNat φ, ofNat_toNat ψ]

instance : Encodable (Formula α) where
  encode := toNat
  decode := ofNat
  encodek := ofNat_toNat

end Encodable


section Letterless

@[grind]
def Letterless : Formula α → Prop
  | .atom _ => False
  | ⊥ => True
  | φ 🡒 ψ => (φ.Letterless) ∧ (ψ.Letterless)
  | φ ⋏ ψ => (φ.Letterless) ∧ (ψ.Letterless)
  | φ ⋎ ψ => (φ.Letterless) ∧ (ψ.Letterless)

attribute [grind =] NegAbbrev.neg

@[grind .] lemma not_letterless_atom {a : α} : ¬(Formula.Letterless (.atom a)) := by grind;
@[grind .] lemma letterless_falsum : (⊥ : Formula α).Letterless := by simp [Letterless];
@[grind .] lemma letterless_verum : (⊤ : Formula α).Letterless := by simp [Letterless];
@[grind =]
lemma letterless_imp {φ ψ : Formula α} : (φ 🡒 ψ).Letterless ↔ φ.Letterless ∧ ψ.Letterless := by
  simp [Letterless];
@[grind =]
lemma letterless_and : (φ ⋏ ψ).Letterless ↔ φ.Letterless ∧ ψ.Letterless := by simp [Letterless];
@[grind =]
lemma letterless_or : (φ ⋎ ψ).Letterless ↔ φ.Letterless ∧ ψ.Letterless := by simp [Letterless];
@[grind =]
lemma letterless_neg : (∼φ).Letterless ↔ φ.Letterless ∧ (⊥ : Formula α).Letterless := by grind;

end Letterless

end Formula


section Subformula

variable [DecidableEq α]

@[grind]
def Formula.subformulas : Formula α → Finset (Formula α)
  | ⊥      => {⊥}
  | atom a => {atom a}
  | φ 🡒 ψ  => insert (φ 🡒 ψ) (φ.subformulas ∪ ψ.subformulas)
  | φ ⋏ ψ  => insert (φ ⋏ ψ) (φ.subformulas ∪ ψ.subformulas)
  | φ ⋎ ψ  => insert (φ ⋎ ψ) (φ.subformulas ∪ ψ.subformulas)

namespace Formula.subformulas

variable {φ ψ χ ξ : Formula α}

@[simp, grind .] lemma mem_self : φ ∈ φ.subformulas := by induction φ <;> simp [subformulas];

@[grind ⇒]
protected lemma mem_imp (h : (ψ 🡒 χ) ∈ φ.subformulas) : ψ ∈ φ.subformulas ∧ χ ∈ φ.subformulas := by
  induction φ with
  | imp =>
    simp_all only [subformulas, Finset.mem_insert, imp_inj, Finset.mem_union];
    rcases h with ⟨_⟩ | ⟨⟨_⟩ | ⟨_⟩⟩ <;> simp_all;
  | or => simp_all only [subformulas, Finset.mem_insert, Finset.mem_union]; tauto;
  | and => simp_all only [subformulas, Finset.mem_insert, Finset.mem_union]; tauto;
  | _ => simp_all [subformulas];

@[grind! =>]
protected lemma mem_and (h : (ψ ⋏ χ) ∈ φ.subformulas) : ψ ∈ φ.subformulas ∧ χ ∈ φ.subformulas := by
  induction φ with
  | imp => simp_all only [subformulas, Finset.mem_insert, Finset.mem_union]; tauto;
  | or => simp_all only [subformulas, Finset.mem_insert, Finset.mem_union]; tauto;
  | and =>
    simp_all only [subformulas, Finset.mem_insert, Finset.mem_union, and_inj];
    rcases h with ⟨_⟩ | ⟨⟨_⟩ | ⟨_⟩⟩ <;> simp_all;
  | _ => simp_all [subformulas];

@[grind! =>]
protected lemma mem_or (h : (ψ ⋎ χ) ∈ φ.subformulas) : ψ ∈ φ.subformulas ∧ χ ∈ φ.subformulas := by
  induction φ with
  | imp => simp_all only [subformulas, Finset.mem_insert, Finset.mem_union]; tauto;
  | or =>
    simp_all only [subformulas, Finset.mem_insert, Finset.mem_union, or_inj];
    rcases h with ⟨_⟩ | ⟨⟨_⟩ | ⟨_⟩⟩ <;> simp_all;
  | and => simp_all only [subformulas, Finset.mem_insert, Finset.mem_union]; tauto;
  | _ => simp_all [subformulas];

@[grind! =>]
protected lemma mem_neg (h : (∼ψ) ∈ φ.subformulas) : ψ ∈ φ.subformulas ∧ ⊥ ∈ φ.subformulas := by
  grind


end Formula.subformulas


class FormulaFinset.SubformulaClosed (Γ : FormulaFinset α) where
  closed : ∀ φ ∈ Γ, φ.subformulas ⊆ Γ

namespace FormulaFinset.SubformulaClosed

variable {φ ψ χ : Formula α} {Γ : FormulaFinset α} [Γ.SubformulaClosed]

@[grind ⇒] lemma mem_and₁ (h : φ ⋏ ψ ∈ Γ) : φ ∈ Γ := by
  apply SubformulaClosed.closed _ h; simp [Formula.subformulas];
@[grind ⇒] lemma mem_and₂ (h : φ ⋏ ψ ∈ Γ) : ψ ∈ Γ := by
  apply SubformulaClosed.closed _ h; simp [Formula.subformulas];
@[grind ⇒] lemma mem_or₁ (h : φ ⋎ ψ ∈ Γ) : φ ∈ Γ := by
  apply SubformulaClosed.closed _ h; simp [Formula.subformulas];
@[grind ⇒] lemma mem_or₂ (h : φ ⋎ ψ ∈ Γ) : ψ ∈ Γ := by
  apply SubformulaClosed.closed _ h; simp [Formula.subformulas];
@[grind ⇒] lemma mem_imp₁ (h : φ 🡒 ψ ∈ Γ) : φ ∈ Γ := by
  apply SubformulaClosed.closed _ h; simp [Formula.subformulas];
@[grind ⇒] lemma mem_imp₂ (h : φ 🡒 ψ ∈ Γ) : ψ ∈ Γ := by
  apply SubformulaClosed.closed _ h; simp [Formula.subformulas];

instance subformulaClosed_subformulas {φ : Formula α} : SubformulaClosed (φ.subformulas) := ⟨by
  induction φ with
  | atom => simp [Formula.subformulas];
  | falsum => simp [Formula.subformulas];
  | imp φ ψ ihφ ihψ =>
    rintro ξ hξ;
    rcases (by simpa [Formula.subformulas] using hξ) with (rfl | hξ | hξ);
    · tauto;
    · trans φ.subformulas;
      · exact ihφ _ hξ;
      · intro; simp_all [Formula.subformulas];
    · trans ψ.subformulas;
      · exact ihψ _ hξ;
      · intro; simp_all [Formula.subformulas];
  | and φ ψ ihφ ihψ =>
    rintro ξ hξ;
    rcases (by simpa [Formula.subformulas] using hξ) with (rfl | hξ | hξ);
    · tauto;
    · trans φ.subformulas;
      · exact ihφ _ hξ;
      · intro; simp_all [Formula.subformulas];
    · trans ψ.subformulas;
      · exact ihψ _ hξ;
      · intro; simp_all [Formula.subformulas];
  | or φ ψ ihφ ihψ =>
    rintro ξ hξ;
    rcases (by simpa [Formula.subformulas] using hξ) with (rfl | hξ | hξ);
    · tauto;
    · trans φ.subformulas;
      · exact ihφ _ hξ;
      · intro; simp_all [Formula.subformulas];
    · trans ψ.subformulas;
      · exact ihψ _ hξ;
      · intro; simp_all [Formula.subformulas];
⟩

end FormulaFinset.SubformulaClosed


class FormulaSet.SubformulaClosed (T : FormulaSet α) where
  closed : ∀ φ ∈ T, ↑φ.subformulas ⊆ T


namespace FormulaSet.SubformulaClosed

variable {φ ψ χ : Formula α} {T : FormulaSet α} [T.SubformulaClosed]

@[grind ⇒] protected lemma mem_and₁ (h : φ ⋏ ψ ∈ T) : φ ∈ T := by
  apply closed _ h; simp [Formula.subformulas];
@[grind ⇒] protected lemma mem_and₂ (h : φ ⋏ ψ ∈ T) : ψ ∈ T := by
  apply closed _ h; simp [Formula.subformulas];
@[grind ⇒] protected lemma mem_or₁ (h : φ ⋎ ψ ∈ T) : φ ∈ T := by
  apply closed _ h; simp [Formula.subformulas];
@[grind ⇒] protected lemma mem_or₂ (h : φ ⋎ ψ ∈ T) : ψ ∈ T := by
  apply closed _ h; simp [Formula.subformulas];
@[grind ⇒] protected lemma mem_imp₁ (h : φ 🡒 ψ ∈ T) : φ ∈ T := by
  apply closed _ h; simp [Formula.subformulas];
@[grind ⇒] protected lemma mem_imp₂ (h : φ 🡒 ψ ∈ T) : ψ ∈ T := by
  apply closed _ h; simp [Formula.subformulas];

instance {φ : Formula α} : SubformulaClosed φ.subformulas.toSet := ⟨by
  simpa using FormulaFinset.SubformulaClosed.subformulaClosed_subformulas (φ := φ) |>.closed;
⟩


end FormulaSet.SubformulaClosed

end Subformula


/-! ### Substitution -/

namespace Formula

variable {α β γ : Type*}

abbrev Substitution (α β : Type*) := α → Formula β

abbrev Substitution.id : Substitution α α := fun a ↦ #a

def subst (s : Substitution α β) : Formula α → Formula β
  | #a    => s a
  | ⊥     => ⊥
  | φ ⋏ ψ => φ.subst s ⋏ ψ.subst s
  | φ ⋎ ψ => φ.subst s ⋎ ψ.subst s
  | φ 🡒 ψ => φ.subst s 🡒 ψ.subst s

scoped notation:80 φ "⟦" s "⟧" => Formula.subst s φ

variable {s : Substitution α β} {φ ψ : Formula α}

@[simp, grind =] lemma subst_atom {a : α} : (#a)⟦s⟧ = s a := rfl
@[simp, grind =] lemma subst_bot : (⊥ : Formula α)⟦s⟧ = ⊥ := rfl
@[simp, grind =] lemma subst_top : (⊤ : Formula α)⟦s⟧ = ⊤ := rfl
@[simp, grind =] lemma subst_imp : (φ 🡒 ψ)⟦s⟧ = φ⟦s⟧ 🡒 ψ⟦s⟧ := rfl
@[simp, grind =] lemma subst_neg : (∼φ)⟦s⟧ = ∼φ⟦s⟧ := rfl
@[simp, grind =] lemma subst_and : (φ ⋏ ψ)⟦s⟧ = φ⟦s⟧ ⋏ ψ⟦s⟧ := rfl
@[simp, grind =] lemma subst_or : (φ ⋎ ψ)⟦s⟧ = φ⟦s⟧ ⋎ ψ⟦s⟧ := rfl
@[simp, grind =] lemma subst_iff : (φ 🡘 ψ)⟦s⟧ = φ⟦s⟧ 🡘 ψ⟦s⟧ := rfl

@[simp, grind =]
lemma subst_id : φ⟦.id⟧ = φ := by induction φ <;> grind;

@[grind]
def Substitution.comp (s₁ : Substitution α β) (s₂ : Substitution β γ) : Substitution α γ :=
  fun a ↦ (s₁ a)⟦s₂⟧

scoped infixr:80 " ∘ " => Substitution.comp

@[simp, grind =]
lemma subst_comp {s₁ : Substitution α β} {s₂ : Substitution β γ} : φ⟦s₁ ∘ s₂⟧ = φ⟦s₁⟧⟦s₂⟧ := by
  induction φ <;> grind;

def ZeroSubstitution (α β : Type*) := { s : Substitution α β // ∀ {a : α}, ((#a)⟦s⟧).Letterless }

instance : Coe (ZeroSubstitution α β) (Substitution α β) := ⟨Subtype.val⟩

@[grind .]
lemma letterless_zeroSubst {s : ZeroSubstitution α β} : (φ⟦s.val⟧).Letterless := by
  induction φ;
  case atom => exact s.property;
  all_goals simp_all [Letterless];

end Formula

open Formula in
class SubstitutionClosed (S : Set (Formula α)) where
  closed : ∀ φ ∈ S, ∀ s : Substitution α α, φ⟦s⟧ ∈ S

end FFL.Propositional

end
