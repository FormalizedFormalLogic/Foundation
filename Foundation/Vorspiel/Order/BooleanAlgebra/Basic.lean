module

public import Mathlib.Order.Atoms
public import Mathlib.Order.Atoms.Finite
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Auxiliary identities and atom theory for Boolean algebras

Elementary Boolean algebra identities and facts about atoms in finite Boolean algebras.
-/

@[expose] public section

namespace BooleanAlgebra

variable {γ : Type*} [BooleanAlgebra γ]

section
variable {y₁ z₁ y₂ z₂ a : γ}

lemma inf_le_iff_sdiff_disjoint : y₁ ⊓ a ≤ y₂ ⊓ a ↔ (y₁ \ y₂) ⊓ a = ⊥ := by
  rw [← sdiff_eq_bot_iff,
    show (y₁ ⊓ a) \ (y₂ ⊓ a) = y₁ \ y₂ ⊓ a by
      rw [sdiff_eq, sdiff_eq, compl_inf, inf_sup_left]; simp [inf_left_comm, inf_comm]]

/-- `(y ⊓ a) ⊔ (z ⊓ aᶜ)` is the normal form of an element of `closure (insert a A)`. -/
lemma insertRep_le_insertRep_iff :
    (y₁ ⊓ a) ⊔ (z₁ ⊓ aᶜ) ≤ (y₂ ⊓ a) ⊔ (z₂ ⊓ aᶜ) ↔
      (y₁ \ y₂) ⊓ a = ⊥ ∧ (z₁ \ z₂) ⊓ aᶜ = ⊥ := by
  have h₁ : y₁ ⊓ a ≤ y₂ ⊓ a ⊔ z₂ ⊓ aᶜ ↔ y₁ ⊓ a ≤ y₂ ⊓ a :=
    ⟨fun h => by simpa [inf_sup_right, inf_assoc] using inf_le_inf_right a h,
      fun h => h.trans le_sup_left⟩
  have h₂ : z₁ ⊓ aᶜ ≤ y₂ ⊓ a ⊔ z₂ ⊓ aᶜ ↔ z₁ ⊓ aᶜ ≤ z₂ ⊓ aᶜ :=
    ⟨fun h => by simpa [inf_sup_right, inf_assoc] using inf_le_inf_right aᶜ h,
      fun h => h.trans le_sup_right⟩
  rw [sup_le_iff, h₁, h₂, inf_le_iff_sdiff_disjoint, inf_le_iff_sdiff_disjoint]

end

lemma compl_insertRep (y z a : γ) : ((y ⊓ a) ⊔ (z ⊓ aᶜ))ᶜ = (yᶜ ⊓ a) ⊔ (zᶜ ⊓ aᶜ) := by
  have h : y ⊓ z ≤ y ⊓ a ⊔ z ⊓ aᶜ := calc
    y ⊓ z = y ⊓ z ⊓ a ⊔ y ⊓ z ⊓ aᶜ := sup_inf_inf_compl.symm
    _     ≤ y ⊓ a ⊔ z ⊓ aᶜ :=
      sup_le_sup (inf_le_inf_right a inf_le_left) (inf_le_inf_right aᶜ inf_le_right)
  rw [compl_eq_comm, compl_sup, compl_inf, compl_inf, compl_compl, compl_compl, inf_sup_left,
    inf_sup_right, inf_sup_right, inf_compl_self, sup_bot_eq, compl_compl, inf_comm aᶜ z]
  exact le_antisymm (sup_le (sup_le h le_sup_right) le_sup_left)
    (sup_le le_sup_right (le_sup_of_le_left le_sup_right))

open Classical in
noncomputable def atomsBelow [Fintype γ] (w : γ) : Finset γ :=
  {p | IsAtom p ∧ p ≤ w}

lemma sup_atomsBelow_eq [Fintype γ] (w : γ) :
    (atomsBelow w).sup id = w := by
  have hmem : ∀ p, p ∈ atomsBelow w ↔ IsAtom p ∧ p ≤ w := fun p => by simp [atomsBelow]
  apply le_antisymm (Finset.sup_le fun p hp => (hmem p).mp hp |>.2)
  by_contra hlt
  have hd : w \ (atomsBelow w).sup id ≠ ⊥ := fun h => hlt (sdiff_eq_bot_iff.mp h)
  obtain hd0 | ⟨p, hp, hple⟩ := (isAtomic_iff γ).mp Finite.to_isAtomic
    (w \ (atomsBelow w).sup id)
  · exact hd hd0
  · have hpw : p ≤ w := hple.trans sdiff_le
    have hple' : p ≤ (atomsBelow w).sup id := Finset.le_sup (f := id) ((hmem p).mpr ⟨hp, hpw⟩)
    have hdc : p ≤ ((atomsBelow w).sup id)ᶜ := hple.trans (by rw [sdiff_eq]; exact inf_le_right)
    exact hp.1 (le_bot_iff.mp ((le_inf hple' hdc).trans_eq inf_compl_eq_bot))

end BooleanAlgebra

namespace BooleanSubalgebra

variable {α : Type*} [BooleanAlgebra α] {A : BooleanSubalgebra α}

lemma val_finsetSup (s : Finset A) : ((s.sup id : A) : α) = s.sup (fun p => (p : α)) :=
  map_finset_sup A.subtype s id

end BooleanSubalgebra
