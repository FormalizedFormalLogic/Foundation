module

public import Mathlib.Order.Heyting.Regular
public import Mathlib.Order.CompleteBooleanAlgebra

public section

section frame

variable {α : Type*} [Order.Frame α]

theorem compl_iSup' {ι : Type*} {a : ι → α} : (⨆ i, a i)ᶜ = ⨅ i, (a i)ᶜ := by
  simpa using iSup_himp_eq (f := a) (a := ⊥)

end frame

section HeytingAlgebra

variable {α : Type*} [HeytingAlgebra α]

@[simp, grind .]
lemma himp_himp_inf_himp_inf_le (a b c : α) : (a ⇨ b ⇨ c) ⊓ (a ⇨ b) ⊓ a ≤ c := by
  rw [inf_assoc, himp_inf_self, ← inf_assoc, inf_right_comm, himp_inf_self]
  exact (inf_le_inf_right b inf_le_left).trans himp_inf_le

@[simp, grind .]
lemma himp_inf_himp_inf_sup_le (a b c : α) : (a ⇨ c) ⊓ (b ⇨ c) ⊓ (a ⊔ b) ≤ c := by
  rw [inf_sup_left]
  apply sup_le
  · exact (inf_le_inf_right a inf_le_left).trans himp_inf_le
  · exact (inf_le_inf_right b inf_le_right).trans himp_inf_le

end HeytingAlgebra
