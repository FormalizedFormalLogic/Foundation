module

public import Foundation.Vorspiel.Matrix

@[expose] public section

namespace Fin

variable {α : Type*} {k : ℕ}

lemma forall_le_vec_iff_forall_le_forall_vec [LE α]
    {P : (Fin (k + 1) → α) → Prop} {f : Fin (k + 1) → α} :
    (∀ v ≤ f, P v) ↔ ∀ x ≤ f 0, ∀ v ≤ (f ·.succ), P (x :> v) := by
  constructor
  · intro h x hx v hv
    exact h (x :> v) (Fin.cases hx hv)
  · intro h v hv
    simpa using h (v 0) (hv 0) (v ·.succ) (hv ·.succ)

lemma exists_le_vec_iff_exists_le_exists_vec [LE α]
    {P : (Fin (k + 1) → α) → Prop} {f : Fin (k + 1) → α} :
    (∃ v ≤ f, P v) ↔ ∃ x ≤ f 0, ∃ v ≤ (f ·.succ), P (x :> v) := by
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨w 0, hw 0, (w ·.succ), fun i ↦ hw i.succ, by simpa using h⟩
  · rintro ⟨x, hx, v, hv, h⟩
    exact ⟨x :> v, Fin.cases hx hv, h⟩

end Fin

end
