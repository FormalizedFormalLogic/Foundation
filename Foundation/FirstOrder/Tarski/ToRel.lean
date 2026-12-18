module

public import Foundation.FirstOrder.Tarski.Basic

/-!
# The relation defined by a semisentence
-/

@[expose] public section

namespace FFL.FirstOrder

universe u

def RelType (V : Type u) : ℕ → Type u
  | 0 => V → Prop
  | k + 1 => V → RelType V k

def curryRel {V : Type u} : (k : ℕ) → ((Fin (k + 1) → V) → Prop) → RelType V k
  | 0, P => fun x ↦ P ![x]
  | k + 1, P => fun x ↦ curryRel k fun v ↦ P (x :> v)

namespace Semiformula

variable {L : Language} {k : ℕ}

/-- The relation on `V` defined by `φ`, written `φⱽ`. -/
def toRel {V : Type u} [Tarski.Structure L V] (φ : Semisentence L (k + 1)) : RelType V k :=
  curryRel k fun v ↦ V ⊧/v φ

notation:max φ:max "ⱽ" => toRel φ

variable {V : Type u} [Tarski.Structure L V]

@[simp↓, grind =] lemma toRel_iff₁ (φ : Semisentence L 1) (x : V) :
    φⱽ x ↔ V ⊧/![x] φ := Iff.rfl

@[simp↓, grind =] lemma toRel_iff₂ (φ : Semisentence L 2) (x y : V) :
    φⱽ x y ↔ V ⊧/![x, y] φ := Iff.rfl

@[simp↓, grind =] lemma toRel_iff₃ (φ : Semisentence L 3) (x y z : V) :
    φⱽ x y z ↔ V ⊧/![x, y, z] φ := Iff.rfl

@[simp↓, grind =] lemma toRel_iff₄ (φ : Semisentence L 4) (x y z w : V) :
    φⱽ x y z w ↔ V ⊧/![x, y, z, w] φ := Iff.rfl

end Semiformula

end FFL.FirstOrder
