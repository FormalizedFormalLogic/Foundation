module

public import Foundation.FirstOrder.Tarski.ToRel
public import Foundation.FirstOrder.Tarski.HierarchicalDefinability.Hierarchy

/-!
# The relation defined by a hierarchical semisentence
-/

@[expose] public section

namespace FFL.FirstOrder.Bounding.HierarchySymbol.Semiformula

universe u

variable {L : Language} {ℬ : FirstOrder.Bounding L} {Γ : HierarchySymbol ℬ} {k : ℕ}

abbrev toRel {V : Type u} [Tarski.Structure L V] (φ : Γ.Semisentence (k + 1)) : RelType V k :=
  FirstOrder.Semiformula.toRel φ.val

notation:max φ:max "ⱽ" => toRel φ

variable {V : Type u} [Tarski.Structure L V]

@[simp↓, grind =] lemma toRel_iff₁ (φ : Γ.Semisentence 1) (x : V) :
    φⱽ x ↔ V ⊧/![x] φ.val := Iff.rfl

@[simp↓, grind =] lemma toRel_iff₂ (φ : Γ.Semisentence 2) (x y : V) :
    φⱽ x y ↔ V ⊧/![x, y] φ.val := Iff.rfl

@[simp↓, grind =] lemma toRel_iff₃ (φ : Γ.Semisentence 3) (x y z : V) :
    φⱽ x y z ↔ V ⊧/![x, y, z] φ.val := Iff.rfl

@[simp↓, grind =] lemma toRel_iff₄ (φ : Γ.Semisentence 4) (x y z w : V) :
    φⱽ x y z w ↔ V ⊧/![x, y, z, w] φ.val := Iff.rfl

end FFL.FirstOrder.Bounding.HierarchySymbol.Semiformula
