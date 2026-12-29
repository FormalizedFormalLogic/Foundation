module

public import Foundation.FirstOrder.Syntax.Classical.Bounding

/-!
# Collection over a bounding

The collection scheme over a bounding `ℬ`, and the axioms on the bounding relations it is
used with.
-/

@[expose] public section

namespace FFL.FirstOrder.Bounding

open FirstOrder.Semiformula (Operator)

variable {L : Language} {ξ : Type*} {ℬ : Bounding L}

/-- Collection of witnesses of `φ`: elements are bounded by `R'`, their witnesses by `R`. -/
def collectionAxiom (R' R : Operator L 2) (φ : Semiformula L ξ 2) : Formula L ξ :=
  “∀ a, (∀ x, %R' x a → ∃ y, !φ x y) → ∃ b, ∀ x, %R' x a → ∃ y, %R y b ∧ !φ x y”

def CollectionScheme (ℬ : Bounding L) (C : Semiformula L ℕ 2 → Prop) : Theory L :=
  {ψ | ∃ R' R : ℬ, ∃ φ, C φ ∧ ψ = .univCl (collectionAxiom R'.val R.val φ)}

/-- Any two elements have a common `R`-bound. -/
def directedAxiom (R : Operator L 2) : Sentence L := “∀ x y, ∃ z, %R x z ∧ %R y z”

def DirectedScheme (ℬ : Bounding L) : Theory L := {ψ | ∃ R : ℬ, ψ = directedAxiom R.val}

/-- The elements `R`-below some `R`-element of `b` have a common `R`-bound. -/
def coveringAxiom (R : Operator L 2) : Sentence L :=
  “∀ b, ∃ b', ∀ v, %R v b → ∀ y, %R y v → %R y b'”

def CoveringScheme (ℬ : Bounding L) : Theory L := {ψ | ∃ R : ℬ, ψ = coveringAxiom R.val}

section

variable {C C' : Semiformula L ℕ 2 → Prop}

lemma mem_CollectionScheme_of_mem (R' R : ℬ) {φ : Semiformula L ℕ 2} (hφ : C φ) :
    .univCl (collectionAxiom R'.val R.val φ) ∈ ℬ.CollectionScheme C := ⟨R', R, φ, hφ, rfl⟩

lemma CollectionScheme_subset (h : ∀ {φ}, C φ → C' φ) :
    ℬ.CollectionScheme C ⊆ ℬ.CollectionScheme C' := by
  rintro _ ⟨R', R, φ, hφ, rfl⟩;
  exact ⟨R', R, φ, h hφ, rfl⟩;

@[simp] lemma CollectionScheme_strict : ℬ[L].CollectionScheme C = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨R, _⟩ ↦ R.prop

end

end FFL.FirstOrder.Bounding
