module

public import Foundation.FirstOrder.SetTheory.Basic.Misc
public import Foundation.FirstOrder.SetTheory.Schemata

@[expose] public section
/-!
# Basic axioms of set theory

This is BST (basic set theory), which is Zermelo set theory minus replacement. TODO: Find a citation
for the name of this set theory.
-/

namespace FFL.FirstOrder.SetTheory

/-! ### Basic set theory -/

def BasicSetTheory.empty : SetTheorySentence := “∃ e, !isEmpty e”

def BasicSetTheory.extensionality : SetTheorySentence := “∀ x y, x = y ↔ ∀ z, z ∈ x ↔ z ∈ y”

def BasicSetTheory.pairing : SetTheorySentence := “∀ x y, ∃ z, ∀ w, w ∈ z ↔ w = x ∨ w = y”

def BasicSetTheory.union : SetTheorySentence := “∀ x, ∃ y, ∀ z, z ∈ y ↔ ∃ w ∈ x, z ∈ w”

def BasicSetTheory.power_set : SetTheorySentence := “∀ x, ∃ y, ∀ z, z ∈ y ↔ z ⊆ x”

def BasicSetTheory.infinity : SetTheorySentence :=
  “∃ I, (∀ e, !isEmpty e → e ∈ I) ∧ (∀ x ∈ I, ∀ x', !isSucc x' x → x' ∈ I)”

def BasicSetTheory.foundation : SetTheorySentence := “∀ x, !isNonempty x → ∃ y ∈ x, ∀ z ∈ x, z ∉ y”

/-- Basic set theory (Zermelo minus separation). -/
inductive IsBasicSetTheoryAxiom : SetTheorySentence → Prop
  /-- Axiom of equality. -/
  | equality       : ∀ φ ∈ 𝗘𝗤 ℒₛₑₜ, IsBasicSetTheoryAxiom φ
  /-- Axiom of empty set. -/
  | empty_set      : IsBasicSetTheoryAxiom BasicSetTheory.empty
  /-- Axiom of extensionality. -/
  | extensionality : IsBasicSetTheoryAxiom BasicSetTheory.extensionality
  /-- Axiom of pairing. -/
  | pairing        : IsBasicSetTheoryAxiom BasicSetTheory.pairing
  /-- Axiom of empty union. -/
  | union          : IsBasicSetTheoryAxiom BasicSetTheory.union
  /-- Axiom of power set. -/
  | power_set      : IsBasicSetTheoryAxiom BasicSetTheory.power_set
  /-- Axiom of infinity. -/
  | infinity       : IsBasicSetTheoryAxiom BasicSetTheory.infinity
  /-- Axiom of foundation. -/
  | foundation     : IsBasicSetTheoryAxiom BasicSetTheory.foundation

abbrev BasicSetTheory : SetTheory := Set.ofPred IsBasicSetTheoryAxiom

notation "𝗕𝗦𝗧" => BasicSetTheory

instance : 𝗘𝗤 _ ⪯ 𝗕𝗦𝗧 :=
  Entailment.WeakerThan.ofSubset IsBasicSetTheoryAxiom.equality

end FFL.FirstOrder.SetTheory
