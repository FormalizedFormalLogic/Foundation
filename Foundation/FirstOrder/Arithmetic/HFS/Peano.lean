module

public import Foundation.FirstOrder.Arithmetic.HFS.Basic

/-!
# Definable finite sets in Peano arithmetic

The hierarchy coverage lemma is a routine syntactic bridge for arbitrary definable predicates.

## References

- [KW07, Sections 3 and 7]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Peano

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Bounding

section hierarchy

variable {L : Language} {ξ : Type*} {k : ℕ}

private lemma exists_sigma_level (ℬ : Bounding L) (φ : Semiformula L ξ k) :
    ∃ n, ℬ.Hierarchy 𝚺 (n + 1) φ := by
  induction φ with
  | verum => exact ⟨0, .verum _ _ _⟩
  | falsum => exact ⟨0, .falsum _ _ _⟩
  | rel r v => exact ⟨0, .rel _ _ r v⟩
  | nrel r v => exact ⟨0, .nrel _ _ r v⟩
  | and φ ψ ihφ ihψ =>
    obtain ⟨n, hn⟩ := ihφ
    obtain ⟨m, hm⟩ := ihψ
    exact ⟨max n m, .and (hn.mono (by omega)) (hm.mono (by omega))⟩
  | or φ ψ ihφ ihψ =>
    obtain ⟨n, hn⟩ := ihφ
    obtain ⟨m, hm⟩ := ihψ
    exact ⟨max n m, .or (hn.mono (by omega)) (hm.mono (by omega))⟩
  | all φ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 2, hn.pi.accum 𝚺⟩
  | exs φ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, hn.exs⟩

end hierarchy

variable {M : Type*} [ORingStructure M]

section definability

variable {k : ℕ} {P : (Fin k → M) → Prop}

private lemma definable_sigma (hP : Language.Definable ℒₒᵣ P) :
    ∃ n, 𝚺ᴬ_[n + 1].Definable P := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨n, hn⟩ := exists_sigma_level ℬ[<, ℒₒᵣ] φ
  exact ⟨n, .mkPolarity φ hn fun v ↦ (hφ v).symm⟩

end definability

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : M → Prop}

/-- A bounded definable class is represented by a finite set. -/
theorem finite_comprehension (hP : ℒₒᵣ-predicate P)
    (fin : ∃ m, ∀ i, P i → i < m) : ∃! s : M, ∀ i, i ∈ s ↔ P i := by
  obtain ⟨n, hn⟩ := definable_sigma hP
  have : Fact (1 ≤ n + 1) := ⟨by omega⟩
  obtain ⟨m, hm⟩ := fin
  obtain ⟨s, hs, Hs⟩ := finset_comprehension hn m
  have H : ∀ i, i ∈ s ↔ P i := fun i ↦
    ⟨fun h ↦ (Hs i (exp_monotone.mp (lt_of_le_of_lt (exp_le_of_mem h) hs))).mp h,
      fun h ↦ (Hs i (hm i h)).mpr h⟩
  exact ⟨s, H, fun s' H' ↦ mem_ext fun i ↦ by simp [H, H']⟩

/-- Induction by adjoining one new element, for arbitrary definable predicates. -/
@[elab_as_elim]
theorem insert_induction (hP : ℒₒᵣ-predicate P)
    (hempty : P ∅) (hinsert : ∀ a s, a ∉ s → P s → P (insert a s)) : ∀ s, P s := by
  obtain ⟨n, hn⟩ := definable_sigma hP
  apply InductionOnHierarchy.order_induction_sigma 𝚺 (n + 1) hn
  intro s ih
  rcases eq_empty_or_nonempty s with (rfl | ⟨a, ha⟩)
  · exact hempty
  · simpa [insert_remove ha] using
      hinsert a (bitRemove a s) (by simp) (ih _ (bitRemove_lt_of_mem ha))

variable {R : M → M → Prop}

/-- The image of a finite set under a definable total functional relation exists. -/
theorem replacement (hR : ℒₒᵣ-relation R)
    (h : ∀ x, ∃! y, R x y) (s : M) : ∃! t : M, ∀ y, y ∈ t ↔ ∃ x ∈ s, R x y := by
  have hm : ℒₒᵣ-relation (fun x y : M ↦ x ∈ y) :=
    FirstOrder.Defined.to_definable ⟨bit_defined.df⟩
  have hp : ℒₒᵣ-predicate (fun s : M ↦ ∃ t : M, ∀ y, y ∈ t ↔ ∃ x ∈ s, R x y) :=
    Language.Definable.exs <| .all <| .biconditional (hm.retraction ![0, 1])
      (.exs <| .and (hm.retraction ![0, 3]) (hR.retraction ![0, 1]))
  have H : ∀ s : M, ∃ t : M, ∀ y, y ∈ t ↔ ∃ x ∈ s, R x y := by
    apply insert_induction (P := fun s : M ↦ ∃ t : M, ∀ y, y ∈ t ↔ ∃ x ∈ s, R x y) hp
    · exact ⟨∅, by simp⟩
    · intro a u _ ih
      obtain ⟨t, ht⟩ := ih
      obtain ⟨b, hb, hu⟩ := h a
      have hab : ∀ y, R a y ↔ y = b := fun y ↦ ⟨hu y, fun e ↦ e ▸ hb⟩
      exact ⟨insert b t, by simp [ht, hab, or_and_right, exists_or]⟩
  obtain ⟨t, ht⟩ := H s
  exact ⟨t, ht, fun t' ht' ↦ mem_ext fun y ↦ by simp [ht, ht']⟩

end FFL.FirstOrder.Arithmetic.Peano
