module

public import Foundation.Propositional.Boolean.NNFormula
public import Foundation.Propositional.LK.Basic

/-!
# Soundness and completeness of propositional one-sided $\mathbf{LK}$

This file proves soundness and completeness of the propositional one-sided sequent calculus
`FFL.Propositional.LK.Derivation` (`⊢ᴸᴷ⁰`) and its principal entailment `𝐋𝐊⁰` with respect
to Boolean Tarski valuations `FFL.Propositional.Tarski.Valuation`.

## References

- [Tak87, Chapter 1]
- [Bus98, Section 1.2]
-/

@[expose] public section

namespace FFL.Propositional

open Tarski (Valuation)

variable {α : Type*}

namespace LK.Derivation

/-- Soundness of propositional one-sided `LK`: every derivable sequent has a formula satisfied
by every Boolean valuation.

- [Tak87, Chapter 1] -/
theorem sound (v : Valuation α) {Γ : LK.Sequent α} :
    ⊢ᴸᴷ⁰ Γ → ∃ φ ∈ Γ, v ⊧ φ
  | identity a => by
    by_cases h : v a
    · exact ⟨.atom a, by simp, h⟩
    · exact ⟨.natom a, by simp, h⟩
  | verum => ⟨⊤, by simp⟩
  | or (Γ := Γ) (φ := φ) (ψ := ψ) d => by
    obtain ⟨χ, hχ, hv⟩ := sound v d
    rcases Multiset.mem_add.mp hχ with hχ | hχ
    · exact ⟨χ, by simp [hχ], hv⟩
    · rcases Multiset.mem_add.mp hχ with hχ | hχ
      · simp_all
      · simp_all
  | and (Γ := Γ) (φ := φ) (ψ := ψ) dp dq => by
    have h₁ : (∃ χ ∈ Γ, v ⊧ χ) ∨ v ⊧ φ := by simpa using sound v dp
    rcases h₁ with ⟨χ, hχ, hv⟩ | hp
    · exact ⟨χ, by simp [hχ], hv⟩
    · have h₂ : (∃ χ ∈ Γ, v ⊧ χ) ∨ v ⊧ ψ := by simpa using sound v dq
      simp_all
  | contraction d => by simpa using sound v d
  | weakening d => by
    obtain ⟨φ, hφ, hv⟩ := sound v d
    exact ⟨φ, Multiset.mem_add.mpr (.inl hφ), hv⟩
  | cut (Γ := Γ) (Δ := Δ) (φ := φ) dp dn => by
    have h₁ : (∃ χ ∈ Γ, v ⊧ χ) ∨ v ⊧ φ := by simpa using sound v dp
    have h₂ : (∃ χ ∈ Δ, v ⊧ χ) ∨ ¬v ⊧ φ := by simpa using sound v dn
    grind

/-- The empty sequent is not derivable in `LK`. -/
@[simp] lemma nil_empty : IsEmpty (⊢ᴸᴷ⁰ (0 : LK.Sequent α)) :=
  ⟨fun d ↦ by simpa using sound (fun _ ↦ False) d⟩

section Completeness

private def formulaWeight : NNFormula α → ℕ
  | .atom _  => 0
  | .natom _ => 0
  | ⊤       => 1
  | ⊥       => 1
  | φ ⋏ ψ   => formulaWeight φ + formulaWeight ψ + 1
  | φ ⋎ ψ   => formulaWeight φ + formulaWeight ψ + 1

private def sequentWeight (Γ : LK.Sequent α) : ℕ :=
  (Γ.map formulaWeight).sum

private lemma sequentWeight_add (Γ Δ : LK.Sequent α) :
    sequentWeight (Γ + Δ) = sequentWeight Γ + sequentWeight Δ := by
  simp [sequentWeight]

private lemma sequentWeight_atom (φ : NNFormula α) :
    sequentWeight ⦃φ⦄ = formulaWeight φ := by
  simp [sequentWeight, Multiset.atom_eq_singleton]

private lemma erase_add_atom [DecidableEq (NNFormula α)] {Γ : LK.Sequent α} {φ : NNFormula α}
    (h : φ ∈ Γ) : Γ.erase φ + ⦃φ⦄ = Γ := by
  simpa [Multiset.add_atom_eq_cons] using Multiset.cons_erase h

private lemma valid_of_add_bot {Γ : LK.Sequent α}
    (h : ∀ v : Valuation α, ∃ φ ∈ Γ + ⦃⊥⦄, v ⊧ φ) (v : Valuation α) :
    ∃ φ ∈ Γ, v ⊧ φ := by
  obtain ⟨φ, hφ, hv⟩ := h v
  rcases Multiset.mem_add.mp hφ with hφ | hφ
  · exact ⟨φ, hφ, hv⟩
  · simp_all

private lemma valid_of_add_or {Γ : LK.Sequent α} {φ ψ : NNFormula α}
    (h : ∀ v : Valuation α, ∃ χ ∈ Γ + ⦃φ ⋎ ψ⦄, v ⊧ χ) (v : Valuation α) :
    ∃ χ ∈ Γ + ⦃φ, ψ⦄, v ⊧ χ := by
  obtain ⟨χ, hχ, hv⟩ := h v
  rcases Multiset.mem_add.mp hχ with hχ | hχ
  · exact ⟨χ, by simp [hχ], hv⟩
  · have h₁ : χ = φ ⋎ ψ := by simpa using hχ
    subst h₁
    rcases Semantics.Or.models_or.mp hv with hv | hv
    · exact ⟨φ, by simp, hv⟩
    · exact ⟨ψ, by simp, hv⟩

private lemma valid_of_add_and_left {Γ : LK.Sequent α} {φ ψ : NNFormula α}
    (h : ∀ v : Valuation α, ∃ χ ∈ Γ + ⦃φ ⋏ ψ⦄, v ⊧ χ) (v : Valuation α) :
    ∃ χ ∈ Γ + ⦃φ⦄, v ⊧ χ := by
  obtain ⟨χ, hχ, hv⟩ := h v
  rcases Multiset.mem_add.mp hχ with hχ | hχ
  · exact ⟨χ, by simp [hχ], hv⟩
  · have h₁ : χ = φ ⋏ ψ := by simpa using hχ
    subst h₁
    exact ⟨φ, by simp, (Semantics.And.models_and.mp hv).1⟩

private lemma valid_of_add_and_right {Γ : LK.Sequent α} {φ ψ : NNFormula α}
    (h : ∀ v : Valuation α, ∃ χ ∈ Γ + ⦃φ ⋏ ψ⦄, v ⊧ χ) (v : Valuation α) :
    ∃ χ ∈ Γ + ⦃ψ⦄, v ⊧ χ := by
  obtain ⟨χ, hχ, hv⟩ := h v
  rcases Multiset.mem_add.mp hχ with hχ | hχ
  · exact ⟨χ, by simp [hχ], hv⟩
  · have h₁ : χ = φ ⋏ ψ := by simpa using hχ
    subst h₁
    exact ⟨ψ, by simp, (Semantics.And.models_and.mp hv).2⟩

private lemma exists_complementary_atoms {Γ : LK.Sequent α}
    (hw : ∀ φ ∈ Γ, formulaWeight φ = 0)
    (hval : ∀ v : Valuation α, ∃ φ ∈ Γ, v ⊧ φ) :
    ∃ a : α, NNFormula.atom a ∈ Γ ∧ NNFormula.natom a ∈ Γ := by
  by_contra hno
  push Not at hno
  obtain ⟨φ, hφ, hv⟩ := hval (fun a ↦ NNFormula.natom a ∈ Γ)
  have h₁ := hw φ hφ
  cases φ using NNFormula.cases' with
  | hatom a => exact hno a hφ hv
  | hnatom a => exact hv hφ
  | hverum | hfalsum | hand _ _ | hor _ _ => simp [formulaWeight] at h₁

private lemma complete_aux :
    ∀ n (Γ : LK.Sequent α), sequentWeight Γ = n →
      (∀ v : Valuation α, ∃ φ ∈ Γ, v ⊧ φ) → Nonempty (⊢ᴸᴷ⁰ Γ) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ hΓ hval
    by_cases hpos : ∃ φ ∈ Γ, 0 < formulaWeight φ
    · obtain ⟨φ, hφ, hw⟩ := hpos
      have he : Γ.erase φ + ⦃φ⦄ = Γ := erase_add_atom hφ
      have hsum : sequentWeight (Γ.erase φ) + formulaWeight φ = n := by
        rw [← sequentWeight_atom, ← sequentWeight_add, he, hΓ]
      have hval' : ∀ v : Valuation α, ∃ χ ∈ Γ.erase φ + ⦃φ⦄, v ⊧ χ := fun v ↦ by
        simpa [he] using hval v
      cases φ using NNFormula.cases' with
      | hverum => exact ⟨OneSidedLK.top default hφ⟩
      | hfalsum =>
        have hlt : sequentWeight (Γ.erase ⊥) < n := by simp [formulaWeight] at hsum; omega
        obtain ⟨d⟩ := ih _ hlt _ rfl (valid_of_add_bot hval')
        exact ⟨d.weakening.cast he⟩
      | hatom _ | hnatom _ => simp [formulaWeight] at hw
      | hor ψ χ =>
        have hlt : sequentWeight (Γ.erase (ψ ⋎ χ) + ⦃ψ, χ⦄) < n := by
          simp only [sequentWeight_add, sequentWeight_atom]
          simp only [formulaWeight] at hsum
          omega
        obtain ⟨d⟩ := ih _ hlt _ rfl (valid_of_add_or hval')
        exact ⟨d.or.cast he⟩
      | hand ψ χ =>
        have hlt₁ : sequentWeight (Γ.erase (ψ ⋏ χ) + ⦃ψ⦄) < n := by
          simp only [sequentWeight_add, sequentWeight_atom]
          simp only [formulaWeight] at hsum
          omega
        have hlt₂ : sequentWeight (Γ.erase (ψ ⋏ χ) + ⦃χ⦄) < n := by
          simp only [sequentWeight_add, sequentWeight_atom]
          simp only [formulaWeight] at hsum
          omega
        obtain ⟨d₁⟩ := ih _ hlt₁ _ rfl (valid_of_add_and_left hval')
        obtain ⟨d₂⟩ := ih _ hlt₂ _ rfl (valid_of_add_and_right hval')
        exact ⟨(d₁.and d₂).cast he⟩
    · have hall : ∀ φ ∈ Γ, formulaWeight φ = 0 := fun φ hφ ↦
        by_contra fun hne ↦ hpos ⟨φ, hφ, Nat.pos_of_ne_zero hne⟩
      obtain ⟨a, ha, hna⟩ := exists_complementary_atoms hall hval
      exact ⟨OneSidedLK.close (.atom a) default ha hna⟩

/-- Semantic completeness of propositional one-sided `LK`: every sequent valid under all Boolean
valuations has a (cut-free) derivation.

- [Tak87, Chapter 1]
- [Bus98, Section 1.2] -/
theorem complete {Γ : LK.Sequent α} (h : ∀ v : Valuation α, ∃ φ ∈ Γ, v ⊧ φ) :
    Nonempty (⊢ᴸᴷ⁰ Γ) :=
  complete_aux (sequentWeight Γ) Γ rfl h

/-- Soundness and completeness of propositional one-sided `LK` for arbitrary sequents.

- [Tak87, Chapter 1] -/
theorem complete_iff {Γ : LK.Sequent α} :
    Nonempty (⊢ᴸᴷ⁰ Γ) ↔ ∀ v : Valuation α, ∃ φ ∈ Γ, v ⊧ φ :=
  ⟨fun ⟨d⟩ v ↦ d.sound v, complete⟩

end Completeness

end LK.Derivation

namespace LK.Proof

/-- Soundness of `𝐋𝐊⁰` with respect to Boolean valuations.

- [Tak87, Chapter 1] -/
theorem sound {φ : NNFormula α}
    (h : (𝐋𝐊⁰ : LK.Proof.Symbol α) ⊢ φ) (v : Valuation α) : v ⊧ φ := by
  obtain ⟨d⟩ := h
  simpa using LK.Derivation.sound v d

/-- Completeness of `𝐋𝐊⁰` with respect to Boolean valuations.

- [Tak87, Chapter 1] -/
theorem complete {φ : NNFormula α} (h : ∀ v : Valuation α, v ⊧ φ) :
    (𝐋𝐊⁰ : LK.Proof.Symbol α) ⊢ φ :=
  LK.Derivation.complete fun v ↦ ⟨φ, by simp, h v⟩

instance (v : Valuation α) : Sound (𝐋𝐊⁰ : LK.Proof.Symbol α) v :=
  ⟨fun h ↦ sound h v⟩

instance : Sound (𝐋𝐊⁰ : LK.Proof.Symbol α) (Set.univ : Set (Valuation α)) :=
  ⟨fun h v _ ↦ sound h v⟩

instance : Complete (𝐋𝐊⁰ : LK.Proof.Symbol α) (Set.univ : Set (Valuation α)) :=
  ⟨fun h ↦ complete fun v ↦ h (Set.mem_univ v)⟩

end LK.Proof

/-- A propositional negation-normal-form formula is provable in `𝐋𝐊⁰` if and only if it is
valid under every Boolean valuation.

- [Tak87, Chapter 1] -/
theorem NNFormula.isTautology_iff {φ : NNFormula α} :
    φ.IsTautology ↔ Semantics.Valid (Valuation α) φ :=
  ⟨LK.Proof.sound, LK.Proof.complete⟩

end FFL.Propositional
