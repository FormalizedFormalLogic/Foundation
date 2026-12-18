module

public import Foundation.FirstOrder.Arithmetic.Schemata

/-!
# Equivalence of the least number schemes `𝗟𝚺⁺`, `𝗟𝚷⁺` with `𝗜𝚺⁺`

## References

- [HP98, Theorem I.2.4, Lemma I.2.8, Lemma I.2.12]
-/

@[expose] public section
namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding

open scoped FFL.FirstOrder.Arithmetic

open _root_.FFL.Entailment

section models

variable {V : Type*} [ORingStructure V]

namespace LeastNumberScheme

variable {C : ArithmeticSemiformula ℕ 1 → Prop} [V↓[ℒₒᵣ] ⊧* LeastNumberScheme C]

private lemma leastNumber_eval {φ : ArithmeticSemiformula ℕ 1} (hφ : C φ) (v : ℕ → V) :
    (∃ x, φ.Eval ![x] v) → ∃ z, φ.Eval ![z] v ∧ ∀ x < z, ¬φ.Eval ![x] v := by
  have : V↓[ℒₒᵣ] ⊧ .univCl (leastNumber φ) :=
    Theory.models (T := LeastNumberScheme C) V (by simpa using mem_LeastNumberScheme_of_mem hφ);
  revert v;
  simpa [models_iff, Semiformula.eval_univCl, leastNumber, Semiformula.eval_substs,
    Matrix.constant_eq_singleton] using this;

lemma least_number {P : V → Prop}
    (hP : ∃ e : ℕ → V, ∃ φ : ArithmeticSemiformula ℕ 1, C φ ∧ ∀ x, P x ↔ φ.Eval ![x] e)
    {x} (h : P x) : ∃ y, P y ∧ ∀ z < y, ¬P z := by
  rcases hP with ⟨e, φ, Cφ, hφ⟩;
  simpa [← hφ] using leastNumber_eval (V := V) Cφ e ⟨x, (hφ x).mp h⟩;

end LeastNumberScheme

namespace LeastNumberOnHierarchy

variable (Γ : Polarity) (n : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗟⁺ Γ n]

instance : V↓[ℒₒᵣ] ⊧* LeastNumberScheme (ℬ[<, ℒₒᵣ].Hierarchy Γ n) :=
  models_of_subtheory ‹V↓[ℒₒᵣ] ⊧* 𝗟⁺ Γ n›

lemma least_number {P : V → Prop} (hP : Γᴬ_[n].DefinablePred P) {x} (h : P x) :
    ∃ y, P y ∧ ∀ z < y, ¬P z :=
  LeastNumberScheme.least_number (P := P) (C := ℬ[<, ℒₒᵣ].Hierarchy Γ n) (by
    classical
    rcases hP with ⟨φ, hp⟩;
    have : Inhabited V := Classical.inhabited_of_nonempty';
    use φ.val.enumerateFVar, (Rew.rewriteMap φ.val.idxOfFVar) ▹ φ.val;
    and_intros;
    · simp;
    · intro x;
      simp [Semiformula.eval_rewriteMap, hp.df.iff]
  ) h

lemma succ_induction {P : V → Prop} (hP : Γ.altᴬ_[n].DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory ‹V↓[ℒₒᵣ] ⊧* 𝗟⁺ Γ n›;
  have : V↓[ℒₒᵣ] ⊧* 𝗤 := models_of_subtheory this;
  by_contra! hcon;
  obtain ⟨a, ha⟩ := hcon;
  obtain ⟨y, hy, hmin⟩ := least_number Γ n (P := fun x ↦ ¬P x) (by
    apply Bounding.HierarchySymbol.Definable.not
    simpa [SigmaPiDelta.alt_coe];
  ) ha;
  push Not at hmin;
  obtain ⟨z, rfl⟩ := Arithmetic.exists_succ_of_ne_zero <|
    show y ≠ 0 by
    rintro rfl;
    contradiction;
  apply hy;
  apply succ;
  apply hmin;
  apply lt_succ_iff_le.mpr;
  apply le_rfl;

lemma models_alt : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ.alt n := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory ‹V↓[ℒₒᵣ] ⊧* 𝗟⁺ Γ n›;
  suffices V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy Γ.alt n) by
    exact Semantics.ModelsSet.union_iff.mpr ⟨‹V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻›, this⟩;
  simp only [InductionScheme];
  apply Semantics.ModelsSet.setOf_iff.mpr;
  rintro _ ⟨φ, hφ, rfl⟩;
  suffices ∀ v : ℕ → V, φ.Eval ![0] v → (∀ x, φ.Eval ![x] v → φ.Eval ![x + 1] v) →
      ∀ x, φ.Eval ![x] v by
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using this;
  intro v;
  exact succ_induction Γ n (Bounding.definablePred_of_hierarchy hφ v);

end LeastNumberOnHierarchy

instance models_LeastNumberOnHierarchy_of_IBroadSigma (Γ : Polarity) (n : ℕ)
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺n] : V↓[ℒₒᵣ] ⊧* 𝗟⁺ Γ n := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory ‹V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ n›;
  suffices V↓[ℒₒᵣ] ⊧* LeastNumberScheme (ℬ[<, ℒₒᵣ].Hierarchy Γ n) by
    exact Semantics.ModelsSet.union_iff.mpr ⟨‹V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻›, this⟩;
  simp only [LeastNumberScheme];
  apply Semantics.ModelsSet.setOf_iff.mpr;
  rintro _ ⟨φ, hφ, rfl⟩;
  suffices ∀ v : ℕ → V, (∃ x, φ.Eval ![x] v) → ∃ z, φ.Eval ![z] v ∧ ∀ x < z, ¬φ.Eval ![x] v by
    simpa [models_iff, Semiformula.eval_univCl, leastNumber, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using this;
  intro v ⟨x, hx⟩;
  exact InductionOnHierarchy.least_number Γ n
    (Bounding.definablePred_of_hierarchy hφ v) hx;

instance models_IBroadPi_of_LBroadSigma (n : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗟𝚺⁺n] : V↓[ℒₒᵣ] ⊧* 𝗜𝚷⁺ n :=
  LeastNumberOnHierarchy.models_alt 𝚺 n

instance models_IBroadSigma_of_LBroadPi (n : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗟𝚷⁺n] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ n :=
  LeastNumberOnHierarchy.models_alt 𝚷 n

end models

section theorems

theorem InductionOnHierarchy_equiv_InductionOnHierarchy (Γ Γ' : Polarity) (n : ℕ) :
    𝗜𝗡𝗗⁺ Γ n ≊ 𝗜𝗡𝗗⁺ Γ' n := by
  rcases Γ <;> rcases Γ' <;>
    exact equiv_of_models.{0, 0} (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)

theorem LeastNumberOnHierarchy_equiv_InductionOnHierarchy (Γ Γ' : Polarity) (n : ℕ) :
    𝗟⁺ Γ n ≊ 𝗜𝗡𝗗⁺ Γ' n := by
  rcases Γ <;> rcases Γ' <;>
    exact equiv_of_models.{0, 0} (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)

end theorems

end FFL.FirstOrder.Arithmetic
