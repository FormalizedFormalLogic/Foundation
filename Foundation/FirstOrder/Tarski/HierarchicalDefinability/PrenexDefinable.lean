module

public import Foundation.FirstOrder.Syntax.Classical.AlternatingPrenex
public import Foundation.FirstOrder.Tarski.HierarchicalDefinability.Basic

/-!
# Definability by prenex formulas over a bounding
-/

@[expose] public section

namespace FFL.FirstOrder.Bounding

open scoped Bounding

variable {L : Language} {ℬ : Bounding L} {M : Type*} [Tarski.Structure L M]
         {Γ : Polarity} {s k : ℕ}

section

variable (ℬ : Bounding L) (Γ : Polarity) (s : ℕ)

structure IsPrenexDefinedBy (P : (Fin k → M) → Prop) (φ : Semisentence L k) : Prop where
  prenexHierarchy : ℬ.PrenexHierarchy Γ s φ
  defined : FirstOrder.IsDefinedBy P φ

structure IsPrenexDefinedByWithParam (P : (Fin k → M) → Prop) (φ : Semiformula L M k) :
    Prop where
  prenexHierarchy : ℬ.PrenexHierarchy Γ s φ
  defined : FirstOrder.IsDefinedByWithParam P φ

abbrev PrenexDefinable (P : (Fin k → M) → Prop) : Prop :=
  ∃ φ, ℬ.IsPrenexDefinedByWithParam Γ s P φ

abbrev PrenexDefinablePred (P : M → Prop) : Prop :=
  ℬ.PrenexDefinable Γ s (k := 1) fun v ↦ P (v 0)

abbrev PrenexDefinableRel (P : M → M → Prop) : Prop :=
  ℬ.PrenexDefinable Γ s (k := 2) fun v ↦ P (v 0) (v 1)

abbrev PrenexDefinableRel₃ (P : M → M → M → Prop) : Prop :=
  ℬ.PrenexDefinable Γ s (k := 3) fun v ↦ P (v 0) (v 1) (v 2)

abbrev PrenexDefinableRel₄ (P : M → M → M → M → Prop) : Prop :=
  ℬ.PrenexDefinable Γ s (k := 4) fun v ↦ P (v 0) (v 1) (v 2) (v 3)

end

namespace PrenexDefinable

variable {P Q : (Fin k → M) → Prop}

lemma of_iff (h : ℬ.PrenexDefinable Γ s Q) (H : ∀ v, P v ↔ Q v) : ℬ.PrenexDefinable Γ s P := by
  rwa [show P = Q from by funext v; simp [H]];

lemma definable (h : ℬ.PrenexDefinable Γ s P) : Γ-[ℬ, s].Definable P := by
  obtain ⟨φ, hs, hφ⟩ := h;
  exact .mkPolarity φ hs.hierarchy fun v ↦ (hφ v).symm;

lemma exists_eval_iff [Nonempty M] (h : ℬ.PrenexDefinable Γ s P) :
    ∃ (e : ℕ → M) (φ : Semiformula L ℕ k),
      ℬ.PrenexHierarchy Γ s φ ∧ ∀ v, P v ↔ φ.Eval v e := by
  obtain ⟨φ, hs, hφ⟩ := h;
  obtain ⟨e, g, H⟩ := φ.exists_eval_rewriteMap_iff;
  exact ⟨e, _, hs.rew _, fun v ↦ (hφ v).symm.trans (H v).symm⟩;

lemma of_prenexHierarchy {ξ : Type*} {m : ℕ} {θ : Semiformula L ξ (m + 2)}
    (hθ : ℬ.PrenexHierarchy Γ s θ) (e : Fin m → M) (f : ξ → M) :
    ℬ.PrenexDefinableRel Γ s fun x y ↦ θ.Eval (y :> x :> e) f := by
  use Rew.bind (#1 :> #0 :> fun i ↦ &(e i)) (fun x ↦ &(f x)) ▹ θ;
  constructor;
  · exact hθ.rew _;
  · intro v;
    rw [Semiformula.eval_rew];
    congr!;
    exact Fin.funext_two (by simp) (by simp) fun i ↦ by simp;

lemma of_directedCollection [Nonempty M] {R : ℬ} (hM : DirectedCollection R M s)
    (hP : Γ-[ℬ, s].Definable P) : ℬ.PrenexDefinable Γ s P := by
  obtain ⟨φ, hφ⟩ := hP;
  obtain ⟨ψ, hψ⟩ := AlternatingPrenex.exists_eval_iff_of_hierarchy R φ.polarity_prop;
  exact ⟨ψ.val, AlternatingPrenex.val_prenexHierarchy,
    fun v ↦ (hψ M hM v id).symm.trans hφ.iff⟩;

end PrenexDefinable

end FFL.FirstOrder.Bounding
