module

public import Foundation.FirstOrder.LK.Interpolation.Vocabulary

/-!
# Derivability and abstraction of free variables in `𝐋𝐊¹`
-/

@[expose] public section

namespace FFL.FirstOrder

variable {L : Language} {n : ℕ}

/-- A sequent is derivable in `𝐋𝐊¹`. -/
abbrev LK.Derivable (Γ : LK.Sequent L) : Prop := Nonempty (⊢ᴸᴷ¹ Γ)

namespace Semiformula

lemma shift_rewriteMap_pred {φ : Semiproposition L n} (h : ¬φ.FVar? 0) :
    shift (Rew.rewriteMap Nat.pred ▹ φ) = φ := by
  rw [shift, ← TransitiveRewriting.comp_app];
  refine rew_eq_self_of (by simp [Rew.comp_app]) fun y hy ↦ ?_;
  have : y ≠ 0 := fun e ↦ h (e ▸ hy);
  simp [Rew.comp_app];
  omega

/-- Replaces the free variable `&x` by the bound variable `#0`. -/
def abstract (x : ℕ) (φ : Proposition L) : Semiproposition L 1 :=
  Rew.bind ![] (fun y ↦ if y = x then #0 else &y) ▹ φ

variable {x y : ℕ} {φ : Proposition L}

@[simp] lemma abstract_subst : (φ.abstract x)/[&x] = φ := by
  simp only [abstract, ← TransitiveRewriting.comp_app];
  refine rew_eq_self_of (fun i ↦ i.elim0) fun y _ ↦ ?_;
  by_cases e : y = x <;> simp [Rew.comp_app, e]

@[simp] lemma not_fvar?_abstract : ¬(φ.abstract x).FVar? x := by
  intro h;
  rcases fvar?_rew h with ⟨i, -⟩ | ⟨z, -, hz⟩
  · exact i.elim0
  · by_cases e : z = x <;> simp_all

lemma fvar?_of_fvar?_abstract (h : (φ.abstract x).FVar? y) : φ.FVar? y := by
  rcases fvar?_rew h with ⟨i, -⟩ | ⟨z, hφ, hz⟩
  · exact i.elim0
  · by_cases e : z = x <;> simp_all

@[simp] lemma abstract_neg : (∼φ).abstract x = ∼φ.abstract x := by
  simp [abstract]

@[simp] lemma functionSymbols_abstract [L.DecidableEq] :
    (φ.abstract x).functionSymbols = φ.functionSymbols :=
  functionSymbols_rew_eq_of (fun i ↦ i.elim0) (fun y ↦ by by_cases e : y = x <;> simp [e]) φ

@[simp] lemma posRels_abstract : (φ.abstract x).posRels = φ.posRels := posRels_rew _ _

@[simp] lemma negRels_abstract : (φ.abstract x).negRels = φ.negRels := negRels_rew _ _

end Semiformula

def LK.Derivation.unshift {Γ : LK.Sequent L} (d : ⊢ᴸᴷ¹ Γ⁺) : ⊢ᴸᴷ¹ Γ :=
  LK.Derivation.cast (d.map Nat.pred)
    (by simp [Rewriting.shifts, Multiset.map_map, Rewriting.rewriteMap_pred_shift])

namespace LK.Derivable

variable {Γ Δ : LK.Sequent L} {φ ψ C : Proposition L}

lemma of_subset [L.DecidableEq] (d : LK.Derivable Δ) (h : Δ ⊆ Γ) : LK.Derivable Γ :=
  d.map (LK.Derivation.contra · default h)

lemma verum [L.DecidableEq] (h : ⊤ ∈ Γ) : LK.Derivable Γ :=
  of_subset ⟨.verum⟩ (by simpa using h)

lemma identity [L.DecidableEq] {k} (r : L.Rel k) (v : Fin k → SyntacticTerm L)
    (h₁ : .rel r v ∈ Γ) (h₂ : .nrel r v ∈ Γ) : LK.Derivable Γ :=
  of_subset ⟨.identity r v⟩ fun ψ hψ ↦ by
    rcases Multiset.mem_add.mp hψ with h | h <;> simp_all

lemma or : LK.Derivable (Γ + ⦃φ, ψ⦄) → LK.Derivable (Γ + ⦃φ ⋎ ψ⦄) := fun ⟨d⟩ ↦ ⟨d.or⟩

lemma and : LK.Derivable (Γ + ⦃φ⦄) → LK.Derivable (Γ + ⦃ψ⦄) → LK.Derivable (Γ + ⦃φ ⋏ ψ⦄) :=
  fun ⟨d₁⟩ ⟨d₂⟩ ↦ ⟨d₁.and d₂⟩

lemma all {φ : Semiproposition L 1} :
    LK.Derivable (Γ⁺ + ⦃φ.free⦄) → LK.Derivable (Γ + ⦃∀¹ φ⦄) := fun ⟨d⟩ ↦ ⟨d.all⟩

lemma exs {φ : Semiproposition L 1} (t : SyntacticTerm L) :
    LK.Derivable (Γ + ⦃φ/[t]⦄) → LK.Derivable (Γ + ⦃∃¹ φ⦄) := fun ⟨d⟩ ↦ ⟨d.exs⟩

lemma unshift : LK.Derivable Γ⁺ → LK.Derivable Γ := fun ⟨d⟩ ↦ ⟨d.unshift⟩

lemma all_abstract {x : ℕ} (hx : x ∉ Γ.fv) :
    LK.Derivable (Γ + ⦃C⦄) → LK.Derivable (Γ + ⦃∀¹ C.abstract x⦄) := fun ⟨d⟩ ↦
  ⟨LK.Derivation.generalizeByNewVar (m := x) (by simp)
    (fun ψ hψ h ↦ hx (LK.Sequent.mem_fv.mpr ⟨ψ, hψ, h⟩)) (d.cast (by simp))⟩

lemma exs_abstract (x : ℕ) :
    LK.Derivable (Γ + ⦃∼C⦄) → LK.Derivable (Γ + ⦃∼(∀¹ C.abstract x)⦄) := fun ⟨d⟩ ↦
  ⟨(LK.Derivation.exs (Γ := Γ) (φ := ∼C.abstract x) (t := &x) (d.cast (by simp))).cast
    (by simp)⟩

end LK.Derivable

end FFL.FirstOrder

end
