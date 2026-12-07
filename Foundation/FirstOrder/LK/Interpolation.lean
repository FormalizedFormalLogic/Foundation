module

public import Foundation.FirstOrder.LK.CutFree
public import Foundation.FirstOrder.LK.Hauptsatz

/-! # Craig–Lyndon interpolation theorem for `𝐋𝐊¹` -/

@[expose] public section

namespace FFL.FirstOrder

variable {L : Language}

/-! ### Positive and negative relation symbols -/

namespace Semiformula

variable {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ : ℕ}

def posRels {n : ℕ} : Semiformula L ξ n → Set (Σ k, L.Rel k)
  |  rel r _ => {⟨_, r⟩}
  | nrel _ _ => ∅
  |        ⊤ => ∅
  |        ⊥ => ∅
  |    φ ⋏ ψ => φ.posRels ∪ ψ.posRels
  |    φ ⋎ ψ => φ.posRels ∪ ψ.posRels
  |     ∀¹ φ => φ.posRels
  |     ∃¹ φ => φ.posRels

def negRels {n : ℕ} : Semiformula L ξ n → Set (Σ k, L.Rel k)
  |  rel _ _ => ∅
  | nrel r _ => {⟨_, r⟩}
  |        ⊤ => ∅
  |        ⊥ => ∅
  |    φ ⋏ ψ => φ.negRels ∪ ψ.negRels
  |    φ ⋎ ψ => φ.negRels ∪ ψ.negRels
  |     ∀¹ φ => φ.negRels
  |     ∃¹ φ => φ.negRels

section rels

variable {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) (φ ψ : Semiformula L ξ n)

@[simp, grind =] lemma posRels_rel : (rel r v).posRels = {⟨k, r⟩} := rfl

@[simp, grind =] lemma posRels_nrel : (nrel r v).posRels = ∅ := rfl

@[simp, grind =] lemma posRels_verum : (⊤ : Semiformula L ξ n).posRels = ∅ := rfl

@[simp, grind =] lemma posRels_falsum : (⊥ : Semiformula L ξ n).posRels = ∅ := rfl

@[simp, grind =] lemma posRels_and : (φ ⋏ ψ).posRels = φ.posRels ∪ ψ.posRels := rfl

@[simp, grind =] lemma posRels_or : (φ ⋎ ψ).posRels = φ.posRels ∪ ψ.posRels := rfl

@[simp, grind =] lemma posRels_all (φ : Semiformula L ξ (n + 1)) : (∀¹ φ).posRels = φ.posRels := rfl

@[simp, grind =] lemma posRels_exs (φ : Semiformula L ξ (n + 1)) : (∃¹ φ).posRels = φ.posRels := rfl

@[simp, grind =] lemma negRels_rel : (rel r v).negRels = ∅ := rfl

@[simp, grind =] lemma negRels_nrel : (nrel r v).negRels = {⟨k, r⟩} := rfl

@[simp, grind =] lemma negRels_verum : (⊤ : Semiformula L ξ n).negRels = ∅ := rfl

@[simp, grind =] lemma negRels_falsum : (⊥ : Semiformula L ξ n).negRels = ∅ := rfl

@[simp, grind =] lemma negRels_and : (φ ⋏ ψ).negRels = φ.negRels ∪ ψ.negRels := rfl

@[simp, grind =] lemma negRels_or : (φ ⋎ ψ).negRels = φ.negRels ∪ ψ.negRels := rfl

@[simp, grind =] lemma negRels_all (φ : Semiformula L ξ (n + 1)) : (∀¹ φ).negRels = φ.negRels := rfl

@[simp, grind =] lemma negRels_exs (φ : Semiformula L ξ (n + 1)) : (∃¹ φ).negRels = φ.negRels := rfl

@[simp, grind =] lemma posRels_neg : (∼φ).posRels = φ.negRels := by
  induction φ using rec' <;> simp [*]

@[simp, grind =] lemma negRels_neg : (∼φ).negRels = φ.posRels := by
  induction φ using rec' <;> simp [*]

@[simp, grind =] lemma posRels_rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformula L ξ₁ n₁) :
    (ω ▹ φ).posRels = φ.posRels := by
  induction φ using rec' generalizing n₂ <;> simp [*]

@[simp, grind =] lemma negRels_rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformula L ξ₁ n₁) :
    (ω ▹ φ).negRels = φ.negRels := by
  induction φ using rec' generalizing n₂ <;> simp [*]

end rels

section

variable [L.DecidableEq] [DecidableEq ξ] {t u : Semiterm L ξ n} (φ : Semiformula L ξ n)

@[simp, grind =] lemma posRels_replaceTerm : (φ.replaceTerm t u).posRels = φ.posRels := by
  induction φ using rec' <;> simp [*]

@[simp, grind =] lemma negRels_replaceTerm : (φ.replaceTerm t u).negRels = φ.negRels := by
  induction φ using rec' <;> simp [*]

end

section

variable {x : ℕ} {φ : Proposition L}

@[simp, grind =] lemma posRels_abstract : (φ.abstract x).posRels = φ.posRels := posRels_rew _ _

@[simp, grind =] lemma negRels_abstract : (φ.abstract x).negRels = φ.negRels := negRels_rew _ _

end

section

variable [L.DecidableEq] {χ : Proposition L} {t : SyntacticTerm L}

@[simp, grind =] lemma posRels_abstractTerm : (χ.abstractTerm t).posRels = χ.posRels := by
  simp [abstractTerm]

@[simp, grind =] lemma negRels_abstractTerm : (χ.abstractTerm t).negRels = χ.negRels := by
  simp [abstractTerm]

end

end Semiformula

namespace LK

attribute [local grind =] Finset.coe_union Finset.mem_coe Finset.subset_iff
  Multiset.mem_atom_iff Multiset.subset_iff Multiset.mem_map

namespace Sequent

variable {Γ Δ : LK.Sequent L} {φ : Proposition L} {r : Σ k, L.Rel k}

def posRels (Γ : LK.Sequent L) : Set (Σ k, L.Rel k) := {r | ∃ φ ∈ Γ, r ∈ φ.posRels}

def negRels (Γ : LK.Sequent L) : Set (Σ k, L.Rel k) := {r | ∃ φ ∈ Γ, r ∈ φ.negRels}

section rels

@[simp, grind =] lemma mem_posRels : r ∈ Γ.posRels ↔ ∃ φ ∈ Γ, r ∈ φ.posRels := Iff.rfl

@[simp, grind =] lemma mem_negRels : r ∈ Γ.negRels ↔ ∃ φ ∈ Γ, r ∈ φ.negRels := Iff.rfl

@[simp, grind =] lemma posRels_zero : (0 : LK.Sequent L).posRels = ∅ := by
  ext; simp

@[simp, grind =] lemma negRels_zero : (0 : LK.Sequent L).negRels = ∅ := by
  ext; simp

@[simp, grind =] lemma posRels_add : (Γ + Δ).posRels = Γ.posRels ∪ Δ.posRels := by
  ext; grind

@[simp, grind =] lemma negRels_add : (Γ + Δ).negRels = Γ.negRels ∪ Δ.negRels := by
  ext; grind

@[simp, grind =] lemma posRels_singleton : posRels (⦃φ⦄ : LK.Sequent L) = φ.posRels := by
  ext; simp

@[simp, grind =] lemma negRels_singleton : negRels (⦃φ⦄ : LK.Sequent L) = φ.negRels := by
  ext; simp

@[grind →] lemma posRels_subset_posRels (h : φ ∈ Γ) : φ.posRels ⊆ Γ.posRels :=
  fun _ hr ↦ ⟨φ, h, hr⟩

@[grind →] lemma negRels_subset_negRels (h : φ ∈ Γ) : φ.negRels ⊆ Γ.negRels :=
  fun _ hr ↦ ⟨φ, h, hr⟩

@[simp, grind =] lemma posRels_shifts : posRels Γ⁺ = Γ.posRels := by
  ext; simp [Rewriting.shifts]

@[simp, grind =] lemma negRels_shifts : negRels Γ⁺ = Γ.negRels := by
  ext; simp [Rewriting.shifts]

end rels

end Sequent

structure IsInterpolant (S₁ S₂ : Set (Σ k, L.Func k)) (Γ₁ Γ₂ : LK.Sequent L)
    (χ : Proposition L) : Prop where
  left : LK.Derivable (Γ₁ + ⦃χ⦄)
  right : LK.Derivable (Γ₂ + ⦃∼χ⦄)
  pure : χ.Pure (S₁ ∩ S₂)
  posRel : χ.posRels ⊆ Γ₁.negRels ∩ Γ₂.posRels
  negRel : χ.negRels ⊆ Γ₁.posRels ∩ Γ₂.negRels

attribute [grind →] IsInterpolant.posRel IsInterpolant.negRel

variable {S₁ S₂ : Set (Σ k, L.Func k)} {Γ₁ Γ₂ Δ : LK.Sequent L} {φ ψ χ χ₁ χ₂ : Proposition L}
  {t : SyntacticTerm L}

lemma IsInterpolant.swap (h : IsInterpolant S₂ S₁ Γ₂ Γ₁ χ) :
    IsInterpolant S₁ S₂ Γ₁ Γ₂ (∼χ) where
  left := h.right
  right := by simpa using h.left
  pure := by simpa [Set.inter_comm] using h.pure
  posRel := by simpa [Set.inter_comm] using h.negRel
  negRel := by simpa [Set.inter_comm] using h.posRel

lemma exists_interpolant_of_swap :
    (∃ χ, IsInterpolant S₂ S₁ Γ₂ Γ₁ χ) → ∃ χ, IsInterpolant S₁ S₂ Γ₁ Γ₂ χ :=
  fun ⟨χ, hχ⟩ ↦ ⟨∼χ, hχ.swap⟩

variable [L.DecidableEq]

private lemma exists_abstract_fvar (h₁ : LK.Derivable (Γ₁ + ⦃χ⦄)) (h₂ : LK.Derivable (Γ₂ + ⦃∼χ⦄))
    (s : Finset ℕ) :
    ∃ χ', LK.Derivable (Γ₁ + ⦃χ'⦄) ∧ LK.Derivable (Γ₂ + ⦃∼χ'⦄) ∧
      χ'.freeVariables ⊆ χ.freeVariables ∧ (∀ x ∈ s, χ'.FVar? x → x ∈ Γ₁.fv) ∧
      χ'.functionSymbols ⊆ χ.functionSymbols ∧ χ'.posRels = χ.posRels ∧
      χ'.negRels = χ.negRels := by
  induction s using Finset.induction_on with
  | empty => exact ⟨χ, h₁, h₂, by simp⟩;
  | insert x s _ ih =>
    obtain ⟨χ', hl, hr, h⟩ := ih;
    by_cases hx : x ∈ Γ₁.fv;
    · exact ⟨χ', hl, hr, by grind⟩;
    · exact ⟨∀¹ χ'.abstract x, hl.all_abstract hx, hr.exs_abstract x, by grind⟩;

lemma IsInterpolant.all_abstractTerm (h₁ : ∀ φ ∈ Γ₁, φ.Pure S₁) (h : IsInterpolant S₁ S₂ Γ₁ Γ₂ χ)
    (ht : t.Foreign S₁) (hΓ : ∀ φ ∈ Γ₁, ¬φ.Occurs t)
    (hmax : ∀ s, χ.Occurs s → s.Foreign (S₁ ∩ S₂) → s ≠ t → ¬s.Occurs t) :
    IsInterpolant S₁ S₂ Γ₁ Γ₂ (∀¹ χ.abstractTerm t) where
  left := h.left.all_abstractTerm h₁ (h.pure.mono Set.inter_subset_left) ht hΓ
  right := h.right.exs_abstractTerm t
  pure := h.pure.abstractTerm hmax
  posRel := by grind
  negRel := by grind

lemma IsInterpolant.exists_abstract_foreign {P : SyntacticTerm L → Prop}
    (hP : ∀ s t : SyntacticTerm L, s.Occurs t → P t → P s)
    (h₁ : ∀ φ ∈ Γ₁, φ.Pure S₁) (h₂ : ∀ φ ∈ Γ₂, φ.Pure S₂) (h : IsInterpolant S₁ S₂ Γ₁ Γ₂ χ)
    (hS₁ : ∀ t, χ.Occurs t → P t → t.Foreign S₁ → ∀ φ ∈ Γ₁, ¬φ.Occurs t)
    (hS₂ : ∀ t, χ.Occurs t → P t → t.Foreign S₂ → ∀ φ ∈ Γ₂, ¬φ.Occurs t) :
    ∃ χ', IsInterpolant S₁ S₂ Γ₁ Γ₂ χ' ∧
      (∀ t, χ'.Occurs t → t.Foreign (S₁ ∩ S₂) → ¬P t ∧ χ.Occurs t) ∧
      χ'.freeVariables ⊆ χ.freeVariables ∧ χ'.posRels = χ.posRels ∧
      χ'.negRels = χ.negRels := by
  induction hn : χ.termSize using Nat.strong_induction_on generalizing χ with
  | _ n ih =>
  by_cases hT : ∃ t, χ.Occurs t ∧ t.Foreign (S₁ ∩ S₂) ∧ P t;
  swap;
  · exact ⟨χ, h, by grind⟩;
  obtain ⟨t, ⟨hto, htf, htp⟩, hmax⟩ := Set.Finite.exists_maximalFor Semiterm.complexity
    {t | χ.Occurs t ∧ t.Foreign (S₁ ∩ S₂) ∧ P t}
    ((Semiformula.finite_occurs χ).subset fun _ h ↦ h.1) hT;
  have hmax' : ∀ s, χ.Occurs s → s.Foreign (S₁ ∩ S₂) → s ≠ t → ¬s.Occurs t := by
    intro s hs hf hne hst;
    have := hst.complexity_lt hne;
    exact this.not_ge <| hmax ⟨hs, hf, hP s t hst htp⟩ this.le;
  have hlt := Semiformula.termSize_abstractTerm_lt htf.termSize_pos hto;
  obtain ⟨χ₁, h', hn', hχ₁⟩ : ∃ χ₁, IsInterpolant S₁ S₂ Γ₁ Γ₂ χ₁ ∧ χ₁.termSize < n ∧
      (∀ s, χ₁.Occurs s → χ.Occurs s) ∧ χ₁.freeVariables ⊆ χ.freeVariables ∧
      χ₁.posRels = χ.posRels ∧ χ₁.negRels = χ.negRels := by
    rcases Semiterm.foreign_inter.mp htf with ht | ht;
    · exact ⟨_, h.all_abstractTerm h₁ ht (hS₁ t hto htp ht) hmax', by grind⟩;
    · exact ⟨_, (h.swap.all_abstractTerm h₂ ht (hS₂ t hto htp ht) (by grind)).swap, by grind⟩;
  obtain ⟨χ', h'', hχ'⟩ := ih _ hn' h' (by grind) (by grind) rfl;
  exact ⟨χ', h'', by grind⟩;

private lemma IsInterpolant.exists_functionSymbols_subset (hΓ₁ : Γ₁.funcs ⊆ S₁)
    (hΓ₂ : Γ₂.funcs ⊆ S₂) (h : IsInterpolant S₁ S₂ Γ₁ Γ₂ χ) :
    ∃ χ', LK.Derivable (Γ₁ + ⦃χ'⦄) ∧ LK.Derivable (Γ₂ + ⦃∼χ'⦄) ∧
      ↑χ'.freeVariables ⊆ Γ₁.fv ∩ Γ₂.fv ∧ ↑χ'.functionSymbols ⊆ S₁ ∩ S₂ ∧
      χ'.posRels ⊆ Γ₁.negRels ∩ Γ₂.posRels ∧ χ'.negRels ⊆ Γ₁.posRels ∩ Γ₂.negRels := by
  have hS {S : Set (Σ k, L.Func k)} {Γ : LK.Sequent L} (hΓ : Γ.funcs ⊆ S) :
      ∀ t : SyntacticTerm L, t.Foreign S → ∀ φ ∈ Γ, ¬φ.Occurs t := by
    rintro (_ | _ | ⟨f, v⟩) ht φ hφ hocc;
    · exact ht;
    · exact ht;
    · exact ht <| hΓ ⟨φ, hφ, hocc.symbols_subset (by simp)⟩;
  obtain ⟨χ₁, h', hocc, -⟩ := h.exists_abstract_foreign (P := fun _ ↦ True) (by simp)
    (fun φ hφ ↦ Semiformula.pure_of_functionSymbols_subset fun _ hf ↦ hΓ₁ ⟨φ, hφ, hf⟩)
    (fun φ hφ ↦ Semiformula.pure_of_functionSymbols_subset fun _ hf ↦ hΓ₂ ⟨φ, hφ, hf⟩)
    (fun t _ _ ↦ hS hΓ₁ t) (fun t _ _ ↦ hS hΓ₂ t);
  have := Semiformula.functionSymbols_subset_of_pure h'.pure fun t ht hf ↦ (hocc t ht hf).1 trivial;
  obtain ⟨χ₂, hl₂, hr₂, h₂⟩ := exists_abstract_fvar h'.left h'.right χ₁.freeVariables;
  obtain ⟨χ₃, hl₃, hr₃, h₃⟩ := exists_abstract_fvar hr₂ (by simpa using hl₂) χ₁.freeVariables;
  exact ⟨∼χ₃, hr₃, by simpa using hl₃, by grind⟩;

private lemma IsInterpolant.or_left (hφ : φ ⋎ ψ ∈ Γ₁) (h : IsInterpolant S₁ S₂ (Γ₁ + ⦃φ, ψ⦄) Γ₂ χ) :
    IsInterpolant S₁ S₂ Γ₁ Γ₂ χ where
  left := by
    have : LK.Derivable (Γ₁ + ⦃χ⦄ + ⦃φ ⋎ ψ⦄) := .or <| h.left.of_subset (by grind);
    exact this.of_subset (by grind);
  right := h.right
  pure := h.pure
  posRel := by grind
  negRel := by grind

private lemma IsInterpolant.and_left (hφ : φ ⋏ ψ ∈ Γ₁) (h₁ : IsInterpolant S₁ S₂ (Γ₁ + ⦃φ⦄) Γ₂ χ₁)
    (h₂ : IsInterpolant S₁ S₂ (Γ₁ + ⦃ψ⦄) Γ₂ χ₂) : IsInterpolant S₁ S₂ Γ₁ Γ₂ (χ₁ ⋎ χ₂) where
  left := by
    have : LK.Derivable (Γ₁ + ⦃χ₁, χ₂⦄ + ⦃φ ⋏ ψ⦄) :=
      .and (h₁.left.of_subset (by grind)) (h₂.left.of_subset (by grind));
    exact .or <| this.of_subset (by grind);
  right := by simpa using h₁.right.and h₂.right
  pure := ⟨h₁.pure, h₂.pure⟩
  posRel := by grind
  negRel := by grind

section

variable {φ : Semiproposition L 1}

private lemma IsInterpolant.exs_left (hφ : ∃¹ φ ∈ Γ₁)
    (h : IsInterpolant S₁ S₂ (Γ₁ + ⦃φ/[t]⦄) Γ₂ χ) : IsInterpolant S₁ S₂ Γ₁ Γ₂ χ where
  left := by
    have : LK.Derivable (Γ₁ + ⦃χ⦄ + ⦃∃¹ φ⦄) := .exs t <| h.left.of_subset (by grind);
    exact this.of_subset (by grind);
  right := h.right
  pure := h.pure
  posRel := by grind
  negRel := by grind

private lemma exists_interpolant_all_left (hφ : ∀¹ φ ∈ Γ₁) (h₁ : ∀ ψ ∈ Γ₁, ψ.Pure S₁)
    (h₂ : ∀ ψ ∈ Γ₂, ψ.Pure S₂) (h : IsInterpolant S₁ S₂ (Γ₁⁺ + ⦃φ.free⦄) Γ₂⁺ χ) :
    ∃ χ', IsInterpolant S₁ S₂ Γ₁ Γ₂ χ' := by
  obtain ⟨χ₁, h', hocc, -, hp, hn⟩ := h.exists_abstract_foreign (P := (·.FVar? 0))
    (fun _ _ hst ht ↦ hst.fvar? ht) (by grind [Rewriting.shifts]) (by grind [Rewriting.shifts])
    (by grind [Rewriting.shifts, Semiformula.not_occurs_free_of_pure])
    (by grind [Rewriting.shifts]);
  have hθ : Rewriting.shift (Rew.rewriteMap Nat.pred ▹ χ₁.abstract 0) = χ₁.abstract 0 :=
    Semiformula.shift_rewriteMap_pred (by simp);
  use ∃¹ Rew.rewriteMap Nat.pred ▹ χ₁.abstract 0;
  constructor;
  · have : LK.Derivable (Γ₁⁺ + ⦃φ.free⦄ + ⦃∃¹ χ₁.abstract 0⦄) := .exs &0 (by simpa using h'.left);
    have : LK.Derivable ((Γ₁ + ⦃∃¹ Rew.rewriteMap Nat.pred ▹ χ₁.abstract 0⦄)⁺ + ⦃φ.free⦄) := by
      simpa [hθ, add_right_comm] using this;
    exact this.all.of_subset (by grind);
  · exact .unshift <| by simpa [hθ] using h'.right.all_abstract (x := 0) (by simp);
  · exact (h'.pure.abstract fun s hs hf ↦ (hocc s hs hf).1).rew (by simp) (by simp);
  · grind;
  · grind;

end

/--
- [Mae60]
- [Tak87]
-/
theorem exists_interpolant_of_isCutFree {d : ⊢ᴸᴷ¹ Δ} (hd : d.IsCutFree) (h : Δ ⊆ Γ₁ + Γ₂)
    (h₁ : ∀ φ ∈ Γ₁, φ.Pure S₁) (h₂ : ∀ φ ∈ Γ₂, φ.Pure S₂) :
    ∃ χ, IsInterpolant S₁ S₂ Γ₁ Γ₂ χ := by
  induction hd generalizing S₁ S₂ Γ₁ Γ₂ with
  | @identity _ r v =>
    have hr : .rel r v ∈ Γ₁ + Γ₂ := h (by simp);
    have hn : .nrel r v ∈ Γ₁ + Γ₂ := h (by simp);
    clear h;
    wlog hr₁ : .rel r v ∈ Γ₁ generalizing S₁ S₂ Γ₁ Γ₂;
    · exact exists_interpolant_of_swap <| this h₂ h₁ (by rwa [add_comm]) (by rwa [add_comm])
        (by simp_all);
    by_cases hn₁ : .nrel r v ∈ Γ₁;
    · exact ⟨⊥, .identity r v (by simp [hr₁]) (by simp [hn₁]), .verum (by simp), by simp, by simp,
        by simp⟩;
    · exact ⟨.nrel r v, .identity r v (by simp [hr₁]) (by simp),
        .identity r v (by simp) (by simp_all), by simp, by simp, by grind⟩;
  | verum =>
    wlog h₁' : ⊤ ∈ Γ₁ generalizing S₁ S₂ Γ₁ Γ₂;
    · exact exists_interpolant_of_swap <| this (by rwa [add_comm]) h₂ h₁ (by simp_all);
    exact ⟨⊥, .verum (by simp [h₁']), .verum (by simp), by simp, by simp, by simp⟩;
  | @or Γ φ ψ _ _ ih =>
    wlog hφ : φ ⋎ ψ ∈ Γ₁ generalizing S₁ S₂ Γ₁ Γ₂;
    · exact exists_interpolant_of_swap <|
        this (by rwa [add_comm Γ₂]) h₂ h₁ (by have := @h (φ ⋎ ψ); grind);
    obtain ⟨χ, hχ⟩ : ∃ χ, IsInterpolant S₁ S₂ (Γ₁ + ⦃φ, ψ⦄) Γ₂ χ :=
      ih (fun x ↦ by have := @h x; grind) (by grind) h₂;
    exact ⟨χ, hχ.or_left hφ⟩;
  | @and Γ φ ψ _ _ _ _ ih₁ ih₂ =>
    wlog hφ : φ ⋏ ψ ∈ Γ₁ generalizing S₁ S₂ Γ₁ Γ₂;
    · exact exists_interpolant_of_swap <|
        this (by rwa [add_comm Γ₂]) h₂ h₁ (by have := @h (φ ⋏ ψ); grind);
    obtain ⟨χ₁, hχ₁⟩ : ∃ χ, IsInterpolant S₁ S₂ (Γ₁ + ⦃φ⦄) Γ₂ χ :=
      ih₁ (fun x ↦ by have := @h x; grind) (by grind) h₂;
    obtain ⟨χ₂, hχ₂⟩ : ∃ χ, IsInterpolant S₁ S₂ (Γ₁ + ⦃ψ⦄) Γ₂ χ :=
      ih₂ (fun x ↦ by have := @h x; grind) (by grind) h₂;
    exact ⟨χ₁ ⋎ χ₂, hχ₁.and_left hφ hχ₂⟩;
  | @all Γ φ _ _ ih =>
    wlog hφ : ∀¹ φ ∈ Γ₁ generalizing S₁ S₂ Γ₁ Γ₂;
    · exact exists_interpolant_of_swap <|
        this (by rwa [add_comm Γ₂]) h₂ h₁ (by have := @h (∀¹ φ); grind);
    obtain ⟨χ, hχ⟩ : ∃ χ, IsInterpolant S₁ S₂ (Γ₁⁺ + ⦃φ.free⦄) Γ₂⁺ χ := by
      have : ∀ y ∈ Γ, y ∈ Γ₁ + Γ₂ := fun y hy ↦ h (by simp [hy]);
      apply ih <;> grind [Rewriting.shifts];
    exact exists_interpolant_all_left hφ h₁ h₂ hχ;
  | @exs Γ φ t _ _ ih =>
    wlog hφ : ∃¹ φ ∈ Γ₁ generalizing S₁ S₂ Γ₁ Γ₂;
    · exact exists_interpolant_of_swap <|
        this (by rwa [add_comm Γ₂]) h₂ h₁ (by have := @h (∃¹ φ); grind);
    obtain ⟨χ, hχ⟩ : ∃ χ, IsInterpolant S₁ S₂ (Γ₁ + ⦃φ/[t]⦄) Γ₂ χ :=
      ih (fun x ↦ by have := @h x; grind) (by grind) h₂;
    exact ⟨χ, hχ.exs_left hφ⟩;
  | contraction _ ih => exact ih (fun x hx ↦ h (by simp_all)) h₁ h₂;
  | weakening _ ih => exact ih (fun x hx ↦ h (by simp_all)) h₁ h₂;

theorem exists_interpolant (d : ⊢ᴸᴷ¹ Γ₁ + Γ₂) (h₁ : ∀ φ ∈ Γ₁, φ.Pure S₁)
    (h₂ : ∀ φ ∈ Γ₂, φ.Pure S₂) : ∃ χ, IsInterpolant S₁ S₂ Γ₁ Γ₂ χ :=
  exists_interpolant_of_isCutFree (Derivation.Canonical.hauptsatz d).2 (by simp) h₁ h₂

/--
- [Lyn59]
-/
theorem interpolant (h : 𝐋𝐊¹ ⊢ φ 🡒 ψ) :
    ∃ χ,
      𝐋𝐊¹ ⊢ φ 🡒 χ ∧
      𝐋𝐊¹ ⊢ χ 🡒 ψ ∧
      χ.freeVariables ⊆ φ.freeVariables ∩ ψ.freeVariables ∧
      χ.functionSymbols ⊆ φ.functionSymbols ∩ ψ.functionSymbols ∧
      χ.posRels ⊆ φ.posRels ∩ ψ.posRels ∧
      χ.negRels ⊆ φ.negRels ∩ ψ.negRels := by
  have e {φ' ψ' : Proposition L} : 𝐋𝐊¹ ⊢ φ' 🡒 ψ' ↔ LK.Derivable (⦃∼φ'⦄ + ⦃ψ'⦄) :=
    (OneSidedLK.PrincipalEntailment.derivable_iff_provable_disj (Γ := [∼φ', ψ'])).symm;
  obtain ⟨d⟩ := e.mp h;
  obtain ⟨χ₀, hχ₀⟩ := exists_interpolant (S₁ := ↑φ.functionSymbols) (S₂ := ↑ψ.functionSymbols) d
    (by simpa using Semiformula.pure_of_functionSymbols_subset (φ := φ) subset_rfl)
    (by simpa using Semiformula.pure_of_functionSymbols_subset (φ := ψ) subset_rfl);
  obtain ⟨χ, hl, hr, hχ⟩ := hχ₀.exists_functionSymbols_subset (by simp) (by simp);
  exact ⟨χ, e.mpr hl, e.mpr <| by simpa [add_comm] using hr, by simpa using hχ⟩;

end LK

end FFL.FirstOrder

end
