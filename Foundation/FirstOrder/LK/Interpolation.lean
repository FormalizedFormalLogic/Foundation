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

def posRels {n : ℕ} : Semiformula L ξ n → Multiset (Σ k, L.Rel k)
  |  rel r _ => {⟨_, r⟩}
  | nrel _ _ => 0
  |        ⊤ => 0
  |        ⊥ => 0
  |    φ ⋏ ψ => φ.posRels + ψ.posRels
  |    φ ⋎ ψ => φ.posRels + ψ.posRels
  |     ∀¹ φ => φ.posRels
  |     ∃¹ φ => φ.posRels

def negRels {n : ℕ} : Semiformula L ξ n → Multiset (Σ k, L.Rel k)
  |  rel _ _ => 0
  | nrel r _ => {⟨_, r⟩}
  |        ⊤ => 0
  |        ⊥ => 0
  |    φ ⋏ ψ => φ.negRels + ψ.negRels
  |    φ ⋎ ψ => φ.negRels + ψ.negRels
  |     ∀¹ φ => φ.negRels
  |     ∃¹ φ => φ.negRels

section rels

variable {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) (φ ψ : Semiformula L ξ n)

@[simp, grind =] lemma posRels_rel : (rel r v).posRels = {⟨k, r⟩} := rfl

@[simp, grind =] lemma posRels_nrel : (nrel r v).posRels = 0 := rfl

@[simp, grind =] lemma posRels_verum : (⊤ : Semiformula L ξ n).posRels = 0 := rfl

@[simp, grind =] lemma posRels_falsum : (⊥ : Semiformula L ξ n).posRels = 0 := rfl

@[simp, grind =] lemma posRels_and : (φ ⋏ ψ).posRels = φ.posRels + ψ.posRels := rfl

@[simp, grind =] lemma posRels_or : (φ ⋎ ψ).posRels = φ.posRels + ψ.posRels := rfl

@[simp, grind =] lemma posRels_all (φ : Semiformula L ξ (n + 1)) : (∀¹ φ).posRels = φ.posRels := rfl

@[simp, grind =] lemma posRels_exs (φ : Semiformula L ξ (n + 1)) : (∃¹ φ).posRels = φ.posRels := rfl

@[simp, grind =] lemma negRels_rel : (rel r v).negRels = 0 := rfl

@[simp, grind =] lemma negRels_nrel : (nrel r v).negRels = {⟨k, r⟩} := rfl

@[simp, grind =] lemma negRels_verum : (⊤ : Semiformula L ξ n).negRels = 0 := rfl

@[simp, grind =] lemma negRels_falsum : (⊥ : Semiformula L ξ n).negRels = 0 := rfl

@[simp, grind =] lemma negRels_and : (φ ⋏ ψ).negRels = φ.negRels + ψ.negRels := rfl

@[simp, grind =] lemma negRels_or : (φ ⋎ ψ).negRels = φ.negRels + ψ.negRels := rfl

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
  Multiset.mem_atom_iff Multiset.subset_iff Multiset.mem_map Multiset.mem_inter Multiset.mem_add

namespace Sequent

variable {Γ Δ : LK.Sequent L} {φ : Proposition L} {r : Σ k, L.Rel k}

def posRels (Γ : LK.Sequent L) : Multiset (Σ k, L.Rel k) := Γ.bind (·.posRels)

def negRels (Γ : LK.Sequent L) : Multiset (Σ k, L.Rel k) := Γ.bind (·.negRels)

section rels

@[simp, grind =] lemma mem_posRels : r ∈ Γ.posRels ↔ ∃ φ ∈ Γ, r ∈ φ.posRels := by
  simp [posRels]

@[simp, grind =] lemma mem_negRels : r ∈ Γ.negRels ↔ ∃ φ ∈ Γ, r ∈ φ.negRels := by
  simp [negRels]

@[simp, grind =] lemma posRels_zero : (0 : LK.Sequent L).posRels = 0 := by
  simp [posRels]

@[simp, grind =] lemma negRels_zero : (0 : LK.Sequent L).negRels = 0 := by
  simp [negRels]

@[simp, grind =] lemma posRels_add : (Γ + Δ).posRels = Γ.posRels + Δ.posRels := by
  simp [posRels]

@[simp, grind =] lemma negRels_add : (Γ + Δ).negRels = Γ.negRels + Δ.negRels := by
  simp [negRels]

@[simp, grind =] lemma posRels_singleton : posRels (⦃φ⦄ : LK.Sequent L) = φ.posRels := by
  simp [posRels, Multiset.atom_eq_singleton]

@[simp, grind =] lemma negRels_singleton : negRels (⦃φ⦄ : LK.Sequent L) = φ.negRels := by
  simp [negRels, Multiset.atom_eq_singleton]

@[grind →] lemma posRels_subset_posRels (h : φ ∈ Γ) : φ.posRels ⊆ Γ.posRels :=
  fun _ hr ↦ mem_posRels.mpr ⟨φ, h, hr⟩

@[grind →] lemma negRels_subset_negRels (h : φ ∈ Γ) : φ.negRels ⊆ Γ.negRels :=
  fun _ hr ↦ mem_negRels.mpr ⟨φ, h, hr⟩

@[simp, grind =] lemma posRels_shifts : posRels Γ⁺ = Γ.posRels := by
  simp [posRels, Rewriting.shifts, Multiset.bind_map]

@[simp, grind =] lemma negRels_shifts : negRels Γ⁺ = Γ.negRels := by
  simp [negRels, Rewriting.shifts, Multiset.bind_map]

end rels

end Sequent

variable {S₁ S₂ : Set (Σ k, L.Func k)} {Γ₁ Γ₂ Δ : LK.Sequent L} {φ ψ χ χ₁ χ₂ : Proposition L}
  {t : SyntacticTerm L}

def abstractFVars (Γ : LK.Sequent L) (χ : Proposition L) : List ℕ → Proposition L
  |      [] => χ
  | x :: xs => if x ∈ Γ.fv then abstractFVars Γ χ xs else ∀¹ (abstractFVars Γ χ xs).abstract x

section abstractFVars

variable {Γ : LK.Sequent L} {xs : List ℕ}

lemma derivable_abstractFVars (h : LK.Derivable (Γ + ⦃χ⦄)) :
    LK.Derivable (Γ + ⦃abstractFVars Γ χ xs⦄) := by
  induction xs with
  | nil => exact h;
  | cons x xs ih =>
    by_cases hx : x ∈ Γ.fv;
    · simpa [abstractFVars, hx] using ih;
    · simpa [abstractFVars, hx] using ih.all_abstract hx;

lemma derivable_neg_abstractFVars (h : LK.Derivable (Δ + ⦃∼χ⦄)) :
    LK.Derivable (Δ + ⦃∼abstractFVars Γ χ xs⦄) := by
  induction xs with
  | nil => exact h;
  | cons x xs ih =>
    by_cases hx : x ∈ Γ.fv;
    · simpa [abstractFVars, hx] using ih;
    · simpa [abstractFVars, hx] using ih.exs_abstract x;

lemma freeVariables_abstractFVars_subset :
    (abstractFVars Γ χ xs).freeVariables ⊆ χ.freeVariables := by
  induction xs <;> grind [abstractFVars]

lemma freeVariables_abstractFVars_subset_fv (h : ∀ x ∈ χ.freeVariables, x ∈ xs) :
    (abstractFVars Γ χ xs).freeVariables.val ⊆ Γ.fv := by
  have (x : ℕ) (hx : x ∈ xs) (hf : (abstractFVars Γ χ xs).FVar? x) : x ∈ Γ.fv := by
    clear h; induction xs <;> grind [abstractFVars]
  grind [freeVariables_abstractFVars_subset]

lemma freeVariables_abstractFVars_closure_subset (Δ : LK.Sequent L) :
    (∼abstractFVars Δ (∼abstractFVars Γ χ χ.fvarList) χ.fvarList).freeVariables.val ⊆
      Γ.fv ∩ Δ.fv := by
  have hL (x : ℕ) : x ∈ χ.freeVariables → x ∈ χ.fvarList := by
    simp [Semiformula.mem_fvarList_iff_fvar?]
  have h₁ := freeVariables_abstractFVars_subset_fv (Γ := Γ) (xs := χ.fvarList) hL
  have h₂ := freeVariables_abstractFVars_subset_fv (Γ := Δ) (χ := ∼abstractFVars Γ χ χ.fvarList)
    (xs := χ.fvarList) fun x hx ↦ hL x (freeVariables_abstractFVars_subset (by simpa using hx))
  have h₃ := freeVariables_abstractFVars_subset (Γ := Δ) (χ := ∼abstractFVars Γ χ χ.fvarList)
    (xs := χ.fvarList)
  intro x hx
  exact Multiset.mem_inter.mpr ⟨h₁ <| by simpa using h₃ (by simpa using hx), h₂ (by simpa using hx)⟩

lemma functionSymbols_abstractFVars_subset :
    (abstractFVars Γ χ xs).functionSymbols ⊆ χ.functionSymbols := by
  induction xs <;> grind [abstractFVars]

lemma functionSymbols_abstractFVars_closure_subset (Δ : LK.Sequent L) :
    (∼abstractFVars Δ (∼abstractFVars Γ χ xs) xs).functionSymbols ⊆ χ.functionSymbols := by
  simpa using Multiset.Subset.trans functionSymbols_abstractFVars_subset <| by
    simpa using functionSymbols_abstractFVars_subset

@[simp, grind =] lemma posRels_abstractFVars : (abstractFVars Γ χ xs).posRels = χ.posRels := by
  induction xs <;> grind [abstractFVars]

@[simp, grind =] lemma negRels_abstractFVars : (abstractFVars Γ χ xs).negRels = χ.negRels := by
  induction xs <;> grind [abstractFVars]

end abstractFVars

variable [L.DecidableEq]

structure IsInterpolant (S₁ S₂ : Set (Σ k, L.Func k)) (Γ₁ Γ₂ : LK.Sequent L)
    (χ : Proposition L) : Prop where
  left : LK.Derivable (Γ₁ + ⦃χ⦄)
  right : LK.Derivable (Γ₂ + ⦃∼χ⦄)
  pure : χ.Pure (S₁ ∩ S₂)
  posRel : χ.posRels ⊆ Γ₁.negRels ∩ Γ₂.posRels
  negRel : χ.negRels ⊆ Γ₁.posRels ∩ Γ₂.negRels

attribute [grind →] IsInterpolant.posRel IsInterpolant.negRel

lemma IsInterpolant.swap (h : IsInterpolant S₂ S₁ Γ₂ Γ₁ χ) :
    IsInterpolant S₁ S₂ Γ₁ Γ₂ (∼χ) where
  left := h.right
  right := by simpa using h.left
  pure := by simpa [Set.inter_comm] using h.pure
  posRel := by simpa [Multiset.subset_iff, and_comm] using h.negRel
  negRel := by simpa [Multiset.subset_iff, and_comm] using h.posRel

lemma IsInterpolant.all_abstractTerm (h₁ : ∀ φ ∈ Γ₁, φ.Pure S₁) (h : IsInterpolant S₁ S₂ Γ₁ Γ₂ χ)
    (ht : t.Foreign S₁) (hΓ : ∀ φ ∈ Γ₁, ¬φ.Occurs t)
    (hmax : ∀ s, χ.Occurs s → s.Foreign (S₁ ∩ S₂) → s ≠ t → ¬s.Occurs t) :
    IsInterpolant S₁ S₂ Γ₁ Γ₂ (∀¹ χ.abstractTerm t) where
  left := h.left.all_abstractTerm h₁ (h.pure.mono Set.inter_subset_left) ht hΓ
  right := h.right.exs_abstractTerm t
  pure := h.pure.abstractTerm hmax
  posRel := by grind
  negRel := by grind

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

private lemma IsInterpolant.exs_left {φ : Semiproposition L 1} (hφ : ∃¹ φ ∈ Γ₁)
    (h : IsInterpolant S₁ S₂ (Γ₁ + ⦃φ/[t]⦄) Γ₂ χ) : IsInterpolant S₁ S₂ Γ₁ Γ₂ χ where
  left := by
    have : LK.Derivable (Γ₁ + ⦃χ⦄ + ⦃∃¹ φ⦄) := .exs t <| h.left.of_subset (by grind);
    exact this.of_subset (by grind);
  right := h.right
  pure := h.pure
  posRel := by grind
  negRel := by grind

section

variable (S₁ S₂) [DecidablePred (· ∈ S₁)] [DecidablePred (· ∈ S₂)]

def abstractForeign (P : SyntacticTerm L → Prop) [DecidablePred P] (χ : Proposition L) :
    Proposition L :=
  match _h : (χ.subterms.filter fun t ↦ t.Foreign (S₁ ∩ S₂) ∧ P t).argmax (·.complexity) with
  | none => χ
  | some t =>
    abstractForeign P (if t.Foreign S₁ then ∀¹ χ.abstractTerm t else ∃¹ χ.abstractTerm t)
termination_by χ.termSize
decreasing_by
  have : χ.Occurs t ∧ t.Foreign (S₁ ∩ S₂) ∧ P t := by simpa using List.argmax_mem _h;
  split <;> simpa using Semiformula.termSize_abstractTerm_lt this.2.1.termSize_pos this.1

def abstractEigen (χ : Proposition L) : Proposition L :=
  ∃¹ Rew.rewriteMap Nat.pred ▹ (abstractForeign S₁ S₂ (·.FVar? 0) χ).abstract 0

end

def interpolantOf (S₁ S₂ : Set (Σ k, L.Func k)) [DecidablePred (· ∈ S₁)] [DecidablePred (· ∈ S₂)]
    (Γ₁ Γ₂ : LK.Sequent L) : {Δ : LK.Sequent L} → ⊢ᴸᴷ¹ Δ → Proposition L
  | _, .identity r v =>
    if .rel r v ∈ Γ₁ then if .nrel r v ∈ Γ₁ then ⊥ else .nrel r v
    else if .nrel r v ∈ Γ₂ then ⊤ else .rel r v
  | _, .verum => if ⊤ ∈ Γ₁ then ⊥ else ⊤
  | _, .or (φ := φ) (ψ := ψ) d =>
    if φ ⋎ ψ ∈ Γ₁ then interpolantOf S₁ S₂ (Γ₁ + ⦃φ, ψ⦄) Γ₂ d
    else ∼interpolantOf S₂ S₁ (Γ₂ + ⦃φ, ψ⦄) Γ₁ d
  | _, .and (φ := φ) (ψ := ψ) d₁ d₂ =>
    if φ ⋏ ψ ∈ Γ₁ then interpolantOf S₁ S₂ (Γ₁ + ⦃φ⦄) Γ₂ d₁ ⋎ interpolantOf S₁ S₂ (Γ₁ + ⦃ψ⦄) Γ₂ d₂
    else ∼(interpolantOf S₂ S₁ (Γ₂ + ⦃φ⦄) Γ₁ d₁ ⋎ interpolantOf S₂ S₁ (Γ₂ + ⦃ψ⦄) Γ₁ d₂)
  | _, .all (φ := φ) d =>
    if ∀¹ φ ∈ Γ₁ then abstractEigen S₁ S₂ (interpolantOf S₁ S₂ (Γ₁⁺ + ⦃φ.free⦄) Γ₂⁺ d)
    else ∼abstractEigen S₂ S₁ (interpolantOf S₂ S₁ (Γ₂⁺ + ⦃φ.free⦄) Γ₁⁺ d)
  | _, .exs (φ := φ) (t := t) d =>
    if ∃¹ φ ∈ Γ₁ then interpolantOf S₁ S₂ (Γ₁ + ⦃φ/[t]⦄) Γ₂ d
    else ∼interpolantOf S₂ S₁ (Γ₂ + ⦃φ/[t]⦄) Γ₁ d
  | _, .contraction d | _, .weakening d => interpolantOf S₁ S₂ Γ₁ Γ₂ d
  | _, .cut _ _ => ⊥

section

variable [DecidablePred (· ∈ S₁)] [DecidablePred (· ∈ S₂)]

lemma IsInterpolant.abstractForeign {P : SyntacticTerm L → Prop} [DecidablePred P]
    (hP : ∀ s t : SyntacticTerm L, s.Occurs t → P t → P s)
    (h₁ : ∀ φ ∈ Γ₁, φ.Pure S₁) (h₂ : ∀ φ ∈ Γ₂, φ.Pure S₂) (h : IsInterpolant S₁ S₂ Γ₁ Γ₂ χ)
    (hS₁ : ∀ t, χ.Occurs t → P t → t.Foreign S₁ → ∀ φ ∈ Γ₁, ¬φ.Occurs t)
    (hS₂ : ∀ t, χ.Occurs t → P t → t.Foreign S₂ → ∀ φ ∈ Γ₂, ¬φ.Occurs t) :
    letI χ' := abstractForeign S₁ S₂ P χ
    IsInterpolant S₁ S₂ Γ₁ Γ₂ χ' ∧
      (∀ t, χ'.Occurs t → t.Foreign (S₁ ∩ S₂) → ¬P t ∧ χ.Occurs t) ∧
      χ'.freeVariables ⊆ χ.freeVariables ∧ χ'.posRels = χ.posRels ∧
      χ'.negRels = χ.negRels := by
  fun_induction LK.abstractForeign S₁ S₂ P χ with
  | case1 χ hn =>
    have : ∀ t, χ.Occurs t → t.Foreign (S₁ ∩ S₂) → ¬P t := by
      simpa [List.argmax_eq_none, List.filter_eq_nil_iff] using hn;
    exact ⟨h, by grind⟩;
  | case2 χ t ht ih =>
    obtain ⟨hto, htf, htp⟩ : χ.Occurs t ∧ t.Foreign (S₁ ∩ S₂) ∧ P t := by
      simpa using List.argmax_mem ht;
    have hmax : ∀ s, χ.Occurs s → s.Foreign (S₁ ∩ S₂) → s ≠ t → ¬s.Occurs t := by
      intro s hs hf hne hst;
      exact (hst.complexity_lt hne).not_ge <|
        List.le_of_mem_argmax (by simpa using ⟨hs, hf, hP s t hst htp⟩) ht;
    have h' : IsInterpolant S₁ S₂ Γ₁ Γ₂
        (if t.Foreign S₁ then ∀¹ χ.abstractTerm t else ∃¹ χ.abstractTerm t) := by
      split;
      · exact h.all_abstractTerm h₁ ‹_› (hS₁ t hto htp ‹_›) hmax;
      · simpa using (h.swap.all_abstractTerm h₂ (by grind) (hS₂ t hto htp (by grind))
          (by grind)).swap;
    obtain ⟨h'', hχ'⟩ := ih h' (by split <;> grind) (by split <;> grind);
    exact ⟨h'', by split at hχ' <;> grind⟩;

private lemma IsInterpolant.abstractEigen {φ : Semiproposition L 1} (hφ : ∀¹ φ ∈ Γ₁)
    (h₁ : ∀ ψ ∈ Γ₁, ψ.Pure S₁) (h₂ : ∀ ψ ∈ Γ₂, ψ.Pure S₂)
    (h : IsInterpolant S₁ S₂ (Γ₁⁺ + ⦃φ.free⦄) Γ₂⁺ χ) :
    IsInterpolant S₁ S₂ Γ₁ Γ₂ (abstractEigen S₁ S₂ χ) := by
  unfold LK.abstractEigen;
  obtain ⟨h', hocc, -, hp, hn⟩ := h.abstractForeign (P := (·.FVar? 0))
    (fun _ _ hst ht ↦ hst.fvar? ht) (by grind [Rewriting.shifts]) (by grind [Rewriting.shifts])
    (by grind [Rewriting.shifts, Semiformula.not_occurs_free_of_pure])
    (by grind [Rewriting.shifts]);
  set χ₁ := LK.abstractForeign S₁ S₂ (·.FVar? 0) χ;
  have hθ : Rewriting.shift (Rew.rewriteMap Nat.pred ▹ χ₁.abstract 0) = χ₁.abstract 0 :=
    Semiformula.shift_rewriteMap_pred (by simp);
  constructor;
  · have : LK.Derivable (Γ₁⁺ + ⦃φ.free⦄ + ⦃∃¹ χ₁.abstract 0⦄) := .exs &0 (by simpa using h'.left);
    have : LK.Derivable ((Γ₁ + ⦃∃¹ Rew.rewriteMap Nat.pred ▹ χ₁.abstract 0⦄)⁺ + ⦃φ.free⦄) := by
      simpa [hθ, add_right_comm] using this;
    exact this.all.of_subset (by grind);
  · exact .unshift <| by simpa [hθ] using h'.right.all_abstract (x := 0) (by simp);
  · exact (h'.pure.abstract fun s hs hf ↦ (hocc s hs hf).1).rew (by simp) (by simp);
  · grind;
  · grind;

/--
- [Mae60]
- [Tak87]
-/
theorem isInterpolant_interpolantOf {d : ⊢ᴸᴷ¹ Δ} (hd : d.IsCutFree) (h : Δ ⊆ Γ₁ + Γ₂)
    (h₁ : ∀ φ ∈ Γ₁, φ.Pure S₁) (h₂ : ∀ φ ∈ Γ₂, φ.Pure S₂) :
    IsInterpolant S₁ S₂ Γ₁ Γ₂ (interpolantOf S₁ S₂ Γ₁ Γ₂ d) := by
  induction hd generalizing S₁ S₂ Γ₁ Γ₂ with
  | @identity _ r v =>
    have hr : .rel r v ∈ Γ₁ + Γ₂ := h (by simp);
    have hn : .nrel r v ∈ Γ₁ + Γ₂ := h (by simp);
    unfold interpolantOf;
    split_ifs with hr₁ hn₁ hn₂;
    · exact ⟨.identity r v (by simp [hr₁]) (by simp [hn₁]), .verum (by simp), by simp, by simp,
        by simp⟩;
    · exact ⟨.identity r v (by simp [hr₁]) (by simp), .identity r v (by simp) (by simp_all),
        by simp, by simp, by grind⟩;
    · exact ⟨.verum (by simp), .identity r v (by simp_all) (by simp [hn₂]), by simp, by simp,
        by simp⟩;
    · exact ⟨.identity r v (by simp) (by simp_all), .identity r v (by simp_all) (by simp),
        by simp, by grind, by simp⟩;
  | verum =>
    unfold interpolantOf;
    split_ifs with h₁';
    · exact ⟨.verum (by simp [h₁']), .verum (by simp), by simp, by simp, by simp⟩;
    · exact ⟨.verum (by simp), .verum (by simp_all), by simp, by simp, by simp⟩;
  | @or Γ φ ψ _ _ ih =>
    unfold interpolantOf;
    split_ifs with hφ;
    · exact (ih (fun x ↦ by have := @h x; grind) (by grind) h₂).or_left hφ;
    · have hφ₂ : φ ⋎ ψ ∈ Γ₂ := by have := @h (φ ⋎ ψ); grind;
      exact (ih (S₁ := S₂) (S₂ := S₁) (Γ₁ := Γ₂ + ⦃φ, ψ⦄) (Γ₂ := Γ₁)
        (fun x ↦ by have := @h x; grind) (by grind) h₁).or_left hφ₂ |>.swap;
  | @and Γ φ ψ _ _ _ _ ih₁ ih₂ =>
    unfold interpolantOf;
    split_ifs with hφ;
    · exact (ih₁ (fun x ↦ by have := @h x; grind) (by grind) h₂).and_left hφ
        (ih₂ (fun x ↦ by have := @h x; grind) (by grind) h₂);
    · have hφ₂ : φ ⋏ ψ ∈ Γ₂ := by have := @h (φ ⋏ ψ); grind;
      exact (ih₁ (S₁ := S₂) (S₂ := S₁) (Γ₁ := Γ₂ + ⦃φ⦄) (Γ₂ := Γ₁)
        (fun x ↦ by have := @h x; grind) (by grind) h₁).and_left hφ₂
        (ih₂ (S₁ := S₂) (S₂ := S₁) (Γ₁ := Γ₂ + ⦃ψ⦄) (Γ₂ := Γ₁)
          (fun x ↦ by have := @h x; grind) (by grind) h₁) |>.swap;
  | @all Γ φ _ _ ih =>
    have : ∀ y ∈ Γ, y ∈ Γ₁ + Γ₂ := fun y hy ↦ h (by simp [hy]);
    unfold interpolantOf;
    split_ifs with hφ;
    · exact (ih (by grind [Rewriting.shifts]) (by grind [Rewriting.shifts])
        (by grind [Rewriting.shifts])).abstractEigen hφ h₁ h₂;
    · have hφ₂ : ∀¹ φ ∈ Γ₂ := by have := @h (∀¹ φ); grind;
      exact (ih (S₁ := S₂) (S₂ := S₁) (Γ₁ := Γ₂⁺ + ⦃φ.free⦄) (Γ₂ := Γ₁⁺)
        (by grind [Rewriting.shifts]) (by grind [Rewriting.shifts])
        (by grind [Rewriting.shifts])).abstractEigen hφ₂ h₂ h₁ |>.swap;
  | @exs Γ φ t _ _ ih =>
    unfold interpolantOf;
    split_ifs with hφ;
    · exact (ih (fun x ↦ by have := @h x; grind) (by grind) h₂).exs_left hφ;
    · have hφ₂ : ∃¹ φ ∈ Γ₂ := by have := @h (∃¹ φ); grind;
      exact (ih (S₁ := S₂) (S₂ := S₁) (Γ₁ := Γ₂ + ⦃φ/[t]⦄) (Γ₂ := Γ₁)
        (fun x ↦ by have := @h x; grind) (by grind) h₁).exs_left hφ₂ |>.swap;
  | contraction _ ih | weakening _ ih => exact ih (fun x hx ↦ h (by simp_all)) h₁ h₂;

lemma isInterpolant_interpolantOf_hauptsatz (d : ⊢ᴸᴷ¹ Γ₁ + Γ₂)
    (h₁ : ∀ φ ∈ Γ₁, {f | f ∈ φ.functionSymbols} ⊆ S₁ := by simp)
    (h₂ : ∀ φ ∈ Γ₂, {f | f ∈ φ.functionSymbols} ⊆ S₂ := by simp) :
    IsInterpolant S₁ S₂ Γ₁ Γ₂ (interpolantOf S₁ S₂ Γ₁ Γ₂ (Derivation.Canonical.hauptsatz d).1) :=
  isInterpolant_interpolantOf (Derivation.Canonical.hauptsatz d).2 (by simp)
    (fun φ hφ ↦ Semiformula.pure_of_functionSymbols_subset (h₁ φ hφ))
    (fun φ hφ ↦ Semiformula.pure_of_functionSymbols_subset (h₂ φ hφ))

lemma IsInterpolant.isInterpolant_abstractForeign (h : IsInterpolant S₁ S₂ Γ₁ Γ₂ χ)
    (h₁ : ∀ φ ∈ Γ₁, {f | f ∈ φ.functionSymbols} ⊆ S₁ := by simp)
    (h₂ : ∀ φ ∈ Γ₂, {f | f ∈ φ.functionSymbols} ⊆ S₂ := by simp) :
    IsInterpolant S₁ S₂ Γ₁ Γ₂ (LK.abstractForeign S₁ S₂ (fun _ ↦ True) χ) :=
  (h.abstractForeign (P := fun _ ↦ True) (by simp)
    (fun φ hφ ↦ Semiformula.pure_of_functionSymbols_subset (h₁ φ hφ))
    (fun φ hφ ↦ Semiformula.pure_of_functionSymbols_subset (h₂ φ hφ))
    (fun _ _ _ ht φ hφ ↦ Semiformula.not_occurs_of_foreign (h₁ φ hφ) ht)
    (fun _ _ _ ht φ hφ ↦ Semiformula.not_occurs_of_foreign (h₂ φ hφ) ht)).1

lemma IsInterpolant.functionSymbols_abstractForeign_subset
    (h : IsInterpolant S₁ S₂ Γ₁ Γ₂ χ)
    (h₁ : ∀ φ ∈ Γ₁, {f | f ∈ φ.functionSymbols} ⊆ S₁ := by simp)
    (h₂ : ∀ φ ∈ Γ₂, {f | f ∈ φ.functionSymbols} ⊆ S₂ := by simp) :
    {f | f ∈ (LK.abstractForeign S₁ S₂ (fun _ ↦ True) χ).functionSymbols} ⊆ S₁ ∩ S₂ :=
  have ⟨h', hocc, _⟩ := h.abstractForeign (P := fun _ ↦ True) (by simp)
    (fun φ hφ ↦ Semiformula.pure_of_functionSymbols_subset (h₁ φ hφ))
    (fun φ hφ ↦ Semiformula.pure_of_functionSymbols_subset (h₂ φ hφ))
    (fun _ _ _ ht φ hφ ↦ Semiformula.not_occurs_of_foreign (h₁ φ hφ) ht)
    (fun _ _ _ ht φ hφ ↦ Semiformula.not_occurs_of_foreign (h₂ φ hφ) ht)
  Semiformula.functionSymbols_subset_of_pure h'.pure fun t ht hf ↦ (hocc t ht hf).1 trivial

end

variable {φ ψ : Proposition L} (h : 𝐋𝐊¹ ⊢ φ 🡒 ψ)

/--
- [Lyn59]
-/
noncomputable def interpolant : Proposition L :=
  letI χ := abstractForeign {f | f ∈ φ.functionSymbols} {f | f ∈ ψ.functionSymbols}
    (fun _ ↦ True) <|
    interpolantOf {f | f ∈ φ.functionSymbols} {f | f ∈ ψ.functionSymbols} ⦃∼φ⦄ ⦃ψ⦄
      (Derivation.Canonical.hauptsatz (LK.Proof.provable_imp_iff.mp h).some).1
  ∼abstractFVars ⦃ψ⦄ (∼abstractFVars ⦃∼φ⦄ χ χ.fvarList) χ.fvarList

lemma isInterpolant_interpolant :
    IsInterpolant {f | f ∈ φ.functionSymbols} {f | f ∈ ψ.functionSymbols} ⦃∼φ⦄ ⦃ψ⦄
      (abstractForeign {f | f ∈ φ.functionSymbols} {f | f ∈ ψ.functionSymbols}
        (fun _ ↦ True) <|
        interpolantOf {f | f ∈ φ.functionSymbols} {f | f ∈ ψ.functionSymbols} ⦃∼φ⦄ ⦃ψ⦄
          (Derivation.Canonical.hauptsatz (LK.Proof.provable_imp_iff.mp h).some).1) :=
  isInterpolant_interpolantOf_hauptsatz (S₁ := {f | f ∈ φ.functionSymbols})
    (S₂ := {f | f ∈ ψ.functionSymbols}) (LK.Proof.provable_imp_iff.mp h).some
    |>.isInterpolant_abstractForeign

@[simp] theorem provable_imp_interpolant : 𝐋𝐊¹ ⊢ φ 🡒 interpolant h :=
  LK.Proof.provable_imp_iff.mpr <| derivable_neg_abstractFVars <| by
    simpa using derivable_abstractFVars (isInterpolant_interpolant h).left

@[simp] theorem provable_interpolant_imp : 𝐋𝐊¹ ⊢ interpolant h 🡒 ψ :=
  LK.Proof.provable_imp_iff.mpr <| by
    simpa [interpolant, add_comm] using
      derivable_abstractFVars (derivable_neg_abstractFVars (isInterpolant_interpolant h).right)

theorem freeVariables_interpolant_subset :
    (interpolant h).freeVariables ⊆ φ.freeVariables ∩ ψ.freeVariables := by
  intro x hx
  simpa using freeVariables_abstractFVars_closure_subset (Γ := ⦃∼φ⦄) ⦃ψ⦄ (Finset.mem_def.mp hx)

theorem functionSymbols_interpolant_subset :
    (interpolant h).functionSymbols ⊆ φ.functionSymbols ∩ ψ.functionSymbols := by
  have := isInterpolant_interpolantOf_hauptsatz (S₁ := {f | f ∈ φ.functionSymbols})
    (S₂ := {f | f ∈ ψ.functionSymbols}) (LK.Proof.provable_imp_iff.mp h).some
    |>.functionSymbols_abstractForeign_subset
  intro f hf
  exact Multiset.mem_inter.mpr <| this (functionSymbols_abstractFVars_closure_subset ⦃ψ⦄ hf)

theorem posRels_interpolant_subset : (interpolant h).posRels ⊆ φ.posRels ∩ ψ.posRels := by
  simpa [interpolant] using (isInterpolant_interpolant h).posRel

theorem negRels_interpolant_subset : (interpolant h).negRels ⊆ φ.negRels ∩ ψ.negRels := by
  simpa [interpolant] using (isInterpolant_interpolant h).negRel

end LK

end FFL.FirstOrder

end
