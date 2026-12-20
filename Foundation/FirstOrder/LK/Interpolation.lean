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

variable [L.DecidableEq] {φ : Proposition L} {t : SyntacticTerm L}

@[simp, grind =] lemma posRels_abstractTerm : (φ.abstractTerm t).posRels = φ.posRels := by
  simp [abstractTerm]

@[simp, grind =] lemma negRels_abstractTerm : (φ.abstractTerm t).negRels = φ.negRels := by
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

variable {F₁ F₂ : Set (Σ k, L.Func k)} {V₁ V₂ : Set ℕ} {Γ₁ Γ₂ Δ : LK.Sequent L}
  {φ ψ χ χ₁ χ₂ : Proposition L} {t : SyntacticTerm L}

variable [L.DecidableEq]

structure IsInterpolant (F₁ F₂ : Set (Σ k, L.Func k)) (Γ₁ Γ₂ : LK.Sequent L)
    (χ : Proposition L) : Prop where
  left : LK.Derivable (Γ₁ + ⦃χ⦄)
  right : LK.Derivable (Γ₂ + ⦃∼χ⦄)
  pure : χ.Pure (F₁ ∩ F₂)
  posRel : χ.posRels ⊆ Γ₁.negRels ∩ Γ₂.posRels
  negRel : χ.negRels ⊆ Γ₁.posRels ∩ Γ₂.negRels

attribute [grind →] IsInterpolant.posRel IsInterpolant.negRel

lemma IsInterpolant.swap (h : IsInterpolant F₂ F₁ Γ₂ Γ₁ χ) :
    IsInterpolant F₁ F₂ Γ₁ Γ₂ (∼χ) where
  left := h.right
  right := by simpa using h.left
  pure := by simpa [Set.inter_comm] using h.pure
  posRel := by simpa [Multiset.subset_iff, and_comm] using h.negRel
  negRel := by simpa [Multiset.subset_iff, and_comm] using h.posRel

lemma IsInterpolant.all_abstractTerm (h₁ : ∀ φ ∈ Γ₁, φ.Pure F₁) (h : IsInterpolant F₁ F₂ Γ₁ Γ₂ χ)
    (ht : t.Foreign F₁ V₁) (hΓ : ∀ φ ∈ Γ₁, ¬φ.Occurs t)
    (hmax : ∀ s, χ.Occurs s → s.Foreign (F₁ ∩ F₂) (V₁ ∩ V₂) → s ≠ t → ¬s.Occurs t) :
    IsInterpolant F₁ F₂ Γ₁ Γ₂ (∀¹ χ.abstractTerm t) where
  left := h.left.all_abstractTerm h₁ (h.pure.mono Set.inter_subset_left) ht hΓ
  right := h.right.exs_abstractTerm t
  pure := h.pure.abstractTerm hmax
  posRel := by grind
  negRel := by grind

private lemma IsInterpolant.or_left (hφ : φ ⋎ ψ ∈ Γ₁) (h : IsInterpolant F₁ F₂ (Γ₁ + ⦃φ, ψ⦄) Γ₂ χ) :
    IsInterpolant F₁ F₂ Γ₁ Γ₂ χ where
  left := by
    have : LK.Derivable (Γ₁ + ⦃χ⦄ + ⦃φ ⋎ ψ⦄) := .or <| h.left.of_subset (by grind);
    exact this.of_subset (by grind);
  right := h.right
  pure := h.pure
  posRel := by grind
  negRel := by grind

private lemma IsInterpolant.and_left (hφ : φ ⋏ ψ ∈ Γ₁) (h₁ : IsInterpolant F₁ F₂ (Γ₁ + ⦃φ⦄) Γ₂ χ₁)
    (h₂ : IsInterpolant F₁ F₂ (Γ₁ + ⦃ψ⦄) Γ₂ χ₂) : IsInterpolant F₁ F₂ Γ₁ Γ₂ (χ₁ ⋎ χ₂) where
  left := by
    have : LK.Derivable (Γ₁ + ⦃χ₁, χ₂⦄ + ⦃φ ⋏ ψ⦄) :=
      .and (h₁.left.of_subset (by grind)) (h₂.left.of_subset (by grind));
    exact .or <| this.of_subset (by grind);
  right := by simpa using h₁.right.and h₂.right
  pure := ⟨h₁.pure, h₂.pure⟩
  posRel := by grind
  negRel := by grind

private lemma IsInterpolant.exs_left {φ : Semiproposition L 1} (hφ : ∃¹ φ ∈ Γ₁)
    (h : IsInterpolant F₁ F₂ (Γ₁ + ⦃φ/[t]⦄) Γ₂ χ) : IsInterpolant F₁ F₂ Γ₁ Γ₂ χ where
  left := by
    have : LK.Derivable (Γ₁ + ⦃χ⦄ + ⦃∃¹ φ⦄) := .exs t <| h.left.of_subset (by grind);
    exact this.of_subset (by grind);
  right := h.right
  pure := h.pure
  posRel := by grind
  negRel := by grind

section

variable (F₁ F₂ V₁ V₂) [DecidablePred (· ∈ F₁)] [DecidablePred (· ∈ F₂)]
  [DecidablePred (· ∈ V₁)] [DecidablePred (· ∈ V₂)]

def abstractForeign (P : SyntacticTerm L → Prop) [DecidablePred P] (φ : Proposition L) :
    Proposition L :=
  match _h : (φ.subterms.filter fun t ↦ t.Foreign (F₁ ∩ F₂) (V₁ ∩ V₂) ∧ P t).argmax
    (·.complexity) with
  | none => φ
  | some t =>
    abstractForeign P (if t.Foreign F₁ V₁ then ∀¹ φ.abstractTerm t else ∃¹ φ.abstractTerm t)
termination_by φ.subterms.toFinset.card
decreasing_by
  have ht : φ.Occurs t := by simpa using (List.mem_filter.mp (List.argmax_mem _h)).1;
  split <;> exact Finset.card_lt_card
    ⟨fun s hs ↦ by simpa using (Semiformula.occurs_abstractTerm (by simpa using hs)).1,
      fun h ↦ (Semiformula.occurs_abstractTerm (by simpa using h (by simpa using ht))).2 (by simp)⟩

end

def interpolantOf (F₁ F₂ : Set (Σ k, L.Func k)) [DecidablePred (· ∈ F₁)] [DecidablePred (· ∈ F₂)]
    (Γ₁ Γ₂ : LK.Sequent L) : {Δ : LK.Sequent L} → ⊢ᴸᴷ¹ Δ → Proposition L
  | _, .identity r v =>
    if .rel r v ∈ Γ₁ then if .nrel r v ∈ Γ₁ then ⊥ else .nrel r v
    else if .nrel r v ∈ Γ₂ then ⊤ else .rel r v
  | _, .verum => if ⊤ ∈ Γ₁ then ⊥ else ⊤
  | _, .or (φ := φ) (ψ := ψ) d =>
    if φ ⋎ ψ ∈ Γ₁ then interpolantOf F₁ F₂ (Γ₁ + ⦃φ, ψ⦄) Γ₂ d
    else ∼interpolantOf F₂ F₁ (Γ₂ + ⦃φ, ψ⦄) Γ₁ d
  | _, .and (φ := φ) (ψ := ψ) d₁ d₂ =>
    if φ ⋏ ψ ∈ Γ₁ then interpolantOf F₁ F₂ (Γ₁ + ⦃φ⦄) Γ₂ d₁ ⋎ interpolantOf F₁ F₂ (Γ₁ + ⦃ψ⦄) Γ₂ d₂
    else ∼(interpolantOf F₂ F₁ (Γ₂ + ⦃φ⦄) Γ₁ d₁ ⋎ interpolantOf F₂ F₁ (Γ₂ + ⦃ψ⦄) Γ₁ d₂)
  | _, .all (φ := φ) d =>
    if ∀¹ φ ∈ Γ₁ then
      Rew.rewriteMap Nat.pred ▹ abstractForeign F₁ F₂ Set.univ ∅ (·.FVar? 0)
        (interpolantOf F₁ F₂ (Γ₁⁺ + ⦃φ.free⦄) Γ₂⁺ d)
    else
      ∼(Rew.rewriteMap Nat.pred ▹ abstractForeign F₂ F₁ Set.univ ∅ (·.FVar? 0)
        (interpolantOf F₂ F₁ (Γ₂⁺ + ⦃φ.free⦄) Γ₁⁺ d))
  | _, .exs (φ := φ) (t := t) d =>
    if ∃¹ φ ∈ Γ₁ then interpolantOf F₁ F₂ (Γ₁ + ⦃φ/[t]⦄) Γ₂ d
    else ∼interpolantOf F₂ F₁ (Γ₂ + ⦃φ/[t]⦄) Γ₁ d
  | _, .contraction d | _, .weakening d => interpolantOf F₁ F₂ Γ₁ Γ₂ d
  | _, .cut _ _ => ⊥

section

variable [DecidablePred (· ∈ F₁)] [DecidablePred (· ∈ F₂)]

section

variable [DecidablePred (· ∈ V₁)] [DecidablePred (· ∈ V₂)] {P : SyntacticTerm L → Prop}
  [DecidablePred P]

lemma not_of_occurs_abstractForeign (h : (abstractForeign F₁ F₂ V₁ V₂ P φ).Occurs t)
    (ht : t.Foreign (F₁ ∩ F₂) (V₁ ∩ V₂)) : ¬P t := by
  fun_induction LK.abstractForeign F₁ F₂ V₁ V₂ P φ with
  | case1 φ hn =>
    have : ∀ t, φ.Occurs t → t.Foreign (F₁ ∩ F₂) (V₁ ∩ V₂) → ¬P t := by
      simpa [List.argmax_eq_none, List.filter_eq_nil_iff] using hn;
    exact this t h ht;
  | case2 φ t ht ih => exact ih h;

lemma IsInterpolant.abstractForeign (hP : ∀ s t : SyntacticTerm L, s.Occurs t → P t → P s)
    (h₁ : ∀ φ ∈ Γ₁, φ.Pure F₁) (h₂ : ∀ φ ∈ Γ₂, φ.Pure F₂) (h : IsInterpolant F₁ F₂ Γ₁ Γ₂ χ)
    (hV₁ : ∀ t, χ.Occurs t → P t → t.Foreign F₁ V₁ → ∀ φ ∈ Γ₁, ¬φ.Occurs t)
    (hV₂ : ∀ t, χ.Occurs t → P t → t.Foreign F₂ V₂ → ∀ φ ∈ Γ₂, ¬φ.Occurs t) :
    IsInterpolant F₁ F₂ Γ₁ Γ₂ (abstractForeign F₁ F₂ V₁ V₂ P χ) := by
  fun_induction LK.abstractForeign F₁ F₂ V₁ V₂ P χ with
  | case1 χ hn => exact h;
  | case2 χ t ht ih =>
    obtain ⟨hto, htf, htp⟩ : χ.Occurs t ∧ t.Foreign (F₁ ∩ F₂) (V₁ ∩ V₂) ∧ P t := by
      simpa using List.argmax_mem ht;
    have hmax : ∀ s, χ.Occurs s → s.Foreign (F₁ ∩ F₂) (V₁ ∩ V₂) → s ≠ t → ¬s.Occurs t := by
      intro s hs hf hne hst;
      exact (hst.complexity_lt hne).not_ge <|
        List.le_of_mem_argmax (by simpa using ⟨hs, hf, hP s t hst htp⟩) ht;
    refine ih ?_ (by split <;> grind) (by split <;> grind);
    split;
    · exact h.all_abstractTerm h₁ ‹_› (hV₁ t hto htp ‹_›) hmax;
    · simpa using (h.swap.all_abstractTerm (V₁ := V₂) (V₂ := V₁) h₂ (by grind)
        (hV₂ t hto htp (by grind)) (by grind)).swap;

end

private lemma IsInterpolant.abstractEigen {φ : Semiproposition L 1} (hφ : ∀¹ φ ∈ Γ₁)
    (h₁ : ∀ ψ ∈ Γ₁, ψ.Pure F₁) (h₂ : ∀ ψ ∈ Γ₂, ψ.Pure F₂)
    (h : IsInterpolant F₁ F₂ (Γ₁⁺ + ⦃φ.free⦄) Γ₂⁺ χ) :
    IsInterpolant F₁ F₂ Γ₁ Γ₂
      (Rew.rewriteMap Nat.pred ▹ LK.abstractForeign F₁ F₂ Set.univ ∅ (·.FVar? 0) χ) := by
  have h' := h.abstractForeign (V₁ := Set.univ) (V₂ := ∅) (P := (·.FVar? 0))
    (fun _ _ hst ht ↦ hst.fvar? ht) (by grind [Rewriting.shifts]) (by grind [Rewriting.shifts])
    (by grind [Rewriting.shifts, Semiformula.not_occurs_free_of_pure])
    (by grind [Rewriting.shifts]);
  set χ₁ := LK.abstractForeign F₁ F₂ Set.univ ∅ (·.FVar? 0) χ;
  have hθ : Rewriting.shift (Rew.rewriteMap Nat.pred ▹ χ₁) = χ₁ :=
    Semiformula.shift_rewriteMap_pred fun h₀ ↦
      not_of_occurs_abstractForeign (Semiformula.occurs_fvar_iff_fvar?.mpr h₀) (by simp) (by simp);
  constructor;
  · have : LK.Derivable ((Γ₁ + ⦃Rew.rewriteMap Nat.pred ▹ χ₁⦄)⁺ + ⦃φ.free⦄) := by
      simpa [hθ, add_right_comm] using h'.left;
    exact this.all.of_subset (by grind);
  · exact .unshift <| by simpa [hθ] using h'.right;
  · exact h'.pure.rew (by simp) (by simp);
  · grind;
  · grind;

/--
- [Mae60]
- [Tak87]
-/
theorem isInterpolant_interpolantOf {d : ⊢ᴸᴷ¹ Δ} (hd : d.IsCutFree) (h : Δ ⊆ Γ₁ + Γ₂)
    (h₁ : ∀ φ ∈ Γ₁, φ.Pure F₁) (h₂ : ∀ φ ∈ Γ₂, φ.Pure F₂) :
    IsInterpolant F₁ F₂ Γ₁ Γ₂ (interpolantOf F₁ F₂ Γ₁ Γ₂ d) := by
  induction hd generalizing F₁ F₂ Γ₁ Γ₂ with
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
      exact (ih (F₁ := F₂) (F₂ := F₁) (Γ₁ := Γ₂ + ⦃φ, ψ⦄) (Γ₂ := Γ₁)
        (fun x ↦ by have := @h x; grind) (by grind) h₁).or_left hφ₂ |>.swap;
  | @and Γ φ ψ _ _ _ _ ih₁ ih₂ =>
    unfold interpolantOf;
    split_ifs with hφ;
    · exact (ih₁ (fun x ↦ by have := @h x; grind) (by grind) h₂).and_left hφ
        (ih₂ (fun x ↦ by have := @h x; grind) (by grind) h₂);
    · have hφ₂ : φ ⋏ ψ ∈ Γ₂ := by have := @h (φ ⋏ ψ); grind;
      exact (ih₁ (F₁ := F₂) (F₂ := F₁) (Γ₁ := Γ₂ + ⦃φ⦄) (Γ₂ := Γ₁)
        (fun x ↦ by have := @h x; grind) (by grind) h₁).and_left hφ₂
        (ih₂ (F₁ := F₂) (F₂ := F₁) (Γ₁ := Γ₂ + ⦃ψ⦄) (Γ₂ := Γ₁)
          (fun x ↦ by have := @h x; grind) (by grind) h₁) |>.swap;
  | @all Γ φ _ _ ih =>
    have : ∀ y ∈ Γ, y ∈ Γ₁ + Γ₂ := fun y hy ↦ h (by simp [hy]);
    unfold interpolantOf;
    split_ifs with hφ;
    · exact (ih (by grind [Rewriting.shifts]) (by grind [Rewriting.shifts])
        (by grind [Rewriting.shifts])).abstractEigen hφ h₁ h₂;
    · have hφ₂ : ∀¹ φ ∈ Γ₂ := by have := @h (∀¹ φ); grind;
      exact (ih (F₁ := F₂) (F₂ := F₁) (Γ₁ := Γ₂⁺ + ⦃φ.free⦄) (Γ₂ := Γ₁⁺)
        (by grind [Rewriting.shifts]) (by grind [Rewriting.shifts])
        (by grind [Rewriting.shifts])).abstractEigen hφ₂ h₂ h₁ |>.swap;
  | @exs Γ φ t _ _ ih =>
    unfold interpolantOf;
    split_ifs with hφ;
    · exact (ih (fun x ↦ by have := @h x; grind) (by grind) h₂).exs_left hφ;
    · have hφ₂ : ∃¹ φ ∈ Γ₂ := by have := @h (∃¹ φ); grind;
      exact (ih (F₁ := F₂) (F₂ := F₁) (Γ₁ := Γ₂ + ⦃φ/[t]⦄) (Γ₂ := Γ₁)
        (fun x ↦ by have := @h x; grind) (by grind) h₁).exs_left hφ₂ |>.swap;
  | contraction _ ih | weakening _ ih => exact ih (fun x hx ↦ h (by simp_all)) h₁ h₂;

end

variable {φ ψ : Proposition L} (h : 𝐋𝐊¹ ⊢ φ 🡒 ψ)

/--
- [Lyn59]
-/
noncomputable def interpolant : Proposition L :=
  abstractForeign {f | f ∈ φ.functionSymbols} {f | f ∈ ψ.functionSymbols}
    {x | φ.FVar? x} {x | ψ.FVar? x} (fun _ ↦ True) <|
    interpolantOf {f | f ∈ φ.functionSymbols} {f | f ∈ ψ.functionSymbols} ⦃∼φ⦄ ⦃ψ⦄
      (Derivation.Canonical.hauptsatz (LK.Proof.provable_imp_iff.mp h).some).val

lemma isInterpolant_interpolant :
    IsInterpolant {f | f ∈ φ.functionSymbols} {f | f ∈ ψ.functionSymbols} ⦃∼φ⦄ ⦃ψ⦄
      (interpolant h) :=
  have h₁ : ∀ χ ∈ (⦃∼φ⦄ : LK.Sequent L), χ.Pure {f | f ∈ φ.functionSymbols} := by
    simpa using Semiformula.pure_of_functionSymbols_subset subset_rfl
  have h₂ : ∀ χ ∈ (⦃ψ⦄ : LK.Sequent L), χ.Pure {f | f ∈ ψ.functionSymbols} := by
    simpa using Semiformula.pure_of_functionSymbols_subset subset_rfl
  (isInterpolant_interpolantOf (Derivation.Canonical.hauptsatz _).property
    (by simp) h₁ h₂).abstractForeign (by simp) h₁ h₂
    (fun _ _ _ ht ↦ by
      simpa using Semiformula.not_occurs_of_foreign (φ := ∼φ) (by simp) (by simp) ht)
    (fun _ _ _ ht ↦ by simpa using Semiformula.not_occurs_of_foreign subset_rfl subset_rfl ht)

@[simp] theorem provable_imp_interpolant : 𝐋𝐊¹ ⊢ φ 🡒 interpolant h :=
  LK.Proof.provable_imp_iff.mpr (isInterpolant_interpolant h).left

@[simp] theorem provable_interpolant_imp : 𝐋𝐊¹ ⊢ interpolant h 🡒 ψ :=
  LK.Proof.provable_imp_iff.mpr <| by simpa [add_comm] using (isInterpolant_interpolant h).right

theorem freeVariables_interpolant_subset :
    (interpolant h).freeVariables ⊆ φ.freeVariables ∩ ψ.freeVariables := fun x hx ↦ by
  simpa using mt (not_of_occurs_abstractForeign (P := fun _ ↦ True)
    (Semiformula.occurs_fvar_iff_fvar?.mpr hx)) (not_not.mpr trivial)

theorem functionSymbols_interpolant_subset :
    (interpolant h).functionSymbols ⊆ φ.functionSymbols ∩ ψ.functionSymbols := fun _ hf ↦
  Multiset.mem_inter.mpr <| Semiformula.functionSymbols_subset_of_pure
    (isInterpolant_interpolant h).pure
    (fun _ ht hf ↦ not_of_occurs_abstractForeign (P := fun _ ↦ True) ht hf trivial) hf

theorem posRels_interpolant_subset : (interpolant h).posRels ⊆ φ.posRels ∩ ψ.posRels := by
  simpa using (isInterpolant_interpolant h).posRel

theorem negRels_interpolant_subset : (interpolant h).negRels ⊆ φ.negRels ∩ ψ.negRels := by
  simpa using (isInterpolant_interpolant h).negRel

end LK

end FFL.FirstOrder

end
