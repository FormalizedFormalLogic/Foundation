module

public import Foundation.FirstOrder.LK.CutFree
public import Foundation.FirstOrder.LK.Hauptsatz

/-! # Craig–Lyndon interpolation theorem for `𝐋𝐊¹` -/

@[expose] public section

namespace FFL.FirstOrder.LK

variable {L : Language}

attribute [local grind =] Finset.coe_union Finset.mem_coe Finset.subset_iff
  Multiset.mem_atom_iff Multiset.subset_iff Multiset.mem_map

/--
`χ` is an `S₁ ∩ S₂`-pure interpolant of the sequent `Γ₁, Γ₂` along the split into `Γ₁` and `Γ₂`.
-/
structure IsInterpolant (S₁ S₂ : Set (Σ k, L.Func k)) (Γ₁ Γ₂ : LK.Sequent L)
    (χ : Proposition L) : Prop where
  left : LK.Derivable (Γ₁ + ⦃χ⦄)
  right : LK.Derivable (Γ₂ + ⦃∼χ⦄)
  pure : χ.Pure (S₁ ∩ S₂)
  posRel : χ.posRels ⊆ Γ₁.negRels ∩ Γ₂.posRels
  negRel : χ.negRels ⊆ Γ₁.posRels ∩ Γ₂.negRels

attribute [grind →] IsInterpolant.posRel IsInterpolant.negRel

variable {S₁ S₂ : Set (Σ k, L.Func k)} {Γ Γ₁ Γ₂ Δ : LK.Sequent L} {φ ψ χ χ₁ χ₂ : Proposition L}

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
  | empty => exact ⟨χ, h₁, h₂, subset_rfl, by simp, subset_rfl, rfl, rfl⟩;
  | insert x s _ ih =>
    obtain ⟨χ', hl, hr, hfv, hs, hf, hp, hn⟩ := ih;
    by_cases hx : x ∈ Γ₁.fv;
    · exact ⟨χ', hl, hr, hfv, by grind, hf, hp, hn⟩;
    refine ⟨∀¹ χ'.abstract x, hl.all_abstract hx, hr.exs_abstract x, ?_, ?_, ?_, ?_, ?_⟩ <;>
      grind;

lemma IsInterpolant.all_abstractTerm {t : SyntacticTerm L} (h₁ : ∀ φ ∈ Γ₁, φ.Pure S₁)
    (h : IsInterpolant S₁ S₂ Γ₁ Γ₂ χ) (ht : t.Foreign S₁) (hΓ : ∀ φ ∈ Γ₁, ¬φ.Occurs t)
    (hmax : ∀ s, χ.Occurs s → s.Foreign (S₁ ∩ S₂) → s ≠ t → ¬s.Occurs t) :
    IsInterpolant S₁ S₂ Γ₁ Γ₂ (∀¹ χ.abstractTerm t) where
  left := h.left.all_abstractTerm h₁ (h.pure.mono Set.inter_subset_left) ht hΓ
  right := h.right.exs_abstractTerm t
  pure := h.pure.abstractTerm hmax
  posRel := by simpa using h.posRel
  negRel := by simpa using h.negRel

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
  · exact ⟨χ, h, fun t ht hf ↦ ⟨fun hp ↦ hT ⟨t, ht, hf, hp⟩, ht⟩, subset_rfl, rfl, rfl⟩;
  obtain ⟨t, ⟨hto, htf, htp⟩, hmax⟩ := Set.Finite.exists_maximalFor Semiterm.complexity
    {t | χ.Occurs t ∧ t.Foreign (S₁ ∩ S₂) ∧ P t}
    ((Semiformula.finite_occurs χ).subset fun _ h ↦ h.1) hT;
  have hmax' : ∀ s, χ.Occurs s → s.Foreign (S₁ ∩ S₂) → s ≠ t → ¬s.Occurs t := fun s hs hf hne hst ↦
    have := hst.complexity_lt hne;
    absurd (hmax ⟨hs, hf, hP s t hst htp⟩ this.le) (not_le.mpr this);
  have hlt := Semiformula.termSize_abstractTerm_lt htf.termSize_pos hto;
  obtain ⟨χ₁, h', hn', hocc, hfv, hp, hng⟩ : ∃ χ₁, IsInterpolant S₁ S₂ Γ₁ Γ₂ χ₁ ∧ χ₁.termSize < n ∧
      (∀ s, χ₁.Occurs s → χ.Occurs s) ∧ χ₁.freeVariables ⊆ χ.freeVariables ∧
      χ₁.posRels = χ.posRels ∧ χ₁.negRels = χ.negRels := by
    rcases Semiterm.foreign_inter.mp htf with ht | ht;
    · exact ⟨_, h.all_abstractTerm h₁ ht (hS₁ t hto htp ht) hmax', by simpa [← hn] using hlt,
        fun s hs ↦ (Semiformula.occurs_abstractTerm (by simpa using hs)).1,
        fun x hx ↦ Semiformula.fvar?_of_fvar?_abstractTerm (by simpa using hx), by simp, by simp⟩;
    · exact ⟨_, (h.swap.all_abstractTerm h₂ ht (hS₂ t hto htp ht)
        (by simpa [Set.inter_comm] using hmax')).swap, by simpa [← hn] using hlt,
        fun s hs ↦ by simpa using (Semiformula.occurs_abstractTerm (by simpa using hs)).1,
        fun x hx ↦ by simpa using Semiformula.fvar?_of_fvar?_abstractTerm (by simpa using hx),
        by simp, by simp⟩;
  obtain ⟨χ', h'', hocc', hfv', hp', hng'⟩ := ih _ hn' h'
    (fun s hs ↦ hS₁ s (hocc s hs)) (fun s hs ↦ hS₂ s (hocc s hs)) rfl;
  exact ⟨χ', h'', fun s hs hf ↦ ⟨(hocc' s hs hf).1, hocc s (hocc' s hs hf).2⟩,
    hfv'.trans hfv, hp'.trans hp, hng'.trans hng⟩;

lemma IsInterpolant.exists_functionSymbols_subset (hΓ₁ : Γ₁.funcs ⊆ S₁) (hΓ₂ : Γ₂.funcs ⊆ S₂)
    (h : IsInterpolant S₁ S₂ Γ₁ Γ₂ χ) :
    ∃ χ', LK.Derivable (Γ₁ + ⦃χ'⦄) ∧ LK.Derivable (Γ₂ + ⦃∼χ'⦄) ∧
      ↑χ'.freeVariables ⊆ Γ₁.fv ∩ Γ₂.fv ∧ ↑χ'.functionSymbols ⊆ S₁ ∩ S₂ ∧
      χ'.posRels ⊆ Γ₁.negRels ∩ Γ₂.posRels ∧ χ'.negRels ⊆ Γ₁.posRels ∩ Γ₂.negRels := by
  have hS {S : Set (Σ k, L.Func k)} {Γ : LK.Sequent L} (hΓ : Γ.funcs ⊆ S) :
      ∀ t : SyntacticTerm L, t.Foreign S → ∀ φ ∈ Γ, ¬φ.Occurs t := by
    rintro (_ | _ | ⟨f, v⟩) ht φ hφ hocc;
    · simp at ht;
    · simp at ht;
    · exact ht <| hΓ ⟨φ, hφ, hocc.symbols_subset (Semiterm.lang_func f v)⟩;
  obtain ⟨χ₁, h', hocc, -, -, -⟩ := h.exists_abstract_foreign (P := fun _ ↦ True) (by simp)
    (fun φ hφ ↦ Semiformula.pure_of_functionSymbols_subset fun _ hf ↦ hΓ₁ ⟨φ, hφ, hf⟩)
    (fun φ hφ ↦ Semiformula.pure_of_functionSymbols_subset fun _ hf ↦ hΓ₂ ⟨φ, hφ, hf⟩)
    (fun t _ _ ↦ hS hΓ₁ t) (fun t _ _ ↦ hS hΓ₂ t);
  have hf := Semiformula.functionSymbols_subset_of_pure h'.pure fun t ht hf ↦
    (hocc t ht hf).1 trivial;
  obtain ⟨χ₂, hl₂, hr₂, hfv₂, hs₂, hf₂, hp₂, hn₂⟩ :=
    exists_abstract_fvar h'.left h'.right χ₁.freeVariables;
  obtain ⟨χ₃, hl₃, hr₃, hfv₃, hs₃, hf₃, hp₃, hn₃⟩ :=
    exists_abstract_fvar hr₂ (by simpa using hl₂) χ₁.freeVariables;
  use ∼χ₃;
  and_intros;
  · exact hr₃;
  · simpa using hl₃;
  · intro x hx;
    simp only [Semiformula.freeVariables_not, Finset.mem_coe] at hx;
    grind;
  · simpa using (Finset.coe_subset.mpr <| hf₃.trans <| by simpa using hf₂).trans hf;
  · simpa [hn₃, hp₂] using h'.posRel;
  · simpa [hp₃, hn₂] using h'.negRel;

lemma exists_interpolant_identity {k} {r : L.Rel k} {v : Fin k → SyntacticTerm L}
    (h : ⦃.rel r v, .nrel r v⦄ ⊆ Γ₁ + Γ₂) : ∃ χ, IsInterpolant S₁ S₂ Γ₁ Γ₂ χ := by
  have hr : .rel r v ∈ Γ₁ + Γ₂ := h (by simp);
  have hn : .nrel r v ∈ Γ₁ + Γ₂ := h (by simp);
  clear h;
  wlog h₁ : .rel r v ∈ Γ₁ generalizing S₁ S₂ Γ₁ Γ₂;
  · exact exists_interpolant_of_swap <| this (by rwa [add_comm]) (by rwa [add_comm]) (by simp_all);
  by_cases h₂ : .nrel r v ∈ Γ₁;
  · exact ⟨⊥, .identity r v (by simp [h₁]) (by simp [h₂]), .verum (by simp), by simp, by simp,
      by simp⟩;
  replace h₂ : .nrel r v ∈ Γ₂ := by simp_all;
  exact ⟨.nrel r v, .identity r v (by simp [h₁]) (by simp), .identity r v (by simp) (by simp [h₂]),
    by simp, by simp, by grind⟩;

lemma exists_interpolant_verum (h : ⦃⊤⦄ ⊆ Γ₁ + Γ₂) : ∃ χ, IsInterpolant S₁ S₂ Γ₁ Γ₂ χ := by
  wlog h₁ : ⊤ ∈ Γ₁ generalizing S₁ S₂ Γ₁ Γ₂;
  · exact exists_interpolant_of_swap <| this (by rwa [add_comm]) (by simp_all);
  exact ⟨⊥, .verum (by simp [h₁]), .verum (by simp), by simp, by simp, by simp⟩;

lemma IsInterpolant.or_left (hφ : φ ⋎ ψ ∈ Γ₁) (h : IsInterpolant S₁ S₂ (Γ₁ + ⦃φ, ψ⦄) Γ₂ χ) :
    IsInterpolant S₁ S₂ Γ₁ Γ₂ χ where
  left := by
    have : LK.Derivable (Γ₁ + ⦃χ⦄ + ⦃φ ⋎ ψ⦄) := .or <| h.left.of_subset fun _ ↦ by grind;
    exact this.of_subset fun _ ↦ by grind;
  right := h.right
  pure := h.pure
  posRel := by grind
  negRel := by grind

lemma IsInterpolant.and_left (hφ : φ ⋏ ψ ∈ Γ₁) (h₁ : IsInterpolant S₁ S₂ (Γ₁ + ⦃φ⦄) Γ₂ χ₁)
    (h₂ : IsInterpolant S₁ S₂ (Γ₁ + ⦃ψ⦄) Γ₂ χ₂) : IsInterpolant S₁ S₂ Γ₁ Γ₂ (χ₁ ⋎ χ₂) where
  left := by
    have : LK.Derivable (Γ₁ + ⦃χ₁, χ₂⦄ + ⦃φ ⋏ ψ⦄) :=
      .and (h₁.left.of_subset fun _ ↦ by grind) (h₂.left.of_subset fun _ ↦ by grind);
    exact .or (this.of_subset fun _ ↦ by grind);
  right := by simpa using h₁.right.and h₂.right
  pure := ⟨h₁.pure, h₂.pure⟩
  posRel := by grind
  negRel := by grind

section

variable {φ : Semiproposition L 1}

lemma IsInterpolant.exs_left {t : SyntacticTerm L} (hφ : ∃¹ φ ∈ Γ₁)
    (h : IsInterpolant S₁ S₂ (Γ₁ + ⦃φ/[t]⦄) Γ₂ χ) : IsInterpolant S₁ S₂ Γ₁ Γ₂ χ where
  left := by
    have : LK.Derivable (Γ₁ + ⦃χ⦄ + ⦃∃¹ φ⦄) := .exs t <| h.left.of_subset fun _ ↦ by grind;
    exact this.of_subset fun _ ↦ by grind;
  right := h.right
  pure := h.pure
  posRel := by grind [Sequent.negRels_subset_negRels hφ]
  negRel := by grind [Sequent.posRels_subset_posRels hφ]

lemma exists_interpolant_all_left (hφ : ∀¹ φ ∈ Γ₁) (h₁ : ∀ ψ ∈ Γ₁, ψ.Pure S₁)
    (h₂ : ∀ ψ ∈ Γ₂, ψ.Pure S₂) (h : IsInterpolant S₁ S₂ (Γ₁⁺ + ⦃φ.free⦄) Γ₂⁺ χ) :
    ∃ χ', IsInterpolant S₁ S₂ Γ₁ Γ₂ χ' := by
  have hshift {Γ : LK.Sequent L} {t : SyntacticTerm L} (ht : t.FVar? 0) :
      ∀ ψ ∈ Γ⁺, ¬ψ.Occurs t := by
    intro ψ hψ hocc;
    obtain ⟨ψ, -, rfl⟩ := Multiset.mem_map.mp hψ;
    exact Semiformula.not_fvar?_shift_zero ψ (hocc.fvar? ht);
  obtain ⟨χ₁, h', hocc, -, hp, hn⟩ := h.exists_abstract_foreign (P := (·.FVar? 0))
    (fun _ _ hst ht ↦ hst.fvar? ht)
    (fun x hx ↦ by
      have := (h₁ _ hφ).free;
      grind [Rewriting.shifts, Semiformula.Pure.shift])
    (fun x hx ↦ by grind [Rewriting.shifts, Semiformula.Pure.shift])
    (fun t _ h0 hf ψ hψ ↦ by
      rcases Multiset.mem_add.mp hψ with hψ | hψ;
      · exact hshift h0 ψ hψ;
      · rw [Multiset.mem_singleton.mp hψ];
        exact Semiformula.not_occurs_free_of_pure (h₁ _ hφ) hf h0)
    (fun t _ h0 _ ↦ hshift h0);
  have hθ : Rewriting.shift (Rew.rewriteMap Nat.pred ▹ (∃¹ χ₁.abstract 0)) = ∃¹ χ₁.abstract 0 :=
    Semiformula.shift_rewriteMap_pred (by simp);
  use Rew.rewriteMap Nat.pred ▹ (∃¹ χ₁.abstract 0);
  constructor;
  · have := LK.Derivable.exs (φ := χ₁.abstract 0) &0 (by simpa using h'.left);
    have : LK.Derivable ((Γ₁ + ⦃Rew.rewriteMap Nat.pred ▹ (∃¹ χ₁.abstract 0)⦄)⁺ + ⦃φ.free⦄) := by
      rw [Rewriting.shifts_add, Rewriting.shifts_singleton, hθ];
      exact this.of_subset fun _ ↦ by grind;
    exact this.all.of_subset fun _ ↦ by grind;
  · apply LK.Derivable.unshift;
    rw [Rewriting.shifts_add, Rewriting.shifts_singleton, LogicalConnective.HomClass.map_neg, hθ];
    simpa using h'.right.all_abstract (x := 0) (by simp);
  · exact Semiformula.Pure.rew (by simp) (by simp) <|
      h'.pure.abstract fun s hs hf ↦ (hocc s hs hf).1;
  · have := Sequent.negRels_subset_negRels hφ;
    simp only [Semiformula.posRels_rew, Semiformula.posRels_exs, Semiformula.posRels_abstract, hp];
    grind;
  · have := Sequent.posRels_subset_posRels hφ;
    simp only [Semiformula.negRels_rew, Semiformula.negRels_exs, Semiformula.negRels_abstract, hn];
    grind;

end

/--
- [Mae60]
- [Tak87]
-/
theorem exists_interpolant_of_isCutFree {d : ⊢ᴸᴷ¹ Δ} (hd : d.IsCutFree) (h : Δ ⊆ Γ₁ + Γ₂)
    (h₁ : ∀ φ ∈ Γ₁, φ.Pure S₁) (h₂ : ∀ φ ∈ Γ₂, φ.Pure S₂) :
    ∃ χ, IsInterpolant S₁ S₂ Γ₁ Γ₂ χ := by
  induction hd generalizing S₁ S₂ Γ₁ Γ₂ with
  | identity => exact exists_interpolant_identity h;
  | verum => exact exists_interpolant_verum h;
  | @or Γ φ ψ _ _ ih =>
    wlog hφ : φ ⋎ ψ ∈ Γ₁ generalizing S₁ S₂ Γ₁ Γ₂;
    · exact exists_interpolant_of_swap <|
        this (by rwa [add_comm Γ₂]) h₂ h₁ (by have := @h (φ ⋎ ψ); grind);
    have h₁' : ∀ x ∈ Γ₁ + ⦃φ, ψ⦄, x.Pure S₁ := fun x hx ↦ by have := h₁ _ hφ; grind;
    obtain ⟨χ, hχ⟩ := ih (fun x ↦ by have := @h x; grind) h₁' h₂;
    exact ⟨χ, hχ.or_left hφ⟩;
  | @and Γ φ ψ _ _ _ _ ih₁ ih₂ =>
    wlog hφ : φ ⋏ ψ ∈ Γ₁ generalizing S₁ S₂ Γ₁ Γ₂;
    · exact exists_interpolant_of_swap <|
        this (by rwa [add_comm Γ₂]) h₂ h₁ (by have := @h (φ ⋏ ψ); grind);
    have hφ₁ : ∀ x ∈ Γ₁ + ⦃φ⦄, x.Pure S₁ := fun x hx ↦ by have := h₁ _ hφ; grind;
    have hψ₁ : ∀ x ∈ Γ₁ + ⦃ψ⦄, x.Pure S₁ := fun x hx ↦ by have := h₁ _ hφ; grind;
    obtain ⟨χ₁, hχ₁⟩ := ih₁ (fun x ↦ by have := @h x; grind) hφ₁ h₂;
    obtain ⟨χ₂, hχ₂⟩ := ih₂ (fun x ↦ by have := @h x; grind) hψ₁ h₂;
    exact ⟨χ₁ ⋎ χ₂, hχ₁.and_left hφ hχ₂⟩;
  | @all Γ φ _ _ ih =>
    wlog hφ : ∀¹ φ ∈ Γ₁ generalizing S₁ S₂ Γ₁ Γ₂;
    · exact exists_interpolant_of_swap <|
        this (by rwa [add_comm Γ₂]) h₂ h₁ (by have := @h (∀¹ φ); grind);
    have h₁' : ∀ x ∈ Γ₁⁺ + ⦃φ.free⦄, x.Pure S₁ := fun x hx ↦ by
      have := (h₁ _ hφ).free;
      grind [Rewriting.shifts, Semiformula.Pure.shift];
    have h₂' : ∀ x ∈ Γ₂⁺, x.Pure S₂ := fun x hx ↦ by
      grind [Rewriting.shifts, Semiformula.Pure.shift];
    obtain ⟨χ, hχ⟩ := ih
      (fun x ↦ by
        have : ∀ y ∈ Γ, y ∈ Γ₁ + Γ₂ := fun y hy ↦ h (by simp [hy]);
        grind [Rewriting.shifts])
      h₁' h₂';
    exact exists_interpolant_all_left hφ h₁ h₂ hχ;
  | @exs Γ φ t _ _ ih =>
    wlog hφ : ∃¹ φ ∈ Γ₁ generalizing S₁ S₂ Γ₁ Γ₂;
    · exact exists_interpolant_of_swap <|
        this (by rwa [add_comm Γ₂]) h₂ h₁ (by have := @h (∃¹ φ); grind);
    have h₁' : ∀ x ∈ Γ₁ + ⦃φ/[t]⦄, x.Pure S₁ := fun x hx ↦ by
      have := (h₁ _ hφ).subst (Semiterm.pure_term t); grind;
    obtain ⟨χ, hχ⟩ := ih (fun x ↦ by have := @h x; grind) h₁' h₂;
    exact ⟨χ, hχ.exs_left hφ⟩;
  | contraction _ ih => exact ih (fun x hx ↦ h (by simp_all)) h₁ h₂;
  | weakening _ ih => exact ih (fun x hx ↦ h (by simp_all)) h₁ h₂;

theorem exists_interpolant (d : ⊢ᴸᴷ¹ Γ₁ + Γ₂) (h₁ : ∀ φ ∈ Γ₁, φ.Pure S₁)
    (h₂ : ∀ φ ∈ Γ₂, φ.Pure S₂) : ∃ χ, IsInterpolant S₁ S₂ Γ₁ Γ₂ χ :=
  exists_interpolant_of_isCutFree (Derivation.Canonical.hauptsatz d).2 (by simp) h₁ h₂

/--
- [Lyn59]
-/
theorem craig_lyndon_interpolation (h : 𝐋𝐊¹ ⊢ φ 🡒 ψ) :
    ∃ χ, 𝐋𝐊¹ ⊢ φ 🡒 χ ∧ 𝐋𝐊¹ ⊢ χ 🡒 ψ ∧
      χ.freeVariables ⊆ φ.freeVariables ∩ ψ.freeVariables ∧
      χ.functionSymbols ⊆ φ.functionSymbols ∩ ψ.functionSymbols ∧
      χ.posRels ⊆ φ.posRels ∩ ψ.posRels ∧ χ.negRels ⊆ φ.negRels ∩ ψ.negRels := by
  have e {φ' ψ' : Proposition L} : 𝐋𝐊¹ ⊢ φ' 🡒 ψ' ↔ LK.Derivable (⦃∼φ'⦄ + ⦃ψ'⦄) :=
    (OneSidedLK.PrincipalEntailment.derivable_iff_provable_disj (Γ := [∼φ', ψ'])).symm;
  obtain ⟨d⟩ := e.mp h;
  obtain ⟨χ, hχ⟩ := exists_interpolant (S₁ := ↑φ.functionSymbols) (S₂ := ↑ψ.functionSymbols) d
    (by simpa using Semiformula.pure_of_functionSymbols_subset (φ := φ) subset_rfl)
    (by simpa using Semiformula.pure_of_functionSymbols_subset (φ := ψ) subset_rfl);
  obtain ⟨χ', hl, hr, hfv, hf, hp, hn⟩ := hχ.exists_functionSymbols_subset (by simp) (by simp);
  use χ';
  and_intros;
  · exact e.mpr hl;
  · exact e.mpr <| by simpa [add_comm] using hr;
  · simpa using hfv;
  · simpa using hf;
  · simpa using hp;
  · simpa using hn;

end FFL.FirstOrder.LK

end
