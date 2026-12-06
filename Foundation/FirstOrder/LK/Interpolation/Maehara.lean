module

public import Foundation.FirstOrder.LK.CutFree
public import Foundation.FirstOrder.LK.Interpolation.Vocabulary
public import Foundation.FirstOrder.LK.Interpolation.Abstract
public import Foundation.FirstOrder.LK.Interpolation.ConstReplace

/-!
# Maehara's method for `𝐋𝐊¹`

Every split of the end sequent of a cut-free derivation of `𝐋𝐊¹` has a Craig–Lyndon interpolant.
-/

@[expose] public section

namespace FFL.FirstOrder.LK

variable {L : Language} [L.DecidableEq]

/-- `C` is an interpolant of the sequent `Γ₁, Γ₂` along the split into `Γ₁` and `Γ₂`. -/
structure IsInterpolant (Γ₁ Γ₂ : LK.Sequent L) (C : Proposition L) : Prop where
  left : LK.Derivable (Γ₁ + ⦃C⦄)
  right : LK.Derivable (Γ₂ + ⦃∼C⦄)
  fvar : ↑C.freeVariables ⊆ Γ₁.fv ∩ Γ₂.fv
  const : ∀ c : L.Func 0, ⟨0, c⟩ ∈ C.functionSymbols → ⟨0, c⟩ ∈ Γ₁.funcs ∩ Γ₂.funcs
  posRel : C.posRels ⊆ Γ₁.negRels ∩ Γ₂.posRels
  negRel : C.negRels ⊆ Γ₁.posRels ∩ Γ₂.negRels

variable {Γ Γ₁ Γ₂ : LK.Sequent L} {C : Proposition L}

lemma IsInterpolant.swap (h : IsInterpolant Γ₂ Γ₁ C) : IsInterpolant Γ₁ Γ₂ (∼C) where
  left := h.right
  right := by simpa using h.left
  fvar := by simpa [Set.inter_comm] using h.fvar
  const c hc := by simpa [and_comm] using h.const c (by simpa using hc)
  posRel := by simpa [Set.inter_comm] using h.negRel
  negRel := by simpa [Set.inter_comm] using h.posRel

lemma exists_interpolant_of_swap (h : ∃ C, IsInterpolant Γ₂ Γ₁ C) :
    ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  obtain ⟨C, hC⟩ := h
  exact ⟨∼C, hC.swap⟩

lemma exists_abstract_fvar (h₁ : LK.Derivable (Γ₁ + ⦃C⦄)) (h₂ : LK.Derivable (Γ₂ + ⦃∼C⦄))
    (s : Finset ℕ) :
    ∃ C', LK.Derivable (Γ₁ + ⦃C'⦄) ∧ LK.Derivable (Γ₂ + ⦃∼C'⦄) ∧
      C'.freeVariables ⊆ C.freeVariables ∧ (∀ x ∈ s, C'.FVar? x → x ∈ Γ₁.fv) ∧
      C'.functionSymbols ⊆ C.functionSymbols ∧ C'.posRels = C.posRels ∧
      C'.negRels = C.negRels := by
  induction s using Finset.induction_on with
  | empty => exact ⟨C, h₁, h₂, subset_rfl, by simp, subset_rfl, rfl, rfl⟩;
  | insert x s _ ih =>
    obtain ⟨C', hl, hr, hfv, hs, hf, hp, hn⟩ := ih;
    by_cases hx : x ∈ Γ₁.fv;
    · exact ⟨C', hl, hr, hfv, by grind, hf, hp, hn⟩;
    refine ⟨∀¹ C'.abstract x, hl.all_abstract hx, hr.exs_abstract x,
      fun y hy ↦ hfv (Semiformula.fvar?_of_fvar?_abstract hy), fun y hy hy' ↦ ?_,
      by simpa using hf, by simpa using hp, by simpa using hn⟩;
    rcases Finset.mem_insert.mp hy with rfl | hy;
    · exact absurd hy' Semiformula.not_fvar?_abstract;
    · exact hs y hy (Semiformula.fvar?_of_fvar?_abstract hy');

lemma exists_abstract_const (h₁ : LK.Derivable (Γ₁ + ⦃C⦄)) (h₂ : LK.Derivable (Γ₂ + ⦃∼C⦄))
    (s : Finset (Σ k, L.Func k)) :
    ∃ C', LK.Derivable (Γ₁ + ⦃C'⦄) ∧ LK.Derivable (Γ₂ + ⦃∼C'⦄) ∧
      C'.freeVariables ⊆ C.freeVariables ∧ C'.functionSymbols ⊆ C.functionSymbols ∧
      (∀ c : L.Func 0, ⟨0, c⟩ ∈ s → ⟨0, c⟩ ∈ C'.functionSymbols → ⟨0, c⟩ ∈ Γ₁.funcs) ∧
      C'.posRels = C.posRels ∧ C'.negRels = C.negRels := by
  induction s using Finset.induction_on with
  | empty => exact ⟨C, h₁, h₂, subset_rfl, subset_rfl, by simp, rfl, rfl⟩;
  | insert a s _ ih =>
    obtain ⟨C', hl, hr, hfv, hf, hs, hp, hn⟩ := ih;
    by_cases ha : ∃ c : L.Func 0, a = ⟨0, c⟩ ∧ ⟨0, c⟩ ∉ Γ₁.funcs;
    · obtain ⟨c, rfl, hc⟩ := ha;
      refine ⟨∀¹ C'.abstractConst c, hl.all_abstractConst hc, hr.exs_abstractConst c,
        fun y hy ↦ hfv (Semiformula.fvar?_of_fvar?_abstractConst hy),
        (Semiformula.functionSymbols_abstractConst_subset.trans Finset.sdiff_subset).trans hf,
        fun d hd hd' ↦ ?_, by simpa using hp, by simpa using hn⟩;
      have := Semiformula.functionSymbols_abstractConst_subset hd';
      rcases Finset.mem_insert.mp hd with hd | hd;
      · simp [hd] at this;
      · exact hs d hd (Finset.mem_sdiff.mp this).1;
    · refine ⟨C', hl, hr, hfv, hf, fun d hd hd' ↦ ?_, hp, hn⟩;
      rcases Finset.mem_insert.mp hd with hd | hd;
      · by_contra h;
        exact ha ⟨d, hd.symm, h⟩;
      · exact hs d hd hd';

private lemma IsInterpolant.of_add_left {Θ : LK.Sequent L} (h : IsInterpolant (Γ₁ + Θ) Γ₂ C)
    (hd : LK.Derivable (Γ₁ + ⦃C⦄)) (hfv : Θ.fv ⊆ Γ₁.fv) (hf : Θ.funcs ⊆ Γ₁.funcs)
    (hp : Θ.posRels ⊆ Γ₁.posRels) (hn : Θ.negRels ⊆ Γ₁.negRels) : IsInterpolant Γ₁ Γ₂ C where
  left := hd
  right := h.right
  fvar := h.fvar.trans <| Set.inter_subset_inter_left _ <| by simpa using hfv
  const c hc := by
    obtain ⟨h₁, h₂⟩ := h.const c hc;
    rw [Sequent.funcs_add] at h₁;
    exact ⟨h₁.elim id (hf ·), h₂⟩;
  posRel := h.posRel.trans <| Set.inter_subset_inter_left _ <| by simpa using hn
  negRel := h.negRel.trans <| Set.inter_subset_inter_left _ <| by simpa using hp

private lemma exists_interpolant_identity {k} {r : L.Rel k} {v : Fin k → SyntacticTerm L}
    (h : ⦃.rel r v, .nrel r v⦄ ⊆ Γ₁ + Γ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  have hr : .rel r v ∈ Γ₁ + Γ₂ := h (by simp);
  have hn : .nrel r v ∈ Γ₁ + Γ₂ := h (by simp);
  clear h;
  wlog h₁ : .rel r v ∈ Γ₁ generalizing Γ₁ Γ₂;
  · exact exists_interpolant_of_swap <| this (by rwa [add_comm]) (by rwa [add_comm]) (by simp_all);
  by_cases h₂ : .nrel r v ∈ Γ₁;
  · exact ⟨⊥, .identity r v (by simp [h₁]) (by simp [h₂]), .verum (by simp), by simp, by simp,
      by simp, by simp⟩;
  replace h₂ : .nrel r v ∈ Γ₂ := by simp_all;
  refine ⟨.nrel r v, .identity r v (by simp [h₁]) (by simp), .identity r v (by simp) (by simp [h₂]),
    Set.subset_inter ?_ (Sequent.freeVariables_subset_fv h₂), fun c hc ↦
    ⟨?_, Sequent.functionSymbols_subset_funcs h₂ hc⟩, by simp, ?_⟩;
  · exact Sequent.freeVariables_subset_fv (φ := .rel r v) h₁;
  · exact Sequent.functionSymbols_subset_funcs (φ := .rel r v) h₁ hc;
  · simpa using ⟨⟨_, h₁, by simp⟩, ⟨_, h₂, by simp⟩⟩;

private lemma exists_interpolant_verum (h : ⦃⊤⦄ ⊆ Γ₁ + Γ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  wlog h₁ : ⊤ ∈ Γ₁ generalizing Γ₁ Γ₂;
  · exact exists_interpolant_of_swap <| this (by rwa [add_comm]) (by simp_all);
  exact ⟨⊥, .verum (by simp [h₁]), .verum (by simp), by simp, by simp, by simp, by simp⟩;

private lemma exists_interpolant_or {φ ψ : Proposition L}
    (ih : ∀ Θ₁ Θ₂ : LK.Sequent L, Γ + ⦃φ, ψ⦄ ⊆ Θ₁ + Θ₂ → ∃ C, IsInterpolant Θ₁ Θ₂ C)
    (h : Γ + ⦃φ ⋎ ψ⦄ ⊆ Γ₁ + Γ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  wlog h₁ : φ ⋎ ψ ∈ Γ₁ generalizing Γ₁ Γ₂;
  · exact exists_interpolant_of_swap <|
      this (by rwa [add_comm Γ₂]) (by have := h (a := φ ⋎ ψ) (by simp); simp_all);
  obtain ⟨C, hC⟩ := ih (Γ₁ + ⦃φ, ψ⦄) Γ₂ fun x hx ↦ by have := @h x; simp at hx this ⊢; grind;
  refine ⟨C, hC.of_add_left ?_ ?_ ?_ ?_ ?_⟩;
  · have : LK.Derivable (Γ₁ + ⦃C⦄ + ⦃φ ⋎ ψ⦄) := .or <| hC.left.of_subset fun _ ↦ by simp; tauto;
    exact this.of_subset fun _ ↦ by simp; grind;
  · simpa using Sequent.freeVariables_subset_fv h₁;
  · simpa using Sequent.functionSymbols_subset_funcs h₁;
  · simpa using Sequent.posRels_subset_posRels h₁;
  · simpa using Sequent.negRels_subset_negRels h₁;

private lemma exists_interpolant_and {φ ψ : Proposition L}
    (ih₁ : ∀ Θ₁ Θ₂ : LK.Sequent L, Γ + ⦃φ⦄ ⊆ Θ₁ + Θ₂ → ∃ C, IsInterpolant Θ₁ Θ₂ C)
    (ih₂ : ∀ Θ₁ Θ₂ : LK.Sequent L, Γ + ⦃ψ⦄ ⊆ Θ₁ + Θ₂ → ∃ C, IsInterpolant Θ₁ Θ₂ C)
    (h : Γ + ⦃φ ⋏ ψ⦄ ⊆ Γ₁ + Γ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  wlog h₁ : φ ⋏ ψ ∈ Γ₁ generalizing Γ₁ Γ₂;
  · exact exists_interpolant_of_swap <|
      this (by rwa [add_comm Γ₂]) (by have := h (a := φ ⋏ ψ) (by simp); simp_all);
  obtain ⟨C₁, hC₁⟩ := ih₁ (Γ₁ + ⦃φ⦄) Γ₂ fun x hx ↦ by have := @h x; simp at hx this ⊢; grind;
  obtain ⟨C₂, hC₂⟩ := ih₂ (Γ₁ + ⦃ψ⦄) Γ₂ fun x hx ↦ by have := @h x; simp at hx this ⊢; grind;
  have : LK.Derivable (Γ₁ + ⦃C₁, C₂⦄ + ⦃φ ⋏ ψ⦄) :=
    .and (hC₁.left.of_subset fun _ ↦ by simp; tauto) (hC₂.left.of_subset fun _ ↦ by simp; tauto);
  refine ⟨C₁ ⋎ C₂, .or (this.of_subset fun _ ↦ by simp; grind),
    by simpa using hC₁.right.and hC₂.right, ?_, fun c ↦ ?_, ?_, ?_⟩;
  · have := hC₁.fvar; have := hC₂.fvar; have := Sequent.freeVariables_subset_fv h₁;
    simp [Set.subset_def, -Sequent.mem_fv] at *; grind;
  · have := hC₁.const c; have := hC₂.const c; have := Sequent.functionSymbols_subset_funcs h₁;
    simp [Set.subset_def, -Sequent.mem_funcs] at *; grind;
  · have := hC₁.posRel; have := hC₂.posRel; have := Sequent.negRels_subset_negRels h₁;
    simp [Set.subset_def, -Sequent.mem_negRels, -Sequent.mem_posRels] at *; grind;
  · have := hC₁.negRel; have := hC₂.negRel; have := Sequent.posRels_subset_posRels h₁;
    simp [Set.subset_def, -Sequent.mem_negRels, -Sequent.mem_posRels] at *; grind;

private lemma exists_interpolant_all {φ : Semiproposition L 1}
    (ih : ∀ Θ₁ Θ₂ : LK.Sequent L, Γ⁺ + ⦃φ.free⦄ ⊆ Θ₁ + Θ₂ → ∃ C, IsInterpolant Θ₁ Θ₂ C)
    (h : Γ + ⦃∀¹ φ⦄ ⊆ Γ₁ + Γ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  wlog h₁ : ∀¹ φ ∈ Γ₁ generalizing Γ₁ Γ₂;
  · exact exists_interpolant_of_swap <|
      this (by rwa [add_comm Γ₂]) (by have := h (a := ∀¹ φ) (by simp); simp_all);
  obtain ⟨C, hC⟩ := ih (Γ₁⁺ + ⦃φ.free⦄) Γ₂⁺ fun x hx ↦ by
    have : ∀ y ∈ Γ, y ∈ Γ₁ + Γ₂ := fun y hy ↦ h (by simp [hy]);
    simp [Rewriting.shifts] at hx this ⊢; grind;
  have h₀ : ¬C.FVar? 0 := fun h₀ ↦ by simpa using (hC.fvar h₀).2;
  have hC' := Semiformula.shift_rewriteMap_pred h₀;
  refine ⟨Rew.rewriteMap Nat.pred ▹ C, ?_, .unshift (by simpa [hC'] using hC.right),
    fun x hx ↦ ?_, fun c ↦ ?_, ?_, ?_⟩;
  · have : LK.Derivable ((Γ₁ + ⦃Rew.rewriteMap Nat.pred ▹ C⦄)⁺ + ⦃φ.free⦄) := by
      simpa [hC'] using hC.left.of_subset fun _ ↦ by simp; tauto;
    exact this.all.of_subset fun _ ↦ by simp; grind;
  · obtain ⟨y, hy, rfl⟩ := (Semiformula.fvar?_rewriteMap _ _ _).mp hx;
    obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := y) (by rintro rfl; exact h₀ hy);
    have := hC.fvar hy; have := Sequent.freeVariables_subset_fv h₁;
    simp [Set.subset_def, -Sequent.mem_fv] at *; grind;
  · have := hC.const c; have := Sequent.functionSymbols_subset_funcs h₁;
    simp [Set.subset_def, -Sequent.mem_funcs] at *; grind;
  · have := hC.posRel; have := Sequent.negRels_subset_negRels h₁;
    simp [Set.subset_def, -Sequent.mem_negRels, -Sequent.mem_posRels] at *; grind;
  · have := hC.negRel; have := Sequent.posRels_subset_posRels h₁;
    simp [Set.subset_def, -Sequent.mem_negRels, -Sequent.mem_posRels] at *; grind;

private lemma exists_interpolant_exs {φ : Semiproposition L 1} {t : SyntacticTerm L}
    (ih : ∀ Θ₁ Θ₂ : LK.Sequent L, Γ + ⦃φ/[t]⦄ ⊆ Θ₁ + Θ₂ → ∃ C, IsInterpolant Θ₁ Θ₂ C)
    (h : Γ + ⦃∃¹ φ⦄ ⊆ Γ₁ + Γ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  wlog h₁ : ∃¹ φ ∈ Γ₁ generalizing Γ₁ Γ₂;
  · exact exists_interpolant_of_swap <|
      this (by rwa [add_comm Γ₂]) (by have := h (a := ∃¹ φ) (by simp); simp_all);
  obtain ⟨C₀, hC₀⟩ := ih (Γ₁ + ⦃φ/[t]⦄) Γ₂ fun x hx ↦ by have := @h x; simp at hx this ⊢; grind;
  have : LK.Derivable (Γ₁ + ⦃C₀⦄ + ⦃∃¹ φ⦄) := .exs t <| hC₀.left.of_subset fun _ ↦ by simp; tauto;
  obtain ⟨C₁, hl₁, hr₁, hfv₁, hx₁, hf₁, hp₁, hn₁⟩ :=
    exists_abstract_fvar (Γ₁ := Γ₁) (this.of_subset fun _ ↦ by simp; grind) hC₀.right
      t.freeVariables;
  obtain ⟨C, hl, hr, hfv, hf, hc, hp, hn⟩ := exists_abstract_const hl₁ hr₁ t.symbols;
  refine ⟨C, hl, hr, fun x hx ↦ ?_, fun c hc' ↦ ?_, ?_, ?_⟩;
  · have := hC₀.fvar (hfv₁ (hfv hx)); have := hx₁ x; have := Sequent.freeVariables_subset_fv h₁;
    have := @Semiformula.fvar?_of_fvar?_subst _ _ _ _ φ t x;
    simp [Set.subset_def, -Sequent.mem_fv] at *; grind;
  · have := hC₀.const c (hf₁ (hf hc')); have := hc c;
    have := Sequent.functionSymbols_subset_funcs h₁;
    have := Semiformula.functionSymbols_subst_subset φ t;
    simp [Set.subset_def, Finset.subset_iff, -Sequent.mem_funcs] at *; grind;
  · rw [hp, hp₁]; have := hC₀.posRel; have := Sequent.negRels_subset_negRels h₁;
    simp [Set.subset_def, -Sequent.mem_negRels, -Sequent.mem_posRels] at *; grind;
  · rw [hn, hn₁]; have := hC₀.negRel; have := Sequent.posRels_subset_posRels h₁;
    simp [Set.subset_def, -Sequent.mem_negRels, -Sequent.mem_posRels] at *; grind;

/-- Maehara's lemma for cut-free derivations of `𝐋𝐊¹`. -/
theorem exists_interpolant_of_isCutFree {Δ : LK.Sequent L} {d : ⊢ᴸᴷ¹ Δ} (hd : d.IsCutFree)
    (h : Δ ⊆ Γ₁ + Γ₂) : ∃ C, IsInterpolant Γ₁ Γ₂ C := by
  induction hd generalizing Γ₁ Γ₂ with
  | identity => exact exists_interpolant_identity h;
  | verum => exact exists_interpolant_verum h;
  | or _ ih => exact exists_interpolant_or (fun _ _ ↦ ih) h;
  | and _ _ ih₁ ih₂ => exact exists_interpolant_and (fun _ _ ↦ ih₁) (fun _ _ ↦ ih₂) h;
  | all _ ih => exact exists_interpolant_all (fun _ _ ↦ ih) h;
  | exs _ _ ih => exact exists_interpolant_exs (fun _ _ ↦ ih) h;
  | contraction _ ih => exact ih (fun x hx ↦ h (by simp_all));
  | weakening _ ih => exact ih (fun x hx ↦ h (by simp_all));

end FFL.FirstOrder.LK

end
