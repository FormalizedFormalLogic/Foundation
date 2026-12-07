module

public import Foundation.FirstOrder.LK.CutFree
public import Foundation.FirstOrder.LK.Hauptsatz
public import Foundation.FirstOrder.LK.Interpolation.Vocabulary
public import Foundation.FirstOrder.LK.Interpolation.Abstract
public import Foundation.FirstOrder.LK.Interpolation.ConstReplace

/-!
# Craig–Lyndon interpolation theorem for `𝐋𝐊¹`
-/

@[expose] public section

namespace FFL.FirstOrder.LK

variable {L : Language} [L.DecidableEq]

/-- `χ` is an interpolant of the sequent `Γ₁, Γ₂` along the split into `Γ₁` and `Γ₂`. -/
structure IsInterpolant (Γ₁ Γ₂ : LK.Sequent L) (χ : Proposition L) : Prop where
  left : LK.Derivable (Γ₁ + ⦃χ⦄)
  right : LK.Derivable (Γ₂ + ⦃∼χ⦄)
  fvar : ↑χ.freeVariables ⊆ Γ₁.fv ∩ Γ₂.fv
  const : ∀ c : L.Func 0, ⟨0, c⟩ ∈ χ.functionSymbols → ⟨0, c⟩ ∈ Γ₁.funcs ∩ Γ₂.funcs
  posRel : χ.posRels ⊆ Γ₁.negRels ∩ Γ₂.posRels
  negRel : χ.negRels ⊆ Γ₁.posRels ∩ Γ₂.negRels

attribute [grind →] IsInterpolant.fvar IsInterpolant.const IsInterpolant.posRel
  IsInterpolant.negRel

variable {Γ Γ₁ Γ₂ Δ : LK.Sequent L} {φ ψ χ : Proposition L}

lemma IsInterpolant.swap (h : IsInterpolant Γ₂ Γ₁ χ) : IsInterpolant Γ₁ Γ₂ (∼χ) where
  left := h.right
  right := by simpa using h.left
  fvar := by simpa [Set.inter_comm] using h.fvar
  const c hc := by simpa [and_comm] using h.const c (by simpa using hc)
  posRel := by simpa [Set.inter_comm] using h.negRel
  negRel := by simpa [Set.inter_comm] using h.posRel

lemma exists_interpolant_of_swap : (∃ χ, IsInterpolant Γ₂ Γ₁ χ) → ∃ χ, IsInterpolant Γ₁ Γ₂ χ :=
  fun ⟨χ, hχ⟩ ↦ ⟨∼χ, hχ.swap⟩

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

private lemma exists_abstract_const (h₁ : LK.Derivable (Γ₁ + ⦃χ⦄)) (h₂ : LK.Derivable (Γ₂ + ⦃∼χ⦄))
    (s : Finset (Σ k, L.Func k)) :
    ∃ χ', LK.Derivable (Γ₁ + ⦃χ'⦄) ∧ LK.Derivable (Γ₂ + ⦃∼χ'⦄) ∧
      χ'.freeVariables ⊆ χ.freeVariables ∧ χ'.functionSymbols ⊆ χ.functionSymbols ∧
      (∀ c : L.Func 0, ⟨0, c⟩ ∈ s → ⟨0, c⟩ ∈ χ'.functionSymbols → ⟨0, c⟩ ∈ Γ₁.funcs) ∧
      χ'.posRels = χ.posRels ∧ χ'.negRels = χ.negRels := by
  induction s using Finset.induction_on with
  | empty => exact ⟨χ, h₁, h₂, subset_rfl, subset_rfl, by simp, rfl, rfl⟩;
  | insert a s _ ih =>
    obtain ⟨χ', hl, hr, hfv, hf, hs, hp, hn⟩ := ih;
    by_cases ha : ∃ c : L.Func 0, a = ⟨0, c⟩ ∧ ⟨0, c⟩ ∉ Γ₁.funcs;
    · obtain ⟨c, rfl, hc⟩ := ha;
      refine ⟨∀¹ χ'.abstractConst c, hl.all_abstractConst hc, hr.exs_abstractConst c,
        ?_, ?_, ?_, ?_, ?_⟩ <;>
        grind [Semiformula.functionSymbols_abstractConst_subset (χ := χ') (c := c)];
    · exact ⟨χ', hl, hr, hfv, hf, by grind, hp, hn⟩;

private lemma exists_interpolant_identity {k} {r : L.Rel k} {v : Fin k → SyntacticTerm L}
    (h : ⦃.rel r v, .nrel r v⦄ ⊆ Γ₁ + Γ₂) : ∃ χ, IsInterpolant Γ₁ Γ₂ χ := by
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
    ?_, fun c hc ↦ ?_, by simp, ?_⟩ <;>
    grind [Sequent.freeVariables_subset_fv h₁, Sequent.freeVariables_subset_fv h₂,
      Sequent.functionSymbols_subset_funcs h₁, Sequent.functionSymbols_subset_funcs h₂];

private lemma exists_interpolant_verum (h : ⦃⊤⦄ ⊆ Γ₁ + Γ₂) : ∃ χ, IsInterpolant Γ₁ Γ₂ χ := by
  wlog h₁ : ⊤ ∈ Γ₁ generalizing Γ₁ Γ₂;
  · exact exists_interpolant_of_swap <| this (by rwa [add_comm]) (by simp_all);
  exact ⟨⊥, .verum (by simp [h₁]), .verum (by simp), by simp, by simp, by simp, by simp⟩;

private lemma exists_interpolant_or
    (ih : ∀ Θ₁ Θ₂ : LK.Sequent L, Γ + ⦃φ, ψ⦄ ⊆ Θ₁ + Θ₂ → ∃ χ, IsInterpolant Θ₁ Θ₂ χ)
    (h : Γ + ⦃φ ⋎ ψ⦄ ⊆ Γ₁ + Γ₂) : ∃ χ, IsInterpolant Γ₁ Γ₂ χ := by
  wlog h₁ : φ ⋎ ψ ∈ Γ₁ generalizing Γ₁ Γ₂;
  · exact exists_interpolant_of_swap <|
      this (by rwa [add_comm Γ₂]) (by have := h (a := φ ⋎ ψ) (by simp); simp_all);
  obtain ⟨χ, hχ⟩ := ih (Γ₁ + ⦃φ, ψ⦄) Γ₂ fun x ↦ by have := @h x; grind;
  refine ⟨χ, ?_, hχ.right, ?_, fun c hc ↦ ?_, ?_, ?_⟩;
  · have : LK.Derivable (Γ₁ + ⦃χ⦄ + ⦃φ ⋎ ψ⦄) := .or <| hχ.left.of_subset fun _ ↦ by grind;
    exact this.of_subset fun _ ↦ by grind;
  · grind;
  · grind;
  · grind;
  · grind;

private lemma exists_interpolant_and
    (ih₁ : ∀ Θ₁ Θ₂ : LK.Sequent L, Γ + ⦃φ⦄ ⊆ Θ₁ + Θ₂ → ∃ χ, IsInterpolant Θ₁ Θ₂ χ)
    (ih₂ : ∀ Θ₁ Θ₂ : LK.Sequent L, Γ + ⦃ψ⦄ ⊆ Θ₁ + Θ₂ → ∃ χ, IsInterpolant Θ₁ Θ₂ χ)
    (h : Γ + ⦃φ ⋏ ψ⦄ ⊆ Γ₁ + Γ₂) : ∃ χ, IsInterpolant Γ₁ Γ₂ χ := by
  wlog h₁ : φ ⋏ ψ ∈ Γ₁ generalizing Γ₁ Γ₂;
  · exact exists_interpolant_of_swap <|
      this (by rwa [add_comm Γ₂]) (by have := h (a := φ ⋏ ψ) (by simp); simp_all);
  obtain ⟨χ₁, hχ₁⟩ := ih₁ (Γ₁ + ⦃φ⦄) Γ₂ fun x ↦ by have := @h x; grind;
  obtain ⟨χ₂, hχ₂⟩ := ih₂ (Γ₁ + ⦃ψ⦄) Γ₂ fun x ↦ by have := @h x; grind;
  have : LK.Derivable (Γ₁ + ⦃χ₁, χ₂⦄ + ⦃φ ⋏ ψ⦄) :=
    .and (hχ₁.left.of_subset fun _ ↦ by grind) (hχ₂.left.of_subset fun _ ↦ by grind);
  refine ⟨χ₁ ⋎ χ₂, .or (this.of_subset fun _ ↦ by grind),
    by simpa using hχ₁.right.and hχ₂.right, ?_, fun c ↦ ?_, ?_, ?_⟩;
  · grind [Sequent.freeVariables_subset_fv h₁];
  · grind [Sequent.functionSymbols_subset_funcs h₁];
  · grind [Sequent.negRels_subset_negRels h₁];
  · grind [Sequent.posRels_subset_posRels h₁];

section

variable {φ : Semiproposition L 1}

private lemma exists_interpolant_all
    (ih : ∀ Θ₁ Θ₂ : LK.Sequent L, Γ⁺ + ⦃φ.free⦄ ⊆ Θ₁ + Θ₂ → ∃ χ, IsInterpolant Θ₁ Θ₂ χ)
    (h : Γ + ⦃∀¹ φ⦄ ⊆ Γ₁ + Γ₂) : ∃ χ, IsInterpolant Γ₁ Γ₂ χ := by
  wlog h₁ : ∀¹ φ ∈ Γ₁ generalizing Γ₁ Γ₂;
  · exact exists_interpolant_of_swap <|
      this (by rwa [add_comm Γ₂]) (by have := h (a := ∀¹ φ) (by simp); simp_all);
  obtain ⟨χ, hχ⟩ := ih (Γ₁⁺ + ⦃φ.free⦄) Γ₂⁺ fun x ↦ by
    have : ∀ y ∈ Γ, y ∈ Γ₁ + Γ₂ := fun y hy ↦ h (by simp [hy]);
    grind [Rewriting.shifts];
  have h₀ : ¬χ.FVar? 0 := fun h₀ ↦ by simpa using (hχ.fvar h₀).2;
  have hχ' := Semiformula.shift_rewriteMap_pred h₀;
  refine ⟨Rew.rewriteMap Nat.pred ▹ χ, ?_, .unshift (by simpa [hχ'] using hχ.right),
    fun x hx ↦ ?_, fun c ↦ ?_, ?_, ?_⟩;
  · have : LK.Derivable ((Γ₁ + ⦃Rew.rewriteMap Nat.pred ▹ χ⦄)⁺ + ⦃φ.free⦄) := by
      simpa [hχ'] using hχ.left.of_subset fun _ ↦ by grind;
    exact this.all.of_subset fun _ ↦ by grind;
  · obtain ⟨y, hy, rfl⟩ := (Semiformula.fvar?_rewriteMap _ _ _).mp hx;
    obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := y) (by rintro rfl; exact h₀ hy);
    change x ∈ _;
    grind [hχ.fvar hy, Sequent.freeVariables_subset_fv h₁];
  · grind [Sequent.functionSymbols_subset_funcs h₁];
  · grind [Sequent.negRels_subset_negRels h₁];
  · grind [Sequent.posRels_subset_posRels h₁];

private lemma exists_interpolant_exs {t : SyntacticTerm L}
    (ih : ∀ Θ₁ Θ₂ : LK.Sequent L, Γ + ⦃φ/[t]⦄ ⊆ Θ₁ + Θ₂ → ∃ χ, IsInterpolant Θ₁ Θ₂ χ)
    (h : Γ + ⦃∃¹ φ⦄ ⊆ Γ₁ + Γ₂) : ∃ χ, IsInterpolant Γ₁ Γ₂ χ := by
  wlog h₁ : ∃¹ φ ∈ Γ₁ generalizing Γ₁ Γ₂;
  · exact exists_interpolant_of_swap <|
      this (by rwa [add_comm Γ₂]) (by have := h (a := ∃¹ φ) (by simp); simp_all);
  obtain ⟨χ₀, hχ₀⟩ := ih (Γ₁ + ⦃φ/[t]⦄) Γ₂ fun x ↦ by have := @h x; grind;
  have : LK.Derivable (Γ₁ + ⦃χ₀⦄ + ⦃∃¹ φ⦄) := .exs t <| hχ₀.left.of_subset fun _ ↦ by grind;
  obtain ⟨χ₁, hl₁, hr₁, hfv₁, hx₁, hf₁, hp₁, hn₁⟩ :=
    exists_abstract_fvar (Γ₁ := Γ₁) (this.of_subset fun _ ↦ by grind) hχ₀.right t.freeVariables;
  obtain ⟨χ, hl, hr, hfv, hf, hc, hp, hn⟩ := exists_abstract_const hl₁ hr₁ t.symbols;
  refine ⟨χ, hl, hr, fun x hx ↦ ?_, fun c hc' ↦ ?_, ?_, ?_⟩;
  · grind [hχ₀.fvar (hfv₁ (hfv hx)), hx₁ x, Sequent.freeVariables_subset_fv h₁];
  · have := hc c;
    grind [hχ₀.const c (hf₁ (hf hc')), Sequent.functionSymbols_subset_funcs h₁,
      Semiformula.functionSymbols_subst_subset φ t];
  · grind [hχ₀.posRel, Sequent.negRels_subset_negRels h₁];
  · grind [hχ₀.negRel, Sequent.posRels_subset_posRels h₁];

end

/--
- [Mae60]
- [Tak87]
-/
theorem exists_interpolant_of_isCutFree {d : ⊢ᴸᴷ¹ Δ} (hd : d.IsCutFree)
    (h : Δ ⊆ Γ₁ + Γ₂) : ∃ χ, IsInterpolant Γ₁ Γ₂ χ := by
  induction hd generalizing Γ₁ Γ₂ with
  | identity => exact exists_interpolant_identity h;
  | verum => exact exists_interpolant_verum h;
  | or _ ih => exact exists_interpolant_or (fun _ _ ↦ ih) h;
  | and _ _ ih₁ ih₂ => exact exists_interpolant_and (fun _ _ ↦ ih₁) (fun _ _ ↦ ih₂) h;
  | all _ ih => exact exists_interpolant_all (fun _ _ ↦ ih) h;
  | exs _ _ ih => exact exists_interpolant_exs (fun _ _ ↦ ih) h;
  | contraction _ ih => exact ih (fun x hx ↦ h (by simp_all));
  | weakening _ ih => exact ih (fun x hx ↦ h (by simp_all));

theorem exists_interpolant (d : ⊢ᴸᴷ¹ Γ₁ + Γ₂) :
    ∃ χ, IsInterpolant Γ₁ Γ₂ χ :=
  exists_interpolant_of_isCutFree (Derivation.Canonical.hauptsatz d).2 fun _ h ↦ h

/--
- [Lyn59]
-/
theorem craig_lyndon_interpolation (h : 𝐋𝐊¹ ⊢ φ 🡒 ψ) :
    ∃ χ, 𝐋𝐊¹ ⊢ φ 🡒 χ ∧ 𝐋𝐊¹ ⊢ χ 🡒 ψ ∧
      χ.freeVariables ⊆ φ.freeVariables ∩ ψ.freeVariables ∧
      (∀ c : L.Func 0, ⟨0, c⟩ ∈ χ.functionSymbols →
        ⟨0, c⟩ ∈ φ.functionSymbols ∩ ψ.functionSymbols) ∧
      χ.posRels ⊆ φ.posRels ∩ ψ.posRels ∧ χ.negRels ⊆ φ.negRels ∩ ψ.negRels := by
  have e {φ' ψ' : Proposition L} : 𝐋𝐊¹ ⊢ φ' 🡒 ψ' ↔ LK.Derivable (⦃∼φ'⦄ + ⦃ψ'⦄) :=
    (OneSidedLK.PrincipalEntailment.derivable_iff_provable_disj (Γ := [∼φ', ψ'])).symm;
  obtain ⟨d⟩ := e.mp h;
  obtain ⟨χ, hχ⟩ := exists_interpolant d;
  use χ;
  and_intros;
  · exact e.mpr hχ.left;
  · exact e.mpr <| by simpa [add_comm] using hχ.right;
  · simpa using hχ.fvar;
  · simpa using hχ.const;
  · simpa using hχ.posRel;
  · simpa using hχ.negRel;

theorem craig_lyndon_interpolation_of_isEmpty_func (hL : ∀ k, IsEmpty (L.Func (k + 1)))
    (h : 𝐋𝐊¹ ⊢ φ 🡒 ψ) :
    ∃ χ, 𝐋𝐊¹ ⊢ φ 🡒 χ ∧ 𝐋𝐊¹ ⊢ χ 🡒 ψ ∧
      χ.freeVariables ⊆ φ.freeVariables ∩ ψ.freeVariables ∧
      χ.functionSymbols ⊆ φ.functionSymbols ∩ ψ.functionSymbols ∧
      χ.posRels ⊆ φ.posRels ∩ ψ.posRels ∧ χ.negRels ⊆ φ.negRels ∩ ψ.negRels := by
  obtain ⟨χ, h₁, h₂, hv, hc, hp, hn⟩ := craig_lyndon_interpolation h;
  exact ⟨χ, h₁, h₂, hv, fun | ⟨0, f⟩, hf => hc f hf | ⟨k + 1, f⟩, _ => (hL k).elim f, hp, hn⟩;

end FFL.FirstOrder.LK

end
