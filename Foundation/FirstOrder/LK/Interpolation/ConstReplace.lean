module

public import Foundation.FirstOrder.LK.Interpolation.Vocabulary
public import Foundation.FirstOrder.LK.Interpolation.Abstract

/-!
# Replacing a constant in terms, formulas, and derivations of `𝐋𝐊¹`
-/

@[expose] public section

namespace FFL.FirstOrder

variable {L : Language} [L.DecidableEq] {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ : ℕ} {c : L.Func 0}
  {ω ω' : Rew L ξ₁ n₁ ξ₂ n₂} {u₁ : Semiterm L ξ₁ n₁} {u₂ : Semiterm L ξ₂ n₂}

namespace Semiterm

def replaceConst (t : Semiterm L ξ n) (c : L.Func 0) (u : Semiterm L ξ n) : Semiterm L ξ n :=
  match t with
  |       #x => #x
  |       &x => &x
  | func f v =>
    if (⟨_, f⟩ : Σ k, L.Func k) = ⟨0, c⟩ then u else func f fun i ↦ (v i).replaceConst c u

variable {u : Semiterm L ξ n}

@[simp, grind =] lemma replaceConst_bvar (x : Fin n) :
    (#x : Semiterm L ξ n).replaceConst c u = #x := rfl

@[simp, grind =] lemma replaceConst_fvar (x : ξ) :
    (&x : Semiterm L ξ n).replaceConst c u = &x := rfl

@[grind =] lemma replaceConst_func {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) :
    (func f v).replaceConst c u =
      if (⟨k, f⟩ : Σ k, L.Func k) = ⟨0, c⟩ then u else func f fun i ↦ (v i).replaceConst c u :=
  rfl

@[simp, grind =] lemma replaceConst_self (t : Semiterm L ξ n) :
    t.replaceConst c (func c ![]) = t := by
  induction t with
  | bvar | fvar => rfl
  | func f v ih =>
    rw [replaceConst_func];
    split_ifs with h
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h;
      obtain rfl := eq_of_heq h;
      exact congrArg (func _) (funext fun i ↦ i.elim0);
    · exact congrArg (func f) (funext ih);

lemma replaceConst_of_not_mem {t : Semiterm L ξ n} (h : ⟨0, c⟩ ∉ t.symbols) :
    t.replaceConst c u = t := by
  induction t with
  | bvar | fvar => rfl
  | func f v ih =>
    simp only [symbols_func, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      not_or, not_exists] at h;
    simp [replaceConst_func, Ne.symm h.1, fun i ↦ ih i (h.2 i)];

@[grind .] lemma symbols_replaceConst_subset (t : Semiterm L ξ n) :
    (t.replaceConst c u).symbols ⊆ (t.symbols \ {⟨0, c⟩}) ∪ u.symbols := by
  induction t with
  | bvar | fvar => simp
  | func f v ih =>
    rw [replaceConst_func];
    split_ifs with h
    · exact Finset.subset_union_right;
    · intro s hs;
      have := fun i ↦ Finset.subset_iff.mp (ih i) (x := s);
      simp only [symbols_func, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hs this ⊢;
      grind;

@[grind →] lemma fvar?_replaceConst [DecidableEq ξ] {t : Semiterm L ξ n} {x : ξ}
    (h : (t.replaceConst c u).FVar? x) : t.FVar? x ∨ u.FVar? x := by
  induction t with
  | bvar | fvar => simp_all
  | func f v ih =>
    rw [replaceConst_func] at h;
    split_ifs at h
    · simp_all;
    · simp only [fvar?_func] at h ⊢;
      grind;

lemma replaceConst_rew
    (hb : ∀ i, (ω #i).replaceConst c u₂ = ω' #i) (hf : ∀ x, (ω &x).replaceConst c u₂ = ω' &x)
    (hu : ω' u₁ = u₂) (t : Semiterm L ξ₁ n₁) :
    (ω t).replaceConst c u₂ = ω' (t.replaceConst c u₁) := by
  induction t with
  | bvar i => exact hb i
  | fvar x => exact hf x
  | func f v ih =>
    rw [Rew.func, replaceConst_func, replaceConst_func];
    split_ifs
    · exact hu.symm;
    · simp [ih, Function.comp_def];

@[simp, grind =] lemma replaceConst_bShift (t : Semiterm L ξ n) :
    (Rew.bShift t).replaceConst c (Rew.bShift u) = Rew.bShift (t.replaceConst c u) :=
  replaceConst_rew (fun _ ↦ rfl) (fun _ ↦ rfl) rfl t

end Semiterm

namespace Semiformula

def replaceConst : {n : ℕ} → Semiformula L ξ n → L.Func 0 → Semiterm L ξ n → Semiformula L ξ n
  | _,  rel r v, c, u => rel r fun i ↦ (v i).replaceConst c u
  | _, nrel r v, c, u => nrel r fun i ↦ (v i).replaceConst c u
  | _,        ⊤, _, _ => ⊤
  | _,        ⊥, _, _ => ⊥
  | _,    φ ⋏ ψ, c, u => φ.replaceConst c u ⋏ ψ.replaceConst c u
  | _,    φ ⋎ ψ, c, u => φ.replaceConst c u ⋎ ψ.replaceConst c u
  | _,     ∀¹ φ, c, u => ∀¹ φ.replaceConst c (Rew.bShift u)
  | _,     ∃¹ φ, c, u => ∃¹ φ.replaceConst c (Rew.bShift u)

section

variable {u : Semiterm L ξ n} (φ ψ : Semiformula L ξ n) {k : ℕ} (r : L.Rel k)
  (v : Fin k → Semiterm L ξ n)

@[simp, grind =] lemma replaceConst_rel :
    (rel r v).replaceConst c u = rel r fun i ↦ (v i).replaceConst c u := rfl

@[simp, grind =] lemma replaceConst_nrel :
    (nrel r v).replaceConst c u = nrel r fun i ↦ (v i).replaceConst c u := rfl

@[simp, grind =] lemma replaceConst_verum : (⊤ : Semiformula L ξ n).replaceConst c u = ⊤ := rfl

@[simp, grind =] lemma replaceConst_falsum : (⊥ : Semiformula L ξ n).replaceConst c u = ⊥ := rfl

@[simp, grind =] lemma replaceConst_and :
    (φ ⋏ ψ).replaceConst c u = φ.replaceConst c u ⋏ ψ.replaceConst c u := rfl

@[simp, grind =] lemma replaceConst_or :
    (φ ⋎ ψ).replaceConst c u = φ.replaceConst c u ⋎ ψ.replaceConst c u := rfl

@[simp, grind =] lemma replaceConst_all (φ : Semiformula L ξ (n + 1)) :
    (∀¹ φ).replaceConst c u = ∀¹ φ.replaceConst c (Rew.bShift u) := rfl

@[simp, grind =] lemma replaceConst_exs (φ : Semiformula L ξ (n + 1)) :
    (∃¹ φ).replaceConst c u = ∃¹ φ.replaceConst c (Rew.bShift u) := rfl

@[simp, grind =] lemma replaceConst_neg : (∼φ).replaceConst c u = ∼φ.replaceConst c u := by
  induction φ using rec' <;> simp [*]

@[simp, grind =] lemma replaceConst_self : φ.replaceConst c (Semiterm.func c ![]) = φ := by
  induction φ using rec' <;> simp [*]

lemma replaceConst_of_not_mem {φ : Semiformula L ξ n} (h : ⟨0, c⟩ ∉ φ.functionSymbols) :
    φ.replaceConst c u = φ := by
  induction φ using rec' <;>
    simp_all [functionSymbols_rel, functionSymbols_nrel, Semiterm.replaceConst_of_not_mem]

@[grind .] lemma functionSymbols_replaceConst_subset :
    (φ.replaceConst c u).functionSymbols ⊆ (φ.functionSymbols \ {⟨0, c⟩}) ∪ u.symbols := by
  induction φ using rec' with
  | hverum | hfalsum => simp
  | hrel r v | hnrel r v =>
    intro s hs;
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hs;
    have := Finset.subset_iff.mp (Semiterm.symbols_replaceConst_subset (u := u) (c := c) (v i)) hi;
    simp only [functionSymbols_rel, functionSymbols_nrel, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at this ⊢;
    grind;
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    simp only [functionSymbols_and, functionSymbols_or, Finset.union_sdiff_distrib];
    exact Finset.union_subset
      (ihφ.trans (Finset.union_subset_union Finset.subset_union_left le_rfl))
      (ihψ.trans (Finset.union_subset_union Finset.subset_union_right le_rfl));
  | hall φ ih | hexs φ ih => simpa using ih (u := Rew.bShift u)

@[grind →] lemma fvar?_replaceConst [DecidableEq ξ] {φ : Semiformula L ξ n} {x : ξ}
    (h : (φ.replaceConst c u).FVar? x) : φ.FVar? x ∨ u.FVar? x := by
  induction φ using rec' with
  | hverum | hfalsum => simp at h
  | hrel r v | hnrel r v =>
    simp only [replaceConst_rel, replaceConst_nrel, fvar?_rel, fvar?_nrel] at h ⊢;
    obtain ⟨i, hi⟩ := h;
    grind [Semiterm.fvar?_replaceConst];
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    simp only [replaceConst_and, replaceConst_or, fvar?_and, fvar?_or] at h ⊢;
    grind;
  | hall φ ih | hexs φ ih => simpa using ih h

@[simp, grind =] lemma posRels_replaceConst : (φ.replaceConst c u).posRels = φ.posRels := by
  induction φ using rec' <;> simp [*]

@[simp, grind =] lemma negRels_replaceConst : (φ.replaceConst c u).negRels = φ.negRels := by
  induction φ using rec' <;> simp [*]

end

lemma replaceConst_rew
    (hb : ∀ i, (ω #i).replaceConst c u₂ = ω' #i) (hf : ∀ x, (ω &x).replaceConst c u₂ = ω' &x)
    (hu : ω' u₁ = u₂) (φ : Semiformula L ξ₁ n₁) :
    (ω ▹ φ).replaceConst c u₂ = ω' ▹ φ.replaceConst c u₁ := by
  induction φ using rec' generalizing n₂ with
  | hverum | hfalsum => simp
  | hrel r v | hnrel r v => simp [Function.comp_def, Semiterm.replaceConst_rew hb hf hu]
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ => simp [ihφ hb hf hu, ihψ hb hf hu]
  | hall φ ih | hexs φ ih =>
    have hb' : ∀ i, (ω.q #i).replaceConst c (Rew.bShift u₂) = ω'.q #i := by
      intro i;
      cases i using Fin.cases <;> simp [hb];
    simpa using ih (u₁ := Rew.bShift u₁) hb' (by simp [hf]) (by simp [hu]);

lemma replaceConst_shift (u : SyntacticSemiterm L n) (φ : Semiproposition L n) :
    (shift φ).replaceConst c (Rew.shift u) = shift (φ.replaceConst c u) :=
  replaceConst_rew (fun _ ↦ rfl) (fun _ ↦ rfl) rfl φ

lemma replaceConst_free (u : SyntacticTerm L) (φ : Semiproposition L 1) :
    (free φ).replaceConst c (Rew.shift u) = free (φ.replaceConst c (Rew.bShift u)) :=
  replaceConst_rew (by simp) (by simp) (by simp) φ

lemma replaceConst_subst (u t : Semiterm L ξ 0) (φ : Semiformula L ξ 1) :
    (φ/[t]).replaceConst c u = (φ.replaceConst c (Rew.bShift u))/[t.replaceConst c u] :=
  replaceConst_rew (by simp) (by simp) (by simp) φ

def abstractConst (c : L.Func 0) (χ : Proposition L) : Semiproposition L 1 :=
  (Rew.bShift ▹ χ).replaceConst c #0

variable {χ : Proposition L}

@[simp] lemma abstractConst_subst (s : SyntacticTerm L) :
    (χ.abstractConst c)/[s] = χ.replaceConst c s := by
  have := replaceConst_rew (c := c) (ω := Rew.subst ![Semiterm.func c ![]])
    (ω' := Rew.subst ![s]) (u₁ := #0) (u₂ := s) (by simp [Semiterm.replaceConst_func])
    (by simp) (by simp) (Rew.bShift ▹ χ);
  simpa [abstractConst, ← TransitiveRewriting.comp_app] using this.symm

@[simp, grind =] lemma abstractConst_neg : (∼χ).abstractConst c = ∼χ.abstractConst c := by
  simp [abstractConst]

@[grind →] lemma fvar?_of_fvar?_abstractConst {x : ℕ} (h : (χ.abstractConst c).FVar? x) :
    χ.FVar? x := by
  rcases fvar?_replaceConst h with h | h
  · rcases fvar?_rew h with ⟨i, hi⟩ | ⟨z, hz, hx⟩ <;> simp_all;
  · simp at h;

@[grind .] lemma functionSymbols_abstractConst_subset :
    (χ.abstractConst c).functionSymbols ⊆ χ.functionSymbols \ {⟨0, c⟩} := by
  simpa [abstractConst] using
    functionSymbols_replaceConst_subset (Rew.bShift ▹ χ) (c := c) (u := #0)

@[simp, grind =] lemma posRels_abstractConst : (χ.abstractConst c).posRels = χ.posRels := by
  simp [abstractConst]

@[simp, grind =] lemma negRels_abstractConst : (χ.abstractConst c).negRels = χ.negRels := by
  simp [abstractConst]

end Semiformula

namespace LK.Derivable

variable {Γ : LK.Sequent L} {χ : Proposition L}

lemma replaceConst (c : L.Func 0) (u : SyntacticTerm L) :
    LK.Derivable Γ → LK.Derivable (Γ.map (·.replaceConst c u)) := by
  have hc {Δ Δ' : LK.Sequent L} (e : Δ = Δ') (h : LK.Derivable Δ) : LK.Derivable Δ' := e ▸ h;
  rintro ⟨d⟩;
  induction d generalizing u with
  | identity r v =>
    exact ⟨(LK.Derivation.identity r fun i ↦ (v i).replaceConst c u).cast (by simp)⟩
  | @cut Γ φ Δ _ _ ih₁ ih₂ =>
    obtain ⟨d₁⟩ := ih₁ u;
    obtain ⟨d₂⟩ := ih₂ u;
    exact ⟨(LK.Derivation.cut (Γ := Γ.map (·.replaceConst c u)) (Δ := Δ.map (·.replaceConst c u))
      (φ := φ.replaceConst c u) (d₁.cast (by simp)) (d₂.cast (by simp))).cast (by simp)⟩
  | @contraction Γ φ _ ih =>
    obtain ⟨d⟩ := ih u;
    exact ⟨(LK.Derivation.contraction (Γ := Γ.map (·.replaceConst c u))
      (φ := φ.replaceConst c u) (d.cast (by simp))).cast (by simp)⟩
  | @weakening Γ φ _ ih =>
    obtain ⟨d⟩ := ih u;
    exact ⟨(d.weakening (φ := φ.replaceConst c u)).cast (by simp)⟩
  | verum => exact ⟨LK.Derivation.verum.cast (by simp)⟩
  | @or Γ φ ψ _ ih =>
    exact hc (by simp) (LK.Derivable.or (Γ := Γ.map (·.replaceConst c u))
      (φ := φ.replaceConst c u) (ψ := ψ.replaceConst c u) (hc (by simp) (ih u)))
  | @and Γ φ ψ _ _ ih₁ ih₂ =>
    exact hc (by simp) (LK.Derivable.and (Γ := Γ.map (·.replaceConst c u))
      (φ := φ.replaceConst c u) (ψ := ψ.replaceConst c u)
      (hc (by simp) (ih₁ u)) (hc (by simp) (ih₂ u)))
  | @all Γ φ _ ih =>
    exact hc (by simp) (LK.Derivable.all (Γ := Γ.map (·.replaceConst c u))
      (φ := φ.replaceConst c (Rew.bShift u))
      (hc (by simp [Rewriting.shifts, Multiset.map_map, Semiformula.replaceConst_shift,
        Semiformula.replaceConst_free]) (ih (Rew.shift u))))
  | @exs Γ φ t _ ih =>
    exact hc (by simp) (LK.Derivable.exs (Γ := Γ.map (·.replaceConst c u))
      (φ := φ.replaceConst c (Rew.bShift u)) (t.replaceConst c u)
      (hc (by simp [Semiformula.replaceConst_subst]) (ih u)))

lemma all_abstractConst (hc : ⟨0, c⟩ ∉ Γ.funcs) :
    LK.Derivable (Γ + ⦃χ⦄) → LK.Derivable (Γ + ⦃∀¹ χ.abstractConst c⦄) := by
  intro h;
  set m := (Γ + ⦃χ⦄).newVar;
  obtain ⟨d⟩ := h.replaceConst c &m;
  have hΓ : Γ.map (·.replaceConst c &m) = Γ := by
    conv_rhs => rw [← Multiset.map_id Γ];
    exact Multiset.map_congr rfl fun ψ hψ ↦
      Semiformula.replaceConst_of_not_mem fun h ↦ hc ⟨ψ, hψ, h⟩;
  exact ⟨LK.Derivation.generalizeByNewVar (m := m)
    (fun h ↦ LK.Sequent.not_fvar?_newVar (by simp) (Semiformula.fvar?_of_fvar?_abstractConst h))
    (fun ψ hψ ↦ LK.Sequent.not_fvar?_newVar (by simp [hψ])) (d.cast (by simp [hΓ]))⟩

lemma exs_abstractConst (c : L.Func 0) :
    LK.Derivable (Γ + ⦃∼χ⦄) → LK.Derivable (Γ + ⦃∼(∀¹ χ.abstractConst c)⦄) := fun h ↦ by
  simpa using LK.Derivable.exs (Γ := Γ) (φ := ∼χ.abstractConst c) (Semiterm.func c ![])
    (by simpa using h)

end LK.Derivable

end FFL.FirstOrder

end
