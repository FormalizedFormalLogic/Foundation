module

public import Foundation.FirstOrder.LK.Basic
public import Foundation.FirstOrder.LK.Completeness.CountableSublanguage

/-!
# Vocabulary of formulas and sequents

The relation symbols occurring positively or negatively in a formula, and the free variables,
function symbols, and positive and negative relation symbols of a sequent of `𝐋𝐊¹`.
-/

@[expose] public section

namespace FFL.FirstOrder

variable {L : Language} {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ : ℕ} {ω : Rew L ξ₁ n₁ ξ₂ n₂}

namespace Semiterm

lemma fvar?_rew_of_fvar? [DecidableEq ξ₁] [DecidableEq ξ₂]
    {t : Semiterm L ξ₁ n₁} {z : ξ₁} {x : ξ₂} (hz : t.FVar? z) (hx : (ω &z).FVar? x) :
    (ω t).FVar? x := by
  induction t with
  | bvar => simp at hz
  | fvar => simp_all
  | func f v ih =>
    obtain ⟨i, hi⟩ := (fvar?_func _ _ _).mp hz;
    rw [Rew.func'];
    exact (fvar?_func _ _ _).mpr ⟨i, ih i hi⟩

variable [L.DecidableEq]

@[simp, grind =] lemma symbols_bvar (x : Fin n) : (#x : Semiterm L ξ n).symbols = ∅ := rfl

@[simp, grind =] lemma symbols_fvar (x : ξ) : (&x : Semiterm L ξ n).symbols = ∅ := rfl

@[grind =] lemma symbols_func {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) :
    (func f v).symbols = insert ⟨k, f⟩ (Finset.univ.biUnion fun i ↦ (v i).symbols) := rfl

lemma mem_symbols_rew {t : Semiterm L ξ₁ n₁} {s : Σ k, L.Func k}
    (h : s ∈ (ω t).symbols) :
    s ∈ t.symbols ∨ (∃ i, s ∈ (ω #i).symbols) ∨ ∃ x, s ∈ (ω &x).symbols := by
  induction t with
  | bvar i => right; left; exact ⟨i, h⟩
  | fvar x => right; right; exact ⟨x, h⟩
  | func f v ih =>
    rw [Rew.func'] at h;
    rcases Finset.mem_insert.mp h with rfl | h
    · simp
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h;
      rcases ih i hi with h | h
      · left; exact lang_func_ss f v i h
      · right; exact h

lemma symbols_rew_eq_of (hb : ∀ i, (ω #i).symbols = ∅)
    (hf : ∀ x, (ω &x).symbols = ∅) (t : Semiterm L ξ₁ n₁) : (ω t).symbols = t.symbols := by
  induction t with
  | bvar i => simp [hb]
  | fvar x => simp [hf]
  | func f v ih => simp [symbols_func, ih]

@[simp, grind =] lemma symbols_bShift (t : Semiterm L ξ n) : (Rew.bShift t).symbols = t.symbols :=
  symbols_rew_eq_of (by simp) (by simp) t

@[simp, grind =] lemma symbols_shift (t : SyntacticSemiterm L n) :
    (Rew.shift t).symbols = t.symbols :=
  symbols_rew_eq_of (by simp) (by simp) t

@[simp, grind =] lemma symbols_rewriteMap (f : ξ₁ → ξ₂) (t : Semiterm L ξ₁ n) :
    (Rew.rewriteMap f t).symbols = t.symbols :=
  symbols_rew_eq_of (by simp) (by simp) t

end Semiterm

namespace Semiformula

/-! ### Positive and negative relation symbols -/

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

attribute [grind =] freeVariables_rel freeVariables_nrel freeVariables_verum freeVariables_falsum
  freeVariables_and freeVariables_or freeVariables_all freeVariables_exs freeVariables_not

attribute [grind =] Finset.coe_union Finset.mem_coe Finset.subset_iff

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

section functionSymbols

variable [L.DecidableEq] {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n)
  (φ ψ : Semiformula L ξ n)

@[grind =] lemma functionSymbols_rel :
    (rel r v).functionSymbols = Finset.univ.biUnion fun i ↦ (v i).symbols := rfl

@[grind =] lemma functionSymbols_nrel :
    (nrel r v).functionSymbols = Finset.univ.biUnion fun i ↦ (v i).symbols := rfl

@[simp, grind =] lemma functionSymbols_verum : (⊤ : Semiformula L ξ n).functionSymbols = ∅ := rfl

@[simp, grind =] lemma functionSymbols_falsum : (⊥ : Semiformula L ξ n).functionSymbols = ∅ := rfl

@[simp, grind =] lemma functionSymbols_and :
    (φ ⋏ ψ).functionSymbols = φ.functionSymbols ∪ ψ.functionSymbols := rfl

@[simp, grind =] lemma functionSymbols_or :
    (φ ⋎ ψ).functionSymbols = φ.functionSymbols ∪ ψ.functionSymbols := rfl

@[simp, grind =] lemma functionSymbols_all (φ : Semiformula L ξ (n + 1)) :
    (∀¹ φ).functionSymbols = φ.functionSymbols := rfl

@[simp, grind =] lemma functionSymbols_exs (φ : Semiformula L ξ (n + 1)) :
    (∃¹ φ).functionSymbols = φ.functionSymbols := rfl

@[simp, grind =] lemma functionSymbols_neg : (∼φ).functionSymbols = φ.functionSymbols := by
  induction φ using rec' <;> simp [*, functionSymbols_rel, functionSymbols_nrel]

lemma mem_functionSymbols_rew {φ : Semiformula L ξ₁ n₁}
    {s : Σ k, L.Func k} (h : s ∈ (ω ▹ φ).functionSymbols) :
    s ∈ φ.functionSymbols ∨ (∃ i, s ∈ (ω #i).symbols) ∨ ∃ x, s ∈ (ω &x).symbols := by
  induction φ using rec' generalizing n₂ with
  | hverum | hfalsum => simp at h
  | hrel r v | hnrel r v =>
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h;
    rcases Semiterm.mem_symbols_rew hi with h | h
    · left; exact Finset.mem_biUnion.mpr ⟨i, by simp, h⟩
    · right; exact h
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    rcases Finset.mem_union.mp (by simpa using h) with h | h
    · rcases ihφ h with h | h
      · left; simp [h]
      · right; exact h
    · rcases ihψ h with h | h
      · left; simp [h]
      · right; exact h
  | hall φ ih | hexs φ ih =>
    rcases ih (by simpa using h) with h | ⟨i, h⟩ | ⟨x, h⟩
    · left; simpa using h
    · right; left;
      cases i using Fin.cases with
      | zero => simp at h
      | succ i => exact ⟨i, by simpa using h⟩
    · right; right; exact ⟨x, by simpa using h⟩

lemma functionSymbols_rew_eq_of (hb : ∀ i, (ω #i).symbols = ∅)
    (hf : ∀ x, (ω &x).symbols = ∅) (φ : Semiformula L ξ₁ n₁) :
    (ω ▹ φ).functionSymbols = φ.functionSymbols := by
  induction φ using rec' generalizing n₂ with
  | hall φ ih | hexs φ ih =>
    simpa using ih (fun i ↦ by cases i using Fin.cases <;> simp [hb]) (fun x ↦ by simp [hf])
  | _ => simp [*, functionSymbols_rel, functionSymbols_nrel, Semiterm.symbols_rew_eq_of hb hf]

@[simp, grind =] lemma functionSymbols_shift (φ : Semiproposition L n) :
    (shift φ).functionSymbols = φ.functionSymbols :=
  functionSymbols_rew_eq_of (by simp) (by simp) φ

@[simp, grind =] lemma functionSymbols_free (φ : Semiproposition L (n + 1)) :
    (free φ).functionSymbols = φ.functionSymbols :=
  functionSymbols_rew_eq_of (fun i ↦ by cases i using Fin.lastCases <;> simp) (by simp) φ

@[simp, grind =] lemma functionSymbols_bShift :
    (Rew.bShift ▹ φ).functionSymbols = φ.functionSymbols :=
  functionSymbols_rew_eq_of (by simp) (by simp) φ

@[simp, grind =] lemma functionSymbols_rewriteMap (f : ξ₁ → ξ₂) (φ : Semiformula L ξ₁ n) :
    (Rew.rewriteMap f ▹ φ).functionSymbols = φ.functionSymbols :=
  functionSymbols_rew_eq_of (by simp) (by simp) φ

@[grind .] lemma functionSymbols_subst_subset (φ : Semiformula L ξ 1) (t : Semiterm L ξ n) :
    (φ/[t]).functionSymbols ⊆ φ.functionSymbols ∪ t.symbols := by
  intro s h;
  rcases mem_functionSymbols_rew h with h | ⟨i, h⟩ | ⟨x, h⟩ <;> simp_all

end functionSymbols

section fvar

lemma fvar?_rew_of_fvar? [DecidableEq ξ₁] [DecidableEq ξ₂]
    {φ : Semiformula L ξ₁ n₁} {z : ξ₁} {x : ξ₂} (hz : φ.FVar? z) (hx : (ω &z).FVar? x) :
    (ω ▹ φ).FVar? x := by
  induction φ using rec' generalizing n₂ with
  | hverum | hfalsum => simp at hz
  | hrel r v | hnrel r v =>
    obtain ⟨i, hi⟩ := by simpa using hz
    simpa using ⟨i, Semiterm.fvar?_rew_of_fvar? hi hx⟩
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    rcases (by simpa using hz : φ.FVar? z ∨ ψ.FVar? z) with h | h
    · simp [ihφ h hx]
    · simp [ihψ h hx]
  | hall φ ih | hexs φ ih => simpa using ih (by simpa using hz) (by simpa using hx)

@[simp, grind .] lemma not_fvar?_shift_zero (φ : Semiproposition L n) : ¬(shift φ).FVar? 0 := by
  intro h;
  rcases fvar?_rew h with ⟨i, hi⟩ | ⟨z, -, hz⟩ <;> simp_all

@[simp, grind =] lemma fvar?_shift_succ (φ : Semiproposition L n) (x : ℕ) :
    (shift φ).FVar? (x + 1) ↔ φ.FVar? x := by
  constructor
  · intro h;
    rcases fvar?_rew h with ⟨i, hi⟩ | ⟨z, hz, hzx⟩
    · simp at hi
    · obtain rfl : z = x := by simpa using hzx
      exact hz
  · intro h; exact fvar?_rew_of_fvar? h (by simp)

@[simp, grind =] lemma fvar?_free_succ (φ : Semiproposition L (n + 1)) (x : ℕ) :
    (free φ).FVar? (x + 1) ↔ φ.FVar? x := by
  constructor
  · intro h;
    rcases fvar?_rew h with ⟨i, hi⟩ | ⟨z, hz, hzx⟩
    · cases i using Fin.lastCases <;> simp at hi
    · obtain rfl : z = x := by simpa using hzx
      exact hz
  · intro h; exact fvar?_rew_of_fvar? h (by simp)

@[grind →] lemma fvar?_of_fvar?_subst [DecidableEq ξ] {φ : Semiformula L ξ 1}
    {t : Semiterm L ξ n} {x : ξ} (h : (φ/[t]).FVar? x) : φ.FVar? x ∨ t.FVar? x := by
  rcases fvar?_rew h with ⟨i, hi⟩ | ⟨z, hz, hzx⟩
  · right; simpa [Fin.fin_one_eq_zero i] using hi
  · left; obtain rfl : z = x := by simpa using hzx
    exact hz

@[simp, grind =] lemma fvar?_rewriteMap [DecidableEq ξ₁] [DecidableEq ξ₂] (f : ξ₁ → ξ₂)
    (φ : Semiformula L ξ₁ n) (x : ξ₂) :
    (Rew.rewriteMap f ▹ φ).FVar? x ↔ ∃ y, φ.FVar? y ∧ f y = x := by
  constructor
  · intro h;
    rcases fvar?_rew h with ⟨i, hi⟩ | ⟨z, hz, hzx⟩
    · simp at hi
    · exact ⟨z, hz, by simpa using hzx⟩
  · rintro ⟨y, hy, rfl⟩;
    exact fvar?_rew_of_fvar? hy (by simp)

end fvar

end Semiformula

/-! ### Vocabulary of sequents -/

namespace LK.Sequent

attribute [grind =] Multiset.mem_atom_iff Multiset.subset_iff Multiset.mem_map

variable {Γ Δ : LK.Sequent L} {φ : Proposition L} {x : ℕ} {f : Σ k, L.Func k}
  {r : Σ k, L.Rel k}

def fv (Γ : LK.Sequent L) : Set ℕ := {x | ∃ φ ∈ Γ, φ.FVar? x}

def funcs [L.DecidableEq] (Γ : LK.Sequent L) : Set (Σ k, L.Func k) :=
  {f | ∃ φ ∈ Γ, f ∈ φ.functionSymbols}

def posRels (Γ : LK.Sequent L) : Set (Σ k, L.Rel k) := {r | ∃ φ ∈ Γ, r ∈ φ.posRels}

def negRels (Γ : LK.Sequent L) : Set (Σ k, L.Rel k) := {r | ∃ φ ∈ Γ, r ∈ φ.negRels}

section fv

@[simp, grind =] lemma mem_fv : x ∈ Γ.fv ↔ ∃ φ ∈ Γ, φ.FVar? x := Iff.rfl

@[simp, grind =] lemma fv_zero : (0 : LK.Sequent L).fv = ∅ := by
  ext; simp

@[simp, grind =] lemma fv_add : (Γ + Δ).fv = Γ.fv ∪ Δ.fv := by
  ext; simp [or_and_right, exists_or]

@[simp, grind =] lemma fv_singleton : fv (⦃φ⦄ : LK.Sequent L) = ↑φ.freeVariables := by
  ext; simp

lemma freeVariables_subset_fv (h : φ ∈ Γ) : ↑φ.freeVariables ⊆ Γ.fv :=
  fun _ hx ↦ ⟨φ, h, hx⟩

@[simp, grind =] lemma fv_shifts : fv Γ⁺ = (· + 1) '' Γ.fv := by
  ext x;
  cases x <;> simp [Rewriting.shifts]

end fv

section funcs

variable [L.DecidableEq]

@[simp, grind =] lemma mem_funcs : f ∈ Γ.funcs ↔ ∃ φ ∈ Γ, f ∈ φ.functionSymbols :=
  Iff.rfl

@[simp, grind =] lemma funcs_zero : (0 : LK.Sequent L).funcs = ∅ := by
  ext; simp

@[simp, grind =] lemma funcs_add : (Γ + Δ).funcs = Γ.funcs ∪ Δ.funcs := by
  ext; simp [or_and_right, exists_or]

@[simp, grind =] lemma funcs_singleton : funcs (⦃φ⦄ : LK.Sequent L) = ↑φ.functionSymbols := by
  ext; simp

lemma functionSymbols_subset_funcs (h : φ ∈ Γ) : ↑φ.functionSymbols ⊆ Γ.funcs :=
  fun _ hf ↦ ⟨φ, h, hf⟩

@[simp, grind =] lemma funcs_shifts : funcs Γ⁺ = Γ.funcs := by
  ext; simp [Rewriting.shifts]

end funcs

section rels

@[simp, grind =] lemma mem_posRels : r ∈ Γ.posRels ↔ ∃ φ ∈ Γ, r ∈ φ.posRels := Iff.rfl

@[simp, grind =] lemma mem_negRels : r ∈ Γ.negRels ↔ ∃ φ ∈ Γ, r ∈ φ.negRels := Iff.rfl

@[simp, grind =] lemma posRels_zero : (0 : LK.Sequent L).posRels = ∅ := by
  ext; simp

@[simp, grind =] lemma negRels_zero : (0 : LK.Sequent L).negRels = ∅ := by
  ext; simp

@[simp, grind =] lemma posRels_add : (Γ + Δ).posRels = Γ.posRels ∪ Δ.posRels := by
  ext; simp [or_and_right, exists_or]

@[simp, grind =] lemma negRels_add : (Γ + Δ).negRels = Γ.negRels ∪ Δ.negRels := by
  ext; simp [or_and_right, exists_or]

@[simp, grind =] lemma posRels_singleton : posRels (⦃φ⦄ : LK.Sequent L) = φ.posRels := by
  ext; simp

@[simp, grind =] lemma negRels_singleton : negRels (⦃φ⦄ : LK.Sequent L) = φ.negRels := by
  ext; simp

lemma posRels_subset_posRels (h : φ ∈ Γ) : φ.posRels ⊆ Γ.posRels :=
  fun _ hr ↦ ⟨φ, h, hr⟩

lemma negRels_subset_negRels (h : φ ∈ Γ) : φ.negRels ⊆ Γ.negRels :=
  fun _ hr ↦ ⟨φ, h, hr⟩

@[simp, grind =] lemma posRels_shifts : posRels Γ⁺ = Γ.posRels := by
  ext; simp [Rewriting.shifts]

@[simp, grind =] lemma negRels_shifts : negRels Γ⁺ = Γ.negRels := by
  ext; simp [Rewriting.shifts]

end rels

end LK.Sequent

end FFL.FirstOrder

end
