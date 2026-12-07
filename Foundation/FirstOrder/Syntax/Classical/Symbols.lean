module

public import Foundation.FirstOrder.Syntax.Classical.Rew

/-!
# Function and relation symbols of terms and formulas
-/

@[expose] public section

namespace FFL.FirstOrder

variable {L : Language} {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ : ℕ} {ω : Rew L ξ₁ n₁ ξ₂ n₂}

namespace Semiterm

open Language

section

variable [∀ k, DecidableEq (L.Func k)]

def symbols : Semiterm L ξ n → Finset (Σ k, L.Func k)
  |       #_ => ∅
  |       &_ => ∅
  | func f v => insert ⟨_, f⟩ (Finset.biUnion Finset.univ (fun i ↦ symbols (v i)))

@[simp] lemma lang_func {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) :
    ⟨k, f⟩ ∈ (func f v).symbols := by simp [symbols]

lemma lang_func_ss {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) (i) :
    (v i).symbols ⊆ (func f v).symbols := by
  intros x; simp [symbols]; grind

end

variable [L.DecidableEq]

@[simp, grind =] lemma symbols_bvar (x : Fin n) : (#x : Semiterm L ξ n).symbols = ∅ := rfl

@[simp, grind =] lemma symbols_fvar (x : ξ) : (&x : Semiterm L ξ n).symbols = ∅ := rfl

@[grind =] lemma symbols_func {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) :
    (func f v).symbols = insert ⟨k, f⟩ (Finset.univ.biUnion fun i ↦ (v i).symbols) := rfl

lemma mem_symbols_rew {t : Semiterm L ξ₁ n₁} {s : Σ k, L.Func k}
    (h : s ∈ (ω t).symbols) :
    s ∈ t.symbols ∨ (∃ i, s ∈ (ω #i).symbols) ∨ ∃ x, s ∈ (ω &x).symbols := by
  induction t <;> simp_all [symbols_func] <;> grind

lemma symbols_rew_eq_of (hb : ∀ i, (ω #i).symbols = ∅)
    (hf : ∀ x, (ω &x).symbols = ∅) (t : Semiterm L ξ₁ n₁) : (ω t).symbols = t.symbols := by
  induction t <;> simp_all [symbols_func]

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

section

variable [L.DecidableEq]

noncomputable def functionSymbols {n} : Semiformula L ξ n → Finset (Σ k, L.Func k)
  | rel  _ v => Finset.biUnion Finset.univ fun i ↦ (v i).symbols
  | nrel _ v => Finset.biUnion Finset.univ fun i ↦ (v i).symbols
  |        ⊤ => ∅
  |        ⊥ => ∅
  |    φ ⋏ ψ => functionSymbols φ ∪ functionSymbols ψ
  |    φ ⋎ ψ => functionSymbols φ ∪ functionSymbols ψ
  |     ∀¹ φ => functionSymbols φ
  |     ∃¹ φ => functionSymbols φ

noncomputable def relationSymbols {n} : Semiformula L ξ n → Finset (Σ k, L.Rel k)
  | rel  r _ => {⟨_, r⟩}
  | nrel r _ => {⟨_, r⟩}
  |        ⊤ => ∅
  |        ⊥ => ∅
  |    φ ⋏ ψ => relationSymbols φ ∪ relationSymbols ψ
  |    φ ⋎ ψ => relationSymbols φ ∪ relationSymbols ψ
  |     ∀¹ φ => relationSymbols φ
  |     ∃¹ φ => relationSymbols φ

lemma functionSymbols_rel_ss {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) (i) :
    (v i).symbols ⊆ (rel r v).functionSymbols := by
  intros x
  simp only [functionSymbols, Finset.mem_biUnion, Finset.mem_univ, true_and]
  intros h; exact ⟨i, h⟩

end

attribute [local grind =] Finset.coe_union Finset.mem_coe Finset.subset_iff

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
  | hall φ ih | hexs φ ih =>
    rcases ih (by simpa using h) with h | ⟨i, h⟩ | ⟨x, h⟩
    · left; simpa using h
    · right; left;
      cases i using Fin.cases with
      | zero => simp at h
      | succ i => exact ⟨i, by simpa using h⟩
    · right; right; exact ⟨x, by simpa using h⟩
  | hrel r v | hnrel r v =>
    simp at h;
    grind [Semiterm.mem_symbols_rew]
  | _ => grind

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

section abstract

variable {x : ℕ} {φ : Proposition L}

@[simp, grind =] lemma functionSymbols_abstract [L.DecidableEq] :
    (φ.abstract x).functionSymbols = φ.functionSymbols :=
  functionSymbols_rew_eq_of (fun i ↦ i.elim0) (fun y ↦ by by_cases e : y = x <;> simp [e]) φ

@[simp, grind =] lemma posRels_abstract : (φ.abstract x).posRels = φ.posRels := posRels_rew _ _

@[simp, grind =] lemma negRels_abstract : (φ.abstract x).negRels = φ.negRels := negRels_rew _ _

end abstract

end Semiformula

end FFL.FirstOrder

end
