module

public import Foundation.FirstOrder.Syntax.Classical.Rew
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Function and relation symbols of terms and formulas
-/

@[expose] public section

namespace FFL.FirstOrder

variable {L L₁ L₂ : Language} {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ : ℕ} {ω : Rew L ξ₁ n₁ ξ₂ n₂}

namespace Semiterm

open Language

def symbols : Semiterm L ξ n → Multiset (Σ k, L.Func k)
  |       #_ => 0
  |       &_ => 0
  | func f v => ⟨_, f⟩ ::ₘ ∑ i, symbols (v i)

@[simp] lemma lang_func {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) :
    ⟨k, f⟩ ∈ (func f v).symbols := by simp [symbols]

lemma lang_func_ss {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) (i) :
    (v i).symbols ⊆ (func f v).symbols := by
  intros x; simp [symbols]; grind

@[simp, grind =] lemma symbols_bvar (x : Fin n) : (#x : Semiterm L ξ n).symbols = 0 := rfl

@[simp, grind =] lemma symbols_fvar (x : ξ) : (&x : Semiterm L ξ n).symbols = 0 := rfl

@[grind =] lemma symbols_func {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) :
    (func f v).symbols = ⟨k, f⟩ ::ₘ ∑ i, (v i).symbols := rfl

lemma mem_symbols_rew {t : Semiterm L ξ₁ n₁} {s : Σ k, L.Func k}
    (h : s ∈ (ω t).symbols) :
    s ∈ t.symbols ∨ (∃ i, s ∈ (ω #i).symbols) ∨ ∃ x, s ∈ (ω &x).symbols := by
  induction t <;> simp_all [symbols_func] <;> grind

lemma symbols_rew_eq_of (hb : ∀ i, (ω #i).symbols = 0)
    (hf : ∀ x, (ω &x).symbols = 0) (t : Semiterm L ξ₁ n₁) : (ω t).symbols = t.symbols := by
  induction t <;> simp_all [symbols_func]

@[simp, grind =] lemma symbols_bShift (t : Semiterm L ξ n) : (Rew.bShift t).symbols = t.symbols :=
  symbols_rew_eq_of (by simp) (by simp) t

@[simp, grind =] lemma symbols_shift (t : SyntacticSemiterm L n) :
    (Rew.shift t).symbols = t.symbols :=
  symbols_rew_eq_of (by simp) (by simp) t

@[simp, grind =] lemma symbols_rewriteMap (f : ξ₁ → ξ₂) (t : Semiterm L ξ₁ n) :
    (Rew.rewriteMap f t).symbols = t.symbols :=
  symbols_rew_eq_of (by simp) (by simp) t

@[simp, grind =] lemma symbols_lMap (Φ : L₁ →ᵥ L₂) (t : Semiterm L₁ ξ n) :
    (t.lMap Φ).symbols = t.symbols.map (Sigma.map id fun _ ↦ Φ.func) := by
  induction t with
  | func f v ih =>
    simp only [lMap_func, symbols_func, Function.comp_apply, ih, Multiset.map_cons]
    exact congrArg _ (map_sum (Multiset.mapAddMonoidHom _) _ _).symm
  | _ => simp

lemma exists_lMap_eq {Φ : L₁ →ᵥ L₂} {t : Semiterm L₂ ξ n}
    (h : ∀ {k} (f : L₂.Func k), ⟨k, f⟩ ∈ t.symbols → f ∈ Set.range Φ.func) :
    ∃ s : Semiterm L₁ ξ n, s.lMap Φ = t := by
  induction t with
  | bvar x => exact ⟨#x, rfl⟩
  | fvar x => exact ⟨&x, rfl⟩
  | func f v ih =>
    obtain ⟨g, rfl⟩ := h f (by simp)
    choose w hw using fun i ↦ ih i fun f hf ↦ h f (lang_func_ss _ v i hf)
    exact ⟨func g w, by simp [lMap_func, Function.comp_def, hw]⟩

end Semiterm

namespace Semiformula

def functionSymbols {n} : Semiformula L ξ n → Multiset (Σ k, L.Func k)
  | rel  _ v => ∑ i, (v i).symbols
  | nrel _ v => ∑ i, (v i).symbols
  |        ⊤ => 0
  |        ⊥ => 0
  |    φ ⋏ ψ => functionSymbols φ + functionSymbols ψ
  |    φ ⋎ ψ => functionSymbols φ + functionSymbols ψ
  |     ∀¹ φ => functionSymbols φ
  |     ∃¹ φ => functionSymbols φ

def relationSymbols {n} : Semiformula L ξ n → Multiset (Σ k, L.Rel k)
  | rel  r _ => {⟨_, r⟩}
  | nrel r _ => {⟨_, r⟩}
  |        ⊤ => 0
  |        ⊥ => 0
  |    φ ⋏ ψ => relationSymbols φ + relationSymbols ψ
  |    φ ⋎ ψ => relationSymbols φ + relationSymbols ψ
  |     ∀¹ φ => relationSymbols φ
  |     ∃¹ φ => relationSymbols φ

lemma functionSymbols_rel_ss {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) (i) :
    (v i).symbols ⊆ (rel r v).functionSymbols := by
  intros x h
  simpa [functionSymbols, Multiset.mem_sum] using ⟨i, h⟩

attribute [local grind =] Multiset.subset_iff

section functionSymbols

variable {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n)
  (φ ψ : Semiformula L ξ n)

@[grind =] lemma functionSymbols_rel :
    (rel r v).functionSymbols = ∑ i, (v i).symbols := rfl

@[grind =] lemma functionSymbols_nrel :
    (nrel r v).functionSymbols = ∑ i, (v i).symbols := rfl

@[simp, grind =] lemma functionSymbols_verum : (⊤ : Semiformula L ξ n).functionSymbols = 0 := rfl

@[simp, grind =] lemma functionSymbols_falsum : (⊥ : Semiformula L ξ n).functionSymbols = 0 := rfl

@[simp, grind =] lemma functionSymbols_and :
    (φ ⋏ ψ).functionSymbols = φ.functionSymbols + ψ.functionSymbols := rfl

@[simp, grind =] lemma functionSymbols_or :
    (φ ⋎ ψ).functionSymbols = φ.functionSymbols + ψ.functionSymbols := rfl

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
    simp [functionSymbols_rel, functionSymbols_nrel] at h ⊢
    grind [Semiterm.mem_symbols_rew]
  | _ => grind

lemma functionSymbols_rew_eq_of (hb : ∀ i, (ω #i).symbols = 0)
    (hf : ∀ x, (ω &x).symbols = 0) (φ : Semiformula L ξ₁ n₁) :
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
    (φ/[t]).functionSymbols ⊆ φ.functionSymbols + t.symbols := by
  intro s h;
  rcases mem_functionSymbols_rew h with h | ⟨i, h⟩ | ⟨x, h⟩ <;> simp_all

@[simp, grind =] lemma functionSymbols_emb {ο : Type*} [IsEmpty ο] (φ : Semiformula L ο n) :
    (Rewriting.emb φ : Semiformula L ξ n).functionSymbols = φ.functionSymbols :=
  functionSymbols_rew_eq_of (by simp) isEmptyElim φ

@[simp, grind =] lemma functionSymbols_lMap (Φ : L₁ →ᵥ L₂) (φ : Semiformula L₁ ξ n) :
    (φ.lMap Φ).functionSymbols = φ.functionSymbols.map (Sigma.map id fun _ ↦ Φ.func) := by
  induction φ using rec' with
  | hrel _ v | hnrel _ v =>
    simp only [lMap_rel, lMap_nrel, functionSymbols_rel, functionSymbols_nrel,
      Function.comp_apply, Semiterm.symbols_lMap]
    exact (map_sum (Multiset.mapAddMonoidHom _) _ _).symm
  | _ => simp_all

lemma mem_functionSymbols_conj {f : Σ k, L.Func k} {s : Finset (Semiformula L ξ n)} :
    f ∈ s.conj.functionSymbols ↔ ∃ φ ∈ s, f ∈ φ.functionSymbols := by
  suffices ∀ l : List (Semiformula L ξ n),
      f ∈ l.conj₂.functionSymbols ↔ ∃ φ ∈ l, f ∈ φ.functionSymbols by
    simpa [Finset.conj] using this s.toList
  intro l
  induction l using List.induction_with_singleton' <;> simp [*]

end functionSymbols

section relationSymbols

variable {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) (φ ψ : Semiformula L ξ n)

@[simp, grind =] lemma relationSymbols_rel : (rel r v).relationSymbols = {⟨k, r⟩} := rfl

@[simp, grind =] lemma relationSymbols_nrel : (nrel r v).relationSymbols = {⟨k, r⟩} := rfl

@[simp, grind =] lemma relationSymbols_verum : (⊤ : Semiformula L ξ n).relationSymbols = 0 := rfl

@[simp, grind =] lemma relationSymbols_falsum : (⊥ : Semiformula L ξ n).relationSymbols = 0 := rfl

@[simp, grind =] lemma relationSymbols_and :
    (φ ⋏ ψ).relationSymbols = φ.relationSymbols + ψ.relationSymbols := rfl

@[simp, grind =] lemma relationSymbols_or :
    (φ ⋎ ψ).relationSymbols = φ.relationSymbols + ψ.relationSymbols := rfl

@[simp, grind =] lemma relationSymbols_all (φ : Semiformula L ξ (n + 1)) :
    (∀¹ φ).relationSymbols = φ.relationSymbols := rfl

@[simp, grind =] lemma relationSymbols_exs (φ : Semiformula L ξ (n + 1)) :
    (∃¹ φ).relationSymbols = φ.relationSymbols := rfl

@[simp, grind =] lemma relationSymbols_neg : (∼φ).relationSymbols = φ.relationSymbols := by
  induction φ using rec' <;> simp [*]

@[simp, grind =] lemma relationSymbols_rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformula L ξ₁ n₁) :
    (ω ▹ φ).relationSymbols = φ.relationSymbols := by
  induction φ using rec' generalizing n₂ <;> simp [*]

@[simp, grind =] lemma relationSymbols_lMap (Φ : L₁ →ᵥ L₂) (φ : Semiformula L₁ ξ n) :
    (φ.lMap Φ).relationSymbols = φ.relationSymbols.map (Sigma.map id fun _ ↦ Φ.rel) := by
  induction φ using rec' <;> simp_all [Sigma.map]

lemma mem_relationSymbols_conj {r : Σ k, L.Rel k} {s : Finset (Semiformula L ξ n)} :
    r ∈ s.conj.relationSymbols ↔ ∃ φ ∈ s, r ∈ φ.relationSymbols := by
  suffices ∀ l : List (Semiformula L ξ n),
      r ∈ l.conj₂.relationSymbols ↔ ∃ φ ∈ l, r ∈ φ.relationSymbols by
    simpa [Finset.conj] using this s.toList
  intro l
  induction l using List.induction_with_singleton' <;> simp [*]

end relationSymbols

section lMap

variable {k : ℕ} {Φ : L₁ →ᵥ L₂} {φ : Semiformula L₁ ξ n}

lemma mem_range_func_of_mem_functionSymbols_lMap {f : L₂.Func k}
    (h : ⟨k, f⟩ ∈ (φ.lMap Φ).functionSymbols) : f ∈ Set.range Φ.func := by
  obtain ⟨⟨_, g⟩, _, e⟩ := Multiset.mem_map.mp (functionSymbols_lMap Φ φ ▸ h)
  cases e
  exact ⟨g, rfl⟩

lemma mem_range_rel_of_mem_relationSymbols_lMap {r : L₂.Rel k}
    (h : ⟨k, r⟩ ∈ (φ.lMap Φ).relationSymbols) : r ∈ Set.range Φ.rel := by
  obtain ⟨⟨_, g⟩, _, e⟩ := Multiset.mem_map.mp (relationSymbols_lMap Φ φ ▸ h)
  cases e
  exact ⟨g, rfl⟩

end lMap

lemma exists_lMap_eq {Φ : L₁ →ᵥ L₂} {φ : Semiformula L₂ ξ n}
    (hf : ∀ {k} (f : L₂.Func k), ⟨k, f⟩ ∈ φ.functionSymbols → f ∈ Set.range Φ.func)
    (hr : ∀ {k} (r : L₂.Rel k), ⟨k, r⟩ ∈ φ.relationSymbols → r ∈ Set.range Φ.rel) :
    ∃ ψ : Semiformula L₁ ξ n, ψ.lMap Φ = φ := by
  induction φ using rec' with
  | hverum => exact ⟨⊤, by simp⟩
  | hfalsum => exact ⟨⊥, by simp⟩
  | hrel r v | hnrel r v =>
    obtain ⟨r, rfl⟩ := hr r (by simp)
    choose w hw using fun i ↦ Semiterm.exists_lMap_eq (Φ := Φ) (t := v i)
      fun f h ↦ hf f (Multiset.mem_sum.mpr ⟨i, by simp, h⟩)
    have : Semiterm.lMap Φ ∘ w = v := funext hw
    first
    | exact ⟨rel r w, this ▸ rfl⟩
    | exact ⟨nrel r w, this ▸ rfl⟩
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    obtain ⟨φ, rfl⟩ := ihφ (fun f h ↦ hf f (by simp [h])) (fun r h ↦ hr r (by simp [h]))
    obtain ⟨ψ, rfl⟩ := ihψ (fun f h ↦ hf f (by simp [h])) (fun r h ↦ hr r (by simp [h]))
    first
    | exact ⟨φ ⋏ ψ, rfl⟩
    | exact ⟨φ ⋎ ψ, rfl⟩
  | hall φ ih | hexs φ ih =>
    obtain ⟨φ, rfl⟩ := ih hf hr
    first
    | exact ⟨∀¹ φ, rfl⟩
    | exact ⟨∃¹ φ, rfl⟩

end Semiformula

namespace Theory

def functionSymbols (T : Theory L) : Set (Σ k, L.Func k) := {f | ∃ σ ∈ T, f ∈ σ.functionSymbols}

def relationSymbols (T : Theory L) : Set (Σ k, L.Rel k) := {r | ∃ σ ∈ T, r ∈ σ.relationSymbols}

variable (Φ : L₁ →ᵥ L₂) (T : Theory L₁)

@[simp, grind =] lemma functionSymbols_lMap :
    (T.lMap Φ).functionSymbols = Sigma.map id (fun _ ↦ Φ.func) '' T.functionSymbols := by
  ext f; simp [functionSymbols, lMap]; grind

@[simp, grind =] lemma relationSymbols_lMap :
    (T.lMap Φ).relationSymbols = Sigma.map id (fun _ ↦ Φ.rel) '' T.relationSymbols := by
  ext r; simp [relationSymbols, lMap]; grind

end Theory

end FFL.FirstOrder

end
