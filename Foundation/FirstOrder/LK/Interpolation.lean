module

public import Foundation.FirstOrder.LK.CutFree
public import Foundation.FirstOrder.LK.Hauptsatz
public import Foundation.FirstOrder.Syntax.Classical.ReplaceTerm

/-! # Craig–Lyndon interpolation theorem for `𝐋𝐊¹` -/

@[expose] public section

namespace FFL.FirstOrder

variable {L : Language}

/-! ### Foreign terms and pure formulas -/

section

variable {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ : ℕ} {F F' F₁ F₂ : Set (Σ k, L.Func k)} {V V₁ V₂ : Set ξ}

namespace Semiterm

def Foreign (F : Set (Σ k, L.Func k)) (V : Set ξ) : Semiterm L ξ n → Prop
  |       #_ => False
  |       &x => x ∉ V
  | func f _ => ⟨_, f⟩ ∉ F

def Pure (F : Set (Σ k, L.Func k)) : Semiterm L ξ n → Prop
  |       #_ => True
  |       &_ => True
  | func f v => (⟨_, f⟩ ∈ F ∨ (func f v).bv = ∅) ∧ ∀ i, (v i).Pure F

section

variable {s t u w : Semiterm L ξ n} {k : ℕ} (f : L.Func k) (v : Fin k → Semiterm L ξ n)

@[simp, grind .] lemma foreign_bvar (x : Fin n) : ¬(#x : Semiterm L ξ n).Foreign F V := id

@[simp, grind =] lemma foreign_fvar (x : ξ) : (&x : Semiterm L ξ n).Foreign F V ↔ x ∉ V := Iff.rfl

@[simp, grind =] lemma foreign_func : (func f v).Foreign F V ↔ ⟨k, f⟩ ∉ F := Iff.rfl

@[grind =] lemma foreign_inter :
    t.Foreign (F₁ ∩ F₂) (V₁ ∩ V₂) ↔ t.Foreign F₁ V₁ ∨ t.Foreign F₂ V₂ := by
  cases t <;> simp <;> tauto

@[simp, grind .] lemma pure_bvar (x : Fin n) : (#x : Semiterm L ξ n).Pure F := trivial

@[simp, grind .] lemma pure_fvar (x : ξ) : (&x : Semiterm L ξ n).Pure F := trivial

@[grind =] lemma pure_func :
    (func f v).Pure F ↔ (⟨k, f⟩ ∈ F ∨ (func f v).bv = ∅) ∧ ∀ i, (v i).Pure F := Iff.rfl

lemma pure_of_bv_eq_empty (h : t.bv = ∅) : t.Pure F := by
  induction t <;> simp_all [pure_func, bv_func, Finset.biUnion_eq_empty]

@[simp, grind .] lemma pure_term (t : Semiterm L ξ 0) : t.Pure F :=
  pure_of_bv_eq_empty (Subsingleton.elim _ _)

lemma Pure.mono (h : F ⊆ F') : t.Pure F → t.Pure F' := by
  induction t <;> simp_all [pure_func]; grind

lemma pure_of_symbols_subset (h : {f | f ∈ t.symbols} ⊆ F) : t.Pure F := by
  induction t <;> simp_all [pure_func, symbols_func, Set.ofPred_subset]
  grind

lemma Pure.bv_eq_empty_of_occurs (hs : s.Pure F) (h : s.Occurs t) (ht : t.Foreign F V) :
    t.bv = ∅ := by
  induction s <;> grind [bv_fvar]

@[simp, grind =] lemma foreign_bShift : (Rew.bShift t).Foreign F V ↔ t.Foreign F V := by
  cases t <;> simp

instance [DecidablePred (· ∈ F)] [DecidablePred (· ∈ V)] :
    DecidablePred (Foreign (n := n) F V)
  |       #_ => isFalse id
  |       &x => inferInstanceAs (Decidable (x ∉ V))
  | func f _ => inferInstanceAs (Decidable (⟨_, f⟩ ∉ F))

lemma symbols_subset_of_not_foreign (h : ∀ t, s.Occurs t → ¬t.Foreign F V) :
    {f | f ∈ s.symbols} ⊆ F := by
  induction s with
  | bvar | fvar => simp
  | func f v ih =>
    have hf : ⟨_, f⟩ ∈ F := by simpa using h _ (occurs_self _);
    simp only [symbols_func, Set.ofPred_subset, Multiset.mem_cons, Multiset.mem_sum] at ih ⊢
    grind

section rew

variable {ω : Rew L ξ₁ n₁ ξ₂ n₂}

lemma Pure.rew_of {V : Set ξ₁} (hb : ∀ i, (ω #i).Pure F) (hf : ∀ x, (ω &x).Pure F)
    {t : Semiterm L ξ₁ n₁} (ht : t.Pure F)
    (h : ∀ s, t.Occurs s → s.Foreign F V → ∀ x, s.Occurs &x → (ω &x).bv = ∅) :
    (ω t).Pure F := by
  induction t with
  | bvar i => exact hb i
  | fvar x => exact hf x
  | func f v ih =>
    rw [Rew.func', pure_func, ← Rew.func'];
    and_intros;
    · by_cases hF : ⟨_, f⟩ ∈ F
      · left; exact hF
      · right; exact bv_rew_eq_empty (ht.1.resolve_left hF) (h _ (occurs_self _) hF)
    · intro i;
      exact ih i (ht.2 i) fun s hs ↦ h s (by grind)

lemma Pure.rew (hb : ∀ i, (ω #i).Pure F) (hf : ∀ x, (ω &x).bv = ∅)
    {t : Semiterm L ξ₁ n₁} : t.Pure F → (ω t).Pure F := fun ht ↦
  ht.rew_of (V := ∅) hb (fun x ↦ pure_of_bv_eq_empty (hf x)) fun _ _ _ x _ ↦ hf x

lemma Pure.occurs_rew {V : Set ξ₂} {r : Semiterm L ξ₁ n₁} {t : Semiterm L ξ₂ n₂} (hr : r.Pure F)
    (ht : t.Foreign F V) (h : (ω r).Occurs t) :
    (∃ w, r.Occurs w ∧ w.bv = ∅ ∧ ω w = t) ∨ (∃ i, (ω #i).Occurs t) ∨ ∃ x, (ω &x).Occurs t := by
  induction r with
  | bvar i => right; left; exact ⟨i, h⟩
  | fvar x => right; right; exact ⟨x, h⟩
  | func f v ih =>
    rw [Rew.func', occurs_func] at h;
    rcases h with h | ⟨i, hi⟩;
    · left;
      subst h;
      exact ⟨func f v, occurs_self _, hr.1.resolve_left ht, Rew.func' _ _ _⟩
    · rcases ih i (hr.2 i) hi with ⟨w, hw, hb, he⟩ | h | h
      · left; exact ⟨w, by grind, hb, he⟩
      · right; left; exact h
      · right; right; exact h

end rew

section replaceTerm

variable [L.DecidableEq] [DecidableEq ξ]

lemma Pure.replaceTerm (hs : s.Pure F) (hu : u.Pure F)
    (h : ∀ w, s.Occurs w → w.Foreign F V → w ≠ t → ¬w.Occurs t) : (s.replaceTerm t u).Pure F := by
  induction s <;> grind [replaceTerm_of_not_occurs]

lemma Pure.replaceTerm_rew [DecidableEq ξ₁] [DecidableEq ξ₂] {ω ω' : Rew L ξ₁ n₁ ξ₂ n₂}
    {V₁ : Set ξ₁} {V₂ : Set ξ₂} {t₁ u₁ : Semiterm L ξ₁ n₁} {t₂ u₂ : Semiterm L ξ₂ n₂}
    (hb : ∀ i, (ω #i).replaceTerm t₂ u₂ = ω' #i)
    (hf : ∀ x, &x ≠ t₁ → (ω &x).replaceTerm t₂ u₂ = ω' &x)
    (hu : ω' u₁ = u₂) (ht : ω t₁ = t₂) (ht' : ∀ w, w.bv = ∅ → ω w = t₂ → w = t₁)
    (ht₁ : t₁.Foreign F V₁) (ht₂ : t₂.Foreign F V₂) {r : Semiterm L ξ₁ n₁} (hr : r.Pure F) :
    (ω r).replaceTerm t₂ u₂ = ω' (r.replaceTerm t₁ u₁) := by
  induction r with
  | bvar i =>
    have : #i ≠ t₁ := by rintro rfl; simp at ht₁;
    simp [replaceTerm_bvar, this, hb]
  | fvar x =>
    by_cases he : &x = t₁;
    · subst he; simp [ht, hu]
    · simp [replaceTerm_fvar, he, hf]
  | func f v ih =>
    by_cases he : func f v = t₁;
    · subst he; simp [ht, hu]
    · have : ω (func f v) ≠ t₂ := fun h ↦
        he <| ht' _ (hr.1.resolve_left <| by simpa [← h] using ht₂) h
      rw [Rew.func'] at this ⊢;
      simp [replaceTerm_func, he, this, Function.comp_def, ih _ (hr.2 _)]

end replaceTerm

end

end Semiterm

namespace Semiformula

def Pure (F : Set (Σ k, L.Func k)) : {n : ℕ} → Semiformula L ξ n → Prop
  | _,  rel _ v => ∀ i, (v i).Pure F
  | _, nrel _ v => ∀ i, (v i).Pure F
  | _,        ⊤ => True
  | _,        ⊥ => True
  | _,    φ ⋏ ψ => φ.Pure F ∧ ψ.Pure F
  | _,    φ ⋎ ψ => φ.Pure F ∧ ψ.Pure F
  | _,     ∀¹ φ => φ.Pure F
  | _,     ∃¹ φ => φ.Pure F

section

variable {t u : Semiterm L ξ n} (φ ψ : Semiformula L ξ n) {k : ℕ} (r : L.Rel k)
  (v : Fin k → Semiterm L ξ n)

@[simp, grind =] lemma pure_rel : (rel r v).Pure F ↔ ∀ i, (v i).Pure F := Iff.rfl

@[simp, grind =] lemma pure_nrel : (nrel r v).Pure F ↔ ∀ i, (v i).Pure F := Iff.rfl

@[simp] lemma pure_verum : (⊤ : Semiformula L ξ n).Pure F := trivial

@[simp] lemma pure_falsum : (⊥ : Semiformula L ξ n).Pure F := trivial

@[simp, grind =] lemma pure_and : (φ ⋏ ψ).Pure F ↔ φ.Pure F ∧ ψ.Pure F := Iff.rfl

@[simp, grind =] lemma pure_or : (φ ⋎ ψ).Pure F ↔ φ.Pure F ∧ ψ.Pure F := Iff.rfl

@[simp, grind =] lemma pure_all (φ : Semiformula L ξ (n + 1)) :
    (∀¹ φ).Pure F ↔ φ.Pure F := Iff.rfl

@[simp, grind =] lemma pure_exs (φ : Semiformula L ξ (n + 1)) :
    (∃¹ φ).Pure F ↔ φ.Pure F := Iff.rfl

@[simp, grind =] lemma pure_neg : (∼φ).Pure F ↔ φ.Pure F := by
  induction φ using rec' <;> simp [*]

end

section pure

variable {φ : Semiformula L ξ n}

lemma Pure.mono (h : F ⊆ F') : φ.Pure F → φ.Pure F' := by
  induction φ using rec' <;> simp_all [Semiterm.Pure.mono h]

lemma pure_of_functionSymbols_subset (h : {f | f ∈ φ.functionSymbols} ⊆ F) :
    φ.Pure F := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    exact fun i ↦ Semiterm.pure_of_symbols_subset fun f hf ↦ h (functionSymbols_rel_ss r v i hf)
  | _ => simp_all [Set.ofPred_subset]

lemma Pure.bv_eq_empty_of_occurs {t : Semiterm L ξ n} (hφ : φ.Pure F) (h : φ.Occurs t)
    (ht : t.Foreign F V) : t.bv = ∅ := by
  induction φ using rec' with
  | hrel r v | hnrel r v => grind [Semiterm.Pure.bv_eq_empty_of_occurs]
  | hall φ ih | hexs φ ih => simpa using ih hφ h (by simpa using ht)
  | hverum | hfalsum => simp_all
  | _ => grind

lemma Pure.exists_bShift_of_occurs {φ : Semiformula L ξ (n + 1)} {t : Semiterm L ξ (n + 1)}
    (hφ : φ.Pure F) (h : φ.Occurs t) (ht : t.Foreign F V) : ∃ t', t = Rew.bShift t' := by
  obtain ⟨t', rfl, -⟩ := Semiterm.exists_bShift_of_bv_eq_empty (hφ.bv_eq_empty_of_occurs h ht);
  exact ⟨t', rfl⟩

lemma Pure.rew_of {ω : Rew L ξ₁ n₁ ξ₂ n₂} {V : Set ξ₁} (hb : ∀ i, (ω #i).Pure F)
    (hf : ∀ x, (ω &x).Pure F) {φ : Semiformula L ξ₁ n₁} (hφ : φ.Pure F)
    (h : ∀ s, φ.Occurs s → s.Foreign F V → ∀ x, s.Occurs &x → (ω &x).bv = ∅) :
    (ω ▹ φ).Pure F := by
  induction φ using rec' generalizing n₂ with
  | hrel r v | hnrel r v =>
    simpa using fun i ↦ (hφ i).rew_of hb hf fun s hs ↦ h s ⟨i, hs⟩
  | hverum | hfalsum => simp
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ => grind
  | hall φ ih | hexs φ ih =>
    have hb' : ∀ i, (ω.q #i).Pure F := fun i ↦ by
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa using (hb i).rew (ω := Rew.bShift) (by simp) (by simp)
    have hf' : ∀ x, (ω.q &x).Pure F := fun x ↦ by
      simpa using (hf x).rew (ω := Rew.bShift) (by simp) (by simp)
    have h' : ∀ s, φ.Occurs s → s.Foreign F V → ∀ x, s.Occurs &x → (ω.q &x).bv = ∅ := by
      intro s hs hsf x hx;
      obtain ⟨s, rfl⟩ := hφ.exists_bShift_of_occurs hs hsf;
      simpa using h s hs (by simpa using hsf) x ((Semiterm.occurs_bShift_iff (t := &x)).mp hx)
    simpa using ih hb' hf' hφ h'

lemma Pure.rew {ω : Rew L ξ₁ n₁ ξ₂ n₂} (hb : ∀ i, (ω #i).Pure F) (hf : ∀ x, (ω &x).bv = ∅)
    {φ : Semiformula L ξ₁ n₁} : φ.Pure F → (ω ▹ φ).Pure F := fun hφ ↦
  hφ.rew_of (V := ∅) hb (fun x ↦ Semiterm.pure_of_bv_eq_empty (hf x)) fun _ _ _ x _ ↦ hf x

@[simp, grind ←] lemma Pure.shift {φ : Semiproposition L n} : φ.Pure F → (shift φ).Pure F :=
  Pure.rew (by simp) (by simp)

@[simp, grind ←] lemma Pure.free {φ : Semiproposition L (n + 1)} : φ.Pure F → (free φ).Pure F :=
  Pure.rew (fun i ↦ by cases i using Fin.lastCases <;> simp) (by simp)

@[simp, grind ←] lemma Pure.subst {φ : Semiformula L ξ 1} {t : Semiterm L ξ n} (ht : t.Pure F) :
    φ.Pure F → (φ/[t]).Pure F :=
  Pure.rew (fun i ↦ by simpa [Fin.fin_one_eq_zero i] using ht) (by simp)

end pure

section occurs

variable {φ : Semiformula L ξ n} {t : Semiterm L ξ n}

lemma not_occurs_of_foreign [DecidableEq ξ] (hF : {f | f ∈ φ.functionSymbols} ⊆ F)
    (hV : {x | φ.FVar? x} ⊆ V) (ht : t.Foreign F V) : ¬φ.Occurs t := by
  cases t with
  | bvar => exact ht.elim;
  | fvar x => exact fun hocc ↦ ht <| hV <| occurs_fvar_iff_fvar?.mp hocc;
  | func f v => exact fun hocc ↦ ht <| hF <| hocc.symbols_subset (by simp);

lemma functionSymbols_subset_of_pure (hφ : φ.Pure F)
    (h : ∀ t, φ.Occurs t → ¬t.Foreign F V) : {f | f ∈ φ.functionSymbols} ⊆ F := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    simp only [functionSymbols_rel, functionSymbols_nrel, Set.ofPred_subset, Multiset.mem_sum,
      Finset.mem_univ, true_and, forall_exists_index]
    exact fun f i hf ↦ Semiterm.symbols_subset_of_not_foreign (fun t ht ↦ h t ⟨i, ht⟩) hf
  | hverum | hfalsum => simp
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ => grind
  | hall φ ih | hexs φ ih =>
    have h' : ∀ t, φ.Occurs t → ¬t.Foreign F V := by
      intro t ht hf;
      obtain ⟨t, rfl⟩ := hφ.exists_bShift_of_occurs ht hf;
      exact h t ht (by simpa using hf)
    simpa using ih hφ h'

lemma Pure.occurs_rew {ω : Rew L ξ₁ n₁ ξ₂ n₂} {V : Set ξ₂} {φ : Semiformula L ξ₁ n₁}
    {t : Semiterm L ξ₂ n₂} (hφ : φ.Pure F) (ht : t.Foreign F V) (h : (ω ▹ φ).Occurs t) :
    (∃ w, φ.Occurs w ∧ w.bv = ∅ ∧ ω w = t) ∨ (∃ i, (ω #i).Occurs t) ∨ ∃ x, (ω &x).Occurs t := by
  induction φ using rec' generalizing n₂ with
  | hrel r v | hnrel r v =>
    obtain ⟨i, hi⟩ : ∃ i, (ω (v i)).Occurs t := by simpa using h;
    rcases (hφ i).occurs_rew ht hi with ⟨w, hw, hb, he⟩ | h | h;
    · left; exact ⟨w, ⟨i, hw⟩, hb, he⟩
    · right; left; exact h
    · right; right; exact h
  | hverum | hfalsum => simp at h
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    rcases (by simpa using h : (ω ▹ φ).Occurs t ∨ (ω ▹ ψ).Occurs t) with h | h <;> grind
  | hall φ ih | hexs φ ih =>
    rcases ih (ω := ω.q) (t := Rew.bShift t) hφ (by simpa using ht) (by simpa using h) with
      ⟨w, hw, hb, he⟩ | ⟨i, hi⟩ | ⟨x, hx⟩
    · obtain ⟨w, rfl, hb'⟩ := Semiterm.exists_bShift_of_bv_eq_empty hb;
      left; exact ⟨w, hw, hb', Semiterm.bShift_injective (by simpa using he)⟩
    · cases i using Fin.cases with
      | zero => exact absurd hi.symm (Rew.bShift_ne_zero t)
      | succ i => right; left; exact ⟨i, by simpa using hi⟩
    · right; right; exact ⟨x, by simpa using hx⟩

lemma not_occurs_free_of_pure {φ : Semiproposition L 1} {t : SyntacticTerm L} (hφ : φ.Pure F)
    (ht : t.Foreign F Set.univ) (h₀ : t.FVar? 0) : ¬(free φ).Occurs t := by
  intro h;
  rcases hφ.occurs_rew ht h with ⟨w, hw, hb, rfl⟩ | ⟨i, hi⟩ | ⟨x, hx⟩;
  · obtain ⟨w, rfl, -⟩ := Semiterm.exists_bShift_of_bv_eq_empty hb;
    rcases Semiterm.fvar?_rew (ω := Rew.shift) (t := w) (by simpa using h₀) with
      ⟨i, hi⟩ | ⟨z, -, hz⟩
    · simp at hi
    · simp at hz
  · simp at hi;
    simp [← hi] at ht
  · simp at hx;
    simp [← hx] at ht

end occurs

section replaceTerm

variable [L.DecidableEq] [DecidableEq ξ] {t u : Semiterm L ξ n} (φ ψ : Semiformula L ξ n)
  {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n)

lemma Pure.replaceTerm {φ : Semiformula L ξ n} (hφ : φ.Pure F) (hu : u.Pure F)
    (h : ∀ w, φ.Occurs w → w.Foreign F V → w ≠ t → ¬w.Occurs t) : (φ.replaceTerm t u).Pure F := by
  induction φ using rec' with
  | hrel r v | hnrel r v => exact fun i ↦ (hφ i).replaceTerm hu fun w hw ↦ h w ⟨i, hw⟩
  | hverum | hfalsum => simp
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ => grind
  | hall φ ih | hexs φ ih =>
    have h' : ∀ w, φ.Occurs w → w.Foreign F V → w ≠ Rew.bShift t → ¬w.Occurs (Rew.bShift t) := by
      intro w hw hf hne;
      obtain ⟨w, rfl⟩ := hφ.exists_bShift_of_occurs hw hf;
      simpa using h w hw (by simpa using hf) (by rintro rfl; exact hne rfl)
    exact ih hφ (hu.rew (ω := Rew.bShift) (by simp) (by simp)) h'

section rew

variable [DecidableEq ξ₁] [DecidableEq ξ₂]

lemma Pure.replaceTerm_rew {ω ω' : Rew L ξ₁ n₁ ξ₂ n₂} {V₁ : Set ξ₁} {V₂ : Set ξ₂}
    {t₁ u₁ : Semiterm L ξ₁ n₁} {t₂ u₂ : Semiterm L ξ₂ n₂}
    (hb : ∀ i, (ω #i).replaceTerm t₂ u₂ = ω' #i)
    (hf : ∀ x, &x ≠ t₁ → (ω &x).replaceTerm t₂ u₂ = ω' &x)
    (hu : ω' u₁ = u₂) (ht : ω t₁ = t₂) (ht' : ∀ w, w.bv = ∅ → ω w = t₂ → w = t₁)
    (ht₁ : t₁.Foreign F V₁) (ht₂ : t₂.Foreign F V₂) {φ : Semiformula L ξ₁ n₁} (hφ : φ.Pure F) :
    (ω ▹ φ).replaceTerm t₂ u₂ = ω' ▹ φ.replaceTerm t₁ u₁ := by
  induction φ using rec' generalizing n₂ with
  | hrel r v | hnrel r v =>
    simp [Function.comp_def, Semiterm.Pure.replaceTerm_rew hb hf hu ht ht' ht₁ ht₂ (hφ _)]
  | hall φ ih | hexs φ ih =>
    have hb' : ∀ i, (ω.q #i).replaceTerm (Rew.bShift t₂) (Rew.bShift u₂) = ω'.q #i := by
      intro i;
      cases i using Fin.cases with
      | zero => simp [Semiterm.replaceTerm_bvar, (Rew.bShift_ne_zero t₂).symm]
      | succ i => simp [hb]
    have ht'' : ∀ w, w.bv = ∅ → ω.q w = Rew.bShift t₂ → w = Rew.bShift t₁ := by
      intro w hw e;
      obtain ⟨w, rfl, hw'⟩ := Semiterm.exists_bShift_of_bv_eq_empty hw;
      rw [ht' w hw' (Semiterm.bShift_injective (by simpa using e))]
    simpa using ih (ω := ω.q) (ω' := ω'.q) hb'
      (fun x hx ↦ by simp [hf x (by rintro rfl; simp at hx)]) (by simp [hu])
      (by simp [ht]) ht''
      (by simpa using ht₁) (by simpa using ht₂) hφ
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    simp [ihφ hb hf hu ht ht' ht₁ ht₂ hφ.1, ihψ hb hf hu ht ht' ht₁ ht₂ hφ.2]
  | hverum | hfalsum => simp

end rew

lemma replaceTerm_subst {φ : Semiformula L ξ 1} {t : Semiterm L ξ 0} (hφ : φ.Pure F)
    (ht : t.Foreign F V) (s u : Semiterm L ξ 0) :
    (φ/[s]).replaceTerm t u =
      (φ.replaceTerm (Rew.bShift t) (Rew.bShift u))/[s.replaceTerm t u] := by
  have hf : ∀ x, &x ≠ Rew.bShift t → (&x : Semiterm L ξ 0).replaceTerm t u = &x := fun x hx ↦ by
    have : &x ≠ t := by rintro rfl; simp at hx;
    simp [Semiterm.replaceTerm_fvar, this]
  have ht' : ∀ w, w.bv = ∅ → Rew.subst ![s] w = t → w = Rew.bShift t := by
    intro w hw e;
    obtain ⟨w, rfl, -⟩ := Semiterm.exists_bShift_of_bv_eq_empty hw;
    simp_all
  exact hφ.replaceTerm_rew (ω := Rew.subst ![s]) (ω' := Rew.subst ![s.replaceTerm t u])
    (fun i ↦ by simp) (by simpa using hf) (by simp) (by simp) ht'
    (by simpa using ht) ht

end replaceTerm

section abstractTerm

variable [L.DecidableEq]

variable {φ : Proposition L} {s t : SyntacticTerm L}

lemma Pure.abstractTerm {V : Set ℕ} (hφ : φ.Pure F)
    (h : ∀ s, φ.Occurs s → s.Foreign F V → s ≠ t → ¬s.Occurs t) :
    (φ.abstractTerm t).Pure F := by
  have hφ' : (Rew.bShift ▹ φ).Pure F := hφ.rew (by simp) (by simp);
  apply hφ'.replaceTerm (V := V) (by simp);
  intro w hw hf hne;
  obtain ⟨w, rfl⟩ := hφ'.exists_bShift_of_occurs hw hf;
  have := (occurs_rew_iff (ω' := Rew.subst ![&0]) (by simp) (by simp) (by simp)).mp hw;
  simpa using h w this (by simpa using hf) (by rintro rfl; exact hne rfl)

end abstractTerm

end Semiformula

end

/-! ### Replacing foreign terms in derivations -/

namespace LK

variable [L.DecidableEq] {F : Set (Σ k, L.Func k)} {V : Set ℕ} {Δ : LK.Sequent L}

lemma Derivation.IsCutFree.derivable_replaceTerm
    {d : ⊢ᴸᴷ¹ Δ} (hd : IsCutFree d) (hΔ : ∀ φ ∈ Δ, φ.Pure F) {t : SyntacticTerm L}
    (ht : t.Foreign F V) (u : SyntacticTerm L) : LK.Derivable (Δ.map (·.replaceTerm t u)) := by
  induction hd generalizing t u V with
  | identity r v => exact ⟨(LK.Derivation.identity r fun i ↦ (v i).replaceTerm t u).cast (by simp)⟩
  | verum => exact ⟨LK.Derivation.verum.cast (by simp)⟩
  | @or Γ φ ψ _ _ ih =>
    have : LK.Derivable (Γ.map (·.replaceTerm t u) + ⦃φ.replaceTerm t u, ψ.replaceTerm t u⦄) := by
      simpa using ih (by simp_all [or_imp, forall_and]) ht u;
    simpa using this.or;
  | @and Γ φ ψ _ _ _ _ ih₁ ih₂ =>
    have h₁ : LK.Derivable (Γ.map (·.replaceTerm t u) + ⦃φ.replaceTerm t u⦄) := by
      simpa using ih₁ (by simp_all [or_imp, forall_and]) ht u;
    have h₂ : LK.Derivable (Γ.map (·.replaceTerm t u) + ⦃ψ.replaceTerm t u⦄) := by
      simpa using ih₂ (by simp_all [or_imp, forall_and]) ht u;
    simpa using h₁.and h₂;
  | @all Γ φ _ _ ih =>
    have : LK.Derivable ((Γ.map (·.replaceTerm t u))⁺ +
        ⦃(φ.replaceTerm (Rew.bShift t) (Rew.bShift u)).free⦄) := by
      simpa [Rewriting.shifts, Multiset.map_map] using
        ih (t := Rew.shift t) (V := ∅) (by simp_all [Rewriting.shifts, or_imp, forall_and])
          (by cases t <;> simp_all) (Rew.shift u);
    simpa using this.all;
  | @exs Γ φ s _ _ ih =>
    have hφ : φ.Pure F := hΔ (∃¹ φ) (by simp);
    have : LK.Derivable (Γ.map (·.replaceTerm t u) +
        ⦃(φ.replaceTerm (Rew.bShift t) (Rew.bShift u))/[s.replaceTerm t u]⦄) := by
      simpa [Semiformula.replaceTerm_subst hφ ht] using ih (by simp_all [or_imp]) ht u;
    simpa using this.exs;
  | @contraction Γ φ _ _ ih =>
    obtain ⟨d⟩ := ih (by simp_all [or_imp, forall_and]) ht u;
    exact ⟨(LK.Derivation.contraction (Γ := Γ.map (·.replaceTerm t u))
      (φ := φ.replaceTerm t u) (d.cast (by simp))).cast (by simp)⟩
  | @weakening Γ φ _ _ ih =>
    obtain ⟨d⟩ := ih (by simp_all [or_imp, forall_and]) ht u;
    exact ⟨(d.weakening (φ := φ.replaceTerm t u)).cast (by simp)⟩

namespace Derivable

variable {Γ : LK.Sequent L} {φ : Proposition L} {t : SyntacticTerm L}

lemma replaceTerm (hΓ : ∀ φ ∈ Γ, φ.Pure F) (ht : t.Foreign F V) (u : SyntacticTerm L) :
    LK.Derivable Γ → LK.Derivable (Γ.map (·.replaceTerm t u)) := fun ⟨d⟩ ↦
  (LK.Derivation.Canonical.hauptsatz d).property.derivable_replaceTerm hΓ ht u

lemma all_abstractTerm (hΓ : ∀ ψ ∈ Γ, ψ.Pure F) (hφ : φ.Pure F) (ht : t.Foreign F V)
    (hΓt : ∀ ψ ∈ Γ, ¬ψ.Occurs t) :
    LK.Derivable (Γ + ⦃φ⦄) → LK.Derivable (Γ + ⦃∀¹ φ.abstractTerm t⦄) := by
  intro h;
  set m := (Γ + ⦃φ⦄).newVar;
  obtain ⟨d⟩ := h.replaceTerm (by simpa [or_imp, forall_and] using ⟨hΓ, hφ⟩) ht &m;
  have hΓ' : Γ.map (·.replaceTerm t &m) = Γ :=
    (Multiset.map_congr (g := id) rfl fun ψ hψ ↦
      Semiformula.replaceTerm_of_not_occurs (hΓt ψ hψ)).trans Γ.map_id;
  exact ⟨LK.Derivation.generalizeByNewVar (m := m)
    (fun h ↦ LK.Sequent.not_fvar?_newVar (by simp) (Semiformula.fvar?_of_fvar?_abstractTerm h))
    (fun ψ hψ ↦ LK.Sequent.not_fvar?_newVar (by simp [hψ])) (d.cast (by simp [hΓ']))⟩

lemma exs_abstractTerm (t : SyntacticTerm L) :
    LK.Derivable (Γ + ⦃∼φ⦄) → LK.Derivable (Γ + ⦃∼(∀¹ φ.abstractTerm t)⦄) := fun h ↦ by
  simpa using LK.Derivable.exs (Γ := Γ) (φ := ∼φ.abstractTerm t) t (by simpa using h)

end Derivable

end LK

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
  {φ ψ : Proposition L} {t : SyntacticTerm L}

variable [L.DecidableEq]

structure Interpolant (F₁ F₂ : Set (Σ k, L.Func k)) (Γ₁ Γ₂ : LK.Sequent L) where
  formula : Proposition L
  left : LK.Derivable (Γ₁ + ⦃formula⦄)
  right : LK.Derivable (Γ₂ + ⦃∼formula⦄)
  pure : formula.Pure (F₁ ∩ F₂)
  posRel : formula.posRels ⊆ Γ₁.negRels ∩ Γ₂.posRels
  negRel : formula.negRels ⊆ Γ₁.posRels ∩ Γ₂.negRels

namespace Interpolant

attribute [coe] formula

instance : CoeOut (Interpolant F₁ F₂ Γ₁ Γ₂) (Proposition L) := ⟨formula⟩

attribute [grind! .] posRel negRel

@[simps formula]
def swap (I : Interpolant F₂ F₁ Γ₂ Γ₁) : Interpolant F₁ F₂ Γ₁ Γ₂ where
  formula := ∼I.formula
  left := I.right
  right := by simpa using I.left
  pure := by simpa [Set.inter_comm] using I.pure
  posRel := by simpa [Multiset.subset_iff, and_comm] using I.negRel
  negRel := by simpa [Multiset.subset_iff, and_comm] using I.posRel

@[simps formula]
def allAbstractTerm (I : Interpolant F₁ F₂ Γ₁ Γ₂) (h₁ : ∀ φ ∈ Γ₁, φ.Pure F₁)
    (ht : t.Foreign F₁ V₁) (hΓ : ∀ φ ∈ Γ₁, ¬φ.Occurs t)
    (hmax : ∀ s, I.formula.Occurs s → s.Foreign (F₁ ∩ F₂) (V₁ ∩ V₂) → s ≠ t → ¬s.Occurs t) :
    Interpolant F₁ F₂ Γ₁ Γ₂ where
  formula := ∀¹ I.formula.abstractTerm t
  left := I.left.all_abstractTerm h₁ (I.pure.mono Set.inter_subset_left) ht hΓ
  right := I.right.exs_abstractTerm t
  pure := I.pure.abstractTerm hmax
  posRel := by grind
  negRel := by grind

@[simps formula]
def exsAbstractTerm (I : Interpolant F₁ F₂ Γ₁ Γ₂) (h₂ : ∀ φ ∈ Γ₂, φ.Pure F₂)
    (ht : t.Foreign F₂ V₂) (hΓ : ∀ φ ∈ Γ₂, ¬φ.Occurs t)
    (hmax : ∀ s, I.formula.Occurs s → s.Foreign (F₁ ∩ F₂) (V₁ ∩ V₂) → s ≠ t → ¬s.Occurs t) :
    Interpolant F₁ F₂ Γ₁ Γ₂ where
  formula := ∃¹ I.formula.abstractTerm t
  left := by simpa using LK.Derivable.exs_abstractTerm (φ := ∼I.formula) t (by simpa using I.left)
  right := by
    simpa using
      I.right.all_abstractTerm h₂ (by simpa using I.pure.mono Set.inter_subset_right) ht hΓ
  pure := I.pure.abstractTerm hmax
  posRel := by grind
  negRel := by grind

def orLeft (hφ : φ ⋎ ψ ∈ Γ₁) (I : Interpolant F₁ F₂ (Γ₁ + ⦃φ, ψ⦄) Γ₂) :
    Interpolant F₁ F₂ Γ₁ Γ₂ where
  formula := I.formula
  left := by
    have : LK.Derivable (Γ₁ + ⦃I.formula⦄ + ⦃φ ⋎ ψ⦄) := .or <| I.left.of_subset (by grind);
    exact this.of_subset (by grind);
  right := I.right
  pure := I.pure
  posRel := by grind
  negRel := by grind

def andLeft (hφ : φ ⋏ ψ ∈ Γ₁) (I₁ : Interpolant F₁ F₂ (Γ₁ + ⦃φ⦄) Γ₂)
    (I₂ : Interpolant F₁ F₂ (Γ₁ + ⦃ψ⦄) Γ₂) : Interpolant F₁ F₂ Γ₁ Γ₂ where
  formula := I₁.formula ⋎ I₂.formula
  left := by
    have : LK.Derivable (Γ₁ + ⦃I₁.formula, I₂.formula⦄ + ⦃φ ⋏ ψ⦄) :=
      .and (I₁.left.of_subset (by grind)) (I₂.left.of_subset (by grind));
    exact .or <| this.of_subset (by grind);
  right := by simpa using I₁.right.and I₂.right
  pure := ⟨I₁.pure, I₂.pure⟩
  posRel := by grind
  negRel := by grind

def exsLeft {φ : Semiproposition L 1} (hφ : ∃¹ φ ∈ Γ₁)
    (I : Interpolant F₁ F₂ (Γ₁ + ⦃φ/[t]⦄) Γ₂) : Interpolant F₁ F₂ Γ₁ Γ₂ where
  formula := I.formula
  left := by
    have : LK.Derivable (Γ₁ + ⦃I.formula⦄ + ⦃∃¹ φ⦄) := .exs t <| I.left.of_subset (by grind);
    exact this.of_subset (by grind);
  right := I.right
  pure := I.pure
  posRel := by grind
  negRel := by grind

section

variable [DecidablePred (· ∈ F₁)] [DecidablePred (· ∈ F₂)] [DecidablePred (· ∈ V₁)]
  [DecidablePred (· ∈ V₂)]

noncomputable def abstractForeign (I : Interpolant F₁ F₂ Γ₁ Γ₂) (P : SyntacticTerm L → Prop)
    [DecidablePred P] (hP : ∀ s t : SyntacticTerm L, s.Occurs t → P t → P s)
    (h₁ : ∀ φ ∈ Γ₁, φ.Pure F₁) (h₂ : ∀ φ ∈ Γ₂, φ.Pure F₂)
    (hV₁ : ∀ t, I.formula.Occurs t → P t → t.Foreign F₁ V₁ → ∀ φ ∈ Γ₁, ¬φ.Occurs t)
    (hV₂ : ∀ t, I.formula.Occurs t → P t → t.Foreign F₂ V₂ → ∀ φ ∈ Γ₂, ¬φ.Occurs t) :
    Interpolant F₁ F₂ Γ₁ Γ₂ :=
  match _h : (I.formula.subterms.filter fun t ↦ t.Foreign (F₁ ∩ F₂) (V₁ ∩ V₂) ∧ P t).toList
    |>.argmax (·.complexity) with
  | none => I
  | some t =>
    have ht : I.formula.Occurs t ∧ t.Foreign (F₁ ∩ F₂) (V₁ ∩ V₂) ∧ P t := by
      simpa using List.argmax_mem _h;
    have hmax : ∀ s, I.formula.Occurs s → s.Foreign (F₁ ∩ F₂) (V₁ ∩ V₂) → s ≠ t → ¬s.Occurs t :=
      fun s hs hf hne hst ↦ (hst.complexity_lt hne).not_ge <|
        List.le_of_mem_argmax (by simpa using ⟨hs, hf, hP s t hst ht.2.2⟩) _h;
    if hF : t.Foreign F₁ V₁ then
      (I.allAbstractTerm h₁ hF (hV₁ t ht.1 ht.2.2 hF) hmax).abstractForeign P hP h₁ h₂
        (by grind [allAbstractTerm_formula]) (by grind [allAbstractTerm_formula])
    else
      (I.exsAbstractTerm h₂ (by grind) (hV₂ t ht.1 ht.2.2 (by grind)) hmax).abstractForeign
        P hP h₁ h₂
        (by grind [exsAbstractTerm_formula]) (by grind [exsAbstractTerm_formula])
termination_by I.formula.subterms.card
decreasing_by
  all_goals
    simp only [allAbstractTerm_formula, exsAbstractTerm_formula];
    exact Finset.card_lt_card
      ⟨fun s hs ↦ by simpa using (Semiformula.occurs_abstractTerm (by simpa using hs)).1,
        fun h ↦ (Semiformula.occurs_abstractTerm (by simpa using h (by simpa using ht.1))).2
          (by simp)⟩

lemma not_of_occurs_abstractForeign {I : Interpolant F₁ F₂ Γ₁ Γ₂} {P : SyntacticTerm L → Prop}
    [DecidablePred P] {hP : ∀ s t : SyntacticTerm L, s.Occurs t → P t → P s}
    {h₁ : ∀ φ ∈ Γ₁, φ.Pure F₁} {h₂ : ∀ φ ∈ Γ₂, φ.Pure F₂}
    {hV₁ : ∀ t, I.formula.Occurs t → P t → t.Foreign F₁ V₁ → ∀ φ ∈ Γ₁, ¬φ.Occurs t}
    {hV₂ : ∀ t, I.formula.Occurs t → P t → t.Foreign F₂ V₂ → ∀ φ ∈ Γ₂, ¬φ.Occurs t}
    (h : (I.abstractForeign P hP h₁ h₂ hV₁ hV₂).formula.Occurs t)
    (ht : t.Foreign (F₁ ∩ F₂) (V₁ ∩ V₂)) : ¬P t := by
  fun_induction I.abstractForeign P hP h₁ h₂ hV₁ hV₂ with
  | case1 I _ _ hn =>
    have : ∀ t, I.formula.Occurs t → t.Foreign (F₁ ∩ F₂) (V₁ ∩ V₂) → ¬P t := by
      simpa [List.argmax_eq_none, Finset.filter_eq_empty_iff] using hn;
    exact this t h ht;
  | _ => rename_i ih; exact ih h;

end

noncomputable def abstractEigen [DecidablePred (· ∈ F₁)] [DecidablePred (· ∈ F₂)]
    {φ : Semiproposition L 1} (hφ : ∀¹ φ ∈ Γ₁)
    (h₁ : ∀ ψ ∈ Γ₁, ψ.Pure F₁) (h₂ : ∀ ψ ∈ Γ₂, ψ.Pure F₂)
    (I : Interpolant F₁ F₂ (Γ₁⁺ + ⦃φ.free⦄) Γ₂⁺) : Interpolant F₁ F₂ Γ₁ Γ₂ :=
  let J := I.abstractForeign (V₁ := Set.univ) (V₂ := ∅) (·.FVar? 0)
    (fun _ _ hst ht ↦ hst.fvar? ht) (by grind [Rewriting.shifts]) (by grind [Rewriting.shifts])
    (by grind [Rewriting.shifts, Semiformula.not_occurs_free_of_pure])
    (by grind [Rewriting.shifts]);
  have hθ : Rewriting.shift (Rew.rewriteMap Nat.pred ▹ J.formula) = J.formula :=
    Semiformula.shift_rewriteMap_pred fun h₀ ↦
      not_of_occurs_abstractForeign (Semiformula.occurs_fvar_iff_fvar?.mpr h₀) (by simp) (by simp);
  { formula := Rew.rewriteMap Nat.pred ▹ J.formula
    left := by
      have : LK.Derivable ((Γ₁ + ⦃Rew.rewriteMap Nat.pred ▹ J.formula⦄)⁺ + ⦃φ.free⦄) := by
        simpa [hθ, add_right_comm] using J.left;
      exact this.all.of_subset (by grind)
    right := .unshift <| by simpa [hθ] using J.right
    pure := J.pure.rew (by simp) (by simp)
    posRel := by grind
    negRel := by grind }

end Interpolant

/--
- [Mae60]
- [Tak87]
-/
noncomputable def interpolantOf (F₁ F₂ : Set (Σ k, L.Func k)) [DecidablePred (· ∈ F₁)]
    [DecidablePred (· ∈ F₂)] (Γ₁ Γ₂ : LK.Sequent L) :
    {Δ : LK.Sequent L} → (d : ⊢ᴸᴷ¹ Δ) → d.IsCutFree → Δ ⊆ Γ₁ + Γ₂ →
      (∀ φ ∈ Γ₁, φ.Pure F₁) → (∀ φ ∈ Γ₂, φ.Pure F₂) → Interpolant F₁ F₂ Γ₁ Γ₂
  | _, .identity r v, _, h, _, _ =>
    have hr : .rel r v ∈ Γ₁ + Γ₂ := h (by simp);
    have hn : .nrel r v ∈ Γ₁ + Γ₂ := h (by simp);
    if hr₁ : .rel r v ∈ Γ₁ then
      if hn₁ : .nrel r v ∈ Γ₁ then
        ⟨⊥, .identity r v (by simp [hr₁]) (by simp [hn₁]), .verum (by simp), by simp, by simp,
          by simp⟩
      else
        ⟨.nrel r v, .identity r v (by simp [hr₁]) (by simp), .identity r v (by simp) (by simp_all),
          by simp, by simp, by grind⟩
    else if hn₂ : .nrel r v ∈ Γ₂ then
      ⟨⊤, .verum (by simp), .identity r v (by simp_all) (by simp [hn₂]), by simp, by simp, by simp⟩
    else
      ⟨.rel r v, .identity r v (by simp) (by simp_all), .identity r v (by simp_all) (by simp),
        by simp, by grind, by simp⟩
  | _, .verum, _, _, _, _ =>
    if h₁' : ⊤ ∈ Γ₁ then ⟨⊥, .verum (by simp [h₁']), .verum (by simp), by simp, by simp, by simp⟩
    else ⟨⊤, .verum (by simp), .verum (by simp_all), by simp, by simp, by simp⟩
  | _, .or (φ := φ) (ψ := ψ) d, hd, h, h₁, h₂ =>
    if hφ : φ ⋎ ψ ∈ Γ₁ then
      (interpolantOf F₁ F₂ (Γ₁ + ⦃φ, ψ⦄) Γ₂ d (by simpa using hd)
        (fun x ↦ by have := @h x; grind) (by grind) h₂).orLeft hφ
    else
      have hφ₂ : φ ⋎ ψ ∈ Γ₂ := by have := @h (φ ⋎ ψ); grind;
      (interpolantOf F₂ F₁ (Γ₂ + ⦃φ, ψ⦄) Γ₁ d (by simpa using hd)
        (fun x ↦ by have := @h x; grind) (by grind) h₁).orLeft hφ₂ |>.swap
  | _, .and (φ := φ) (ψ := ψ) d₁ d₂, hd, h, h₁, h₂ =>
    if hφ : φ ⋏ ψ ∈ Γ₁ then
      Interpolant.andLeft hφ
        (interpolantOf F₁ F₂ (Γ₁ + ⦃φ⦄) Γ₂ d₁ (by simp_all) (fun x ↦ by have := @h x; grind)
          (by grind) h₂)
        (interpolantOf F₁ F₂ (Γ₁ + ⦃ψ⦄) Γ₂ d₂ (by simp_all) (fun x ↦ by have := @h x; grind)
          (by grind) h₂)
    else
      have hφ₂ : φ ⋏ ψ ∈ Γ₂ := by have := @h (φ ⋏ ψ); grind;
      Interpolant.swap <| Interpolant.andLeft hφ₂
        (interpolantOf F₂ F₁ (Γ₂ + ⦃φ⦄) Γ₁ d₁ (by simp_all) (fun x ↦ by have := @h x; grind)
          (by grind) h₁)
        (interpolantOf F₂ F₁ (Γ₂ + ⦃ψ⦄) Γ₁ d₂ (by simp_all) (fun x ↦ by have := @h x; grind)
          (by grind) h₁)
  | _, .all (Γ := Γ) (φ := φ) d, hd, h, h₁, h₂ =>
    have : ∀ y ∈ Γ, y ∈ Γ₁ + Γ₂ := fun y hy ↦ h (by simp [hy]);
    if hφ : ∀¹ φ ∈ Γ₁ then
      (interpolantOf F₁ F₂ (Γ₁⁺ + ⦃φ.free⦄) Γ₂⁺ d (by simpa using hd) (by grind [Rewriting.shifts])
        (by grind [Rewriting.shifts]) (by grind [Rewriting.shifts])).abstractEigen hφ h₁ h₂
    else
      have hφ₂ : ∀¹ φ ∈ Γ₂ := by have := @h (∀¹ φ); grind;
      (interpolantOf F₂ F₁ (Γ₂⁺ + ⦃φ.free⦄) Γ₁⁺ d (by simpa using hd) (by grind [Rewriting.shifts])
        (by grind [Rewriting.shifts]) (by grind [Rewriting.shifts])).abstractEigen hφ₂ h₂ h₁ |>.swap
  | _, .exs (φ := φ) (t := t) d, hd, h, h₁, h₂ =>
    if hφ : ∃¹ φ ∈ Γ₁ then
      (interpolantOf F₁ F₂ (Γ₁ + ⦃φ/[t]⦄) Γ₂ d (by simpa using hd)
        (fun x ↦ by have := @h x; grind) (by grind) h₂).exsLeft hφ
    else
      have hφ₂ : ∃¹ φ ∈ Γ₂ := by have := @h (∃¹ φ); grind;
      (interpolantOf F₂ F₁ (Γ₂ + ⦃φ/[t]⦄) Γ₁ d (by simpa using hd)
        (fun x ↦ by have := @h x; grind) (by grind) h₁).exsLeft hφ₂ |>.swap
  | _, .contraction d, hd, h, h₁, h₂ =>
    interpolantOf F₁ F₂ Γ₁ Γ₂ d (by simpa using hd) (fun x hx ↦ h (by simp_all)) h₁ h₂
  | _, .weakening d, hd, h, h₁, h₂ =>
    interpolantOf F₁ F₂ Γ₁ Γ₂ d (by simpa using hd) (fun x hx ↦ h (by simp_all)) h₁ h₂
  | _, .cut _ _, hd, _, _, _ => absurd hd (by simp)

variable {φ ψ : Proposition L} (h : 𝐋𝐊¹ ⊢ φ 🡒 ψ)

/--
- [Lyn59]
-/
noncomputable def interpolant :
    Interpolant {f | f ∈ φ.functionSymbols} {f | f ∈ ψ.functionSymbols} ⦃∼φ⦄ ⦃ψ⦄ :=
  have h₁ : ∀ χ ∈ (⦃∼φ⦄ : LK.Sequent L), χ.Pure {f | f ∈ φ.functionSymbols} := by
    simpa using Semiformula.pure_of_functionSymbols_subset subset_rfl
  have h₂ : ∀ χ ∈ (⦃ψ⦄ : LK.Sequent L), χ.Pure {f | f ∈ ψ.functionSymbols} := by
    simpa using Semiformula.pure_of_functionSymbols_subset subset_rfl
  have d := Derivation.Canonical.hauptsatz (LK.Proof.provable_imp_iff.mp h).some
  (interpolantOf _ _ _ _ d.val d.property (by simp) h₁ h₂).abstractForeign
    (V₁ := {x | φ.FVar? x}) (V₂ := {x | ψ.FVar? x}) (fun _ ↦ True) (by simp) h₁ h₂
    (fun _ _ _ ht ↦ by
      simpa using Semiformula.not_occurs_of_foreign (φ := ∼φ) (by simp) (by simp) ht)
    (fun _ _ _ ht ↦ by simpa using Semiformula.not_occurs_of_foreign subset_rfl subset_rfl ht)

@[simp] theorem provable_imp_interpolant : 𝐋𝐊¹ ⊢ φ 🡒 interpolant h :=
  LK.Proof.provable_imp_iff.mpr (interpolant h).left

@[simp] theorem provable_interpolant_imp : 𝐋𝐊¹ ⊢ interpolant h 🡒 ψ :=
  LK.Proof.provable_imp_iff.mpr <| by simpa [add_comm] using (interpolant h).right

theorem freeVariables_interpolant_subset :
    (interpolant h : Proposition L).freeVariables ⊆ φ.freeVariables ∩ ψ.freeVariables :=
  fun x hx ↦ by
    simpa using mt (Interpolant.not_of_occurs_abstractForeign (P := fun _ ↦ True)
      (Semiformula.occurs_fvar_iff_fvar?.mpr hx)) (not_not.mpr trivial)

theorem functionSymbols_interpolant_subset :
    (interpolant h : Proposition L).functionSymbols ⊆ φ.functionSymbols ∩ ψ.functionSymbols :=
  fun _ hf ↦ Multiset.mem_inter.mpr <| Semiformula.functionSymbols_subset_of_pure
    (interpolant h).pure
    (fun _ ht hf ↦ Interpolant.not_of_occurs_abstractForeign (P := fun _ ↦ True) ht hf trivial) hf

theorem posRels_interpolant_subset :
    (interpolant h : Proposition L).posRels ⊆ φ.posRels ∩ ψ.posRels := by
  simpa using (interpolant h).posRel

theorem negRels_interpolant_subset :
    (interpolant h : Proposition L).negRels ⊆ φ.negRels ∩ ψ.negRels := by
  simpa using (interpolant h).negRel

end LK

end FFL.FirstOrder

end
