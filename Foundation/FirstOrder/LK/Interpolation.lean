module

public import Foundation.FirstOrder.LK.Completeness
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

def IsForeign (F : Set (Σ k, L.Func k)) (V : Set ξ) : Semiterm L ξ n → Prop
  |       #_ => False
  |       &x => x ∉ V
  | func f _ => ⟨_, f⟩ ∉ F

def IsPure (F : Set (Σ k, L.Func k)) : Semiterm L ξ n → Prop
  |       #_ => True
  |       &_ => True
  | func f v => (⟨_, f⟩ ∈ F ∨ (func f v).bv = ∅) ∧ ∀ i, (v i).IsPure F

section

variable {s t u w : Semiterm L ξ n} {k : ℕ} (f : L.Func k) (v : Fin k → Semiterm L ξ n)

@[simp, grind .] lemma isForeign_bvar (x : Fin n) : ¬(#x : Semiterm L ξ n).IsForeign F V := id

@[simp, grind =] lemma isForeign_fvar (x : ξ) : (&x : Semiterm L ξ n).IsForeign F V ↔ x ∉ V :=
  Iff.rfl

@[simp, grind =] lemma isForeign_func : (func f v).IsForeign F V ↔ ⟨k, f⟩ ∉ F := Iff.rfl

@[grind =] lemma isForeign_inter :
    t.IsForeign (F₁ ∩ F₂) (V₁ ∩ V₂) ↔ t.IsForeign F₁ V₁ ∨ t.IsForeign F₂ V₂ := by
  cases t <;> simp <;> tauto

@[simp, grind .] lemma isPure_bvar (x : Fin n) : (#x : Semiterm L ξ n).IsPure F := trivial

@[simp, grind .] lemma isPure_fvar (x : ξ) : (&x : Semiterm L ξ n).IsPure F := trivial

@[grind =] lemma isPure_func :
    (func f v).IsPure F ↔ (⟨k, f⟩ ∈ F ∨ (func f v).bv = ∅) ∧ ∀ i, (v i).IsPure F := Iff.rfl

lemma isPure_of_bv_eq_empty (h : t.bv = ∅) : t.IsPure F := by
  induction t <;> simp_all [isPure_func, bv_func, Finset.biUnion_eq_empty]

@[simp, grind .] lemma isPure_term (t : Semiterm L ξ 0) : t.IsPure F :=
  isPure_of_bv_eq_empty (Subsingleton.elim _ _)

lemma IsPure.mono (h : F ⊆ F') : t.IsPure F → t.IsPure F' := by
  induction t <;> simp_all [isPure_func]; grind

lemma isPure_of_symbols_subset (h : {f | f ∈ t.symbols} ⊆ F) : t.IsPure F := by
  induction t <;> simp_all [isPure_func, symbols_func, Set.ofPred_subset]
  grind

lemma IsPure.bv_eq_empty_of_occurs (hs : s.IsPure F) (h : s.Occurs t) (ht : t.IsForeign F V) :
    t.bv = ∅ := by
  induction s <;> grind [bv_fvar]

@[simp, grind =] lemma isForeign_bShift : (Rew.bShift t).IsForeign F V ↔ t.IsForeign F V := by
  cases t <;> simp

instance [DecidablePred (· ∈ F)] [DecidablePred (· ∈ V)] :
    DecidablePred (IsForeign (n := n) F V)
  |       #_ => isFalse id
  |       &x => inferInstanceAs (Decidable (x ∉ V))
  | func f _ => inferInstanceAs (Decidable (⟨_, f⟩ ∉ F))

lemma symbols_subset_of_not_isForeign (h : ∀ t, s.Occurs t → ¬t.IsForeign F V) :
    {f | f ∈ s.symbols} ⊆ F := by
  induction s with
  | bvar | fvar => simp
  | func f v ih =>
    have hf : ⟨_, f⟩ ∈ F := by simpa using h _ (occurs_self _);
    simp only [symbols_func, Set.ofPred_subset, Multiset.mem_cons, Multiset.mem_sum] at ih ⊢
    grind

section rew

variable {ω : Rew L ξ₁ n₁ ξ₂ n₂}

lemma IsPure.rew_of {V : Set ξ₁} (hb : ∀ i, (ω #i).IsPure F) (hf : ∀ x, (ω &x).IsPure F)
    {t : Semiterm L ξ₁ n₁} (ht : t.IsPure F)
    (h : ∀ s, t.Occurs s → s.IsForeign F V → ∀ x, s.Occurs &x → (ω &x).bv = ∅) :
    (ω t).IsPure F := by
  induction t with
  | bvar i => exact hb i
  | fvar x => exact hf x
  | func f v ih =>
    rw [Rew.func', isPure_func, ← Rew.func'];
    and_intros;
    · by_cases hF : ⟨_, f⟩ ∈ F
      · left; exact hF
      · right; exact bv_rew_eq_empty (ht.1.resolve_left hF) (h _ (occurs_self _) hF)
    · intro i;
      exact ih i (ht.2 i) fun s hs ↦ h s (by grind)

lemma IsPure.rew (hb : ∀ i, (ω #i).IsPure F) (hf : ∀ x, (ω &x).bv = ∅)
    {t : Semiterm L ξ₁ n₁} : t.IsPure F → (ω t).IsPure F := fun ht ↦
  ht.rew_of (V := ∅) hb (fun x ↦ isPure_of_bv_eq_empty (hf x)) fun _ _ _ x _ ↦ hf x

lemma IsPure.occurs_rew {V : Set ξ₂} {r : Semiterm L ξ₁ n₁} {t : Semiterm L ξ₂ n₂} (hr : r.IsPure F)
    (ht : t.IsForeign F V) (h : (ω r).Occurs t) :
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

lemma IsPure.replaceTerm (hs : s.IsPure F) (hu : u.IsPure F)
    (h : ∀ w, s.Occurs w → w.IsForeign F V → w ≠ t → ¬w.Occurs t) :
    (s.replaceTerm t u).IsPure F := by
  induction s <;> grind [replaceTerm_of_not_occurs]

lemma IsPure.replaceTerm_rew [DecidableEq ξ₁] [DecidableEq ξ₂] {ω ω' : Rew L ξ₁ n₁ ξ₂ n₂}
    {V₁ : Set ξ₁} {V₂ : Set ξ₂} {t₁ u₁ : Semiterm L ξ₁ n₁} {t₂ u₂ : Semiterm L ξ₂ n₂}
    (hb : ∀ i, (ω #i).replaceTerm t₂ u₂ = ω' #i)
    (hf : ∀ x, &x ≠ t₁ → (ω &x).replaceTerm t₂ u₂ = ω' &x)
    (hu : ω' u₁ = u₂) (ht : ω t₁ = t₂) (ht' : ∀ w, w.bv = ∅ → ω w = t₂ → w = t₁)
    (ht₁ : t₁.IsForeign F V₁) (ht₂ : t₂.IsForeign F V₂) {r : Semiterm L ξ₁ n₁} (hr : r.IsPure F) :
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

def IsPure (F : Set (Σ k, L.Func k)) : {n : ℕ} → Semiformula L ξ n → Prop
  | _,  rel _ v => ∀ i, (v i).IsPure F
  | _, nrel _ v => ∀ i, (v i).IsPure F
  | _,        ⊤ => True
  | _,        ⊥ => True
  | _,    φ ⋏ ψ => φ.IsPure F ∧ ψ.IsPure F
  | _,    φ ⋎ ψ => φ.IsPure F ∧ ψ.IsPure F
  | _,     ∀¹ φ => φ.IsPure F
  | _,     ∃¹ φ => φ.IsPure F

section

variable {t u : Semiterm L ξ n} (φ ψ : Semiformula L ξ n) {k : ℕ} (r : L.Rel k)
  (v : Fin k → Semiterm L ξ n)

@[simp, grind =] lemma isPure_rel : (rel r v).IsPure F ↔ ∀ i, (v i).IsPure F := Iff.rfl

@[simp, grind =] lemma isPure_nrel : (nrel r v).IsPure F ↔ ∀ i, (v i).IsPure F := Iff.rfl

@[simp] lemma isPure_verum : (⊤ : Semiformula L ξ n).IsPure F := trivial

@[simp] lemma isPure_falsum : (⊥ : Semiformula L ξ n).IsPure F := trivial

@[simp, grind =] lemma isPure_and : (φ ⋏ ψ).IsPure F ↔ φ.IsPure F ∧ ψ.IsPure F := Iff.rfl

@[simp, grind =] lemma isPure_or : (φ ⋎ ψ).IsPure F ↔ φ.IsPure F ∧ ψ.IsPure F := Iff.rfl

@[simp, grind =] lemma isPure_all (φ : Semiformula L ξ (n + 1)) :
    (∀¹ φ).IsPure F ↔ φ.IsPure F := Iff.rfl

@[simp, grind =] lemma isPure_exs (φ : Semiformula L ξ (n + 1)) :
    (∃¹ φ).IsPure F ↔ φ.IsPure F := Iff.rfl

@[simp, grind =] lemma isPure_neg : (∼φ).IsPure F ↔ φ.IsPure F := by
  induction φ using rec' <;> simp [*]

end

section isPure

variable {φ : Semiformula L ξ n}

lemma IsPure.mono (h : F ⊆ F') : φ.IsPure F → φ.IsPure F' := by
  induction φ using rec' <;> simp_all [Semiterm.IsPure.mono h]

lemma isPure_of_functionSymbols_subset (h : {f | f ∈ φ.functionSymbols} ⊆ F) :
    φ.IsPure F := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    exact fun i ↦ Semiterm.isPure_of_symbols_subset fun f hf ↦ h (functionSymbols_rel_ss r v i hf)
  | _ => simp_all [Set.ofPred_subset]

lemma IsPure.bv_eq_empty_of_occurs {t : Semiterm L ξ n} (hφ : φ.IsPure F) (h : φ.Occurs t)
    (ht : t.IsForeign F V) : t.bv = ∅ := by
  induction φ using rec' with
  | hrel r v | hnrel r v => grind [Semiterm.IsPure.bv_eq_empty_of_occurs]
  | hall φ ih | hexs φ ih => simpa using ih hφ h (by simpa using ht)
  | hverum | hfalsum => simp_all
  | _ => grind

lemma IsPure.exists_bShift_of_occurs {φ : Semiformula L ξ (n + 1)} {t : Semiterm L ξ (n + 1)}
    (hφ : φ.IsPure F) (h : φ.Occurs t) (ht : t.IsForeign F V) : ∃ t', t = Rew.bShift t' := by
  obtain ⟨t', rfl, -⟩ := Semiterm.exists_bShift_of_bv_eq_empty (hφ.bv_eq_empty_of_occurs h ht);
  exact ⟨t', rfl⟩

lemma IsPure.rew_of {ω : Rew L ξ₁ n₁ ξ₂ n₂} {V : Set ξ₁} (hb : ∀ i, (ω #i).IsPure F)
    (hf : ∀ x, (ω &x).IsPure F) {φ : Semiformula L ξ₁ n₁} (hφ : φ.IsPure F)
    (h : ∀ s, φ.Occurs s → s.IsForeign F V → ∀ x, s.Occurs &x → (ω &x).bv = ∅) :
    (ω ▹ φ).IsPure F := by
  induction φ using rec' generalizing n₂ with
  | hrel r v | hnrel r v =>
    simpa using fun i ↦ (hφ i).rew_of hb hf fun s hs ↦ h s ⟨i, hs⟩
  | hverum | hfalsum => simp
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ => grind
  | hall φ ih | hexs φ ih =>
    have hb' : ∀ i, (ω.q #i).IsPure F := fun i ↦ by
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa using (hb i).rew (ω := Rew.bShift) (by simp) (by simp)
    have hf' : ∀ x, (ω.q &x).IsPure F := fun x ↦ by
      simpa using (hf x).rew (ω := Rew.bShift) (by simp) (by simp)
    have h' : ∀ s, φ.Occurs s → s.IsForeign F V → ∀ x, s.Occurs &x → (ω.q &x).bv = ∅ := by
      intro s hs hsf x hx;
      obtain ⟨s, rfl⟩ := hφ.exists_bShift_of_occurs hs hsf;
      simpa using h s hs (by simpa using hsf) x ((Semiterm.occurs_bShift_iff (t := &x)).mp hx)
    simpa using ih hb' hf' hφ h'

lemma IsPure.rew {ω : Rew L ξ₁ n₁ ξ₂ n₂} (hb : ∀ i, (ω #i).IsPure F) (hf : ∀ x, (ω &x).bv = ∅)
    {φ : Semiformula L ξ₁ n₁} : φ.IsPure F → (ω ▹ φ).IsPure F := fun hφ ↦
  hφ.rew_of (V := ∅) hb (fun x ↦ Semiterm.isPure_of_bv_eq_empty (hf x)) fun _ _ _ x _ ↦ hf x

@[simp, grind ←] lemma IsPure.shift {φ : Semiproposition L n} : φ.IsPure F → (shift φ).IsPure F :=
  IsPure.rew (by simp) (by simp)

@[simp, grind ←] lemma IsPure.free {φ : Semiproposition L (n + 1)} :
    φ.IsPure F → (free φ).IsPure F :=
  IsPure.rew (fun i ↦ by cases i using Fin.lastCases <;> simp) (by simp)

@[simp, grind ←] lemma IsPure.subst {φ : Semiformula L ξ 1} {t : Semiterm L ξ n} (ht : t.IsPure F) :
    φ.IsPure F → (φ/[t]).IsPure F :=
  IsPure.rew (fun i ↦ by simpa [Fin.fin_one_eq_zero i] using ht) (by simp)

end isPure

section occurs

variable {φ : Semiformula L ξ n} {t : Semiterm L ξ n}

lemma not_occurs_of_isForeign [DecidableEq ξ] (hF : {f | f ∈ φ.functionSymbols} ⊆ F)
    (hV : {x | φ.FVar? x} ⊆ V) (ht : t.IsForeign F V) : ¬φ.Occurs t := by
  cases t with
  | bvar => exact ht.elim;
  | fvar x => exact fun hocc ↦ ht <| hV <| occurs_fvar_iff_fvar?.mp hocc;
  | func f v => exact fun hocc ↦ ht <| hF <| hocc.symbols_subset (by simp);

lemma functionSymbols_subset_of_isPure (hφ : φ.IsPure F)
    (h : ∀ t, φ.Occurs t → ¬t.IsForeign F V) : {f | f ∈ φ.functionSymbols} ⊆ F := by
  induction φ using rec' with
  | hrel r v | hnrel r v =>
    simp only [functionSymbols_rel, functionSymbols_nrel, Set.ofPred_subset, Multiset.mem_sum,
      Finset.mem_univ, true_and, forall_exists_index]
    exact fun f i hf ↦ Semiterm.symbols_subset_of_not_isForeign (fun t ht ↦ h t ⟨i, ht⟩) hf
  | hverum | hfalsum => simp
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ => grind
  | hall φ ih | hexs φ ih =>
    have h' : ∀ t, φ.Occurs t → ¬t.IsForeign F V := by
      intro t ht hf;
      obtain ⟨t, rfl⟩ := hφ.exists_bShift_of_occurs ht hf;
      exact h t ht (by simpa using hf)
    simpa using ih hφ h'

lemma IsPure.occurs_rew {ω : Rew L ξ₁ n₁ ξ₂ n₂} {V : Set ξ₂} {φ : Semiformula L ξ₁ n₁}
    {t : Semiterm L ξ₂ n₂} (hφ : φ.IsPure F) (ht : t.IsForeign F V) (h : (ω ▹ φ).Occurs t) :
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

lemma not_occurs_free_of_isPure {φ : Semiproposition L 1} {t : SyntacticTerm L} (hφ : φ.IsPure F)
    (ht : t.IsForeign F Set.univ) (h₀ : t.FVar? 0) : ¬(free φ).Occurs t := by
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

lemma IsPure.replaceTerm {φ : Semiformula L ξ n} (hφ : φ.IsPure F) (hu : u.IsPure F)
    (h : ∀ w, φ.Occurs w → w.IsForeign F V → w ≠ t → ¬w.Occurs t) :
    (φ.replaceTerm t u).IsPure F := by
  induction φ using rec' with
  | hrel r v | hnrel r v => exact fun i ↦ (hφ i).replaceTerm hu fun w hw ↦ h w ⟨i, hw⟩
  | hverum | hfalsum => simp
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ => grind
  | hall φ ih | hexs φ ih =>
    have h' : ∀ w, φ.Occurs w → w.IsForeign F V → w ≠ Rew.bShift t → ¬w.Occurs (Rew.bShift t) := by
      intro w hw hf hne;
      obtain ⟨w, rfl⟩ := hφ.exists_bShift_of_occurs hw hf;
      simpa using h w hw (by simpa using hf) (by rintro rfl; exact hne rfl)
    exact ih hφ (hu.rew (ω := Rew.bShift) (by simp) (by simp)) h'

section rew

variable [DecidableEq ξ₁] [DecidableEq ξ₂]

lemma IsPure.replaceTerm_rew {ω ω' : Rew L ξ₁ n₁ ξ₂ n₂} {V₁ : Set ξ₁} {V₂ : Set ξ₂}
    {t₁ u₁ : Semiterm L ξ₁ n₁} {t₂ u₂ : Semiterm L ξ₂ n₂}
    (hb : ∀ i, (ω #i).replaceTerm t₂ u₂ = ω' #i)
    (hf : ∀ x, &x ≠ t₁ → (ω &x).replaceTerm t₂ u₂ = ω' &x)
    (hu : ω' u₁ = u₂) (ht : ω t₁ = t₂) (ht' : ∀ w, w.bv = ∅ → ω w = t₂ → w = t₁)
    (ht₁ : t₁.IsForeign F V₁) (ht₂ : t₂.IsForeign F V₂) {φ : Semiformula L ξ₁ n₁}
    (hφ : φ.IsPure F) :
    (ω ▹ φ).replaceTerm t₂ u₂ = ω' ▹ φ.replaceTerm t₁ u₁ := by
  induction φ using rec' generalizing n₂ with
  | hrel r v | hnrel r v =>
    simp [Function.comp_def, Semiterm.IsPure.replaceTerm_rew hb hf hu ht ht' ht₁ ht₂ (hφ _)]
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

lemma replaceTerm_subst {φ : Semiformula L ξ 1} {t : Semiterm L ξ 0} (hφ : φ.IsPure F)
    (ht : t.IsForeign F V) (s u : Semiterm L ξ 0) :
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

lemma IsPure.abstractTerm {V : Set ℕ} (hφ : φ.IsPure F)
    (h : ∀ s, φ.Occurs s → s.IsForeign F V → s ≠ t → ¬s.Occurs t) :
    (φ.abstractTerm t).IsPure F := by
  have hφ' : (Rew.bShift ▹ φ).IsPure F := hφ.rew (by simp) (by simp);
  apply hφ'.replaceTerm (V := V) (by simp);
  intro w hw hf hne;
  obtain ⟨w, rfl⟩ := hφ'.exists_bShift_of_occurs hw hf;
  have := (occurs_rew_iff (ω' := Rew.subst ![&0]) (by simp) (by simp) (by simp)).mp hw;
  simpa using h w this (by simpa using hf) (by rintro rfl; exact hne rfl)

end abstractTerm

end Semiformula

end

/-! ### Replacing foreign terms in derivations -/

namespace LK.Derivation

variable [L.DecidableEq] {F : Set (Σ k, L.Func k)} {V : Set ℕ} {Γ : LK.Sequent L}
  {φ : Proposition L} {t : SyntacticTerm L}

/-- Replaces a foreign term `t` by `u` throughout a cut-free derivation. -/
def replaceTerm : {Δ : LK.Sequent L} → (d : ⊢ᴸᴷ¹ Δ) → d.IsCutFree → (∀ φ ∈ Δ, φ.IsPure F) →
    {V : Set ℕ} → {t : SyntacticTerm L} → t.IsForeign F V → (u : SyntacticTerm L) →
      ⊢ᴸᴷ¹ Δ.map (·.replaceTerm t u)
  | _, .identity r v, _, _, _, t, _, u => (identity r fun i ↦ (v i).replaceTerm t u).cast (by simp)
  | _, .verum, _, _, _, _, _, _ => verum.cast (by simp)
  | _, .or (Γ := Γ) (φ := φ) (ψ := ψ) d, hd, hΔ, _, t, ht, u =>
    (or (Γ := Γ.map (·.replaceTerm t u)) (φ := φ.replaceTerm t u) (ψ := ψ.replaceTerm t u)
      ((d.replaceTerm (by simpa using hd) (by simp_all [or_imp, forall_and]) ht u).cast
        (by simp))).cast (by simp)
  | _, .and (Γ := Γ) (φ := φ) (ψ := ψ) d₁ d₂, hd, hΔ, _, t, ht, u =>
    (and (Γ := Γ.map (·.replaceTerm t u)) (φ := φ.replaceTerm t u) (ψ := ψ.replaceTerm t u)
      ((d₁.replaceTerm (isCutFree_and_iff.mp hd).1 (by simp_all [or_imp, forall_and]) ht u).cast
        (by simp))
      ((d₂.replaceTerm (isCutFree_and_iff.mp hd).2 (by simp_all [or_imp, forall_and]) ht u).cast
        (by simp))).cast (by simp)
  | _, .all (Γ := Γ) (φ := φ) d, hd, hΔ, _, t, ht, u =>
    (all (Γ := Γ.map (·.replaceTerm t u)) (φ := φ.replaceTerm (Rew.bShift t) (Rew.bShift u))
      ((d.replaceTerm (V := ∅) (t := Rew.shift t) (by simpa using hd)
        (by simp_all [Rewriting.shifts, or_imp, forall_and]) (by cases t <;> simp_all)
        (Rew.shift u)).cast (by simp [Rewriting.shifts, Multiset.map_map]))).cast (by simp)
  | _, .exs (Γ := Γ) (φ := φ) (t := s) d, hd, hΔ, _, t, ht, u =>
    (exs (Γ := Γ.map (·.replaceTerm t u)) (φ := φ.replaceTerm (Rew.bShift t) (Rew.bShift u))
      (t := s.replaceTerm t u)
      ((d.replaceTerm (by simpa using hd) (by simp_all [or_imp]) ht u).cast
        (by simp [Semiformula.replaceTerm_subst (hΔ (∃¹ φ) (by simp)) ht]))).cast (by simp)
  | _, .contraction (Γ := Γ) (φ := φ) d, hd, hΔ, _, t, ht, u =>
    (contraction (Γ := Γ.map (·.replaceTerm t u)) (φ := φ.replaceTerm t u)
      ((d.replaceTerm (by simpa using hd) (by simp_all [or_imp, forall_and]) ht u).cast
        (by simp))).cast (by simp)
  | _, .weakening (φ := φ) d, hd, hΔ, _, t, ht, u =>
    ((d.replaceTerm (by simpa using hd) (by simp_all [or_imp, forall_and]) ht u).weakening
      (φ := φ.replaceTerm t u)).cast (by simp)
  | _, .cut _ _, hd, _, _, _, _, _ => absurd hd (by simp)

@[simp] lemma isCutFree_replaceTerm {Δ : LK.Sequent L} {d : ⊢ᴸᴷ¹ Δ} (hd : d.IsCutFree)
    (hΔ : ∀ φ ∈ Δ, φ.IsPure F) (ht : t.IsForeign F V) (u : SyntacticTerm L) :
    (d.replaceTerm hd hΔ ht u).IsCutFree := by
  induction d generalizing t u V with
  | cut => exact absurd hd (by simp)
  | _ => simp [replaceTerm, *]

/-- Generalizes a foreign term `t` not occurring in `Γ`. -/
def allAbstractTerm (hΓ : ∀ ψ ∈ Γ, ψ.IsPure F) (hφ : φ.IsPure F) (ht : t.IsForeign F V)
    (hΓt : ∀ ψ ∈ Γ, ¬ψ.Occurs t) (d : ⊢ᴸᴷ¹ Γ + ⦃φ⦄) (hd : d.IsCutFree) :
    ⊢ᴸᴷ¹ Γ + ⦃∀¹ φ.abstractTerm t⦄ :=
  let m := (Γ + ⦃φ⦄).newVar
  have hΓ' : Γ.map (·.replaceTerm t &m) = Γ :=
    (Multiset.map_congr (g := id) rfl fun ψ hψ ↦
      Semiformula.replaceTerm_of_not_occurs (hΓt ψ hψ)).trans Γ.map_id
  generalizeByNewVar (m := m)
    (fun h ↦ LK.Sequent.not_fvar?_newVar (by simp) (Semiformula.fvar?_of_fvar?_abstractTerm h))
    (fun ψ hψ ↦ LK.Sequent.not_fvar?_newVar (by simp [hψ]))
    ((d.replaceTerm hd (by simpa [or_imp, forall_and] using ⟨hΓ, hφ⟩) ht &m).cast
      (by simp [hΓ']))

@[simp] lemma isCutFree_allAbstractTerm (hΓ : ∀ ψ ∈ Γ, ψ.IsPure F) (hφ : φ.IsPure F)
    (ht : t.IsForeign F V) (hΓt : ∀ ψ ∈ Γ, ¬ψ.Occurs t) {d : ⊢ᴸᴷ¹ Γ + ⦃φ⦄} (hd : d.IsCutFree) :
    (d.allAbstractTerm hΓ hφ ht hΓt hd).IsCutFree := by
  simp [allAbstractTerm]

def exsAbstractTerm (t : SyntacticTerm L) (d : ⊢ᴸᴷ¹ Γ + ⦃∼φ⦄) :
    ⊢ᴸᴷ¹ Γ + ⦃∼(∀¹ φ.abstractTerm t)⦄ :=
  (exs (Γ := Γ) (φ := ∼φ.abstractTerm t) (t := t) (d.cast (by simp))).cast (by simp)

@[simp] lemma isCutFree_exsAbstractTerm_iff {d : ⊢ᴸᴷ¹ Γ + ⦃∼φ⦄} :
    (d.exsAbstractTerm t).IsCutFree ↔ d.IsCutFree := by
  rw [exsAbstractTerm, IsCutFree.cast, isCutFree_exs_iff, IsCutFree.cast]

end LK.Derivation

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

@[grind =] lemma mem_relationSymbols_iff {φ : Semiformula L ξ n} {r : Σ k, L.Rel k} :
    r ∈ φ.relationSymbols ↔ r ∈ φ.posRels ∨ r ∈ φ.negRels := by
  induction φ using rec' <;> simp [*] <;> tauto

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
  left : ⊢ᴸᴷ¹ Γ₁ + ⦃formula⦄
  right : ⊢ᴸᴷ¹ Γ₂ + ⦃∼formula⦄
  isCutFree_left : left.IsCutFree
  isCutFree_right : right.IsCutFree
  isPure : formula.IsPure (F₁ ∩ F₂)
  posRel : formula.posRels ⊆ Γ₁.negRels ∩ Γ₂.posRels
  negRel : formula.negRels ⊆ Γ₁.posRels ∩ Γ₂.negRels

namespace Interpolant

attribute [coe] formula

instance : CoeOut (Interpolant F₁ F₂ Γ₁ Γ₂) (Proposition L) := ⟨formula⟩

attribute [simp] isCutFree_left isCutFree_right

attribute [grind! .] posRel negRel

@[simps formula]
def swap (I : Interpolant F₂ F₁ Γ₂ Γ₁) : Interpolant F₁ F₂ Γ₁ Γ₂ where
  formula := ∼I.formula
  left := I.right
  right := I.left.cast (by simp)
  isCutFree_left := by simp
  isCutFree_right := by simp
  isPure := by simpa [Set.inter_comm] using I.isPure
  posRel := by simpa [Multiset.subset_iff, and_comm] using I.negRel
  negRel := by simpa [Multiset.subset_iff, and_comm] using I.posRel

@[simps formula]
def allAbstractTerm (I : Interpolant F₁ F₂ Γ₁ Γ₂) (h₁ : ∀ φ ∈ Γ₁, φ.IsPure F₁)
    (ht : t.IsForeign F₁ V₁) (hΓ : ∀ φ ∈ Γ₁, ¬φ.Occurs t)
    (hmax : ∀ s, I.formula.Occurs s → s.IsForeign (F₁ ∩ F₂) (V₁ ∩ V₂) → s ≠ t → ¬s.Occurs t) :
    Interpolant F₁ F₂ Γ₁ Γ₂ where
  formula := ∀¹ I.formula.abstractTerm t
  left := I.left.allAbstractTerm h₁ (I.isPure.mono Set.inter_subset_left) ht hΓ
    I.isCutFree_left
  right := I.right.exsAbstractTerm t
  isCutFree_left := by simp
  isCutFree_right := Derivation.isCutFree_exsAbstractTerm_iff.mpr I.isCutFree_right
  isPure := I.isPure.abstractTerm hmax
  posRel := by grind
  negRel := by grind

@[simps formula]
def exsAbstractTerm (I : Interpolant F₁ F₂ Γ₁ Γ₂) (h₂ : ∀ φ ∈ Γ₂, φ.IsPure F₂)
    (ht : t.IsForeign F₂ V₂) (hΓ : ∀ φ ∈ Γ₂, ¬φ.Occurs t)
    (hmax : ∀ s, I.formula.Occurs s → s.IsForeign (F₁ ∩ F₂) (V₁ ∩ V₂) → s ≠ t → ¬s.Occurs t) :
    Interpolant F₁ F₂ Γ₁ Γ₂ where
  formula := ∃¹ I.formula.abstractTerm t
  left := (LK.Derivation.exsAbstractTerm (Γ := Γ₁) (φ := ∼I.formula) t
    (I.left.cast (by simp))).cast (by simp)
  right := (I.right.allAbstractTerm h₂ (by simpa using I.isPure.mono Set.inter_subset_right) ht
    hΓ I.isCutFree_right).cast (by simp)
  isCutFree_left := Derivation.IsCutFree.cast.mpr <|
    Derivation.isCutFree_exsAbstractTerm_iff.mpr <| Derivation.IsCutFree.cast.mpr I.isCutFree_left
  isCutFree_right := Derivation.IsCutFree.cast.mpr <|
    Derivation.isCutFree_allAbstractTerm _ _ _ _ I.isCutFree_right
  isPure := I.isPure.abstractTerm hmax
  posRel := by grind
  negRel := by grind

def orLeft (tΓ₁ : Γ₁.Traversal) (hφ : φ ⋎ ψ ∈ Γ₁) (I : Interpolant F₁ F₂ (Γ₁ + ⦃φ, ψ⦄) Γ₂) :
    Interpolant F₁ F₂ Γ₁ Γ₂ where
  formula := I.formula
  left := (LK.Derivation.or (Γ := Γ₁ + ⦃I.formula⦄) (φ := φ) (ψ := ψ) I.left.cast).contra
    (tΓ₁.succ I.formula) (by grind)
  right := I.right
  isCutFree_left := by simp
  isCutFree_right := by simp
  isPure := I.isPure
  posRel := by grind
  negRel := by grind

def andLeft (tΓ₁ : Γ₁.Traversal) (hφ : φ ⋏ ψ ∈ Γ₁) (I₁ : Interpolant F₁ F₂ (Γ₁ + ⦃φ⦄) Γ₂)
    (I₂ : Interpolant F₁ F₂ (Γ₁ + ⦃ψ⦄) Γ₂) : Interpolant F₁ F₂ Γ₁ Γ₂ where
  formula := I₁.formula ⋎ I₂.formula
  left :=
    let t : (Γ₁ + ⦃I₁.formula, I₂.formula⦄).Traversal :=
      ((tΓ₁.succ I₁.formula).succ I₂.formula).cast (by abel)
    .or <| (LK.Derivation.and (I₁.left.contra (t.succ φ) (by grind))
      (I₂.left.contra (t.succ ψ) (by grind))).contra t (by grind)
  right := (I₁.right.and I₂.right).cast (by simp)
  isCutFree_left := by simp
  isCutFree_right := by simp
  isPure := ⟨I₁.isPure, I₂.isPure⟩
  posRel := by grind
  negRel := by grind

def exsLeft {φ : Semiproposition L 1} (tΓ₁ : Γ₁.Traversal) (hφ : ∃¹ φ ∈ Γ₁)
    (I : Interpolant F₁ F₂ (Γ₁ + ⦃φ/[t]⦄) Γ₂) : Interpolant F₁ F₂ Γ₁ Γ₂ where
  formula := I.formula
  left := (LK.Derivation.exs (Γ := Γ₁ + ⦃I.formula⦄) (φ := φ) (t := t) I.left.cast).contra
    (tΓ₁.succ I.formula) (by grind)
  right := I.right
  isCutFree_left := by simp
  isCutFree_right := by simp
  isPure := I.isPure
  posRel := by grind
  negRel := by grind

section

variable [DecidablePred (· ∈ F₁)] [DecidablePred (· ∈ F₂)] [DecidablePred (· ∈ V₁)]
  [DecidablePred (· ∈ V₂)]

def abstractForeign (I : Interpolant F₁ F₂ Γ₁ Γ₂) (P : SyntacticTerm L → Prop)
    [DecidablePred P] (hP : ∀ s t : SyntacticTerm L, s.Occurs t → P t → P s)
    (h₁ : ∀ φ ∈ Γ₁, φ.IsPure F₁) (h₂ : ∀ φ ∈ Γ₂, φ.IsPure F₂)
    (hV₁ : ∀ t, I.formula.Occurs t → P t → t.IsForeign F₁ V₁ → ∀ φ ∈ Γ₁, ¬φ.Occurs t)
    (hV₂ : ∀ t, I.formula.Occurs t → P t → t.IsForeign F₂ V₂ → ∀ φ ∈ Γ₂, ¬φ.Occurs t) :
    Interpolant F₁ F₂ Γ₁ Γ₂ :=
  match _h : (I.formula.subtermsTraversal.filter
      fun t ↦ t.IsForeign (F₁ ∩ F₂) (V₁ ∩ V₂) ∧ P t).toList.argmax (·.complexity) with
  | none => I
  | some t =>
    have ht : I.formula.Occurs t ∧ t.IsForeign (F₁ ∩ F₂) (V₁ ∩ V₂) ∧ P t := by
      simpa using List.argmax_mem _h;
    have hmax : ∀ s, I.formula.Occurs s → s.IsForeign (F₁ ∩ F₂) (V₁ ∩ V₂) → s ≠ t → ¬s.Occurs t :=
      fun s hs hf hne hst ↦ (hst.complexity_lt hne).not_ge <|
        List.le_of_mem_argmax (by simpa using ⟨hs, hf, hP s t hst ht.2.2⟩) _h;
    if hF : t.IsForeign F₁ V₁ then
      (I.allAbstractTerm h₁ hF (hV₁ t ht.1 ht.2.2 hF) hmax).abstractForeign P hP h₁ h₂
        (by grind [allAbstractTerm_formula]) (by grind [allAbstractTerm_formula])
    else
      (I.exsAbstractTerm h₂ (by grind) (hV₂ t ht.1 ht.2.2 (by grind)) hmax).abstractForeign
        P hP h₁ h₂
        (by grind [exsAbstractTerm_formula]) (by grind [exsAbstractTerm_formula])
termination_by I.formula.subterms.toFinset.card
decreasing_by
  all_goals
    simp only [allAbstractTerm_formula, exsAbstractTerm_formula];
    exact Finset.card_lt_card
      ⟨fun s hs ↦ by simpa using (Semiformula.occurs_abstractTerm (by simpa using hs)).1,
        fun h ↦ (Semiformula.occurs_abstractTerm (by simpa using h (by simpa using ht.1))).2
          (by simp)⟩

lemma not_of_occurs_abstractForeign {I : Interpolant F₁ F₂ Γ₁ Γ₂} {P : SyntacticTerm L → Prop}
    [DecidablePred P] {hP : ∀ s t : SyntacticTerm L, s.Occurs t → P t → P s}
    {h₁ : ∀ φ ∈ Γ₁, φ.IsPure F₁} {h₂ : ∀ φ ∈ Γ₂, φ.IsPure F₂}
    {hV₁ : ∀ t, I.formula.Occurs t → P t → t.IsForeign F₁ V₁ → ∀ φ ∈ Γ₁, ¬φ.Occurs t}
    {hV₂ : ∀ t, I.formula.Occurs t → P t → t.IsForeign F₂ V₂ → ∀ φ ∈ Γ₂, ¬φ.Occurs t}
    (h : (I.abstractForeign P hP h₁ h₂ hV₁ hV₂).formula.Occurs t)
    (ht : t.IsForeign (F₁ ∩ F₂) (V₁ ∩ V₂)) : ¬P t := by
  fun_induction I.abstractForeign P hP h₁ h₂ hV₁ hV₂ with
  | case1 I _ _ hn =>
    have : ∀ t, I.formula.Occurs t → t.IsForeign (F₁ ∩ F₂) (V₁ ∩ V₂) → ¬P t := by
      simpa using congrArg (fun l : List (SyntacticTerm L) ↦ (↑l : Multiset (SyntacticTerm L)))
        (List.argmax_eq_none.mp hn);
    exact this t h ht;
  | _ => rename_i ih; exact ih h;

end

def abstractEigen [DecidablePred (· ∈ F₁)] [DecidablePred (· ∈ F₂)]
    {φ : Semiproposition L 1} (tΓ₁ : Γ₁.Traversal) (hφ : ∀¹ φ ∈ Γ₁)
    (h₁ : ∀ ψ ∈ Γ₁, ψ.IsPure F₁) (h₂ : ∀ ψ ∈ Γ₂, ψ.IsPure F₂)
    (I : Interpolant F₁ F₂ (Γ₁⁺ + ⦃φ.free⦄) Γ₂⁺) : Interpolant F₁ F₂ Γ₁ Γ₂ :=
  let J := I.abstractForeign (V₁ := Set.univ) (V₂ := ∅) (·.FVar? 0)
    (fun _ _ hst ht ↦ hst.fvar? ht) (by grind [Rewriting.shifts]) (by grind [Rewriting.shifts])
    (by grind [Rewriting.shifts, Semiformula.not_occurs_free_of_isPure])
    (by grind [Rewriting.shifts]);
  have hθ : Rewriting.shift (Rew.rewriteMap Nat.pred ▹ J.formula) = J.formula :=
    Semiformula.shift_rewriteMap_pred fun h₀ ↦
      not_of_occurs_abstractForeign (Semiformula.occurs_fvar_iff_fvar?.mpr h₀) (by simp) (by simp);
  { formula := Rew.rewriteMap Nat.pred ▹ J.formula
    left := (LK.Derivation.all (Γ := Γ₁ + ⦃Rew.rewriteMap Nat.pred ▹ J.formula⦄) (φ := φ)
      (J.left.cast (by simp [Rewriting.shifts, hθ]; abel))).contra (tΓ₁.succ _) (by grind)
    right := LK.Derivation.unshift (J.right.cast (by simp [Rewriting.shifts, hθ]))
    isCutFree_left := by simp
    isCutFree_right := by simp
    isPure := J.isPure.rew (by simp) (by simp)
    posRel := by grind
    negRel := by grind }

end Interpolant

/--
- [Mae60]
- [Tak87]
-/
def interpolantOf (F₁ F₂ : Set (Σ k, L.Func k)) [DecidablePred (· ∈ F₁)]
    [DecidablePred (· ∈ F₂)] (Γ₁ Γ₂ : LK.Sequent L) (tΓ₁ : Γ₁.Traversal) (tΓ₂ : Γ₂.Traversal) :
    {Δ : LK.Sequent L} → (d : ⊢ᴸᴷ¹ Δ) → d.IsCutFree → Δ ⊆ Γ₁ + Γ₂ →
      (∀ φ ∈ Γ₁, φ.IsPure F₁) → (∀ φ ∈ Γ₂, φ.IsPure F₂) → Interpolant F₁ F₂ Γ₁ Γ₂
  | _, .identity r v, _, h, _, _ =>
    have hr : .rel r v ∈ Γ₁ + Γ₂ := h (by simp);
    have hn : .nrel r v ∈ Γ₁ + Γ₂ := h (by simp);
    if hr₁ : .rel r v ∈ Γ₁ then
      if hn₁ : .nrel r v ∈ Γ₁ then
        ⟨⊥, (Derivation.identity r v).contra (tΓ₁.succ ⊥) (by grind),
          Derivation.verum.contra (tΓ₂.succ _) (by grind),
          by simp, by simp, by simp, by simp, by simp⟩
      else
        ⟨.nrel r v, (Derivation.identity r v).contra (tΓ₁.succ _) (by grind),
          (Derivation.identity r v).contra (tΓ₂.succ _) (by simp_all [Multiset.subset_iff]),
          by simp, .contra (.identity r v) _ _, by simp, by simp, by grind⟩
    else if hn₂ : .nrel r v ∈ Γ₂ then
      ⟨⊤, Derivation.verum.contra (tΓ₁.succ _) (by grind),
        (Derivation.identity r v).contra (tΓ₂.succ _) (by grind),
        by simp, by simp, by simp, by simp, by simp⟩
    else
      ⟨.rel r v, (Derivation.identity r v).contra (tΓ₁.succ _) (by grind),
        (Derivation.identity r v).contra (tΓ₂.succ _) (by simp_all [Multiset.subset_iff]),
        by simp, .contra (.identity r v) _ _, by simp, by grind, by simp⟩
  | _, .verum, _, _, _, _ =>
    if h₁' : ⊤ ∈ Γ₁ then
      ⟨⊥, Derivation.verum.contra (tΓ₁.succ ⊥) (by grind),
        Derivation.verum.contra (tΓ₂.succ _) (by grind),
        by simp, by simp, by simp, by simp, by simp⟩
    else
      ⟨⊤, Derivation.verum.contra (tΓ₁.succ ⊤) (by grind),
        Derivation.verum.contra (tΓ₂.succ _) (by grind),
        by simp, by simp, by simp, by simp, by simp⟩
  | _, .or (φ := φ) (ψ := ψ) d, hd, h, h₁, h₂ =>
    if hφ : φ ⋎ ψ ∈ Γ₁ then
      (interpolantOf F₁ F₂ (Γ₁ + ⦃φ, ψ⦄) Γ₂ ((tΓ₁.succ φ).succ ψ |>.cast (by abel)) tΓ₂ d
        (by simpa using hd) (fun x ↦ by have := @h x; grind) (by grind) h₂).orLeft tΓ₁ hφ
    else
      have hφ₂ : φ ⋎ ψ ∈ Γ₂ := by have := @h (φ ⋎ ψ); grind;
      (interpolantOf F₂ F₁ (Γ₂ + ⦃φ, ψ⦄) Γ₁ ((tΓ₂.succ φ).succ ψ |>.cast (by abel)) tΓ₁ d
        (by simpa using hd) (fun x ↦ by have := @h x; grind) (by grind) h₁).orLeft tΓ₂ hφ₂
        |>.swap
  | _, .and (φ := φ) (ψ := ψ) d₁ d₂, hd, h, h₁, h₂ =>
    if hφ : φ ⋏ ψ ∈ Γ₁ then
      Interpolant.andLeft tΓ₁ hφ
        (interpolantOf F₁ F₂ (Γ₁ + ⦃φ⦄) Γ₂ (tΓ₁.succ φ) tΓ₂ d₁ (by simp_all)
          (fun x ↦ by have := @h x; grind) (by grind) h₂)
        (interpolantOf F₁ F₂ (Γ₁ + ⦃ψ⦄) Γ₂ (tΓ₁.succ ψ) tΓ₂ d₂ (by simp_all)
          (fun x ↦ by have := @h x; grind) (by grind) h₂)
    else
      have hφ₂ : φ ⋏ ψ ∈ Γ₂ := by have := @h (φ ⋏ ψ); grind;
      Interpolant.swap <| Interpolant.andLeft tΓ₂ hφ₂
        (interpolantOf F₂ F₁ (Γ₂ + ⦃φ⦄) Γ₁ (tΓ₂.succ φ) tΓ₁ d₁ (by simp_all)
          (fun x ↦ by have := @h x; grind) (by grind) h₁)
        (interpolantOf F₂ F₁ (Γ₂ + ⦃ψ⦄) Γ₁ (tΓ₂.succ ψ) tΓ₁ d₂ (by simp_all)
          (fun x ↦ by have := @h x; grind) (by grind) h₁)
  | _, .all (Γ := Γ) (φ := φ) d, hd, h, h₁, h₂ =>
    have : ∀ y ∈ Γ, y ∈ Γ₁ + Γ₂ := fun y hy ↦ h (by simp [hy]);
    if hφ : ∀¹ φ ∈ Γ₁ then
      (interpolantOf F₁ F₂ (Γ₁⁺ + ⦃φ.free⦄) Γ₂⁺ ((tΓ₁.map Rewriting.shift).succ _)
        (tΓ₂.map Rewriting.shift) d (by simpa using hd) (by grind [Rewriting.shifts])
        (by grind [Rewriting.shifts]) (by grind [Rewriting.shifts])).abstractEigen tΓ₁ hφ h₁ h₂
    else
      have hφ₂ : ∀¹ φ ∈ Γ₂ := by have := @h (∀¹ φ); grind;
      (interpolantOf F₂ F₁ (Γ₂⁺ + ⦃φ.free⦄) Γ₁⁺ ((tΓ₂.map Rewriting.shift).succ _)
        (tΓ₁.map Rewriting.shift) d (by simpa using hd) (by grind [Rewriting.shifts])
        (by grind [Rewriting.shifts]) (by grind [Rewriting.shifts])).abstractEigen tΓ₂ hφ₂ h₂ h₁
        |>.swap
  | _, .exs (φ := φ) (t := t) d, hd, h, h₁, h₂ =>
    if hφ : ∃¹ φ ∈ Γ₁ then
      (interpolantOf F₁ F₂ (Γ₁ + ⦃φ/[t]⦄) Γ₂ (tΓ₁.succ _) tΓ₂ d (by simpa using hd)
        (fun x ↦ by have := @h x; grind) (by grind) h₂).exsLeft tΓ₁ hφ
    else
      have hφ₂ : ∃¹ φ ∈ Γ₂ := by have := @h (∃¹ φ); grind;
      (interpolantOf F₂ F₁ (Γ₂ + ⦃φ/[t]⦄) Γ₁ (tΓ₂.succ _) tΓ₁ d (by simpa using hd)
        (fun x ↦ by have := @h x; grind) (by grind) h₁).exsLeft tΓ₂ hφ₂ |>.swap
  | _, .contraction d, hd, h, h₁, h₂ =>
    interpolantOf F₁ F₂ Γ₁ Γ₂ tΓ₁ tΓ₂ d (by simpa using hd) (fun x hx ↦ h (by simp_all)) h₁ h₂
  | _, .weakening d, hd, h, h₁, h₂ =>
    interpolantOf F₁ F₂ Γ₁ Γ₂ tΓ₁ tΓ₂ d (by simpa using hd) (fun x hx ↦ h (by simp_all)) h₁ h₂
  | _, .cut _ _, hd, _, _, _ => absurd hd (by simp)

variable {φ ψ : Proposition L} (b : LK.Proof (φ 🡒 ψ))

/--
- [Lyn59]
-/
def interpolant :
    Interpolant {f | f ∈ φ.functionSymbols} {f | f ∈ ψ.functionSymbols} ⦃∼φ⦄ ⦃ψ⦄ :=
  have h₁ : ∀ χ ∈ (⦃∼φ⦄ : LK.Sequent L), χ.IsPure {f | f ∈ φ.functionSymbols} := by
    simpa using Semiformula.isPure_of_functionSymbols_subset subset_rfl
  have h₂ : ∀ χ ∈ (⦃ψ⦄ : LK.Sequent L), χ.IsPure {f | f ∈ ψ.functionSymbols} := by
    simpa using Semiformula.isPure_of_functionSymbols_subset subset_rfl
  let d := Derivation.Canonical.hauptsatz (LK.Proof.implyInv b)
  (interpolantOf _ _ _ _ (.atom _) (.atom _) d.val d.property (by simp) h₁ h₂).abstractForeign
    (V₁ := {x | φ.FVar? x}) (V₂ := {x | ψ.FVar? x}) (fun _ ↦ True) (by simp) h₁ h₂
    (fun _ _ _ ht ↦ by
      simpa using Semiformula.not_occurs_of_isForeign (φ := ∼φ) (by simp) (by simp) ht)
    (fun _ _ _ ht ↦ by simpa using Semiformula.not_occurs_of_isForeign subset_rfl subset_rfl ht)

@[simp] theorem provable_imp_interpolant : 𝐋𝐊¹ ⊢ φ 🡒 interpolant b :=
  ⟨LK.Proof.imply (interpolant b).left⟩

@[simp] theorem provable_interpolant_imp : 𝐋𝐊¹ ⊢ interpolant b 🡒 ψ :=
  ⟨LK.Proof.imply (interpolant b).right.cast⟩

theorem freeVariables_interpolant_subset :
    (interpolant b : Proposition L).freeVariables ⊆ φ.freeVariables ∩ ψ.freeVariables :=
  fun x hx ↦ by
    simpa using mt (Interpolant.not_of_occurs_abstractForeign (P := fun _ ↦ True)
      (Semiformula.occurs_fvar_iff_fvar?.mpr hx)) (not_not.mpr trivial)

theorem functionSymbols_interpolant_subset :
    (interpolant b : Proposition L).functionSymbols ⊆ φ.functionSymbols ∩ ψ.functionSymbols :=
  fun _ hf ↦ Multiset.mem_inter.mpr <| Semiformula.functionSymbols_subset_of_isPure
    (interpolant b).isPure
    (fun _ ht hf ↦ Interpolant.not_of_occurs_abstractForeign (P := fun _ ↦ True) ht hf trivial) hf

theorem posRels_interpolant_subset :
    (interpolant b : Proposition L).posRels ⊆ φ.posRels ∩ ψ.posRels := by
  simpa using (interpolant b).posRel

theorem negRels_interpolant_subset :
    (interpolant b : Proposition L).negRels ⊆ φ.negRels ∩ ψ.negRels := by
  simpa using (interpolant b).negRel

lemma exists_interpolant : 𝐋𝐊¹ ⊢ φ 🡒 ψ →
    ∃ χ : Proposition L,
      𝐋𝐊¹ ⊢ φ 🡒 χ ∧
      𝐋𝐊¹ ⊢ χ 🡒 ψ ∧
      χ.freeVariables ⊆ φ.freeVariables ∩ ψ.freeVariables ∧
      χ.functionSymbols ⊆ φ.functionSymbols ∩ ψ.functionSymbols ∧
      χ.posRels ⊆ φ.posRels ∩ ψ.posRels ∧
      χ.negRels ⊆ φ.negRels ∩ ψ.negRels := fun ⟨b⟩ =>
  ⟨interpolant b, provable_imp_interpolant b, provable_interpolant_imp b,
    freeVariables_interpolant_subset b, functionSymbols_interpolant_subset b,
    posRels_interpolant_subset b, negRels_interpolant_subset b⟩

lemma exists_interpolant_allClosure {k : ℕ} {φ ψ : Semisentence L k}
    (h : (∅ : Theory L) ⊢ ∀¹* (φ 🡒 ψ)) :
    ∃ χ : Semisentence L k,
      (∅ : Theory L) ⊢ ∀¹* (φ 🡒 χ) ∧
      (∅ : Theory L) ⊢ ∀¹* (χ 🡒 ψ) ∧
      χ.functionSymbols ⊆ φ.functionSymbols ∩ ψ.functionSymbols ∧
      χ.relationSymbols ⊆ φ.relationSymbols ∩ ψ.relationSymbols := by
  let ω : Rew L ℕ k ℕ 0 := Rew.subst (&·)
  have e (φ ψ : Semisentence L k) : (∅ : Theory L) ⊢ ∀¹* (φ 🡒 ψ) ↔
      𝐋𝐊¹ ⊢ ω ▹ (φ : Semiproposition L k) 🡒 ω ▹ (ψ : Semiproposition L k) := by
    rw [← LogicalConnective.HomClass.map_imply, ← LogicalConnective.HomClass.map_imply]
    exact Theory.Proof.empty_provable_allClosure_iff
  have hω (φ : Semisentence L k) :
      (ω ▹ (φ : Semiproposition L k)).functionSymbols = φ.functionSymbols := by
    simpa using Semiformula.functionSymbols_rew_eq_of (by simp [ω]) (by simp [ω])
      (φ : Semiproposition L k)
  obtain ⟨χ, h₁, h₂, hv, hf, hp, hn⟩ := exists_interpolant ((e φ ψ).mp h)
  obtain ⟨χ, rfl⟩ : ∃ θ : Semisentence L k, ω ▹ (θ : Semiproposition L k) = χ := by
    apply Semiformula.exists_subst_fvar_eq
    intro x hx
    rcases Semiformula.fvar?_rew (Finset.mem_inter.mp (hv hx)).1 with ⟨i, hi⟩ | ⟨y, hy, _⟩
    · have : i = x := by simpa [ω] using hi
      grind
    · simp [Semiformula.FVar?] at hy
  use χ
  and_intros
  · exact (e φ χ).mpr h₁
  · exact (e χ ψ).mpr h₂
  · simpa [hω] using hf
  · intro r h
    have h₃ : r ∈ χ.posRels → r ∈ φ.posRels ∧ r ∈ ψ.posRels := by simpa using @hp r
    have h₄ : r ∈ χ.negRels → r ∈ φ.negRels ∧ r ∈ ψ.negRels := by simpa using @hn r
    suffices r ∈ φ.relationSymbols ∧ r ∈ ψ.relationSymbols by simpa
    grind

end LK

/-! ### Separation and joint consistency of theories -/

namespace Theory

open Entailment

variable {T₁ T₂ : Theory L}

/-- Separation of jointly inconsistent theories by a sentence in their common language. -/
theorem exists_separator (h : Inconsistent (T₁ ∪ T₂)) :
    ∃ χ : Sentence L, T₁ ⊢ χ ∧ T₂ ⊢ ∼χ ∧
      {f | f ∈ χ.functionSymbols} ⊆ T₁.functionSymbols ∩ T₂.functionSymbols ∧
      {r | r ∈ χ.relationSymbols} ⊆ T₁.relationSymbols ∩ T₂.relationSymbols := by
  let : L.DecidableEq := ⟨fun _ ↦ Classical.decEq _, fun _ ↦ Classical.decEq _⟩
  obtain ⟨⟨s₂, hs₂⟩, h₂⟩ := compact_add_right (inconsistent_iff_provable_bot.mp h)
  obtain ⟨⟨s₁, hs₁⟩, h₁⟩ := compact_add_right (T := ∅) (Set.empty_union T₁ ▸ h₂)
  have h₃ : 𝐋𝐊¹ ⊢ (s₁.conj : Proposition L) 🡒 ∼(s₂.conj : Proposition L) := by
    simpa using Proof.empty_provable_iff_eprovable.mp (C_trans h₁ (K_right neg_equiv))
  obtain ⟨χ, hχ₁, hχ₂, hv, hf, hp, hn⟩ := LK.exists_interpolant h₃
  obtain ⟨χ, rfl⟩ : ∃ σ : Sentence L, (σ : Proposition L) = χ :=
    ⟨χ.toEmpty (by simpa using hv), by simp⟩
  have h₄ : T₁ ⊢ s₁.conj := FConj_iff_forall_provable.mpr fun σ hσ ↦ by_axm (hs₁ hσ)
  have h₅ : T₂ ⊢ s₂.conj := FConj_iff_forall_provable.mpr fun σ hσ ↦ by_axm (hs₂ hσ)
  have h₆ : T₁ ⊢ s₁.conj 🡒 χ := Proof.of_LK_provable (by simpa using hχ₁)
  have h₇ : T₂ ⊢ χ 🡒 ∼s₂.conj := Proof.of_LK_provable (by simpa using hχ₂)
  use χ
  and_intros
  · exact h₆ ⨀ h₄
  · exact CN_of_CN_right h₇ ⨀ h₅
  · intro f h
    have : f ∈ s₁.conj.functionSymbols ∧ f ∈ s₂.conj.functionSymbols := by
      simpa using hf (by simpa using h)
    grind [functionSymbols, Semiformula.mem_functionSymbols_conj]
  · intro r h
    have : r ∈ s₁.conj.relationSymbols ∧ r ∈ s₂.conj.relationSymbols := by
      have := @hp r
      have := @hn r
      grind [Multiset.mem_inter]
    grind [relationSymbols, Semiformula.mem_relationSymbols_conj]

lemma compact_lMap {L₁ : Language} {L₂ : Language} {Φ : L₁ →ᵥ L₂} [Φ.Injective]
    {T : Theory L₁} {U : Theory L₂} {σ : Sentence L₂} (h : U ∪ T.lMap Φ ⊢ σ) :
    ∃ τ : Sentence L₁, T ⊢ τ ∧ U ⊢ τ.lMap Φ 🡒 σ := by
  let : L₂.DecidableEq := ⟨fun _ ↦ Classical.decEq _, fun _ ↦ Classical.decEq _⟩
  obtain ⟨⟨s, hs⟩, h⟩ := compact_add_right h
  obtain ⟨τ, hτ⟩ : ∃ τ : Sentence L₁, τ.lMap Φ = s.conj := by
    apply Semiformula.exists_lMap_eq
    · intro k f hf
      obtain ⟨_, hσ, hf⟩ := Semiformula.mem_functionSymbols_conj.mp hf
      obtain ⟨σ, _, rfl⟩ := hs hσ
      exact Semiformula.mem_range_func_of_mem_functionSymbols_lMap hf
    · intro k r hr
      obtain ⟨_, hσ, hr⟩ := Semiformula.mem_relationSymbols_conj.mp hr
      obtain ⟨σ, _, rfl⟩ := hs hσ
      exact Semiformula.mem_range_rel_of_mem_relationSymbols_lMap hr
  use τ
  and_intros
  · apply (Proof.lMap_iff Φ).mp
    exact hτ ▸ FConj_iff_forall_provable.mpr fun σ hσ ↦ by_axm (hs hσ)
  · exact hτ ▸ h

/-- Interpolation relative to theories in the two languages of an amalgam. -/
theorem exists_interpolant {L₁ : Language} {L₂ : Language} {k : ℕ} (A : L₁.Amalgam L₂)
    {T₁ : Theory L₁} {T₂ : Theory L₂} {φ₁ : Semisentence L₁ k} {φ₂ : Semisentence L₂ k}
    (h : T₁.lMap A.push₁ ∪ T₂.lMap A.push₂ ⊢ ∀¹* (φ₁.lMap A.push₁ 🡒 φ₂.lMap A.push₂)) :
    ∃ θ : Semisentence A.inter k,
      T₁ ⊢ ∀¹* (φ₁ 🡒 θ.lMap A.pull₁) ∧ T₂ ⊢ ∀¹* (θ.lMap A.pull₂ 🡒 φ₂) := by
  let : A.union.DecidableEq := ⟨fun _ ↦ Classical.decEq _, fun _ ↦ Classical.decEq _⟩
  obtain ⟨σ₂, hσ₂, h₂⟩ := compact_lMap h
  obtain ⟨σ₁, hσ₁, h₁⟩ := compact_lMap (U := ∅) (Set.empty_union (T₁.lMap A.push₁) ▸ h₂)
  let ψ₁ : Semisentence L₁ k := Rew.castLE k.zero_le ▹ σ₁ ⋏ φ₁
  let ψ₂ : Semisentence L₂ k := Rew.castLE k.zero_le ▹ σ₂ 🡒 φ₂
  have h₃ : (∅ : Theory A.union) ⊢ ∀¹* (ψ₁.lMap A.push₁ 🡒 ψ₂.lMap A.push₂) := by
    apply Proof.small_complete
    intro s hs
    have := Proof.sound_small h₁ hs
    simp_all [Semantics.Models, ψ₁, ψ₂, Semiformula.eval_lMap, Matrix.empty_eq]
  obtain ⟨χ, hχ₁, hχ₂, hf, hr⟩ := LK.exists_interpolant_allClosure h₃
  obtain ⟨θ, rfl⟩ : ∃ θ : Semisentence A.inter k, θ.lMap (A.push₁.comp A.pull₁) = χ := by
    apply Semiformula.exists_lMap_eq
    · intro m f h
      obtain ⟨h₄, h₅⟩ := Multiset.mem_inter.mp (hf h)
      obtain ⟨f₁, rfl⟩ := Semiformula.mem_range_func_of_mem_functionSymbols_lMap h₄
      obtain ⟨f₂, h₂⟩ := Semiformula.mem_range_func_of_mem_functionSymbols_lMap h₅
      obtain ⟨f, rfl, _⟩ := (A.func_eq_iff f₁ f₂).mp h₂.symm
      exact ⟨f, rfl⟩
    · intro m r h
      obtain ⟨h₄, h₅⟩ := Multiset.mem_inter.mp (hr h)
      obtain ⟨r₁, rfl⟩ := Semiformula.mem_range_rel_of_mem_relationSymbols_lMap h₄
      obtain ⟨r₂, h₂⟩ := Semiformula.mem_range_rel_of_mem_relationSymbols_lMap h₅
      obtain ⟨r, rfl, _⟩ := (A.rel_eq_iff r₁ r₂).mp h₂.symm
      exact ⟨r, rfl⟩
  have h₄ : (∅ : Theory L₁) ⊢ ∀¹* (ψ₁ 🡒 θ.lMap A.pull₁) :=
    (Proof.lMap_iff A.push₁).mp (by simpa [Theory.lMap, Semiformula.lMap_comp] using hχ₁)
  have h₅ : (∅ : Theory L₂) ⊢ ∀¹* (θ.lMap A.pull₂ 🡒 ψ₂) :=
    (Proof.lMap_iff A.push₂).mp (by
      simpa [Theory.lMap, A.comm_sq, Semiformula.lMap_comp] using hχ₂)
  use θ
  and_intros
  · apply Proof.small_complete
    intro s hs
    have h₆ := Proof.sound_small hσ₁ hs
    have h₇ : s ⊧ _ := Proof.sound_small h₄ ⟨by simp⟩
    suffices ∀ v, φ₁.Evalb v → (θ.lMap A.pull₁).Evalb v by simpa [Semantics.Models]
    simp_all [Semantics.Models, ψ₁, Matrix.empty_eq]
  · apply Proof.small_complete
    intro s hs
    have h₆ := Proof.sound_small hσ₂ hs
    have h₇ : s ⊧ _ := Proof.sound_small h₅ ⟨by simp⟩
    suffices ∀ v, (θ.lMap A.pull₂).Evalb v → φ₂.Evalb v by simpa [Semantics.Models]
    simp_all [Semantics.Models, ψ₂, Matrix.empty_eq]

/--
Robinson's joint consistency theorem.

- [Rob56]
-/
theorem joint_consistency {L₁ : Language} {L₂ : Language} {T₁ : Theory L₁} {T₂ : Theory L₂}
    (A : L₁.Amalgam L₂) (T : Theory A.inter) [Entailment.Complete T]
    [Consistent T₁] [Consistent T₂] [T.lMap A.pull₁ ⪯ T₁] [T.lMap A.pull₂ ⪯ T₂] :
    Consistent (T₁.lMap A.push₁ ∪ T₂.lMap A.push₂) := by
  by_contra h
  obtain ⟨χ, h₁, h₂, hf, hr⟩ := exists_separator (not_consistent_iff_inconsistent.mp h)
  obtain ⟨χ, rfl⟩ : ∃ χ₀ : Sentence A.inter, χ₀.lMap (A.push₁.comp A.pull₁) = χ := by
    apply Semiformula.exists_lMap_eq
    · intro k f h
      obtain ⟨⟨⟨_, f₁⟩, _, ⟨⟩⟩, ⟨⟨_, f₂⟩, _, e⟩⟩ := by simpa only [functionSymbols_lMap] using hf h
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      obtain ⟨f, rfl, _⟩ := (A.func_eq_iff f₁ f₂).mp (eq_of_heq e).symm
      exact ⟨f, rfl⟩
    · intro k r h
      obtain ⟨⟨⟨_, r₁⟩, _, ⟨⟩⟩, ⟨⟨_, r₂⟩, _, e⟩⟩ := by simpa only [relationSymbols_lMap] using hr h
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      obtain ⟨r, rfl, _⟩ := (A.rel_eq_iff r₁ r₂).mp (eq_of_heq e).symm
      exact ⟨r, rfl⟩
  rcases Complete.con (𝓢 := T) χ with h | h
  · have h₃ : T₂ ⊢ χ.lMap A.pull₂ := WeakerThan.pbl (Proof.lMap A.pull₂ h)
    have h₄ : T₂.lMap A.push₂ ⊢ χ.lMap (A.push₁.comp A.pull₁) := by
      simpa [A.comm_sq, Semiformula.lMap_comp] using Proof.lMap A.push₂ h₃
    exact (consistent_lMap A.push₂ ‹Consistent T₂›).not_bot (neg_mdp h₂ h₄)
  · have h₃ : T₁ ⊢ (∼χ).lMap A.pull₁ := WeakerThan.pbl (Proof.lMap A.pull₁ h)
    have h₄ : T₁.lMap A.push₁ ⊢ ∼χ.lMap (A.push₁.comp A.pull₁) := by
      simpa [Semiformula.lMap_comp] using Proof.lMap A.push₁ h₃
    exact (consistent_lMap A.push₁ ‹Consistent T₁›).not_bot (neg_mdp h₄ h₁)

/-! ### Definability -/

section definability

universe u

variable {L₀ : Language} {L : Language.{u}} {k : ℕ}

/-- `ψ` has the same interpretation in any two models of `T` with the same domain and the same
reduct along `Φ`. -/
def ImplicitlyDefinable (T : Theory L) (Φ : L₀ →ᵥ L) (ψ : Semisentence L k) : Prop :=
  ∀ (M : Type u) [Nonempty M] (s₁ s₂ : Tarski.Structure L M),
    s₁.toStruc ⊧* T → s₂.toStruc ⊧* T → s₁.lMap Φ = s₂.lMap Φ →
      ∀ v : Fin k → M, ψ.Evalb (s := s₁) v ↔ ψ.Evalb (s := s₂) v

/-- `ψ` is equivalent over `T` to a formula of `L₀`. -/
def ExplicitlyDefinable (T : Theory L) (Φ : L₀ →ᵥ L) (ψ : Semisentence L k) : Prop :=
  ∃ θ : Semisentence L₀ k, T ⊢ ∀¹* (ψ 🡘 θ.lMap Φ)

/--
Beth's definability theorem.

- [Bet53]
-/
theorem beth_definability {T : Theory L} {Φ : L₀ →ᵥ L} {ψ : Semisentence L k} :
    T.ImplicitlyDefinable Φ ψ ↔ T.ExplicitlyDefinable Φ ψ := by
  constructor
  · intro h
    let A : L.Amalgam L := .double Φ
    have h₁ : T.lMap A.push₁ ∪ T.lMap A.push₂ ⊢ ∀¹* (ψ.lMap A.push₁ 🡒 ψ.lMap A.push₂) := by
      apply Proof.small_complete
      intro s hs
      have hs₁ : (s.struc.lMap A.push₁).toStruc ⊧* T :=
        ⟨fun _ h ↦ Semiformula.models_lMap.mp <|
          hs.models _ (Set.mem_union_left _ (Set.mem_image_of_mem _ h))⟩
      have hs₂ : (s.struc.lMap A.push₂).toStruc ⊧* T :=
        ⟨fun _ h ↦ Semiformula.models_lMap.mp <|
          hs.models _ (Set.mem_union_right _ (Set.mem_image_of_mem _ h))⟩
      have := h s.Dom _ _ hs₁ hs₂ (congrArg (s.struc.lMap ·) A.comm_sq)
      simpa [Semantics.Models, Semiformula.eval_lMap] using fun v ↦ (this v).mp
    obtain ⟨θ, hθ₁, hθ₂⟩ : ∃ θ : Semisentence L₀ k,
        T ⊢ ∀¹* (ψ 🡒 θ.lMap Φ) ∧ T ⊢ ∀¹* (θ.lMap Φ 🡒 ψ) := exists_interpolant A h₁
    use θ
    apply Proof.small_complete
    intro s hs
    have h₂ := Proof.sound_small hθ₁ hs
    have h₃ := Proof.sound_small hθ₂ hs
    simp_all [Semantics.Models, iff_def]
  · rintro ⟨θ, hθ⟩ M _ s₁ s₂ h₁ h₂ e v
    have H (s : Tarski.Structure L M) (hs : s.toStruc ⊧* T) :
        ∀ v : Fin k → M, ψ.Evalb (s := s) v ↔ θ.Evalb (s := s.lMap Φ) v := by
      simpa [Semantics.Models, Semiformula.eval_lMap] using Proof.sound_small hθ hs
    rw [H s₁ h₁, H s₂ h₂, e]

end definability

end Theory

end FFL.FirstOrder

end
