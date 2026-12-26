module

public import Foundation.FirstOrder.Syntax.Classical.BoundingCollection
public import Foundation.FirstOrder.Tarski.HierarchicalDefinability.PrenexDefinable

/-!
# Models of collection over a bounding

Models of `ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚺 s)` identify each `ℬ.Hierarchy Γ s` formula with
a `Γ`-prenex formula of the same level. With `ℬ.DirectedScheme`, collection for prenex formulas
extends to `ℬ.Hierarchy Γ n`, and with `ℬ.CoveringScheme`, collection for `𝚷 n` extends to
`𝚺 (n + 1)`.

## References

- [HP98]
- [Bus98, pp. 84-85]
-/

@[expose] public section

namespace FFL.FirstOrder.Bounding

open scoped Bounding

open HierarchySymbol

variable {L : Language} {ℬ : Bounding L} {M : Type*} [Nonempty M] [Tarski.Structure L M]
         {Γ Γ' : Polarity} {n m k : ℕ}

lemma DirectedScheme.directed [M↓[L] ⊧* ℬ.DirectedScheme] (R : ℬ) :
    ∀ x y : M, ∃ z, R.val.val ![x, z] ∧ R.val.val ![y, z] := by
  simpa [models_iff, directedAxiom] using Theory.models (T := ℬ.DirectedScheme) M ⟨R, rfl⟩;

lemma CoveringScheme.covering [M↓[L] ⊧* ℬ.CoveringScheme] (R : ℬ) :
    ∀ b : M, ∃ b', ∀ v, R.val.val ![v, b] → ∀ y, R.val.val ![y, v] → R.val.val ![y, b'] := by
  simpa [models_iff, coveringAxiom] using Theory.models (T := ℬ.CoveringScheme) M ⟨R, rfl⟩;

section

variable {C C' : Semiformula L ℕ 2 → Prop}

lemma CollectionScheme.collection [M↓[L] ⊧* ℬ.CollectionScheme C] (R' R : ℬ) {P : M → M → Prop}
    (hP : ∃ e : ℕ → M, ∃ φ : Semiformula L ℕ 2, C φ ∧ ∀ x y, P x y ↔ φ.Eval ![x, y] e)
    (a : M) (h : ∀ x, R'.val.val ![x, a] → ∃ y, P x y) :
    ∃ b, ∀ x, R'.val.val ![x, a] → ∃ y, R.val.val ![y, b] ∧ P x y := by
  obtain ⟨e, φ, hφ, hP⟩ := hP;
  have h₁ : ∀ (e : ℕ → M) (a : M), (∀ x, R'.val.val ![x, a] → ∃ y, φ.Eval ![x, y] e) →
      ∃ b, ∀ x, R'.val.val ![x, a] → ∃ y, R.val.val ![y, b] ∧ φ.Eval ![x, y] e := by
    simpa [models_iff, Semiformula.eval_univCl, collectionAxiom] using
      Theory.models (T := ℬ.CollectionScheme C) M (mem_CollectionScheme_of_mem R' R hφ);
  simpa [hP] using h₁ e a (by simpa [hP] using h);

lemma CollectionScheme.collection_of_prenexDefinable
    [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy Γ n)] (R' R : ℬ) {P : M → M → Prop}
    (hP : ℬ.PrenexDefinableRel Γ n P) (a : M) (h : ∀ x, R'.val.val ![x, a] → ∃ y, P x y) :
    ∃ b, ∀ x, R'.val.val ![x, a] → ∃ y, R.val.val ![y, b] ∧ P x y := by
  obtain ⟨e, φ, hφ, H⟩ := hP.exists_eval_iff;
  exact collection (C := ℬ.PrenexHierarchy Γ n) R' R ⟨e, φ, hφ, fun x y ↦ H ![x, y]⟩ a h;

lemma CollectionScheme.models_of_exists_eval_iff [M↓[L] ⊧* ℬ.CollectionScheme C']
    (h : ∀ φ, C φ → ∃ ψ, C' ψ ∧
      ∀ (e : Fin 2 → M) (f : ℕ → M), φ.Eval e f ↔ ψ.Eval e f) :
    M↓[L] ⊧* ℬ.CollectionScheme C := by
  apply Semantics.modelsSet_iff.mpr;
  rintro _ ⟨R', R, φ, hφ, rfl⟩;
  obtain ⟨ψ, hψ, H⟩ := h φ hφ;
  simpa [models_iff, Semiformula.eval_univCl, collectionAxiom, H] using
    Theory.models (T := ℬ.CollectionScheme C') M (mem_CollectionScheme_of_mem R' R hψ);

end

lemma models_CollectionScheme_iff :
    M↓[L] ⊧* ℬ.CollectionScheme (ℬ.Hierarchy Γ n) ↔
      ∀ (R' R : ℬ) (P : M → M → Prop), Γ-[ℬ, n].DefinableRel P → ∀ a : M,
        (∀ x, R'.val.val ![x, a] → ∃ y, P x y) →
          ∃ b, ∀ x, R'.val.val ![x, a] → ∃ y, R.val.val ![y, b] ∧ P x y := by
  constructor;
  · intro _ R' R P hP;
    obtain ⟨φ, hφ⟩ := hP;
    obtain ⟨e, g, H⟩ := φ.val.exists_eval_rewriteMap_iff;
    exact CollectionScheme.collection (C := ℬ.Hierarchy Γ n) R' R
      ⟨e, _, φ.polarity_prop.rew _, fun x y ↦ ((H ![x, y]).trans hφ.iff).symm⟩;
  · intro H;
    apply Semantics.modelsSet_iff.mpr;
    rintro _ ⟨R', R, φ, hφ, rfl⟩;
    simpa [models_iff, Semiformula.eval_univCl, collectionAxiom] using
      fun e ↦ H R' R _ (definableRel_of_hierarchy hφ e);

lemma models_CollectionScheme_prenexHierarchy_of_le (h : n ≤ m)
    [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy Γ m)] :
    M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy Γ n) :=
  CollectionScheme.models_of_exists_eval_iff fun _ hφ ↦
    (hφ.exists_eval_iff_of_le h).imp fun _ h ↦ ⟨h.1, h.2 M⟩

lemma models_CollectionScheme_prenexHierarchy_of_lt (h : n < m)
    [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy Γ m)] :
    M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy Γ' n) :=
  CollectionScheme.models_of_exists_eval_iff fun _ hφ ↦
    (hφ.exists_eval_iff_of_lt Γ h).imp fun _ h ↦ ⟨h.1, h.2 M⟩

/-! ### Prenex normal form -/

namespace Prenex

universe w

variable {ξ ξ₁ ξ₂ : Type*} {s n₁ n₂ : ℕ}

private def CollectionEquiv.{w', u, v} {L : Language.{u}} {ξ : Type v} (ℬ : Bounding L) (s : ℕ)
    {n : ℕ} (φ ψ : Semiformula L ξ n) : Prop :=
  ∀ (M : Type w') [Nonempty M] [Tarski.Structure L M]
    [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚺 s)] (e : Fin n → M) (f : ξ → M),
      φ.Eval e f ↔ ψ.Eval e f

private def HasPrenex.{w', u, v} {L : Language.{u}} {ξ : Type v} (ℬ : Bounding L) (Γ : Polarity)
    (s : ℕ) {n : ℕ} (φ : Semiformula L ξ n) : Prop :=
  ∃ ψ, ℬ.PrenexHierarchy Γ s ψ ∧ CollectionEquiv.{w'} ℬ s φ ψ

private inductive SigmaBlock.{w', u, v} {L : Language.{u}} {ξ : Type v} (ℬ : Bounding L) (s : ℕ) :
    ℕ → {n : ℕ} → Semiformula L ξ n → Prop
  | zero {n : ℕ} {φ ψ : Semiformula L ξ n} :
    HasPrenex.{w'} ℬ 𝚷 s ψ → CollectionEquiv.{w'} ℬ (s + 1) φ ψ → SigmaBlock ℬ s 0 φ
  | succ {n k : ℕ} {φ : Semiformula L ξ n} {ψ : Semiformula L ξ (n + 1)} :
    SigmaBlock ℬ s k ψ → CollectionEquiv.{w'} ℬ (s + 1) φ (∃¹ ψ) → SigmaBlock ℬ s (k + 1) φ

private lemma CollectionEquiv.succ {φ ψ : Semiformula L ξ n} (h : CollectionEquiv.{w} ℬ s φ ψ) :
    CollectionEquiv.{w} ℬ (s + 1) φ ψ := fun M _ _ _ ↦
  have : M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚺 s) :=
    models_CollectionScheme_prenexHierarchy_of_le s.le_succ;
  h M

private lemma CollectionEquiv.trans {φ ψ χ : Semiformula L ξ n} (h₁ : CollectionEquiv.{w} ℬ s φ ψ)
    (h₂ : CollectionEquiv.{w} ℬ s ψ χ) : CollectionEquiv.{w} ℬ s φ χ :=
  fun M _ _ _ e f ↦ (h₁ M e f).trans (h₂ M e f)

private lemma CollectionEquiv.rew {φ ψ : Semiformula L ξ₁ n₁} (h : CollectionEquiv.{w} ℬ s φ ψ)
    (ω : Rew L ξ₁ n₁ ξ₂ n₂) : CollectionEquiv.{w} ℬ s (ω ▹ φ) (ω ▹ ψ) :=
  fun M _ _ _ e f ↦ by simpa only [Semiformula.eval_rew] using h M _ _

namespace HasPrenex

variable {φ ψ : Semiformula L ξ n}

private lemma of_prenexHierarchy (h : ℬ.PrenexHierarchy Γ s φ) : HasPrenex.{w} ℬ Γ s φ :=
  ⟨φ, h, fun _ _ _ _ _ _ ↦ .rfl⟩

private lemma of_equiv (h : HasPrenex.{w} ℬ Γ s ψ) (H : CollectionEquiv.{w} ℬ s φ ψ) :
    HasPrenex.{w} ℬ Γ s φ := h.imp fun _ h ↦ ⟨h.1, H.trans h.2⟩

private lemma neg (h : HasPrenex.{w} ℬ Γ s φ) : HasPrenex.{w} ℬ Γ.alt s (∼φ) := by
  obtain ⟨ψ, hψ, H⟩ := h;
  exact ⟨∼ψ, hψ.neg, fun M _ _ _ e f ↦ by simp [H M]⟩;

private lemma of_neg (h : HasPrenex.{w} ℬ Γ.alt s (∼φ)) : HasPrenex.{w} ℬ Γ s φ := by
  simpa using h.neg

private lemma rew {φ : Semiformula L ξ₁ n₁} (h : HasPrenex.{w} ℬ Γ s φ) (ω : Rew L ξ₁ n₁ ξ₂ n₂) :
    HasPrenex.{w} ℬ Γ s (ω ▹ φ) := by
  obtain ⟨ψ, hψ, H⟩ := h;
  exact ⟨ω ▹ ψ, hψ.rew ω, H.rew ω⟩;

private lemma alt_succ (h : HasPrenex.{w} ℬ Γ s φ) (Γ' : Polarity) :
    HasPrenex.{w} ℬ Γ' (s + 1) φ := by
  obtain ⟨ψ, hψ, H⟩ := h;
  obtain ⟨χ, hχ, H'⟩ := hψ.exists_eval_iff_of_lt Γ' s.lt_succ_self;
  exact ⟨χ, hχ, H.succ.trans fun M _ _ _ ↦ H' M⟩;

private lemma sigma {φ : Semiformula L ξ (n + 1)} (h : HasPrenex.{w} ℬ 𝚷 s φ) :
    HasPrenex.{w} ℬ 𝚺 (s + 1) (∃¹ φ) := by
  obtain ⟨ψ, hψ, H⟩ := h;
  exact ⟨_, hψ.sigma, fun M _ _ _ e f ↦ by simp [H.succ M]⟩;

private lemma exs {φ : Semiformula L ξ (n + 1)} (h : HasPrenex.{w} ℬ 𝚺 (s + 1) φ) :
    HasPrenex.{w} ℬ 𝚺 (s + 1) (∃¹ φ) := by
  obtain ⟨ψ, hψ, H⟩ := h;
  exact ⟨_, hψ.exs, fun M _ _ _ e f ↦ by simp [H M]⟩;

private lemma exists_sigmaBlock (h : HasPrenex.{w} ℬ 𝚺 (s + 1) φ) :
    ∃ k, SigmaBlock.{w} ℬ s k φ := by
  obtain ⟨ψ, hψ, H⟩ := h;
  suffices ∀ {n} {ψ : Semiformula L ξ n}, ℬ.PrenexHierarchy 𝚺 (s + 1) ψ →
      ∃ k χ, SigmaBlock.{w} ℬ s k χ ∧ ψ = ∃¹ χ by
    obtain ⟨k, χ, hχ, rfl⟩ := this hψ;
    exact ⟨k + 1, .succ hχ H⟩;
  intro n ψ hψ;
  generalize hΓ : (𝚺 : Polarity) = Γ at hψ;
  generalize ht : s + 1 = t at hψ;
  induction hψ with
  | zero | pi | all => simp_all;
  | sigma h =>
    obtain rfl : s = _ := by simpa using ht;
    exact ⟨0, _, .zero (of_prenexHierarchy h) fun _ _ _ _ _ _ ↦ .rfl, rfl⟩;
  | exs _ ih =>
    obtain ⟨k, χ, hχ, rfl⟩ := ih hΓ ht;
    exact ⟨k + 1, _, .succ hχ fun _ _ _ _ _ _ ↦ .rfl, rfl⟩;

end HasPrenex

namespace SigmaBlock

variable {k : ℕ}

private lemma hasPrenex {φ : Semiformula L ξ n} (h : SigmaBlock.{w} ℬ s k φ) :
    HasPrenex.{w} ℬ 𝚺 (s + 1) φ := by
  induction h with
  | zero h H => exact (h.alt_succ 𝚺).of_equiv H;
  | succ _ H ih => exact ih.exs.of_equiv H;

private lemma rew {φ : Semiformula L ξ₁ n₁} (h : SigmaBlock.{w} ℬ s k φ)
    (ω : Rew L ξ₁ n₁ ξ₂ n₂) : SigmaBlock.{w} ℬ s k (ω ▹ φ) := by
  induction h generalizing n₂ with
  | zero h H => exact .zero (h.rew ω) (H.rew ω);
  | succ _ H ih => exact .succ (ih ω.q) (by simpa using H.rew ω);

private lemma bexs {R : ℬ}
    (lower : ∀ {n} (u : Semiterm L ξ n) {φ : Semiformula L ξ (n + 1)}, HasPrenex.{w} ℬ 𝚷 s φ →
      HasPrenex.{w} ℬ 𝚷 s (∃¹[R.val.operator ![#0, Rew.bShift u]] φ))
    {φ : Semiformula L ξ (n + 1)} (h : SigmaBlock.{w} ℬ s k φ) (u : Semiterm L ξ n) :
    SigmaBlock.{w} ℬ s k (∃¹[R.val.operator ![#0, Rew.bShift u]] φ) := by
  induction k generalizing n with
  | zero =>
    rcases h with ⟨h, H⟩;
    exact .zero (lower u h) fun M _ _ _ e f ↦ by simp [H M];
  | succ k ih =>
    rcases h with _ | @⟨_, _, _, ψ, h, H⟩;
    apply SigmaBlock.succ (ih (h.rew (Rew.subst (#1 :> #0 :> (#·.succ.succ)))) (Rew.bShift u));
    intro M _ _ _ e f;
    have hswap : ∀ x y : M, (ψ ⇜ (#1 :> #0 :> (#·.succ.succ))).Eval (x :> y :> e) f ↔
        ψ.Eval (y :> x :> e) f := by
      intro x y;
      rw [Semiformula.eval_substs];
      congr!;
      exact Fin.funext_two (by simp) (by simp) fun i ↦ by simp;
    simp [H M, hswap];
    grind;

private lemma ball {R : ℬ}
    (lower : ∀ {n} (u : Semiterm L ξ n) {φ : Semiformula L ξ (n + 1)}, HasPrenex.{w} ℬ 𝚷 s φ →
      HasPrenex.{w} ℬ 𝚷 s (∀¹[R.val.operator ![#0, Rew.bShift u]] φ) ∧
      HasPrenex.{w} ℬ 𝚷 s (∃¹[R.val.operator ![#0, Rew.bShift u]] φ))
    {φ : Semiformula L ξ (n + 1)} (h : SigmaBlock.{w} ℬ s k φ) (u : Semiterm L ξ n) :
    HasPrenex.{w} ℬ 𝚺 (s + 1) (∀¹[R.val.operator ![#0, Rew.bShift u]] φ) := by
  induction k generalizing n with
  | zero =>
    rcases h with ⟨h, H⟩;
    exact ((lower u h).1.alt_succ 𝚺).of_equiv fun M _ _ _ e f ↦ by simp [H M];
  | succ k ih =>
    rcases h with _ | @⟨_, _, _, ψ, h, H⟩;
    have h' := (h.rew (Rew.subst (#0 :> #1 :> (#·.succ.succ.succ)))).bexs
      (fun u _ h ↦ (lower u h).2) #1;
    apply (ih h' (Rew.bShift u)).exs.of_equiv;
    intro M _ _ _ e f;
    obtain ⟨χ, hχ, Hχ⟩ := h.hasPrenex;
    suffices (∀ x, R.val.val ![x, u.val e f] → ∃ y, ψ.Eval (y :> x :> e) f) ↔
        ∃ b, ∀ x, R.val.val ![x, u.val e f] → ∃ y, R.val.val ![y, b] ∧ ψ.Eval (y :> x :> e) f by
      simpa [H M, Semiformula.eval_insert2, -Semiformula.eval_substs] using this;
    have := CollectionScheme.collection_of_prenexDefinable R R
      (PrenexDefinable.of_prenexHierarchy hχ e f) (u.val e f);
    exact ⟨by simpa [← Hχ M] using this, by grind⟩;

end SigmaBlock

namespace HasPrenex

private lemma binary (op : ∀ {n}, Semiformula L ξ n → Semiformula L ξ n → Semiformula L ξ n)
    (F : Prop → Prop → Prop)
    (hop : ∀ (M : Type w) [Tarski.Structure L M] {n} (φ ψ : Semiformula L ξ n) (e : Fin n → M) f,
      (op φ ψ).Eval e f ↔ F (φ.Eval e f) (ψ.Eval e f))
    (hl : ∀ (M : Type w) [Nonempty M] (p : M → Prop) q, F (∃ x, p x) q ↔ ∃ x, F (p x) q)
    (hr : ∀ (M : Type w) [Nonempty M] p (q : M → Prop), F p (∃ x, q x) ↔ ∃ x, F p (q x))
    (lower : ∀ {n} {φ ψ : Semiformula L ξ n}, HasPrenex.{w} ℬ 𝚷 s φ → HasPrenex.{w} ℬ 𝚷 s ψ →
      HasPrenex.{w} ℬ 𝚷 s (op φ ψ))
    {φ ψ : Semiformula L ξ n} (hφ : HasPrenex.{w} ℬ 𝚺 (s + 1) φ)
    (hψ : HasPrenex.{w} ℬ 𝚺 (s + 1) ψ) : HasPrenex.{w} ℬ 𝚺 (s + 1) (op φ ψ) := by
  obtain ⟨k, hk⟩ := hφ.exists_sigmaBlock;
  clear hφ;
  induction hk with
  | @zero _ φ φ' hφ Hφ =>
    obtain ⟨l, hl⟩ := hψ.exists_sigmaBlock;
    clear hψ;
    induction hl with
    | zero hψ Hψ =>
      exact ((lower hφ hψ).alt_succ 𝚺).of_equiv fun M _ _ _ e f ↦ by simp [hop, Hφ M, Hψ M];
    | succ _ Hψ ih =>
      exact (ih (hφ.rew Rew.bShift) (Hφ.rew Rew.bShift)).exs.of_equiv
        fun M _ _ _ e f ↦ by simp [hop, Hψ M, hr];
  | succ _ Hφ ih =>
    exact (ih (hψ.rew Rew.bShift)).exs.of_equiv fun M _ _ _ e f ↦ by simp [hop, Hφ M, hl];

private lemma and_or {φ ψ : Semiformula L ξ n} (hφ : HasPrenex.{w} ℬ Γ s φ)
    (hψ : HasPrenex.{w} ℬ Γ s ψ) :
    HasPrenex.{w} ℬ Γ s (φ ⋏ ψ) ∧ HasPrenex.{w} ℬ Γ s (φ ⋎ ψ) := by
  induction s generalizing Γ n with
  | zero =>
    obtain ⟨φ', hφ', Hφ⟩ := hφ;
    obtain ⟨ψ', hψ', Hψ⟩ := hψ;
    have hφ' := PrenexHierarchy.zero_iff_bounded.mp hφ';
    have hψ' := PrenexHierarchy.zero_iff_bounded.mp hψ';
    exact ⟨⟨_, .zero Γ (hφ'.and hψ'), fun M _ _ _ e f ↦ by simp [Hφ M, Hψ M]⟩,
      ⟨_, .zero Γ (hφ'.or hψ'), fun M _ _ _ e f ↦ by simp [Hφ M, Hψ M]⟩⟩;
  | succ s ih =>
    have h : ∀ {φ ψ : Semiformula L ξ n}, HasPrenex.{w} ℬ 𝚺 (s + 1) φ →
        HasPrenex.{w} ℬ 𝚺 (s + 1) ψ →
          HasPrenex.{w} ℬ 𝚺 (s + 1) (φ ⋏ ψ) ∧ HasPrenex.{w} ℬ 𝚺 (s + 1) (φ ⋎ ψ) := by
      intro φ ψ hφ hψ;
      constructor;
      · exact binary (· ⋏ ·) And (by simp) (by simp) (by simp) (fun hφ hψ ↦ (ih hφ hψ).1) hφ hψ;
      · exact binary (· ⋎ ·) Or (by simp) (fun M _ _ _ ↦ by simp [exists_or])
          (fun M _ _ _ ↦ by simp [exists_or]) (fun hφ hψ ↦ (ih hφ hψ).2) hφ hψ;
    rcases Γ with _ | _;
    · exact h hφ hψ;
    · have h := h hφ.neg hψ.neg;
      exact ⟨.of_neg (by simpa using h.2), .of_neg (by simpa using h.1)⟩;

private lemma ball_bexs (R : ℬ) (u : Semiterm L ξ n) {φ : Semiformula L ξ (n + 1)}
    (hφ : HasPrenex.{w} ℬ Γ s φ) :
    HasPrenex.{w} ℬ Γ s (∀¹[R.val.operator ![#0, Rew.bShift u]] φ) ∧
      HasPrenex.{w} ℬ Γ s (∃¹[R.val.operator ![#0, Rew.bShift u]] φ) := by
  induction s generalizing Γ n with
  | zero =>
    obtain ⟨φ', hφ', H⟩ := hφ;
    have hφ' := PrenexHierarchy.zero_iff_bounded.mp hφ';
    exact ⟨⟨_, .zero Γ (.ball R.prop (Rew.bShift_positive u) hφ'),
        fun M _ _ _ e f ↦ by simp [H M]⟩,
      ⟨_, .zero Γ (.bexs R.prop (Rew.bShift_positive u) hφ'), fun M _ _ _ e f ↦ by simp [H M]⟩⟩;
  | succ s ih =>
    have h : ∀ {φ : Semiformula L ξ (n + 1)}, HasPrenex.{w} ℬ 𝚺 (s + 1) φ →
        HasPrenex.{w} ℬ 𝚺 (s + 1) (∀¹[R.val.operator ![#0, Rew.bShift u]] φ) ∧
          HasPrenex.{w} ℬ 𝚺 (s + 1) (∃¹[R.val.operator ![#0, Rew.bShift u]] φ) := by
      intro φ hφ;
      obtain ⟨k, hφ⟩ := hφ.exists_sigmaBlock;
      exact ⟨hφ.ball (fun u _ ↦ ih u) u, (hφ.bexs (fun u _ h ↦ (ih u h).2) u).hasPrenex⟩;
    rcases Γ with _ | _;
    · exact h hφ;
    · have h := h hφ.neg;
      exact ⟨.of_neg (by simpa using h.2), .of_neg (by simpa using h.1)⟩;

end HasPrenex

/-- - [HP98] -/
theorem exists_eval_iff_of_hierarchy {φ : Semiformula L ξ n} (h : ℬ.Hierarchy Γ s φ) :
    ∃ φ' : ℬ.Prenex ξ Γ s n,
      ∀ (M : Type*) [Nonempty M] [Tarski.Structure L M]
        [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚺 s)] (e : Fin n → M) (f : ξ → M),
          φ.Eval e f ↔ φ'.val.Eval e f := by
  suffices HasPrenex ℬ Γ s φ by
    obtain ⟨_, hψ, H⟩ := this;
    obtain ⟨φ', rfl⟩ := prenexHierarchy_iff_exists_prenex.mp hψ;
    exact ⟨φ', H⟩;
  induction h with
  | bounded Γ s n h =>
    obtain ⟨ψ, hψ, H⟩ := PrenexHierarchy.exists_eval_iff_of_deltaZero (.bounded 𝚺 0 _ h) Γ s;
    exact ⟨ψ, hψ, fun M _ _ _ ↦ H M⟩;
  | and _ _ ihφ ihψ => exact (ihφ.and_or ihψ).1;
  | or _ _ ihφ ihψ => exact (ihφ.and_or ihψ).2;
  | ball hR pos _ ih =>
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp pos;
    exact (ih.ball_bexs ⟨_, hR⟩ u).1;
  | bexs hR pos _ ih =>
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp pos;
    exact (ih.ball_bexs ⟨_, hR⟩ u).2;
  | exs _ ih => exact ih.exs;
  | all _ ih => exact .of_neg (by simpa using ih.neg.exs);
  | sigma _ ih => exact ih.sigma;
  | pi _ ih => exact .of_neg (by simpa using ih.neg.sigma);
  | dummy_sigma _ ih => exact (HasPrenex.of_neg (Γ := 𝚷) (by simpa using ih.neg.exs)).alt_succ 𝚺;
  | dummy_pi _ ih => exact ih.exs.alt_succ 𝚷;

end Prenex

lemma PrenexDefinable.of_definable [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚺 n)]
    {P : (Fin k → M) → Prop} (hP : Γ-[ℬ, n].Definable P) : ℬ.PrenexDefinable Γ n P := by
  obtain ⟨φ, hφ⟩ := hP;
  obtain ⟨ψ, H⟩ := Prenex.exists_eval_iff_of_hierarchy φ.polarity_prop;
  exact ⟨ψ.val, ψ.val_prenexHierarchy, fun v ↦ (H M v id).symm.trans hφ.iff⟩;

/-! ### Collection for the broad hierarchy -/

/-- - [Bus98, pp. 84-85] -/
theorem models_CollectionScheme_sigma_of_prenexHierarchy
    [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚺 n)] :
    M↓[L] ⊧* ℬ.CollectionScheme (ℬ.Hierarchy 𝚺 n) :=
  models_CollectionScheme_iff.mpr fun R' R _ hP ↦
    CollectionScheme.collection_of_prenexDefinable R' R (.of_definable hP)

section

variable [M↓[L] ⊧* ℬ.DirectedScheme]

lemma directedCollection_of_models [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚷 n)] (R : ℬ) :
    DirectedCollection R M (n + 1) where
  directed _ := DirectedScheme.directed R
  collection t ht R' φ a h := by
    have : M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚷 t) :=
      models_CollectionScheme_prenexHierarchy_of_le (Nat.le_of_lt_succ ht);
    exact CollectionScheme.collection_of_prenexDefinable R' R
      (.of_prenexHierarchy φ.val_prenexHierarchy ![] id) a h;

lemma directedCollection_of_models_prenexHierarchy (Γ : Polarity)
    [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy Γ n)] (R : ℬ) :
    DirectedCollection R M n := by
  rcases n with _ | n;
  · exact ⟨by simp, by simp⟩;
  · have : M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚷 n) :=
      models_CollectionScheme_prenexHierarchy_of_lt (Γ := Γ) n.lt_succ_self;
    exact directedCollection_of_models R;

/-- - [Bus98, pp. 84-85] -/
theorem models_CollectionScheme_hierarchy_of_prenexHierarchy
    [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy Γ n)] :
    M↓[L] ⊧* ℬ.CollectionScheme (ℬ.Hierarchy Γ n) :=
  models_CollectionScheme_iff.mpr fun R' R _ hP ↦
    CollectionScheme.collection_of_prenexDefinable R' R <|
      .of_directedCollection (directedCollection_of_models_prenexHierarchy Γ R) hP

variable [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚷 n)]

lemma exists_pi_definable_iff (R : ℬ) {P : (Fin k → M) → Prop} (hP : 𝚺-[ℬ, n + 1].Definable P) :
    ∃ Q : (Fin (k + 1) → M) → Prop, 𝚷-[ℬ, n].Definable Q ∧ ∀ v, P v ↔ ∃ w, Q (w :> v) := by
  obtain ⟨φ, hφ⟩ := hP;
  obtain ⟨ψ, hψ⟩ := AlternatingPrenex.exists_eval_iff_of_hierarchy R φ.sigma_prop;
  exact ⟨_, .mkPolarity ψ.sigmaInv.val AlternatingPrenex.val_hierarchy fun _ ↦ .rfl,
    fun v ↦ hφ.iff.symm.trans <| (hψ M (directedCollection_of_models R) v id).trans <|
      ψ.models_sigmaInv v⟩;

lemma exists_pi_definableRel_iff (R : ℬ) {P : M → Prop} (hP : 𝚺-[ℬ, n + 1].DefinablePred P) :
    ∃ Q : M → M → Prop, 𝚷-[ℬ, n].DefinableRel Q ∧ ∀ x, P x ↔ ∃ w, Q x w := by
  obtain ⟨Q, hQ, H⟩ := exists_pi_definable_iff R hP;
  exact ⟨fun x w ↦ Q ![w, x], (hQ.retraction ![1, 0]).of_iff fun v ↦
    .of_eq <| congrArg Q <| funext <| by simp [Fin.forall_fin_succ], fun x ↦ H ![x]⟩;

theorem models_CollectionScheme_sigma_succ_of_pi [M↓[L] ⊧* ℬ.CoveringScheme] :
    M↓[L] ⊧* ℬ.CollectionScheme (ℬ.Hierarchy 𝚺 (n + 1)) := by
  apply models_CollectionScheme_iff.mpr;
  intro R' R P hP a h;
  obtain ⟨Q, hQ, H⟩ := exists_pi_definable_iff R hP;
  have hS : 𝚷-[ℬ, n].DefinableRel fun x v : M ↦
      ∃ y, R.val.val ![y, v] ∧ ∃ z, R.val.val ![z, v] ∧ Q ![z, x, y] := by
    have h₁ : 𝚷-[ℬ, n].DefinableRel₃ fun y x v : M ↦ ∃ z, R.val.val ![z, v] ∧ Q ![z, x, y] := by
      simpa using Definable.bexs R.prop (P := fun w z ↦ Q ![z, w 1, w 0])
        ((hQ.retraction ![0, 2, 1]).of_iff fun w ↦
          .of_eq <| congrArg Q <| funext <| by simp [Fin.forall_fin_succ]) #2;
    simpa using Definable.bexs R.prop
      (P := fun w y ↦ ∃ z, R.val.val ![z, w 1] ∧ Q ![z, w 0, y]) h₁ #1;
  obtain ⟨b, hb⟩ := (models_CollectionScheme_iff (Γ := 𝚷)).mp
    models_CollectionScheme_hierarchy_of_prenexHierarchy R' R _ hS a <| by
      intro x hx;
      obtain ⟨y, hy⟩ := h x hx;
      obtain ⟨z, hz⟩ := (H ![x, y]).mp hy;
      obtain ⟨v, hyv, hzv⟩ := DirectedScheme.directed R y z;
      exact ⟨v, y, hyv, z, hzv, hz⟩;
  obtain ⟨b', hb'⟩ := CoveringScheme.covering R b;
  use b';
  intro x hx;
  obtain ⟨v, hvb, y, hyv, z, _, hz⟩ := hb x hx;
  exact ⟨y, hb' v hvb y hyv, (H ![x, y]).mpr ⟨z, hz⟩⟩;

end

end FFL.FirstOrder.Bounding
