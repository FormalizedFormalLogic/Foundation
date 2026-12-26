module

public import Foundation.FirstOrder.Syntax.Classical.BoundingHierarchy

/-!
# Prenex normal form over a bounding

Logical connectives, bounded quantifiers and like quantifiers on `ℬ.AlternatingPrenex Γ s ξ n`.
Witnesses are bounded by a fixed operator `R : ℬ`, and in structures satisfying
`DirectedCollection R M s` every `ℬ.Hierarchy Γ s` formula is equivalent to one in
`ℬ.AlternatingPrenex Γ s`. In particular every `ℬ.Prenex ξ Γ s n` is equivalent to its
`Prenex.toAlternatingPrenex R`.

## References

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder.Bounding

variable {L : Language} {ℬ : Bounding L} {Γ : Polarity} {s t n : ℕ} {ξ : Type*}

/-- For `s > 0`, `R` is directed on `M` and collects witnesses for `𝚷`-prenex formulas of
level below `s`. -/
structure DirectedCollection (R : ℬ) (M : Type*) [Tarski.Structure L M] (s : ℕ) : Prop where
  directed : 0 < s → ∀ x y : M, ∃ z, R.val.val ![x, z] ∧ R.val.val ![y, z]
  collection : ∀ t < s, ∀ (R' : ℬ) (φ : ℬ.AlternatingPrenex 𝚷 t M 2) (a : M),
    (∀ x, R'.val.val ![x, a] → ∃ y, φ.val.Eval ![y, x] id) →
      ∃ b, ∀ x, R'.val.val ![x, a] → ∃ y, R.val.val ![y, b] ∧ φ.val.Eval ![y, x] id

lemma DirectedCollection.mono {R : ℬ} {M : Type*} [Tarski.Structure L M]
    (h : DirectedCollection R M s) (hts : t ≤ s) : DirectedCollection R M t :=
  ⟨fun ht ↦ h.directed (ht.trans_le hts), fun _ hr ↦ h.collection _ (hr.trans_le hts)⟩

namespace AlternatingPrenex

mutual

def ball (R R' : ℬ) : {Γ : Polarity} → {s n : ℕ} →
    Semiterm L ξ n → ℬ.AlternatingPrenex Γ s ξ (n + 1) → ℬ.AlternatingPrenex Γ s ξ n
  | _, 0, _, u, φ => ⟨⟨_, .ball R'.prop (Rew.bShift_positive u) φ.matrix.bounded⟩⟩
  | 𝚺, _ + 1, _, u, φ =>
      (ball R R' (Rew.bShift u)
        (bexs R R #1 (φ.sigmaInv.rew (Rew.subst (#0 :> #1 :> (#·.succ.succ.succ)))))).sigma
  | 𝚷, _ + 1, _, u, φ => ∼(bexs R R' u (∼φ))
termination_by Γ s => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

def bexs (R R' : ℬ) : {Γ : Polarity} → {s n : ℕ} →
    Semiterm L ξ n → ℬ.AlternatingPrenex Γ s ξ (n + 1) → ℬ.AlternatingPrenex Γ s ξ n
  | _, 0, _, u, φ => ⟨⟨_, .bexs R'.prop (Rew.bShift_positive u) φ.matrix.bounded⟩⟩
  | 𝚺, _ + 1, _, u, φ =>
      (bexs R R' (Rew.bShift u) (φ.sigmaInv.rew (Rew.subst (#1 :> #0 :> (#·.succ.succ))))).sigma
  | 𝚷, _ + 1, _, u, φ => ∼(ball R R' u (∼φ))
termination_by Γ s => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

end

mutual

def and (R : ℬ) : {Γ : Polarity} → {s n : ℕ} →
    ℬ.AlternatingPrenex Γ s ξ n → ℬ.AlternatingPrenex Γ s ξ n → ℬ.AlternatingPrenex Γ s ξ n
  | _, 0, _, φ, ψ => ⟨⟨_, .and φ.matrix.bounded ψ.matrix.bounded⟩⟩
  | 𝚺, _ + 1, _, φ, ψ =>
      (and R (bexs R R #0 (φ.sigmaInv.rew (Rew.subst (#0 :> (#·.succ.succ)))))
        (bexs R R #0 (ψ.sigmaInv.rew (Rew.subst (#0 :> (#·.succ.succ)))))).sigma
  | 𝚷, _ + 1, _, φ, ψ => ∼(or R (∼φ) (∼ψ))
termination_by Γ s => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

def or (R : ℬ) : {Γ : Polarity} → {s n : ℕ} →
    ℬ.AlternatingPrenex Γ s ξ n → ℬ.AlternatingPrenex Γ s ξ n → ℬ.AlternatingPrenex Γ s ξ n
  | _, 0, _, φ, ψ => ⟨⟨_, .or φ.matrix.bounded ψ.matrix.bounded⟩⟩
  | 𝚺, _ + 1, _, φ, ψ => (or R φ.sigmaInv ψ.sigmaInv).sigma
  | 𝚷, _ + 1, _, φ, ψ => ∼(and R (∼φ) (∼ψ))
termination_by Γ s => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

end

def exs (R : ℬ) (φ : ℬ.AlternatingPrenex 𝚺 (s + 1) ξ (n + 1)) : ℬ.AlternatingPrenex 𝚺 (s + 1) ξ n :=
  (bexs R R #0
    (bexs R R #1 (φ.sigmaInv.rew (Rew.subst (#0 :> #1 :> (#·.succ.succ.succ)))))).sigma

def all (R : ℬ) (φ : ℬ.AlternatingPrenex 𝚷 (s + 1) ξ (n + 1)) : ℬ.AlternatingPrenex 𝚷 (s + 1) ξ n :=
  ∼(exs R (∼φ))

def exsItr (R : ℬ) : (k : ℕ) →
    ℬ.AlternatingPrenex 𝚺 (s + 1) ξ (n + k) → ℬ.AlternatingPrenex 𝚺 (s + 1) ξ n
  | 0,     φ => φ
  | k + 1, φ => exsItr R k (exs R φ)

def allItr (R : ℬ) : (k : ℕ) →
    ℬ.AlternatingPrenex 𝚷 (s + 1) ξ (n + k) → ℬ.AlternatingPrenex 𝚷 (s + 1) ξ n
  | 0,     φ => φ
  | k + 1, φ => allItr R k (all R φ)

section models

variable {R : ℬ} {M : Type*} [Tarski.Structure L M] {f : ξ → M}

private lemma eval_neg (φ : ℬ.AlternatingPrenex Γ s ξ n) (e : Fin n → M) :
    (∼φ).val.Eval e f ↔ ¬φ.val.Eval e f := by
  simp

mutual

lemma models_ball (R' : ℬ) : {Γ : Polarity} → {s n : ℕ} → DirectedCollection R M s →
    (u : Semiterm L ξ n) → (φ : ℬ.AlternatingPrenex Γ s ξ (n + 1)) → (e : Fin n → M) →
      ((ball R R' u φ).val.Eval e f ↔
        ∀ x, R'.val.val ![x, u.val e f] → φ.val.Eval (x :> e) f)
  | _, 0, _, _, u, φ, e => by simp [ball, val];
  | 𝚺, s + 1, _, h, u, φ, e => by
    have h' := h.mono s.le_succ;
    simp only [ball, models_sigma, models_ball R' h', models_bexs R h', val_rew,
      Semiformula.eval_insert2, Semiterm.val_bShift, models_sigmaInv φ];
    constructor;
    · rintro ⟨w, hw⟩ x hx;
      exact (hw x hx).imp fun _ ↦ And.right;
    · intro hφ;
      let ψ : ℬ.AlternatingPrenex 𝚷 s M 2 :=
        φ.sigmaInv.rew <| Rew.bind (#0 :> #1 :> fun i ↦ &(e i)) fun x ↦ &(f x);
      have hψ : ∀ x y : M, ψ.val.Eval ![y, x] id ↔ φ.sigmaInv.val.Eval (y :> x :> e) f := by
        intro x y;
        rw [val_rew, Semiformula.eval_rew];
        congr!;
        exact Fin.funext_two (by simp) (by simp) fun i ↦ by simp;
      simpa [hψ] using h.collection s s.lt_succ_self R' ψ (u.val e f) (by simpa [hψ] using hφ);
  | 𝚷, s + 1, _, h, u, φ, e => by
    rw [ball];
    exact (eval_neg _ e).trans <| by grind [models_bexs R' h u (∼φ), eval_neg];
termination_by Γ s => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

lemma models_bexs (R' : ℬ) : {Γ : Polarity} → {s n : ℕ} → DirectedCollection R M s →
    (u : Semiterm L ξ n) → (φ : ℬ.AlternatingPrenex Γ s ξ (n + 1)) → (e : Fin n → M) →
      ((bexs R R' u φ).val.Eval e f ↔
        ∃ x, R'.val.val ![x, u.val e f] ∧ φ.val.Eval (x :> e) f)
  | _, 0, _, _, u, φ, e => by simp [bexs, val];
  | 𝚺, s + 1, _, h, u, φ, e => by
    have hswap : ∀ x y : M,
        (φ.sigmaInv.val ⇜ (#1 :> #0 :> (#·.succ.succ))).Eval (x :> y :> e) f ↔
          φ.sigmaInv.val.Eval (y :> x :> e) f := by
      intro x y;
      rw [Semiformula.eval_substs];
      congr!;
      exact Fin.funext_two (by simp) (by simp) fun i ↦ by simp;
    simp only [bexs, models_sigma, models_bexs R' (h.mono s.le_succ), val_rew, hswap,
      Semiterm.val_bShift, models_sigmaInv φ];
    grind;
  | 𝚷, s + 1, _, h, u, φ, e => by
    rw [bexs];
    exact (eval_neg _ e).trans <| by grind [models_ball R' h u (∼φ), eval_neg];
termination_by Γ s => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

end

mutual

lemma models_and : {Γ : Polarity} → {s n : ℕ} → DirectedCollection R M s →
    (φ ψ : ℬ.AlternatingPrenex Γ s ξ n) → (e : Fin n → M) →
      ((and R φ ψ).val.Eval e f ↔ φ.val.Eval e f ∧ ψ.val.Eval e f)
  | _, 0, _, _, φ, ψ, e => by simp [and, val];
  | 𝚺, s + 1, _, h, φ, ψ, e => by
    have h' := h.mono s.le_succ;
    simp only [and, models_sigma, models_and h', models_bexs R h', val_rew,
      Semiformula.eval_insert1, models_sigmaInv φ, models_sigmaInv ψ];
    constructor;
    · grind;
    · rintro ⟨⟨x, hx⟩, y, hy⟩;
      obtain ⟨z, hxz, hyz⟩ := h.directed s.succ_pos x y;
      exact ⟨z, ⟨x, by simpa using hxz, hx⟩, y, by simpa using hyz, hy⟩;
  | 𝚷, s + 1, _, h, φ, ψ, e => by
    rw [and];
    exact (eval_neg _ e).trans <| by grind [models_or h (∼φ) (∼ψ), eval_neg];
termination_by Γ s => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

lemma models_or : {Γ : Polarity} → {s n : ℕ} → DirectedCollection R M s →
    (φ ψ : ℬ.AlternatingPrenex Γ s ξ n) → (e : Fin n → M) →
      ((or R φ ψ).val.Eval e f ↔ φ.val.Eval e f ∨ ψ.val.Eval e f)
  | _, 0, _, _, φ, ψ, e => by simp [or, val];
  | 𝚺, s + 1, _, h, φ, ψ, e => by
    simp only [or, models_sigma, models_or (h.mono s.le_succ), models_sigmaInv φ,
      models_sigmaInv ψ, exists_or];
  | 𝚷, s + 1, _, h, φ, ψ, e => by
    rw [or];
    exact (eval_neg _ e).trans <| by grind [models_and h (∼φ) (∼ψ), eval_neg];
termination_by Γ s => (s, match Γ with | 𝚺 => 0 | 𝚷 => 1)

end

lemma models_or_sigma (h : DirectedCollection R M s)
    (φ ψ : ℬ.AlternatingPrenex 𝚺 (s + 1) ξ n) (e : Fin n → M) :
    (or R φ ψ).val.Eval e f ↔ φ.val.Eval e f ∨ ψ.val.Eval e f := by
  simp only [or, models_sigma, models_or h, models_sigmaInv φ, models_sigmaInv ψ, exists_or];

lemma models_exs (h : DirectedCollection R M (s + 1))
    (φ : ℬ.AlternatingPrenex 𝚺 (s + 1) ξ (n + 1)) (e : Fin n → M) :
    (exs R φ).val.Eval e f ↔ ∃ x, φ.val.Eval (x :> e) f := by
  have h' := h.mono s.le_succ;
  simp only [exs, models_sigma, models_bexs R h', val_rew, Semiformula.eval_insert2,
    models_sigmaInv φ];
  constructor;
  · grind;
  · rintro ⟨x, y, hφ⟩;
    obtain ⟨z, hxz, hyz⟩ := h.directed s.succ_pos x y;
    exact ⟨z, x, by simpa using hxz, y, by simpa using hyz, hφ⟩;

lemma models_all (h : DirectedCollection R M (s + 1))
    (φ : ℬ.AlternatingPrenex 𝚷 (s + 1) ξ (n + 1)) (e : Fin n → M) :
    (all R φ).val.Eval e f ↔ ∀ x, φ.val.Eval (x :> e) f := by
  rw [all];
  exact (eval_neg _ e).trans <| (models_exs h (∼φ) e).not.trans <| not_exists.trans <|
    forall_congr' fun _ ↦ (eval_neg φ _).not_left;

lemma models_exsItr (h : DirectedCollection R M (s + 1)) : (k : ℕ) →
    (φ : ℬ.AlternatingPrenex 𝚺 (s + 1) ξ (n + k)) → (e : Fin n → M) →
      ((exsItr R k φ).val.Eval e f ↔ (∃¹^[k] φ.val).Eval e f)
  | 0,     _, _ => .rfl
  | k + 1, φ, e => (models_exsItr h k (exs R φ) e).trans <| by
    simp only [exsItr_succ, Semiformula.eval_exsItr, Semiformula.eval_ex, models_exs h];

lemma models_allItr (h : DirectedCollection R M (s + 1)) : (k : ℕ) →
    (φ : ℬ.AlternatingPrenex 𝚷 (s + 1) ξ (n + k)) → (e : Fin n → M) →
      ((allItr R k φ).val.Eval e f ↔ (∀¹^[k] φ.val).Eval e f)
  | 0,     _, _ => .rfl
  | k + 1, φ, e => (models_allItr h k (all R φ) e).trans <| by
    simp only [allItr_succ, Semiformula.eval_allItr, Semiformula.eval_all, models_all h];

end models

theorem exists_eval_iff_of_hierarchy (R : ℬ) {φ : Semiformula L ξ n}
    (h : ℬ.Hierarchy Γ s φ) :
    ∃ φ' : ℬ.AlternatingPrenex Γ s ξ n,
      ∀ (M : Type*) [Nonempty M] [Tarski.Structure L M], DirectedCollection R M s →
        ∀ (e : Fin n → M) (f : ξ → M), φ.Eval e f ↔ φ'.val.Eval e f := by
  induction h with
  | bounded Γ s n h =>
    exact ⟨ofΔ₀ ⟨_, h⟩ Γ s, fun _ _ _ _ e _ ↦ (models_ofΔ₀ ⟨_, h⟩ e).symm⟩;
  | and _ _ ihφ ihψ =>
    obtain ⟨φ', hφ'⟩ := ihφ;
    obtain ⟨ψ', hψ'⟩ := ihψ;
    exact ⟨and R φ' ψ', fun M _ _ h e f ↦ by simp [models_and h, hφ' M h, hψ' M h]⟩;
  | or _ _ ihφ ihψ =>
    obtain ⟨φ', hφ'⟩ := ihφ;
    obtain ⟨ψ', hψ'⟩ := ihψ;
    exact ⟨or R φ' ψ', fun M _ _ h e f ↦ by simp [models_or h, hφ' M h, hψ' M h]⟩;
  | ball hR pos _ ih =>
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp pos;
    obtain ⟨φ', hφ'⟩ := ih;
    exact ⟨ball R ⟨_, hR⟩ u φ', fun M _ _ h e f ↦ by simp [models_ball _ h, hφ' M h]⟩;
  | bexs hR pos _ ih =>
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp pos;
    obtain ⟨φ', hφ'⟩ := ih;
    exact ⟨bexs R ⟨_, hR⟩ u φ', fun M _ _ h e f ↦ by simp [models_bexs _ h, hφ' M h]⟩;
  | exs _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    exact ⟨exs R φ', fun M _ _ h e f ↦ by simp [models_exs h, hφ' M h, -val_sigmaInv]⟩;
  | all _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    exact ⟨all R φ', fun M _ _ h e f ↦ by simp [models_all h, hφ' M h, -val_piInv]⟩;
  | sigma _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    exact ⟨φ'.sigma, fun M _ _ h e f ↦ by simp [-val_sigmaInv, hφ' M (h.mono (Nat.le_succ _))]⟩;
  | pi _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    exact ⟨φ'.pi, fun M _ _ h e f ↦ by simp [-val_piInv, hφ' M (h.mono (Nat.le_succ _))]⟩;
  | dummy_sigma _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    exact ⟨(all R φ').altUp, fun M _ _ h e f ↦ by
      have h' := h.mono (Nat.le_succ _);
      exact (forall_congr' fun x ↦ hφ' M h' (x :> e) f).trans
        ((models_all h' φ' e).symm.trans (models_altUp _ e).symm)⟩;
  | dummy_pi _ ih =>
    obtain ⟨φ', hφ'⟩ := ih;
    exact ⟨(exs R φ').altUp, fun M _ _ h e f ↦ by
      have h' := h.mono (Nat.le_succ _);
      exact (exists_congr fun x ↦ hφ' M h' (x :> e) f).trans
        ((models_exs h' φ' e).symm.trans (models_altUp _ e).symm)⟩;

end AlternatingPrenex

namespace Prenex

/-- Contracts each block of like quantifiers to a single quantifier bounding the others by `R`. -/
def toAlternatingPrenex (R : ℬ) : {Γ : Polarity} → {s n : ℕ} →
    ℬ.Prenex ξ Γ s n → ℬ.AlternatingPrenex Γ s ξ n
  | _, _, _, zero _ φ  => ⟨φ⟩
  | 𝚺, _, _, block k φ => .exsItr R k (φ.toAlternatingPrenex R).sigma
  | 𝚷, _, _, block k φ => .allItr R k (φ.toAlternatingPrenex R).pi

lemma models_toAlternatingPrenex {R : ℬ} {M : Type*} [Tarski.Structure L M] {f : ξ → M}
    (h : DirectedCollection R M s) (φ : ℬ.Prenex ξ Γ s n) (e : Fin n → M) :
    (φ.toAlternatingPrenex R).val.Eval e f ↔ φ.val.Eval e f := by
  induction φ with
  | zero => rfl;
  | @block Γ s n k φ ih =>
    have ih := ih (h.mono s.le_succ);
    rcases Γ with _ | _;
    · simp only [toAlternatingPrenex, AlternatingPrenex.models_exsItr h, val, exsItr_succ,
        Semiformula.eval_exsItr, Semiformula.eval_ex];
      exact exists_congr fun _ ↦ (AlternatingPrenex.models_sigma _ _).trans <|
        exists_congr fun _ ↦ ih _;
    · simp only [toAlternatingPrenex, AlternatingPrenex.models_allItr h, val, allItr_succ,
        Semiformula.eval_allItr, Semiformula.eval_all];
      exact forall_congr' fun _ ↦ (AlternatingPrenex.models_pi _ _).trans <|
        forall_congr' fun _ ↦ ih _;

end Prenex

namespace AlternatingPrenex

@[simp]
lemma toAlternatingPrenex_toPrenex (R : ℬ) (φ : ℬ.AlternatingPrenex Γ s ξ n) :
    φ.toPrenex.toAlternatingPrenex R = φ := by
  induction s generalizing Γ n with
  | zero => rfl;
  | succ s ih =>
    rcases Γ with _ | _;
    · apply (congrArg sigma (ih φ.sigmaInv)).trans;
      rcases φ with ⟨⟨φ, h⟩⟩;
      simp [sigma, sigmaInv, Bounding.Semiformula.rew, ← TransitiveRewriting.comp_app];
    · apply (congrArg pi (ih φ.piInv)).trans;
      rcases φ with ⟨⟨φ, h⟩⟩;
      simp [pi, piInv, Bounding.Semiformula.rew, ← TransitiveRewriting.comp_app];

end AlternatingPrenex

end FFL.FirstOrder.Bounding
