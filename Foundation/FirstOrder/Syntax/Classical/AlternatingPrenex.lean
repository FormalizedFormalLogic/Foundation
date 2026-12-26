module

public import Foundation.FirstOrder.Syntax.Classical.BoundingCollection
public import Foundation.FirstOrder.Syntax.Classical.BoundingHierarchy

/-!
# Prenex formulas with one quantifier in each block

`ℬ.AlternatingPrenex Γ s ξ n` is the type of `Γ`-prenex formulas of level `s` with a `ℬ`-bounded
matrix and exactly one quantifier in each block, with logical connectives, bounded quantifiers and
like quantifiers on it. Witnesses are bounded by a fixed operator `R : ℬ`, and in structures
satisfying `DirectedCollection R M s` every `ℬ.Hierarchy Γ s` formula is equivalent to one in
`ℬ.AlternatingPrenex Γ s`. In particular every `ℬ.Prenex ξ Γ s n` is equivalent to its
`Prenex.toAlternatingPrenex R`. Models of `ℬ.DirectedAxiom` and of `ℬ.CollectionScheme` over
`ℬ.PrenexHierarchy 𝚷 s` satisfy `DirectedCollection R M (s + 1)`.

## References

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder.Bounding

variable {L : Language} {ℬ : Bounding L} {Γ : Polarity} {s t n : ℕ} {ξ : Type*}

/-- A `Γ`-prenex formula of level `s` with a `ℬ`-bounded matrix and one quantifier in each block. -/
structure AlternatingPrenex (ℬ : Bounding L) (Γ : Polarity) (s : ℕ) (ξ : Type*) (n : ℕ) where
  matrix : ℬ.Semiformula ξ (n + s)

namespace AlternatingPrenex

variable {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ}

@[coe]
def val (φ : ℬ.AlternatingPrenex Γ s ξ n) : Semiformula L ξ n :=
  φ.matrix.val.toAlternatingPrenex Γ s

instance : CoeTC (ℬ.AlternatingPrenex Γ s ξ n) (Semiformula L ξ n) := ⟨val⟩

def neg (φ : ℬ.AlternatingPrenex Γ s ξ n) : ℬ.AlternatingPrenex Γ.alt s ξ n :=
  ⟨⟨∼φ.matrix.val, φ.matrix.bounded.neg⟩⟩

instance : HTilde (ℬ.AlternatingPrenex Γ s ξ n) (ℬ.AlternatingPrenex Γ.alt s ξ n) := ⟨neg⟩

def rew (φ : ℬ.AlternatingPrenex Γ s ξ₁ n₁) (ω : Rew L ξ₁ n₁ ξ₂ n₂) :
    ℬ.AlternatingPrenex Γ s ξ₂ n₂ :=
  ⟨φ.matrix.rew (ω.qpow s)⟩

def sigma (φ : ℬ.AlternatingPrenex 𝚷 s ξ (n + 1)) : ℬ.AlternatingPrenex 𝚺 (s + 1) ξ n :=
  ⟨φ.matrix.rew (Rew.castLE (Nat.succ_add n s).le)⟩

def pi (φ : ℬ.AlternatingPrenex 𝚺 s ξ (n + 1)) : ℬ.AlternatingPrenex 𝚷 (s + 1) ξ n :=
  ⟨φ.matrix.rew (Rew.castLE (Nat.succ_add n s).le)⟩

def sigmaInv (φ : ℬ.AlternatingPrenex 𝚺 (s + 1) ξ n) : ℬ.AlternatingPrenex 𝚷 s ξ (n + 1) :=
  ⟨φ.matrix.rew (Rew.castLE (Nat.succ_add n s).ge)⟩

def piInv (φ : ℬ.AlternatingPrenex 𝚷 (s + 1) ξ n) : ℬ.AlternatingPrenex 𝚺 s ξ (n + 1) :=
  ⟨φ.matrix.rew (Rew.castLE (Nat.succ_add n s).ge)⟩

def altUp (φ : ℬ.AlternatingPrenex Γ s ξ n) : ℬ.AlternatingPrenex Γ.alt (s + 1) ξ n := by
  rcases Γ with _ | _;
  · exact (φ.rew Rew.bShift).pi;
  · exact (φ.rew Rew.bShift).sigma;

def ofΔ₀ (φ : ℬ.Semiformula ξ n) : (Γ : Polarity) → (s : ℕ) → ℬ.AlternatingPrenex Γ s ξ n
  | Γ, 0     => ⟨φ⟩
  | Γ, s + 1 => by simpa using altUp (ofΔ₀ φ Γ.alt s)

def verum : ℬ.AlternatingPrenex Γ s ξ n := ofΔ₀ ⟨⊤, .verum n⟩ Γ s

def falsum : ℬ.AlternatingPrenex Γ s ξ n := ofΔ₀ ⟨⊥, .falsum n⟩ Γ s

def rel {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : ℬ.AlternatingPrenex Γ s ξ n :=
  ofΔ₀ ⟨.rel r v, .rel r v⟩ Γ s

def nrel {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : ℬ.AlternatingPrenex Γ s ξ n :=
  ofΔ₀ ⟨.nrel r v, .nrel r v⟩ Γ s

def succ : {Γ : Polarity} → {s n : ℕ} →
    ℬ.AlternatingPrenex Γ s ξ n → ℬ.AlternatingPrenex Γ (s + 1) ξ n
  | Γ, 0,     _, φ => ofΔ₀ φ.matrix Γ 1
  | 𝚺, _ + 1, _, φ => φ.sigmaInv.succ.sigma
  | 𝚷, _ + 1, _, φ => φ.piInv.succ.pi

@[simp, grind .]
lemma val_hierarchy {φ : ℬ.AlternatingPrenex Γ s ξ n} : ℬ.Hierarchy Γ s φ.val := by
  simpa [val] using Hierarchy.toAlternatingPrenex (Γ := Γ) (j := 0) φ.matrix.hierarchy;

@[simp, grind .]
lemma val_deltaZero {φ : ℬ.AlternatingPrenex Γ 0 ξ n} : ℬ.Hierarchy 𝚺 0 φ.val := φ.matrix.hierarchy

@[simp, grind .]
lemma val_neg (φ : ℬ.AlternatingPrenex Γ s ξ n) : (∼φ).val = ∼φ.val :=
  (Semiformula.neg_toAlternatingPrenex ..).symm

@[simp, grind .]
lemma val_rew (φ : ℬ.AlternatingPrenex Γ s ξ₁ n₁) (ω : Rew L ξ₁ n₁ ξ₂ n₂) :
    (φ.rew ω).val = ω ▹ φ.val := by
  simp [val, rew];

@[simp, grind .]
lemma val_sigma {φ : ℬ.AlternatingPrenex 𝚷 s ξ (n + 1)} : φ.sigma.val = ∃¹ φ.val := by
  simp [val, sigma, Rewriting.quantItr_succ_smul_castLE];

@[simp, grind .]
lemma val_pi {φ : ℬ.AlternatingPrenex 𝚺 s ξ (n + 1)} : φ.pi.val = ∀¹ φ.val := by
  simp [val, pi, Rewriting.quantItr_succ_smul_castLE];

@[simp, grind .]
lemma val_sigmaInv {φ : ℬ.AlternatingPrenex 𝚺 (s + 1) ξ n} : φ.val = ∃¹ φ.sigmaInv.val := by
  unfold val sigmaInv;
  rw [Semiformula.val_rew, ← Polarity.quant_sigma, ← Polarity.alt_sigma,
    ← Rewriting.quantItr_succ_smul_castLE, ← TransitiveRewriting.comp_app];
  simp;

@[simp, grind .]
lemma val_piInv {φ : ℬ.AlternatingPrenex 𝚷 (s + 1) ξ n} : φ.val = ∀¹ φ.piInv.val := by
  unfold val piInv;
  rw [Semiformula.val_rew, ← Polarity.quant_pi, ← Polarity.alt_pi,
    ← Rewriting.quantItr_succ_smul_castLE, ← TransitiveRewriting.comp_app];
  simp;

section models

variable {M : Type*} [Tarski.Structure L M] {f : ξ → M}

lemma models_sigmaInv (φ : ℬ.AlternatingPrenex 𝚺 (s + 1) ξ n) (e : Fin n → M) :
    Semiformula.Eval e f φ.val ↔ ∃ x, Semiformula.Eval (x :> e) f φ.sigmaInv.val := by
  rw [val_sigmaInv, Semiformula.eval_ex];

lemma models_piInv (φ : ℬ.AlternatingPrenex 𝚷 (s + 1) ξ n) (e : Fin n → M) :
    Semiformula.Eval e f φ.val ↔ ∀ x, Semiformula.Eval (x :> e) f φ.piInv.val := by
  rw [val_piInv, Semiformula.eval_all];

lemma models_sigma (φ : ℬ.AlternatingPrenex 𝚷 s ξ (n + 1)) (e : Fin n → M) :
    Semiformula.Eval e f φ.sigma.val ↔ ∃ x, Semiformula.Eval (x :> e) f φ.val := by
  rw [val_sigma, Semiformula.eval_ex];

lemma models_pi (φ : ℬ.AlternatingPrenex 𝚺 s ξ (n + 1)) (e : Fin n → M) :
    Semiformula.Eval e f φ.pi.val ↔ ∀ x, Semiformula.Eval (x :> e) f φ.val := by
  rw [val_pi, Semiformula.eval_all];

variable [Nonempty M]

lemma models_altUp (φ : ℬ.AlternatingPrenex Γ s ξ n) (e : Fin n → M) :
    Semiformula.Eval e f φ.altUp.val ↔ Semiformula.Eval e f φ.val := by
  rcases Γ <;> simp [altUp, -val_piInv, -val_sigmaInv];

lemma models_ofΔ₀ (φ : ℬ.Semiformula ξ n) (e : Fin n → M) :
    Semiformula.Eval e f (ofΔ₀ φ Γ s).val ↔ Semiformula.Eval e f φ.val := by
  induction s generalizing Γ with
  | zero => rfl;
  | succ s ih =>
    rcases Γ with _ | _;
    · exact (models_altUp (ofΔ₀ φ 𝚷 s) e).trans ih;
    · exact (models_altUp (ofΔ₀ φ 𝚺 s) e).trans ih;

lemma models_verum (e : Fin n → M) :
    Semiformula.Eval e f (verum : ℬ.AlternatingPrenex Γ s ξ n).val ↔
      Semiformula.Eval e f (⊤ : Semiformula L ξ n) :=
  models_ofΔ₀ ⟨⊤, .verum n⟩ e

lemma models_falsum (e : Fin n → M) :
    Semiformula.Eval e f (falsum : ℬ.AlternatingPrenex Γ s ξ n).val ↔
      Semiformula.Eval e f (⊥ : Semiformula L ξ n) :=
  models_ofΔ₀ ⟨⊥, .falsum n⟩ e

lemma models_rel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) (e : Fin n → M) :
    Semiformula.Eval e f (rel r v : ℬ.AlternatingPrenex Γ s ξ n).val ↔
      Semiformula.Eval e f (Semiformula.rel r v) :=
  models_ofΔ₀ ⟨.rel r v, .rel r v⟩ e

lemma models_nrel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) (e : Fin n → M) :
    Semiformula.Eval e f (nrel r v : ℬ.AlternatingPrenex Γ s ξ n).val ↔
      Semiformula.Eval e f (Semiformula.nrel r v) :=
  models_ofΔ₀ ⟨.nrel r v, .nrel r v⟩ e

lemma models_succ (φ : ℬ.AlternatingPrenex Γ s ξ n) (e : Fin n → M) :
    Semiformula.Eval e f φ.succ.val ↔ Semiformula.Eval e f φ.val := by
  induction s generalizing Γ n with
  | zero => exact models_ofΔ₀ φ.matrix e;
  | succ s ih =>
    rcases Γ with _ | _;
    · simp only [succ, models_sigma, ih, models_sigmaInv φ];
    · simp only [succ, models_pi, ih, models_piInv φ];

end models

lemma provable_iff_sigmaInv {T : Theory L} {φ : Semisentence L n}
    {φ' : ℬ.AlternatingPrenex 𝚺 (s + 1) Empty n}
    (hφ' : T ⊢ ∀¹* (φ 🡘 φ'.val)) : T ⊢ ∀¹* (φ 🡘 ∃¹ φ'.sigmaInv.val) :=
  φ'.val_sigmaInv ▸ hφ'

lemma provable_iff_piInv {T : Theory L} {φ : Semisentence L n}
    {φ' : ℬ.AlternatingPrenex 𝚷 (s + 1) Empty n}
    (hφ' : T ⊢ ∀¹* (φ 🡘 φ'.val)) : T ⊢ ∀¹* (φ 🡘 ∀¹ φ'.piInv.val) :=
  φ'.val_piInv ▸ hφ'

@[simp, grind .]
lemma val_prenexHierarchy {φ : ℬ.AlternatingPrenex Γ s ξ n} :
    ℬ.PrenexHierarchy Γ s φ.val := by
  induction s generalizing Γ n with
  | zero => exact .zero Γ φ.matrix.bounded;
  | succ s ih =>
    rcases Γ with _ | _;
    · exact φ.val_sigmaInv ▸ .sigma ih;
    · exact φ.val_piInv ▸ .pi ih;

def toPrenex : {Γ : Polarity} → {s n : ℕ} → ℬ.AlternatingPrenex Γ s ξ n → ℬ.Prenex ξ Γ s n
  | Γ, 0,     _, φ => .zero Γ φ.matrix
  | 𝚺, _ + 1, _, φ => .block 0 φ.sigmaInv.toPrenex
  | 𝚷, _ + 1, _, φ => .block 0 φ.piInv.toPrenex

@[simp]
lemma val_toPrenex (φ : ℬ.AlternatingPrenex Γ s ξ n) : φ.toPrenex.val = φ.val := by
  induction s generalizing Γ n with
  | zero => rfl;
  | succ s ih =>
    rcases Γ with _ | _;
    · exact (congrArg _ (ih φ.sigmaInv)).trans φ.val_sigmaInv.symm;
    · exact (congrArg _ (ih φ.piInv)).trans φ.val_piInv.symm;

end AlternatingPrenex

namespace PrenexHierarchy

variable {φ : Semiformula L ξ n}

lemma exists_eval_iff_of_deltaZero (h : ℬ.Hierarchy 𝚺 0 φ) (Γ : Polarity) (s : ℕ) :
    ∃ ψ, ℬ.PrenexHierarchy Γ s ψ ∧
      ∀ (M : Type*) [Tarski.Structure L M] [Nonempty M] (e : Fin n → M) (f : ξ → M),
        Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ := by
  have hφ : ℬ.Closure φ := Hierarchy.zero_iff_bounded.mp h;
  exact ⟨_, (AlternatingPrenex.ofΔ₀ ⟨φ, hφ⟩ Γ s).val_prenexHierarchy,
    fun _ _ _ e _ ↦ (AlternatingPrenex.models_ofΔ₀ ⟨φ, hφ⟩ e).symm⟩;

lemma exists_eval_iff_of_le (h : ℬ.PrenexHierarchy Γ s φ) {s' : ℕ} (hs : s ≤ s') :
    ∃ ψ, ℬ.PrenexHierarchy Γ s' ψ ∧
      ∀ (M : Type*) [Tarski.Structure L M] [Nonempty M] (e : Fin n → M) (f : ξ → M),
        Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ := by
  induction h generalizing s' with
  | zero Γ h => exact exists_eval_iff_of_deltaZero (Hierarchy.zero_iff_bounded.mpr h) Γ s';
  | sigma _ ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs;
    obtain ⟨ψ, hψ, H⟩ := ih (Nat.le_add_left _ t);
    exact ⟨_, hψ.sigma, fun M _ _ e f ↦ by simp [H M]⟩;
  | pi _ ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs;
    obtain ⟨ψ, hψ, H⟩ := ih (Nat.le_add_left _ t);
    exact ⟨_, hψ.pi, fun M _ _ e f ↦ by simp [H M]⟩;
  | exs _ ih =>
    obtain ⟨ψ, hψ, H⟩ := ih hs;
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs;
    exact ⟨_, hψ.exs, fun M _ _ e f ↦ by simp [H M]⟩;
  | all _ ih =>
    obtain ⟨ψ, hψ, H⟩ := ih hs;
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs;
    exact ⟨_, hψ.all, fun M _ _ e f ↦ by simp [H M]⟩;

lemma exists_eval_iff_of_lt (h : ℬ.PrenexHierarchy Γ s φ) (Γ' : Polarity) {s' : ℕ}
    (hs : s < s') :
    ∃ ψ, ℬ.PrenexHierarchy Γ' s' ψ ∧
      ∀ (M : Type*) [Tarski.Structure L M] [Nonempty M] (e : Fin n → M) (f : ξ → M),
        Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ := by
  obtain rfl | rfl : Γ' = Γ ∨ Γ' = Γ.alt := by rcases Γ <;> rcases Γ' <;> simp;
  · exact h.exists_eval_iff_of_le hs.le;
  obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩;
  obtain ⟨ψ, hψ, H⟩ := h.exists_eval_iff_of_le (Nat.le_of_lt_succ hs);
  rcases Γ with _ | _;
  · exact ⟨_, (hψ.rew Rew.bShift).pi, fun M _ _ e f ↦ (H M e f).trans (by simp)⟩;
  · exact ⟨_, (hψ.rew Rew.bShift).sigma, fun M _ _ e f ↦ (H M e f).trans (by simp)⟩;

end PrenexHierarchy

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

section models

variable {M : Type*} [Nonempty M] [Tarski.Structure L M] {C C' : Semiformula L ℕ 2 → Prop}

lemma CollectionScheme.collection [M↓[L] ⊧* ℬ.CollectionScheme C] (R' R : ℬ) {P : M → M → Prop}
    (hP : ∃ e : ℕ → M, ∃ φ : Semiformula L ℕ 2, C φ ∧ ∀ x y, P x y ↔ φ.Eval ![x, y] e) (a : M)
    (h : ∀ x, R'.val.val ![x, a] → ∃ y, P x y) :
    ∃ b, ∀ x, R'.val.val ![x, a] → ∃ y, R.val.val ![y, b] ∧ P x y := by
  obtain ⟨e, φ, hφ, hP⟩ := hP;
  have h₁ : ∀ (e : ℕ → M) (a : M), (∀ x, R'.val.val ![x, a] → ∃ y, φ.Eval ![x, y] e) →
      ∃ b, ∀ x, R'.val.val ![x, a] → ∃ y, R.val.val ![y, b] ∧ φ.Eval ![x, y] e := by
    simpa [models_iff, Semiformula.eval_univCl, collectionAxiom] using
      Theory.models (T := ℬ.CollectionScheme C) M (mem_CollectionScheme_of_mem R' R hφ);
  simpa [hP] using h₁ e a (by simpa [hP] using h);

lemma CollectionScheme.models_of_exists_eval_iff [M↓[L] ⊧* ℬ.CollectionScheme C']
    (h : ∀ φ, C φ → ∃ ψ, C' ψ ∧
      ∀ (e : Fin 2 → M) (f : ℕ → M), Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ) :
    M↓[L] ⊧* ℬ.CollectionScheme C := by
  apply Semantics.modelsSet_iff.mpr;
  rintro _ ⟨R', R, φ, hφ, rfl⟩;
  obtain ⟨ψ, hψ, H⟩ := h φ hφ;
  simpa [models_iff, Semiformula.eval_univCl, collectionAxiom, H] using
    Theory.models (T := ℬ.CollectionScheme C') M (mem_CollectionScheme_of_mem R' R hψ);

lemma directedCollection_of_models [M↓[L] ⊧* ℬ.DirectedAxiom]
    [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚷 s)] (R : ℬ) :
    DirectedCollection R M (s + 1) where
  directed _ := by
    simpa [models_iff] using Theory.models (T := ℬ.DirectedAxiom) M ⟨R, rfl⟩;
  collection t ht R' φ a h := by
    classical
    have : Inhabited M := Classical.inhabited_of_nonempty inferInstance;
    obtain ⟨ψ, hψ, H⟩ := φ.val_prenexHierarchy.exists_eval_iff_of_le (Nat.le_of_lt_succ ht);
    let χ : Semiformula L M 2 := ψ ⇜ (![#1, #0] : Fin 2 → Semiterm L M 2);
    apply CollectionScheme.collection (C := ℬ.PrenexHierarchy 𝚷 s) R' R _ a h;
    use χ.enumerateFVar, Rew.rewriteMap χ.idxOfFVar ▹ χ;
    and_intros;
    · exact (hψ.rew _).rew _;
    · intro x y;
      have : χ.Eval ![x, y] id ↔ ψ.Eval ![y, x] id := by simp [χ, Semiformula.eval_substs];
      simpa [Semiformula.eval_rewriteMap, this] using H M ![y, x] id;

end models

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
