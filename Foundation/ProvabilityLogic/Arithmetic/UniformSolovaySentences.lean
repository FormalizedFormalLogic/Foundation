module

public import Foundation.ProvabilityLogic.Arithmetic.CodedKripkeModel
public import Foundation.ProvabilityLogic.Arithmetic.SolovaySentences

/-!
# Solovay sentences on the coded Kripke model

A Solovay function walking on the coded Kripke model, and the sentences saying where it ends.

## References

- [Sol76]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.Entailment

namespace FFL.FirstOrder.Arithmetic.Bootstrapping.UniformSolovaySentences

open Arithmetic CodedKripkeModel

variable (T : ArithmeticTheory) [T.Δ₁]

section model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- At time `n = ⟪q, y⟫`, the walker at `x` moves to `y` when `y` is a successor of `x` and `q`
is a proof of the negation of the formula coded by `c` at `y`. -/
def Moves (c n x : V) : Prop :=
  Proof T (π₁ n) (neg ℒₒᵣ (substNumeral c (π₂ n))) ∧ IsAccessible x (π₂ n)

open Classical in
noncomputable def next (c n x : V) : V := if Moves T c n x then π₂ n else x

noncomputable def movesDef : 𝚫ᴬ₁.Semisentence 3 := .mkDelta
  (.mkSigma “c n x. ∃ q <⁺ n, !pi₁Def q n ∧ ∃ y <⁺ n, !pi₂Def y n ∧
    !isAccessibleDef x y ∧ ∃ s, !ssnum s c y ∧ ∃ φ, !(negGraph ℒₒᵣ) φ s ∧ !(proof T).sigma q φ”)
  (.mkPi “c n x. ∃ q <⁺ n, !pi₁Def q n ∧ ∃ y <⁺ n, !pi₂Def y n ∧
    !isAccessibleDef x y ∧ ∀ s, !ssnum s c y → ∀ φ, !(negGraph ℒₒᵣ) φ s → !(proof T).pi q φ”)

instance moves_defined : 𝚫ᴬ₁-Relation₃[V] Moves T via movesDef T := .mk
  ⟨by intro v; simp [movesDef], by intro v; simp [movesDef, Moves, and_comm]⟩

noncomputable def nextGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y c n x. (!(movesDef T).sigma c n x ∧ !pi₂Def y n) ∨
    (¬!(movesDef T).pi c n x ∧ y = x)”

instance next_defined : 𝚺ᴬ₁-Function₃[V] next T via nextGraph T := .mk fun v ↦ by
  by_cases h : Moves T (v 1) (v 2) (v 3) <;> simp [nextGraph, next, h];

attribute [irreducible] movesDef nextGraph

namespace Walk

noncomputable def blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y c. y = 0”
  succ := .mkSigma “y z n c. !(nextGraph T) y c n z”

noncomputable def construction : PR.Construction V (blueprint T) where
  zero _ := 0
  succ v n z := next T (v 0) n z
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by
    simp only [blueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma];
    rw [Semiformula.eval_substs];
    exact Bounding.HierarchySymbol.Defined.iff (h := next_defined (V := V) T);

end Walk

noncomputable def walk (c n : V) : V := (Walk.construction T).result ![c] n

@[simp]
lemma walk_zero (c : V) : walk T c 0 = 0 := by simp [walk, Walk.construction]

@[simp]
lemma walk_succ (c n : V) : walk T c (n + 1) = next T c n (walk T c n) := by
  simp [walk, Walk.construction];

noncomputable def walkDef : 𝚺ᴬ₁.Semisentence 3 :=
  (Walk.blueprint T).resultDef |>.rew (Rew.subst ![#0, #2, #1])

instance walk_defined : 𝚺ᴬ₁-Function₂[V] walk T via walkDef T := .mk fun v ↦ by
  simp [(Walk.construction T).result_defined_iff, walkDef, walk, Matrix.constant_eq_singleton];

instance walk_definable : 𝚺ᴬ₁-Function₂[V] walk T := (walk_defined T).to_definable

def IsLimit (c x : V) : Prop := ∃ n, ∀ m, n ≤ m → walk T c m = x

end model

noncomputable def isLimitDef : ArithmeticSemisentence 2 :=
  “c x. ∃ n, ∀ m, n ≤ m → !(walkDef T) x c m”

noncomputable def _root_.FFL.FirstOrder.Theory.uniformSolovay : ArithmeticSemisentence 1 :=
  parameterizedFixedpoint (isLimitDef T)

section model

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

section walk

variable {c n m x y z : V}

lemma walk_eq_or_isAccessible_of_le (h : n ≤ m) :
    walk T c m = walk T c n ∨ IsAccessible (walk T c n) (walk T c m) := by
  revert h;
  apply ISigma1.succ_induction 𝚺 (P := fun m ↦ n ≤ m →
    walk T c m = walk T c n ∨ IsAccessible (walk T c n) (walk T c m)) (by definability) _ _ m;
  · intro h;
    simp [nonpos_iff_eq_zero.mp h];
  · intro m IH h;
    rcases eq_or_lt_of_le h with rfl | hlt;
    · simp;
    · by_cases hm : Moves T c m (walk T c m);
      · have e : walk T c (m + 1) = π₂ m := by simp [next, hm];
        right;
        rw [e];
        rcases IH (lt_succ_iff_le.mp hlt) with h₁ | h₁;
        · rw [← h₁];
          exact hm.2;
        · exact h₁.trans hm.2;
      · simpa [next, hm] using IH (lt_succ_iff_le.mp hlt);

lemma IsLimit.unique (hx : IsLimit T c x) (hy : IsLimit T c y) : x = y := by
  obtain ⟨n, hn⟩ := hx;
  obtain ⟨k, hk⟩ := hy;
  rw [← hn (max n k) (le_max_left _ _), ← hk (max n k) (le_max_right _ _)];

lemma provable_of_walk_ne_zero (h : walk T c n ≠ 0) :
    Provable T (neg ℒₒᵣ (substNumeral c (walk T c n))) := by
  revert h;
  apply ISigma1.succ_induction 𝚺 (P := fun n ↦ walk T c n ≠ 0 →
    Provable T (neg ℒₒᵣ (substNumeral c (walk T c n)))) (by definability) _ _ n;
  · simp;
  · intro m IH h;
    by_cases hm : Moves T c m (walk T c m);
    · have e : walk T c (m + 1) = π₂ m := by simp [next, hm];
      rw [e];
      use π₁ m;
      exact hm.1;
    · replace h : walk T c m ≠ 0 := by simpa [next, hm] using h;
      simpa [next, hm] using IH h;

lemma IsLimit.provable (hx : IsLimit T c x) (h : x ≠ 0) :
    Provable T (neg ℒₒᵣ (substNumeral c x)) := by
  obtain ⟨n, hn⟩ := hx;
  rw [← hn n le_rfl] at h ⊢;
  exact provable_of_walk_ne_zero T h;

lemma IsLimit.not_provable (hx : IsLimit T c x) (hy : IsAccessible x y) :
    ¬Provable T (neg ℒₒᵣ (substNumeral c y)) := by
  intro h;
  obtain ⟨N, hN⟩ := hx;
  obtain ⟨q, hNq, hq⟩ := Provable.exists_proof_ge h N;
  have hM : Moves T c ⟪q, y⟫ x := by simpa [Moves] using ⟨hq, hy⟩;
  have h₁ : walk T c (⟪q, y⟫ + 1) = y := by simp [next, hN _ (hNq.trans (le_pair_left _ _)), hM];
  rw [hN _ ((hNq.trans (le_pair_left _ _)).trans le_self_add)] at h₁;
  subst h₁;
  exact hy.irrefl;

lemma exists_isLimit (c : V) : ∃ x, IsLimit T c x := by
  by_cases h : ∀ m, walk T c m = 0;
  · use 0, 0;
    simp [h];
  push Not at h;
  obtain ⟨m, hm⟩ := h;
  obtain ⟨y, ⟨hy, k, hk⟩, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1
    (P := fun y ↦ y ≠ 0 ∧ ∃ m, walk T c m = y) (by definability) (x := walk T c m) ⟨hm, m, rfl⟩;
  use y, k;
  intro j hj;
  rcases walk_eq_or_isAccessible_of_le T (c := c) hj with h | h;
  · rw [h, hk];
  · exfalso;
    rw [hk] at h;
    exact hmin _ (h.lt hy) ⟨h.ne_zero, j, rfl⟩;

lemma isLimit_or_exists_isAccessible_isLimit (h : walk T c n = x) :
    IsLimit T c x ∨ ∃ y, IsAccessible x y ∧ IsLimit T c y := by
  obtain ⟨z, N, hN⟩ := exists_isLimit T c;
  have hM := hN (max n N) (le_max_right _ _);
  rcases walk_eq_or_isAccessible_of_le T (c := c) (le_max_left n N) with e | e;
  · left;
    use N;
    intro j hj;
    rw [hN j hj, ← hM, e, h];
  · right;
    rw [hM, h] at e;
    exact ⟨z, e, N, hN⟩;

end walk

@[simp]
lemma val_uniformSolovay {x : V} :
    V ⊧/![x] T.uniformSolovay ↔ IsLimit T (⌜T.uniformSolovay⌝ : V) x := by
  have := consequence_iff.mp
    (Theory.Proof.sound (parameterized_diagonal₁ (T := 𝗜𝚺₁) (isLimitDef T))) V inferInstance;
  simp only [models_iff, Semiformula.eval_all, LogicalConnective.HomClass.map_iff,
    LogicalConnective.Prop.iff_eq] at this;
  have h := this x;
  rw [Semiformula.eval_substs] at h;
  simpa [Theory.uniformSolovay, isLimitDef, IsLimit, eq_comm, Matrix.comp_vecCons',
    Matrix.constant_eq_singleton, Function.comp_def] using h;

lemma quote_neg_uniformSolovay (y : ℕ) :
    (⌜∼(T.uniformSolovay/[↑y] : ArithmeticSentence)⌝ : V) =
      neg ℒₒᵣ (substNumeral ⌜T.uniformSolovay⌝ (y : V)) := by
  have : substNumeral (⌜T.uniformSolovay⌝ : V) y =
      ⌜(T.uniformSolovay/[↑y] : ArithmeticSentence)⌝ := by
    simpa [substNumeral, substNumerals, Matrix.fun_eq_vec_one]
      using substNumerals_app_quote (V := V) T.uniformSolovay ![y];
  rw [this];
  simp [Sentence.quote_def, Semiformula.quote_def];

end model

noncomputable def atomDef : ArithmeticSemisentence 1 :=
  “a. ∃ x, !isTrueDef x a ∧ !(T.uniformSolovay) x”

noncomputable def succDef : ArithmeticSemisentence 1 :=
  “x. ∃ y, !isAccessibleDef x y ∧ !(T.uniformSolovay) y”

section

variable {x y a : ℕ}

lemma provable_uniformSolovay_imp_atomDef [𝗜𝚺₁ ⪯ T] (h : IsTrue x a) :
    T ⊢ T.uniformSolovay/[↑x] 🡒 (atomDef T)/[↑a] := by
  apply WeakerThan.pbl (𝓢 := 𝗜𝚺₁);
  apply complete;
  intro (V : Type) _ _;
  suffices IsLimit T (⌜T.uniformSolovay⌝ : V) x → V ⊧/![a] (atomDef T) by
    simpa [models_iff, Semiformula.eval_substs, numeral_eq_natCast];
  intro hx;
  suffices ∃ z, IsTrue z (a : V) ∧ IsLimit T (⌜T.uniformSolovay⌝ : V) z by simpa [atomDef];
  exact ⟨x, isTrue_absolute.mp h, hx⟩;

lemma provable_uniformSolovay_imp_not_atomDef [𝗜𝚺₁ ⪯ T] (h : ¬IsTrue x a) :
    T ⊢ T.uniformSolovay/[↑x] 🡒 ∼(atomDef T)/[↑a] := by
  apply WeakerThan.pbl (𝓢 := 𝗜𝚺₁);
  apply complete;
  intro (V : Type) _ _;
  suffices IsLimit T (⌜T.uniformSolovay⌝ : V) x → ¬V ⊧/![a] (atomDef T) by
    simpa [models_iff, Semiformula.eval_substs, numeral_eq_natCast];
  intro hx;
  suffices ∀ z, IsTrue z (a : V) → ¬IsLimit T (⌜T.uniformSolovay⌝ : V) z by simpa [atomDef];
  intro z hz hl;
  exact h <| isTrue_absolute.mpr <| IsLimit.unique T hl hx ▸ hz;

lemma provable_uniformSolovay_imp_consistent [𝗜𝚺₁ ⪯ T] (h : IsAccessible x y) :
    T ⊢ T.uniformSolovay/[↑x] 🡒 ∼T.standardProvability (∼T.uniformSolovay/[↑y]) := by
  apply WeakerThan.pbl (𝓢 := 𝗜𝚺₁);
  apply complete;
  intro (V : Type) _ _;
  suffices IsLimit T (⌜T.uniformSolovay⌝ : V) x →
      ¬Provable T (⌜∼(T.uniformSolovay/[↑y] : ArithmeticSentence)⌝ : V) by
    simpa [models_iff, standardProvability_def, numeral_eq_natCast];
  intro hx;
  rw [quote_neg_uniformSolovay];
  exact IsLimit.not_provable T hx (isAccessible_absolute.mp h);

lemma provable_walk_imp_uniformSolovay_or_succDef :
    𝗜𝚺₁ ⊢ (“∃ n, !(walkDef T) ↑x ↑(⌜T.uniformSolovay⌝ : ℕ) n” : ArithmeticSentence) 🡒
      T.uniformSolovay/[↑x] ⋎ (succDef T)/[↑x] := by
  apply complete;
  intro (V : Type) _ _;
  suffices (∃ n, walk T (⌜T.uniformSolovay⌝ : V) n = x) →
      IsLimit T (⌜T.uniformSolovay⌝ : V) x ∨ V ⊧/![x] (succDef T) by
    simpa [models_iff, Semiformula.eval_substs, numeral_eq_natCast, eq_comm];
  rintro ⟨n, hn⟩;
  simpa [succDef] using isLimit_or_exists_isAccessible_isLimit T hn;

lemma provable_uniformSolovay_imp_box_succDef [𝗜𝚺₁ ⪯ T] (h : x ≠ 0) :
    T ⊢ T.uniformSolovay/[↑x] 🡒 T.standardProvability ((succDef T)/[↑x]) := by
  apply WeakerThan.pbl (𝓢 := 𝗜𝚺₁);
  apply complete;
  intro (V : Type) _ _;
  suffices IsLimit T (⌜T.uniformSolovay⌝ : V) x →
      Provable T (⌜((succDef T)/[↑x] : ArithmeticSentence)⌝ : V) by
    simpa [models_iff, standardProvability_def, numeral_eq_natCast];
  intro hx;
  have h₁ : T.internalize V ⊢
      ⌜(“∃ n, !(walkDef T) ↑x ↑(⌜T.uniformSolovay⌝ : ℕ) n” : ArithmeticSentence) 🡒
        T.uniformSolovay/[↑x] ⋎ (succDef T)/[↑x]⌝ :=
    internal_provable_of_outer_provable <| WeakerThan.pbl <|
      provable_walk_imp_uniformSolovay_or_succDef T;
  have h₂ : T.internalize V ⊢
      ⌜(“∃ n, !(walkDef T) ↑x ↑(⌜T.uniformSolovay⌝ : ℕ) n” : ArithmeticSentence)⌝ := by
    apply Arithmetic.sigma_one_provable_of_models T (by simp);
    obtain ⟨n, hn⟩ := hx;
    suffices ∃ m, walk T (⌜T.uniformSolovay⌝ : V) m = x by
      simpa [models_iff, numeral_eq_natCast, eq_comm];
    exact ⟨n, hn n (by simp)⟩;
  have h₃ : T.internalize V ⊢ ∼⌜(T.uniformSolovay/[↑x] : ArithmeticSentence)⌝ := by
    have := IsLimit.provable T hx (by simpa using h);
    rw [← quote_neg_uniformSolovay] at this;
    simpa [typed_quote_rew_subst] using! tprovable_tquote_iff_provable_quote_sentence.mpr this;
  exact tprovable_tquote_iff_provable_quote_sentence.mp
    (of_A_of_N ((by simpa [typed_quote_rew_subst] using! h₁) ⨀ h₂) h₃);

lemma provable_succDef_imp [𝗜𝚺₁ ⪯ T] (h : x ≠ 0) {φ : ArithmeticSentence}
    (H : ∀ y, IsAccessible x y → T ⊢ T.uniformSolovay/[↑y] 🡒 φ) : T ⊢ (succDef T)/[↑x] 🡒 φ := by
  classical
  let F := (Finset.range x).filter (IsAccessible x ·);
  have h₁ : 𝗜𝚺₁ ⊢ (succDef T)/[↑x] 🡒 ⩖ y ∈ F, T.uniformSolovay/[↑y] := by
    apply complete;
    intro (V : Type) _ _;
    suffices V ⊧/![x] (succDef T) → ∃ y ∈ F, IsLimit T (⌜T.uniformSolovay⌝ : V) y by
      simpa [models_iff, Semiformula.eval_substs, numeral_eq_natCast];
    suffices (∃ z, IsAccessible (x : V) z ∧ IsLimit T (⌜T.uniformSolovay⌝ : V) z) →
        ∃ y ∈ F, IsLimit T (⌜T.uniformSolovay⌝ : V) y by
      simpa [succDef];
    rintro ⟨z, hz, hl⟩;
    obtain ⟨k, rfl⟩ := eq_nat_of_lt_nat (hz.lt (by simpa using h));
    have : IsAccessible x k := isAccessible_absolute.mpr hz;
    use k;
    simp [F, this, this.lt h, hl];
  apply C_trans (WeakerThan.pbl h₁);
  apply left_Fdisj'_intro;
  intro y hy;
  exact H y (Finset.mem_filter.mp hy).2;

lemma isLimit_root [𝗜𝚺₁ ⪯ T] [T.SoundOnHierarchy 𝚺 1] : IsLimit T (⌜T.uniformSolovay⌝ : ℕ) 0 := by
  obtain ⟨x, hx⟩ := exists_isLimit T (⌜T.uniformSolovay⌝ : ℕ);
  rcases eq_or_ne x 0 with rfl | h;
  · exact hx;
  have h₁ : T ⊢ ∼T.uniformSolovay/[↑x] := by
    apply provable_iff_provable.mp;
    simpa [quote_neg_uniformSolovay] using IsLimit.provable T hx h;
  have h₂ : T ⊢ (“∃ n, !(walkDef T) ↑x ↑(⌜T.uniformSolovay⌝ : ℕ) n” : ArithmeticSentence) := by
    apply sigma_one_completeness (by simp);
    obtain ⟨n, hn⟩ := hx;
    suffices ∃ m, walk T (⌜T.uniformSolovay⌝ : ℕ) m = x by
      simpa [models_iff, eq_comm];
    exact ⟨n, hn n (by left; rfl)⟩;
  have h₃ : 𝗜𝚺₁ ⊢ (succDef T)/[↑x] 🡒 (“∃ y, !isAccessibleDef ↑x y ∧
      ∃ s, !ssnum s ↑(⌜T.uniformSolovay⌝ : ℕ) y ∧ ∃ φ, !(negGraph ℒₒᵣ) φ s ∧ !(provable T) φ” :
        ArithmeticSentence) := by
    apply complete;
    intro (V : Type) _ _;
    suffices V ⊧/![x] (succDef T) → ∃ y, IsAccessible (x : V) y ∧
        Provable T (neg ℒₒᵣ (substNumeral (⌜T.uniformSolovay⌝ : V) y)) by
      simpa [models_iff, Semiformula.eval_substs, numeral_eq_natCast];
    suffices (∃ y, IsAccessible (x : V) y ∧ IsLimit T (⌜T.uniformSolovay⌝ : V) y) →
        ∃ y, IsAccessible (x : V) y ∧
        Provable T (neg ℒₒᵣ (substNumeral (⌜T.uniformSolovay⌝ : V) y)) by
      simpa [succDef];
    rintro ⟨y, hy, hl⟩;
    exact ⟨y, hy, IsLimit.provable T hl hy.ne_zero⟩;
  have h₄ := WeakerThan.pbl h₃ ⨀
    of_A_of_N (WeakerThan.pbl (provable_walk_imp_uniformSolovay_or_succDef T) ⨀ h₂) h₁;
  obtain ⟨y, hy, hp⟩ :
      ∃ y, IsAccessible x y ∧ Provable T (neg ℒₒᵣ (substNumeral (⌜T.uniformSolovay⌝ : ℕ) y)) := by
    simpa [models_iff] using T.soundOnHierarchy 𝚺 1 h₄ (by simp);
  exact absurd hp (IsLimit.not_provable T hx hy);

lemma unprovable_neg_uniformSolovay [𝗜𝚺₁ ⪯ T] [T.SoundOnHierarchy 𝚺 1] (h : IsWorld x) :
    T ⊬ ∼T.uniformSolovay/[↑x] := by
  intro hx;
  have := provable_iff_provable.mpr hx;
  rw [quote_neg_uniformSolovay] at this;
  exact IsLimit.not_provable T (isLimit_root T) (isAccessible_zero_iff.mpr h) (by simpa using this);

end

end FFL.FirstOrder.Arithmetic.Bootstrapping.UniformSolovaySentences

end
