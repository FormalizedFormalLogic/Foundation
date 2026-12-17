module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Typed
public import Foundation.FirstOrder.LK.Basic

/-!
# Arithmetic coding of LK derivations

This module connects the arithmetic representation of sequents and derivations with the
one-sided LK calculus in `Foundation.FirstOrder.LK.Basic`. The representation and its
correctness proofs are specific to Foundation's Gödel coding.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped FFL.FirstOrder.Arithmetic.IsMultiset

namespace FFL.FirstOrder

open Arithmetic Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.DecidableEq] [L.Encodable] [L.LORDefinable]

variable {T : Theory L} [T.Δ₁]

variable {α : Type*} [DecidableEq α] {s : Finset α} {f : α → V} {p : V} in
private lemma mem_sum_exp_iff (hf : Function.Injective f) :
    p ∈ ∑ a ∈ s, Exp.exp (f a) ↔ ∃ a ∈ s, p = f a := by
  induction s using Finset.induction generalizing p with
  | empty => simp [← emptyset_def]
  | @insert a s ha ih =>
    have hnot : f a ∉ ∑ b ∈ s, Exp.exp (f b) := by
      intro h
      obtain ⟨b, hb, hfab⟩ := ih.mp h
      exact ha (hf hfab ▸ hb)
    have hsum : Exp.exp (f a) + ∑ b ∈ s, Exp.exp (f b) = insert (f a) (∑ b ∈ s, Exp.exp (f b)) := by
      simp [insert_eq, bitInsert, hnot, add_comm]
    rw [Finset.sum_insert ha, hsum, mem_bitInsert_iff, ih]
    simp

/-! ### Coding of $\mathbf{LK}$ sequents (multisets of formulas) -/

namespace LK.Sequent

variable (V)

noncomputable def quote (Γ : LK.Sequent L) : V :=
  ∑ φ ∈ Γ.toFinset, Exp.exp ⟪(⌜φ⌝ : V), (Γ.count φ : V)⟫

noncomputable instance : GödelQuote (LK.Sequent L) V := ⟨quote V⟩

lemma quote_def (Γ : LK.Sequent L) :
    (⌜Γ⌝ : V) = ∑ φ ∈ Γ.toFinset, Exp.exp ⟪(⌜φ⌝ : V), (Γ.count φ : V)⟫ := rfl

variable {V}

variable {Γ Δ : LK.Sequent L} {φ : Proposition L} {p x c : V}

lemma mem_quote_iff :
    p ∈ (⌜Γ⌝ : V) ↔ ∃ φ ∈ Γ, p = ⟪(⌜φ⌝ : V), (Γ.count φ : V)⟫ := by
  have hinj : Function.Injective fun φ : Proposition L ↦ ⟪(⌜φ⌝ : V), (Γ.count φ : V)⟫ :=
    fun φ ψ h ↦ Semiformula.quote_inj_iff.mp (pair_ext_iff.mp h).1
  simpa [quote_def] using mem_sum_exp_iff (s := Γ.toFinset) hinj (p := p)

lemma pair_mem_quote_iff :
    ⟪x, c⟫ ∈ (⌜Γ⌝ : V) ↔ ∃ φ ∈ Γ, x = ⌜φ⌝ ∧ c = (Γ.count φ : V) := by
  simp only [mem_quote_iff, pair_ext_iff]

lemma mem_domain_quote_iff :
    x ∈ domain (⌜Γ⌝ : V) ↔ ∃ φ ∈ Γ, x = ⌜φ⌝ := by
  simp only [mem_domain_iff, pair_mem_quote_iff]
  exact ⟨fun ⟨_, φ, hφ, hx, _⟩ ↦ ⟨φ, hφ, hx⟩, fun ⟨φ, hφ, hx⟩ ↦ ⟨_, φ, hφ, hx, rfl⟩⟩

@[simp] lemma quote_mem_domain_quote_iff :
    (⌜φ⌝ : V) ∈ domain (⌜Γ⌝ : V) ↔ φ ∈ Γ := by
  simp [mem_domain_quote_iff]

@[simp] lemma quote_isMultiset (Γ : LK.Sequent L) : IsMultiset (⌜Γ⌝ : V) := by
  constructor
  · intro x hx
    obtain ⟨φ, hφ, rfl⟩ := mem_domain_quote_iff.mp hx
    apply ExistsUnique.intro (Γ.count φ : V) (pair_mem_quote_iff.mpr ⟨φ, hφ, rfl, rfl⟩)
    intro c hc
    obtain ⟨ψ, _, hψ, rfl⟩ := pair_mem_quote_iff.mp hc
    rcases Semiformula.quote_inj_iff.mp hψ with rfl
    rfl
  · intro hz
    obtain ⟨x, hx⟩ := mem_range_iff.mp hz
    obtain ⟨φ, hφ, _, hzero⟩ := pair_mem_quote_iff.mp hx
    have hpos : 0 < Γ.count φ := Multiset.count_pos.mpr hφ
    have h0 : Γ.count φ = 0 := by simpa using hzero.symm
    omega

@[simp] lemma count_quote (Γ : LK.Sequent L) (φ : Proposition L) :
    IsMultiset.count (⌜Γ⌝ : V) ⌜φ⌝ = (Γ.count φ : V) := by
  by_cases hφ : φ ∈ Γ
  · exact (quote_isMultiset Γ).1.zget_eq_of_mem (pair_mem_quote_iff.mpr ⟨φ, hφ, rfl, rfl⟩)
  · have hndom : (⌜φ⌝ : V) ∉ domain (⌜Γ⌝ : V) := by simp [hφ]
    simp [IsMultiset.count, IsMapping.zget_prop_not (Or.inr hndom), Multiset.count_eq_zero.mpr hφ]

lemma count_quote_of_not_mem (hx : ∀ φ ∈ Γ, x ≠ ⌜φ⌝) :
    IsMultiset.count (⌜Γ⌝ : V) x = 0 := by
  have hndom : x ∉ domain (⌜Γ⌝ : V) := by
    intro h; obtain ⟨φ, hφ, rfl⟩ := mem_domain_quote_iff.mp h; exact hx φ hφ rfl
  exact IsMapping.zget_prop_not (Or.inr hndom)

@[simp] lemma quote_zero : (⌜(0 : LK.Sequent L)⌝ : V) = ∅ := by
  simp [quote_def, emptyset_def]

@[simp] lemma quote_singleton (φ : Proposition L) :
    (⌜(⦃φ⦄ : LK.Sequent L)⌝ : V) = ⦃(⌜φ⌝ : V)⦄ₘ := by
  apply IsMultiset.ext (quote_isMultiset _) (IsMultiset.singleton_isMultiset _)
  intro x
  by_cases hx : x = ⌜φ⌝
  · subst hx; simp [Multiset.atom_eq_singleton]
  · rw [count_quote_of_not_mem (fun ψ hψ ↦ by
        rcases Multiset.mem_singleton.mp hψ with rfl; exact hx),
      IsMultiset.count_singleton]
    simp [hx]

@[simp] lemma quote_add (Γ Δ : LK.Sequent L) : (⌜Γ + Δ⌝ : V) = ⌜Γ⌝ +ₘ ⌜Δ⌝ := by
  apply IsMultiset.ext (quote_isMultiset _)
    (IsMultiset.union_isMultiset (quote_isMultiset Γ) (quote_isMultiset Δ))
  intro x
  by_cases hx : ∃ φ ∈ Γ + Δ, x = ⌜φ⌝
  · obtain ⟨φ, _, rfl⟩ := hx
    simp [Multiset.count_add]
  · push Not at hx
    rw [count_quote_of_not_mem hx, IsMultiset.count_union,
      count_quote_of_not_mem (fun φ hφ ↦ hx φ (Multiset.mem_add.mpr (Or.inl hφ))),
      count_quote_of_not_mem (fun φ hφ ↦ hx φ (Multiset.mem_add.mpr (Or.inr hφ))),
      add_zero]

lemma quote_inj (h : (⌜Γ⌝ : V) = ⌜Δ⌝) : Γ = Δ := by
  ext φ
  have hc : (Γ.count φ : V) = (Δ.count φ : V) := by
    rw [← count_quote (V := V) Γ φ, h, count_quote (V := V) Δ φ]
  exact Nat.cast_inj.mp hc

@[simp] lemma quote_isFormulaMultiset (Γ : LK.Sequent L) : IsFormulaMultiset L (⌜Γ⌝ : V) := by
  constructor
  · exact quote_isMultiset Γ
  intro x hx
  obtain ⟨φ, _, rfl⟩ := mem_domain_quote_iff.mp hx
  simp

private lemma injMap_quote (f : Proposition L → Proposition L) (g : V → V)
    [𝚺ᴬ₁-Function₁ g] (hf : Function.Injective f) (hg : ∀ φ, g ⌜φ⌝ = ⌜f φ⌝)
    (Γ : LK.Sequent L) :
    IsMultiset.injMap g (⌜Γ⌝ : V) = ⌜Γ.map f⌝ := by
  apply mem_ext
  intro q
  simp only [IsMultiset.mem_injMap_iff, mem_quote_iff]
  constructor
  · rintro ⟨p, ⟨φ, hφ, rfl⟩, rfl⟩
    exact ⟨f φ, Multiset.mem_map_of_mem _ hφ, by
      simp [Multiset.count_map_eq_count' _ Γ hf, hg]⟩
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp hψ
    exact ⟨⟪(⌜φ⌝ : V), (Γ.count φ : V)⟫, ⟨φ, hφ, rfl⟩, by
      simp [Multiset.count_map_eq_count' _ Γ hf, hg]⟩

@[simp] lemma multisetShift_quote (Γ : LK.Sequent L) :
    multisetShift L (⌜Γ⌝ : V) = ⌜Γ⁺⌝ :=
  injMap_quote Rewriting.shift (shift L)
    (LawfulSyntacticRewriting.shift_injective (S := Semiproposition L) (n := 0))
    (fun φ ↦ (Semiformula.quote_shift φ).symm) Γ

@[simp] lemma multisetNeg_quote (Γ : LK.Sequent L) :
    multisetNeg L (⌜Γ⌝ : V) = ⌜∼Γ⌝ :=
  injMap_quote (∼·) (neg L) (fun _ _ ↦ (FirstOrder.Semiformula.neg_inj _ _).mp)
    (fun φ ↦ by simp [Semiformula.quote_def]) Γ

lemma coe_quote_eq (Γ : LK.Sequent L) : (↑(⌜Γ⌝ : ℕ) : V) = ⌜Γ⌝ := by
  induction Γ using Multiset.induction with
  | empty => simp [quote_zero]
  | cons φ Γ ih =>
    rw [← Multiset.add_atom_eq_cons, quote_add, quote_add, IsMultiset.union_absolute, ih,
      quote_singleton, quote_singleton, IsMultiset.singleton_absolute,
      Semiformula.coe_quote_eq_quote]

noncomputable instance : GödelQuote (LK.Sequent L) (Bootstrapping.Sequent V L) :=
  ⟨fun Γ ↦ ⟨⌜Γ⌝, quote_isFormulaMultiset Γ⟩⟩

@[simp] lemma typed_quote_val (Γ : LK.Sequent L) :
    (⌜Γ⌝ : Bootstrapping.Sequent V L).val = ⌜Γ⌝ := rfl

@[simp] lemma typed_quote_zero : (⌜(0 : LK.Sequent L)⌝ : Bootstrapping.Sequent V L) = 0 :=
  Bootstrapping.Sequent.ext' quote_zero

@[simp] lemma typed_quote_singleton (φ : Proposition L) :
    (⌜(⦃φ⦄ : LK.Sequent L)⌝ : Bootstrapping.Sequent V L) = {⌜φ⌝} :=
  Bootstrapping.Sequent.ext' (by simp [Semiformula.quote_def])

@[simp] lemma typed_quote_add (Γ Δ : LK.Sequent L) :
    (⌜Γ + Δ⌝ : Bootstrapping.Sequent V L) = ⌜Γ⌝ + ⌜Δ⌝ :=
  Bootstrapping.Sequent.ext' (quote_add Γ Δ)

@[simp] lemma typed_quote_shift (Γ : LK.Sequent L) :
    (⌜Γ⁺⌝ : Bootstrapping.Sequent V L) = (⌜Γ⌝ : Bootstrapping.Sequent V L).shift :=
  Bootstrapping.Sequent.ext' (multisetShift_quote Γ).symm

@[simp] lemma typed_quote_neg (Γ : LK.Sequent L) :
    (⌜∼Γ⌝ : Bootstrapping.Sequent V L) = (⌜Γ⌝ : Bootstrapping.Sequent V L).neg :=
  Bootstrapping.Sequent.ext' (multisetNeg_quote Γ).symm

lemma typed_quote_inj
    (h : (⌜Γ⌝ : Bootstrapping.Sequent V L) = ⌜Δ⌝) : Γ = Δ :=
  quote_inj (congrArg Bootstrapping.Sequent.val h)

end LK.Sequent

/-! ### Coding of axiom multisets (`Multiset (Sentence L)`) -/

section sentenceMultiset

variable (V)

noncomputable instance : GödelQuote (Multiset (Sentence L)) V :=
  ⟨fun A ↦ (⌜LK.Sequent.embed A⌝ : V)⟩

lemma quote_sentenceMultiset_def (A : Multiset (Sentence L)) :
    (⌜A⌝ : V) = ⌜LK.Sequent.embed A⌝ := rfl

variable {V}

@[simp] lemma quote_sentenceMultiset_zero : (⌜(0 : Multiset (Sentence L))⌝ : V) = ∅ := by
  simp [quote_sentenceMultiset_def]

@[simp] lemma quote_sentenceMultiset_singleton (σ : Sentence L) :
    (⌜(⦃σ⦄ : Multiset (Sentence L))⌝ : V) = ⦃(⌜σ⌝ : V)⦄ₘ := by
  simp [quote_sentenceMultiset_def, Sentence.quote_def]

@[simp] lemma quote_sentenceMultiset_add (A B : Multiset (Sentence L)) :
    (⌜A + B⌝ : V) = ⌜A⌝ +ₘ ⌜B⌝ := by
  simp [quote_sentenceMultiset_def]

lemma coe_quote_sentenceMultiset_eq (A : Multiset (Sentence L)) :
    (↑(⌜A⌝ : ℕ) : V) = ⌜A⌝ :=
  LK.Sequent.coe_quote_eq (LK.Sequent.embed A)

variable {A : Multiset (Sentence L)} {s a : ℕ}

lemma quote_sentenceMultiset_isAxiomMultiset (hA : ∀ σ ∈ A, σ ∈ T) :
    IsAxiomMultiset T (⌜A⌝ : V) := by
  constructor
  · constructor
    · exact LK.Sequent.quote_isMultiset _
    intro x hx
    obtain ⟨φ, hφ, rfl⟩ := LK.Sequent.mem_domain_quote_iff.mp hx
    obtain ⟨σ, _, rfl⟩ := Multiset.mem_map.mp hφ
    exact Sentence.quote_isSentence σ
  · intro x hx
    obtain ⟨φ, hφ, rfl⟩ := LK.Sequent.mem_domain_quote_iff.mp hx
    obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.mp hφ
    exact Δ₁Class.mem_iff.mpr (hA σ hσ)

variable {P : ℕ → Prop} in
private lemma multiset_induction (h₀ : P ∅)
    (step : ∀ x s, IsMultiset s → P s → P (s +ₘ ⦃x⦄ₘ)) (s : ℕ) (hs : IsMultiset s) : P s := by
  induction s using Nat.strongRec with
  | ind s ih =>
    rcases eq_empty_or_nonempty (domain s) with h | ⟨x, hx⟩
    · simpa [domain_eq_empty_iff_eq_empty.mp h] using h₀
    · have he := IsMultiset.eraseOne_isMultiset (x := x) hs
      simpa [IsMultiset.eraseOne_union_singleton hs hx] using
        step x _ he (ih _ (IsMultiset.eraseOne_lt hs hx) he)

lemma isFormulaMultiset_sound (hs : IsFormulaMultiset L s) :
    ∃ Γ : LK.Sequent L, ⌜Γ⌝ = s := by
  have hm := hs.1
  revert hs
  apply multiset_induction (s := s) (hs := hm)
  · intro _; exact ⟨0, by simp⟩
  · intro x s h ih hs
    obtain ⟨Γ, hΓ⟩ := ih (hs.of_union_left h)
    obtain ⟨φ, rfl⟩ := hs.of_union_singleton_right.sound
    exact ⟨Γ + ⦃φ⦄, by simp [hΓ]⟩

lemma isAxiomMultiset_sound (ha : IsAxiomMultiset T a) :
    ∃ A : Multiset (Sentence L), (∀ σ ∈ A, σ ∈ T) ∧ ⌜A⌝ = a := by
  have hm := ha.isMultiset
  revert ha
  apply multiset_induction (s := a) (hs := hm)
  · intro _; exact ⟨0, by simp, by simp⟩
  · intro x a h ih ha
    have hsub : ∀ y ∈ domain a, y ∈ domain (a +ₘ ⦃x⦄ₘ) := fun _ hy ↦ by simp [hy]
    obtain ⟨A, hA, hq⟩ := ih ⟨⟨h, fun y hy ↦ ha.1.2 y (hsub y hy)⟩,
      fun y hy ↦ ha.mem (hsub y hy)⟩
    obtain ⟨σ, rfl⟩ := (ha.1.2 x (by simp)).sound
    have hσ : σ ∈ T := Δ₁Class.mem_iff.mp (ha.mem (by simp))
    exact ⟨A + ⦃σ⦄, Multiset.forall_mem_add.mpr ⟨hA, by simp [hσ]⟩, by simp [hq]⟩

end sentenceMultiset

/-! ### Coding of $\mathbf{LK}$ derivations -/

variable {Γ Δ : LK.Sequent L} {k : ℕ}

namespace LK.Derivation

variable (V)

noncomputable def typedQuote {Γ : LK.Sequent L} :
    ⊢ᴸᴷ¹ Γ → TDerivation (⌜Γ⌝ : Bootstrapping.Sequent V L)
  | identity r v =>
      (TDerivation.identity r (fun i ↦ ⌜v i⌝)).cast (by simp [Semiformula.typed_quote_rel,
        Semiformula.typed_quote_nrel])
  | cut (Γ := Γ) (Δ := Δ) (φ := φ) d₁ d₂ =>
      (TDerivation.cut (Γ := ⌜Γ⌝) (Δ := ⌜Δ⌝) (φ := ⌜φ⌝) (d₁.typedQuote.cast (by simp))
        (d₂.typedQuote.cast (by simp))).cast (by simp)
  | contraction (Γ := Γ) (φ := φ) d =>
      (TDerivation.contraction (Γ := ⌜Γ⌝) (φ := ⌜φ⌝)
        (d.typedQuote.cast (by simp [add_assoc]))).cast
        (by simp)
  | weakening (Γ := Γ) (φ := φ) d =>
      (TDerivation.weakening (Γ := ⌜Γ⌝) ⌜φ⌝ d.typedQuote).cast (by simp)
  | verum => TDerivation.verum.cast (by simp)
  | or (Γ := Γ) (φ := φ) (ψ := ψ) d =>
      (TDerivation.or (Γ := ⌜Γ⌝) (φ := ⌜φ⌝) (ψ := ⌜ψ⌝)
        (d.typedQuote.cast (by simp [add_assoc]))).cast
        (by simp)
  | and (Γ := Γ) (φ := φ) (ψ := ψ) dp dq =>
      (TDerivation.and (Γ := ⌜Γ⌝) (φ := ⌜φ⌝) (ψ := ⌜ψ⌝)
        (dp.typedQuote.cast (by simp)) (dq.typedQuote.cast (by simp))).cast (by simp)
  | all (Γ := Γ) (φ := φ) d =>
      (TDerivation.all (Γ := ⌜Γ⌝) (φ := ⌜φ⌝) (d.typedQuote.cast (by simp))).cast (by simp)
  | exs (Γ := Γ) (φ := φ) (t := t) d =>
      (TDerivation.exs (Γ := ⌜Γ⌝) (φ := ⌜φ⌝) ⌜t⌝
        (d.typedQuote.cast (by simp [Matrix.constant_eq_singleton]))).cast (by simp)

noncomputable instance (Γ : LK.Sequent L) :
    GödelQuote (⊢ᴸᴷ¹ Γ) (TDerivation (⌜Γ⌝ : Bootstrapping.Sequent V L)) := ⟨typedQuote V⟩

noncomputable instance (Γ : LK.Sequent L) : GödelQuote (⊢ᴸᴷ¹ Γ) V :=
  ⟨fun d ↦ (typedQuote V d).val⟩

variable {V}

lemma quote_def (d : ⊢ᴸᴷ¹ Γ) : (⌜d⌝ : V) = (typedQuote V d).val := rfl

@[simp] lemma quote_cast (d : ⊢ᴸᴷ¹ Γ) (h : Γ = Δ) :
    (⌜LK.Derivation.cast d h⌝ : V) = ⌜d⌝ := by subst h; rfl

section quote_simps

attribute [local simp] Semiformula.quote_def Semiterm.quote_def

variable {φ ψ : Proposition L}

lemma quote_identity (r : L.Rel k) (v : Fin k → SyntacticTerm L) :
    (⌜identity r v⌝ : V) =
      idRule ↑k ⌜r⌝ (SemitermVec.val (fun i ↦ (⌜v i⌝ : Bootstrapping.Term V L))) := by
  simp [quote_def, typedQuote]

lemma quote_cut (d₁ : ⊢ᴸᴷ¹ Γ + ⦃φ⦄) (d₂ : ⊢ᴸᴷ¹ Δ + ⦃∼φ⦄) :
    (⌜cut d₁ d₂⌝ : V) = cutRule ⌜Γ⌝ ⌜Δ⌝ ⌜φ⌝ ⌜d₁⌝ ⌜d₂⌝ := by
  simp [quote_def, typedQuote]

lemma quote_contraction (d : ⊢ᴸᴷ¹ Γ + ⦃φ, φ⦄) :
    (⌜contraction d⌝ : V) = contractionRule ⌜Γ⌝ ⌜φ⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_weakening (d : ⊢ᴸᴷ¹ Γ) :
    (⌜weakening (φ := φ) d⌝ : V) = wkRule ⌜Γ⌝ ⌜φ⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_verum : (⌜(verum : ⊢ᴸᴷ¹ (⦃⊤⦄ : LK.Sequent L))⌝ : V) = verumRule := by
  simp [quote_def, typedQuote]

lemma quote_or (d : ⊢ᴸᴷ¹ Γ + ⦃φ, ψ⦄) :
    (⌜or d⌝ : V) = orRule ⌜Γ⌝ ⌜φ⌝ ⌜ψ⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_and (dp : ⊢ᴸᴷ¹ Γ + ⦃φ⦄) (dq : ⊢ᴸᴷ¹ Γ + ⦃ψ⦄) :
    (⌜and dp dq⌝ : V) = andRule ⌜Γ⌝ ⌜φ⌝ ⌜ψ⌝ ⌜dp⌝ ⌜dq⌝ := by
  simp [quote_def, typedQuote]

variable {φ : Semiproposition L 1} {t : SyntacticTerm L}

lemma quote_all (d : ⊢ᴸᴷ¹ Γ⁺ + ⦃φ.free⦄) :
    (⌜all d⌝ : V) = allRule ⌜Γ⌝ ⌜φ⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_exs (d : ⊢ᴸᴷ¹ Γ + ⦃φ/[t]⦄) :
    (⌜exs (t := t) d⌝ : V) = exsRule ⌜Γ⌝ ⌜φ⌝ ⌜t⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

end quote_simps

omit [L.DecidableEq] in
private lemma coe_semitermVec_quote_eq (v : Fin k → SyntacticTerm L) :
    (↑(SemitermVec.val (fun i ↦ (⌜v i⌝ : Bootstrapping.Term ℕ L))) : V) =
      SemitermVec.val (fun i ↦ (⌜v i⌝ : Bootstrapping.Term V L)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [SemitermVec.val_succ, adjoin_def, Nat.cast_add, Nat.cast_one, nat_cast_pair,
      Matrix.vecHead, Matrix.vecTail, Function.comp_def]
    rw [Semiterm.coe_quote_eq_quote', ih (fun i ↦ v i.succ)]

open DefinedFunction in
attribute [local simp] LK.Sequent.coe_quote_eq Semiformula.coe_quote_eq_quote
  Semiterm.coe_quote_eq_quote in
lemma coe_quote_eq (d : ⊢ᴸᴷ¹ Γ) : (↑(⌜d⌝ : ℕ) : V) = ⌜d⌝ := by
  induction d with
  | @identity k r v =>
    simpa [quote_identity, Matrix.comp_vecCons', quote_rel_def, coe_semitermVec_quote_eq] using
      sigmaZero_absolute_func V (idRule.defined (V := ℕ)) (idRule.defined (V := V))
        ![k, ⌜r⌝, SemitermVec.val (fun i ↦ (⌜v i⌝ : Bootstrapping.Term ℕ L))]
  | @cut Γ φ Δ d₁ d₂ ih₁ ih₂ =>
    simpa [quote_cut, Matrix.comp_vecCons', ih₁, ih₂] using sigmaZero_absolute_func V
      (cutRule.defined (V := ℕ)) (cutRule.defined (V := V)) ![⌜Γ⌝, ⌜Δ⌝, ⌜φ⌝, ⌜d₁⌝, ⌜d₂⌝]
  | @contraction Γ φ d ih =>
    simpa [quote_contraction, Matrix.comp_vecCons', ih] using sigmaZero_absolute_func V
      (contractionRule.defined (V := ℕ)) (contractionRule.defined (V := V)) ![⌜Γ⌝, ⌜φ⌝, ⌜d⌝]
  | @weakening Γ φ d ih =>
    simpa [quote_weakening, Matrix.comp_vecCons', ih] using sigmaZero_absolute_func V
      (wkRule.defined (V := ℕ)) (wkRule.defined (V := V)) ![⌜Γ⌝, ⌜φ⌝, ⌜d⌝]
  | verum =>
    simpa [quote_verum] using sigmaZero_absolute_func V
      (verumRule.defined (V := ℕ)) (verumRule.defined (V := V)) ![]
  | @or Γ φ ψ d ih =>
    simpa [quote_or, Matrix.comp_vecCons', ih] using sigmaZero_absolute_func V
      (orRule.defined (V := ℕ)) (orRule.defined (V := V)) ![⌜Γ⌝, ⌜φ⌝, ⌜ψ⌝, ⌜d⌝]
  | @and Γ φ ψ dp dq ihp ihq =>
    simpa [quote_and, Matrix.comp_vecCons', ihp, ihq] using sigmaZero_absolute_func V
      (andRule.defined (V := ℕ)) (andRule.defined (V := V)) ![⌜Γ⌝, ⌜φ⌝, ⌜ψ⌝, ⌜dp⌝, ⌜dq⌝]
  | @all Γ φ d ih =>
    simpa [quote_all, Matrix.comp_vecCons', ih] using sigmaZero_absolute_func V
      (allRule.defined (V := ℕ)) (allRule.defined (V := V)) ![⌜Γ⌝, ⌜φ⌝, ⌜d⌝]
  | @exs Γ φ t d ih =>
    simpa [quote_exs, Matrix.comp_vecCons', ih] using sigmaZero_absolute_func V
      (exsRule.defined (V := ℕ)) (exsRule.defined (V := V)) ![⌜Γ⌝, ⌜φ⌝, ⌜t⌝, ⌜d⌝]

end LK.Derivation

@[simp] lemma derivation_of_quote_derivation (b : ⊢ᴸᴷ¹ Γ) :
    DerivationOf L (⌜b⌝ : V) ⌜Γ⌝ :=
  (LK.Derivation.typedQuote V b).derivationOf

/-! ### Coding of `Theory.Proof` -/

noncomputable instance (σ : Sentence L) : GödelQuote (T.Proof σ) V :=
  ⟨fun b ↦ ⟪(⌜b.axioms⌝ : V), (⌜(b.derivation : ⊢ᴸᴷ¹ (⦃σ⦄ + ∼b.axioms).map Rewriting.emb)⌝ : V)⟫⟩

variable {σ : Sentence L}

omit [T.Δ₁] in
lemma quote_proof_def (b : T.Proof σ) :
    (⌜b⌝ : V) = ⟪(⌜b.axioms⌝ : V),
      (⌜(b.derivation : ⊢ᴸᴷ¹ (⦃σ⦄ + ∼b.axioms).map Rewriting.emb)⌝ : V)⟫ := rfl

private lemma quote_proofSequent (σ : Sentence L) (A : Multiset (Sentence L)) :
    (⌜((⦃σ⦄ + ∼A).map Rewriting.emb : LK.Sequent L)⌝ : V) =
      multisetNeg L (⌜A⌝ : V) +ₘ ⦃(⌜σ⌝ : V)⦄ₘ := by
  have h : (⦃σ⦄ + ∼A).map Rewriting.emb = ∼LK.Sequent.embed A + ⦃(σ : Proposition L)⦄ := by
    simp [LK.Sequent.embed, Multiset.map_tilde_comm, add_comm]
  rw [h, LK.Sequent.quote_add, LK.Sequent.quote_singleton, ← LK.Sequent.multisetNeg_quote]
  rfl

@[simp] lemma proof_of_quote_proof (b : T.Proof σ) :
    Proof T (⌜b⌝ : V) ⌜σ⌝ := by
  constructor
  · exact Sentence.quote_isSentence σ
  constructor
  · simpa [quote_proof_def] using quote_sentenceMultiset_isAxiomMultiset b.axioms_mem
  · have h := derivation_of_quote_derivation (V := V)
      (b.derivation : ⊢ᴸᴷ¹ (⦃σ⦄ + ∼b.axioms).map Rewriting.emb)
    rw [quote_proofSequent] at h
    simpa [quote_proof_def] using h

omit [T.Δ₁] in
lemma coe_quote_proof_eq (b : T.Proof σ) : (↑(⌜b⌝ : ℕ) : V) = ⌜b⌝ := by
  simp [quote_proof_def, nat_cast_pair, coe_quote_sentenceMultiset_eq, LK.Derivation.coe_quote_eq]

/-! ### Soundness of coded derivations and proofs in `ℕ` -/

namespace Arithmetic.Bootstrapping

variable {d s a b k r v p q : ℕ}

private def Realizes (L : Language) [L.DecidableEq] [L.Encodable] [L.LORDefinable]
    (d s : ℕ) : Prop :=
  ∃ Γ : LK.Sequent L, ⌜Γ⌝ = s ∧ ∃ e : ⊢ᴸᴷ¹ Γ, ⌜e⌝ = d

namespace Realizes

private lemma atQuote (h : Realizes L d s) (Γ : LK.Sequent L) (he : ⌜Γ⌝ = s) :
    ∃ e : ⊢ᴸᴷ¹ Γ, ⌜e⌝ = d := by
  obtain ⟨Δ, hΔ, e, he'⟩ := h
  obtain rfl := LK.Sequent.quote_inj (hΔ.trans he.symm)
  exact ⟨e, he'⟩

private lemma pair (Γ : LK.Sequent L) (φ ψ : Proposition L)
    (h : Realizes L d ((⌜Γ⌝ +ₘ ⦃⌜φ⌝⦄ₘ) +ₘ ⦃⌜ψ⌝⦄ₘ)) :
    ∃ e : ⊢ᴸᴷ¹ Γ + ⦃φ, ψ⦄, ⌜e⌝ = d :=
  h.atQuote _ (by simp [IsMultiset.union_assoc (LK.Sequent.quote_isMultiset Γ)
    (IsMultiset.singleton_isMultiset _) (IsMultiset.singleton_isMultiset _)])

private lemma identity (hr : L.IsRel k r) (hv : IsTermVec L k v) :
    Realizes L (idRule k r v) (⦃^rel k r v⦄ₘ +ₘ ⦃^nrel k r v⦄ₘ) := by
  have hvdec : ∀ i : Fin k, ∃ t : SyntacticTerm L, ⌜t⌝ = v.[i] :=
    fun i ↦ (hv.nth i.prop).sound
  choose v' hv' using hvdec
  obtain ⟨R, rfl⟩ := (isRel_quote_quote (V := ℕ) (L := L) (x := r) (k := k)).mp (by simp [hr])
  have hv_eq : SemitermVec.val (fun i ↦ (⌜v' i⌝ : Bootstrapping.Term ℕ L)) = v := by
    apply nth_ext' k (by simp) (by simp [hv.lh])
    intro i hi
    let j : Fin k := ⟨i, hi⟩
    calc
      (SemitermVec.val fun i ↦ (⌜v' i⌝ : Bootstrapping.Term ℕ L)).[i]
          = ⌜v' j⌝ := by
            simpa [Semiterm.quote_def] using
              SemitermVec.val_nth_eq (fun i ↦ (⌜v' i⌝ : Bootstrapping.Term ℕ L)) j
      _ = v.[i] := hv' j
  exact ⟨⦃FirstOrder.Semiformula.rel R v', FirstOrder.Semiformula.nrel R v'⦄,
    by simp [quote_rel_def, hv_eq], LK.Derivation.identity R v',
    by simp [LK.Derivation.quote_identity, quote_rel_def, hv_eq]⟩

variable {u : ℕ}

private lemma cut (hs : IsFormulaMultiset L s) (hu : IsFormulaMultiset L u)
    (hp : IsFormula L p) (h₁ : Realizes L a (s +ₘ ⦃p⦄ₘ))
    (h₂ : Realizes L b (u +ₘ ⦃neg L p⦄ₘ)) : Realizes L (cutRule s u p a b) (s +ₘ u) := by
  obtain ⟨Γ, rfl⟩ := isFormulaMultiset_sound hs
  obtain ⟨Δ, rfl⟩ := isFormulaMultiset_sound hu
  obtain ⟨φ, rfl⟩ := hp.sound
  obtain ⟨e₁, rfl⟩ := h₁.atQuote (Γ + ⦃φ⦄) (by simp)
  obtain ⟨e₂, rfl⟩ := h₂.atQuote (Δ + ⦃∼φ⦄) (by simp [Semiformula.quote_def])
  exact ⟨Γ + Δ, by simp, LK.Derivation.cut e₁ e₂, LK.Derivation.quote_cut e₁ e₂⟩

private lemma and (hs : IsFormulaMultiset L s) (hp : IsFormula L p) (hq : IsFormula L q)
    (h₁ : Realizes L a (s +ₘ ⦃p⦄ₘ)) (h₂ : Realizes L b (s +ₘ ⦃q⦄ₘ)) :
    Realizes L (andRule s p q a b) (s +ₘ ⦃p ^⋏ q⦄ₘ) := by
  obtain ⟨Γ, rfl⟩ := isFormulaMultiset_sound hs
  obtain ⟨φ, rfl⟩ := hp.sound
  obtain ⟨ψ, rfl⟩ := hq.sound
  obtain ⟨e₁, rfl⟩ := h₁.atQuote (Γ + ⦃φ⦄) (by simp)
  obtain ⟨e₂, rfl⟩ := h₂.atQuote (Γ + ⦃ψ⦄) (by simp)
  exact ⟨Γ + ⦃φ ⋏ ψ⦄, by simp, LK.Derivation.and e₁ e₂, LK.Derivation.quote_and e₁ e₂⟩

end Realizes

lemma Derivation.exists_quote (h : Derivation L d) :
    ∃ Γ : LK.Sequent L, ⌜Γ⌝ = fstIdx d ∧ ∃ e : ⊢ᴸᴷ¹ Γ, ⌜e⌝ = d := by
  change Realizes L d (fstIdx d)
  induction d using Nat.strongRec
  case ind d ih =>
  apply h.inductionStep (P := Realizes L) (Q := Realizes L) ih
  case hid => exact fun _ _ _ ↦ Realizes.identity
  case hcut => exact fun _ _ _ _ _ ↦ Realizes.cut
  case hand => exact fun _ _ _ _ _ ↦ Realizes.and
  case htrue => exact ⟨⦃⊤⦄, by simp, LK.Derivation.verum, LK.Derivation.quote_verum⟩
  case' hcontr | hwk | hall => intro _ _ _ hs hp h
  case' hor =>
    intro _ _ _ _ hs hp hq h
    obtain ⟨ψ, rfl⟩ := hq.sound
  case' hexs =>
    intro _ _ _ _ hs hp ht h
    obtain ⟨t, rfl⟩ := ht.sound
  all_goals
    obtain ⟨Γ, rfl⟩ := isFormulaMultiset_sound hs
    obtain ⟨φ, rfl⟩ := hp.sound
  case hcontr =>
    obtain ⟨e, rfl⟩ := h.pair Γ φ φ
    exact ⟨Γ + ⦃φ⦄, by simp, LK.Derivation.contraction e, LK.Derivation.quote_contraction e⟩
  case hwk =>
    obtain ⟨e, rfl⟩ := h.atQuote Γ rfl
    exact ⟨Γ + ⦃φ⦄, by simp, LK.Derivation.weakening (φ := φ) e,
      LK.Derivation.quote_weakening (φ := φ) e⟩
  case hor =>
    obtain ⟨e, rfl⟩ := h.pair Γ φ ψ
    exact ⟨Γ + ⦃φ ⋎ ψ⦄, by simp, LK.Derivation.or e, LK.Derivation.quote_or e⟩
  case hall =>
    obtain ⟨e, rfl⟩ := h.atQuote (Γ⁺ + ⦃φ.free⦄) (by simp [Semiformula.quote_def])
    exact ⟨Γ + ⦃∀¹ φ⦄, by simp, LK.Derivation.all (φ := φ) e,
      LK.Derivation.quote_all (φ := φ) e⟩
  case hexs =>
    obtain ⟨e, rfl⟩ := h.atQuote (Γ + ⦃φ/[t]⦄) (by
      simp [substs1, Matrix.vecHead, Semiformula.quote_def, Semiterm.quote_def])
    exact ⟨Γ + ⦃∃¹ φ⦄, by simp, LK.Derivation.exs (φ := φ) (t := t) e,
      LK.Derivation.quote_exs (φ := φ) (t := t) e⟩

lemma Derivation.sound (h : Derivation L d) :
    ∃ Γ : LK.Sequent L, ⌜Γ⌝ = fstIdx d ∧ Nonempty (⊢ᴸᴷ¹ Γ) := by
  obtain ⟨Γ, hΓ, e, _⟩ := h.exists_quote
  exact ⟨Γ, hΓ, ⟨e⟩⟩

/-- In the standard model, the proof predicate recognizes exactly the codes of theory proofs. -/
theorem proof_iff_exists_quote :
    Proof T p (⌜σ⌝ : ℕ) ↔ ∃ b : T.Proof σ, ⌜b⌝ = p := by
  constructor
  · intro h
    obtain ⟨A, hA, hAq⟩ := isAxiomMultiset_sound h.2.isAxiomMultiset
    have hd : Realizes L (π₂ p) (fstIdx (π₂ p)) := h.2.derivationOf.2.exists_quote
    obtain ⟨e, he⟩ := hd.atQuote ((⦃σ⦄ + ∼A).map Rewriting.emb) (by
      rw [quote_proofSequent, hAq, h.2.derivationOf.1])
    refine ⟨⟨A, hA, e⟩, ?_⟩
    change ⟪(⌜A⌝ : ℕ), (⌜e⌝ : ℕ)⟫ = p
    rw [hAq, he, pair_unpair]
  · rintro ⟨b, rfl⟩
    exact proof_of_quote_proof b

lemma Proof.sound (h : Proof T p (⌜σ⌝ : ℕ)) : T ⊢ σ := by
  obtain ⟨b, _⟩ := proof_iff_exists_quote.mp h
  exact ⟨b⟩

lemma Provable.sound (h : Provable T (⌜σ⌝ : ℕ)) : T ⊢ σ := by
  obtain ⟨_, hp⟩ := h
  exact hp.sound

end Arithmetic.Bootstrapping

end FFL.FirstOrder
