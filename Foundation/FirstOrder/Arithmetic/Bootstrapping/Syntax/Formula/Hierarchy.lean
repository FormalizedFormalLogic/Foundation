module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Bounded

/-!
# Internal arithmetical hierarchy

The internal predicates `IsHierarchy Γ n`, `IsPrenexHierarchy Γ n` and `IsAlternatingPrenex Γ n`
on codes of formulas: they are `𝚫ᴬ₁`-definable and agree with `ℬ[<, ℒₒᵣ].Hierarchy`,
`ℬ[<, ℒₒᵣ].PrenexHierarchy` and `ℬ[<, ℒₒᵣ].AlternatingPrenex` on quoted formulas.

## References

- [HP98, Lemma I.1.69]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## Unbounded quantifier of a given polarity -/

section qqQuant

noncomputable def qqQuant : Polarity → V → V
  | 𝚺, p => ^∃ p
  | 𝚷, p => ^∀ p

@[simp] lemma qqQuant_sigma (p : V) : qqQuant 𝚺 p = ^∃ p := rfl

@[simp] lemma qqQuant_pi (p : V) : qqQuant 𝚷 p = ^∀ p := rfl

def _root_.FFL.FirstOrder.Arithmetic.qqQuantDef : Polarity → 𝚺ᴬ₀.Semisentence 2
  | 𝚺 => qqExsDef
  | 𝚷 => qqAllDef

instance qqQuant_defined (Γ : Polarity) :
    𝚺ᴬ₀-Function₁ (qqQuant Γ : V → V) via qqQuantDef Γ := by
  cases Γ;
  · exact qqExsists_defined;
  · exact qqForall_defined;

instance qqQuant_definable (Γ : Polarity) : 𝚺ᴬ₀-Function₁ (qqQuant Γ : V → V) :=
  (qqQuant_defined Γ).to_definable

instance qqQuant_definable' (Γ : Polarity) (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₁ (qqQuant Γ : V → V) :=
  (qqQuant_definable Γ).of_zero

@[simp] lemma lt_qqQuant (Γ : Polarity) (p : V) : p < qqQuant Γ p := by
  cases Γ <;> simp [lt_exists, lt_forall];

variable {Γ Γ' : Polarity} {p q : V}

@[simp] lemma qqQuant_inj : qqQuant Γ p = qqQuant Γ' q ↔ Γ = Γ' ∧ p = q := by
  cases Γ <;> cases Γ' <;> simp [qqExs, qqAll];

@[simp] lemma isUFormula_qqQuant {L : Language} [L.Encodable] [L.LORDefinable] :
    IsUFormula L (qqQuant Γ p) ↔ IsUFormula L p := by
  cases Γ <;> simp;

lemma neg_qqQuant (hp : IsUFormula ℒₒᵣ p) :
    neg ℒₒᵣ (qqQuant Γ p) = qqQuant Γ.alt (neg ℒₒᵣ p) := by
  cases Γ <;> simp [hp];

end qqQuant

section qqQuantItr

def qqQuantItr.blueprint (Γ : Polarity) : PR.Blueprint 1 where
  zero := .mkSigma “y q. y = q”
  succ := .mkSigma “y ih n q. !(qqQuantDef Γ) y ih”

noncomputable def qqQuantItr.construction (Γ : Polarity) :
    PR.Construction V (qqQuantItr.blueprint Γ) where
  zero := fun x ↦ x 0
  succ := fun _ _ ih ↦ qqQuant Γ ih
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint, (qqQuant_defined Γ).df]

/-- `qqQuantItr Γ k q` is `q` under `k` quantifiers of polarity `Γ`. -/
noncomputable def qqQuantItr (Γ : Polarity) (k q : V) : V :=
  (qqQuantItr.construction Γ).result ![q] k

def _root_.FFL.FirstOrder.Arithmetic.qqQuantItrDef (Γ : Polarity) : 𝚺ᴬ₁.Semisentence 3 :=
  (qqQuantItr.blueprint Γ).resultDef

variable {Γ : Polarity} {k q : V}

@[simp] lemma qqQuantItr_zero : qqQuantItr Γ 0 q = q := by
  simp [qqQuantItr, qqQuantItr.construction];

@[simp] lemma qqQuantItr_succ : qqQuantItr Γ (k + 1) q = qqQuant Γ (qqQuantItr Γ k q) := by
  simp [qqQuantItr, qqQuantItr.construction];

@[simp] lemma qqQuantItr_one : qqQuantItr Γ 1 q = qqQuant Γ q := by
  simpa using qqQuantItr_succ (Γ := Γ) (k := 0) (q := q);

instance qqQuantItr_defined (Γ : Polarity) :
    𝚺ᴬ₁-Function₂ (qqQuantItr Γ : V → V → V) via qqQuantItrDef Γ := .mk fun v ↦ by
  simp [(qqQuantItr.construction Γ).result_defined_iff, qqQuantItrDef, qqQuantItr,
    Matrix.constant_eq_singleton];

instance qqQuantItr_definable (Γ : Polarity) : 𝚺ᴬ₁-Function₂ (qqQuantItr Γ : V → V → V) :=
  (qqQuantItr_defined Γ).to_definable

instance qqQuantItr_definable' (Γ Γ' : Polarity) (m : ℕ) :
    Γ'ᴬ_[m + 1]-Function₂ (qqQuantItr Γ : V → V → V) :=
  (qqQuantItr_definable Γ).of_sigmaOne

@[simp] lemma le_qqQuantItr_left : k ≤ qqQuantItr Γ k q := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih => simpa using lt_iff_succ_le.mp (ih.trans_lt (lt_qqQuant Γ _))

@[simp] lemma le_qqQuantItr_right : q ≤ qqQuantItr Γ k q := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih => simpa using (ih.trans_lt (lt_qqQuant Γ _)).le

end qqQuantItr

section qqToAlternatingPrenex

noncomputable def qqToAlternatingPrenex : Polarity → ℕ → V → V
  | _, 0, θ => θ
  | Γ, s + 1, θ => qqQuant Γ (qqToAlternatingPrenex Γ.alt s θ)

def _root_.FFL.FirstOrder.Arithmetic.qqToAlternatingPrenexDef : Polarity → ℕ → 𝚺ᴬ₀.Semisentence 2
  | _, 0 => .mkSigma “y θ. y = θ”
  | Γ, s + 1 => .mkSigma “y θ. ∃ z < y, !(qqQuantDef Γ) y z ∧
      !(qqToAlternatingPrenexDef Γ.alt s) z θ”

variable {Γ : Polarity} {s : ℕ} {θ θ' : V}

@[simp] lemma qqToAlternatingPrenex_zero : qqToAlternatingPrenex Γ 0 θ = θ := rfl

@[simp] lemma qqToAlternatingPrenex_succ :
    qqToAlternatingPrenex Γ (s + 1) θ = qqQuant Γ (qqToAlternatingPrenex Γ.alt s θ) := rfl

@[simp] lemma qqToAlternatingPrenex_inj :
    qqToAlternatingPrenex Γ s θ = qqToAlternatingPrenex Γ s θ' ↔ θ = θ' := by
  induction s generalizing Γ <;> simp [*];

@[simp] lemma le_qqToAlternatingPrenex : θ ≤ qqToAlternatingPrenex Γ s θ := by
  induction s generalizing Γ with
  | zero => simp;
  | succ s ih => exact ih.trans (lt_qqQuant _ _).le;

instance qqToAlternatingPrenex_defined : (Γ : Polarity) → (s : ℕ) →
    𝚺ᴬ₀-Function₁ (qqToAlternatingPrenex Γ s : V → V) via qqToAlternatingPrenexDef Γ s
  | _, 0 => .mk fun v ↦ by simp [qqToAlternatingPrenexDef]
  | Γ, s + 1 => .mk fun v ↦ by
    simp +contextual [qqToAlternatingPrenexDef, (qqToAlternatingPrenex_defined Γ.alt s).df,
      (qqQuant_defined Γ).df]

end qqToAlternatingPrenex

/-! ## Internal hierarchy predicate `IsHierarchy` -/

section isHierarchy

namespace IsHierarchyF

def Phi (Γ : Polarity) (P : V → Prop) (C : Set V) (p : V) : Prop :=
  P p ∨
  (∃ p₁ p₂, p₁ ∈ C ∧ p₂ ∈ C ∧ p = p₁ ^⋏ p₂) ∨
  (∃ p₁ p₂, p₁ ∈ C ∧ p₂ ∈ C ∧ p = p₁ ^⋎ p₂) ∨
  (∃ u q, (∃ t, IsUTerm ℒₒᵣ t ∧ u = termBShift ℒₒᵣ t) ∧ q ∈ C ∧ p = qqBall u q) ∨
  (∃ u q, (∃ t, IsUTerm ℒₒᵣ t ∧ u = termBShift ℒₒᵣ t) ∧ q ∈ C ∧ p = qqBex u q) ∨
  (∃ q, q ∈ C ∧ p = qqQuant Γ q)

noncomputable def blueprint (Γ : Polarity) (θ : 𝚫ᴬ₁.Semisentence 1) :
    Fixpoint.Blueprint 0 := ⟨.mkDelta
  (.mkSigma “p C.
    !θ.sigma p ∨
    (∃ p₁ < p, ∃ p₂ < p, p₁ ∈ C ∧ p₂ ∈ C ∧ !qqAndDef p p₁ p₂) ∨
    (∃ p₁ < p, ∃ p₂ < p, p₁ ∈ C ∧ p₂ ∈ C ∧ !qqOrDef p p₁ p₂) ∨
    (∃ u < p, ∃ q < p, (∃ t < p, !(isUTerm ℒₒᵣ).sigma t ∧ !(termBShiftGraph ℒₒᵣ) u t) ∧ q ∈ C
       ∧ !qqBallDef p u q) ∨
    (∃ u < p, ∃ q < p, (∃ t < p, !(isUTerm ℒₒᵣ).sigma t ∧ !(termBShiftGraph ℒₒᵣ) u t) ∧ q ∈ C
       ∧ !qqBexDef p u q) ∨
    (∃ q < p, q ∈ C ∧ !(qqQuantDef Γ) p q)”)
  (.mkPi “p C.
    !θ.pi p ∨
    (∃ p₁ < p, ∃ p₂ < p, p₁ ∈ C ∧ p₂ ∈ C ∧ !qqAndDef p p₁ p₂) ∨
    (∃ p₁ < p, ∃ p₂ < p, p₁ ∈ C ∧ p₂ ∈ C ∧ !qqOrDef p p₁ p₂) ∨
    (∃ u < p, ∃ q < p,
      (∃ t < p, !(isUTerm ℒₒᵣ).pi t ∧ ∀ u', !(termBShiftGraph ℒₒᵣ) u' t → u = u') ∧
      q ∈ C ∧ ∀ p', !qqBallDef p' u q → p = p') ∨
    (∃ u < p, ∃ q < p,
      (∃ t < p, !(isUTerm ℒₒᵣ).pi t ∧ ∀ u', !(termBShiftGraph ℒₒᵣ) u' t → u = u') ∧
      q ∈ C ∧ ∀ p', !qqBexDef p' u q → p = p') ∨
    (∃ q < p, q ∈ C ∧ !(qqQuantDef Γ) p q)”)⟩

def construction (Γ : Polarity) {P : V → Prop} {θ : 𝚫ᴬ₁.Semisentence 1}
    (hP : 𝚫ᴬ₁-Predicate P via θ) : Fixpoint.Construction V (blueprint Γ θ) where
  Φ := fun _ ↦ Phi Γ P
  defined := .mk <| by
    have := hP;
    have phi_iff (C p : V) :
        Phi Γ P {x | x ∈ C} p ↔
        P p ∨
        (∃ p₁ < p, ∃ p₂ < p, p₁ ∈ C ∧ p₂ ∈ C ∧ p = p₁ ^⋏ p₂) ∨
        (∃ p₁ < p, ∃ p₂ < p, p₁ ∈ C ∧ p₂ ∈ C ∧ p = p₁ ^⋎ p₂) ∨
        (∃ u < p, ∃ q < p, (∃ t < p, IsUTerm ℒₒᵣ t ∧ u = termBShift ℒₒᵣ t) ∧ q ∈ C
            ∧ p = qqBall u q) ∨
        (∃ u < p, ∃ q < p, (∃ t < p, IsUTerm ℒₒᵣ t ∧ u = termBShift ℒₒᵣ t) ∧ q ∈ C
            ∧ p = qqBex u q) ∨
        (∃ q < p, q ∈ C ∧ p = qqQuant Γ q) := by
      constructor;
      · rintro (hp | ⟨p₁, p₂, hp, hq, rfl⟩ | ⟨p₁, p₂, hp, hq, rfl⟩ | ⟨u, q, ⟨t, ht, rfl⟩, hq, rfl⟩
          | ⟨u, q, ⟨t, ht, rfl⟩, hq, rfl⟩ | ⟨q, hq, rfl⟩);
        · disj 1; exact hp;
        · disj 2; exact ⟨p₁, by simp, p₂, by simp, hp, hq, rfl⟩;
        · disj 3; exact ⟨p₁, by simp, p₂, by simp, hp, hq, rfl⟩;
        · disj 4;
          exact ⟨termBShift ℒₒᵣ t, by simp, q, by simp,
            ⟨t, lt_of_le_of_lt (le_termBShift ht) (by simp), ht, rfl⟩, hq, rfl⟩;
        · disj 5;
          exact ⟨termBShift ℒₒᵣ t, by simp, q, by simp,
            ⟨t, lt_of_le_of_lt (le_termBShift ht) (by simp), ht, rfl⟩, hq, rfl⟩;
        · disj 6; exact ⟨q, by simp, hq, rfl⟩;
      · unfold Phi;
        rintro (hp | ⟨p₁, _, p₂, _, hp, hq, rfl⟩ | ⟨p₁, _, p₂, _, hp, hq, rfl⟩
          | ⟨u, _, q, _, ⟨t, _, ht, rfl⟩, hq, rfl⟩ | ⟨u, _, q, _, ⟨t, _, ht, rfl⟩, hq, rfl⟩
          | ⟨q, _, hq, rfl⟩) <;> grind;
    constructor;
    · intro v;
      simp [blueprint, Bounding.HierarchySymbol.Semiformula.val_sigma, eq_comm,
        (termBShift.defined (L := ℒₒᵣ)).df, qqBall_defined.df, qqBex_defined.df,
        (qqQuant_defined Γ).df];
    · intro v;
      simpa [blueprint, Bounding.HierarchySymbol.Semiformula.val_sigma, eq_comm,
        (termBShift.defined (L := ℒₒᵣ)).df, qqBall_defined.df, qqBex_defined.df,
        (qqQuant_defined Γ).df] using (phi_iff _ _).symm;
  monotone := by
    unfold Phi;
    intro C C' hC _ x;
    grind;

instance (Γ : Polarity) {P : V → Prop} {θ : 𝚫ᴬ₁.Semisentence 1}
    (hP : 𝚫ᴬ₁-Predicate P via θ) : (construction Γ hP).StrongFinite V where
  strong_finite := by
    unfold construction Phi;
    rintro C _ x (h | ⟨p₁, p₂, hp, hq, rfl⟩ | ⟨p₁, p₂, hp, hq, rfl⟩ | ⟨u, q, ht, hq, rfl⟩
      | ⟨u, q, ht, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;>
      grind [lt_K!_left, lt_K!_right, lt_or_left, lt_or_right, lt_q_qqBall, lt_q_qqBex, lt_qqQuant];

end IsHierarchyF

noncomputable def isHierarchy : Polarity → ℕ → 𝚫ᴬ₁.Semisentence 1
  | _, 0 => isBounded
  | Γ, n + 1 => (IsHierarchyF.blueprint Γ (isHierarchy Γ.alt n)).fixpointDefΔ₁

namespace IsHierarchyF

-- The predicate of each level is bundled with its definability, which the construction of the
-- next level depends on.
noncomputable def pred :
    (Γ : Polarity) → (n : ℕ) → {P : V → Prop // 𝚫ᴬ₁-Predicate P via isHierarchy Γ n}
  | _, 0 => ⟨IsBounded, IsBounded.defined⟩
  | Γ, n + 1 =>
    ⟨(construction Γ (pred Γ.alt n).property).Fixpoint ![],
      (construction Γ (pred Γ.alt n).property).fixpoint_definedΔ₁⟩

end IsHierarchyF

def IsHierarchy (Γ : Polarity) (n : ℕ) (p : V) : Prop := (IsHierarchyF.pred Γ n).val p

abbrev IsSigma (n : ℕ) (p : V) : Prop := IsHierarchy 𝚺 n p

abbrev IsPi (n : ℕ) (p : V) : Prop := IsHierarchy 𝚷 n p

noncomputable abbrev isSigma (n : ℕ) : 𝚫ᴬ₁.Semisentence 1 := isHierarchy 𝚺 n

noncomputable abbrev isPi (n : ℕ) : 𝚫ᴬ₁.Semisentence 1 := isHierarchy 𝚷 n

instance IsHierarchy.defined (Γ : Polarity) (n : ℕ) :
    𝚫ᴬ₁-Predicate (IsHierarchy (V := V) Γ n) via isHierarchy Γ n :=
  (IsHierarchyF.pred Γ n).property

instance IsHierarchy.definable (Γ : Polarity) (n : ℕ) :
    𝚫ᴬ₁-Predicate (IsHierarchy (V := V) Γ n) :=
  (IsHierarchy.defined Γ n).to_definable

variable {Γ : Polarity} {n : ℕ} {p q : V}

lemma IsHierarchy.zero_iff : IsHierarchy Γ 0 p ↔ IsBounded p := by rfl

lemma IsHierarchy.succ_iff :
    IsHierarchy Γ (n + 1) p ↔
    IsHierarchy Γ.alt n p ∨
    (∃ p₁ p₂, IsHierarchy Γ (n + 1) p₁ ∧ IsHierarchy Γ (n + 1) p₂ ∧ p = p₁ ^⋏ p₂) ∨
    (∃ p₁ p₂, IsHierarchy Γ (n + 1) p₁ ∧ IsHierarchy Γ (n + 1) p₂ ∧ p = p₁ ^⋎ p₂) ∨
    (∃ u q, (∃ t, IsUTerm ℒₒᵣ t ∧ u = termBShift ℒₒᵣ t) ∧ IsHierarchy Γ (n + 1) q
      ∧ p = qqBall u q) ∨
    (∃ u q, (∃ t, IsUTerm ℒₒᵣ t ∧ u = termBShift ℒₒᵣ t) ∧ IsHierarchy Γ (n + 1) q
      ∧ p = qqBex u q) ∨
    (∃ q, IsHierarchy Γ (n + 1) q ∧ p = qqQuant Γ q) :=
  (IsHierarchyF.construction Γ (IsHierarchyF.pred Γ.alt n).property).case

alias ⟨IsHierarchy.succ_case, IsHierarchy.succ_mk⟩ := IsHierarchy.succ_iff

/-! ### Closure properties -/

lemma IsHierarchy.of_alt (h : IsHierarchy Γ.alt n p) : IsHierarchy Γ (n + 1) p :=
  IsHierarchy.succ_mk <| by left; exact h

lemma IsHierarchy.of_bounded (h : IsBounded p) : IsHierarchy Γ n p := by
  induction n generalizing Γ with
  | zero => exact IsHierarchy.zero_iff.mpr h;
  | succ n ih => exact IsHierarchy.of_alt ih;

@[simp] lemma IsHierarchy.verum : IsHierarchy Γ n (^⊤ : V) :=
  IsHierarchy.of_bounded (by simp)

@[simp] lemma IsHierarchy.falsum : IsHierarchy Γ n (^⊥ : V) :=
  IsHierarchy.of_bounded (by simp)

@[simp] lemma IsHierarchy.rel {k r v : V} : IsHierarchy Γ n (^rel k r v) :=
  IsHierarchy.of_bounded (by simp)

@[simp] lemma IsHierarchy.nrel {k r v : V} : IsHierarchy Γ n (^nrel k r v) :=
  IsHierarchy.of_bounded (by simp)

@[simp] lemma IsHierarchy.and_iff :
    IsHierarchy Γ n (p ^⋏ q) ↔ IsHierarchy Γ n p ∧ IsHierarchy Γ n q := by
  induction n generalizing Γ with
  | zero => exact IsBounded.and_iff;
  | succ n ih =>
    constructor;
    · intro h;
      rcases h.succ_case with (h | h | h | h | h | h);
      · exact ⟨(ih.mp h).1.of_alt, (ih.mp h).2.of_alt⟩;
      all_goals cases Γ <;> simp_all [qqAnd, qqOr, qqAll, qqExs, qqBall, qqBex];
    · rintro ⟨hp, hq⟩;
      exact IsHierarchy.succ_mk <| by disj 2; exact ⟨p, q, hp, hq, rfl⟩;

@[simp] lemma IsHierarchy.or_iff :
    IsHierarchy Γ n (p ^⋎ q) ↔ IsHierarchy Γ n p ∧ IsHierarchy Γ n q := by
  induction n generalizing Γ with
  | zero => exact IsBounded.or_iff;
  | succ n ih =>
    constructor;
    · intro h;
      rcases h.succ_case with (h | h | h | h | h | h);
      · exact ⟨(ih.mp h).1.of_alt, (ih.mp h).2.of_alt⟩;
      all_goals cases Γ <;> simp_all [qqAnd, qqOr, qqAll, qqExs, qqBall, qqBex];
    · rintro ⟨hp, hq⟩;
      exact IsHierarchy.succ_mk <| by disj 3; exact ⟨p, q, hp, hq, rfl⟩;

lemma IsHierarchy.ball {t : V} (ht : IsUTerm ℒₒᵣ t) (hq : IsHierarchy Γ n q) :
    IsHierarchy Γ n (qqBall (termBShift ℒₒᵣ t) q) := by
  cases n with
  | zero => exact IsBounded.ball ht hq;
  | succ n => exact IsHierarchy.succ_mk <| by disj 4; exact ⟨_, q, ⟨t, ht, rfl⟩, hq, rfl⟩;

lemma IsHierarchy.bex {t : V} (ht : IsUTerm ℒₒᵣ t) (hq : IsHierarchy Γ n q) :
    IsHierarchy Γ n (qqBex (termBShift ℒₒᵣ t) q) := by
  cases n with
  | zero => exact IsBounded.bex ht hq;
  | succ n => exact IsHierarchy.succ_mk <| by disj 5; exact ⟨_, q, ⟨t, ht, rfl⟩, hq, rfl⟩;

lemma IsHierarchy.quant (h : IsHierarchy Γ (n + 1) p) : IsHierarchy Γ (n + 1) (qqQuant Γ p) :=
  IsHierarchy.succ_mk <| by disj 6; exact ⟨p, h, rfl⟩

@[elab_as_elim]
lemma IsHierarchy.succ_induction (Γ' : Polarity)
    {motive : (p : V) → IsHierarchy Γ (n + 1) p → Prop}
    (definable : Γ'ᴬ_[1]-Predicate fun p ↦ ∀ h : IsHierarchy Γ (n + 1) p, motive p h)
    (base : ∀ p (hp : IsHierarchy Γ.alt n p), motive p (.of_alt hp))
    (and : ∀ p q (hp : IsHierarchy Γ (n + 1) p) (hq : IsHierarchy Γ (n + 1) q),
      motive p hp → motive q hq → motive (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ p q (hp : IsHierarchy Γ (n + 1) p) (hq : IsHierarchy Γ (n + 1) q),
      motive p hp → motive q hq → motive (p ^⋎ q) (by simp [hp, hq]))
    (ball : ∀ t q (ht : IsUTerm ℒₒᵣ t) (hq : IsHierarchy Γ (n + 1) q),
      motive q hq → motive (qqBall (termBShift ℒₒᵣ t) q) (.ball ht hq))
    (bex : ∀ t q (ht : IsUTerm ℒₒᵣ t) (hq : IsHierarchy Γ (n + 1) q),
      motive q hq → motive (qqBex (termBShift ℒₒᵣ t) q) (.bex ht hq))
    (quant : ∀ q (hq : IsHierarchy Γ (n + 1) q), motive q hq → motive (qqQuant Γ q) (.quant hq))
    {p : V} (hp : IsHierarchy Γ (n + 1) p) : motive p hp :=
  (IsHierarchyF.construction Γ (IsHierarchyF.pred Γ.alt n).property).induction
    (P := fun p ↦ ∀ h, motive p h) (v := ![]) definable (by
    rintro C hC x (hx | ⟨p, q, hp, hq, rfl⟩ | ⟨p, q, hp, hq, rfl⟩ | ⟨u, q, ⟨t, ht, rfl⟩, hq, rfl⟩
      | ⟨u, q, ⟨t, ht, rfl⟩, hq, rfl⟩ | ⟨q, hq, rfl⟩) _
    · exact base x hx
    · exact and p q (hC p hp).1 (hC q hq).1 ((hC p hp).2 _) ((hC q hq).2 _)
    · exact or p q (hC p hp).1 (hC q hq).1 ((hC p hp).2 _) ((hC q hq).2 _)
    · exact ball t q ht (hC q hq).1 ((hC q hq).2 _)
    · exact bex t q ht (hC q hq).1 ((hC q hq).2 _)
    · exact quant q (hC q hq).1 ((hC q hq).2 _)) p hp hp

lemma IsSigma.ex (h : IsSigma (n + 1) p) : IsSigma (n + 1) (^∃ p) := IsHierarchy.quant h

lemma IsPi.all (h : IsPi (n + 1) p) : IsPi (n + 1) (^∀ p) := IsHierarchy.quant h

lemma IsSigma.sigma (h : IsPi n p) : IsSigma (n + 1) (^∃ p) :=
  IsSigma.ex (IsHierarchy.of_alt (Γ := 𝚺) h)

lemma IsPi.pi (h : IsSigma n p) : IsPi (n + 1) (^∀ p) :=
  IsPi.all (IsHierarchy.of_alt (Γ := 𝚷) h)

lemma IsHierarchy.succ (h : IsHierarchy Γ n p) : IsHierarchy Γ (n + 1) p := by
  induction n generalizing Γ p with
  | zero => exact IsHierarchy.of_bounded h;
  | succ n ih =>
    induction h using IsHierarchy.succ_induction 𝚺 with
    | definable => definability
    | base p hp => exact (ih hp).of_alt
    | and p q _ _ hp hq => exact IsHierarchy.and_iff.mpr ⟨hp, hq⟩
    | or p q _ _ hp hq => exact IsHierarchy.or_iff.mpr ⟨hp, hq⟩
    | ball t q ht _ hq => exact IsHierarchy.ball ht hq
    | bex t q ht _ hq => exact IsHierarchy.bex ht hq
    | quant q _ hq => exact IsHierarchy.quant hq

lemma IsHierarchy.accum (Γ' : Polarity) (h : IsHierarchy Γ n p) : IsHierarchy Γ' (n + 1) p := by
  cases Γ <;> cases Γ';
  · exact h.succ;
  · exact IsHierarchy.of_alt (Γ := 𝚷) h;
  · exact IsHierarchy.of_alt (Γ := 𝚺) h;
  · exact h.succ;

lemma IsHierarchy.mono {m : ℕ} (hmn : m ≤ n) (h : IsHierarchy Γ m p) : IsHierarchy Γ n p := by
  induction hmn with
  | refl => exact h;
  | step _ ih => exact ih.succ;

/-! ### Inversion of unbounded quantifiers -/

lemma IsHierarchy.of_all (h : IsHierarchy Γ (n + 1) (^∀ p)) :
    IsHierarchy Γ.alt n (^∀ p) ∨
    IsHierarchy Γ (n + 1) p ∧
      (Γ = 𝚷 ∨ ∃ t q, IsUTerm ℒₒᵣ t ∧ p = (^#0 ^≮ termBShift ℒₒᵣ t) ^⋎ q) := by
  rcases h.succ_case with (h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, q, ⟨t, ht, rfl⟩, hq, h⟩
    | ⟨_, _, _, _, h⟩ | ⟨q, hq, h⟩);
  · left; exact h;
  · simp [qqAll, qqAnd] at h;
  · simp [qqAll, qqOr] at h;
  · obtain rfl := (qqAll_inj _ _).mp h;
    right;
    exact ⟨IsHierarchy.or_iff.mpr ⟨by simp [Arithmetic.qqNLT], hq⟩,
      by right; exact ⟨t, q, ht, rfl⟩⟩;
  · simp [qqAll, qqBex, qqExs] at h;
  · cases Γ;
    · simp [qqAll, qqExs] at h;
    · right;
      obtain rfl : p = q := (qqAll_inj _ _).mp h;
      exact ⟨hq, by left; rfl⟩;

lemma IsHierarchy.of_ex (h : IsHierarchy Γ (n + 1) (^∃ p)) :
    IsHierarchy Γ.alt n (^∃ p) ∨
    IsHierarchy Γ (n + 1) p ∧
      (Γ = 𝚺 ∨ ∃ t q, IsUTerm ℒₒᵣ t ∧ p = (^#0 ^< termBShift ℒₒᵣ t) ^⋏ q) := by
  rcases h.succ_case with (h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩
    | ⟨_, q, ⟨t, ht, rfl⟩, hq, h⟩ | ⟨q, hq, h⟩);
  · left; exact h;
  · simp [qqExs, qqAnd] at h;
  · simp [qqExs, qqOr] at h;
  · simp [qqExs, qqBall, qqAll] at h;
  · obtain rfl := (qqExs_inj _ _).mp h;
    right;
    exact ⟨IsHierarchy.and_iff.mpr ⟨by simp [Arithmetic.qqLT], hq⟩,
      by right; exact ⟨t, q, ht, rfl⟩⟩;
  · cases Γ;
    · right;
      obtain rfl : p = q := (qqExs_inj _ _).mp h;
      exact ⟨hq, by left; rfl⟩;
    · simp [qqAll, qqExs] at h;

/-! ### Negation -/

lemma IsHierarchy.neg (hp : IsUFormula ℒₒᵣ p) (h : IsHierarchy Γ n p) :
    IsHierarchy Γ.alt n (neg ℒₒᵣ p) := by
  induction n generalizing Γ p with
  | zero => exact IsBounded.neg hp h;
  | succ n ih =>
    induction h using IsHierarchy.succ_induction 𝚺 with
    | definable => definability
    | base p h => exact IsHierarchy.of_alt (Γ := Γ.alt) (by simpa using ih hp h)
    | and | or => simp_all
    | ball t q ht _ ih =>
      have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBall]
      simpa [neg_qqBall ht.termBShift hq] using IsHierarchy.bex ht (ih hq)
    | bex t q ht _ ih =>
      have hq : IsUFormula ℒₒᵣ q := by simp_all [qqBex]
      simpa [neg_qqBex ht.termBShift hq] using IsHierarchy.ball ht (ih hq)
    | quant q _ ih =>
      have hq : IsUFormula ℒₒᵣ q := isUFormula_qqQuant.mp hp
      simpa [neg_qqQuant hq] using IsHierarchy.quant (ih hq)

end isHierarchy

/-! ## Internal prenex normal forms -/

section isAlternatingPrenex

def IsAlternatingPrenex : Polarity → ℕ → V → Prop
  | _, 0 => IsBounded
  | Γ, n + 1 => fun p ↦ ∃ q, p = qqQuant Γ q ∧ IsAlternatingPrenex Γ.alt n q

noncomputable def isAlternatingPrenex : Polarity → ℕ → 𝚫ᴬ₁.Semisentence 1
  | _, 0 => isBounded
  | Γ, n + 1 => .mkDelta
      (.mkSigma “p. ∃ q < p, !(qqQuantDef Γ) p q ∧ !(isAlternatingPrenex Γ.alt n).sigma q”)
      (.mkPi “p. ∃ q < p, !(qqQuantDef Γ) p q ∧ !(isAlternatingPrenex Γ.alt n).pi q”)

instance IsAlternatingPrenex.defined : (Γ : Polarity) → (n : ℕ) →
    𝚫ᴬ₁-Predicate (IsAlternatingPrenex (V := V) Γ n) via isAlternatingPrenex Γ n
  | _, 0 => IsBounded.defined
  | Γ, n + 1 =>
    have : 𝚫ᴬ₁-Predicate (IsAlternatingPrenex (V := V) Γ.alt n) via isAlternatingPrenex Γ.alt n :=
      IsAlternatingPrenex.defined Γ.alt n
    .mk ⟨fun v ↦ by
        simp [isAlternatingPrenex, Bounding.HierarchySymbol.Semiformula.val_sigma],
      fun v ↦ by
        simp [isAlternatingPrenex, IsAlternatingPrenex, (qqQuant_defined Γ).df];
        grind [lt_qqQuant]⟩

end isAlternatingPrenex

/-! ## Internal prenex classes -/

section isPrenexHierarchy

namespace IsPrenexHierarchyF

def Phi (Γ : Polarity) (P : V → Prop) (C : Set V) (p : V) : Prop :=
  ∃ q, (P q ∨ q ∈ C) ∧ p = qqQuant Γ q

noncomputable def blueprint (Γ : Polarity) (θ : 𝚫ᴬ₁.Semisentence 1) :
    Fixpoint.Blueprint 0 := ⟨.mkDelta
  (.mkSigma “p C. ∃ q < p, (!θ.sigma q ∨ q ∈ C) ∧ !(qqQuantDef Γ) p q”)
  (.mkPi “p C. ∃ q < p, (!θ.pi q ∨ q ∈ C) ∧ !(qqQuantDef Γ) p q”)⟩

def construction (Γ : Polarity) {P : V → Prop} {θ : 𝚫ᴬ₁.Semisentence 1}
    (hP : 𝚫ᴬ₁-Predicate P via θ) : Fixpoint.Construction V (blueprint Γ θ) where
  Φ := fun _ ↦ Phi Γ P
  defined := .mk <| by
    have := hP;
    constructor;
    · intro v;
      simp [blueprint, Bounding.HierarchySymbol.Semiformula.val_sigma];
    · intro v;
      simp [blueprint, Phi, (qqQuant_defined Γ).df];
      grind [lt_qqQuant];
  monotone := by
    unfold Phi;
    intro C C' hC _ x;
    grind;

instance (Γ : Polarity) {P : V → Prop} {θ : 𝚫ᴬ₁.Semisentence 1}
    (hP : 𝚫ᴬ₁-Predicate P via θ) : (construction Γ hP).StrongFinite V where
  strong_finite := by
    rintro C _ x ⟨q, hq, rfl⟩;
    exact ⟨q, by simp_all, rfl⟩;

end IsPrenexHierarchyF

noncomputable def isPrenexHierarchy : Polarity → ℕ → 𝚫ᴬ₁.Semisentence 1
  | _, 0 => isBounded
  | Γ, n + 1 => (IsPrenexHierarchyF.blueprint Γ (isPrenexHierarchy Γ.alt n)).fixpointDefΔ₁

namespace IsPrenexHierarchyF

-- The predicate of each level is bundled with its definability, which the construction of the
-- next level depends on.
noncomputable def pred :
    (Γ : Polarity) → (n : ℕ) → {P : V → Prop // 𝚫ᴬ₁-Predicate P via isPrenexHierarchy Γ n}
  | _, 0 => ⟨IsBounded, IsBounded.defined⟩
  | Γ, n + 1 =>
    ⟨(construction Γ (pred Γ.alt n).property).Fixpoint ![],
      (construction Γ (pred Γ.alt n).property).fixpoint_definedΔ₁⟩

end IsPrenexHierarchyF

def IsPrenexHierarchy (Γ : Polarity) (n : ℕ) (p : V) : Prop := (IsPrenexHierarchyF.pred Γ n).val p

instance IsPrenexHierarchy.defined (Γ : Polarity) (n : ℕ) :
    𝚫ᴬ₁-Predicate (IsPrenexHierarchy (V := V) Γ n) via isPrenexHierarchy Γ n :=
  (IsPrenexHierarchyF.pred Γ n).property

instance IsPrenexHierarchy.definable (Γ : Polarity) (n : ℕ) :
    𝚫ᴬ₁-Predicate (IsPrenexHierarchy (V := V) Γ n) :=
  (IsPrenexHierarchy.defined Γ n).to_definable

variable {Γ : Polarity} {n : ℕ} {p : V}

lemma IsPrenexHierarchy.zero_iff : IsPrenexHierarchy Γ 0 p ↔ IsBounded p := by rfl

lemma IsPrenexHierarchy.succ_iff :
    IsPrenexHierarchy Γ (n + 1) p ↔
      ∃ q, (IsPrenexHierarchy Γ.alt n q ∨ IsPrenexHierarchy Γ (n + 1) q) ∧ p = qqQuant Γ q :=
  (IsPrenexHierarchyF.construction Γ (IsPrenexHierarchyF.pred Γ.alt n).property).case

@[simp] lemma IsPrenexHierarchy.quant_iff :
    IsPrenexHierarchy Γ (n + 1) (qqQuant Γ p) ↔
      IsPrenexHierarchy Γ.alt n p ∨ IsPrenexHierarchy Γ (n + 1) p := by
  simp [IsPrenexHierarchy.succ_iff (p := qqQuant Γ p)];

@[elab_as_elim]
lemma IsPrenexHierarchy.succ_induction (Γ' : Polarity)
    {motive : (p : V) → IsPrenexHierarchy Γ (n + 1) p → Prop}
    (definable : Γ'ᴬ_[1]-Predicate fun p ↦ ∀ h : IsPrenexHierarchy Γ (n + 1) p, motive p h)
    (alt : ∀ q (hq : IsPrenexHierarchy Γ.alt n q), motive (qqQuant Γ q) (by simp [hq]))
    (quant : ∀ q (hq : IsPrenexHierarchy Γ (n + 1) q),
      motive q hq → motive (qqQuant Γ q) (by simp [hq]))
    {p : V} (hp : IsPrenexHierarchy Γ (n + 1) p) : motive p hp :=
  (IsPrenexHierarchyF.construction Γ (IsPrenexHierarchyF.pred Γ.alt n).property).induction
    (P := fun p ↦ ∀ h, motive p h) (v := ![]) definable (by
    rintro C hC x ⟨q, hq | hq, rfl⟩ _
    · exact alt q hq
    · exact quant q (hC q hq).1 ((hC q hq).2 _)) p hp hp

lemma IsPrenexHierarchy.exists_eq_qqQuantItr (h : IsPrenexHierarchy Γ (n + 1) p) :
    ∃ k < p, ∃ q < p, p = qqQuantItr Γ (k + 1) q ∧ IsPrenexHierarchy Γ.alt n q := by
  induction h using IsPrenexHierarchy.succ_induction 𝚺 with
  | definable => definability
  | alt q hq => exact ⟨0, zero_le.trans_lt (lt_qqQuant Γ q), q, by simp, by simp, hq⟩
  | quant _ _ ih =>
    obtain ⟨k, hk, q, hq, rfl, h⟩ := ih;
    exact ⟨k + 1, (lt_iff_succ_le.mp hk).trans_lt (by simp), q, hq.trans (by simp), by simp, h⟩;

end isPrenexHierarchy

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder.Arithmetic

/-! ## Agreement on quoted formulas -/

section quote

open Bootstrapping

variable {Γ : Polarity} {s n : ℕ}

/-! ### `IsHierarchy` and `ℬ[<, ℒₒᵣ].Hierarchy` -/

private lemma isHierarchy_of_hierarchy {ψ : ArithmeticSemiproposition n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s ψ) : IsHierarchy Γ s (⌜ψ⌝ : ℕ) := by
  induction h with
  | bounded _ _ _ h => exact IsHierarchy.of_bounded ((isBounded_quote_iff_s _).mpr h);
  | and _ _ ihφ ihψ => simpa [Semiformula.quote_and] using ⟨ihφ, ihψ⟩;
  | or _ _ ihφ ihψ => simpa [Semiformula.quote_or] using ⟨ihφ, ihψ⟩;
  | ball hR ht _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR;
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht;
    change IsHierarchy _ _ (⌜(∀¹[“#0 < !!(Rew.bShift t)”] _ : ArithmeticSemiproposition _)⌝ : ℕ);
    rw [quote_ball];
    exact IsHierarchy.ball (by simp [Semiterm.quote_def]) ih;
  | bexs hR ht _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR;
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht;
    change IsHierarchy _ _ (⌜(∃¹[“#0 < !!(Rew.bShift t)”] _ : ArithmeticSemiproposition _)⌝ : ℕ);
    rw [quote_bex];
    exact IsHierarchy.bex (by simp [Semiterm.quote_def]) ih;
  | exs _ ih => simpa [Semiformula.quote_ex] using IsSigma.ex ih;
  | all _ ih => simpa [Semiformula.quote_all] using IsPi.all ih;
  | sigma _ ih => simpa [Semiformula.quote_ex] using IsSigma.sigma ih;
  | pi _ ih => simpa [Semiformula.quote_all] using IsPi.pi ih;
  | dummy_sigma _ ih =>
    simpa [Semiformula.quote_all] using IsHierarchy.of_alt (Γ := 𝚺) (IsPi.all ih);
  | dummy_pi _ ih =>
    simpa [Semiformula.quote_ex] using IsHierarchy.of_alt (Γ := 𝚷) (IsSigma.ex ih);

private lemma hierarchy_of_isHierarchy (ψ : ArithmeticSemiproposition n) :
    IsHierarchy Γ s (⌜ψ⌝ : ℕ) → ℬ[<, ℒₒᵣ].Hierarchy Γ s ψ := by
  induction s generalizing Γ n ψ with
  | zero => exact fun h ↦ .bounded _ _ _ ((isBounded_quote_iff_s ψ).mp h);
  | succ s ihs =>
    induction ψ using Semiformula.rec' with
    | hand φ ψ ihφ ihψ =>
      intro h;
      rw [Semiformula.quote_and] at h;
      exact (ihφ (IsHierarchy.and_iff.mp h).1).and (ihψ (IsHierarchy.and_iff.mp h).2);
    | hor φ ψ ihφ ihψ =>
      intro h;
      rw [Semiformula.quote_or] at h;
      exact (ihφ (IsHierarchy.or_iff.mp h).1).or (ihψ (IsHierarchy.or_iff.mp h).2);
    | hall φ ih =>
      intro h;
      rw [Semiformula.quote_all] at h;
      rcases IsHierarchy.of_all h with (h | ⟨hφ, rfl | ⟨t, q, ht, e⟩⟩);
      · exact (ihs (∀¹ φ) (by rwa [Semiformula.quote_all])).accum Γ;
      · exact (ih hφ).all;
      · obtain ⟨u, χ, rfl⟩ := exists_ball_of_quote_eq ht e;
        exact Bounding.Hierarchy.ball (R := Semiformula.Operator.LT.lt) (by rfl)
          (Rew.positive_iff.mpr ⟨u, rfl⟩)
          (Bounding.Hierarchy.imp_iff.mp (ih hφ)).2;
    | hexs φ ih =>
      intro h;
      rw [Semiformula.quote_ex] at h;
      rcases IsHierarchy.of_ex h with (h | ⟨hφ, rfl | ⟨t, q, ht, e⟩⟩);
      · exact (ihs (∃¹ φ) (by rwa [Semiformula.quote_ex])).accum Γ;
      · exact (ih hφ).exs;
      · obtain ⟨u, χ, rfl⟩ := exists_bex_of_quote_eq ht e;
        exact Bounding.Hierarchy.bexs (R := Semiformula.Operator.LT.lt) (by rfl)
          (Rew.positive_iff.mpr ⟨u, rfl⟩)
          (Bounding.Hierarchy.and_iff.mp (ih hφ)).2;
    | _ => simp_all

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma isHierarchy_quote_iff_s (ψ : ArithmeticSemiproposition n) :
    IsHierarchy Γ s (⌜ψ⌝ : V) ↔ ℬ[<, ℒₒᵣ].Hierarchy Γ s ψ := by
  simpa [Semiformula.coe_quote_eq_quote] using
    (Defined.shigmaOne_absolute V (IsHierarchy.defined Γ s)
      (IsHierarchy.defined Γ s) ![⌜ψ⌝]).symm.trans
      ⟨hierarchy_of_isHierarchy ψ, isHierarchy_of_hierarchy⟩;

theorem isHierarchy_quote_iff (σ : ArithmeticSemisentence n) :
    IsHierarchy Γ s (⌜σ⌝ : V) ↔ ℬ[<, ℒₒᵣ].Hierarchy Γ s σ := by
  simp [Sentence.quote_def, isHierarchy_quote_iff_s];

theorem isSigma_quote_iff (σ : ArithmeticSemisentence n) :
    IsSigma s (⌜σ⌝ : V) ↔ ℬ[<, ℒₒᵣ].Hierarchy 𝚺 s σ := isHierarchy_quote_iff σ

theorem isPi_quote_iff (σ : ArithmeticSemisentence n) :
    IsPi s (⌜σ⌝ : V) ↔ ℬ[<, ℒₒᵣ].Hierarchy 𝚷 s σ := isHierarchy_quote_iff σ

/-! ### `IsAlternatingPrenex` and `ℬ[<, ℒₒᵣ].AlternatingPrenex` -/

theorem isAlternatingPrenex_quote_iff (σ : ArithmeticSemisentence n) :
    IsAlternatingPrenex Γ s (⌜σ⌝ : V) ↔
      ∃ φ : ℬ[<, ℒₒᵣ].AlternatingPrenex Γ s Empty n, σ = φ.val := by
  induction s generalizing Γ n with
  | zero =>
    apply (isBounded_quote_iff σ).trans;
    constructor;
    · exact fun h ↦ ⟨⟨⟨σ, h⟩⟩, rfl⟩;
    · rintro ⟨φ, rfl⟩;
      exact φ.matrix.bounded;
  | succ s ih =>
    cases Γ;
    · constructor;
      · rintro ⟨q, heq, hq⟩;
        cases σ using Semiformula.cases' with
        | hexs τ =>
          obtain rfl : ⌜τ⌝ = q := by simpa using heq;
          obtain ⟨φ, rfl⟩ := (ih τ).mp hq;
          exact ⟨φ.sigma, φ.val_sigma.symm⟩;
        | _ =>
          simp [Sentence.quote_def, qqVerum, qqFalsum, qqRel, qqNRel, qqAnd, qqOr, qqAll,
            qqExs] at heq;
      · rintro ⟨φ, rfl⟩;
        exact ⟨⌜φ.sigmaInv.val⌝, by simp, (ih _).mpr ⟨φ.sigmaInv, rfl⟩⟩;
    · constructor;
      · rintro ⟨q, heq, hq⟩;
        cases σ using Semiformula.cases' with
        | hall τ =>
          obtain rfl : ⌜τ⌝ = q := by simpa using heq;
          obtain ⟨φ, rfl⟩ := (ih τ).mp hq;
          exact ⟨φ.pi, φ.val_pi.symm⟩;
        | _ =>
          simp [Sentence.quote_def, qqVerum, qqFalsum, qqRel, qqNRel, qqAnd, qqOr, qqAll,
            qqExs] at heq;
      · rintro ⟨φ, rfl⟩;
        exact ⟨⌜φ.piInv.val⌝, by simp, (ih _).mpr ⟨φ.piInv, rfl⟩⟩;

/-! ### `IsPrenexHierarchy` and `ℬ[<, ℒₒᵣ].PrenexHierarchy` -/

private lemma isPrenexHierarchy_of_prenexHierarchy {ψ : ArithmeticSemiproposition n}
    (h : ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s ψ) : IsPrenexHierarchy Γ s (⌜ψ⌝ : V) := by
  induction h with
  | zero _ h => exact IsPrenexHierarchy.zero_iff.mpr ((isBounded_quote_iff_s _).mpr h);
  | sigma _ ih => exact (IsPrenexHierarchy.quant_iff (Γ := 𝚺)).mpr <| by left; exact ih;
  | pi _ ih => exact (IsPrenexHierarchy.quant_iff (Γ := 𝚷)).mpr <| by left; exact ih;
  | exs _ ih => exact (IsPrenexHierarchy.quant_iff (Γ := 𝚺)).mpr <| by right; exact ih;
  | all _ ih => exact (IsPrenexHierarchy.quant_iff (Γ := 𝚷)).mpr <| by right; exact ih;

private lemma prenexHierarchy_of_isPrenexHierarchy (ψ : ArithmeticSemiproposition n) :
    IsPrenexHierarchy Γ s (⌜ψ⌝ : V) → ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s ψ := by
  induction s generalizing Γ n ψ with
  | zero => exact fun h ↦ .zero Γ ((isBounded_quote_iff_s ψ).mp h);
  | succ s ihs =>
    induction ψ using Semiformula.rec' with
    | hall φ ih =>
      intro h;
      obtain ⟨q, hq, heq⟩ := IsPrenexHierarchy.succ_iff.mp h;
      cases Γ;
      · simp [Semiformula.quote_all, qqAll, qqExs] at heq;
      · obtain rfl : ⌜φ⌝ = q := by simpa [Semiformula.quote_all] using heq;
        rcases hq with hq | hq;
        · exact (ihs φ hq).pi;
        · exact (ih hq).all;
    | hexs φ ih =>
      intro h;
      obtain ⟨q, hq, heq⟩ := IsPrenexHierarchy.succ_iff.mp h;
      cases Γ;
      · obtain rfl : ⌜φ⌝ = q := by simpa [Semiformula.quote_ex] using heq;
        rcases hq with hq | hq;
        · exact (ihs φ hq).sigma;
        · exact (ih hq).exs;
      · simp [Semiformula.quote_ex, qqAll, qqExs] at heq;
    | _ =>
      intro h;
      obtain ⟨q, -, heq⟩ := IsPrenexHierarchy.succ_iff.mp h;
      cases Γ <;> simp [qqVerum, qqFalsum, qqRel, qqNRel, qqAnd, qqOr, qqAll, qqExs] at heq;

lemma isPrenexHierarchy_quote_iff_s (ψ : ArithmeticSemiproposition n) :
    IsPrenexHierarchy Γ s (⌜ψ⌝ : V) ↔ ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s ψ :=
  ⟨prenexHierarchy_of_isPrenexHierarchy ψ, isPrenexHierarchy_of_prenexHierarchy⟩

theorem isPrenexHierarchy_quote_iff (σ : ArithmeticSemisentence n) :
    IsPrenexHierarchy Γ s (⌜σ⌝ : V) ↔ ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s σ := by
  simp [Sentence.quote_def, isPrenexHierarchy_quote_iff_s];

end quote

end FFL.FirstOrder.Arithmetic
