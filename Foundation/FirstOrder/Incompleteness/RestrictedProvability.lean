module

public import Foundation.FirstOrder.Incompleteness.RosserProvability
public import Foundation.FirstOrder.Arithmetic.HFS.Superexp

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
/-!
# Provability with restricted proof size

Some results to consider provable predicate modified to state that "provable by proof whose Gödel
number is less than `f e`" for a `𝚺ᴬ₁`-definable bounding function `f` (where `e` is an
arbitary meta natural number).
The results with `f = Superexp.superexp` recover "provable by proof whose Gödel number is less than
the superexponential of `e`".
-/

namespace FFL.FirstOrder

open FirstOrder Arithmetic
open PeanoMinus ISigma0 ISigma1 Bootstrapping Derivation

namespace Theory

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable]

variable {T U : Theory L} [T.Presentation 𝚺 1] [U.Presentation 𝚺 1]

/-- Provability with restriction of proof size -/
def RestrictedProvable (f : V → V) (e : ℕ) (T : Theory L) [T.Presentation 𝚺 1] (φ : V) :=
  ∃ d < f (ORingStructure.numeral e), Arithmetic.Bootstrapping.Proof T d φ

noncomputable def restrictedProvable (fDef : 𝚺ᴬ₁.Semisentence 2) (e : ℕ) :
    𝚷ᴬ₁.Semisentence 1 :=
  .mkPi “φ. ∀ E, !fDef E !e → ∃ d < E, !(proof T).pi d φ”

noncomputable abbrev restrictedProvabilityPred (fDef : 𝚺ᴬ₁.Semisentence 2) (e : ℕ)
    (σ : Sentence L) :
    ArithmeticSentence := (T.restrictedProvable fDef e).val/[⌜σ⌝]

instance RestrictedProvable.defined {f : V → V} {fDef : 𝚺ᴬ₁.Semisentence 2}
    [𝚺ᴬ₁-Function₁[V] f via fDef] {e} :
    𝚷ᴬ₁-Predicate[V] (T.RestrictedProvable f e) via (T.restrictedProvable fDef e) where
  defined {φ} := by simp [Theory.restrictedProvable, Theory.RestrictedProvable];

/-- Gödel sentence by restricted provability -/
noncomputable abbrev restrictedGödel (fDef : 𝚺ᴬ₁.Semisentence 2) (e : ℕ) (T : Theory L)
    [T.Presentation 𝚺 1] :
    ArithmeticSentence := fixedpoint (∼(T.restrictedProvable fDef e))

private noncomputable abbrev restrictedGödel' (fDef : 𝚺ᴬ₁.Semisentence 2) (e : ℕ)
    (T : Theory L)
    [T.Presentation 𝚺 1] : ArithmeticSentence :=
  ∼(T.restrictedProvable fDef e).val/[⌜restrictedGödel fDef e T⌝]

private lemma restrictedGödel'_sigmaOne {fDef : 𝚺ᴬ₁.Semisentence 2} {e : ℕ} :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (T.restrictedGödel' fDef e) := by definability

end Theory


namespace Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1]
variable {fDef : 𝚺ᴬ₁.Semisentence 2} {e : ℕ}

lemma def_restrictedGödel [𝗜𝚺₁ ⪯ U] :
    U ⊢ T.restrictedGödel fDef e 🡘
      (∼(T.restrictedProvable fDef e).val)/[⌜T.restrictedGödel fDef e⌝] :=
  diagonal _

private lemma provable_E_restrictedGödel_restrictedGödel' [𝗜𝚺₁ ⪯ U] :
    U ⊢ T.restrictedGödel fDef e 🡘 T.restrictedGödel' fDef e :=
  Entailment.E_trans def_restrictedGödel <| Entailment.E_symm <| by simp

private lemma iff_true_restrictedGödel_true_restrictedGödel' :
    ℕ↓[ℒₒᵣ] ⊧ (T.restrictedGödel fDef e) ↔ ℕ↓[ℒₒᵣ] ⊧ (T.restrictedGödel' fDef e) :=
  Semantics.models_iff.mp <| models_of_provable (T := 𝗜𝚺₁) inferInstance <|
    provable_E_restrictedGödel_restrictedGödel'

lemma models_restrictedGödel (f : V → V) [𝚺ᴬ₁-Function₁[V] f via fDef] :
    V↓[ℒₒᵣ] ⊧ T.restrictedGödel fDef e ↔
      ∀ x : V, x < f (ORingStructure.numeral e) →
        ¬Arithmetic.Bootstrapping.Proof T x (⌜T.restrictedGödel fDef e⌝) := by
  apply Iff.trans <| Semantics.models_iff.mp <|
    models_of_provable (T := 𝗜𝚺₁) inferInstance <| def_restrictedGödel;
  simp [models_iff, Theory.RestrictedProvable]

variable [𝗜𝚺₁ ⪯ T] [T.SoundOnHierarchy 𝚺 1]

/- Gödel sentence by restricted provability is true. -/
theorem true_restrictedGödel (f : ℕ → ℕ) [𝚺ᴬ₁-Function₁ f via fDef] :
    ℕ↓[ℒₒᵣ] ⊧ T.restrictedGödel fDef e := by
  by_contra hC;
  obtain ⟨d, _, hd⟩ : ∃ x : ℕ, x < f (ORingStructure.numeral e) ∧
      Arithmetic.Bootstrapping.Proof T x (⌜T.restrictedGödel fDef e⌝) := by
    simpa using (models_restrictedGödel f).not.mp hC
  have : T ⊢ T.restrictedGödel fDef e :=
    Bootstrapping.provable_of_standard_proof (T := T) (V := ℕ) (n := d) (by simpa using hd)
  exact hC <| iff_true_restrictedGödel_true_restrictedGödel'.mpr <|
    ArithmeticTheory.soundOnHierarchy T _ _
      (Entailment.iff_of_E provable_E_restrictedGödel_restrictedGödel' |>.mp this)
      T.restrictedGödel'_sigmaOne

/- Gödel sentence by restricted provability is provable. -/
theorem provable_restrictedGödel (f : ℕ → ℕ) [𝚺ᴬ₁-Function₁ f via fDef] :
    T ⊢ T.restrictedGödel fDef e :=
  Entailment.iff_of_E provable_E_restrictedGödel_restrictedGödel' |>.mpr <|
    Arithmetic.sigma_one_completeness_iff T.restrictedGödel'_sigmaOne |>.mp <|
      iff_true_restrictedGödel_true_restrictedGödel'.mp <| true_restrictedGödel f

/-- Lower bound of a Gödel number of proof of restricted Gödel sentence is `f e`. -/
theorem lower_bound_gödelNumber_proof_restrictedGödel (f : ℕ → ℕ)
    [𝚺ᴬ₁-Function₁ f via fDef] :
    ∀ b : T.Proof (T.restrictedGödel fDef e), f (ORingStructure.numeral e) ≤ ⌜b⌝ := fun b ↦
  Nat.le_of_not_lt <|
    (imp_not_comm.mp <| (models_restrictedGödel f).mp (true_restrictedGödel f) ⌜b⌝) <|
      proof_of_quote_proof b

end Arithmetic

namespace Arithmetic

theorem two_pow_le_superexp {e : ℕ} (he : 1 ≤ e) : 2 ^ e ≤ Superexp.superexp e := by
  have h1 : iterExp e 1 = 2 ^ e :=
    (iterExp_succ e 0).trans (by rw [iterExp_zero]; exact exp_nat_eq_two_pow e)
  have h2 : Monotone (iterExp e) := monotone_nat_of_le_succ fun y ↦ by
    simpa only [iterExp_succ] using (exponential_exp (iterExp e y)).lt.le
  calc 2 ^ e = iterExp e 1 := h1.symm
    _ ≤ iterExp e e := h2 he
    _ = Superexp.superexp e := (superexp_eq e).symm

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] [T.SoundOnHierarchy 𝚺 1]

theorem provable_restrictedGödel_superexp {e : ℕ} : T ⊢ T.restrictedGödel superexpDef e :=
  provable_restrictedGödel Superexp.superexp

theorem lower_bound_gödelNumber_proof_restrictedGödel_superexp {e : ℕ} :
    ∀ b : T.Proof (T.restrictedGödel superexpDef e), Superexp.superexp e ≤ ⌜b⌝ := by
  simpa [numeral_eq_natCast]
    using lower_bound_gödelNumber_proof_restrictedGödel Superexp.superexp (e := e)

/-- "This sentence cannot be proved by proof whose Gödel number is less than the superexponential
of `10^9`" is provable and length of its proof is larger than the superexponential of `10^9`. -/
example :
    letI e : ℕ := 10 ^ 9
    T ⊢ T.restrictedGödel superexpDef e ∧
      ∀ b : T.Proof (T.restrictedGödel superexpDef e), Superexp.superexp e ≤ ⌜b⌝ :=
  ⟨provable_restrictedGödel_superexp, lower_bound_gödelNumber_proof_restrictedGödel_superexp⟩

end Arithmetic

end FFL.FirstOrder
