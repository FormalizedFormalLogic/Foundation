module

public import Foundation.FirstOrder.Incompleteness.Reflection.Unboundedness

/-!
# A prenex $\Pi_{n+1}$ axiomatization of local $\Sigma_n$ reflection

If `T` contains `𝗜𝚺₁` and `𝗕𝚺 n`, the extension of `T` by local $\Sigma_n$ reflection is
equivalent to an extension of `T` by a $\Sigma_1$-definable set of prenex $\Pi_{n+1}$ sentences.

## References

- [AB05, Section 4.2]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment Bootstrapping

variable (T : ArithmeticTheory) [T.Presentation 𝚺 1] (n : ℕ)

private noncomputable def sigmaReflectionPremise : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. !(isSentence ℒₒᵣ).sigma x ∧ !(isAlternatingPrenex 𝚺 (n + 1)).sigma x ∧ !(provable T) x”

variable {T n}

variable (T n) in
private noncomputable def sigmaReflectionPremiseMatrix : ℬ[<, ℒₒᵣ].Semisentence 2 :=
  (ISigma1.exists_alternatingPrenex_matrix (φ := (sigmaReflectionPremise T n).val) (by simp)).choose

variable (T n) in
private noncomputable def sigmaReflectionFormula : ArithmeticSemisentence 1 :=
  (sigmaReflectionPremise T n).val 🡒 (partialTrue 𝚺 n).val

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma eval_sigmaReflectionFormula (x : V) :
    V ⊧/![x] (sigmaReflectionFormula T n) ↔
      ((ℒₒᵣ).IsSentence x ∧ IsAlternatingPrenex 𝚺 (n + 1) x ∧ Provable T x →
        PartialTrue 𝚺 (n + 1) x) := by
  simp [sigmaReflectionFormula, sigmaReflectionPremise,
    (PartialTrue.sigma_defined (V := V) n).df];

private lemma provable_sigmaReflectionFormula_of_not_code {m : ℕ}
    (h : ∀ φ : ℬ[<, ℒₒᵣ].AlternatingPrenex 𝚺 (n + 1) Empty 0, m ≠ ⌜φ.val⌝) :
    𝗜𝚺₁ ⊢ (sigmaReflectionFormula T n)/[↑m] :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    have hV : V ⊧/![(m : V)] (sigmaReflectionFormula T n) := by
      rw [eval_sigmaReflectionFormula];
      rintro ⟨hm, hpre, -⟩;
      obtain ⟨σ, rfl⟩ := Language.IsSemisentence.sound_natCast (n := 0) (by simpa using hm);
      rw [Sentence.coe_quote_eq_quote] at hpre;
      obtain ⟨φ, rfl⟩ := (isAlternatingPrenex_quote_iff σ).mp hpre;
      exact absurd rfl (h φ);
    simpa [models_iff, numeral_eq_natCast] using hV

private lemma provable_sigmaReflectionFormula_iff
    (φ : ℬ[<, ℒₒᵣ].AlternatingPrenex 𝚺 (n + 1) Empty 0) :
    𝗜𝚺₁ ⊢ (sigmaReflectionFormula T n)/[↑(⌜φ.val⌝ : ℕ)] 🡘
      (T.standardProvability φ.val 🡒 φ.val) :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    have h : V ⊧/![(⌜φ.val⌝ : V)] (sigmaReflectionFormula T n) ↔
        (Provable T (⌜φ.val⌝ : V) → V↓[ℒₒᵣ] ⊧ φ.val) := by
      rw [eval_sigmaReflectionFormula, ← partialTrue_quote_iff φ];
      simp [isAlternatingPrenex_quote_iff, -Bounding.AlternatingPrenex.val_sigmaInv];
    simpa [models_iff, Arithmetic.standardProvability_def, numeral_eq_natCast,
      -Bounding.AlternatingPrenex.val_sigmaInv] using h

variable (T n) in
private noncomputable def sigmaReflectionBody : 𝚺ᴬ_[n + 1].Semisentence 2 := .mkSigma
  “u x. ¬!(sigmaReflectionPremiseMatrix T n).val u x ∨ !(partialTrue 𝚺 n).val x”
  (by simp [(partialTrue 𝚺 n).sigma_prop])

variable (T n) in
private noncomputable def sigmaReflectionFormulaAlternatingPrenex :
    ℬ[<, ℒₒᵣ].AlternatingPrenex 𝚷 (n + 2) Empty 1 :=
  (sigmaReflectionBody T n).sigma_prop.alternatingPrenex.pi

variable (T n) in
private noncomputable def sigmaReflectionTheory : ArithmeticTheory :=
  Set.range fun m : ℕ ↦
    ((sigmaReflectionFormulaAlternatingPrenex T n).val/[↑m] : ArithmeticSentence)

variable [𝗜𝚺₁ ⪯ T] [𝗕𝚺(n + 1) ⪯ T]

private lemma provable_sigmaReflectionFormulaAlternatingPrenex_iff (m : ℕ) :
    T ⊢ (sigmaReflectionFormulaAlternatingPrenex T n).val/[↑m] 🡘
      (sigmaReflectionFormula T n)/[↑m] :=
  complete.{0} T _ fun V _ _ ↦ by
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* T);
    have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1) := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* T);
    have h (x : V) : V ⊧/![x] (sigmaReflectionFormulaAlternatingPrenex T n).val ↔
        V ⊧/![x] (sigmaReflectionFormula T n) := by
      set Q := (sigmaReflectionBody T n).sigma_prop.alternatingPrenex;
      calc
        _ ↔ ∀ u, V ⊧/![u, x] Q.val := by
          simp [sigmaReflectionFormulaAlternatingPrenex, Q, -Bounding.AlternatingPrenex.val_piInv]
        _ ↔ ∀ u, V ⊧/![u, x] (sigmaReflectionBody T n).val := by
          apply forall_congr';
          intro u;
          symm;
          have h := models_of_provable (M := V) inferInstance
            ((sigmaReflectionBody T n).sigma_prop.provable_alternatingPrenex (𝗕𝚺 (n + 1)));
          simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_iff,
            LogicalConnective.Prop.iff_eq] at h;
          apply h;
        _ ↔ _ := by
          have h := models_of_provable (M := V) inferInstance
            (ISigma1.exists_alternatingPrenex_matrix
              (φ := (sigmaReflectionPremise T n).val) (by simp)).choose_spec;
          simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_iff,
            Semiformula.eval_ex, LogicalConnective.Prop.iff_eq] at h;
          simp [sigmaReflectionBody, sigmaReflectionFormula, sigmaReflectionPremiseMatrix, h,
            imp_iff_not_or, forall_or_right];
    simpa [models_iff, numeral_eq_natCast, -Bounding.AlternatingPrenex.val_piInv] using h (m : V)

theorem exists_alternatingPrenex_axiomatization_localReflectionOn_Sigma :
    ∃ (U : ArithmeticTheory) (_ : U.Presentation 𝚺 1),
      (∀ σ ∈ U, ∃ φ : ℬ[<, ℒₒᵣ].AlternatingPrenex 𝚷 (n + 2) Empty 0, σ = φ.val) ∧
      T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 1)] T ≊ T ∪ U := by
  have : (sigmaReflectionTheory T n).RE := .range_subst_numeral _;
  use sigmaReflectionTheory T n, Theory.RE.sigma1_presentation _;
  and_intros;
  · rintro _ ⟨m, rfl⟩;
    exact ⟨
      (sigmaReflectionFormulaAlternatingPrenex T n).rew (Rew.subst ![↑m]),
      (Bounding.AlternatingPrenex.val_rew _ _).symm
    ⟩;
  · set U := sigmaReflectionTheory T n;
    set R := 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 1)] T;
    have hU  : T ⪯ T ∪ U := WeakerThan.ofSubset Set.subset_union_left;
    have hU' : 𝗜𝚺₁ ⪯ T ∪ U := WeakerThan.trans inferInstance hU;
    have hR  : T ⪯ T ∪ R := WeakerThan.ofSubset Set.subset_union_left;
    have hR' : 𝗜𝚺₁ ⪯ T ∪ R := WeakerThan.trans inferInstance hR;
    apply Equiv.antisymm;
    constructor;
    · apply WeakerThan.ofAxm!;
      rintro φ (hφ | ⟨σ, hσ, rfl⟩);
      · exact by_axm <| Set.mem_union_left _ hφ;
      · set φ := Bounding.Hierarchy.alternatingPrenex hσ;
        have he : T ⊢ σ 🡘 φ.val := by
          simpa using Bounding.Hierarchy.provable_alternatingPrenex T hσ;
        have h₁ : T ∪ U ⊢ (sigmaReflectionFormulaAlternatingPrenex T n).val/[↑(⌜φ.val⌝ : ℕ)] :=
          by_axm <| Set.mem_union_right _ ⟨⌜φ.val⌝, rfl⟩;
        cl_prover [h₁,
          provable_sigmaReflectionFormulaAlternatingPrenex_iff (T := T) (n := n) ⌜φ.val⌝,
          provable_sigmaReflectionFormula_iff (T := T) φ, T.standardProvability.ext he, he];
    · apply WeakerThan.ofAxm!;
      rintro φ (hφ | ⟨m, rfl⟩);
      · exact by_axm <| Set.mem_union_left _ hφ;
      · have h : T ∪ R ⊢ (sigmaReflectionFormula T n)/[↑m] := by
          by_cases hm : ∃ φ : ℬ[<, ℒₒᵣ].AlternatingPrenex 𝚺 (n + 1) Empty 0, m = ⌜φ.val⌝;
          · obtain ⟨φ, rfl⟩ := hm;
            have h : T ∪ R ⊢ T.standardProvability φ.val 🡒 φ.val :=
              by_axm <| Set.mem_union_right _
                ⟨φ.val, Bounding.AlternatingPrenex.val_hierarchy, rfl⟩;
            cl_prover [h, provable_sigmaReflectionFormula_iff (T := T) φ];
          · exact hR'.pbl <| provable_sigmaReflectionFormula_of_not_code fun φ e ↦ hm ⟨φ, e⟩;
        cl_prover [h, provable_sigmaReflectionFormulaAlternatingPrenex_iff (T := T) (n := n) m];

end FFL.FirstOrder.Arithmetic
