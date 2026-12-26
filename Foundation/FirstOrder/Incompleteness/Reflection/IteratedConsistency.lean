module

public import Foundation.FirstOrder.Incompleteness.Reflection.Local
public import Foundation.FirstOrder.Incompleteness.ProvabilityAbstraction.Height

/-!
# A prenex $\Pi_1$ axiomatization of $T_\omega$

`T.Conω` is the set of all iterated consistency statements $\neg\Box_T^n\bot$. The extension
$T_\omega$ = `T ∪ T.Conω` is equivalent to an extension of `T` by a $\Sigma_1$-definable set of
prenex $\Pi_1$ sentences.

## References

- [AB05, Section 4.1]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment Bootstrapping Bootstrapping.Arithmetic

variable (T : ArithmeticTheory) [T.Presentation 𝚺 1]

noncomputable abbrev _root_.FFL.FirstOrder.Theory.Conω : ArithmeticTheory :=
  Set.range T.standardProvability.conItr

private noncomputable def notProvableIterateBot : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “x. ∀ y, !substNumeralItrDef y !!(⌜(provable T).val⌝) !!(⌜(⊥ : ArithmeticSentence)⌝) x →
    ¬!(provable T) y”

variable {T}

variable (T) in
private noncomputable def notProvableIterateBotMatrix : ℬ[<, ℒₒᵣ].Semisentence 2 :=
  (ISigma1.exists_alternatingPrenex_matrix_pi (φ := (notProvableIterateBot T).val) (by simp)).choose

variable (T) in
private noncomputable def notProvableIterateBotAlternatingPrenex :
    ℬ[<, ℒₒᵣ].AlternatingPrenex 𝚷 1 Empty 1 :=
  ⟨notProvableIterateBotMatrix T⟩

private lemma val_notProvableIterateBotAlternatingPrenex :
    (notProvableIterateBotAlternatingPrenex T).val = ∀¹ (notProvableIterateBotMatrix T).val :=
  rfl

private lemma provable_notProvableIterateBotAlternatingPrenex_iff (n : ℕ) :
    𝗜𝚺₁ ⊢ (notProvableIterateBotAlternatingPrenex T).val/[↑n] 🡘
      T.standardProvability.conItr (n + 1) :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    have hm := models_of_provable (M := V) inferInstance
      (ISigma1.exists_alternatingPrenex_matrix_pi
        (φ := (notProvableIterateBot T).val) (by simp)).choose_spec
    simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_iff,
      LogicalConnective.Prop.iff_eq] at hm
    have e : substNumeralItr (⌜(provable T).val⌝ : V) ⌜(⊥ : ArithmeticSentence)⌝ (n : V) =
        ⌜T.standardProvability^[n] ⊥⌝ :=
      substNumeralItr_quote _ _ n
    have h : V ⊧/![(n : V)] (notProvableIterateBotAlternatingPrenex T).val ↔
        ¬Provable T (⌜T.standardProvability^[n] ⊥⌝ : V) := by
      rw [val_notProvableIterateBotAlternatingPrenex, ← e]
      simpa [notProvableIterateBotMatrix, notProvableIterateBot] using (hm ![(n : V)]).symm
    simpa [models_iff, ProvabilityAbstraction.Provability.conItr, Function.iterate_succ_apply',
      Arithmetic.standardProvability_def, numeral_eq_natCast,
      -Bounding.AlternatingPrenex.val_piInv] using h

variable (T) in
private noncomputable def notProvableIterateBotTheory : ArithmeticTheory :=
  Set.range fun n : ℕ ↦ ((notProvableIterateBotAlternatingPrenex T).val/[↑n] : ArithmeticSentence)

variable [𝗜𝚺₁ ⪯ T]

theorem exists_alternatingPrenex_axiomatization_turingOmega :
    ∃ (U : ArithmeticTheory) (_ : U.Presentation 𝚺 1),
      (∀ σ ∈ U, ∃ φ : ℬ[<, ℒₒᵣ].AlternatingPrenex 𝚷 1 Empty 0, σ = φ.val) ∧
      T ∪ T.Conω ≊ T ∪ U := by
  have : (notProvableIterateBotTheory T).RE := .range_subst_numeral _;
  use notProvableIterateBotTheory T, Theory.RE.sigma1_presentation _;
  and_intros;
  · rintro _ ⟨n, rfl⟩;
    exact ⟨(notProvableIterateBotAlternatingPrenex T).rew (Rew.subst ![↑n]),
      (Bounding.AlternatingPrenex.val_rew _ _).symm⟩;
  · apply Equiv.antisymm;
    constructor;
    · apply WeakerThan.ofAxm!;
      rintro σ (hσ | ⟨_ | n, rfl⟩);
      · exact by_axm <| Set.mem_union_left _ hσ;
      · simp [ProvabilityAbstraction.Provability.conItr];
      · have h₁ : T ∪ notProvableIterateBotTheory T ⊢
            (notProvableIterateBotAlternatingPrenex T).val/[↑n] :=
          by_axm <| Set.mem_union_right _ ⟨n, rfl⟩;
        exact (K_left <| WeakerThan.pbl <|
          provable_notProvableIterateBotAlternatingPrenex_iff n) ⨀ h₁;
    · apply WeakerThan.ofAxm!;
      rintro σ (hσ | ⟨n, rfl⟩);
      · exact by_axm <| Set.mem_union_left _ hσ;
      · have h₁ : T ∪ T.Conω ⊢ T.standardProvability.conItr (n + 1) :=
          by_axm <| Set.mem_union_right _ ⟨n + 1, rfl⟩;
        exact (K_right <| WeakerThan.pbl <|
          provable_notProvableIterateBotAlternatingPrenex_iff n) ⨀ h₁;

end FFL.FirstOrder.Arithmetic
