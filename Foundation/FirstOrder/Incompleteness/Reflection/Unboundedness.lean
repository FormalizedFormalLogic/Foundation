module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.General
public import Foundation.FirstOrder.Incompleteness.Reflection.Local

/-!
# Unboundedness of local reflection

No consistent extension of `T` by a $\Sigma_1$-definable set of prenex `Γ (n + 1)` sentences
proves the local reflection of `T` on `Γ.alt (n + 1)` sentences.

## References

- [Lin97, Theorem 4.3, Corollary 4.2]
- [AB05, Theorem 23, Remark 24]
-/

@[expose] public section

open scoped FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment Bootstrapping

variable {T U Y : ArithmeticTheory} [T.Numeration] [U.Numeration] [Y.Numeration]
variable {n : ℕ} {Γ : Polarity}

section truncatedTruth

/-- `T` proves that the sentence coded by `p` implies some axiom of `Y`, where the axiom, its
witness and the proof are all coded below `b`. -/
private def ProvesAxiomBelow {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (T Y : ArithmeticTheory) [T.Numeration] [Y.Numeration] (p b : V) : Prop :=
  ∃ z < b, ∃ v < b, ∃ u < b,
    (ℒₒᵣ).IsSentence z ∧ Y.IsAxiomWitness v z ∧ Proof T u (imp ℒₒᵣ p z)

variable (T U Y n)

private noncomputable def provesAxiomBelow : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma “p b. ∃ z < b, ∃ v < b, ∃ u < b, !(isSentence ℒₒᵣ).sigma z ∧ !Y.axiomMatrix v z ∧
    ∃ q, !(impGraph ℒₒᵣ) q p z ∧ !(proof T).sigma u q”)
  (.mkPi “p b. ∃ z < b, ∃ v < b, ∃ u < b, !(isSentence ℒₒᵣ).pi z ∧ !Y.axiomMatrix v z ∧
    ∀ q, !(impGraph ℒₒᵣ) q p z → !(proof T).pi u q”)

private noncomputable def truncatedTruthFormula : Polarity → ArithmeticSemisentence 1
  | 𝚷 => “p. ∀ b, ∀ y < b, ∀ w < b, (!(isSentence ℒₒᵣ).sigma.val y ∧ !U.axiomMatrix.val w y ∧
      ¬!(provesAxiomBelow T Y).pi.val p b) → !(partialTrue 𝚷 n).val y”
  | 𝚺 => “p. ∃ b, !(provesAxiomBelow T Y).sigma.val p b ∧ ∀ y < b, ∀ w < b,
      (!(isSentence ℒₒᵣ).pi.val y ∧ !U.axiomMatrix.val w y) → !(partialTrue 𝚺 n).val y”

private noncomputable def truncatedTruthSentence (Γ : Polarity) : ArithmeticSentence :=
  (truncatedTruthFormula T U Y n Γ)/[⌜fixedpoint (truncatedTruthFormula T U Y n Γ)⌝]

end truncatedTruth

section

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private instance ProvesAxiomBelow.defined :
    𝚫ᴬ₁-Relation[V] ProvesAxiomBelow T Y via provesAxiomBelow T Y := .mk <| by
  constructor;
  · intro v;
    simp [provesAxiomBelow, Bounding.HierarchySymbol.Semiformula.val_sigma];
  · intro v;
    simp [provesAxiomBelow, ProvesAxiomBelow, Bounding.HierarchySymbol.Semiformula.val_sigma];

private lemma ProvesAxiomBelow.mono {p b c : V} (hbc : b ≤ c) :
    ProvesAxiomBelow T Y p b → ProvesAxiomBelow T Y p c := by
  rintro ⟨z, hz, v, hv, u, hu, h⟩;
  exact ⟨z, hz.trans_le hbc, v, hv.trans_le hbc, u, hu.trans_le hbc, h⟩;

lemma exists_mem_quote_eq_of_isAxiomWitness_natCast {w m : ℕ} (hm : (ℒₒᵣ).IsSentence (m : V))
    (hw : U.IsAxiomWitness (w : V) m) : ∃ σ ∈ U, (⌜σ⌝ : ℕ) = m := by
  obtain ⟨σ, rfl⟩ := Language.IsSemisentence.sound_natCast (n := 0) (by simpa using hm);
  exact ⟨σ, Theory.quote_mem_axiomClass_iff.mp <| Theory.mem_axiomClass_iff.mpr
    ⟨w, Theory.isAxiomWitness_natCast_iff.mp hw⟩, rfl⟩;

private lemma quote_imply_eq_imp (σ ψ : ArithmeticSentence) :
    (⌜σ 🡒 ψ⌝ : V) = imp ℒₒᵣ ⌜σ⌝ ⌜ψ⌝ := by
  simp [Sentence.quote_eq];

private lemma partialTrue_of_isAxiomWitness_of_lt_natCast (hU : V↓[ℒₒᵣ] ⊧* U)
    (hΓ : ∀ σ ∈ U, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ (n + 1) σ) {N : ℕ} {y w : V}
    (hyN : y < N) (hwN : w < N) (hy : (ℒₒᵣ).IsSentence y) (hw : U.IsAxiomWitness w y) :
    PartialTrue Γ (n + 1) y := by
  obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat hyN;
  obtain ⟨k, rfl⟩ := eq_nat_of_lt_nat hwN;
  obtain ⟨σ, hσ, rfl⟩ := exists_mem_quote_eq_of_isAxiomWitness_natCast hy hw;
  obtain ⟨φ, rfl⟩ := hΓ σ hσ;
  simpa only [Sentence.coe_quote_eq_quote] using (partialTrue_quote_iff φ).mpr (hU.models_set hσ);

private lemma exists_provesAxiomBelow_natCast {σ ψ : ArithmeticSentence} (hψ : ψ ∈ Y)
    (h : T ⊢ σ 🡒 ψ) : ∃ N : ℕ, ProvesAxiomBelow T Y (⌜σ⌝ : V) N := by
  obtain ⟨d⟩ := h;
  use max (max ⌜ψ⌝ (Theory.axiomWitness ψ hψ)) ⌜d⌝ + 1;
  use ⌜ψ⌝, by rw [← Sentence.coe_quote_eq_quote]; simp;
  use Theory.axiomWitness ψ hψ, Nat.cast_lt.mpr (by grind);
  use ((⌜d⌝ : ℕ) : V), Nat.cast_lt.mpr (by grind);
  simp [Theory.isAxiomWitness_axiomWitness, ← quote_imply_eq_imp, coe_quote_proof_eq];

private lemma ProvesAxiomBelow.exists_provable {σ : ArithmeticSentence} {N : ℕ}
    (h : ProvesAxiomBelow T Y (⌜σ⌝ : V) N) : ∃ ψ ∈ Y, T ⊢ σ 🡒 ψ := by
  obtain ⟨z, hz, v, hv, u, hu, hzs, hvz, hp⟩ := h;
  obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat hz;
  obtain ⟨k, rfl⟩ := eq_nat_of_lt_nat hv;
  obtain ⟨j, rfl⟩ := eq_nat_of_lt_nat hu;
  obtain ⟨ψ, hψ, rfl⟩ := exists_mem_quote_eq_of_isAxiomWitness_natCast hzs hvz;
  exact ⟨ψ, hψ, provable_of_standard_proof (V := V) <| by
    rwa [quote_imply_eq_imp, ← Sentence.coe_quote_eq_quote ψ]⟩;

private lemma models_truncatedTruthSentence_iff :
    V↓[ℒₒᵣ] ⊧ truncatedTruthSentence T U Y n Γ ↔
      V ⊧/![(⌜fixedpoint (truncatedTruthFormula T U Y n Γ)⌝ : V)]
        (truncatedTruthFormula T U Y n Γ) := by
  simp [truncatedTruthSentence, models_iff];

private lemma models_truncatedTruthSentence_pi_iff :
    V↓[ℒₒᵣ] ⊧ truncatedTruthSentence T U Y n 𝚷 ↔
      ∀ b : V, ∀ y < b, ∀ w < b, (ℒₒᵣ).IsSentence y → U.IsAxiomWitness w y →
        ¬ProvesAxiomBelow T Y ⌜fixedpoint (truncatedTruthFormula T U Y n 𝚷)⌝ b →
          PartialTrue 𝚷 (n + 1) y := by
  apply models_truncatedTruthSentence_iff.trans;
  simp [truncatedTruthFormula, Bounding.HierarchySymbol.Semiformula.val_sigma,
    (ProvesAxiomBelow.defined (T := T) (Y := Y) (V := V)).proper.iff',
    (PartialTrue.pi_defined (V := V) n).df];

private lemma models_truncatedTruthSentence_sigma_iff :
    V↓[ℒₒᵣ] ⊧ truncatedTruthSentence T U Y n 𝚺 ↔
      ∃ b : V, ProvesAxiomBelow T Y ⌜fixedpoint (truncatedTruthFormula T U Y n 𝚺)⌝ b ∧
        ∀ y < b, ∀ w < b, (ℒₒᵣ).IsSentence y → U.IsAxiomWitness w y →
          PartialTrue 𝚺 (n + 1) y := by
  apply models_truncatedTruthSentence_iff.trans;
  simp [truncatedTruthFormula, Bounding.HierarchySymbol.Semiformula.val_sigma,
    (PartialTrue.sigma_defined (V := V) n).df];

end

private lemma hierarchy_truncatedTruthSentence :
    ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 1) (truncatedTruthSentence T U Y n Γ) := by
  have h : 1 ≤ n + 1 := Nat.le_add_left 1 n;
  suffices ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 1) (truncatedTruthFormula T U Y n Γ) by
    simpa [truncatedTruthSentence];
  cases Γ with
  | sigma =>
    simpa [truncatedTruthFormula, (provesAxiomBelow T Y).sigma.sigma_prop.mono h,
      (isSentence ℒₒᵣ).pi.pi_prop.mono h] using (partialTrue 𝚺 n).sigma_prop;
  | pi =>
    simpa [truncatedTruthFormula, (provesAxiomBelow T Y).pi.pi_prop.mono h,
      (isSentence ℒₒᵣ).sigma.sigma_prop.mono h] using (partialTrue 𝚷 n).pi_prop;

variable [𝗜𝚺₁ ⪯ T]

private lemma truncatedTruthSentence_imp_iff_fixedpoint_imp {ψ : ArithmeticSentence} :
    T ⊢ truncatedTruthSentence T U Y n Γ 🡒 ψ ↔
      T ⊢ fixedpoint (truncatedTruthFormula T U Y n Γ) 🡒 ψ := by
  have e : T ⊢ fixedpoint (truncatedTruthFormula T U Y n Γ) 🡘 truncatedTruthSentence T U Y n Γ :=
    WeakerThan.pbl (𝓢 := 𝗜𝚺₁) (diagonal _);
  exact ⟨C_trans (K_left e), C_trans (K_right e)⟩;

private lemma provable_union_of_truncatedTruthSentence_imp
    (hΓ : ∀ σ ∈ U, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ (n + 1) σ) {ψ : ArithmeticSentence}
    (hψ : ψ ∈ Y) (h : T ⊢ truncatedTruthSentence T U Y n Γ 🡒 ψ) : T ∪ U ⊢ ψ := by
  have hθ : T ∪ U ⊢ truncatedTruthSentence T U Y n Γ := by
    apply Arithmetic.complete.{0};
    intro M _ _;
    have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory M 𝗜𝚺₁ (T ∪ U) inferInstance;
    have hU : M↓[ℒₒᵣ] ⊧* U := .of_subset' (Set.subset_union_right (s := T));
    obtain ⟨N, hN⟩ := exists_provesAxiomBelow_natCast (V := M) hψ
      (truncatedTruthSentence_imp_iff_fixedpoint_imp.mp h);
    cases Γ with
    | sigma =>
      exact models_truncatedTruthSentence_sigma_iff.mpr ⟨N, hN, fun y hy w hw ↦
        partialTrue_of_isAxiomWitness_of_lt_natCast hU hΓ hy hw⟩;
    | pi =>
      apply models_truncatedTruthSentence_pi_iff.mpr;
      intro b y hy w hw hys hwy hb;
      have hbN : b ≤ N := le_of_not_ge fun hNb ↦ hb (hN.mono hNb);
      exact partialTrue_of_isAxiomWitness_of_lt_natCast hU hΓ
        (hy.trans_le hbN) (hw.trans_le hbN) hys hwy;
  exact (WeakerThan.ofSubset Set.subset_union_left).pbl h ⨀ hθ;

private lemma truncatedTruthSentence_imp_of_mem
    (hΓ : ∀ σ ∈ U, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ (n + 1) σ)
    (hY : ∀ ψ ∈ Y, T ⊬ truncatedTruthSentence T U Y n Γ 🡒 ψ) {σ : ArithmeticSentence}
    (hσ : σ ∈ U) : 𝗜𝚺₁ ⊢ truncatedTruthSentence T U Y n Γ 🡒 σ := by
  obtain ⟨φ, rfl⟩ := hΓ σ hσ;
  apply Arithmetic.complete.{0};
  intro M _ _;
  apply Semantics.Imp.models_imply.mpr;
  intro hθ;
  apply (partialTrue_quote_iff φ).mp;
  set N : ℕ := max ⌜φ.val⌝ (Theory.axiomWitness φ.val hσ) + 1;
  have hφ : (⌜φ.val⌝ : M) < N := by
    rw [← Sentence.coe_quote_eq_quote];
    simp [N];
  have hw : (Theory.axiomWitness φ.val hσ : M) < N := by simp [N];
  have hN : ¬ProvesAxiomBelow T Y (⌜fixedpoint (truncatedTruthFormula T U Y n Γ)⌝ : M) N := by
    intro h;
    obtain ⟨ψ, hψ, h⟩ := h.exists_provable;
    exact hY ψ hψ (truncatedTruthSentence_imp_iff_fixedpoint_imp.mpr h);
  cases Γ with
  | sigma =>
    obtain ⟨b, hb, h⟩ := models_truncatedTruthSentence_sigma_iff.mp hθ;
    have hNb : (N : M) ≤ b := le_of_not_ge fun hbN ↦ hN (hb.mono hbN);
    exact h _ (hφ.trans_le hNb) _ (hw.trans_le hNb) (.quote _)
      (Theory.isAxiomWitness_axiomWitness hσ);
  | pi =>
    exact models_truncatedTruthSentence_pi_iff.mp hθ N _ hφ _ hw (.quote _)
      (Theory.isAxiomWitness_axiomWitness hσ) hN;

end

variable {U U' Y : ArithmeticTheory} [U'.Numeration] [Y.Numeration] [𝗜𝚺₁ ⪯ T]

/-- - [Lin97, Theorem 4.3] -/
theorem exists_sentence_weakerThan_of_unprovable
    (hΓ : ∀ σ ∈ U', ℬ[<, ℒₒᵣ].PrenexHierarchy Γ (n + 1) σ) (e : T ∪ U ≊ T ∪ U')
    (hY : ∀ ψ ∈ Y, T ∪ U ⊬ ψ) :
    ∃ θ : ArithmeticSentence, ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 1) θ ∧
      T ∪ U ⪯ insert θ T ∧ ∀ ψ ∈ Y, insert θ T ⊬ ψ := by
  have hY' : ∀ ψ ∈ Y, T ⊬ truncatedTruthSentence T U' Y n Γ 🡒 ψ := fun ψ hψ h ↦
    hY ψ hψ <| e.symm.le.pbl <| provable_union_of_truncatedTruthSentence_imp hΓ hψ h;
  have hT : T ⪯ insert (truncatedTruthSentence T U' Y n Γ) T :=
    WeakerThan.ofSubset (Set.subset_insert _ _);
  use truncatedTruthSentence T U' Y n Γ;
  and_intros;
  · exact hierarchy_truncatedTruthSentence;
  · apply e.le.trans;
    apply WeakerThan.ofAxm!;
    rintro φ (hφ | hφ);
    · exact by_axm (Set.mem_insert_of_mem _ hφ);
    · exact hT.pbl (WeakerThan.pbl (truncatedTruthSentence_imp_of_mem hΓ hY' hφ)) ⨀
        by_axm (Set.mem_insert _ _);
  · intro ψ hψ;
    simpa [Set.cons_eq] using deduction_iff.not.mpr (hY' ψ hψ);

theorem inconsistent_of_provable_localReflectionOn_union
    (hΓ : ∀ σ ∈ U', ℬ[<, ℒₒᵣ].PrenexHierarchy Γ (n + 1) σ) (e : T ∪ U ≊ T ∪ U')
    (h : T ∪ U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ.alt (n + 1)] T) : Inconsistent (T ∪ U) := by
  by_contra hC;
  obtain ⟨θ, hθ, hle, hcon⟩ := exists_sentence_weakerThan_of_unprovable (Y := {⊥}) hΓ e <| by
    simpa [consistent_iff_unprovable_bot] using hC;
  apply hcon ⊥ rfl;
  apply inconsistent_iff_provable_bot.mp;
  apply T.standardProvability.inconsistent_of_provable_localReflectionOn_insert
    (fun _ hσ ↦ by simpa using hσ) hθ fun hσ ↦ hle.pbl (h hσ);

theorem not_provable_localReflectionOn_union
    (hΓ : ∀ σ ∈ U', ℬ[<, ℒₒᵣ].PrenexHierarchy Γ (n + 1) σ) (e : T ∪ U ≊ T ∪ U')
    (hC : Consistent (T ∪ U)) :
    ¬T ∪ U ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ.alt (n + 1)] T :=
  fun h ↦ (inconsistent_of_provable_localReflectionOn_union hΓ e h).not_con hC

end FFL.FirstOrder.Arithmetic
