module

public import Foundation.FirstOrder.Syntax.Classical.PrimrecCoding
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1
public import Foundation.FirstOrder.Incompleteness.Church
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Nat.Log

/-!
# Ehrenfeucht–Mycielski speedup theorem

`Theory.minProof T σ` measures proof size by the least Gödel code of a `T.Proof σ`,
with value `0` for unprovable sentences. This measure uses Foundation's coding of LK derivations.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped FFL.FirstOrder.Arithmetic.IsMultiset

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable
  {L : Language} [L.DecidableEq] [L.Encodable] [L.LORDefinable]
  {T : Theory L} [T.Δ₁] {σ : Sentence L}

noncomputable def _root_.FFL.FirstOrder.Theory.minProof
    (T : Theory L) [T.Δ₁] (σ : Sentence L) : ℕ :=
  sInf (Set.range fun d : T.Proof σ ↦ (⌜d⌝ : ℕ))

@[grind →]
lemma proof_minProof (h : T ⊢ σ) : Proof T (T.minProof σ) ⌜σ⌝ := by
  obtain ⟨d, hd⟩ : T.minProof σ ∈ Set.range (fun d : T.Proof σ ↦ (⌜d⌝ : ℕ)) :=
    Nat.sInf_mem ⟨_, Set.mem_range_self h.some⟩
  exact hd ▸ proof_of_quote_proof d

@[grind →]
lemma minProof_eq_zero_of_unprovable (h : T ⊬ σ) : T.minProof σ = 0 := by
  have : IsEmpty (T.Proof σ) := not_nonempty_iff.mp h
  simp [Theory.minProof, Set.range_eq_empty_iff.mpr this]

@[grind ←]
lemma minProof_le (d : T.Proof σ) : T.minProof σ ≤ ⌜d⌝ :=
  Nat.sInf_le (Set.mem_range_self d)

open Encodable

variable {α : Type*} [Primcodable α] {F : α → Sentence L}

omit [L.DecidableEq] in
lemma computablePred_proof : ComputablePred fun p : ℕ × ℕ ↦ Proof T p.1 p.2 := by
  apply ComputablePred.computable_of_manyOneReducible (q := fun n : ℕ => Proof T (π₁ n) (π₂ n));
  · use (fun p => Nat.pair p.1 p.2);
    and_intros;
    · exact Primrec₂.natPair.to_comp;
    · simp [←nat_pair_eq];
  · apply computablePred_iff_delta1.mpr;
    definability;


omit [L.DecidableEq] in
lemma computablePred_bddExists_proof [L.Primcodable] (hF : Computable F) {bd : α → ℕ}
    (hbd : Computable bd) :
  ComputablePred fun a ↦ ∃ d ≤ bd a, Proof T d ⌜F a⌝ := by
  apply ComputablePred.computable_of_manyOneReducible
    (q := fun n : ℕ ↦ ∃ d ≤ π₁ n, Proof T d (π₂ n));
  · use fun a => Nat.pair (bd a) (encode (F a));
    and_intros;
    · exact Computable₂.comp Primrec₂.natPair.to_comp hbd (Computable.encode.comp hF);
    · simp [←nat_pair_eq, Sentence.quote_eq_encode_nat];
  · exact computablePred_iff_delta1.mpr <|
      (Bounding.HierarchySymbol.Definable.arithmetic_bexs_ble (ℌ := 𝚫ᴬ₁)
        (f := fun v : Fin 1 → ℕ ↦ π₁ (v 0))
        (P := fun v x ↦ Proof T x (π₂ (v 0))) (by simp) (by definability)).of_iff <| fun v ↦
          exists_congr fun d ↦ and_congr_left' (by simp only [Arithmetic.le_def]; omega)

lemma computablePred_provable_of_minProof_le [L.Primcodable] (hF : Computable F) {bd : α → ℕ}
  (hbd : Computable bd) (hb : ∀ a, T ⊢ F a → T.minProof (F a) ≤ bd a) :
  ComputablePred fun a ↦ T ⊢ F a := by
  apply ComputablePred.of_eq (computablePred_bddExists_proof (T := T) hF hbd);
  intro a;
  have hp : ∀ d, Proof T d ⌜F a⌝ → T ⊢ F a := fun d hd ↦ provable_iff_provable.mp ⟨d, hd⟩;
  grind;

private def speedupProof (T : Theory L) (σ π : Sentence L) :
    (insert σ T).Proof (σ ⋎ π) where
  axioms := ⦃σ⦄
  axioms_mem := by simp
  derivation :=
    let d₁ : ⊢ᴸᴷ¹ ⦃(σ : Proposition L), ∼(σ : Proposition L)⦄ + ⦃(π : Proposition L)⦄ :=
      (LK.Derivation.eta (σ : Proposition L)).weakening (φ := (π : Proposition L))
    let d₂ : ⊢ᴸᴷ¹ ⦃∼(σ : Proposition L)⦄ + ⦃(σ : Proposition L), (π : Proposition L)⦄ :=
      d₁.cast (by abel)
    (LK.Derivation.or d₂).cast (by simp [Multiset.tilde_def, add_comm])

/-- The Ehrenfeucht–Mycielski speedup theorem.

- [EM71] -/
theorem ehrenfeucht_mycielski_speedup [L.Primcodable]
    (hU : ¬ComputablePred (· ∈ (insert (∼σ) T).theory)) (f : ℕ → ℕ) (hf : Computable f) :
    ∃ π : Sentence L, T ⊢ π ∧ f ((insert σ T).minProof π) < T.minProof π := by
  contrapose! hU;
  let a : ℕ := ⦃(⌜σ⌝ : ℕ)⦄ₘ
  let ns : ℕ := ⦃(⌜∼(σ : Proposition L)⌝ : ℕ)⦄ₘ
  let e : ℕ := ⌜(⦃(σ : Proposition L), ∼(σ : Proposition L)⦄ : LK.Sequent L)⌝
  let c : ℕ := ⌜LK.Derivation.eta (σ : Proposition L)⌝
  have hc : Computable fun p : ℕ ↦ ⟪a, orRule ns (⌜σ⌝ : ℕ) p (wkRule e p c)⟫ :=
    computable_iff_sigma1.mpr (by definability);
  have hq : Computable fun π ↦ (⌜speedupProof T σ π⌝ : ℕ) :=
    (hc.comp Sentence.primrec_quote_natCast.to_comp).of_eq fun π ↦ by
      simp [speedupProof, quote_proof_def, LK.Derivation.quote_or, LK.Derivation.quote_weakening,
        Sentence.quote_def, a, ns, e, c];
  have hi (π : Sentence L) : insert (∼σ) T ⊢ π ↔ T ⊢ σ ⋎ π :=
    Entailment.deduction_iff.trans ⟨fun h ↦ by cl_prover [h], fun h ↦ by cl_prover [h]⟩;
  apply ComputablePred.of_eq ?_ fun π ↦ (hi π).symm;
  exact computablePred_provable_of_minProof_le
    (Semiformula.primrec₂_or.comp (Primrec.const σ) Primrec.id).to_comp
    ((Nat.computable_boundedMax hf).comp hq)
    fun π hπ ↦ (hU (σ ⋎ π) hπ).trans (Nat.le_boundedMax (minProof_le (speedupProof T σ π)));

section Arithmetic

variable {T : ArithmeticTheory} [T.Δ₁] [𝗥₀ ⪯ T] {σ : ArithmeticSentence}

open FFL.Entailment in
theorem ehrenfeucht_mycielski_speedup_arithmetic (hσ : T ⊬ σ) (f : ℕ → ℕ) (hf : Computable f) :
  ∃ π : ArithmeticSentence, T ⊢ π ∧ f ((insert σ T).minProof π) < T.minProof π :=
  have : 𝗥₀ ⪯ (insert (∼σ) T) :=
    WeakerThan.trans ‹𝗥₀ ⪯ T› (Axiomatized.le_of_subset (Set.subset_insert _ T));
  have : Consistent (insert (∼σ) T) := unprovable_iff_consistent_adjoin.mp hσ;
  ehrenfeucht_mycielski_speedup (fun h ↦ R0.undecidable_of_consistent _ ⟨h⟩) f hf

example (hσ : T ⊬ σ) :
  ∃ π : ArithmeticSentence, T ⊢ π ∧ (insert σ T).minProof π < Nat.log 2 (T.minProof π) := by
  obtain ⟨π, hπ, hlt⟩ := ehrenfeucht_mycielski_speedup_arithmetic hσ (fun x ↦ 2 ^ (x + 1)) <|
    Primrec₂.unpaired'.1 Nat.Primrec.pow |>.comp (Primrec.const 2) Primrec.succ |>.to_comp;
  exact ⟨π, hπ, Nat.le_log_iff_pow_le (by grind) (by grind) |>.mpr (by omega)⟩

end Arithmetic

end FFL.FirstOrder.Arithmetic.Bootstrapping
