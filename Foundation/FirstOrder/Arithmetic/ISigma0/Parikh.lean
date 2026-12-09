module

public import Foundation.FirstOrder.Arithmetic.Model.Basic
public import Foundation.FirstOrder.Tarski.ConstantExtension

/-!
# Parikh's theorem

An `𝗜𝚺₀`-provable $\Pi_2$ sentence with a $\Delta_0$ matrix is provable with the existential
quantifier bounded by a term.

## References

- [HP98]
- [Bus98]
-/

@[expose] public section

namespace FFL.FirstOrder

namespace Arithmetic

open Semiformula
open _root_.FFL.Entailment
open Semantics (modelsSet_iff)

universe u

variable {k : ℕ}

section

def dominatingTerm (k : ℕ) : ℕ → ClosedSemiterm ℒₒᵣ k
  | 0 => ‘0’
  | n + 1 => ‘!!(dominatingTerm k n) + !!((Encodable.decode n).getD ‘0’)’

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

lemma valb_le_valb_dominatingTerm {n : ℕ} {t : ClosedSemiterm ℒₒᵣ k}
  (ht : Encodable.encode t < n) (e : Fin k → M)
  : t.valb e ≤ (dominatingTerm k n).valb e := by
  induction n with
  | zero => simp at ht
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
    · exact le_trans (ih h) (by simp [dominatingTerm])
    · have : (Encodable.decode n : Option (ClosedSemiterm ℒₒᵣ k)) = some t :=
        h ▸ Encodable.encodek t
      simp [dominatingTerm, this]

end

section

variable {T : Theory (Language.addConst ℒₒᵣ (Fin k))} [𝗘𝗤 (Language.addConst ℒₒᵣ (Fin k)) ⪯ T]
  (sat : Semantics.Satisfiable (Tarski.Struc (Language.addConst ℒₒᵣ (Fin k))) T)

noncomputable def cstVal (i : Fin k) : ModelOfSatEq sat := Semiterm.valb ![] (cst (L := ℒₒᵣ) i)

lemma reduct_eq :
    (ModelOfSatEq.struc sat).lMap (Language.Hom.addConst ℒₒᵣ (Fin k)) =
      standardModel (ModelOfSatEq sat) :=
  letI s : Tarski.Structure ℒₒᵣ (ModelOfSatEq sat) :=
    (ModelOfSatEq.struc sat).lMap (Language.Hom.addConst ℒₒᵣ (Fin k))
  have : Tarski.Structure.Zero ℒₒᵣ (ModelOfSatEq sat) := ⟨rfl⟩
  have : Tarski.Structure.One ℒₒᵣ (ModelOfSatEq sat) := ⟨rfl⟩
  have : Tarski.Structure.Add ℒₒᵣ (ModelOfSatEq sat) := ⟨fun _ _ ↦ rfl⟩
  have : Tarski.Structure.Mul ℒₒᵣ (ModelOfSatEq sat) := ⟨fun _ _ ↦ rfl⟩
  have : Tarski.Structure.Eq ℒₒᵣ (ModelOfSatEq sat) := ⟨fun _ _ ↦ by
    simp [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq, Matrix.fun_eq_vec_two]⟩
  have : Tarski.Structure.LT ℒₒᵣ (ModelOfSatEq sat) := ⟨fun _ _ ↦ iff_of_eq rfl⟩
  standardModel_unique _ _

lemma models_lift_iff (φ : ArithmeticSemisentence k) :
    (ModelOfSatEq sat)↓[Language.addConst ℒₒᵣ (Fin k)] ⊧ lift φ ↔ φ.Evalb (cstVal sat) := by
  simp only [lift, models_iff, Realize, eval_substs, eval_lMap]
  rw [reduct_eq]
  exact Iff.rfl

lemma models_of_lMap_image_subset {U : ArithmeticTheory}
    (h : Semiformula.lMap (Language.Hom.addConst ℒₒᵣ (Fin k)) '' U ⊆ T) :
    (ModelOfSatEq sat)↓[ℒₒᵣ] ⊧* U := ⟨fun _ hσ ↦
  reduct_eq sat ▸ models_lMap.mp
    ((ModelOfSatEq.models sat).models _ (h (Set.mem_image_of_mem _ hσ)))⟩

end

section termCut

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

private def termCut (c : Fin k → M) : ClosedCut M where
  carrier := {x | ∃ t : ClosedSemiterm ℒₒᵣ k, x ≤ t.valb c}
  succ_mem := fun ⟨t, ht⟩ ↦ ⟨‘!!t + 1’, by simpa using add_le_add_right ht 1⟩
  mem_of_lt := fun hab ⟨t, ht⟩ ↦ ⟨t, le_trans hab.le ht⟩
  zero_mem := ⟨‘0’, by simp⟩
  one_mem := ⟨‘1’, by simp⟩
  add_mem := fun ⟨s, hs⟩ ⟨t, ht⟩ ↦ ⟨‘!!s + !!t’, by simpa using add_le_add hs ht⟩
  mul_mem := fun ⟨s, hs⟩ ⟨t, ht⟩ ↦ ⟨‘!!s * !!t’, by
    simpa using mul_le_mul hs ht (by simp) (by simp)⟩

end termCut

lemma exists_model_without_term_bounded_witness
    (φ : ArithmeticSemisentence (k + 1))
    (hcon : ∀ t : ClosedSemiterm ℒₒᵣ k, 𝗜𝚺₀ ⊬ ∀¹* ∃¹[“#0 < !!(Rew.bShift t)”] φ) :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀) (c : Fin k → M),
      ∀ (t : ClosedSemiterm ℒₒᵣ k), ∀ y < t.valb c, ¬φ.Evalb (y :> c) := by
  set Tn : ℕ → Theory (Language.addConst ℒₒᵣ (Fin k)) := fun n ↦ 𝗘𝗤 _
    ∪ Semiformula.lMap (Language.Hom.addConst ℒₒᵣ (Fin k)) '' 𝗜𝚺₀
    ∪ (fun t : ClosedSemiterm ℒₒᵣ k ↦ lift ((∼φ).ballLT t)) '' {t | Encodable.encode t < n}
  set T := ⋃ n, Tn n;
  have : Cumulative Tn := fun _ =>
    Set.union_subset_union_right _ (Set.image_mono fun _ ht ↦ Nat.lt_succ_of_lt ht);
  have sat : Satisfiable T := Compact.satisfiable_iUnion ‹_› <| by
    intro n;
    obtain ⟨M, _, _, hM⟩ := exists_countermodel_of_unprovable <| hcon <| dominatingTerm k n;
    obtain ⟨a, ha⟩ : ∃ a : Fin k → M, ∀ y < (dominatingTerm k n).valb a, ¬φ.Evalb (y :> a) := by
      simpa [models_iff, eval_allClosure, eval_bexsLT] using hM
    use strucOfTuple M a;
    apply modelsSet_iff.mpr;
    rintro σ ((hσ | hσ) | ⟨t, ht, rfl⟩)
    · exact modelsSet_iff.mp (strucOfTuple_models_eq M a) hσ
    · exact modelsSet_iff.mp (strucOfTuple_models_lMap_image M a inferInstance) hσ
    · rw [strucOfTuple_models_lift_iff]
      simp only [eval_ballLT, LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq]
      intro y hy;
      exact ha y (lt_of_lt_of_le hy (valb_le_valb_dominatingTerm ht a))
  have : 𝗘𝗤 (Language.addConst ℒₒᵣ (Fin k)) ⪯ T := WeakerThan.ofSubset
    <| Set.subset_iUnion_of_subset 0
    <| Set.subset_union_of_subset_left Set.subset_union_left _
  refine ⟨ModelOfSatEq sat, inferInstance, models_of_lMap_image_subset sat
    <| Set.subset_iUnion_of_subset 0
    <| Set.subset_union_of_subset_left Set.subset_union_right _, cstVal sat, ?_⟩
  intro t
  simpa [models_lift_iff, eval_ballLT] using modelsSet_iff.mp (ModelOfSatEq.models sat)
    <| Set.mem_iUnion_of_mem (Encodable.encode t + 1)
    <| Set.mem_union_right _ ⟨t, Nat.lt_succ_self _, rfl⟩

lemma exists_term_bounded_witness_of_models {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    (φ : 𝚺ᴬ₀.Semisentence (k + 1)) (h : 𝗜𝚺₀ ⊢ ∀¹* ∃¹ φ.val) (c : Fin k → M) :
    ∃ (t : ClosedSemiterm ℒₒᵣ k), ∃ y < t.valb c, φ.val.Evalb (y :> c) := by
  set K : ClosedCut M := termCut c;
  have hK : (↥K.carrier)↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := K.endExtension.models_ISigma0
  have hwit : ∀ w : Fin k → ↥K.carrier, ∃ b, φ.val.Evalb (b :> w) := by
    simpa [models_iff, eval_allClosure] using models_of_provable hK h
  obtain ⟨b, hb⟩ := hwit fun i ↦ ⟨c i, Semiterm.bvar i, by simp⟩
  obtain ⟨t, ht⟩ : ∃ t : ClosedSemiterm ℒₒᵣ k, (b : M) ≤ t.valb c := b.2
  have hbM : φ.val.Evalb ((b : M) :> c) := by
    have h₂ := (Bounding.bounded_absolute (ι := K.endExtension.emb)
      (Bounding.Hierarchy.zero_iff_bounded.mp φ.sigma_prop) _ Empty.elim).mp hb
    simp only [Matrix.comp_vecCons'', Empty.eq_elim] at h₂
    exact h₂
  exact ⟨‘!!t + 1’, b, by simpa using lt_succ_iff_le.mpr ht, hbM⟩

namespace ISigma0

theorem exists_term_bounded_witness_of_provable
    (φ : 𝚺ᴬ₀.Semisentence (k + 1)) (h : 𝗜𝚺₀ ⊢ ∀¹* ∃¹ φ.val) :
  ∃ t : ClosedSemiterm ℒₒᵣ k, 𝗜𝚺₀ ⊢ ∀¹* ∃¹[“#0 < !!(Rew.bShift t)”] φ.val := by
  by_contra! hcon
  obtain ⟨M, _, _, c, hc⟩ := exists_model_without_term_bounded_witness φ.val hcon
  obtain ⟨t, y, hy, hφy⟩ := exists_term_bounded_witness_of_models φ h c
  exact hc t y hy hφy

alias parikh := exists_term_bounded_witness_of_provable

end ISigma0

end Arithmetic

end FFL.FirstOrder
