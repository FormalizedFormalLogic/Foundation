module

public import Foundation.FirstOrder.Arithmetic.Schemata

/-!
# Collection in models, and `𝗕𝚺 (n + 1)` below `𝗜𝚺⁺ (n + 1)`

Collection for a definable relation in a model of a collection scheme, the converse passage from
collection to a model of the scheme, and the collection available in a model of `𝗜𝚺⁺ (n + 1)`.

## References

- [HP98]
- [Bus98]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding FFL.FirstOrder.Arithmetic

open _root_.FFL.Entailment

variable {V : Type*} [ORingStructure V] {R : V → V → Prop}
         {Γ : Polarity} {n : ℕ}

lemma models_CollectionScheme_of_collection
  (H : ∀ {R : V → V → Prop}, Γᴬ_[n].DefinableRel R →
      ∀ a, (∀ x < a, ∃ y, R x y) → ∃ b, ∀ x < a, ∃ y < b, R x y) :
  V↓[ℒₒᵣ] ⊧* ℬ[<, ℒₒᵣ].CollectionScheme (ℬ[<, ℒₒᵣ].Hierarchy Γ n) := by
  apply Bounding.models_CollectionScheme_iff.mpr
  rintro ⟨_, rfl⟩ ⟨_, rfl⟩ R hR a
  simpa using H hR a

instance models_DirectedScheme [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : V↓[ℒₒᵣ] ⊧* ℬ[<, ℒₒᵣ].DirectedScheme := by
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨⟨_, rfl⟩, rfl⟩
  suffices ∀ x y : V, ∃ z, x < z ∧ y < z by simpa [models_iff, Bounding.directedAxiom] using this
  intro x y
  exact ⟨max x y + 1, by simp [Arithmetic.lt_succ_iff_le]⟩

instance models_CoveringScheme [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : V↓[ℒₒᵣ] ⊧* ℬ[<, ℒₒᵣ].CoveringScheme := by
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨⟨_, rfl⟩, rfl⟩
  suffices ∀ b : V, ∃ b', ∀ v < b, ∀ y < v, y < b' by
    simpa [models_iff, Bounding.coveringAxiom] using this
  exact fun b ↦ ⟨b, fun _ hv _ hy ↦ lt_trans hy hv⟩

namespace CollectionOnPrenexHierarchy

variable (Γ : Polarity) (n : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗕 Γ n]

instance models_CollectionScheme :
    V↓[ℒₒᵣ] ⊧* ℬ[<, ℒₒᵣ].CollectionScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n) :=
  models_of_subtheory ‹_›

end CollectionOnPrenexHierarchy

section standardModel

/-! ### The standard model -/

instance models_CollectionOnPrenexHierarchy (Γ : Polarity) (n : ℕ) : ℕ↓[ℒₒᵣ] ⊧* 𝗕 Γ n := by
  apply Semantics.ModelsSet.union_iff.mpr
  and_intros
  · infer_instance
  · apply models_of_ss
      (models_CollectionScheme_of_collection ?_)
      (Bounding.CollectionScheme_subset (·.hierarchy))
    intro R _ a h
    choose! g hg using h
    use (Finset.range a).sup g + 1
    intro x hx
    use g x
    and_intros
    · exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr hx))
    · exact hg x hx

instance {Γ : Polarity} {n : ℕ} : Consistent (𝗕 Γ n) := (𝗕 Γ n).consistent_of_sound (Eq ⊥) rfl

end standardModel

section BSigma_ISigma

/-! ### `𝗕𝚺 (n + 1)` below `𝗜𝚺⁺ (n + 1)` -/

lemma IBroadSigma.collection [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(n + 1)] {R : V → V → Prop}
    (hR : 𝚺ᴬ_[n + 1].DefinableRel R) (a : V) (h : ∀ x < a, ∃ y, R x y) :
    ∃ b, ∀ x < a, ∃ y < b, R x y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_IBroadSigma (n := n + 1)
  have key : ∀ y : V, ∃ b, ∀ x < y, x < a → ∃ u < b, R x u := by
    apply InductionOnHierarchy.succ_induction_sigma 𝚺 (n + 1)
      (P := fun y ↦ ∃ b, ∀ x < y, x < a → ∃ u < b, R x u)
      (hP := by definability)
    · use 0
      simp
    · rintro y ⟨b, hb⟩
      rcases lt_or_ge y a with hya | hya
      · obtain ⟨u₀, hu₀⟩ := h y hya
        use max b (u₀ + 1)
        intro x hx _
        rcases le_iff_lt_or_eq.mp (Arithmetic.lt_succ_iff_le.mp hx) with hx | rfl
        · obtain ⟨u, hu, hRu⟩ := hb x hx (lt_trans hx hya)
          exact ⟨u, lt_of_lt_of_le hu (le_max_left b (u₀ + 1)), hRu⟩
        · exact ⟨u₀, lt_of_lt_of_le (lt_add_one u₀) (le_max_right b (u₀ + 1)), hu₀⟩
      · use b
        intro x hx hxa
        rcases le_iff_lt_or_eq.mp (Arithmetic.lt_succ_iff_le.mp hx) with hx | rfl
        · exact hb x hx hxa
        · exact absurd hxa (not_lt.mpr hya)
  obtain ⟨b, hb⟩ := key (a + 1)
  use b
  intro x hx
  exact hb x (lt_trans hx (lt_add_one a)) hx

instance IBroadSigma.models_BSigma_succ [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(n + 1)] : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 (n + 1) := by
  apply Semantics.ModelsSet.union_iff.mpr
  and_intros
  · exact models_of_ss inferInstance (ISigmaZero_subset_IBroadSigma (n := n + 1))
  · exact models_of_ss
      (models_CollectionScheme_of_collection (Γ := 𝚺) IBroadSigma.collection)
      (Bounding.CollectionScheme_subset (·.hierarchy))

@[instance]
theorem BSigma_weakerThan_IBroadSigma : 𝗕𝚺 (n + 1) ⪯ 𝗜𝚺⁺ (n + 1) :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ inferInstance

@[instance]
theorem BSigma_weakerThan_IBroadSigma_succ : 𝗕𝚺 n ⪯ 𝗜𝚺⁺ (n + 1) :=
  WeakerThan.trans (CollectionOnPrenexHierarchy_weakerThan_of_le (by omega))
    BSigma_weakerThan_IBroadSigma

@[instance]
theorem BSigma_weakerThan_Peano : 𝗕𝚺 n ⪯ 𝗣𝗔 :=
  WeakerThan.trans BSigma_weakerThan_IBroadSigma_succ (inferInstance : 𝗜𝚺⁺ (n + 1) ⪯ 𝗣𝗔)

end BSigma_ISigma

end FFL.FirstOrder.Arithmetic
