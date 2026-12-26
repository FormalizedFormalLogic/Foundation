module

public import Foundation.FirstOrder.Arithmetic.Prenex

/-!
# Equivalences between the collection schemata

Collection for the definable relations of a model of `𝗕 Γ n`, the collapse `𝗕⁺ Γ n ≊ 𝗕 Γ n`, the
equivalence `𝗕𝚺 (n + 1) ≊ 𝗕𝚷 n`, and `𝗜𝚺⁺ n` from `𝗕𝚺 (n + 1)`.

## References

- [HP98]
- [Bus98]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Bounding FFL.FirstOrder.Arithmetic

open Bounding.HierarchySymbol

open _root_.FFL.Entailment

variable {V : Type*} [ORingStructure V] {n : ℕ} {k : ℕ}

section BroadHierarchy

/-! ### Collection for the broad hierarchy -/

instance CollectionOnPrenexHierarchy.models_CollectionOnHierarchy {Γ : Polarity}
    [V↓[ℒₒᵣ] ⊧* 𝗕 Γ n] : V↓[ℒₒᵣ] ⊧* 𝗕⁺ Γ n :=
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕 Γ n)
  Semantics.ModelsSet.union_iff.mpr
    ⟨models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕 Γ n) Set.subset_union_left,
      Bounding.models_CollectionScheme_hierarchy_of_prenexHierarchy⟩

lemma CollectionOnPrenexHierarchy.collection_of_definable {Γ : Polarity} [V↓[ℒₒᵣ] ⊧* 𝗕 Γ n]
    {R : V → V → Prop} (hR : Γᴬ_[n].DefinableRel R) (a : V) (h : ∀ x < a, ∃ y, R x y) :
    ∃ b, ∀ x < a, ∃ y < b, R x y := by
  have : V↓[ℒₒᵣ] ⊧* ℬ[<, ℒₒᵣ].CollectionScheme (ℬ[<, ℒₒᵣ].Hierarchy Γ n) :=
    models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕⁺ Γ n) Set.subset_union_right
  simpa using Bounding.models_CollectionScheme_iff.mp this ⟨_, rfl⟩ ⟨_, rfl⟩ R hR a
    (by simpa using h)

/-- - [Bus98, pp. 84-85] -/
theorem CollectionOnHierarchy_equiv_CollectionOnPrenexHierarchy {Γ : Polarity} {n : ℕ}
  : 𝗕⁺ Γ n ≊ 𝗕 Γ n := Equiv.antisymm ⟨
    weakerThan_of_models.{0} _ _ fun _ _ _ ↦ inferInstance,
    CollectionOnPrenexHierarchy_weakerThan_CollectionOnHierarchy Γ n
  ⟩

end BroadHierarchy

section BSigma_succ_BPi

/-! ### `𝗕𝚺 (n + 1)` and `𝗕𝚷 n` -/

variable [V↓[ℒₒᵣ] ⊧* 𝗕𝚷n]

instance BPi.models_BSigma_succ : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 (n + 1) :=
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 n)
  Semantics.ModelsSet.union_iff.mpr
    ⟨models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 n) Set.subset_union_left,
      models_of_ss (Bounding.models_CollectionScheme_sigma_succ_of_pi (n := n))
        (Bounding.CollectionScheme_subset (·.hierarchy))⟩

lemma exists_pi_definableRel_iff {P : V → Prop} (hP : 𝚺ᴬ_[n + 1].DefinablePred P) :
  ∃ Q, 𝚷ᴬ_[n].DefinableRel Q ∧ ∀ x, P x ↔ ∃ w, Q x w := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 n)
  exact Bounding.exists_pi_definableRel_iff ⟨_, rfl⟩ hP

@[instance]
theorem BSigma_succ_weakerThan_BPi : 𝗕𝚺 (n + 1) ⪯ 𝗕𝚷 n :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ inferInstance

@[instance]
theorem BSigma_succ_equiv_BPi : 𝗕𝚺 (n + 1) ≊ 𝗕𝚷 n :=
  Equiv.antisymm ⟨inferInstance, CollectionOnPrenexHierarchy_weakerThan_of_lt n.lt_succ_self⟩

end BSigma_succ_BPi

section ISigma_BSigma_succ

/-! ### `𝗜𝚺⁺ n` from `𝗕𝚺 (n + 1)` -/

variable {P : V → Prop} {Q R : V → V → Prop}

private lemma definablePred_lt_or_witness_below [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hQ : 𝚷ᴬ_[n].DefinableRel Q)
    (a b : V) : 𝚷ᴬ_[n].DefinablePred fun x ↦ a < x ∨ ∃ y < b, Q x y := by
  have h₁ : 𝚷ᴬ_[n].Definable fun v : Fin 1 → V ↦ a < v 0 :=
    .of_iff
      (Definable.retractiont (n := 1)
        (inferInstance : 𝚷ᴬ_[n].DefinableRel (LT.lt : V → V → Prop)) ![&a, #0])
      (by intro v; simp)
  have h₂ : 𝚷ᴬ_[n].Definable
      fun v : Fin 1 → V ↦ ∃ y < (&b : ArithmeticSemiterm V 1).val v id, Q (v 0) y := by
    apply Definable.arithmetic_bexs
    exact .of_iff (hQ.retraction ![1, 0]) (by intro w; simp)
  exact (h₁.or h₂).of_iff (by intro v; simp)

lemma succ_induction_of_exists_pi [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺n] [V↓[ℒₒᵣ] ⊧* 𝗕𝚷(n + 1)]
    (hQ : 𝚷ᴬ_[n].DefinableRel Q) (hPQ : ∀ x, P x ↔ ∃ w, Q x w)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ n)
  intro a
  have hstep : 𝚷ᴬ_[n + 1].DefinableRel fun x w ↦ (¬∃ z, Q x z) ∨ Q (x + 1) w := by
    have hex : 𝚺ᴬ_[n + 1].DefinablePred fun x ↦ ∃ z, Q x z :=
      Definable.exs <|
        .of_iff ((hQ.of_lt (s := n + 1) (Γ := 𝚺) (by simp)).retraction ![1, 0]) (by intro w; simp)
    apply Definable.or
    · exact .of_iff (hex.notSigma.retraction ![0]) (by intro v; simp)
    · exact .of_iff (Definable.retractiont (n := 2)
        (hQ.of_lt (s := n + 1) (Γ := 𝚷) (by simp)) ![‘#0 + 1’, #1]) (by intro v; simp)
  obtain ⟨v, hv⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚷) hstep a <| by
      intro x _
      by_cases hx : ∃ z, Q x z
      · exact ((hPQ (x + 1)).mp (succ x ((hPQ x).mpr hx))).imp fun w hw ↦ by tauto
      · exact ⟨0, by tauto⟩
  obtain ⟨w₀, hw₀⟩ := (hPQ 0).mp zero
  obtain ⟨b, hvb, hw₀b⟩ : ∃ b : V, v ≤ b ∧ w₀ < b :=
    ⟨max v (w₀ + 1), le_max_left _ _, lt_of_lt_of_le (lt_add_one w₀) (le_max_right _ _)⟩
  have hbdd := definablePred_lt_or_witness_below hQ a b
  have key : ∀ x, a < x ∨ ∃ y < b, Q x y := by
    apply InductionOnHierarchy.succ_induction 𝚷 n hbdd
    · right
      exact ⟨w₀, hw₀b, hw₀⟩
    · rintro x (hx | ⟨y, -, hy⟩)
      · left
        exact lt_trans hx (lt_add_one x)
      · rcases lt_or_ge x a with hxa | hxa
        · obtain ⟨z, hzv, hz | hz⟩ := hv x hxa
          · exact absurd ⟨y, hy⟩ hz
          · right
            exact ⟨z, lt_of_lt_of_le hzv hvb, hz⟩
        · left
          exact lt_of_le_of_lt hxa (lt_add_one x)
  obtain hy | ⟨y, -, hy⟩ := key a
  · exact absurd hy (lt_irrefl a)
  · exact (hPQ a).mpr ⟨y, hy⟩

lemma models_IBroadSigma_of_models_BSigma_succ [V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1)] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ n := by
  rename_i hn
  induction n generalizing hn with
  | zero =>
    exact models_of_ss (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 1)
      ((InductionOnPrenexHierarchy_zero_eq_InductionOnHierarchy_zero 𝚺 𝚺).ge.trans
        Set.subset_union_left)
  | succ n ih =>
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory hn
    have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 (n + 1) := models_CollectionOnPrenexHierarchy_of_le (h := hn) (by omega)
    have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 n := models_CollectionOnPrenexHierarchy_of_lt (h := hn) (by omega)
    have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 (n + 1) := models_CollectionOnPrenexHierarchy_of_lt (h := hn) (by omega)
    suffices V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 1)) by
      apply Semantics.ModelsSet.union_iff.mpr
      simp_all
    apply Semantics.ModelsSet.setOf_iff.mpr
    rintro _ ⟨φ, hφ, rfl⟩
    suffices ∀ f : ℕ → V, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
        ∀ x, φ.Eval ![x] f by
      simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
        Matrix.constant_eq_singleton]
    intro f
    obtain ⟨Q, hQ, hiff⟩ := exists_pi_definableRel_iff
      (Bounding.definablePred_of_hierarchy hφ f)
    exact succ_induction_of_exists_pi hQ hiff

lemma succ_induction_of_complementary_exists_pi [V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1)]
    (hQ : 𝚷ᴬ_[n].DefinableRel Q) (hR : 𝚷ᴬ_[n].DefinableRel R) (hPQ : ∀ x, P x ↔ ∃ w, Q x w)
    (hPR : ∀ x, ¬P x ↔ ∃ w, R x w) (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1))
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ n := models_IBroadSigma_of_models_BSigma_succ
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 n :=
    have : 𝗕𝚷 n ⪯ 𝗕𝚺 (n + 1) := CollectionOnPrenexHierarchy_weakerThan_of_lt n.lt_succ_self
    models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(n + 1))
  intro a
  by_contra ha
  have hQR : 𝚷ᴬ_[n].DefinableRel fun x y ↦ Q x y ∨ R x y := .of_iff (hQ.or hR) (by intro v; simp)
  obtain ⟨b, hb⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚷) hQR (a + 1) <| by
    intro x _
    by_cases hx : P x
    · exact ((hPQ x).mp hx).imp fun w hw ↦ Or.inl hw
    · exact ((hPR x).mp hx).imp fun w hw ↦ Or.inr hw
  have h : ∀ x < a + 1, P x → ∃ y < b, Q x y := by
    intro x hx hPx
    obtain ⟨y, hy, hQy | hRy⟩ := hb x hx
    · exact ⟨y, hy, hQy⟩
    · exact absurd hPx ((hPR x).mpr ⟨y, hRy⟩)
  have key : ∀ x, a < x ∨ ∃ y < b, Q x y := by
    apply InductionOnHierarchy.succ_induction 𝚷 n (definablePred_lt_or_witness_below hQ a b)
    · exact Or.inr (h 0 (lt_of_le_of_lt (by simp) (lt_add_one a)) zero)
    · rintro x (hx | ⟨y, -, hy⟩)
      · exact Or.inl (lt_trans hx (lt_add_one x))
      · rcases lt_or_ge a (x + 1) with hax | hax
        · exact Or.inl hax
        · exact Or.inr <|
            h (x + 1) (lt_of_le_of_lt hax (lt_add_one a)) (succ x ((hPQ x).mpr ⟨y, hy⟩))
  obtain hy | ⟨y, -, hy⟩ := key a
  · exact absurd hy (lt_irrefl a)
  · exact ha ((hPQ a).mpr ⟨y, hy⟩)

@[instance]
theorem IBroadSigma_weakerThan_BSigma_succ : 𝗜𝚺⁺ n ⪯ 𝗕𝚺 (n + 1) :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ models_IBroadSigma_of_models_BSigma_succ

end ISigma_BSigma_succ

end FFL.FirstOrder.Arithmetic
