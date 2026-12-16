module

public import Foundation.ProvabilityLogic.Arithmetic.UniformSolovaySentences
public import Foundation.ProvabilityLogic.GL.Arithmetic

/-!
# Uniform arithmetical completeness of `𝐆𝐋`

## References

- [Sol76]
-/

@[expose] public section

universe u

namespace FFL.FirstOrder.Arithmetic.CodedKripkeModel

open ProvabilityLogic Kripke Kripke.Model Kripke.Model.World

variable {α : Type u} [Encodable α]

def Forces (x : ℕ) : ProvabilityLogic.Formula α → Prop
  | .atom a  => IsTrue x (Encodable.encode a)
  | .falsum  => False
  | .imp A B => Forces x A → Forces x B
  | .box A   => ∀ y, IsAccessible x y → Forces y A

lemma exists_forces_iff {κ : Type u} [Nonempty κ] (M : Model κ α) [M.IsFiniteGL] (x : M.World)
    (A : ProvabilityLogic.Formula α) : ∃ z, IsWorld z ∧ (Forces z A ↔ x ⊩ A) := by
  classical
  obtain ⟨e, he, hlt⟩ := M.exists_injective_lt_of_rel;
  have : Fintype M.World := Fintype.ofFinite _;
  let r : ℕ := (({p | p.1 ≺ p.2} : Finset (M.World × M.World)).image
    fun p ↦ ⟪e p.1, e p.2⟫).arithmetize;
  let v : ℕ := (({p | p.1 ⊩ #p.2} : Finset (M.World × A.atoms)).image
    fun p ↦ ⟪e p.1, Encodable.encode p.2.1⟫).arithmetize;
  have hr {i j : ℕ} : ⟪i, j⟫ ∈ r ↔ ∃ y z, y ≺ z ∧ e y = i ∧ e z = j := by simp [r];
  have hs : IsFrame r := by
    constructor;
    · intro i j h;
      obtain ⟨y, z, hyz, rfl, rfl⟩ := hr.mp h;
      exact hlt hyz;
    · intro i j k h₁ h₂;
      obtain ⟨y, z, hyz, rfl, rfl⟩ := hr.mp h₁;
      obtain ⟨y', z', hyz', h, rfl⟩ := hr.mp h₂;
      apply hr.mpr;
      exact ⟨y, z', IsTrans.trans _ _ _ hyz (he h ▸ hyz'), rfl, rfl⟩;
  have hrel (y : M.World) (z : ℕ) :
      IsAccessible (⟪r, v, e y⟫ + 1) z ↔ ∃ y', y ≺ y' ∧ z = ⟪r, v, e y'⟫ + 1 := by
    constructor;
    · intro h;
      rcases z with _ | z;
      · simp at h;
      replace h₁ : r = π₁ z := by simpa using h.frame_eq (by simp);
      replace h₂ : v = π₁ (π₂ z) := by simpa using h.valuation_eq (by simp);
      have h₃ : ⟪e y, π₂ (π₂ z)⟫ ∈ r := by simpa using h.index_mem (by simp);
      obtain ⟨y₀, y', hyy', h₀, h₄⟩ := hr.mp h₃;
      use y';
      grind [pair_unpair₃, he.eq_iff];
    · rintro ⟨y', hyy', rfl⟩;
      constructor;
      · simpa [IsWorld] using hs;
      · simp;
      · simp;
      · simpa using hr.mpr ⟨y, y', hyy', rfl, rfl⟩;
  have key (B : ProvabilityLogic.Formula α) (hB : B.atoms ⊆ A.atoms) (y : M.World) :
      Forces (⟪r, v, e y⟫ + 1) B ↔ y ⊩ B := by
    induction B generalizing y with
    | atom a =>
      have ha : a ∈ A.atoms := hB (by simp);
      simp [Forces, IsTrue, v, he.eq_iff, Encodable.encode_injective.eq_iff, ha];
    | falsum => simp [Forces];
    | imp B C ihB ihC =>
      simp only [Formula.atoms_imp, Finset.union_subset_iff] at hB;
      simp [Forces, forces_imp, ihB hB.1, ihC hB.2, imp_iff_not_or];
    | box B ih =>
      simp only [Forces, forces_box, hrel, ← ih hB];
      grind;
  use ⟪r, v, e x⟫ + 1;
  exact ⟨by simpa [IsWorld] using hs, key A subset_rfl x⟩;

end FFL.FirstOrder.Arithmetic.CodedKripkeModel

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.ProvabilityAbstraction FirstOrder.Arithmetic
  FirstOrder.Arithmetic.Bootstrapping.UniformSolovaySentences Kripke Kripke.Model.World

variable {α : Type u} [Encodable α]

variable (T : ArithmeticTheory) [T.Δ₁]

noncomputable def uniformRealization : Realization α ℒₒᵣ :=
  ⟨fun a ↦ (atomDef T)/[↑(Encodable.encode a)]⟩

variable {T} [𝗜𝚺₁ ⪯ T]

lemma uniform_mainlemma {A : Formula α} {x : ℕ} (hx : x ≠ 0) :
    (CodedKripkeModel.Forces x A → T ⊢ T.uniformSolovay/[↑x] 🡒 uniformRealization T T A) ∧
      (¬CodedKripkeModel.Forces x A →
        T ⊢ T.uniformSolovay/[↑x] 🡒 ∼uniformRealization T T A) := by
  induction A generalizing x with
  | atom a =>
    exact ⟨provable_uniformSolovay_imp_atomDef T, provable_uniformSolovay_imp_not_atomDef T⟩;
  | falsum =>
    constructor;
    · rintro ⟨⟩;
    · intro;
      simp only [Formula.standardInterpret, Formula.interpret];
      cl_prover;
  | imp A B ihA ihB => exact Formula.interpret_imp_of (ihA hx) (ihB hx);
  | box A ihA =>
    constructor;
    · intro h;
      have H : T ⊢ (succDef T)/[↑x] 🡒 uniformRealization T T A := by
        apply provable_succDef_imp T hx;
        intro y hy;
        exact (ihA hy.ne_zero).1 (h y hy);
      exact C_trans (provable_uniformSolovay_imp_box_succDef T hx) <|
        WeakerThan.pbl (T.standardProvability.mono H);
    · intro h;
      obtain ⟨y, hy, hA⟩ :
          ∃ y, CodedKripkeModel.IsAccessible x y ∧ ¬CodedKripkeModel.Forces y A := by
        simpa [CodedKripkeModel.Forces] using h;
      have H : T ⊢ uniformRealization T T A 🡒 ∼T.uniformSolovay/[↑y] :=
        CN_of_CN_right <| (ihA hy.ne_zero).2 hA;
      exact C_trans (provable_uniformSolovay_imp_consistent T hy) <|
        contra <| WeakerThan.pbl (T.standardProvability.mono H);

theorem Logic.GL.uniform_arithmetical_completeness [T.SoundOnHierarchy 𝚺 1] (A : Formula α) :
    T ⊢ uniformRealization T T A ↔ 𝐆𝐋 ⊢ A := by
  constructor;
  · intro hA;
    by_contra hGL;
    obtain ⟨κ, _, M, _, hM⟩ :
        ∃ (κ : Type u) (_ : Nonempty κ) (M : Kripke.Model κ α) (_ : M.IsFiniteGL), ¬M ⊧ A := by
      simpa using Logic.GL.iff_valid_finite.not.mp hGL;
    obtain ⟨x, hx⟩ : ∃ x : M.World, x ⊮ A := by simpa [Semantics.Models] using hM;
    obtain ⟨z, hz, hzA⟩ := CodedKripkeModel.exists_forces_iff M x A;
    exact unprovable_neg_uniformSolovay T hz <|
      CN_of_CN_right ((uniform_mainlemma hz.ne_zero).2 (hzA.not.mpr hx)) ⨀ hA;
  · intro hA;
    exact WeakerThan.pbl (Logic.GL.arithmetical_soundness hA);

end FFL.ProvabilityLogic

end
