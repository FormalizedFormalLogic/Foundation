module

public import Foundation.FirstOrder.Arithmetic.Induction.Equiv
public import Foundation.FirstOrder.Tarski.EndExtension

/-! # End extensions and overspill

End extensions of `ℒₒᵣ`-structures, overspill, and cuts.

## References

- [HP98]
- [Kay91]
-/

@[expose] public section

namespace FFL.FirstOrder

open Semiformula Tarski.Structure Arithmetic

universe u v

variable {M : Type u} {N : Type v} [ORingStructure M] [ORingStructure N]

notation:50 M " ⊆ₑ " N => EndExtension ℬ[<, ℒₒᵣ] M N

notation:50 M " ⊂ₑ " N => ProperEndExtension ℬ[<, ℒₒᵣ] M N

namespace EndExtension

variable (e : M ⊆ₑ N)

@[simp, grind =]
lemma emb_lt_emb {x y : M} : e x < e y ↔ x < y :=
  EmbeddingClass.map_lt_map_iff e.emb

lemma mem_range_of_lt {a : M} {b : N} (h : b < e a) : b ∈ Set.range e.emb :=
  e.isInitial.initial (R := Semiformula.Operator.LT.lt) (Set.mem_singleton _) a b (by simpa using h)

def ofInitial (ι : M ↪ₛ[ℒₒᵣ] N) (hι : ∀ x y, y < ι x → y ∈ Set.range ι) : M ⊆ₑ N where
  emb := ι
  isInitial := {
    operator_iff := by
      intro R hR a b
      obtain rfl := Set.mem_singleton_iff.mp hR
      simp
    initial := by
      intro R hR a b hb
      obtain rfl := Set.mem_singleton_iff.mp hR
      exact hι a b (by simpa using hb)
  }

include e in
/-- `𝗣𝗔⁻` is preserved downward along end extensions. -/
theorem models_peanoMinus [N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
  e.models_of_Pi1 (T := 𝗣𝗔⁻) fun _ hσ ↦ PeanoMinus.hierarchy_pi_one hσ

include e in
/-- `𝗜𝚺₀` is preserved downward along end extensions. -/
theorem models_ISigma0 [N↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ :=
  have := e.models_peanoMinus
  models_ISigmaZero_of_succ_induction fun φ hφ v h0 hs a ↦ by
    have h₁ : ∀ x : M, φ.Eval ![x] v ↔ φ.Eval ![e x] (e.emb ∘ v) := by
      intro x
      simpa [Matrix.comp_vecCons'', Matrix.empty_eq] using
        Bounding.bounded_absolute e.emb hφ ![x] v
    have h₂ : ∀ y : N, y < e a + 1 → φ.Eval ![y] (e.emb ∘ v) := by
      refine InductionScheme.succ_induction (C := ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0)
        ⟨(e a + 1) :>ₙ fun j ↦ e (v j),
          “#0 < &0” 🡒 (Rew.rewriteMap Nat.succ ▹ φ),
          by simp [Bounding.Hierarchy.zero_iff_bounded.mpr hφ],
          by intro x; simp [Semiformula.eval_rewriteMap, Function.comp_def]⟩
        (by intro _; simpa using (h₁ 0).mp h0) ?_
      intro y ih hy
      have h₃ : y < e a := lt_of_lt_of_le (lt_add_one y) (lt_succ_iff_le.mp hy)
      obtain ⟨x, rfl⟩ := e.mem_range_of_lt h₃
      simpa using (h₁ (x + 1)).mp (hs x ((h₁ x).mpr (ih (lt_trans h₃ (lt_add_one _)))))
    exact (h₁ a).mpr (h₂ (e a) (by simp))

end EndExtension

namespace Arithmetic

section Overspill

variable (e : M ⊂ₑ N)

/-- Overspill: a definable predicate of the induction class holding at every element of the base
model holds at some element outside it. -/
lemma overspill_definablePred (Γ : Polarity) (m : ℕ) [N↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ m] {P : N → Prop}
    (hP : Γᴬ_[m].DefinablePred P) (h : ∀ a : M, P (e a)) : ∃ c : N, c ∉ Set.range e.emb ∧ P c := by
  have : N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : N↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ m)
  by_contra! hc
  apply e.not_surjective
  intro x
  by_contra hx
  apply hc x hx
  apply InductionOnHierarchy.succ_induction Γ m hP
  · simpa using h 0
  · intro y hy
    obtain ⟨a, rfl⟩ : y ∈ Set.range e.emb := by grind
    simpa using h (a + 1)

/-- Overspill: a formula of the induction class holding at every element of the base model holds
below some element outside it. -/
theorem overspill (Γ : Polarity) (m : ℕ) [N↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ m] (φ : Γᴬ_[m].Semiformula ℕ 1)
    (f : ℕ → N) (h : ∀ a : M, φ.val.Eval ![e a] f) :
    ∃ c : N, c ∉ Set.range e.emb ∧ ∀ x < c, φ.val.Eval ![x] f := by
  obtain ⟨c, hc, h⟩ := overspill_definablePred e Γ m (P := fun c ↦ ∀ x < c, φ.val.Eval ![x] f)
    ((Bounding.definablePred_of_hierarchy (φ := (φ.val/[#0]).ballLT #0) (by simp) f).of_iff <| by
      intro x
      simp [eval_ballLT]) <| by
      intro a x hx
      obtain ⟨y, rfl⟩ := e.mem_range_of_lt hx
      exact h y
  use c

/-- Overspill in a model of `𝗣𝗔`, for every formula. -/
theorem overspill_of_peano [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] (φ : ArithmeticSemiformula ℕ 1) (f : ℕ → N)
    (h : ∀ a : M, φ.Eval ![e a] f) :
    ∃ c : N, c ∉ Set.range e.emb ∧ ∀ x < c, φ.Eval ![x] f := by
  have : N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : N↓[ℒₒᵣ] ⊧* 𝗣𝗔)
  have : N↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ fun _ ↦ True :=
    models_of_subtheory (inferInstance : N↓[ℒₒᵣ] ⊧* 𝗣𝗔)
  by_contra! hc
  have h₁ : ∀ x : N, (∀ y < x, φ.Eval ![y] f) → x ∈ Set.range e.emb := by grind
  have h₂ : ∀ x : N, ∀ y < x, φ.Eval ![y] f :=
    InductionScheme.succ_induction (C := fun _ ↦ True)
      ⟨f, (φ/[#0]).ballLT #0, trivial, fun x ↦ by simp [eval_ballLT]⟩
      (by simp)
      fun x ih y hy ↦ by
        obtain ⟨a, rfl⟩ := h₁ x ih
        rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hy) with hy' | rfl
        · exact ih y hy'
        · exact h a
  exact e.not_surjective fun x ↦ h₁ x (h₂ x)

end Overspill

/-- A downward closed subset of `M` closed under successor. -/
structure Cut (M : Type u) [ORingStructure M] where
  carrier : Set M
  succ_mem {a : M} : a ∈ carrier → a + 1 ∈ carrier
  mem_of_lt {a b : M} : a < b → b ∈ carrier → a ∈ carrier

/-- A cut closed under `+` and `*`, containing `0` and `1`. -/
structure ClosedCut (M : Type u) [ORingStructure M] extends Cut M where
  zero_mem : (0 : M) ∈ carrier
  one_mem : (1 : M) ∈ carrier
  add_mem {a b : M} : a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  mul_mem {a b : M} : a ∈ carrier → b ∈ carrier → a * b ∈ carrier

namespace ClosedCut

variable (I : ClosedCut M)

instance oringStructure : ORingStructure I.carrier where
  zero := ⟨0, I.zero_mem⟩
  one := ⟨1, I.one_mem⟩
  add a b := ⟨a.1 + b.1, I.add_mem a.2 b.2⟩
  mul a b := ⟨a.1 * b.1, I.mul_mem a.2 b.2⟩
  lt a b := a.1 < b.1

@[simp]
lemma zero_def : (0 : I.carrier) = ⟨0, I.zero_mem⟩ := rfl

@[simp]
lemma one_def : (1 : I.carrier) = ⟨1, I.one_mem⟩ := rfl

/-- A closed cut is an end extension of `M`. -/
def endExtension : I.carrier ⊆ₑ M :=
  .ofInitial {
    toFun := Subtype.val
    func' f v := by cases f <;> rfl
    rel' r _ := by cases r; exacts [congrArg Subtype.val, id]
    toFun_inj := Subtype.val_injective
    rel_inv' r _ := by cases r; exacts [Subtype.ext, id]
  } (by
    intro a b hb
    use ⟨b, I.mem_of_lt hb a.2⟩
    rfl)

@[simp]
lemma endExtension_apply (x : I.carrier) : I.endExtension x = x.val := rfl

end ClosedCut

end Arithmetic

end FFL.FirstOrder
