module

public import Foundation.FirstOrder.Tarski.HierarchicalDefinability.Absoluteness

/-!
# End extensions

End extensions of structures with respect to a bounding `ℬ`: embeddings whose image is an initial
segment for every bounding operator.

## References

- [HP98]
- [Kay91]
-/

@[expose] public section

namespace FFL.FirstOrder

open Semiformula Tarski.Structure

universe u v w

variable {L : Language} {ℬ : Bounding L} {M : Type u} {N : Type v} {K : Type w}
  [Tarski.Structure L M] [Tarski.Structure L N] [Tarski.Structure L K] {T : Theory L}

namespace Tarski.Structure.Embedding

variable (L M) in
@[refl]
protected def refl : M ↪ₛ[L] M where
  toFun := id
  func' _ _ := rfl
  rel' _ _ h := h
  toFun_inj := Function.injective_id
  rel_inv' _ _ h := h

@[simp]
lemma refl_apply (x : M) : Embedding.refl L M x = x := rfl

@[trans]
protected def trans (ι : M ↪ₛ[L] N) (κ : N ↪ₛ[L] K) : M ↪ₛ[L] K where
  toFun := κ ∘ ι
  func' f v := by simp [HomClass.func ι, HomClass.func κ, Function.comp_def]
  rel' r v h := HomClass.rel κ r _ (HomClass.rel ι r v h)
  toFun_inj := (EmbeddingClass.map_inj κ).comp (EmbeddingClass.map_inj ι)
  rel_inv' r v h := EmbeddingClass.map_rel_inv ι r v (EmbeddingClass.map_rel_inv κ r _ h)

@[simp]
lemma trans_apply (ι : M ↪ₛ[L] N) (κ : N ↪ₛ[L] K) (x : M) : ι.trans κ x = κ (ι x) := rfl

end Tarski.Structure.Embedding

/-- An embedding of `M` into `N` whose image is an initial segment for every bounding operator of
`ℬ`. -/
structure EndExtension (ℬ : Bounding L) (M : Type u) (N : Type v) [Tarski.Structure L M]
    [Tarski.Structure L N] where
  emb : M ↪ₛ[L] N
  isInitial : ℬ.IsInitial emb

/-- An end extension that is not surjective. -/
structure ProperEndExtension (ℬ : Bounding L) (M : Type u) (N : Type v) [Tarski.Structure L M]
    [Tarski.Structure L N] extends EndExtension ℬ M N where
  not_surjective : ¬Function.Surjective emb

@[inherit_doc]
notation:50 M " ⊆ₑ[" ℬ "] " N => EndExtension ℬ M N

@[inherit_doc]
notation:50 M " ⊂ₑ[" ℬ "] " N => ProperEndExtension ℬ M N

instance : CoeFun (M ⊆ₑ[ℬ] N) (fun _ ↦ M → N) := ⟨fun e ↦ e.emb⟩

instance : CoeFun (M ⊂ₑ[ℬ] N) (fun _ ↦ M → N) := ⟨fun e ↦ e.emb⟩

namespace EndExtension

variable (e : M ⊆ₑ[ℬ] N)

instance : ℬ.IsInitial e.emb := e.isInitial

lemma emb_injective : Function.Injective e.emb := EmbeddingClass.map_inj e.emb

@[grind =]
lemma emb_eq_emb {x y : M} : e x = e y ↔ x = y := e.emb_injective.eq_iff

variable (ℬ M) in
@[refl]
protected def refl : M ⊆ₑ[ℬ] M where
  emb := .refl L M
  isInitial := {
    operator_iff _ _ _ := Iff.rfl
    initial _ _ b _ := ⟨b, rfl⟩
  }

@[simp]
lemma refl_apply (x : M) : EndExtension.refl ℬ M x = x := rfl

@[trans]
protected def trans (e₁ : M ⊆ₑ[ℬ] N) (e₂ : N ⊆ₑ[ℬ] K) : M ⊆ₑ[ℬ] K where
  emb := e₁.emb.trans e₂.emb
  isInitial := {
    operator_iff hR a b :=
      (e₁.isInitial.operator_iff hR a b).trans (e₂.isInitial.operator_iff hR _ _)
    initial hR a c h := by
      obtain ⟨d, rfl⟩ := e₂.isInitial.initial hR (e₁ a) c h
      obtain ⟨x, rfl⟩ := e₁.isInitial.initial hR a d ((e₂.isInitial.operator_iff hR _ _).mpr h)
      use x
      rfl
  }

@[simp]
lemma trans_apply (e₁ : M ⊆ₑ[ℬ] N) (e₂ : N ⊆ₑ[ℬ] K) (x : M) : e₁.trans e₂ x = e₂ (e₁ x) :=
  rfl

include e in
theorem models_of_Pi1 [Nonempty M] [Nonempty N] (hT : ∀ σ ∈ T, ℬ.Hierarchy 𝚷 1 σ)
    [N↓[L] ⊧* T] : M↓[L] ⊧* T := by
  apply models_theory_iff.mpr
  intro σ hσ
  have h := models_theory_iff.mp (inferInstance : N↓[L] ⊧* T) σ hσ
  simp only [models_iff] at h ⊢
  exact Bounding.pi_one_downward e.emb (hT σ hσ) ![] Empty.elim <|
    Eval.of_eq h (funext (·.elim0)) (funext (·.elim))

end EndExtension

namespace ProperEndExtension

protected def transLeft (e₁ : M ⊂ₑ[ℬ] N) (e₂ : N ⊆ₑ[ℬ] K) : M ⊂ₑ[ℬ] K where
  toEndExtension := e₁.toEndExtension.trans e₂
  not_surjective h := e₁.not_surjective <| by
    intro y
    obtain ⟨x, hx⟩ := h (e₂ y)
    use x
    exact e₂.emb_injective hx

@[trans]
protected def trans (e₁ : M ⊂ₑ[ℬ] N) (e₂ : N ⊂ₑ[ℬ] K) : M ⊂ₑ[ℬ] K :=
  e₁.transLeft e₂.toEndExtension

end ProperEndExtension

end FFL.FirstOrder
