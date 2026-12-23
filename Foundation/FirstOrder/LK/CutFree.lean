module

public import Foundation.FirstOrder.LK.Basic

@[expose] public section
set_option autoImplicit true
/-!
# Canonical model of classical first-order logic

Main reference: Jeremy Avigad, Algebraic proofs of cut elimination [Avi01]
 -/

namespace FFL.FirstOrder

universe u

variable {L : Language.{u}}

namespace LK.Derivation

inductive IsCutFree : {Γ : LK.Sequent L} → ⊢ᴸᴷ¹ Γ → Prop
  | identity (r : L.Rel k) (v) : IsCutFree (identity r v)
  | verum : IsCutFree verum
  | or {d : ⊢ᴸᴷ¹ Γ + ⦃φ, ψ⦄} : IsCutFree d → IsCutFree d.or
  | and {dφ : ⊢ᴸᴷ¹ Γ + ⦃φ⦄} {dψ : ⊢ᴸᴷ¹ Γ + ⦃ψ⦄} :
      IsCutFree dφ → IsCutFree dψ → IsCutFree (dφ.and dψ)
  | all {d : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free φ⦄} : IsCutFree d → IsCutFree d.all
  | exs (t) {d : ⊢ᴸᴷ¹ Γ + ⦃φ/[t]⦄} : IsCutFree d → IsCutFree d.exs
  | contraction {d : ⊢ᴸᴷ¹ Γ + ⦃φ, φ⦄} : IsCutFree d → IsCutFree d.contraction
  | weakening {d : ⊢ᴸᴷ¹ Γ} : IsCutFree d → IsCutFree (d.weakening (φ := φ))

attribute [simp] IsCutFree.identity IsCutFree.verum

variable {Γ Δ : LK.Sequent L}

@[simp] lemma isCutFree_or_iff {d : ⊢ᴸᴷ¹ Γ + ⦃φ, ψ⦄} :
    IsCutFree d.or ↔ IsCutFree d := by
  constructor
  · intro h
    refine h.rec
      (motive := fun {_} d _ ↦ match d with | .or d => IsCutFree d | _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp_all
  · exact .or

@[simp] lemma isCutFree_and_iff {dφ : ⊢ᴸᴷ¹ Γ + ⦃φ⦄} {dψ : ⊢ᴸᴷ¹ Γ + ⦃ψ⦄} :
    IsCutFree (dφ.and dψ) ↔ IsCutFree dφ ∧ IsCutFree dψ := by
  constructor
  · rintro h
    refine h.rec
      (motive := fun {_} d _ ↦
        match d with | .and dφ dψ => IsCutFree dφ ∧ IsCutFree dψ | _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp_all
  · rintro ⟨hφ, hψ⟩
    exact hφ.and hψ

@[simp] lemma isCutFree_all_iff {d : ⊢ᴸᴷ¹ Γ⁺ + ⦃Rewriting.free φ⦄} :
    IsCutFree d.all ↔ IsCutFree d := by
  constructor
  · intro h
    refine h.rec (motive := fun {_} d _ ↦ match d with | .all d => IsCutFree d | _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp_all
  · exact .all

@[simp] lemma isCutFree_exs_iff {d : ⊢ᴸᴷ¹ Γ + ⦃φ/[t]⦄} :
    IsCutFree d.exs ↔ IsCutFree d := by
  constructor
  · intro h
    refine h.rec (motive := fun {_} d _ ↦ match d with | .exs d => IsCutFree d | _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp_all
  · exact .exs t

@[simp] lemma isCutFree_contraction_iff {d : ⊢ᴸᴷ¹ Γ + ⦃φ, φ⦄} :
    IsCutFree d.contraction ↔ IsCutFree d := by
  constructor
  · intro h
    refine h.rec
      (motive := fun {_} d _ ↦ match d with | .contraction d => IsCutFree d | _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp_all
  · exact .contraction

@[simp] lemma isCutFree_weakening_iff {d : ⊢ᴸᴷ¹ Γ} :
    IsCutFree (d.weakening (φ := φ)) ↔ IsCutFree d := by
  constructor;
  · intro h;
    refine h.rec
      (motive := fun {_} d _ ↦ match d with | .weakening d => IsCutFree d | _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;
    all_goals simp_all;
  · exact .weakening;

@[simp] lemma IsCutFree.cast {d : ⊢ᴸᴷ¹ Γ} {e : Γ = Δ} :
    IsCutFree (.cast d e) ↔ IsCutFree d := by rcases e; rfl

@[simp] lemma IsCutFree.not_cut (dp : ⊢ᴸᴷ¹ Γ + ⦃φ⦄) (dn : ⊢ᴸᴷ¹ Δ + ⦃∼φ⦄) :
    ¬IsCutFree (dp.cut dn) := by
  intro h
  refine h.rec
    (motive := fun {_} d _ ↦ match d with | .cut _ _ => False | _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma isCutFree_rewrite_iff_isCutFree {f : ℕ → SyntacticTerm L} {d : ⊢ᴸᴷ¹ Γ} :
    IsCutFree (rewrite f d) ↔ IsCutFree d := by
  induction d generalizing f <;> simp [rewrite, *]

@[simp] lemma isCutFree_map_iff_isCutFree {f : ℕ → ℕ} {d : ⊢ᴸᴷ¹ Γ} :
    IsCutFree (LK.Derivation.map d f) ↔ IsCutFree d := isCutFree_rewrite_iff_isCutFree

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma IsCutFree.generalizeByNewVar_isCutFree {φ : Semiproposition L 1} (hp : ¬φ.FVar? m)
    (hΔ : ∀ ψ ∈ Δ, ¬ψ.FVar? m) (d : ⊢ᴸᴷ¹ Δ + ⦃φ/[&m]⦄) :
    IsCutFree (generalizeByNewVar hp hΔ d) ↔ IsCutFree d := by simp [generalizeByNewVar]

@[simp] lemma isCutFree_structuralCast_iff {d : ⊢ᴸᴷ¹ Γ} {e : Γ = Δ} :
    IsCutFree (Structural.cast d e) ↔ IsCutFree d := by rcases e; rfl

lemma IsCutFree.weakenMany {d : ⊢ᴸᴷ¹ Γ} (hd : IsCutFree d) (t : Δ.Traversal) :
    IsCutFree (Structural.weakenMany t d) := by
  induction t with
  | zero => simpa [Structural.weakenMany]
  | succ φ t ih => exact isCutFree_structuralCast_iff.mpr ih.weakening

lemma IsCutFree.absorb [L.DecidableEq] {d : ⊢ᴸᴷ¹ Γ + ⦃φ⦄} (hd : IsCutFree d) (h : φ ∈ Γ) :
    IsCutFree (Structural.absorb d h) :=
  isCutFree_structuralCast_iff.mpr <| .contraction <| isCutFree_structuralCast_iff.mpr hd

lemma IsCutFree.ofSubset_go [L.DecidableEq] (t : Γ.Traversal) (h : Γ ⊆ Δ)
    {d : ⊢ᴸᴷ¹ Δ + Γ} (hd : IsCutFree d) :
    IsCutFree (Structural.ofSubset.go t h d) := by
  induction t with
  | zero => simpa [Structural.ofSubset.go]
  | succ φ t ih => exact ih _ (IsCutFree.absorb (by simpa) _)

@[simp] lemma IsCutFree.contra [L.DecidableEq] {d : ⊢ᴸᴷ¹ Δ} (hd : IsCutFree d) (t : Γ.Traversal)
    (h : Δ ⊆ Γ) : IsCutFree (d.contra t h) :=
  .ofSubset_go _ _ (by simpa using hd.weakenMany t)

@[simp] lemma isCutFree_unshift_iff {d : ⊢ᴸᴷ¹ Γ⁺} : IsCutFree d.unshift ↔ IsCutFree d := by
  simp [unshift]

end LK.Derivation

end FFL.FirstOrder
