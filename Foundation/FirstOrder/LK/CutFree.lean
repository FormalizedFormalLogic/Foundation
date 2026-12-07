module

public import Foundation.FirstOrder.LK.Basic
public import Foundation.FirstOrder.Syntax.Classical.ReplaceTerm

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

lemma IsCutFree.derivable_replaceTerm [L.DecidableEq] {S : Set (Σ k, L.Func k)} {d : ⊢ᴸᴷ¹ Δ}
    (hd : IsCutFree d) (hΔ : ∀ φ ∈ Δ, φ.Pure S) {t : SyntacticTerm L} (ht : t.Foreign S)
    (u : SyntacticTerm L) : LK.Derivable (Δ.map (·.replaceTerm t u)) := by
  have hc {Δ Δ' : LK.Sequent L} (e : Δ = Δ') (h : LK.Derivable Δ) : LK.Derivable Δ' := e ▸ h;
  induction hd generalizing t u with
  | identity r v => exact ⟨(LK.Derivation.identity r fun i ↦ (v i).replaceTerm t u).cast (by simp)⟩
  | verum => exact ⟨LK.Derivation.verum.cast (by simp)⟩
  | @or Γ φ ψ _ _ ih =>
    exact hc (by simp) (LK.Derivable.or (Γ := Γ.map (·.replaceTerm t u))
      (φ := φ.replaceTerm t u) (ψ := ψ.replaceTerm t u)
      (hc (by simp) (ih (by simp [or_imp, forall_and] at hΔ ⊢; tauto) ht u)))
  | @and Γ φ ψ _ _ _ _ ih₁ ih₂ =>
    exact hc (by simp) (LK.Derivable.and (Γ := Γ.map (·.replaceTerm t u))
      (φ := φ.replaceTerm t u) (ψ := ψ.replaceTerm t u)
      (hc (by simp) (ih₁ (by simp [or_imp, forall_and] at hΔ ⊢; tauto) ht u))
      (hc (by simp) (ih₂ (by simp [or_imp, forall_and] at hΔ ⊢; tauto) ht u)))
  | @all Γ φ _ _ ih =>
    have ht' : (Rew.shift t).Foreign S := by cases t <;> simp_all [Rew.func];
    have hp : ∀ χ ∈ Γ⁺ + ⦃Rewriting.free φ⦄, χ.Pure S := by
      simp only [Rewriting.shifts, Multiset.mem_add, Multiset.mem_map, Multiset.mem_atom_iff];
      rintro _ (⟨χ, hχ, rfl⟩ | rfl);
      · exact (hΔ χ (by simp [hχ])).shift;
      · exact Semiformula.Pure.free (hΔ (∀¹ φ) (by simp));
    exact hc (by simp) (LK.Derivable.all (Γ := Γ.map (·.replaceTerm t u))
      (φ := φ.replaceTerm (Rew.bShift t) (Rew.bShift u))
      (hc (by simp [Rewriting.shifts, Multiset.map_map, Semiformula.replaceTerm_shift,
        Semiformula.replaceTerm_free]) (ih hp ht' (Rew.shift u))))
  | @exs Γ φ s _ _ ih =>
    have hφ : φ.Pure S := hΔ (∃¹ φ) (by simp);
    have hp : ∀ χ ∈ Γ + ⦃φ/[s]⦄, χ.Pure S := by
      simpa [or_imp, forall_and] using ⟨fun χ hχ ↦ hΔ χ (by simp [hχ]), hφ.subst (by simp)⟩;
    exact hc (by simp) (LK.Derivable.exs (Γ := Γ.map (·.replaceTerm t u))
      (φ := φ.replaceTerm (Rew.bShift t) (Rew.bShift u)) (s.replaceTerm t u)
      (hc (by simp [Semiformula.replaceTerm_subst hφ ht]) (ih hp ht u)))
  | @contraction Γ φ _ _ ih =>
    obtain ⟨d⟩ := ih (by simp [or_imp, forall_and] at hΔ ⊢; tauto) ht u;
    exact ⟨(LK.Derivation.contraction (Γ := Γ.map (·.replaceTerm t u))
      (φ := φ.replaceTerm t u) (d.cast (by simp))).cast (by simp)⟩
  | @weakening Γ φ _ _ ih =>
    obtain ⟨d⟩ := ih (by simp [or_imp, forall_and] at hΔ ⊢; tauto) ht u;
    exact ⟨(d.weakening (φ := φ.replaceTerm t u)).cast (by simp)⟩

end LK.Derivation

end FFL.FirstOrder
