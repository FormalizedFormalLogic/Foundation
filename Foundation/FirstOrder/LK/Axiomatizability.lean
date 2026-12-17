module

public import Foundation.FirstOrder.LK.Basic

/-!
# Axiomatizability

Axiomatizability and finite axiomatizability of theories.

## References

- [Lin97]
- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder

open _root_.FFL.Entailment

variable {L : Language} {T U : Theory L}

/-- `T` is axiomatized by `U` through sentences satisfying `C`: every member of `U` satisfies `C`,
and `T` proves exactly the theorems of `U`. -/
structure AxiomatizableBy (C : Sentence L → Prop) (T U : Theory L) : Prop where
  forall_mem : ∀ σ ∈ U, C σ
  equiv : T ≊ U

/-- `T` is axiomatized by the sentences satisfying `C`. The axioms of `T` itself need not
satisfy `C`. -/
def Axiomatizable (C : Sentence L → Prop) (T : Theory L) : Prop :=
  ∃ U : Theory L, AxiomatizableBy C T U

/-- `T` is finitely axiomatized by `U`: `U` is finite and proves exactly the theorems of `T`. -/
structure FiniteAxiomatizableBy (T U : Theory L) : Prop where
  finite : U.Finite
  equiv : T ≊ U

lemma FiniteAxiomatizableBy.finiteAxiomatizable (h : FiniteAxiomatizableBy T U) :
    FiniteAxiomatizable T := ⟨U, h.finite, h.equiv.symm⟩

/-- Finitely many theorems of `T` follow from finitely many axioms of `T`. -/
lemma Theory.exists_finite_subset_weakerThan (hU : U.Finite) (h : U ⪯ T) :
    ∃ F ⊆ T, F.Finite ∧ U ⪯ F := by
  have (σ : U) : ∃ F : Theory L, F ⊆ T ∧ F.Finite ∧ F ⊢ σ.val := by
    obtain ⟨F, hF, hfin, hσ⟩ := Compact.finite_provable (h.pbl <| by_axm σ.prop)
    use F, hF, by simpa using hfin
  choose F hF hfin hσ using this
  have := hU.to_subtype
  use ⋃ σ, F σ, Set.iUnion_subset hF, Set.finite_iUnion hfin
  exact WeakerThan.ofAxm! fun {σ} hσU ↦
    Axiomatized.weakening (Set.subset_iUnion F ⟨σ, hσU⟩) (hσ ⟨σ, hσU⟩)

lemma finiteAxiomatizable_iff_exists_finite_subset :
    FiniteAxiomatizable T ↔ ∃ F : Theory L, F ⊆ T ∧ F.Finite ∧ T ≊ F := by
  constructor
  · rintro ⟨U, hU, hUT⟩
    obtain ⟨F, hFT, hF, hUF⟩ := Theory.exists_finite_subset_weakerThan hU hUT.le
    exact ⟨F, hFT, hF, Equiv.antisymm_iff.mpr ⟨hUT.symm.le.trans hUF, WeakerThan.ofSubset hFT⟩⟩
  · rintro ⟨F, -, hF, hTF⟩
    exact ⟨F, hF, hTF.symm⟩

lemma finiteAxiomatizable_iff_exists_finset :
    FiniteAxiomatizable T ↔ ∃ F : Finset (Sentence L), ↑F ⊆ T ∧ T ≊ (↑F : Theory L) := by
  constructor
  · intro h
    obtain ⟨F, hsub, hfin, heq⟩ := finiteAxiomatizable_iff_exists_finite_subset.mp h
    exact ⟨hfin.toFinset, by simpa using hsub, by simpa using heq⟩
  · rintro ⟨F, -, heq⟩
    exact ⟨F, F.finite_toSet, heq.symm⟩

lemma equiv_singleton_Fconj (F : Finset (Sentence L)) :
    ({F.conj} : Theory L) ≊ (↑F : Theory L) := by
  classical
  apply Equiv.antisymm_iff.mpr
  and_intros <;> apply WeakerThan.ofAxm!
  · rintro σ (rfl : σ = F.conj)
    exact FConj_iff_forall_provable.mpr fun _ hφ ↦ by_axm hφ
  · intro σ hσ
    exact mdp (left_Fconj_intro (show σ ∈ F by simpa using hσ)) (by_axm rfl)

lemma finiteAxiomatizable_iff_exists_sentence :
    FiniteAxiomatizable T ↔ ∃ σ : Sentence L, T ≊ ({σ} : Theory L) := by
  constructor
  · intro h
    obtain ⟨F, -, heq⟩ := finiteAxiomatizable_iff_exists_finset.mp h
    exact ⟨F.conj, heq.trans (equiv_singleton_Fconj F).symm⟩
  · rintro ⟨σ, heq⟩
    exact ⟨{σ}, by simp, heq.symm⟩

/-- The single sentence axiomatizing `T`: the conjunction of the finite theory `U`. -/
noncomputable def FiniteAxiomatizableBy.conj (h : FiniteAxiomatizableBy T U) : Sentence L :=
  h.finite.toFinset.conj

lemma FiniteAxiomatizableBy.equiv_singleton (h : FiniteAxiomatizableBy T U) :
    T ≊ ({h.conj} : Theory L) :=
  h.equiv.trans <| by
    have e : (↑h.finite.toFinset : Theory L) = U := by simp
    exact (e ▸ equiv_singleton_Fconj h.finite.toFinset).symm

lemma not_finiteAxiomatizable_iff :
    ¬FiniteAxiomatizable T ↔ ∀ F : Theory L, F ⊆ T → F.Finite → F ⪱ T := by
  rw [finiteAxiomatizable_iff_exists_finite_subset]
  constructor
  · intro h F hsub hfin
    have hle : F ⪯ T := WeakerThan.ofSubset hsub
    exact ⟨hle, fun hle' ↦ h ⟨F, hsub, hfin, Equiv.antisymm_iff.mpr ⟨hle', hle⟩⟩⟩
  · rintro h ⟨F, hsub, hfin, heq⟩
    exact (h F hsub hfin).notWT (Equiv.antisymm_iff.mp heq).1

end FFL.FirstOrder
