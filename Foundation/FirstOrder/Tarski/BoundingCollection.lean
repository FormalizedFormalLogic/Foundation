module

public import Foundation.FirstOrder.Syntax.Classical.BoundingCollection
public import Foundation.FirstOrder.Tarski.HierarchicalDefinability.PrenexDefinable

/-!
# Models of collection over a bounding

## References

- [HP98]
- [Bus98, pp. 84-85]
-/

@[expose] public section

namespace FFL.FirstOrder.Bounding

open scoped Bounding

open HierarchySymbol

variable {L : Language} {ℬ : Bounding L} {M : Type*} [Nonempty M] [Tarski.Structure L M]
         {Γ Γ' : Polarity} {n m k : ℕ}

lemma DirectedAxiom.directed [M↓[L] ⊧* ℬ.DirectedAxiom] (R : ℬ) :
    ∀ x y : M, ∃ z, R.val.val ![x, z] ∧ R.val.val ![y, z] := by
  simpa [models_iff] using Theory.models (T := ℬ.DirectedAxiom) M ⟨R, rfl⟩;

lemma CoveringAxiom.covering [M↓[L] ⊧* ℬ.CoveringAxiom] (R : ℬ) :
    ∀ b : M, ∃ b', ∀ v, R.val.val ![v, b] → ∀ y, R.val.val ![y, v] → R.val.val ![y, b'] := by
  simpa [models_iff] using Theory.models (T := ℬ.CoveringAxiom) M ⟨R, rfl⟩;

section

variable {C C' : Semiformula L ℕ 2 → Prop}

lemma CollectionScheme.collection [M↓[L] ⊧* ℬ.CollectionScheme C] (R' R : ℬ) {P : M → M → Prop}
    (hP : ∃ e : ℕ → M, ∃ φ : Semiformula L ℕ 2, C φ ∧ ∀ x y, P x y ↔ φ.Eval ![x, y] e)
    (a : M) (h : ∀ x, R'.val.val ![x, a] → ∃ y, P x y) :
    ∃ b, ∀ x, R'.val.val ![x, a] → ∃ y, R.val.val ![y, b] ∧ P x y := by
  obtain ⟨e, φ, hφ, hP⟩ := hP;
  have h₁ : ∀ (e : ℕ → M) (a : M), (∀ x, R'.val.val ![x, a] → ∃ y, φ.Eval ![x, y] e) →
      ∃ b, ∀ x, R'.val.val ![x, a] → ∃ y, R.val.val ![y, b] ∧ φ.Eval ![x, y] e := by
    simpa [models_iff, Semiformula.eval_univCl, collectionAxiom] using
      Theory.models (T := ℬ.CollectionScheme C) M (mem_CollectionScheme_of_mem R' R hφ);
  simpa [hP] using h₁ e a (by simpa [hP] using h);

lemma CollectionScheme.models_of_exists_eval_iff [M↓[L] ⊧* ℬ.CollectionScheme C']
    (h : ∀ φ, C φ → ∃ ψ, C' ψ ∧
      ∀ (e : Fin 2 → M) (f : ℕ → M), φ.Eval e f ↔ ψ.Eval e f) :
    M↓[L] ⊧* ℬ.CollectionScheme C := by
  apply Semantics.modelsSet_iff.mpr;
  rintro _ ⟨R', R, φ, hφ, rfl⟩;
  obtain ⟨ψ, hψ, H⟩ := h φ hφ;
  simpa [models_iff, Semiformula.eval_univCl, collectionAxiom, H] using
    Theory.models (T := ℬ.CollectionScheme C') M (mem_CollectionScheme_of_mem R' R hψ);

end

lemma models_CollectionScheme_iff :
    M↓[L] ⊧* ℬ.CollectionScheme (ℬ.Hierarchy Γ n) ↔
      ∀ (R' R : ℬ) (P : M → M → Prop), Γ-[ℬ, n].DefinableRel P → ∀ a : M,
        (∀ x, R'.val.val ![x, a] → ∃ y, P x y) →
          ∃ b, ∀ x, R'.val.val ![x, a] → ∃ y, R.val.val ![y, b] ∧ P x y := by
  constructor;
  · intro _ R' R P hP;
    obtain ⟨φ, hφ⟩ := hP;
    obtain ⟨e, g, H⟩ := φ.val.exists_eval_rewriteMap_iff;
    exact CollectionScheme.collection (C := ℬ.Hierarchy Γ n) R' R
      ⟨e, _, φ.polarity_prop.rew _, fun x y ↦ ((H ![x, y]).trans hφ.iff).symm⟩;
  · intro H;
    apply Semantics.modelsSet_iff.mpr;
    rintro _ ⟨R', R, φ, hφ, rfl⟩;
    simpa [models_iff, Semiformula.eval_univCl, collectionAxiom] using
      fun e ↦ H R' R _ (definableRel_of_hierarchy hφ e);

lemma models_CollectionScheme_prenexHierarchy_of_le (h : n ≤ m)
    [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy Γ m)] :
    M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy Γ n) := by
  exact CollectionScheme.models_of_exists_eval_iff fun _ hφ ↦
    (hφ.exists_eval_iff_of_le h).imp fun _ h ↦ ⟨h.1, h.2 M⟩;

lemma models_CollectionScheme_prenexHierarchy_of_lt (h : n < m)
    [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy Γ m)] :
    M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy Γ' n) := by
  exact CollectionScheme.models_of_exists_eval_iff fun _ hφ ↦
    (hφ.exists_eval_iff_of_lt Γ h).imp fun _ h ↦ ⟨h.1, h.2 M⟩;

section

variable [M↓[L] ⊧* ℬ.DirectedAxiom]

lemma directedCollection_of_models [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚷 n)] (R : ℬ) :
    DirectedCollection R M (n + 1) where
  directed _ := DirectedAxiom.directed R
  collection t ht R' φ a h := by
    have : M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚷 t) :=
      models_CollectionScheme_prenexHierarchy_of_le (Nat.le_of_lt_succ ht);
    have hP : ℬ.PrenexDefinableRel 𝚷 t fun x y : M ↦ φ.val.Eval ![y, x] id :=
      ⟨φ.val ⇜ ![#1, #0], φ.val_prenexHierarchy.rew _, fun v ↦ by simp [Semiformula.eval_substs]⟩;
    obtain ⟨e, ψ, hψ, H⟩ := hP.exists_eval_iff;
    exact CollectionScheme.collection (C := ℬ.PrenexHierarchy 𝚷 t) R' R
      ⟨e, ψ, hψ, fun x y ↦ H ![x, y]⟩ a h;

lemma directedCollection_of_models_prenexHierarchy (Γ : Polarity)
    [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy Γ n)] (R : ℬ) :
    DirectedCollection R M n := by
  rcases n with _ | n;
  · exact ⟨by simp, by simp⟩;
  · have : M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚷 n) :=
      models_CollectionScheme_prenexHierarchy_of_lt (Γ := Γ) n.lt_succ_self;
    exact directedCollection_of_models R;

/-- - [Bus98, pp. 84-85] -/
theorem models_CollectionScheme_hierarchy_of_prenexHierarchy
    [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy Γ n)] :
    M↓[L] ⊧* ℬ.CollectionScheme (ℬ.Hierarchy Γ n) := by
  apply models_CollectionScheme_iff.mpr;
  intro R' R P hP;
  obtain ⟨e, φ, hφ, H⟩ := (PrenexDefinable.of_definable
    (directedCollection_of_models_prenexHierarchy Γ R) hP).exists_eval_iff;
  exact CollectionScheme.collection (C := ℬ.PrenexHierarchy Γ n) R' R
    ⟨e, φ, hφ, fun x y ↦ H ![x, y]⟩;

variable [M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚷 n)]

lemma exists_pi_definable_iff (R : ℬ) {P : (Fin k → M) → Prop} (hP : 𝚺-[ℬ, n + 1].Definable P) :
    ∃ Q : (Fin (k + 1) → M) → Prop, 𝚷-[ℬ, n].Definable Q ∧ ∀ v, P v ↔ ∃ w, Q (w :> v) := by
  obtain ⟨φ, hφ⟩ := hP;
  obtain ⟨ψ, hψ⟩ := AlternatingPrenex.exists_eval_iff_of_hierarchy R φ.sigma_prop;
  exact ⟨_, .mkPolarity ψ.sigmaInv.val AlternatingPrenex.val_hierarchy fun _ ↦ .rfl,
    fun v ↦ hφ.iff.symm.trans <| (hψ M (directedCollection_of_models R) v id).trans <|
      ψ.models_sigmaInv v⟩;

theorem models_CollectionScheme_sigma_succ_of_pi [M↓[L] ⊧* ℬ.CoveringAxiom] :
    M↓[L] ⊧* ℬ.CollectionScheme (ℬ.Hierarchy 𝚺 (n + 1)) := by
  apply models_CollectionScheme_iff.mpr;
  intro R' R P hP a h;
  obtain ⟨Q, hQ, H⟩ := exists_pi_definable_iff R hP;
  have hS : 𝚷-[ℬ, n].DefinableRel fun x v : M ↦
      ∃ y, R.val.val ![y, v] ∧ ∃ z, R.val.val ![z, v] ∧ Q ![z, x, y] := by
    have h₁ : 𝚷-[ℬ, n].DefinableRel₃ fun y x v : M ↦ ∃ z, R.val.val ![z, v] ∧ Q ![z, x, y] := by
      simpa using Definable.bexs R.prop (P := fun w z ↦ Q ![z, w 1, w 0])
        ((hQ.retraction ![0, 2, 1]).of_iff fun w ↦
          .of_eq <| congrArg Q <| funext <| by simp [Fin.forall_fin_succ]) #2;
    simpa using Definable.bexs R.prop
      (P := fun w y ↦ ∃ z, R.val.val ![z, w 1] ∧ Q ![z, w 0, y]) h₁ #1;
  obtain ⟨b, hb⟩ := (models_CollectionScheme_iff (Γ := 𝚷)).mp
    models_CollectionScheme_hierarchy_of_prenexHierarchy R' R _ hS a <| by
      intro x hx;
      obtain ⟨y, hy⟩ := h x hx;
      obtain ⟨z, hz⟩ := (H ![x, y]).mp hy;
      obtain ⟨v, hyv, hzv⟩ := DirectedAxiom.directed R y z;
      exact ⟨v, y, hyv, z, hzv, hz⟩;
  obtain ⟨b', hb'⟩ := CoveringAxiom.covering R b;
  use b';
  intro x hx;
  obtain ⟨v, hvb, y, hyv, z, _, hz⟩ := hb x hx;
  exact ⟨y, hb' v hvb y hyv, (H ![x, y]).mpr ⟨z, hz⟩⟩;

end

end FFL.FirstOrder.Bounding
