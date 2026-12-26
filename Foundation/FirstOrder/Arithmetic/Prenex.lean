module

public import Foundation.FirstOrder.Arithmetic.Collection.Basic
public import Foundation.FirstOrder.Arithmetic.Definability.Hierarchy
public import Foundation.FirstOrder.Syntax.Classical.BoundingPrenex

/-!
# Prenex normal form for the arithmetical hierarchy

For `𝗕𝚺 s ⪯ T`, every `ℬ[<, ℒₒᵣ].Hierarchy Γ s` formula `φ` is `T`-provably
equivalent to `φ₀.toPrenex Γ s` for some `φ₀ : ℬ[<, ℒₒᵣ].Semisentence (n + s)`.

## References

- [HP98]
-/

@[expose] public section

open FFL

namespace FFL.FirstOrder

namespace Arithmetic

lemma directedCollection_of_models (V : Type*) [ORingStructure V] (Γ : Polarity) (s : ℕ)
    [V↓[ℒₒᵣ] ⊧* 𝗕 Γ s] :
    Bounding.DirectedCollection (ℬ := ℬ[<, ℒₒᵣ]) ⟨Semiformula.Operator.LT.lt, rfl⟩ V s where
  directed _ x y := by
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕 Γ s);
    use max x y + 1;
    simp [Arithmetic.lt_succ_iff_le];
  collection t ht R' φ a h := by
    obtain ⟨_, rfl⟩ := R';
    have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 t := models_CollectionOnPrenexHierarchy_of_lt (Γ' := Γ) ht;
    simpa using CollectionOnPrenexHierarchy.collection 𝚷 t
      (.of_prenexHierarchy φ.val_prenexHierarchy ![] id) a (by simpa using h);

end Arithmetic

namespace Bounding.AlternatingPrenex

open Arithmetic

theorem models_exists_prenex {ξ : Type*} {Γ Γ' : Polarity} {s n : ℕ} {φ : ArithmeticSemiformula ξ n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
  ∃ φ' : ℬ[<, ℒₒᵣ].AlternatingPrenex Γ s ξ n,
    ∀ (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗕 Γ' s],
      ∀ (e : Fin n → V) (f : ξ → V), Semiformula.Eval e f φ ↔ Semiformula.Eval e f φ'.val :=
  (exists_eval_iff_of_hierarchy ⟨_, rfl⟩ h).imp fun _ hφ' V _ _ ↦
    hφ' V (directedCollection_of_models V Γ' s)

end Bounding.AlternatingPrenex

namespace Bounding.Hierarchy

open Arithmetic

variable {Γ : Polarity} {s n : ℕ}

noncomputable def prenex {ξ : Type*} {φ : ArithmeticSemiformula ξ n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) : ℬ[<, ℒₒᵣ].AlternatingPrenex Γ s ξ n :=
  (AlternatingPrenex.models_exists_prenex.{_, 0} (Γ' := 𝚺) h).choose

lemma models_prenex {ξ : Type*} {φ : ArithmeticSemiformula ξ n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) (e : Fin n → ℕ) (f : ξ → ℕ) :
    Semiformula.Eval e f h.prenex.val ↔ Semiformula.Eval e f φ :=
  ((AlternatingPrenex.models_exists_prenex (Γ' := 𝚺) h).choose_spec ℕ e f).symm

lemma provable_prenex (T : ArithmeticTheory) [𝗕𝚺s ⪯ T] {φ : ArithmeticSemisentence n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) : T ⊢ ∀¹* (φ 🡘 h.prenex.val) := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := eq_weakerThan_of_BSigma (n := s);
  apply provable_iff_of_models_iff.{0};
  intro V _ _ e;
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 s := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* T);
  exact (AlternatingPrenex.models_exists_prenex (Γ' := 𝚺) h).choose_spec V e Empty.elim;

end Bounding.Hierarchy

namespace Arithmetic

section

variable {Γ : Polarity} {s : ℕ} (T : ArithmeticTheory) [𝗕𝚺s ⪯ T]
         {n : ℕ} {φ : ArithmeticSemisentence n}

theorem exists_prenex_of_hierarchy (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
  ∃ φ' : ℬ[<, ℒₒᵣ].AlternatingPrenex Γ s Empty n, T ⊢ ∀¹* (φ 🡘 φ'.val) := ⟨_, h.provable_prenex T⟩

theorem exists_matrix_provable (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
  ∃ φ₀ : ℬ[<, ℒₒᵣ].Semisentence (n + s), T ⊢ ∀¹* (φ 🡘 φ₀.val.toPrenex Γ s) := by
  obtain ⟨_, hφ'⟩ := exists_prenex_of_hierarchy T h;
  exact ⟨_, by simpa [Bounding.AlternatingPrenex.val] using hφ'⟩;

theorem exists_prenexHierarchy_of_hierarchy (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) :
  ∃ ψ : ArithmeticSemisentence n, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s ψ ∧ T ⊢ ∀¹* (φ 🡘 ψ) := by
  obtain ⟨φ', hφ'⟩ := exists_prenex_of_hierarchy T h;
  exact ⟨φ'.val, Bounding.AlternatingPrenex.val_prenexHierarchy, hφ'⟩;

end

lemma PrenexDefinable.of_definable {V : Type*} [ORingStructure V] {Γ Γ' : Polarity} {s k : ℕ}
    [V↓[ℒₒᵣ] ⊧* 𝗕 Γ' s] {P : (Fin k → V) → Prop} (hP : Γᴬ_[s].Definable P) :
    PrenexDefinable Γ s P := by
  obtain ⟨φ, hφ⟩ := hP;
  obtain ⟨θ, hθ⟩ := Bounding.AlternatingPrenex.models_exists_prenex (Γ' := Γ') φ.polarity_prop;
  exact ⟨θ.val, Bounding.AlternatingPrenex.val_prenexHierarchy,
    fun v ↦ (hθ V v id).symm.trans hφ.iff⟩;

end Arithmetic

end FFL.FirstOrder
