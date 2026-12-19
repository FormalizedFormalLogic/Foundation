module

public import Foundation.FirstOrder.Arithmetic.HFS.Basic
public import Foundation.FirstOrder.SetTheory.Z.Basic
public import Foundation.FirstOrder.LK.Interpretation

/-!
# Ackermann translation of set theory into arithmetic

## References

- [KW07, Sections 3 and 7]
-/

@[expose] public section

namespace FFL.FirstOrder

namespace SetTheory

/-- The infinity sentence used in BST. -/
def Axiom.infinity : SetTheorySentence :=
  “∃ I, (∀ e, !isEmpty e → e ∈ I) ∧
    (∀ x ∈ I, ∀ x', !isSucc x' x → x' ∈ I)”

lemma infinity_mem_basicSetTheory : Axiom.infinity ∈ 𝗕𝗦𝗧 := IsBasicSetTheoryAxiom.infinity

/-- BST with the infinity axiom removed. -/
def BasicSetTheoryMinusInfinity : SetTheory := 𝗕𝗦𝗧 \ {Axiom.infinity}

lemma basicSetTheoryMinusInfinity_subset : BasicSetTheoryMinusInfinity ⊆ 𝗕𝗦𝗧 :=
  Set.sdiff_subset

instance : 𝗘𝗤 ℒₛₑₜ ⪯ BasicSetTheoryMinusInfinity :=
  Entailment.WeakerThan.ofSubset fun φ h ↦ by
    use IsBasicSetTheoryAxiom.equality φ h
    cases h with
    | refl => simp [Axiom.infinity, Theory.Eq.refl]
    | symm => simp [Axiom.infinity, Theory.Eq.symm]
    | trans => simp [Axiom.infinity, Theory.Eq.trans]
    | funcExt f => exact Empty.elim f
    | relExt r =>
      cases r <;> simp [Axiom.infinity, Theory.Eq.relExt, allClosure]

/-- BST with infinity replaced by its negation. -/
def FiniteBasicSetTheory : SetTheory := BasicSetTheoryMinusInfinity ∪ {∼Axiom.infinity}

instance : BasicSetTheoryMinusInfinity ⪯ FiniteBasicSetTheory :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left

instance : 𝗘𝗤 ℒₛₑₜ ⪯ FiniteBasicSetTheory :=
  Entailment.WeakerThan.trans
    (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ BasicSetTheoryMinusInfinity) inferInstance

/-- BST with negated infinity and choice. -/
def FiniteBasicSetTheoryChoice : SetTheory := FiniteBasicSetTheory ∪ 𝗔𝗖

instance : FiniteBasicSetTheory ⪯ FiniteBasicSetTheoryChoice :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left

instance : 𝗔𝗖 ⪯ FiniteBasicSetTheoryChoice :=
  Entailment.WeakerThan.ofSubset Set.subset_union_right

instance : BasicSetTheoryMinusInfinity ⪯ FiniteBasicSetTheoryChoice :=
  Entailment.WeakerThan.trans
    (inferInstance : BasicSetTheoryMinusInfinity ⪯ FiniteBasicSetTheory) inferInstance

instance : 𝗘𝗤 ℒₛₑₜ ⪯ FiniteBasicSetTheoryChoice :=
  Entailment.WeakerThan.trans
    (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ FiniteBasicSetTheory) inferInstance

end SetTheory

namespace Arithmetic

open scoped FFL.FirstOrder.Arithmetic

/-- Ackermann's translation, using the binary membership relation of HFS. -/
def ackermannTranslation : DirectTranslation 𝗜𝚺₁ ℒₛₑₜ where
  domain := ⟨“x. ⊤”⟩
  rel
    | .eq => ⟨“x y. x = y”⟩
    | .mem => ⟨bitDef.val⟩
  func f := Empty.elim f
  domain_nonempty := complete.{0} _ _ fun M _ _ ↦ by
    simp [models_iff, Semiformula.Operator.val]
  func_defined f := Empty.elim f
  preserve_eq := complete.{0} _ _ fun M _ _ ↦ by
    simp [models_iff, Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]

namespace ackermannTranslation

@[simp] lemma domain_eq : ackermannTranslation.domain = ⟨“x. ⊤”⟩ := rfl

@[simp] lemma rel_eq : ackermannTranslation.rel Language.Set.Rel.eq = ⟨“x y. x = y”⟩ := rfl

@[simp] lemma rel_mem : ackermannTranslation.rel Language.Set.Rel.mem = ⟨bitDef.val⟩ := rfl

variable {M : Type*} [ORingStructure M]

@[simp] lemma dom (x : M) : ackermannTranslation.Dom x := by
  simp [DirectTranslation.Dom, Semiformula.Operator.val]

/-- The interpreted domain is equivalent to the underlying arithmetic model. -/
def modelEquiv : ackermannTranslation.Model M ≃ M where
  toFun x := x.val
  invFun x := ⟨x, dom x⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

variable [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance : Membership (ackermannTranslation.Model M) (ackermannTranslation.Model M) :=
  ⟨fun y x ↦ (x : M) ∈ (y : M)⟩

@[simp] lemma mem_iff {x y : ackermannTranslation.Model M} :
    x ∈ y ↔ (x : M) ∈ (y : M) := Iff.rfl

lemma rel_mem_iff (v : Fin 2 → ackermannTranslation.Model M) :
    Tarski.Structure.rel (L := ℒₛₑₜ) Language.Set.Rel.mem v ↔
      (v 0 : M) ∈ (v 1 : M) := by
  simp [DirectTranslation.Model.rel_iff, Semiformula.Operator.val,
    Matrix.fun_eq_vec_two (v := fun i ↦ (v i : M))]

instance : Tarski.Structure.Mem ℒₛₑₜ (ackermannTranslation.Model M) where
  mem x y := rel_mem_iff ![x, y]

instance : ackermannTranslation.Model M ≡ₑ[ℒₛₑₜ] M :=
  Tarski.Structure.ElementaryEquiv.of_equiv
    (s₁ := DirectTranslation.Model.struc ackermannTranslation M)
    (s₂ := SetTheory.standardStructure M) modelEquiv
    (by
      intro k r v w h
      cases r with
      | eq =>
        change ((v 0 : M) = (v 1 : M)) ↔ w 0 = w 1
        simp [← h 0, ← h 1, modelEquiv]
      | mem =>
        change (⟨bitDef.val⟩ : Semiformula.Operator ℒₒᵣ 2).val
          (fun i ↦ (v i : M)) ↔ w 0 ∈ w 1
        simp [Semiformula.Operator.val, ← h 0, ← h 1, modelEquiv,
          Matrix.fun_eq_vec_two (v := fun i ↦ (v i : M))])
    (fun f ↦ Empty.elim f)

/-- Translating a sentence agrees with its HFS semantics on the arithmetic model. -/
lemma models_translate_iff (σ : SetTheorySentence) :
    M↓[ℒₒᵣ] ⊧ ackermannTranslation.translate σ ↔
      M↓[ℒₛₑₜ] ⊧ σ := by
  have h₁ := DirectTranslation.Model.translate_iff (π := ackermannTranslation) (M := M)
    (σ := σ)
  have h₂ := Tarski.Structure.ElementaryEquiv.models
    (L := ℒₛₑₜ) (M₁ := ackermannTranslation.Model M) (M₂ := M) (φ := σ)
  exact h₁.trans h₂

end ackermannTranslation

end Arithmetic

end FFL.FirstOrder
