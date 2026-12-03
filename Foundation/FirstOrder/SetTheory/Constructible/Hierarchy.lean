module

public import Foundation.FirstOrder.SetTheory.Constructible.OrderBasics
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Model.Reflection
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.Tait
public import Foundation.FirstOrder.SetTheory.Regularity.Hierarchy

/-!
# Constructible Hierarchy L and ZF Satisfaction

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### DefinablePowerSet -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Definability over the set-sized membership structure A, with native
finite parameter assignments from A. Both the formula code and its finite
arity may be internally nonstandard. This is not ambient universe truth. -/
def IsSetDefinableSubset (A B : V) : Prop :=
  B ⊆ A ∧ ∃ n p v : V,
    IsInternalSetFormula (∅ : V) (succ n) p ∧ IsInternalAssignment A n v ∧
      ∀ x ∈ A, x ∈ B ↔
        InternalSetEval A ∅ ∅ (assignmentPrepend A n x v) p

instance IsSetDefinableSubset.definable :
    ℒₛₑₜ-relation[V] (IsSetDefinableSubset (V := V)) := by
  unfold IsSetDefinableSubset
  apply Language.Definable.and
  · zdef
  · apply Language.Definable.exs
    apply Language.Definable.exs
    apply Language.Definable.exs
    apply Language.Definable.and
    · exact Language.DefinableRel₃.comp (P := IsInternalSetFormula)
        (Language.DefinableFunction.const (∅ : V))
        (Language.DefinableFunction₁.comp (F := succ)
          (Language.DefinableFunction.projection 2))
        (Language.DefinableFunction.projection 1)
    · apply Language.Definable.and
      · exact Language.DefinableRel₃.comp (P := IsInternalAssignment)
          (Language.DefinableFunction.projection 3)
          (Language.DefinableFunction.projection 2)
          (Language.DefinableFunction.projection 0)
      · apply Language.Definable.all
        apply Language.Definable.imp
        · zdef
        · apply Language.Definable.biconditional
          · zdef
          · exact Language.DefinableRel₅.comp (P := InternalSetEval)
              (Language.DefinableFunction.projection 4)
              (Language.DefinableFunction.const (∅ : V))
              (Language.DefinableFunction.const (∅ : V))
              (Language.DefinableFunction₄.comp (F := assignmentPrepend)
                (Language.DefinableFunction.projection 4)
                (Language.DefinableFunction.projection 3)
                (Language.DefinableFunction.projection 0)
                (Language.DefinableFunction.projection 1))
              (Language.DefinableFunction.projection 2)

/-- The native definable power set. Separation on the actual power set
collects all and only subsets defined over A with finite parameters. -/
noncomputable def definablePowerSet (A : V) : V :=
  sep (℘ A) (IsSetDefinableSubset A)
    (Language.DefinableRel.comp (P := IsSetDefinableSubset)
      (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0))

instance definablePowerSet.definable : ℒₛₑₜ-function₁[V] (definablePowerSet (V := V)) := by
  have hd : ℒₛₑₜ-relation[V] (fun D A : V ↦ ∀ B : V,
      B ∈ D ↔ B ⊆ A ∧ IsSetDefinableSubset A B) := by
    zdef
  apply hd.of_iff
  intro v
  change v 0 = definablePowerSet (v 1) ↔ _
  simp only [mem_ext_iff, definablePowerSet, mem_sep_iff, mem_power_iff]

@[simp] theorem mem_definablePowerSet {A B : V} :
    B ∈ definablePowerSet A ↔ IsSetDefinableSubset A B := by
  rw [definablePowerSet, mem_sep_iff, mem_power_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Fully native membership characterization, with all grammar and
parameter-assignment guards explicit. No external syntax enumeration is used. -/
theorem mem_definablePowerSet_iff {A B : V} :
    B ∈ definablePowerSet A ↔ B ⊆ A ∧ ∃ n p v : V,
      IsInternalSetFormula (∅ : V) (succ n) p ∧ IsInternalAssignment A n v ∧
        ∀ x ∈ A, x ∈ B ↔ InternalSetEval A ∅ ∅ (assignmentPrepend A n x v) p := by
  rw [mem_definablePowerSet]
  rfl

theorem definablePowerSet_subset_power (A : V) : definablePowerSet A ⊆ ℘ A := sep_subset

/-- Admit a subset defined by any valid native code and parameter graph. -/
theorem mem_definablePowerSet_of_native {A B n p v : V}
    (hBA : B ⊆ A) (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hv : IsInternalAssignment A n v)
    (hDef : ∀ x ∈ A, x ∈ B ↔ InternalSetEval A ∅ ∅ (assignmentPrepend A n x v) p) :
    B ∈ definablePowerSet A :=
  mem_definablePowerSet.mpr ⟨hBA, n, p, v, hp, hv, hDef⟩

/-- Fixed external formulas can be admitted through the exact native
quotation bridge. Only the specified finite parameter tuple is quoted;
no arbitrary external infinite assignment is assumed to be a set. -/
theorem mem_definablePowerSet_of_evalInSet {A B : V} {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V) (he : ∀ i, e i ∈ A)
    (hBA : B ⊆ A)
    (hDef : ∀ x ∈ A, x ∈ B ↔ evalInSet A (x :> e) Empty.elim φ) :
    B ∈ definablePowerSet A := by
  apply mem_definablePowerSet_of_native (n := (n : V))
    (p := SetSyntaxQuotation.quoteSetSemisentence φ) (v := quoteInternalAssignment A e) hBA
  · simpa only [num_succ_def, cast_zero_def] using
      isInternalSetFormula_quoteSetSemisentence (∅ : V) φ
  · exact quoteInternalAssignment_valid e he
  · intro x hx
    change x ∈ B ↔ InternalSetEval A ∅ ∅
      (quoteInternalAssignment A (x :> e)) (SetSyntaxQuotation.quoteSetSemisentence φ)
    exact (hDef x hx).trans
      (internalSetEval_quoteSetSemisentence_iff A φ (x :> e)
        (fun i ↦ Fin.cases hx (fun j ↦ he j) i)).symm

/-- Every carrier is definable over itself by the true formula with no
parameters, including the empty carrier. -/
theorem mem_definablePowerSet_self (A : V) : A ∈ definablePowerSet A := by
  apply mem_definablePowerSet_of_native (n := (0 : V))
    (p := (internalSetVerum : V)) (v := (∅ : V)) (subset_refl A)
    (isInternalSetFormula_verum_iff.mpr (ω_succ_closed zero_mem_ω))
    (IsInternalAssignment.empty A)
  intro x hx
  exact iff_of_true hx (internalSetEval_verum ((IsInternalAssignment.empty A).prepend hx))

/-- The empty subset is defined over any carrier by the false formula,
again with the empty parameter assignment. -/
theorem empty_mem_definablePowerSet (A : V) : (∅ : V) ∈ definablePowerSet A := by
  apply mem_definablePowerSet_of_native (n := (0 : V))
    (p := (internalSetFalsum : V)) (v := (∅ : V)) (empty_subset A)
    (isInternalSetFormula_falsum_iff.mpr (ω_succ_closed zero_mem_ω))
    (IsInternalAssignment.empty A)
  intro x _hx
  exact iff_of_false not_mem_empty (internalSetEval_falsum _ _ _ _)

/-- Each element of a transitive carrier is the subset defined by
membership in that element, used as one parameter. -/
theorem IsTransitive.subset_definablePowerSet {A : V} (hA : IsTransitive A) :
    A ⊆ definablePowerSet A := by
  intro a ha
  apply mem_definablePowerSet_of_evalInSet
    (Semiformula.rel Language.Set.Rel.mem ![#0, #1] : Semisentence ℒₛₑₜ 2)
    ![a] (fun i ↦ Fin.cases ha (fun j ↦ Fin.elim0 j) i)
    (fun x hx ↦ hA.transitive a ha x hx)
  intro x _hx
  rw [evalInSet_rel_iff]
  rfl

/-- The definable power set of a transitive set is transitive. -/
theorem definablePowerSet_isTransitive {A : V} (hA : IsTransitive A) :
    IsTransitive (definablePowerSet A) := by
  refine ⟨?_⟩
  intro B hB x hx
  exact hA.subset_definablePowerSet x
    ((mem_power_iff.mp (definablePowerSet_subset_power A B hB)) x hx)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleHierarchy -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The constructible hierarchy, using the native definable power set.
Only values at internal ordinals are used. In particular this is not a
recursion over an external enumeration of standard formula codes. -/
noncomputable def constructibleHierarchy (α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep ∅ definablePowerSet) α

instance constructibleHierarchy.definable : ℒₛₑₜ-function₁[V] constructibleHierarchy :=
  IsOrdinal.transfiniteRecursionValueFn_definable _
    (IsOrdinal.succLimitRecursionStep_definable ∅ definablePowerSet definablePowerSet.definable)

@[simp] theorem constructibleHierarchy_zero : constructibleHierarchy (0 : V) = ∅ :=
  IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn
    ∅ definablePowerSet definablePowerSet.definable

theorem constructibleHierarchy_succ {α : V} (hα : IsOrdinal α) :
    constructibleHierarchy (succ α) = definablePowerSet (constructibleHierarchy α) :=
  IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn
    ∅ definablePowerSet definablePowerSet.definable hα

theorem mem_constructibleHierarchy_limit {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ constructibleHierarchy α ↔ ∃ β ∈ α, x ∈ constructibleHierarchy β :=
  IsOrdinal.mem_succLimitRecursionValue_limit
    ∅ definablePowerSet definablePowerSet.definable hα

theorem mem_constructibleHierarchy_succ {α x : V} (hα : IsOrdinal α) :
    x ∈ constructibleHierarchy (succ α) ↔
      IsSetDefinableSubset (constructibleHierarchy α) x := by
  rw [constructibleHierarchy_succ hα]
  exact mem_definablePowerSet

theorem constructibleHierarchy_isTransitive {α : V} (hα : IsOrdinal α) :
    IsTransitive (constructibleHierarchy α) := by
  have hall : ∀ α : Ordinal V, IsTransitive (constructibleHierarchy α.val) := by
    apply transfinite_induction
      (P := fun α ↦ IsTransitive (constructibleHierarchy α)) (by zdef)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, constructibleHierarchy_zero]
      infer_instance
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      rw [he, constructibleHierarchy_succ ho]
      exact definablePowerSet_isTransitive (ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hb))
    · have hl : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := α.ordinal.of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      refine ⟨?_⟩
      intro x hx y hy
      obtain ⟨β, hb, hxβ⟩ := (mem_constructibleHierarchy_limit hl).mp hx
      have ht := ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
      exact (mem_constructibleHierarchy_limit hl).mpr ⟨β, hb, ht.transitive x hxβ y hy⟩
  exact hall ⟨α, hα⟩

theorem constructibleHierarchy_subset_succ {α : V} (hα : IsOrdinal α) :
    constructibleHierarchy α ⊆ constructibleHierarchy (succ α) := by
  rw [constructibleHierarchy_succ hα]
  exact (constructibleHierarchy_isTransitive hα).subset_definablePowerSet

theorem constructibleHierarchy_succ_subset_power {α : V} (hα : IsOrdinal α) :
    constructibleHierarchy (succ α) ⊆ ℘ (constructibleHierarchy α) := by
  rw [constructibleHierarchy_succ hα]
  exact definablePowerSet_subset_power _

theorem constructibleHierarchy_subset_of_mem {α β : V} (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    constructibleHierarchy α ⊆ constructibleHierarchy β := by
  have hall : ∀ β : Ordinal V, ∀ α ∈ β.val,
      constructibleHierarchy α ⊆ constructibleHierarchy β.val := by
    apply transfinite_induction
      (P := fun (β : V) ↦ ∀ α ∈ β, constructibleHierarchy α ⊆ constructibleHierarchy β)
      (by zdef)
    intro β ih α hα
    by_cases hz : β.val = 0
    · rw [hz] at hα
      exact (not_mem_empty hα).elim
    by_cases hs : ∃ γ, β.val = succ γ
    · obtain ⟨γ, he⟩ := hs
      have hg : γ ∈ β.val := by rw [he]; simp
      have ho := β.ordinal.of_mem hg
      rw [he] at hα ⊢
      rcases mem_succ_iff.mp hα with rfl | hαγ
      · exact constructibleHierarchy_subset_succ ho
      · exact subset_trans (ih ⟨γ, ho⟩ (Ordinal.lt_def.mpr hg) α hαγ)
          (constructibleHierarchy_subset_succ ho)
    · have hl : IsLimitOrdinal β.val :=
        ⟨β.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := β.ordinal.of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      exact fun x hx ↦ (mem_constructibleHierarchy_limit hl).mpr ⟨α, hα, hx⟩
  exact hall ⟨β, hβ⟩ α hαβ

theorem constructibleHierarchy_mono {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β)
    (hαβ : α ⊆ β) : constructibleHierarchy α ⊆ constructibleHierarchy β := by
  let := hα
  let := hβ
  rcases IsOrdinal.subset_iff.mp hαβ with he | hm
  · rw [he]
  · exact constructibleHierarchy_subset_of_mem hβ hm

/-- Each stage is itself definable over that stage, even when it is empty. -/
theorem constructibleHierarchy_mem_succ {α : V} (hα : IsOrdinal α) :
    constructibleHierarchy α ∈ constructibleHierarchy (succ α) := by
  rw [constructibleHierarchy_succ hα]
  exact mem_definablePowerSet_self _

theorem constructibleHierarchy_mem_of_mem {α β : V} (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    constructibleHierarchy α ∈ constructibleHierarchy β := by
  let := hβ
  let := hβ.of_mem hαβ
  exact constructibleHierarchy_mono (IsOrdinal.succ (α := α)) hβ
    (Ordinal.subset_succ_iff.mpr hαβ) _ (constructibleHierarchy_mem_succ inferInstance)

theorem constructibleHierarchy_ssubset_of_mem {α β : V} (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    constructibleHierarchy α ⊊ constructibleHierarchy β := by
  refine ⟨constructibleHierarchy_subset_of_mem hβ hαβ, ?_⟩
  intro he
  have hm := constructibleHierarchy_mem_of_mem hβ hαβ
  rw [he] at hm
  exact mem_irrefl _ hm

/-- Constructible stages never outrun the cumulative hierarchy.
The successor argument uses only Def(A) being a collection of subsets of A. -/
theorem constructibleHierarchy_subset_cumulativeHierarchy {α : V} (hα : IsOrdinal α) :
    constructibleHierarchy α ⊆ cumulativeHierarchy α := by
  have hall : ∀ α : Ordinal V,
      constructibleHierarchy α.val ⊆ cumulativeHierarchy α.val := by
    apply transfinite_induction
      (P := fun (α : V) ↦ constructibleHierarchy α ⊆ cumulativeHierarchy α) (by zdef)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, constructibleHierarchy_zero, cumulativeHierarchy_zero]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      have hPrev := ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hb)
      rw [he, constructibleHierarchy_succ ho, cumulativeHierarchy_succ ho]
      intro x hx
      exact mem_power_iff.mpr
        (subset_trans (mem_power_iff.mp (definablePowerSet_subset_power _ x hx)) hPrev)
    · have hl : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := α.ordinal.of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      intro x hx
      obtain ⟨β, hb, hxβ⟩ := (mem_constructibleHierarchy_limit hl).mp hx
      exact (mem_cumulativeHierarchy_limit hl).mpr
        ⟨β, hb, ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb) x hxβ⟩
  exact hall ⟨α, hα⟩

end
end FFL.FirstOrder.SetTheory

/-! ### OrdinalPart -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The ordinal trace of a set, formed by ambient Separation. -/
noncomputable def ordinalPart (A : V) : V := sep A IsOrdinal IsOrdinal.definable

@[simp] theorem mem_ordinalPart {A α : V} :
    α ∈ ordinalPart A ↔ α ∈ A ∧ IsOrdinal α := mem_sep_iff

instance ordinalPart.definable : ℒₛₑₜ-function₁[V] ordinalPart := by
  have hd : ℒₛₑₜ-relation[V] (fun B A ↦ ∀ x, x ∈ B ↔ x ∈ A ∧ IsOrdinal x) := by
    zdef
  apply hd.of_iff
  intro v
  change v 0 = ordinalPart (v 1) ↔ _
  simp only [mem_ext_iff, mem_ordinalPart]

theorem ordinalPart_subset (A : V) : ordinalPart A ⊆ A := sep_subset

/-- The ordinals in a transitive set themselves form an ordinal. -/
theorem IsTransitive.ordinalPart_isOrdinal {A : V} (hA : IsTransitive A) :
    IsOrdinal (ordinalPart A) := by
  refine { transitive := ?_, trichotomy := ?_ }
  · intro α hα β hβα
    obtain ⟨hαA, hαOrd⟩ := mem_ordinalPart.mp hα
    exact mem_ordinalPart.mpr ⟨hA.transitive α hαA β hβα, hαOrd.of_mem hβα⟩
  · intro α hα β hβ
    let := (mem_ordinalPart.mp hα).2
    let := (mem_ordinalPart.mp hβ).2
    exact IsOrdinal.mem_trichotomy α β


/-- Ordinalhood is membership-bounded, so its interpretation in a
transitive carrier defines precisely the ambient ordinal trace. This
uses one fixed bounded formula, not a uniform ambient truth predicate
or an external syntax enumeration. -/
theorem IsTransitive.ordinalPart_mem_definablePowerSet {A : V} (hA : IsTransitive A) :
    ordinalPart A ∈ definablePowerSet A := by
  apply mem_definablePowerSet_of_evalInSet IsOrdinal.dfn (![] : Fin 0 → V)
    (fun i ↦ Fin.elim0 i) (ordinalPart_subset A)
  intro x hx
  have hAbs := isOrdinal_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hA.transitive a ha b hb) ![x] Empty.elim
    (fun i ↦ Fin.cases hx (fun j ↦ Fin.elim0 j) i) (fun i ↦ nomatch i)
  simpa only [mem_ordinalPart, hx, true_and, Defined.eval_iff, Matrix.cons_val_zero] using hAbs.symm

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleHierarchyOrdinals -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem ordinal_mem_constructibleHierarchy_imp {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hβα : β ∈ constructibleHierarchy α) : β ∈ α := by
  have hRank := rank_mem_of_mem_cumulativeHierarchy hα
    (constructibleHierarchy_subset_cumulativeHierarchy hα β hβα)
  rwa [rank_ordinal hβ] at hRank

private theorem ordinalPart_constructibleHierarchy_of_subset {α : V}
    (hα : IsOrdinal α) (hSub : α ⊆ constructibleHierarchy α) :
    ordinalPart (constructibleHierarchy α) = α := by
  apply mem_ext
  intro β
  rw [mem_ordinalPart]
  exact ⟨fun h ↦ ordinal_mem_constructibleHierarchy_imp hα h.2 h.1,
    fun h ↦ ⟨hSub β h, hα.of_mem h⟩⟩

/-- Every ordinal lies below its own constructible stage. At successors
the previous ordinal is defined over the previous stage by the fixed
ordinal predicate; no power-set closure or choice principle is used. -/
theorem ordinal_subset_constructibleHierarchy {α : V} (hα : IsOrdinal α) :
    α ⊆ constructibleHierarchy α := by
  have hall : ∀ α : Ordinal V, α.val ⊆ constructibleHierarchy α.val := by
    apply transfinite_induction
      (P := fun (α : V) ↦ α ⊆ constructibleHierarchy α) (by zdef)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, constructibleHierarchy_zero]
      exact empty_subset _
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hβα : β ∈ α.val := by rw [he]; simp
      have hβ := α.ordinal.of_mem hβα
      have hPrev := ih ⟨β, hβ⟩ (Ordinal.lt_def.mpr hβα)
      have hPart := ordinalPart_constructibleHierarchy_of_subset hβ hPrev
      have hβNext : β ∈ definablePowerSet (constructibleHierarchy β) := by
        simpa only [hPart] using
          (constructibleHierarchy_isTransitive hβ).ordinalPart_mem_definablePowerSet
      rw [he, constructibleHierarchy_succ hβ]
      intro x hx
      rcases mem_succ_iff.mp hx with rfl | hx
      · exact hβNext
      · exact (constructibleHierarchy_isTransitive hβ).subset_definablePowerSet x (hPrev x hx)
    · have hLimit : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := α.ordinal.of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      intro x hx
      have hxOrd := α.ordinal.of_mem hx
      have hsx := hLimit.succ_mem hx
      exact (mem_constructibleHierarchy_limit hLimit).mpr
        ⟨succ x, hsx, ih ⟨succ x, hxOrd.succ⟩ (Ordinal.lt_def.mpr hsx) x (mem_succ_self x)⟩
  exact hall ⟨α, hα⟩

/-- The ordinals occurring in a constructible stage are exactly its
index ordinal. This includes all native ordinal indices, not merely
externally standard stages. -/
theorem ordinalPart_constructibleHierarchy {α : V} (hα : IsOrdinal α) :
    ordinalPart (constructibleHierarchy α) = α :=
  ordinalPart_constructibleHierarchy_of_subset hα (ordinal_subset_constructibleHierarchy hα)

theorem ordinal_mem_constructibleHierarchy_iff {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) :
    β ∈ constructibleHierarchy α ↔ β ∈ α :=
  ⟨ordinal_mem_constructibleHierarchy_imp hα hβ,
    fun h ↦ ordinal_subset_constructibleHierarchy hα β h⟩

/-- An ordinal is first available as an element at its successor stage. -/
theorem ordinal_mem_constructibleHierarchy_succ {α : V} (hα : IsOrdinal α) :
    α ∈ constructibleHierarchy (succ α) :=
  (ordinal_mem_constructibleHierarchy_iff hα.succ hα).mpr (mem_succ_self α)

/-- The hierarchy has its expected ordinal height: each stage has rank
exactly its index. The upper bound is Lα ⊆ Vα and the lower bound is
the ordinal trace α ⊆ Lα. -/
theorem rank_constructibleHierarchy {α : V} (hα : IsOrdinal α) :
    rank (constructibleHierarchy α) = α := by
  apply subset_antisymm
  · exact rank_le_of_subset_cumulativeHierarchy hα
      (constructibleHierarchy_subset_cumulativeHierarchy hα)
  · have hRank := rank_mono (ordinal_subset_constructibleHierarchy hα)
    rwa [rank_ordinal hα] at hRank

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleClass -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Membership in the class union of all native ordinal stages of L.
This is an ambient first-order definable predicate, not a set of all stages. -/
def IsConstructible (x : V) : Prop :=
  ∃ α : V, IsOrdinal α ∧ x ∈ constructibleHierarchy α

instance IsConstructible.definable : ℒₛₑₜ-predicate[V] (IsConstructible (V := V)) := by
  unfold IsConstructible
  zdef

def constructibleClass : Set V := {x | IsConstructible x}

/-- The induced membership structure on L. This is a subtype of the
ambient model, not an internal set purporting to contain every ordinal. -/
abbrev Constructible (V : Type*) [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] := {x : V // IsConstructible x}

instance constructibleSetStructure : SetStructure (Constructible V) :=
  submodel (constructibleClass (V := V))

@[simp] theorem constructible_mem_iff {x y : Constructible V} :
    x ∈ y ↔ x.val ∈ y.val := Iff.rfl

theorem constructibleHierarchy_isContinuousTransitiveChain :
    IsContinuousTransitiveChain (constructibleHierarchy : V → V) :=
  ⟨fun _ hα ↦ constructibleHierarchy_isTransitive hα,
    fun _ _ hα hβ h ↦ constructibleHierarchy_mono hα hβ h,
    fun _ hδ _ ↦ mem_constructibleHierarchy_limit hδ⟩

theorem isConstructible_of_mem_constructibleHierarchy {α x : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α) : IsConstructible x :=
  ⟨α, hα, hx⟩

theorem constructibleClass_isTransitive : IsTransitiveClass (IsConstructible (V := V)) :=
  constructibleHierarchy_isContinuousTransitiveChain.transitive_union

theorem IsConstructible.mem {x y : V} (hx : IsConstructible x) (hy : y ∈ x) :
    IsConstructible y := constructibleClass_isTransitive x hx y hy

theorem isConstructible_of_isOrdinal {α : V} (hα : IsOrdinal α) : IsConstructible α :=
  ⟨succ α, hα.succ, ordinal_mem_constructibleHierarchy_succ hα⟩

@[simp] theorem isConstructible_empty : IsConstructible (∅ : V) :=
  isConstructible_of_isOrdinal (by simpa only [zero_def] using (IsOrdinal.zero (V := V)))

instance constructibleNonempty : Nonempty (Constructible V) :=
  ⟨⟨∅, isConstructible_empty⟩⟩

theorem isConstructible_omega : IsConstructible (ω : V) :=
  isConstructible_of_isOrdinal inferInstance

theorem isConstructible_constructibleHierarchy {α : V} (hα : IsOrdinal α) :
    IsConstructible (constructibleHierarchy α) :=
  ⟨succ α, hα.succ, constructibleHierarchy_mem_succ hα⟩

/-- A set all of whose members are constructible has a common stage bound.
The conclusion is a subset assertion; the set X need not itself lie in L. -/
theorem exists_constructibleHierarchy_stage_of_subset {X : V}
    (hX : ∀ x ∈ X, IsConstructible x) :
    ∃ α : V, IsOrdinal α ∧ X ⊆ constructibleHierarchy α :=
  constructibleHierarchy_isContinuousTransitiveChain.exists_stage_of_subset_union
    constructibleHierarchy.definable hX

/-- A fixed finite tuple of constructible parameters lies in a common stage.
This external finite induction does not choose an infinite family of witnesses. -/
theorem exists_constructibleHierarchy_stage_of_finite {n : ℕ}
    (e : Fin n → V) (he : ∀ i, IsConstructible (e i)) :
    ∃ α : V, IsOrdinal α ∧ ∀ i, e i ∈ constructibleHierarchy α := by
  induction n with
  | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨α, hα, hHead⟩ := he 0
    obtain ⟨β, hβ, hTail⟩ := ih (fun i ↦ e i.succ) (fun i ↦ he i.succ)
    have hMax : IsOrdinal (α ∪ β) := by
      let := hα
      let := hβ
      exact IsOrdinal.union
    refine ⟨α ∪ β, hMax, ?_⟩
    intro i
    exact Fin.cases
      (constructibleHierarchy_mono hα hMax (subset_union_left α β) _ hHead)
      (fun j ↦ constructibleHierarchy_mono hβ hMax (subset_union_right α β) _ (hTail j)) i

theorem exists_constructibleHierarchy_stage_for_params {n : ℕ} (X : V)
    (hX : IsConstructible X) (e : Fin n → V) (he : ∀ i, IsConstructible (e i)) :
    ∃ α : V, IsOrdinal α ∧ X ∈ constructibleHierarchy α ∧
      ∀ i, e i ∈ constructibleHierarchy α := by
  obtain ⟨α, hα, h⟩ := exists_constructibleHierarchy_stage_of_finite (X :> e)
    (fun i ↦ Fin.cases hX he i)
  exact ⟨α, hα, h 0, fun i ↦ h i.succ⟩

/-- Reflection for any fixed finite external formula family, relative to L,
at arbitrarily late limit stages. It does not assert ambient-universe truth
for an arbitrary internal formula code. -/
theorem exists_constructibleHierarchy_reflecting_formula_family_limit
    (ps : List FormulaReflectionRequest) (X : V) {β : V} (hβ : IsOrdinal β)
    (hX : ∀ x ∈ X, IsConstructible x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ constructibleHierarchy δ ∧
      ∀ p ∈ ps, ReflectsFormulaInClass IsConstructible (constructibleHierarchy δ) p.formula :=
  constructibleHierarchy_isContinuousTransitiveChain
    |>.exists_reflecting_formula_family_limit_of_subset_union
      constructibleHierarchy.definable ps X hβ hX

theorem exists_constructibleHierarchy_reflecting_formula_limit {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (X : V) {β : V} (hβ : IsOrdinal β)
    (hX : ∀ x ∈ X, IsConstructible x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ constructibleHierarchy δ ∧
      ReflectsFormulaInClass IsConstructible (constructibleHierarchy δ) φ := by
  let p : FormulaReflectionRequest := ⟨n, φ⟩
  obtain ⟨δ, hδ, hβδ, hXδ, h⟩ :=
    exists_constructibleHierarchy_reflecting_formula_family_limit [p] X hβ hX
  exact ⟨δ, hδ, hβδ, hXδ, h p List.mem_cons_self⟩

private theorem class_term_val {W : Type*} [SetStructure W] (U : Set W)
    {n : ℕ} (t : Semiterm ℒₛₑₜ Empty n) (e : Fin n → U) :
    (Semiterm.val e Empty.elim t).val =
      Semiterm.val (Subtype.val ∘ e) Empty.elim t := by
  cases t with
  | bvar i => rfl
  | fvar i => exact Empty.elim i
  | func f _ => exact Empty.elim f

private theorem class_rel_val {W : Type*} [SetStructure W] (U : Set W)
    {n k : ℕ} (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ Empty n)
    (e : Fin n → U) :
    Semiformula.Evalb (M := U) e (.rel r v) ↔
      Semiformula.Evalb (M := W) (Subtype.val ∘ e) (.rel r v) := by
  cases r with
  | eq =>
    change Semiterm.val e Empty.elim (v 0) = Semiterm.val e Empty.elim (v 1) ↔
      Semiterm.val (Subtype.val ∘ e) Empty.elim (v 0) =
        Semiterm.val (Subtype.val ∘ e) Empty.elim (v 1)
    rw [← class_term_val U (v 0) e, ← class_term_val U (v 1) e]
    exact Subtype.val_injective.eq_iff.symm
  | mem =>
    change (Semiterm.val e Empty.elim (v 0)).val ∈
      (Semiterm.val e Empty.elim (v 1)).val ↔
        Semiterm.val (Subtype.val ∘ e) Empty.elim (v 0) ∈
          Semiterm.val (Subtype.val ∘ e) Empty.elim (v 1)
    rw [← class_term_val U (v 0) e, ← class_term_val U (v 1) e]

/-- For any class, evaluation in its induced membership subtype agrees
with fixed-formula class relativization. No axioms, zdef of the
class, or nonemptiness assumption are needed for this semantic bridge. -/
theorem evalInClass_iff_submodel {W : Type*} [SetStructure W] (U : Set W)
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (e : Fin n → U) :
    (U ⊧/e φ) ↔ evalInClass (· ∈ U) (Subtype.val ∘ e) φ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v => exact class_rel_val U r v e
  | nrel r v => exact not_congr (class_rel_val U r v e)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ e) (ihψ e)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ e) (ihψ e)
  | all φ ih =>
    change (∀ x : U, U ⊧/(x :> e) φ) ↔
      ∀ x : W, x ∈ U → evalInClass (· ∈ U) (x :> (Subtype.val ∘ e)) φ
    constructor
    · intro h x hx
      simpa only [Matrix.comp_vecCons''] using (ih (⟨x, hx⟩ :> e)).mp (h ⟨x, hx⟩)
    · intro h x
      apply (ih (x :> e)).mpr
      simpa only [Matrix.comp_vecCons''] using h x.val x.property
  | exs φ ih =>
    change (∃ x : U, U ⊧/(x :> e) φ) ↔
      ∃ x : W, x ∈ U ∧ evalInClass (· ∈ U) (x :> (Subtype.val ∘ e)) φ
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.val, x.property, by
        simpa only [Matrix.comp_vecCons''] using (ih (x :> e)).mp hx⟩
    · rintro ⟨x, hx, hφ⟩
      exact ⟨⟨x, hx⟩, (ih (⟨x, hx⟩ :> e)).mpr (by
        simpa only [Matrix.comp_vecCons''] using hφ)⟩

theorem constructible_eval_iff {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (e : Fin n → Constructible V) :
    ((Constructible V) ⊧/e φ) ↔ evalInClass IsConstructible (Subtype.val ∘ e) φ :=
  evalInClass_iff_submodel (constructibleClass (V := V)) φ e

theorem constructible_modelsSentence_iff (σ : Sentence ℒₛₑₜ) :
    ((Constructible V)↓[ℒₛₑₜ] ⊧ σ) ↔ evalInClass (IsConstructible (V := V)) ![] σ := by
  simpa only [models_iff, Matrix.empty_eq, Empty.eq_elim] using
    constructible_eval_iff (V := V) σ ![]

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleStageCardinality -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Evaluate a native formula together with a finite parameter assignment, leaving
the first variable free. Its arity is recovered from the parameter graph. -/
private def codedSectionMem (A t x : V) : Prop :=
  InternalSetEval A ∅ ∅
    (assignmentPrepend A (domain (kpair.π₂ t)) x (kpair.π₂ t)) (kpair.π₁ t)

private instance codedSectionMem.definable : ℒₛₑₜ-relation₃[V] codedSectionMem := by
  unfold codedSectionMem
  apply Language.DefinableRel₅.comp (P := InternalSetEval)
  · exact Language.DefinableFunction.projection 0
  · exact Language.DefinableFunction.const (∅ : V)
  · exact Language.DefinableFunction.const (∅ : V)
  · apply Language.DefinableFunction₄.comp (F := assignmentPrepend)
    · exact Language.DefinableFunction.projection 0
    · zdef
    · exact Language.DefinableFunction.projection 2
    · zdef
  · zdef

private noncomputable def codedSection (A t : V) : V :=
  sep A (codedSectionMem A t) (by
    exact Language.DefinableRel₃.comp (P := codedSectionMem)
      (Language.DefinableFunction.const A) (Language.DefinableFunction.const t)
      (Language.DefinableFunction.projection 0))

private instance codedSection.definable : ℒₛₑₜ-function₂[V] codedSection := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Y A t : V ↦
      ∀ x : V, x ∈ Y ↔ x ∈ A ∧ codedSectionMem A t x) := by
    apply Language.Definable.all
    apply Language.Definable.biconditional
    · zdef
    · apply Language.Definable.and
      · zdef
      · exact Language.DefinableRel₃.comp (P := codedSectionMem)
          (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 3)
          (Language.DefinableFunction.projection 0)
  apply hd.of_iff
  intro w
  change w 0 = codedSection (w 1) (w 2) ↔ _
  simp only [mem_ext_iff, codedSection, mem_sep_iff]

/-- There are at most κ subsets definable over a carrier of size at most κ.
Here the formula codes are *native* elements of the hereditarily finite sets,
not an external enumeration of standard formulas. -/
theorem HasChoice.definablePowerSet_cardLE_of_bound (hAC : HasChoice V)
    {A κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hA : A ≤# κ) :
    definablePowerSet A ≤# κ := by
  let D := cumulativeHierarchy (ω : V) ×ˢ internalFiniteAssignments A
  have hDef : ℒₛₑₜ-function₁[V] (codedSection A) :=
    Language.DefinableFunction₂.comp (F := codedSection)
      (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0)
  have hMap : ∀ x ∈ D, codedSection A x ∈ ℘ A := fun _ _ ↦ mem_power_iff.mpr sep_subset
  let f := graphOfDefinable D (℘ A) (codedSection A) hDef
  have hf : f ∈ (℘ A) ^ D := graphOfDefinable_mem_function hDef hMap
  have hcover : definablePowerSet A ⊆ range f := by
    intro B hB
    obtain ⟨hBA, n, p, v, hp, hv, he⟩ := mem_definablePowerSet_iff.mp hB
    have ht : ⟨p, v⟩ₖ ∈ D := kpair_mem_iff.mpr
      ⟨hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        hv.mem_internalFiniteAssignments⟩
    apply mem_range_iff.mpr
    refine ⟨⟨p, v⟩ₖ, kpair_mem_graphOfDefinable_iff.mpr ⟨ht, mem_power_iff.mpr hBA, ?_⟩⟩
    apply mem_ext
    intro x
    change x ∈ B ↔ x ∈ sep A (codedSectionMem A ⟨p, v⟩ₖ) _
    rw [mem_sep_iff]
    simp only [codedSectionMem, kpair.π₁_kpair, kpair.π₂_kpair, hv.domain_eq]
    exact ⟨fun hx ↦ ⟨hBA _ hx, (he _ (hBA _ hx)).mp hx⟩, fun h ↦ (he _ h.1).mpr h.2⟩
  exact (cardLE_of_subset hcover).trans ((hAC.range_cardLE hf).trans
    (((hAC.cumulativeHierarchy_omega_cardLE_omega.trans (cardLE_of_subset hω)).prod
      (hAC.internalFiniteAssignments_cardLE_of_bound hκ hω hA)).trans
        (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hω).le))

/-- More generally, an infinite cardinal bounding the size (not necessarily
the height) of an ordinal bounds the size of its constructible stage. -/
theorem HasChoice.constructibleHierarchy_cardLE_of_bound (hAC : HasChoice V)
    {α κ : V} (hα : IsOrdinal α) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hακ : α ≤# κ) : constructibleHierarchy α ≤# κ := by
  have hall : ∀ β : Ordinal V, β.val ≤# κ → constructibleHierarchy β.val ≤# κ := by
    apply transfinite_induction
      (P := fun β ↦ β ≤# κ → constructibleHierarchy β ≤# κ) (by zdef)
    intro β ih hβ
    by_cases hz : β.val = 0
    · rw [hz, constructibleHierarchy_zero]
      exact cardLE_of_subset (empty_subset _)
    by_cases hs : ∃ γ, β.val = succ γ
    · obtain ⟨γ, he⟩ := hs
      have hg : γ ∈ β.val := by rw [he]; simp
      have ho := β.ordinal.of_mem hg
      rw [he, constructibleHierarchy_succ ho]
      exact hAC.definablePowerSet_cardLE_of_bound hκ hω
        (ih ⟨γ, ho⟩ (Ordinal.lt_def.mpr hg)
          ((cardLE_of_subset (β.ordinal.transitive γ hg)).trans hβ))
    · have hl : IsLimitOrdinal β.val :=
        ⟨β.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := β.ordinal.of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      have hMap : ∀ γ ∈ β.val, constructibleHierarchy γ ∈ ℘ (constructibleHierarchy β.val) :=
        fun _ hg ↦ mem_power_iff.mpr (constructibleHierarchy_subset_of_mem β.ordinal hg)
      let f := graphOfDefinable β.val (℘ (constructibleHierarchy β.val))
        constructibleHierarchy constructibleHierarchy.definable
      have hf : f ∈ (℘ (constructibleHierarchy β.val)) ^ β.val :=
        graphOfDefinable_mem_function constructibleHierarchy.definable hMap
      have hUnion : constructibleHierarchy β.val ⊆ ⋃ˢ range f := by
        intro x hx
        obtain ⟨γ, hg, hxγ⟩ := (mem_constructibleHierarchy_limit hl).mp hx
        exact mem_sUnion_iff.mpr
          ⟨_, mem_range_iff.mpr
            ⟨γ, kpair_mem_graphOfDefinable_iff.mpr ⟨hg, hMap γ hg, rfl⟩⟩, hxγ⟩
      apply (cardLE_of_subset hUnion).trans
      apply hAC.sUnion_cardLE_of_bound hκ hω ((hAC.range_cardLE hf).trans hβ)
      intro Y hY
      obtain ⟨γ, hγY⟩ := mem_range_iff.mp hY
      obtain ⟨hg, _, rfl⟩ := kpair_mem_graphOfDefinable_iff.mp hγY
      exact ih ⟨γ, β.ordinal.of_mem hg⟩ (Ordinal.lt_def.mpr hg)
        ((cardLE_of_subset (β.ordinal.transitive γ hg)).trans hβ)
  exact hall ⟨α, hα⟩ hακ

/-- An infinite ordinal and its constructible stage are equipollent, even
when the ordinal is not initial. -/
theorem HasChoice.constructibleHierarchy_cardEQ_of_isOrdinal (hAC : HasChoice V)
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ α) : constructibleHierarchy α ≋ α := by
  have he := card_cardEQ_of_isOrdinal hα
  have hωc : (ω : V) ⊆ card α := by
    have hLe : (ω : V) ≤# card α := (cardLE_of_subset hω).trans he.ge
    rw [← card_eq_self_of_isCardinal isCardinal_ω,
      ← card_eq_self_of_isCardinal (card_isCardinal_of_isOrdinal hα)]
    exact (cardLE_iff_card_subset_card ⟨ω, isCardinal_ω, CardEQ.refl _⟩
      ⟨card α, card_isCardinal_of_isOrdinal hα, CardEQ.refl _⟩).mp hLe
  exact ⟨(hAC.constructibleHierarchy_cardLE_of_bound hα (card_isCardinal_of_isOrdinal hα)
    hωc he.ge).trans he.le,
    cardLE_of_subset (ordinal_subset_constructibleHierarchy hα)⟩

/-- In particular, the κth constructible stage has exactly κ elements for
every infinite cardinal κ. The reverse injection is inclusion of its ordinals. -/
theorem HasChoice.constructibleHierarchy_cardEQ (hAC : HasChoice V)
    {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    constructibleHierarchy κ ≋ κ :=
  hAC.constructibleHierarchy_cardEQ_of_isOrdinal hκ.1 hω

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleStageCharacterization -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An ambient structural criterion for being an initial limit stage of L.
The conversion of an internal hierarchy formula into these ambient
conditions is a separate absoluteness obligation. -/
def IsConstructibleStageClosed (M : V) : Prop :=
  (∀ α ∈ M, IsOrdinal α → constructibleHierarchy α ∈ M) ∧
  (∀ x ∈ M, ∃ α ∈ M, IsOrdinal α ∧ x ∈ constructibleHierarchy α)

instance IsConstructibleStageClosed.definable :
    ℒₛₑₜ-predicate[V] (IsConstructibleStageClosed (V := V)) := by
  unfold IsConstructibleStageClosed
  zdef

theorem isConstructibleStageClosed_empty :
    IsConstructibleStageClosed (∅ : V) := by
  constructor
  · intro α hα; exact False.elim (not_mem_empty hα)
  · intro x hx; exact False.elim (not_mem_empty hx)

/-- An actual limit stage has both ambient stage closure and local
coverage by strictly earlier stages. -/
theorem isConstructibleStageClosed_limit {α : V} (hα : IsLimitOrdinal α) :
    IsConstructibleStageClosed (constructibleHierarchy α) := by
  constructor
  · intro β hβ hβOrd
    exact constructibleHierarchy_mem_of_mem hα.1
      ((ordinal_mem_constructibleHierarchy_iff hα.1 hβOrd).mp hβ)
  · intro x hx
    obtain ⟨β, hβα, hxβ⟩ := (mem_constructibleHierarchy_limit hα).mp hx
    exact ⟨β, ordinal_subset_constructibleHierarchy hα.1 β hβα,
      hα.1.of_mem hβα, hxβ⟩

/-- The ordinal height cannot be a successor: the stage at a maximal
ordinal would itself have to occur at a strictly later stage in M. -/
theorem IsConstructibleStageClosed.height_zero_or_limit {M : V}
    (h : IsConstructibleStageClosed M) (hM : IsTransitive M) :
    ordinalPart M = (0 : V) ∨ IsLimitOrdinal (ordinalPart M) := by
  have hβ := hM.ordinalPart_isOrdinal
  by_cases hz : ordinalPart M = (0 : V)
  · exact Or.inl hz
  · refine Or.inr ⟨hβ, zero_def (V := V) ▸ hz, fun γ hγβ ↦ ?_⟩
    obtain ⟨hγM, hγ⟩ := mem_ordinalPart.mp hγβ
    have hLγ := h.1 γ hγM hγ
    obtain ⟨δ, hδM, hδ, hLγδ⟩ := h.2 _ hLγ
    have hγδ : γ ∈ δ := by
      have hr := rank_lt_of_mem hLγδ
      rwa [rank_constructibleHierarchy hγ, rank_constructibleHierarchy hδ] at hr
    have hδβ := mem_ordinalPart.mpr ⟨hδM, hδ⟩
    let := hγ
    let := hδ
    rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hγδ) with rfl | hlt
    · exact hδβ
    · exact hβ.transitive δ hδβ (succ γ) hlt

/-- A transitive set closed under its constructible stages and covered by
those stages is exactly L at its ordinal height. This does not assert that
arbitrary transitive sets or arbitrary elementary subsets have the
required absoluteness properties. -/
theorem IsConstructibleStageClosed.eq_constructibleHierarchy {M : V}
    (h : IsConstructibleStageClosed M) (hM : IsTransitive M) :
    M = constructibleHierarchy (ordinalPart M) := by
  have hβ := hM.ordinalPart_isOrdinal
  apply mem_ext
  intro x
  constructor
  · intro hx
    obtain ⟨α, hαM, hα, hxα⟩ := h.2 x hx
    exact constructibleHierarchy_subset_of_mem hβ
      (mem_ordinalPart.mpr ⟨hαM, hα⟩) x hxα
  · intro hx
    rcases h.height_zero_or_limit hM with hz | hLimit
    · rw [hz, constructibleHierarchy_zero] at hx
      exact False.elim (not_mem_empty hx)
    · obtain ⟨α, hαβ, hxα⟩ := (mem_constructibleHierarchy_limit hLimit).mp hx
      obtain ⟨hαM, hα⟩ := mem_ordinalPart.mp hαβ
      exact hM.transitive _ (h.1 α hαM hα) x hxα

theorem IsConstructibleStageClosed.exists_constructibleHierarchy {M : V}
    (h : IsConstructibleStageClosed M) (hM : IsTransitive M) :
    ∃ β, IsOrdinal β ∧ (β = 0 ∨ IsLimitOrdinal β) ∧ M = constructibleHierarchy β :=
  ⟨ordinalPart M, hM.ordinalPart_isOrdinal, h.height_zero_or_limit hM,
    h.eq_constructibleHierarchy hM⟩

/-- A stage-closed transitive subset of L_alpha has height at most alpha.
This is the final structural implication needed after a separate local
correctness argument establishes stage closure for a collapse target. -/
theorem IsConstructibleStageClosed.exists_constructibleHierarchy_below {M α : V}
    (h : IsConstructibleStageClosed M) (hM : IsTransitive M)
    (hα : IsOrdinal α) (hSub : M ⊆ constructibleHierarchy α) :
    ∃ β, IsOrdinal β ∧ β ⊆ α ∧ (β = 0 ∨ IsLimitOrdinal β) ∧
      M = constructibleHierarchy β := by
  refine ⟨ordinalPart M, hM.ordinalPart_isOrdinal, ?_, h.height_zero_or_limit hM,
    h.eq_constructibleHierarchy hM⟩
  intro γ hγ
  obtain ⟨hγM, hγOrd⟩ := mem_ordinalPart.mp hγ
  exact (ordinal_mem_constructibleHierarchy_iff hα hγOrd).mp (hSub γ hγM)

end
end FFL.FirstOrder.SetTheory

/-! ### ClassEvaluationSubstitution -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V]

private theorem classSubstitution_term_value (U : Set V) {m : ℕ}
    (t : Semiterm ℒₛₑₜ Empty m) (e : Fin m → U) :
    (Semiterm.val e Empty.elim t).val =
      Semiterm.val (Subtype.val ∘ e) Empty.elim t := by
  cases t with
  | bvar i => rfl
  | fvar i => exact Empty.elim i
  | func f _ => exact Empty.elim f

/-- Fixed-formula bound substitution commutes with class evaluation.
Only a finite actual tuple is involved. The pure membership language
has no function symbols or closed-formula free terms, so substituted
term values remain in the induced carrier without a closure assumption. -/
theorem evalInClass_subst (U : Set V) {n m : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (σ : Fin n → Semiterm ℒₛₑₜ Empty m)
    (e : Fin m → V) (he : ∀ i, e i ∈ U) :
    evalInClass (· ∈ U) e (φ.subst σ) ↔
      evalInClass (· ∈ U) (fun i ↦ (σ i).val e Empty.elim) φ := by
  let eU : Fin m → U := fun i ↦ ⟨e i, he i⟩
  let q : Fin n → U := fun i ↦ (σ i).val eU Empty.elim
  have hValues : Subtype.val ∘ q = (fun i ↦ (σ i).val e Empty.elim) := by
    funext i
    exact classSubstitution_term_value U (σ i) eU
  have hLeft : (U ⊧/eU (φ.subst σ)) ↔ evalInClass (· ∈ U) e (φ.subst σ) := by
    simpa only [Function.comp_def] using evalInClass_iff_submodel U (φ.subst σ) eU
  have hRight : (U ⊧/q φ) ↔ evalInClass (· ∈ U) (fun i ↦ (σ i).val e Empty.elim) φ := by
    have h := evalInClass_iff_submodel U φ q
    rw [hValues] at h
    exact h
  have hSubst : (U ⊧/eU (φ.subst σ)) ↔ (U ⊧/q φ) := by
    simpa only [Function.comp_def, q] using
      Semiformula.eval_substs (M := U) (b := eU) (f := Empty.elim) σ φ
  exact hLeft.symm.trans (hSubst.trans hRight)

/-- The image predicate for a relation φ(x,y,parameters). Its free
bound tuple is (y, X, parameters), and its existential variable ranges
over members x of the additional parameter X. -/
def relationalImageFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 2)) :
    Semisentence ℒₛₑₜ (n + 2) :=
  ∃¹ ((.rel Language.Set.Rel.mem ![#0, #2]) ⋏
    φ.subst (Fin.cases #0 (Fin.cases #1 (fun i ↦ #(i.succ.succ.succ)))))

/-- Exact finite-parameter interpretation of the relational image
formula in an induced class. The original relation remains opaque. -/
theorem evalInClass_relationalImageFormula (U : Set V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (X : V) (e : Fin n → V)
    (hX : X ∈ U) (he : ∀ i, e i ∈ U) (y : V) (hy : y ∈ U) :
    evalInClass (· ∈ U) (y :> X :> e) (relationalImageFormula φ) ↔
      ∃ x, x ∈ U ∧ x ∈ X ∧ evalInClass (· ∈ U) (x :> y :> e) φ := by
  let σ : Fin (n + 2) → Semiterm ℒₛₑₜ Empty (n + 3) :=
    Fin.cases #0 (Fin.cases #1 (fun i ↦ #(i.succ.succ.succ)))
  change (∃ x, x ∈ U ∧ x ∈ X ∧ evalInClass (· ∈ U) (x :> y :> X :> e) (φ.subst σ)) ↔ _
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  apply and_congr_right
  intro _hxX
  have hValues : (fun i ↦ (σ i).val (x :> y :> X :> e) Empty.elim) = (x :> y :> e) := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  rw [evalInClass_subst U φ σ (x :> y :> X :> e) (Fin.cases hx (Fin.cases hy (Fin.cases hX he))),
    hValues]

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleElementaryHull -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A small set of constructible parameters is contained in a small elementary
substructure of an arbitrarily late limit stage of L.  Elementarity here is
uniform over all native formula codes, as required for condensation. -/
theorem exists_small_elementary_constructibleHierarchy_above (hAC : HasChoice V)
    {κ S α : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hS : ∀ x ∈ S, IsConstructible x) (hSize : S ≤# κ) (hα : IsOrdinal α) :
    ∃ θ H : V, IsLimitOrdinal θ ∧ α ∈ θ ∧
      IsInternalSetElementarySubset H (constructibleHierarchy θ) ∧ S ⊆ H ∧ H ≤# κ := by
  obtain ⟨θ, hθ, hαθ, hSθ, _⟩ :=
    exists_constructibleHierarchy_reflecting_formula_family_limit [] S hα hS
  obtain ⟨H, hSH, hHS, hElem⟩ := exists_internalSet_small_elementary_subset hAC hSθ
  exact ⟨θ, H, hθ, hαθ, hElem, hSH,
    hHS.trans (hAC.union_cardLE_of_bound hκ hωκ hSize (cardLE_of_subset hωκ))⟩

/-- Keep every ordinal below an infinite cardinal as well as a designated
constructible parameter in the hull, without increasing its cardinality. -/
theorem exists_small_elementary_constructibleHierarchy_containing (hAC : HasChoice V)
    {κ x : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hx : IsConstructible x) :
    ∃ θ H : V, IsLimitOrdinal θ ∧ IsInternalSetElementarySubset H (constructibleHierarchy θ) ∧
      κ ⊆ H ∧ x ∈ H ∧ H ≤# κ := by
  have hSeed : ∀ t ∈ insert x κ, IsConstructible t := by
    intro t ht
    rcases mem_insert.mp ht with heq | htκ
    · exact heq.symm ▸ hx
    · exact isConstructible_of_isOrdinal (hκ.1.of_mem htκ)
  have hSize : insert x κ ≤# κ := hAC.union_cardLE_of_bound hκ hωκ
    ((IsFinite.singleton x).cardLE_of_omega_subset hωκ) (cardLE_of_subset (subset_refl _))
  obtain ⟨θ, H, hθ, _, hElem, hSeedH, hHκ⟩ :=
    exists_small_elementary_constructibleHierarchy_above hAC hκ hωκ hSeed hSize hκ.1
  exact ⟨θ, H, hθ, hElem, fun t ht ↦ hSeedH t (mem_insert.mpr (Or.inr ht)),
    hSeedH x (mem_insert.mpr (Or.inl rfl)), hHκ⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleOperations -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Pairing is admitted by its fixed quantifier-free definition at a
stage containing the two parameters. No closure under arbitrary subsets
of that stage is used. -/
theorem IsConstructible.doubleton {x y : V}
    (hx : IsConstructible x) (hy : IsConstructible y) :
    IsConstructible (SetTheory.doubleton x y) := by
  obtain ⟨α, hα, h⟩ := exists_constructibleHierarchy_stage_of_finite ![x, y]
    (fun i ↦ Fin.cases hx (fun j ↦ Fin.cases hy (fun k ↦ Fin.elim0 k) j) i)
  have hDef : SetTheory.doubleton x y ∈ definablePowerSet (constructibleHierarchy α) := by
    apply mem_definablePowerSet_of_evalInSet
      ((.rel Language.Eq.eq ![#0, #1]) ⋎ (.rel Language.Eq.eq ![#0, #2]) :
        Semisentence ℒₛₑₜ 3) ![x, y] h
    · intro z hz
      rcases mem_doubleton_iff.mp hz with rfl | rfl
      · exact h 0
      · exact h 1
    · intro z _hz
      rw [evalInSet_or_iff, evalInSet_rel_iff, evalInSet_rel_iff]
      exact mem_doubleton_iff
  refine ⟨succ α, hα.succ, ?_⟩
  rwa [constructibleHierarchy_succ hα]

theorem IsConstructible.singleton {x : V} (hx : IsConstructible x) :
    IsConstructible (SetTheory.singleton x) := hx.doubleton hx

/-- Union is defined at any transitive stage containing its parameter;
every witness in that parameter already belongs to the stage. -/
theorem IsConstructible.sUnion {x : V} (hx : IsConstructible x) :
    IsConstructible (⋃ˢ x) := by
  obtain ⟨α, hα, hxα⟩ := hx
  have hTrans := constructibleHierarchy_isTransitive hα
  have hDef : ⋃ˢ x ∈ definablePowerSet (constructibleHierarchy α) := by
    apply mem_definablePowerSet_of_evalInSet
      (∃¹ ((.rel Language.Set.Rel.mem ![#0, #2]) ⋏
        (.rel Language.Set.Rel.mem ![#1, #0])) : Semisentence ℒₛₑₜ 2)
      ![x] (fun i ↦ Fin.cases hxα (fun j ↦ Fin.elim0 j) i)
    · intro z hz
      obtain ⟨w, hw, hz⟩ := mem_sUnion_iff.mp hz
      exact hTrans.transitive w (hTrans.transitive x hxα w hw) z hz
    · intro z _hz
      simp only [evalInSet_exs_iff, evalInSet_and_iff, evalInSet_rel_iff]
      change z ∈ ⋃ˢ x ↔ ∃ w ∈ constructibleHierarchy α, w ∈ x ∧ z ∈ w
      constructor
      · intro hz
        obtain ⟨w, hw, hz⟩ := mem_sUnion_iff.mp hz
        exact ⟨w, hTrans.transitive x hxα w hw, hw, hz⟩
      · rintro ⟨w, _hwα, hw, hz⟩
        exact mem_sUnion_iff.mpr ⟨w, hw, hz⟩
  refine ⟨succ α, hα.succ, ?_⟩
  rwa [constructibleHierarchy_succ hα]

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructiblePowerSet -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The relative power set in L, collected by ambient Separation on
the actual power set. It contains precisely the constructible subsets,
not all ambient subsets of a constructible set. -/
noncomputable def constructiblePower (X : V) : V :=
  sep (℘ X) IsConstructible IsConstructible.definable

@[simp] theorem mem_constructiblePower {X Y : V} :
    Y ∈ constructiblePower X ↔ Y ⊆ X ∧ IsConstructible Y := by
  simp only [constructiblePower, mem_sep_iff, mem_power_iff]

instance constructiblePower.definable : ℒₛₑₜ-function₁[V] constructiblePower := by
  have hd : ℒₛₑₜ-relation[V] (fun P X ↦ ∀ Y, Y ∈ P ↔ Y ⊆ X ∧ IsConstructible Y) := by
    zdef
  apply hd.of_iff
  intro v
  change v 0 = constructiblePower (v 1) ↔ _
  simp only [mem_ext_iff, mem_constructiblePower]

theorem constructiblePower_subset_power (X : V) : constructiblePower X ⊆ ℘ X := sep_subset

theorem mem_constructiblePower_iff_of_constructible {X Y : V} (hY : IsConstructible Y) :
    Y ∈ constructiblePower X ↔ Y ⊆ X := by
  simp only [mem_constructiblePower, hY, and_true]

/-- All constructible subsets of X occur in a common stage, and there
they are exactly the subset defined by the fixed bounded formula Y ⊆ X.
The stage is not assumed closed under ambient power sets. -/
theorem IsConstructible.exists_constructiblePower_definition_stage {X : V}
    (hX : IsConstructible X) :
    ∃ α : V, IsOrdinal α ∧ X ∈ constructibleHierarchy α ∧
      IsSetDefinableSubset (constructibleHierarchy α) (constructiblePower X) := by
  have hSeed : ∀ Y ∈ insert X (constructiblePower X), IsConstructible Y := by
    intro Y hY
    rcases mem_insert.mp hY with rfl | hY
    · exact hX
    · exact (mem_constructiblePower.mp hY).2
  obtain ⟨α, hα, hBound⟩ := exists_constructibleHierarchy_stage_of_subset hSeed
  have hXα : X ∈ constructibleHierarchy α := hBound X (mem_insert.mpr (.inl rfl))
  have hPα : constructiblePower X ⊆ constructibleHierarchy α :=
    fun Y hY ↦ hBound Y (mem_insert.mpr (.inr hY))
  have hTrans := constructibleHierarchy_isTransitive hα
  have hDef : constructiblePower X ∈ definablePowerSet (constructibleHierarchy α) := by
    apply mem_definablePowerSet_of_evalInSet isSubsetOf ![X]
      (fun i ↦ Fin.cases hXα (fun j ↦ Fin.elim0 j) i) hPα
    intro Y hYα
    have hY : IsConstructible Y := isConstructible_of_mem_constructibleHierarchy hα hYα
    have hAbs := isSubsetOf_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) ![Y, X] Empty.elim
      (fun i ↦ Fin.cases hYα (fun j ↦ Fin.cases hXα (fun k ↦ Fin.elim0 k) j) i)
      (fun i ↦ nomatch i)
    have hSubset : evalInSet (constructibleHierarchy α) ![Y, X] Empty.elim isSubsetOf ↔ Y ⊆ X := by
      simpa only [Defined.eval_iff, Matrix.cons_val_zero, Matrix.cons_val_one] using hAbs
    exact (mem_constructiblePower_iff_of_constructible hY).trans hSubset.symm
  exact ⟨α, hα, hXα, mem_definablePowerSet.mp hDef⟩

/-- L contains its relative power set for every constructible set.
The proof bounds the set of constructible subsets before defining it
over one stage; it does not identify relative and ambient power sets. -/
theorem IsConstructible.constructiblePower {X : V} (hX : IsConstructible X) :
    IsConstructible (constructiblePower X) := by
  obtain ⟨α, hα, _hXα, hDef⟩ := hX.exists_constructiblePower_definition_stage
  apply isConstructible_of_mem_constructibleHierarchy hα.succ
  rw [constructibleHierarchy_succ hα]
  exact mem_definablePowerSet.mpr hDef

/-- The actual internal power-set witness for the transitive class L.
Subset comparison here is ambient, and is absolute on this induced class. -/
theorem IsConstructible.exists_power {X : V} (hX : IsConstructible X) :
    ∃ P : V, IsConstructible P ∧
      ∀ Y, IsConstructible Y → (Y ∈ P ↔ Y ⊆ X) :=
  ⟨SetTheory.constructiblePower X, hX.constructiblePower,
    fun _ hY ↦ mem_constructiblePower_iff_of_constructible hY⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleSeparation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Insert the additional parameter naming the separating domain after
the distinguished input, leaving every old parameter in its old order. -/
private def separationBoundEmbedding (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.cases 0 (fun i ↦ i.succ.succ)

private def separationFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 1)) :
    Semisentence ℒₛₑₜ (n + 2) :=
  (.rel Language.Set.Rel.mem ![#0, #1]) ⋏
    ((Rew.map (separationBoundEmbedding n) (id : Empty → Empty)) ▹ φ)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- Bound-variable renaming in a set carrier, through the established
subtype semantics. Only actual finite parameter tuples are used. -/
private theorem evalInSet_boundMap {n m : ℕ} (A : V)
    (φ : Semisentence ℒₛₑₜ n) (b : Fin n → Fin m)
    (e : Fin m → V) (he : ∀ i, e i ∈ A) :
    evalInSet A e Empty.elim ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      evalInSet A (e ∘ b) Empty.elim φ := by
  let : SetStructure {x : V // x ∈ A} := submodel {x : V | x ∈ A}
  let eA : Fin m → {x : V // x ∈ A} := fun i ↦ ⟨e i, he i⟩
  have hLeft : Semiformula.Evalb (M := {x : V // x ∈ A}) eA
      ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      evalInSet A e Empty.elim ((Rew.map b (id : Empty → Empty)) ▹ φ) := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      evalInSet_iff_subtype A ((Rew.map b (id : Empty → Empty)) ▹ φ) eA Empty.elim
  have hRight : Semiformula.Evalb (M := {x : V // x ∈ A}) (eA ∘ b) φ ↔
      evalInSet A (e ∘ b) Empty.elim φ := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      evalInSet_iff_subtype A φ (eA ∘ b) Empty.elim
  have hMap : Semiformula.Evalb (M := {x : V // x ∈ A}) eA
      ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      Semiformula.Evalb (M := {x : V // x ∈ A}) (eA ∘ b) φ := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      Semiformula.eval_map (M := {x : V // x ∈ A})
        b (id : Empty → Empty) eA Empty.elim φ
  exact hLeft.symm.trans (hMap.trans hRight)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem separationFormula_eval {n : ℕ} (A X : V)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (hX : X ∈ A) (he : ∀ i, e i ∈ A) (z : V) (hz : z ∈ A) :
    evalInSet A (z :> X :> e) Empty.elim (separationFormula φ) ↔
      z ∈ X ∧ evalInSet A (z :> e) Empty.elim φ := by
  have hTuple : (z :> X :> e) ∘ separationBoundEmbedding n = (z :> e) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change evalInSet A (z :> X :> e) Empty.elim
      ((.rel Language.Set.Rel.mem ![#0, #1]) ⋏
        ((Rew.map (separationBoundEmbedding n) (id : Empty → Empty)) ▹ φ)) ↔ _
  change (evalInSet A (z :> X :> e) Empty.elim
      (.rel Language.Set.Rel.mem ![#0, #1]) ∧
        evalInSet A (z :> X :> e) Empty.elim
          ((Rew.map (separationBoundEmbedding n) (id : Empty → Empty)) ▹ φ)) ↔ _
  rw [evalInSet_rel_iff, evalInSet_boundMap A φ (separationBoundEmbedding n)
    (z :> X :> e) (Fin.cases hz (Fin.cases hX he)), hTuple]
  rfl

/-- Separation in the constructible class for a fixed external formula
with an arbitrary actual finite tuple of constructible parameters.
Reflection is relative to L, and Def admits the resulting subset into
the next constructible stage. No ambient subset closure of L is assumed. -/
theorem exists_constructible_separation {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (he : ∀ i, IsConstructible (e i)) {X : V} (hX : IsConstructible X) :
    ∃ Y : V, IsConstructible Y ∧ ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ evalInClass IsConstructible (z :> e) φ := by
  have hPred : ℒₛₑₜ-predicate[V]
      (fun z ↦ evalInClass IsConstructible (z :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable IsConstructible IsConstructible.definable φ)
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact Language.DefinableFunction.projection 0
    · exact Language.DefinableFunction.const (e j)
  obtain ⟨Y, hY⟩ := separation_exists X
    (fun z ↦ evalInClass IsConstructible (z :> e) φ) hPred
  obtain ⟨α, hα, hXα, heα⟩ := exists_constructibleHierarchy_stage_for_params X hX e he
  let p : FormulaReflectionRequest := ⟨n + 1, φ⟩
  obtain ⟨δ, hδ, _hαδ, hStage, hReflect⟩ :=
    exists_constructibleHierarchy_reflecting_formula_family_limit [p]
      (constructibleHierarchy α) hα (fun x hx ↦ ⟨α, hα, hx⟩)
  have hXδ : X ∈ constructibleHierarchy δ := hStage X hXα
  have heδ (i : Fin n) : e i ∈ constructibleHierarchy δ := hStage (e i) (heα i)
  have hRef := hReflect p (List.mem_cons_self)
  have hYδ : Y ⊆ constructibleHierarchy δ := by
    intro z hz
    exact (constructibleHierarchy_isTransitive hδ.1).transitive X hXδ z ((hY z).mp hz).1
  have hDef : Y ∈ definablePowerSet (constructibleHierarchy δ) := by
    apply mem_definablePowerSet_of_evalInSet (separationFormula φ) (X :> e)
      (Fin.cases hXδ heδ) hYδ
    intro z hz
    have hφ := hRef (z :> e) (Fin.cases hz heδ)
    exact (hY z).trans ((and_congr Iff.rfl hφ.symm).trans
      (separationFormula_eval (constructibleHierarchy δ) X φ e hXδ heδ z hz).symm)
  refine ⟨Y, ?_, hY⟩
  refine ⟨succ δ, hδ.1.succ, ?_⟩
  rw [constructibleHierarchy_succ hδ.1]
  exact hDef

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleReplacement -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Fixed-formula Replacement in L with an arbitrary actual finite
tuple of constructible parameters. Ambient Replacement first collects
the native graph; stage bounding and constructible Separation then put
its image into L. Uniqueness is needed only on the specified domain X. -/
theorem exists_constructible_replacement {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V)
    (he : ∀ i, IsConstructible (e i)) {X : V} (hX : IsConstructible X)
    (hUnique : ∀ x ∈ X, ∃! y : V, IsConstructible y ∧
      evalInClass IsConstructible (x :> y :> e) φ) :
    ∃ Y : V, IsConstructible Y ∧ ∀ y : V,
      y ∈ Y ↔ IsConstructible y ∧ ∃ x ∈ X,
        evalInClass IsConstructible (x :> y :> e) φ := by
  let R (x y : V) : Prop := IsConstructible y ∧
    evalInClass IsConstructible (x :> y :> e) φ
  have hEval : ℒₛₑₜ-relation[V]
      (fun x y ↦ evalInClass IsConstructible (x :> y :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable IsConstructible IsConstructible.definable φ)
    intro i
    exact Fin.cases (Language.DefinableFunction.projection 0)
      (fun j ↦ Fin.cases (Language.DefinableFunction.projection 1)
        (fun k ↦ Language.DefinableFunction.const (e k)) j) i
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    exact (Language.DefinablePred.comp (Language.DefinableFunction.projection 1)).and hEval
  have hColl : ∃ B : V, ∀ x ∈ X, ∃ y ∈ B, R x y :=
    collection_of_total R hR (fun x hx ↦ (hUnique x hx).exists)
  obtain ⟨B, hB⟩ := hColl
  have hPairDef : ℒₛₑₜ-predicate[V] (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) :=
    hR.comp (Language.DefinableFunction₁.comp (F := kpair.π₁)
      (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction₁.comp (F := kpair.π₂)
        (Language.DefinableFunction.projection 0))
  let f : V := sep (X ×ˢ B) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) hPairDef
  have hRangeSpec (y : V) : y ∈ range f ↔ IsConstructible y ∧
      ∃ x ∈ X, evalInClass IsConstructible (x :> y :> e) φ := by
    constructor
    · intro hy
      obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
      obtain ⟨hMem, hRxy⟩ := mem_sep_iff.mp hxy
      obtain ⟨hx, _⟩ := kpair_mem_iff.mp hMem
      simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hRxy
      exact ⟨hRxy.1, x, hx, hRxy.2⟩
    · rintro ⟨hy, x, hx, hφ⟩
      obtain ⟨y', hy'B, hRy'⟩ := hB x hx
      have hyEq : y = y' := (hUnique x hx).unique ⟨hy, hφ⟩ hRy'
      subst hyEq
      refine mem_range_iff.mpr ⟨x, mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hy'B⟩, ?_⟩⟩
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hRy'
  obtain ⟨α, hα, hBound⟩ := exists_constructibleHierarchy_stage_of_subset
    (X := range f) (fun y hy ↦ ((hRangeSpec y).mp hy).1)
  obtain ⟨Y, hYConstructible, hY⟩ := exists_constructible_separation
    (relationalImageFormula φ) (X :> e) (Fin.cases hX he)
    (isConstructible_constructibleHierarchy hα)
  have hEq : Y = range f := by
    apply mem_ext
    intro y
    constructor
    · intro hy
      obtain ⟨hyStage, hyImage⟩ := (hY y).mp hy
      have hyConstructible := isConstructible_of_mem_constructibleHierarchy hα hyStage
      obtain ⟨x, _hxConstructible, hxX, hφ⟩ :=
        (evalInClass_relationalImageFormula (constructibleClass (V := V))
          φ X e hX he y hyConstructible).mp hyImage
      exact (hRangeSpec y).mpr ⟨hyConstructible, x, hxX, hφ⟩
    · intro hy
      obtain ⟨hyConstructible, x, hxX, hφ⟩ := (hRangeSpec y).mp hy
      apply (hY y).mpr
      exact ⟨hBound y hy,
        (evalInClass_relationalImageFormula (constructibleClass (V := V))
          φ X e hX he y hyConstructible).mpr ⟨x, hX.mem hxX, hxX, hφ⟩⟩
  exact ⟨range f, hEq ▸ hYConstructible, hRangeSpec⟩

/-- The class-quantified form used by the Replacement schema of the
induced constructible membership structure. The constructibility guard
on the output is explicit rather than applied to arbitrary ambient y. -/
theorem exists_constructible_replacement_on_class {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V)
    (he : ∀ i, IsConstructible (e i)) {X : V} (hX : IsConstructible X)
    (hUnique : ∀ x ∈ X, ∃! y : V, IsConstructible y ∧
      evalInClass IsConstructible (x :> y :> e) φ) :
    ∃ Y : V, IsConstructible Y ∧ ∀ y : V, IsConstructible y →
      (y ∈ Y ↔ ∃ x ∈ X, evalInClass IsConstructible (x :> y :> e) φ) := by
  obtain ⟨Y, hY, hSpec⟩ := exists_constructible_replacement φ e he hX hUnique
  exact ⟨Y, hY, fun y hy ↦ by simpa only [hy, true_and] using hSpec y⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleZermelo -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The full external Separation schema, including every assignment to
the free names of the formula. Only its finitely many occurring names
are captured; no native proper-class satisfaction predicate is used. -/
theorem constructible_modelsSeparation (φ : Semiproposition ℒₛₑₜ 1) :
    (Constructible V)↓[ℒₛₑₜ] ⊧ Axiom.separationSchema φ := by
  let M := Constructible V
  let P (ε : ℕ → M) (x : M) : Prop := Semiformula.Eval (M := M) ![x] ε φ
  suffices ∀ (ε : ℕ → M) (X : M), ∃ Y : M,
      ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ε z by
    simpa [M, models_iff, Axiom.separationSchema, Matrix.constant_eq_singleton, P] using this
  intro ε X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (z : M) : P ε z ↔
      evalInClass IsConstructible (z.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (M := M) φ ![z] ε
    have hClass := constructible_eval_iff (V := V) (Semiformula.captureParameters φ)
      (Matrix.appendr ![z] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  obtain ⟨Y, hY, hMem⟩ := exists_constructible_separation
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property) X.property
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro z
  exact (hMem z.val).trans (and_congr Iff.rfl (hBridge z).symm)

/-- All Zermelo axioms hold in the constructible class with its actual
induced membership structure. Its power-set witness is relative to L,
not the ambient power set. The ambient theory here is ZF, without AC. -/
theorem constructible_modelsZermelo : (Constructible V)↓[ℒₛₑₜ] ⊧* 𝗭 := by
  let M := Constructible V
  have hSub (x y : M) : x ⊆ y ↔ x.val ⊆ y.val :=
    subset_subtype_iff (U := constructibleClass (V := V))
      (fun _ ha _ hb ↦ ha.mem hb) x y
  refine models_theory_iff.mpr fun φ hφ ↦ ?_
  rcases hφ with hBST | hSep
  · cases hBST with
    | equality φ hφ =>
      have hEq : M↓[ℒₛₑₜ] ⊧* (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ) := inferInstance
      exact models_theory_iff.mp hEq _ hφ
    | empty_set =>
      have hEval : M↓[ℒₛₑₜ] ⊧ (“∃ e, !isEmpty e” : Sentence ℒₛₑₜ) ↔
          ∃ e : M, ∀ y : M, y ∉ e := by simp [M, models_iff, IsEmpty]
      exact hEval.mpr ⟨⟨∅, isConstructible_empty⟩, fun y hy ↦ not_mem_empty (x := y.val) hy⟩
    | extensionality =>
      have hEval : M↓[ℒₛₑₜ] ⊧ (“∀ x y, x = y ↔ ∀ z, z ∈ x ↔ z ∈ y” : Sentence ℒₛₑₜ) ↔
          ∀ x y : M, x = y ↔ ∀ z : M, z ∈ x ↔ z ∈ y := by simp [M, models_iff]
      refine hEval.mpr fun x y ↦ ⟨fun h ↦ h ▸ fun _ ↦ Iff.rfl, fun h ↦ Subtype.ext ?_⟩
      exact subset_antisymm ((hSub x y).mp (fun z hz ↦ (h z).mp hz))
        ((hSub y x).mp (fun z hz ↦ (h z).mpr hz))
    | pairing =>
      have hEval : M↓[ℒₛₑₜ] ⊧ (“∀ x y, ∃ z, ∀ w, w ∈ z ↔ w = x ∨ w = y” : Sentence ℒₛₑₜ) ↔
          ∀ x y : M, ∃ z : M, ∀ w : M, w ∈ z ↔ w = x ∨ w = y := by simp [M, models_iff]
      refine hEval.mpr fun x y ↦
        ⟨⟨doubleton x.val y.val, x.property.doubleton y.property⟩, fun w ↦ ?_⟩
      change w.val ∈ doubleton x.val y.val ↔ w = x ∨ w = y
      rw [mem_doubleton_iff]
      exact or_congr Subtype.val_injective.eq_iff Subtype.val_injective.eq_iff
    | union =>
      have hEval : M↓[ℒₛₑₜ] ⊧ (“∀ x, ∃ y, ∀ z, z ∈ y ↔ ∃ w ∈ x, z ∈ w” : Sentence ℒₛₑₜ) ↔
          ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ ∃ w : M, w ∈ x ∧ z ∈ w := by simp [M, models_iff]
      refine hEval.mpr fun x ↦ ⟨⟨⋃ˢ x.val, x.property.sUnion⟩, fun z ↦ ?_⟩
      constructor
      · intro hz
        obtain ⟨w, hwx, hzw⟩ := mem_sUnion_iff.mp hz
        exact ⟨⟨w, x.property.mem hwx⟩, hwx, hzw⟩
      · rintro ⟨w, hwx, hzw⟩
        exact mem_sUnion_iff.mpr ⟨w.val, hwx, hzw⟩
    | power_set =>
      have hEval : M↓[ℒₛₑₜ] ⊧ (“∀ x, ∃ y, ∀ z, z ∈ y ↔ z ⊆ x” : Sentence ℒₛₑₜ) ↔
          ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ z ⊆ x := by
        simp [M, models_iff, isSubsetOf, subset_def]
      refine hEval.mpr fun x ↦ ⟨⟨constructiblePower x.val, x.property.constructiblePower⟩,
        fun z ↦ (mem_constructiblePower_iff_of_constructible z.property).trans (hSub z x).symm⟩
    | infinity =>
      have hEval : M↓[ℒₛₑₜ] ⊧ (“∃ I, (∀ e, !isEmpty e → e ∈ I) ∧
          (∀ x ∈ I, ∀ x', !isSucc x' x → x' ∈ I)” : Sentence ℒₛₑₜ) ↔
          ∃ I : M, (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
            ∀ x : M, x ∈ I → ∀ x' : M,
              (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I := by
        simp [M, models_iff, val_isSucc_iff, IsEmpty]
      refine hEval.mpr ⟨⟨ω, isConstructible_omega⟩, ?_, ?_⟩
      · intro e he
        have heZero : e.val = ∅ := subset_empty_iff_eq_empty.mp (by
          intro z hz
          exact False.elim (he ⟨z, e.property.mem hz⟩ hz))
        change e.val ∈ (ω : V)
        simpa only [heZero, zero_def] using (zero_mem_ω (V := V))
      · intro x hx x' hSucc
        have hSuccVal : x'.val = succ x.val := by
          ext z
          constructor
          · intro hz
            rcases (hSucc ⟨z, x'.property.mem hz⟩).mp hz with he | hz
            · exact mem_succ_iff.mpr (Or.inl (congrArg Subtype.val he))
            · exact mem_succ_iff.mpr (Or.inr hz)
          · intro hz
            rcases mem_succ_iff.mp hz with he | hz
            · subst z
              exact (hSucc x).mpr (Or.inl rfl)
            · exact (hSucc ⟨z, x.property.mem hz⟩).mpr (Or.inr hz)
        change x'.val ∈ (ω : V)
        rw [hSuccVal]
        exact ω_succ_closed hx
    | foundation =>
      have hEval : M↓[ℒₛₑₜ] ⊧
          (“∀ x, !isNonempty x → ∃ y ∈ x, ∀ z ∈ x, z ∉ y” : Sentence ℒₛₑₜ) ↔
          ∀ x : M, (∃ z : M, z ∈ x) → ∃ y : M, y ∈ x ∧ ∀ z : M, z ∈ x → z ∉ y := by
        simp [M, models_iff, isNonempty_def]
      refine hEval.mpr fun x hx ↦ ?_
      let : IsNonempty x.val := ⟨by obtain ⟨z, hz⟩ := hx; exact ⟨z.val, hz⟩⟩
      obtain ⟨y, hyx, hMin⟩ := foundation x.val
      exact ⟨⟨y, x.property.mem hyx⟩, hyx, fun z hz ↦ hMin z.val hz⟩
  · rcases hSep with ⟨φ⟩
    exact constructible_modelsSeparation φ

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleZF -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every external Replacement instance holds in the constructible
class, with every assignment of its free parameters in that class. -/
theorem constructible_modelsReplacement (φ : Semiproposition ℒₛₑₜ 2) :
    (Constructible V)↓[ℒₛₑₜ] ⊧ Axiom.replacementSchema φ := by
  let M := Constructible V
  let P (ε : ℕ → M) (x y : M) : Prop := Semiformula.Eval (M := M) ![x, y] ε φ
  suffices ∀ ε : ℕ → M, (∀ x : M, ∃! y : M, P ε x y) →
      ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ P ε x y by
    simpa [M, models_iff, Axiom.replacementSchema, Matrix.constant_eq_singleton,
      Matrix.comp_vecCons', P] using this
  intro ε hUnique X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (x y : M) : P ε x y ↔
      evalInClass IsConstructible (x.val :> y.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (M := M) φ ![x, y] ε
    have hClass := constructible_eval_iff (V := V) (Semiformula.captureParameters φ)
      (Matrix.appendr ![x, y] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  have hUniqueAmbient : ∀ x ∈ X.val, ∃! y : V, IsConstructible y ∧
      evalInClass IsConstructible (x :> y :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    intro x hx
    let xM : M := ⟨x, X.property.mem hx⟩
    obtain ⟨y, hy, hyUnique⟩ := hUnique xM
    refine ⟨y.val, ⟨y.property, (hBridge xM y).mp hy⟩, ?_⟩
    rintro z ⟨hz, hφ⟩
    exact congrArg Subtype.val (hyUnique ⟨z, hz⟩ ((hBridge xM ⟨z, hz⟩).mpr hφ))
  obtain ⟨Y, hY, hSpec⟩ := exists_constructible_replacement_on_class
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property)
    X.property hUniqueAmbient
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, hφ⟩ := (hSpec y.val y.property).mp hy
    let xM : M := ⟨x, X.property.mem hx⟩
    exact ⟨xM, hx, (hBridge xM y).mpr hφ⟩
  · rintro ⟨x, hx, hφ⟩
    exact (hSpec y.val y.property).mpr ⟨x.val, hx, (hBridge x y).mp hφ⟩

/-- The constructible class, with inherited membership, is a model of
ZF. Both schemas range over all external formulas and all assignments
of their parameters in L. The ambient assumption is ZF alone, not AC.
This is a class-model theorem, not a uniform native class-truth predicate. -/
theorem constructible_modelsZF : (Constructible V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  refine models_theory_iff.mpr fun σ hσ ↦ ?_
  rcases hσ with hZ | hR
  · exact models_theory_iff.mp (constructible_modelsZermelo (V := V)) _ hZ
  · rcases hR with ⟨φ⟩
    exact constructible_modelsReplacement φ

/-- Equivalent formulation using fixed-formula relativization to the
definable constructible class. It includes every ZF axiom instance. -/
theorem constructible_evalInClass_ZF {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    evalInClass (IsConstructible (V := V)) ![] σ :=
  (constructible_modelsSentence_iff σ).mp
    (models_theory_iff.mp (constructible_modelsZF (V := V)) _ hσ)

end
end FFL.FirstOrder.SetTheory
