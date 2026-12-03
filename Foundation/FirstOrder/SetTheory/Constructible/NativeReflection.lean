module

public import Foundation.FirstOrder.SetTheory.Constructible.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Constructible.ExpandedLanguage
public import Foundation.FirstOrder.SetTheory.Constructible.Hierarchy
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelClosure
public import Foundation.FirstOrder.SetTheory.Constructible.SchematicReplay
public import Foundation.FirstOrder.SetTheory.Model.Reflection
public import Foundation.FirstOrder.SetTheory.Model.Transitive
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Foundation.FirstOrder.SetTheory.Provability.TaitAxioms
public import Foundation.FirstOrder.SetTheory.Provability.ZFProvability
public import Foundation.FirstOrder.SetTheory.Regularity.Hierarchy

/-!
# Constructible Native Reflection and Schematic Witness Closure

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### ConstructibleSchematicWitnessCollection -/

namespace FFL.FirstOrder.SetTheory
section
variable {E : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

/-- The witness predicate is a genuine formula of the expanded language,
not membership in a set coding a relation. -/
def expandedCollectionSentence (φ : Semisentence L[E] 2) : Sentence L[E] :=
  “∀ A, ∃ B, ∀ x ∈ A, (∃ y, !φ x y) → ∃ y ∈ B, !φ x y”

/-- A *single* constructible stage collects witnesses to the given class
relation for every input in A that has any constructible witness. A need
not be constructible, and different inputs may have many witnesses. -/
def expandedConstructibleCollectionSentence (φ : Semisentence L[E] 2) : Sentence L[E] :=
  let C := isConstructibleFormula.lMap (Language.toSetWithRelations E)
  let H := constructibleHierarchyFormula.lMap (Language.toSetWithRelations E)
  “∀ A, ∃ α B, !H B α ∧ ∀ x ∈ A, (∃ y, !C y ∧ !φ x y) → ∃ y ∈ B, !φ x y”

section Model
variable {V : Type*} [Nonempty V] [SetStructure V] [s : Tarski.Structure L[E] V]
    [Tarski.Structure.Eq L[E] V] [V↓[L[E]] ⊧* (expandedSetZFAxioms E).toTheory]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem expandedSetZF_collection_rank_bound
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → Prop) (hR : L[E]-relation[V] R) (A : V) :
    ∃ γ : V, IsOrdinal γ ∧ ∀ x ∈ A, (∃ y : V, R x y) → ∃ y ∈ cumulativeHierarchy γ, R x y :=
  collection_rank_bound_in_setExpansion hred (fun P hP X ↦
    expandedSetZF_separation_definable hred X P hP)
    (expandedSetZF_replacement_definable_total hred) R hR A

theorem expandedSetZF_constructible_witness_stage
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → Prop) (hR : L[E]-relation[V] R) (A : V) :
    ∃ α : V, IsOrdinal α ∧ ∀ x ∈ A, (∃ y : V, IsConstructible y ∧ R x y) →
      ∃ y ∈ constructibleHierarchy α, R x y := by
  let := hR
  let : L[E]-predicate[V] IsConstructible :=
    definable_in_setExpansion hred IsConstructible.definable
  obtain ⟨γ, _, h⟩ := expandedSetZF_collection_rank_bound hred
    (fun x y ↦ IsConstructible y ∧ R x y) (by zdef) A
  let D : V := sep (cumulativeHierarchy γ) IsConstructible IsConstructible.definable
  obtain ⟨α, hα, hD⟩ := exists_constructibleHierarchy_stage_of_subset (X := D)
    (fun _ hz ↦ (mem_sep_iff.mp hz).2)
  refine ⟨α, hα, fun x hx he ↦ ?_⟩
  obtain ⟨y, hy, hL, hRxy⟩ := h x hx he
  exact ⟨y, hD y (mem_sep_iff.mpr ⟨hy, hL⟩), hRxy⟩

end Model

private def matrixRelation {M : Type*} [Tarski.Structure L[E] M] (φ : Semisentence L[E] 2) (x y :
  M) : Prop :=
  Semiformula.Evalb (M := M) ![x, y] φ

private instance matrixRelation_defined {M : Type*} [Tarski.Structure L[E] M] (φ : Semisentence
  L[E] 2) :
    L[E]-relation[M] (matrixRelation φ) via φ := by
  refine ⟨fun e ↦ ?_⟩
  change Semiformula.Evalb (M := M) e φ ↔ Semiformula.Evalb (M := M) ![e 0, e 1] φ
  exact (congrArg (fun v ↦ Semiformula.Evalb (M := M) v φ) (show e = ![e 0,
    e 1] from Matrix.fun_eq_vec_two e)).to_iff

theorem expandedZF_proves_collection (φ : Semisentence L[E] 2) :
    (expandedSetZFAxioms E).toTheory ⊢ expandedCollectionSentence φ := by
  apply expandedSetZF_provable_of_models.{0} E
  intro M _ _ s _ _ _ _ hred
  suffices ∀ A : M, ∃ B : M, ∀ x ∈ A, ∀ y : M, Semiformula.Evalb (M := M) ![x, y] φ →
      ∃ z ∈ B, Semiformula.Evalb (M := M) ![x, z] φ by
    simpa [expandedCollectionSentence, models_iff] using this
  intro A
  obtain ⟨γ, _, h⟩ := expandedSetZF_collection_rank_bound hred (matrixRelation φ)
    (matrixRelation_defined φ).to_definable A
  exact ⟨cumulativeHierarchy γ, fun x hx y hy ↦ h x hx ⟨y, hy⟩⟩

theorem expandedZF_proves_constructibleCollection (φ : Semisentence L[E] 2) :
    (expandedSetZFAxioms E).toTheory ⊢ expandedConstructibleCollectionSentence φ := by
  apply expandedSetZF_provable_of_models.{0} E
  intro M _ _ s _ _ _ _ hred
  let : L[E]-predicate[M] IsConstructible via (isConstructibleFormula.lMap
    (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ by
      rw [Semiformula.eval_lMap, hred]
      exact eval_isConstructibleFormula e Empty.elim⟩
  let : Defined (fun e : Fin 2 → M ↦ IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      (constructibleHierarchyFormula.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ by
      rw [Semiformula.eval_lMap, hred]
      exact eval_constructibleHierarchyFormula e Empty.elim⟩
  suffices ∀ A : M, ∃ α : M, IsOrdinal α ∧
      ∀ x ∈ A, ∀ y : M, IsConstructible y → Semiformula.Evalb (M := M) ![x, y] φ →
        ∃ z ∈ constructibleHierarchy α, Semiformula.Evalb (M := M) ![x, z] φ by
    simpa [expandedConstructibleCollectionSentence, models_iff] using this
  intro A
  obtain ⟨α, hα, h⟩ := expandedSetZF_constructible_witness_stage hred (matrixRelation φ)
    (matrixRelation_defined φ).to_definable A
  exact ⟨α, hα, fun x hx y hL hy ↦ h x hx ⟨y, hL, hy⟩⟩

/-- Actual native ZF proofs of both Collection and the constructible
witness bound for a supplied arbitrary-depth binary predicate. The body
has the two indicated arguments and no hidden free names. -/
theorem nativeZFProvable_schematic_witness_collection {V : Type*} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {p : V} (hp : IsInternalSetFormula (∅ : V) (2 : V) p) :
    let I := nativeSetPredicateExpansion hp
    let P : Semisentence (Language.setWithRelations (Language.SingleSetRelation 2)) 2 :=
      .rel (Language.singleSetRelationSymbol 2) ![#0, #1]
    InternalSetZFProvable (I.value (expandedCollectionSentence P : Proposition _)) ∧
      InternalSetZFProvable (I.value (expandedConstructibleCollectionSentence P : Proposition _)) :=
  ⟨expandedSinglePredicateZF_replay hp (expandedZF_proves_collection _),
    expandedSinglePredicateZF_replay hp (expandedZF_proves_constructibleCollection _)⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFreeParameterComprehension -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Close the free names of a unary formula behind its distinguished
argument. Slot zero remains the variable being tested; free name i becomes
bound slot i+1. No assumption of external finiteness enters the operation. -/
noncomputable def internalSetPackUnaryParameters (k p : V) : V :=
  internalSetSubst ∅ (succ k) (internalSetBoundLift ∅ k ∅)
    (internalSetShiftMap ∅ k (internalSetFreeClosureMap k)) p

private theorem unaryBoundMap_typed {k : V} (hk : k ∈ (ω : V)) :
    internalSetBoundLift (∅ : V) k ∅ ∈ internalSetTerms ∅ (succ k) ^ (1 : V) :=
  internalSetBoundLift_mem_function zero_mem_ω hk (IsInternalAssignment.empty _).2

theorem IsInternalSetFormula.packUnaryParameters {k p : V} (hk : k ∈ (ω : V))
    (hp : IsInternalSetFormula k (1 : V) p) :
    IsInternalSetFormula (∅ : V) (succ k) (internalSetPackUnaryParameters k p) :=
  hp.subst (ω_succ_closed hk) (unaryBoundMap_typed hk)
    (internalSetShiftMap_mem_function (internalSetFreeClosureMap_mem_function hk))

theorem internalSetEval_packUnaryParameters {A k p v x : V}
    (hp : IsInternalSetFormula k (1 : V) p)
    (hv : IsInternalAssignment A k v) (hx : x ∈ A) :
    InternalSetEval A ∅ ∅ (assignmentPrepend A k x v) (internalSetPackUnaryParameters k p) ↔
      InternalSetUnaryTruth A k v p x := by
  have he := (IsInternalAssignment.empty A).2
  have hb := (IsInternalAssignment.empty (internalSetTerms (∅ : V) k)).2
  have hf := internalSetFreeClosureMap_mem_function hv.1
  unfold internalSetPackUnaryParameters InternalSetUnaryTruth
  rw [internalSetEval_subst hp (ω_succ_closed hv.1) (unaryBoundMap_typed hv.1)
    (internalSetShiftMap_mem_function hf) he (hv.prepend hx),
    internalSetSubstitutionValues_shiftMap hf he hv hx,
    internalSetSubstitutionValues_freeClosureMap hv,
    internalSetSubstitutionValues_boundLift zero_mem_ω hb he hv hx,
    internalSetSubstitutionValues_empty]

/-- A truth subset over a set carrier has an actual native Def witness
when the free assignment is given on a native finite context. -/
theorem internalSetDefinedSubset_mem_definablePowerSet_of_finite {A k v p : V}
    (hp : IsInternalSetFormula k (1 : V) p) (hv : IsInternalAssignment A k v) :
    internalSetDefinedSubset A k v p ∈ definablePowerSet A := by
  apply mem_definablePowerSet_of_native (internalSetDefinedSubset_subset _ _ _ _)
    (hp.packUnaryParameters hv.1) hv
  intro x hx
  exact (mem_internalSetDefinedSubset.trans (and_iff_right hx)).trans
    (internalSetEval_packUnaryParameters hp hv hx).symm

/-- An omega-assignment need not belong to the structure. Only a finite
restriction sufficient for the particular internally coded formula is used as
the parameter tuple over A. -/
theorem internalSetDefinedSubset_mem_definablePowerSet {A ε p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hε : ε ∈ A ^ (ω : V)) :
    internalSetDefinedSubset A (ω : V) ε p ∈ definablePowerSet A := by
  obtain ⟨k, hk, hpK⟩ := hp.exists_finite_free_bound
  have hSub : k ⊆ (ω : V) := IsOrdinal.ω.transitive k hk
  have hMap : ∀ i ∈ k, ε ‘ i ∈ A :=
    fun i hi ↦ range_subset_of_mem_function hε _ (value_mem_range hε (hSub i hi))
  have hDef : ℒₛₑₜ-function₁[V] (fun i : V ↦ ε ‘ i) := by zdef
  let v := graphOfDefinable k A (fun i ↦ ε ‘ i) hDef
  have hv : v ∈ A ^ k := graphOfDefinable_mem_function hDef hMap
  have heq : internalSetDefinedSubset A (ω : V) ε p = internalSetDefinedSubset A k v p := by
    ext x
    simp only [mem_internalSetDefinedSubset]
    apply and_congr_right
    intro hx
    exact (internalSetEval_mono_free hpK hSub ((IsInternalAssignment.empty A).prepend hx)
      (fun i hi ↦ value_graphOfDefinable hDef hMap hi)).symm
  rw [heq]
  exact internalSetDefinedSubset_mem_definablePowerSet_of_finite hpK ⟨hk, hv⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleSchematicWitnessClosure -/

namespace FFL.FirstOrder.SetTheory
section
variable {E : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

/-- Every constructible witness required by an input from the new stage
can be found inside that very stage, not merely in its successor. The
strict lower bound and nonsuccessorship express a nonzero limit ordinal. -/
def expandedConstructibleWitnessClosureSentence (φ : Semisentence L[E] 2) : Sentence L[E] :=
  let O := IsOrdinal.dfn.lMap (Language.toSetWithRelations E)
  let S := succ.dfn.lMap (Language.toSetWithRelations E)
  let C := isConstructibleFormula.lMap (Language.toSetWithRelations E)
  let H := constructibleHierarchyFormula.lMap (Language.toSetWithRelations E)
  “∀ β, !O β → ∃ δ A, β ∈ δ ∧ (¬ ∃ γ, !S δ γ) ∧ !H A δ ∧
    ∀ x ∈ A, (∃ y, !C y ∧ !φ x y) → ∃ y ∈ A, !φ x y”

section Model
variable {V : Type*} [Nonempty V] [SetStructure V] [s : Tarski.Structure L[E] V]
    [Tarski.Structure.Eq L[E] V] [Tarski.Structure.Mem L[E] V]
    [V↓[L[E]] ⊧* (expandedSetZFAxioms E).toTheory] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Tarski.Structure.Mem L[E] V] in
/-- Least ordinal choice for predicates in the expansion, with a fixed
default off the ordinals. It uses Separation only for traces on a set. -/
theorem expandedSetZF_ordinal_choice
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (P : V → V → Prop) (hP : L[E]-relation[V] P)
    (hOrd : ∀ α ζ, P α ζ → IsOrdinal ζ) (hEx : ∀ α, IsOrdinal α → ∃ ζ, P α ζ) :
    ∃ g : V → V, (L[E]-function₁[V] g) ∧ ∀ α, IsOrdinal α → P α (g α) := by
  classical
  let := hP
  let : L[E]-predicate[V] IsOrdinal := definable_in_setExpansion hred (by infer_instance)
  let : L[E]-relation[V] (fun a b : V ↦ a ⊆ b) := definable_in_setExpansion hred (by zdef)
  let Q (α ζ : V) := (IsOrdinal α ∧ P α ζ ∧ ∀ η, P α η → ζ ⊆ η) ∨ (¬ IsOrdinal α ∧ ζ = (∅ : V))
  have hQ : L[E]-relation[V] Q := by unfold Q; zdef
  have hu (α : V) : ∃! ζ, Q α ζ := by
    by_cases hα : IsOrdinal α
    · obtain ⟨u, hu⟩ := hEx α hα
      obtain ⟨ζ, _, hp, hl⟩ := exists_least_ordinal_of_set_traces (P α)
        (fun β _ ↦ expandedSetZF_separation_definable hred (succ β) (P α) (by zdef)) ⟨u,
          hOrd α u hu, hu⟩
      refine ⟨ζ, Or.inl ⟨hα, hp, fun η h ↦ hl η (hOrd α η h) h⟩, ?_⟩
      rintro η (⟨_, h, hle⟩ | ⟨h, _⟩)
      · exact subset_antisymm (hle ζ hp) (hl η (hOrd α η h) h)
      · exact (h hα).elim
    · refine ⟨∅, Or.inr ⟨hα, rfl⟩, ?_⟩
      rintro η (⟨h, _⟩ | ⟨_, h⟩)
      · exact (hα h).elim
      · exact h
  let g (α : V) := (hu α).choose
  have hg (α : V) : Q α (g α) := (hu α).choose_spec.1
  have hgDef : L[E]-function₁[V] g := by
    have hd : L[E]-relation[V] (fun ζ α ↦ Q α ζ) := by let := hQ; zdef
    apply hd.of_iff
    intro v
    exact ⟨fun h ↦ h.symm ▸ hg (v 1), fun h ↦ (hu (v 1)).choose_spec.2 _ h⟩
  refine ⟨g, hgDef, ?_⟩
  intro α hα
  rcases hg α with ⟨_, h, _⟩ | ⟨h, _⟩
  · exact h
  · exact (h hα).elim

theorem expandedSetZF_constructible_witness_closure
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → Prop) (hR : L[E]-relation[V] R) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧
      ∀ x ∈ constructibleHierarchy δ, (∃ y : V, IsConstructible y ∧ R x y) →
        ∃ y ∈ constructibleHierarchy δ, R x y := by
  let := hR
  let : L[E]-predicate[V] IsOrdinal := definable_in_setExpansion hred (by infer_instance)
  let : L[E]-predicate[V] IsConstructible :=
    definable_in_setExpansion hred IsConstructible.definable
  let : L[E]-function₁[V] constructibleHierarchy :=
    definable_in_setExpansion hred constructibleHierarchy.definable
  let P (α ζ : V) := IsOrdinal ζ ∧ α ∈ ζ ∧ ∀ x ∈ constructibleHierarchy α,
    (∃ y : V, IsConstructible y ∧ R x y) → ∃ y ∈ constructibleHierarchy ζ, R x y
  have hP : L[E]-relation[V] P := by unfold P; zdef
  have hEx (α : V) (hα : IsOrdinal α) : ∃ ζ : V, P α ζ := by
    obtain ⟨u, hu, h⟩ :=
      expandedSetZF_constructible_witness_stage hred R hR (constructibleHierarchy α)
    let ζ := succ (α ∪ u)
    let := hu
    let := hα
    let : IsOrdinal (α ∪ u) := IsOrdinal.union
    have huζ : u ∈ ζ := mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_union_right α u))
    have hζ : IsOrdinal ζ := IsOrdinal.succ
    refine ⟨ζ, hζ, mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_union_left α u)), ?_⟩
    intro x hx hxy
    obtain ⟨y, hy, hr⟩ := h x hx hxy
    exact ⟨y, constructibleHierarchy_mono hu hζ (hζ.transitive _ huζ) _ hy, hr⟩
  obtain ⟨g, hg, hgP⟩ := expandedSetZF_ordinal_choice hred P hP (fun _ _ h ↦ h.1) hEx
  obtain ⟨δ, hδ, hβδ, hcof⟩ := expandedSetZF_exists_limit_of_ordinal_step hred g hg
    (fun α hα ↦ ⟨(hgP α hα).1, (hgP α hα).2.1⟩) hβ
  refine ⟨δ, hδ, hβδ, ?_⟩
  intro x hx hxy
  obtain ⟨α, hα, hxα⟩ := (mem_constructibleHierarchy_limit hδ).mp hx
  obtain ⟨ξ, hξ, hαξ, hgξ⟩ := hcof α hα
  have hh := hgP ξ (hδ.1.of_mem hξ)
  obtain ⟨y, hy, hr⟩ :=
    hh.2.2 x (constructibleHierarchy_mono (hδ.1.of_mem hα) (hδ.1.of_mem hξ) hαξ _ hxα) hxy
  exact ⟨y, constructibleHierarchy_mono hh.1 hδ.1 (hδ.1.transitive _ hgξ) _ hy, hr⟩

end Model

theorem expandedZF_proves_constructibleWitnessClosure (φ : Semisentence L[E] 2) :
    (expandedSetZFAxioms E).toTheory ⊢ expandedConstructibleWitnessClosureSentence φ := by
  apply expandedSetZF_provable_of_models.{0} E
  intro M _ _ s _ _ _ _ hred
  let R (x y : M) : Prop := Semiformula.Evalb (M := M) ![x, y] φ
  let hR : L[E]-relation[M] R via φ := by
    refine ⟨fun e ↦ ?_⟩
    exact (congrArg (fun v ↦ Semiformula.Evalb (M := M) v φ) (show e = ![e 0,
      e 1] from Matrix.fun_eq_vec_two e)).to_iff
  let : L[E]-predicate[M] IsOrdinal via (IsOrdinal.dfn.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ by
      rw [Semiformula.eval_lMap, hred]
      exact Defined.eval_iff (M := M) (φ := IsOrdinal.dfn) e⟩
  let : L[E]-function₁[M] succ via (succ.dfn.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ by
      rw [Semiformula.eval_lMap, hred]
      exact Defined.eval_iff (M := M) (φ := succ.dfn) e⟩
  let : L[E]-predicate[M] IsConstructible via (isConstructibleFormula.lMap
    (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ by
      rw [Semiformula.eval_lMap, hred]
      exact eval_isConstructibleFormula e Empty.elim⟩
  let : Defined (fun e : Fin 2 → M ↦ IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      (constructibleHierarchyFormula.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ by
      rw [Semiformula.eval_lMap, hred]
      exact eval_constructibleHierarchyFormula e Empty.elim⟩
  suffices ∀ β : M, IsOrdinal β → ∃ δ : M, β ∈ δ ∧ (∀ γ : M, δ ≠ succ γ) ∧ IsOrdinal δ ∧
      ∀ x ∈ constructibleHierarchy δ, ∀ y : M, IsConstructible y →
        Semiformula.Evalb (M := M) ![x, y] φ →
        ∃ z ∈ constructibleHierarchy δ, Semiformula.Evalb (M := M) ![x, z] φ by
    simpa [expandedConstructibleWitnessClosureSentence, models_iff] using this
  intro β hβ
  obtain ⟨δ, hδ, hβδ, h⟩ := expandedSetZF_constructible_witness_closure hred R hR.to_definable hβ
  refine ⟨δ, hβδ, ?_, hδ.1, ?_⟩
  · exact fun γ hg ↦ mem_irrefl δ (hg ▸ hδ.2.2 γ (hg ▸ mem_succ_self γ))
  · exact fun x hx y hy hr ↦ h x hx ⟨y, hy, hr⟩

/-- Generate an actual native proof for the input predicate, even when its
logical depth is nonstandard. This is witness closure, not disquotation. -/
theorem nativeZFProvable_schematic_witness_closure {V : Type*} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {p : V} (hp : IsInternalSetFormula (∅ : V) (2 : V) p) :
    let I := nativeSetPredicateExpansion hp
    let P : Semisentence (Language.setWithRelations (Language.SingleSetRelation 2)) 2 :=
      .rel (Language.singleSetRelationSymbol 2) ![#0, #1]
    InternalSetZFProvable (I.value (expandedConstructibleWitnessClosureSentence P : Proposition
      _)) :=
  expandedSinglePredicateZF_replay hp (expandedZF_proves_constructibleWitnessClosure _)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleNativeSchemaWitnesses -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem parameter_at_fresh_name {A ε X k : V} (hε : ε ∈ A ^ (ω : V)) (hX : X ∈ A)
    (hk : k ∈ (ω : V)) :
    ∃ η ∈ A ^ (ω : V), η ‘ k = X ∧ ∀ j ∈ k, η ‘ j = ε ‘ j := by
  classical
  let f := fun i : V ↦ if i = k then X else ε ‘ i
  have hD : ℒₛₑₜ-function₁[V] f := by
    have h : ℒₛₑₜ-relation[V] (fun z i ↦ (i = k ∧ z = X) ∨ (i ≠ k ∧ z = ε ‘ i)) := by zdef
    apply h.of_iff
    intro u
    change u 0 = (if u 1 = k then X else ε ‘ (u 1)) ↔ _
    by_cases hc : u 1 = k <;> simp [hc]
  have hMap : ∀ i ∈ (ω : V), f i ∈ A := by
    intro i hi
    by_cases hc : i = k
    · simpa only [f, ite_eq_left hc] using hX
    · simpa only [f, ite_eq_right hc] using
        range_subset_of_mem_function hε _ (value_mem_range hε hi)
  let η := graphOfDefinable (ω : V) A f hD
  have hη : η ∈ A ^ (ω : V) := graphOfDefinable_mem_function hD hMap
  have hVal (i : V) (hi : i ∈ (ω : V)) : η ‘ i = f i :=
    value_graphOfDefinable hD hMap hi
  refine ⟨η, hη, by simpa [f] using hVal k hk, ?_⟩
  intro i hi
  have hne : i ≠ k := fun he ↦ mem_irrefl k (he ▸ hi)
  simpa only [f, ite_eq_right hne] using hVal i (IsOrdinal.ω.transitive k hk i hi)

/-- Add a test that the newest bound variable belongs to X, retaining every
value of the original parameter assignment used by the native formula. The
other bound slots are unchanged. -/
theorem exists_internalSet_restrict_first_parameter {A X ε n p : V} (hX : X ∈ A)
    (hε : ε ∈ A ^ (ω : V)) (hn : n ∈ (ω : V)) (hp : IsInternalSetFormula (ω : V) (succ n) p) :
    ∃ η ∈ A ^ (ω : V), ∃ q, IsInternalSetFormula (ω : V) (succ n) q ∧
      ∀ v : V, IsInternalAssignment A n v → ∀ x ∈ A,
        (InternalSetEval A (ω : V) η (assignmentPrepend A n x v) q ↔
          x ∈ X ∧ InternalSetEval A (ω : V) ε (assignmentPrepend A n x v) p) := by
  obtain ⟨k, hk, hpK⟩ := hp.exists_finite_free_bound
  obtain ⟨η, hη, hkX, hAgree⟩ := parameter_at_fresh_name hε hX hk
  have hZero : (0 : V) ∈ succ n := by
    let := IsOrdinal.nat hn
    exact IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  have hb : IsInternalSetTerm (ω : V) (succ n) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr ⟨ω_succ_closed hn, hZero⟩
  have hf : IsInternalSetTerm (ω : V) (succ n) (internalSetFvar k) :=
    isInternalSetTerm_fvar_iff.mpr ⟨ω_succ_closed hn, hk⟩
  let t := internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetFvar k)
  have ht : IsInternalSetFormula (ω : V) (succ n) t :=
    isInternalSetFormula_rel_iff.mpr ⟨ω_succ_closed hn, by simp, hb, hf⟩
  refine ⟨η, hη, internalSetAnd t p, isInternalSetFormula_and_iff.mpr ⟨ht, hp⟩, ?_⟩
  intro v hv x hx
  have hA := hv.prepend hx
  have hEq : InternalSetEval A (ω : V) η (assignmentPrepend A n x v) p ↔
      InternalSetEval A (ω : V) ε (assignmentPrepend A n x v) p :=
    (internalSetEval_mono_free (ε := ε) hpK (IsOrdinal.ω.transitive k hk) hA
        (fun j hj ↦ (hAgree j hj).symm)).symm.trans
      (internalSetEval_mono_free hpK (IsOrdinal.ω.transitive k hk) hA (fun _ _ ↦ rfl))
  rw [internalSetEval_and hA ht hp, hEq]
  change (InternalSetEval A (ω : V) η _ (internalSetRel (1 : V) _ _) ∧ _) ↔ _
  rw [internalSetEval_rel hA (by simp : (1 : V) ∈ (2 : V)) hb hf, internalSetAtomicTruth_mem,
    internalSetTermValue_bvar, internalSetTermValue_fvar, assignmentPrepend_zero hv hx, hkX]

section Stage
variable {α : V} (hOrd : IsOrdinal α)
local notation "A" => constructibleHierarchy α
include hOrd

/-- The actual separated subset of X cut out by any native formula over
L_α belongs to L_(α+1). There is no standardness requirement on p or ε. -/
theorem exists_constructibleHierarchy_succ_native_separation {X ε p : V}
    (hX : X ∈ A) (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hε : ε ∈ A ^ (ω : V)) :
    ∃ Y ∈ constructibleHierarchy (succ α), ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![z]) p := by
  obtain ⟨η, hη, q, hq, hEval⟩ := exists_internalSet_restrict_first_parameter hX hε zero_mem_ω hp
  refine ⟨internalSetDefinedSubset A (ω : V) η q, ?_, ?_⟩
  · rw [constructibleHierarchy_succ hOrd]
    exact internalSetDefinedSubset_mem_definablePowerSet hq hη
  · intro z
    rw [mem_internalSetDefinedSubset]
    by_cases hz : z ∈ A
    · rw [and_iff_right hz, hEval _ (IsInternalAssignment.empty A) z hz]
      rfl
    · have hzX : z ∉ X := fun hx ↦
      hz ((constructibleHierarchy_isTransitive hOrd).transitive X hX z hx)
      simp [hz, hzX]

/-- The image of X under a native binary relation evaluated in L_α,
restricted to witnesses in that stage, is already in L_(α+1). This does
not require functionality and does not assert that unbounded L-witnesses
are in this stage. -/
theorem exists_constructibleHierarchy_succ_native_range {X ε p : V}
    (hX : X ∈ A) (hp : IsInternalSetFormula (ω : V) (2 : V) p) (hε : ε ∈ A ^ (ω : V)) :
    ∃ Y ∈ constructibleHierarchy (succ α), ∀ y : V,
      y ∈ Y ↔ y ∈ A ∧ ∃ x ∈ X, InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x,
        y]) p := by
  obtain ⟨η, hη, q, hq, hEval⟩ :=
    exists_internalSet_restrict_first_parameter hX hε (ofNat_mem_ω 1) hp
  have hCode : IsInternalSetFormula (ω : V) (1 : V) (internalSetExs q) :=
    isInternalSetFormula_exs_iff.mpr ⟨ofNat_mem_ω 1, hq⟩
  refine ⟨internalSetDefinedSubset A (ω : V) η (internalSetExs q), ?_, ?_⟩
  · rw [constructibleHierarchy_succ hOrd]
    exact internalSetDefinedSubset_mem_definablePowerSet hCode hη
  · intro y
    rw [mem_internalSetDefinedSubset]
    apply and_congr_right
    intro hy
    have hv := (IsInternalAssignment.empty A).prepend hy
    rw [internalSetEval_exs hv hq]
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x, (hEval _ hv x hx).mp h⟩
    · rintro ⟨x, hx, h⟩
      have hTrans : IsTransitive A := constructibleHierarchy_isTransitive hOrd
      have hxA := hTrans.transitive X hX x hx
      exact ⟨x, hxA, (hEval _ hv x hxA).mpr ⟨hx, h⟩⟩

end Stage
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleSchematicFamilyWitnessClosure -/

namespace FFL.FirstOrder.SetTheory
section
variable {E : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

/-- Close one limit stage simultaneously under witnesses for every tag in a
set and every native finite tuple from the stage. The tags need not be
constructible. The arities need not be externally standard. -/
theorem expandedSetZF_constructible_family_witness_closure
    {V : Type*} [Nonempty V] [SetStructure V] [s : Tarski.Structure L[E] V]
    [Tarski.Structure.Eq L[E] V] [Tarski.Structure.Mem L[E] V]
    [V↓[L[E]] ⊧* (expandedSetZFAxioms E).toTheory] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → V → Prop) (hR : L[E]-relation₃[V] R) (I : V) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ ∀ i ∈ I, ∀ n v : V,
      IsInternalAssignment (constructibleHierarchy δ) n v →
      (∃ w : V, IsConstructible w ∧ R i v w) → ∃ w ∈ constructibleHierarchy δ, R i v w := by
  let := hR
  let : L[E]-predicate[V] IsOrdinal := definable_in_setExpansion hred (by infer_instance)
  let : L[E]-predicate[V] IsConstructible :=
    definable_in_setExpansion hred IsConstructible.definable
  let : L[E]-function₁[V] constructibleHierarchy :=
    definable_in_setExpansion hred constructibleHierarchy.definable
  let : L[E]-function₁[V] internalFiniteAssignments :=
    definable_in_setExpansion hred internalFiniteAssignments.definable
  let : L[E]-function₁[V] kpair.π₁ := definable_in_setExpansion hred kpair.π₁.definable
  let : L[E]-function₁[V] kpair.π₂ := definable_in_setExpansion hred kpair.π₂.definable
  let packed (k w : V) := R (kpair.π₁ k) (kpair.π₂ k) w
  have hPacked : L[E]-relation[V] packed := by unfold packed; zdef
  let Bound (α ζ : V) := IsOrdinal ζ ∧ ∀ i ∈ I, ∀ t ∈
    internalFiniteAssignments (constructibleHierarchy α),
    (∃ w : V, IsConstructible w ∧ R i t w) → ∃ w ∈ constructibleHierarchy ζ, R i t w
  have hBound : L[E]-relation[V] Bound := by unfold Bound; zdef
  have hGet (α : V) : ∃ ζ : V, IsConstructible ζ ∧ Bound α ζ := by
    obtain ⟨ζ, hζ, h⟩ := expandedSetZF_constructible_witness_stage hred packed hPacked
      (I ×ˢ internalFiniteAssignments (constructibleHierarchy α))
    refine ⟨ζ, isConstructible_of_isOrdinal hζ, hζ, ?_⟩
    intro i hi t ht hEx
    simpa only [packed, kpair.π₁_kpair, kpair.π₂_kpair] using
      h ⟨i, t⟩ₖ (kpair_mem_iff.mpr ⟨hi, ht⟩) (by simpa only [packed, kpair.π₁_kpair,
        kpair.π₂_kpair] using hEx)
  obtain ⟨δ, hδ, hβδ, h⟩ := expandedSetZF_constructible_witness_closure hred Bound hBound hβ
  refine ⟨δ, hδ, hβδ, ?_⟩
  intro i hi n v hv hEx
  obtain ⟨α, hα, hvα⟩ := constructibleHierarchy_isContinuousTransitiveChain.captures_assignment
    constructibleHierarchy.definable hδ hv.mem_internalFiniteAssignments
  obtain ⟨ζ, hζδ, hζ, hh⟩ :=
    h α ((ordinal_mem_constructibleHierarchy_iff hδ.1 (hδ.1.of_mem hα)).mpr hα) (hGet α)
  obtain ⟨w, hw, hr⟩ := hh i hi v hvα hEx
  have hζlt := (ordinal_mem_constructibleHierarchy_iff hδ.1 hζ).mp hζδ
  exact ⟨w, constructibleHierarchy_mono hζ hδ.1 (hδ.1.transitive _ hζlt) _ hw, hr⟩

def IsInternalAssignment.nativeDfn : Semisentence ℒₛₑₜ 3 :=
  f“A n v. n ∈ !isω ∧ v ∈ !function.dfn A n”

instance IsInternalAssignment.nativeDefined {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ]
  ⊧* 𝗭𝗙] :
    ℒₛₑₜ-relation₃[V] IsInternalAssignment via IsInternalAssignment.nativeDfn :=
  ⟨fun e ↦ by simp [IsInternalAssignment.nativeDfn, IsInternalAssignment]⟩

/-- One object sentence quantifies over the entire index set and over internal
assignments; the formula supplied as the schema body has three arguments. -/
def expandedConstructibleFamilyWitnessClosureSentence (φ : Semisentence L[E] 3) : Sentence L[E] :=
  let O := IsOrdinal.dfn.lMap (Language.toSetWithRelations E)
  let S := succ.dfn.lMap (Language.toSetWithRelations E)
  let C := isConstructibleFormula.lMap (Language.toSetWithRelations E)
  let H := constructibleHierarchyFormula.lMap (Language.toSetWithRelations E)
  let T := IsInternalAssignment.nativeDfn.lMap (Language.toSetWithRelations E)
  “∀ I β, !O β → ∃ δ A, β ∈ δ ∧ (¬ ∃ γ, !S δ γ) ∧ !H A δ ∧
    ∀ i ∈ I, ∀ n v, !T A n v → (∃ w, !C w ∧ !φ i v w) → ∃ w ∈ A, !φ i v w”

theorem expandedZF_proves_constructibleFamilyWitnessClosure (φ : Semisentence L[E] 3) :
    (expandedSetZFAxioms E).toTheory ⊢ expandedConstructibleFamilyWitnessClosureSentence φ := by
  apply expandedSetZF_provable_of_models.{0} E
  intro M _ _ s _ _ _ _ hred
  let R (i v w : M) : Prop := Semiformula.Evalb (M := M) ![i, v, w] φ
  let hR : L[E]-relation₃[M] R via φ :=
    ⟨fun e ↦ (congrArg (fun v ↦ Semiformula.Evalb (M := M) v φ) (show e = ![e 0, e 1,
      e 2] from Matrix.fun_eq_vec_three e)).to_iff⟩
  let : L[E]-predicate[M] IsOrdinal via (IsOrdinal.dfn.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ by
      rw [Semiformula.eval_lMap, hred]
      exact Defined.eval_iff (M := M) (φ := IsOrdinal.dfn) e⟩
  let : L[E]-function₁[M] succ via (succ.dfn.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ by
      rw [Semiformula.eval_lMap, hred]
      exact Defined.eval_iff (M := M) (φ := succ.dfn) e⟩
  let : L[E]-predicate[M] IsConstructible via (isConstructibleFormula.lMap
    (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ by
      rw [Semiformula.eval_lMap, hred]
      exact eval_isConstructibleFormula e Empty.elim⟩
  let : Defined (fun e : Fin 2 → M ↦ IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      (constructibleHierarchyFormula.lMap (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ by
      rw [Semiformula.eval_lMap, hred]
      exact eval_constructibleHierarchyFormula e Empty.elim⟩
  let : L[E]-relation₃[M] IsInternalAssignment via (IsInternalAssignment.nativeDfn.lMap
    (Language.toSetWithRelations E)) :=
    ⟨fun e ↦ by
      rw [Semiformula.eval_lMap, hred]
      exact Defined.eval_iff (M := M) (φ := IsInternalAssignment.nativeDfn) e⟩
  suffices ∀ I β : M, IsOrdinal β → ∃ δ : M, β ∈ δ ∧ (∀ γ : M, δ ≠ succ γ) ∧ IsOrdinal δ ∧
      ∀ i ∈ I, ∀ n v : M, IsInternalAssignment (constructibleHierarchy δ) n v →
        ∀ w : M, IsConstructible w → Semiformula.Evalb (M := M) ![i, v, w] φ →
        ∃ u ∈ constructibleHierarchy δ, Semiformula.Evalb (M := M) ![i, v, u] φ by
    simpa [expandedConstructibleFamilyWitnessClosureSentence, models_iff] using this
  intro I β hβ
  obtain ⟨δ, hδ, hβδ, h⟩ :=
    expandedSetZF_constructible_family_witness_closure hred R hR.to_definable I hβ
  refine ⟨δ, hβδ, ?_, hδ.1, ?_⟩
  · exact fun γ hg ↦ mem_irrefl δ (hg ▸ hδ.2.2 γ (hg ▸ mem_succ_self γ))
  · exact fun i hi n v hv w hw hr ↦ h i hi n v hv ⟨w, hw, hr⟩

def schematicFamilyWitnessRelation : Semisentence (Language.setWithRelations
  (Language.SingleSetRelation 3)) 3 :=
  .rel (Language.singleSetRelationSymbol 3) ![#0, #1, #2]

theorem nativeZFProvable_schematic_family_witness_closure {V : Type*} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {p : V} (hp : IsInternalSetFormula (∅ : V) (3 : V) p) :
    let I := nativeSetPredicateExpansion hp
    InternalSetZFProvable (I.value (expandedConstructibleFamilyWitnessClosureSentence
      schematicFamilyWitnessRelation : Proposition _)) :=
  expandedSinglePredicateZF_replay hp (expandedZF_proves_constructibleFamilyWitnessClosure _)

/-- A single ZF theorem, not a family indexed by external formula codes. -/
theorem zf_proves_schematicConstructibleFamilyWitnessClosure :
    𝗭𝗙 ⊢ schematicZFReplaySentence (expandedConstructibleFamilyWitnessClosureSentence
      schematicFamilyWitnessRelation) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_constructibleFamilyWitnessClosure _)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleSchematicReflectionSentences -/

namespace FFL.FirstOrder.SetTheory
section

/-- The interpreted predicate is an open binary formula: only its two arguments
are available. The predicate code itself is quantified in the replay sentence. -/
def schematicWitnessRelation : Semisentence (Language.setWithRelations
  (Language.SingleSetRelation 2)) 2 :=
  .rel (Language.singleSetRelationSymbol 2) ![#0, #1]

/-- ZF proves that every native binary predicate has a native proof of its
Collection instance, even when the model's formula depth is nonstandard. -/
theorem zf_proves_schematicWitnessCollection :
    𝗭𝗙 ⊢ schematicZFReplaySentence (expandedCollectionSentence schematicWitnessRelation) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_collection _)

/-- Without choosing individual witnesses, there is a uniform proof that one
constructible stage collects the constructible witnesses for a set of inputs. -/
theorem zf_proves_schematicConstructibleWitnessCollection :
    𝗭𝗙 ⊢ schematicZFReplaySentence (expandedConstructibleCollectionSentence
      schematicWitnessRelation) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_constructibleCollection _)

/-- The resulting stage may instead be taken arbitrarily high, limit indexed,
and closed under constructible witnesses for its own inputs. This is a
syntactic schema theorem, not a truth predicate for the class L. -/
theorem zf_proves_schematicConstructibleWitnessClosure :
    𝗭𝗙 ⊢ schematicZFReplaySentence (expandedConstructibleWitnessClosureSentence
      schematicWitnessRelation) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_constructibleWitnessClosure _)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleNativeBoundedSchemas -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every definable, possibly partial relation with constructible outputs
and at most one output per input has a common constructible stage bounding
all outputs on a set. The relation itself need not be definable *in* L. -/
theorem exists_constructible_stage_of_functional_relation {X : V} (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) (hL : ∀ x ∈ X, ∀ y, R x y → IsConstructible y)
    (hUnique : ∀ x ∈ X, ∀ y z, R x y → R x z → y = z) :
    ∃ α : V, IsOrdinal α ∧ ∀ x ∈ X, ∀ y, R x y → y ∈ constructibleHierarchy α := by
  obtain ⟨B, hB⟩ := collection_of_definable R hR X
  let S := sep B IsConstructible IsConstructible.definable
  obtain ⟨α, hα, hαS⟩ := exists_constructibleHierarchy_stage_of_subset (X := S)
    (fun _ hy ↦ (mem_sep_iff.mp hy).2)
  refine ⟨α, hα, fun x hx y hy ↦ ?_⟩
  obtain ⟨z, hz, hRz⟩ := hB x hx ⟨y, hy⟩
  obtain rfl := hUnique x hx z y hRz hy
  exact hαS z (mem_sep_iff.mpr ⟨hz, hL x hx z hRz⟩)

private theorem stage_for_parameters {X ε : V} (hX : IsConstructible X)
    (hεL : ∀ z ∈ range ε, IsConstructible z) :
    ∃ α : V, IsOrdinal α ∧ X ∈ constructibleHierarchy α ∧ range ε ⊆ constructibleHierarchy α := by
  obtain ⟨α, hα, h⟩ := exists_constructibleHierarchy_stage_of_subset (X := insert X (range ε)) (by
    intro z hz
    rcases mem_insert.mp hz with rfl | hzr
    · exact hX
    · exact hεL z hzr)
  exact ⟨α, hα, h X (mem_insert.mpr (.inl rfl)), fun z hz ↦ h z (mem_insert.mpr (.inr hz))⟩

/-- Separation in L for the uniform native bounded truth predicate. Only
the values of the free assignment have to belong to L, not its graph. -/
theorem exists_constructible_native_bounded_separation {X ε p : V}
    (hX : IsConstructible X) (hε : ε ∈ range ε ^ (ω : V))
    (hεL : ∀ z ∈ range ε, IsConstructible z) (hp : IsInternalBoundedFormula (ω : V) (1 : V) p) :
    ∃ Y : V, IsConstructible Y ∧ ∀ z : V, z ∈ Y ↔
      z ∈ X ∧ InternalSetBoundedTruth (ω : V) ε (quoteNativeTuple ![z]) p := by
  obtain ⟨α, hα, hXA, hεA⟩ := stage_for_parameters hX hεL
  let A := constructibleHierarchy α
  have ht : IsTransitive A := constructibleHierarchy_isTransitive hα
  have hε' := mem_function_of_mem_function_of_subset hε hεA
  obtain ⟨Y, hY, hYspec⟩ :=
    exists_constructibleHierarchy_succ_native_separation hα hXA hp.formula hε'
  refine ⟨Y, isConstructible_of_mem_constructibleHierarchy hα.succ hY, fun z ↦ ?_⟩
  rw [hYspec]
  apply and_congr_right
  intro hz
  have hs : ∀ i : Fin 1, (![z] : Fin 1 → V) i ∈ A :=
    Fin.forall_fin_succ.mpr ⟨ht.transitive X hXA z hz, fun i ↦ i.elim0⟩
  rw [hp.boundedTruth_iff_eval ht hε' (quoteNativeTuple_valid _ hs),
    quoteNativeTuple_eq_quoteInternalAssignment _ hs]

/-- Range/Replacement in L for native Δ₀ bodies of unrestricted depth.
Partial functions are allowed. Ambient Collection bounds actual constructible
outputs, before the separated range is formed in a successor L stage. -/
theorem exists_constructible_native_bounded_range {X ε p : V}
    (hX : IsConstructible X) (hε : ε ∈ range ε ^ (ω : V)) (hεL : ∀ z ∈ range ε, IsConstructible z)
    (hp : IsInternalBoundedFormula (ω : V) (2 : V) p)
    (hUnique : ∀ x ∈ X, ∀ y z : V, IsConstructible y → IsConstructible z →
      InternalSetBoundedTruth (ω : V) ε (quoteNativeTuple ![x, y]) p →
      InternalSetBoundedTruth (ω : V) ε (quoteNativeTuple ![x, z]) p → y = z) :
    ∃ Y : V, IsConstructible Y ∧ ∀ y : V, y ∈ Y ↔ IsConstructible y ∧
      ∃ x ∈ X, InternalSetBoundedTruth (ω : V) ε (quoteNativeTuple ![x, y]) p := by
  let R (x y : V) : Prop := IsConstructible y ∧
    InternalSetBoundedTruth (ω : V) ε (quoteNativeTuple ![x, y]) p
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    apply Language.Definable.and
    · exact Language.DefinablePred.comp (Language.DefinableFunction.projection 1)
    · refine Language.DefinableRel₄.comp (P := InternalSetBoundedTruth) (.const (ω : V)) (.const ε)
        ?_ (.const p)
      exact quoteNativeTuple_function_definable _ (fun i ↦ Fin.cases (.projection 0)
        (fun j ↦ Fin.cases (.projection 1) (fun k ↦ k.elim0) j) i)
  obtain ⟨β, hβ, hOut⟩ := exists_constructible_stage_of_functional_relation R hR
    (fun _ _ _ hy ↦ hy.1) (fun x hx y z hy hz ↦ hUnique x hx y z hy.1 hz.1 hy.2 hz.2)
  obtain ⟨α, hα, hXA, hεA⟩ := stage_for_parameters hX hεL
  let δ := α ∪ β
  let A := constructibleHierarchy δ
  have hδ : IsOrdinal δ := by
    let := hα
    let := hβ
    exact IsOrdinal.union
  have hαδ := constructibleHierarchy_mono hα hδ (subset_union_left α β)
  have hβδ := constructibleHierarchy_mono hβ hδ (subset_union_right α β)
  have hXδ := hαδ X hXA
  have ht : IsTransitive A := constructibleHierarchy_isTransitive hδ
  have hε' := mem_function_of_mem_function_of_subset hε (subset_trans hεA hαδ)
  obtain ⟨Y, hY, hYspec⟩ := exists_constructibleHierarchy_succ_native_range hδ hXδ hp.formula hε'
  have heq {x y : V} (hx : x ∈ X) (hy : y ∈ A) :
      InternalSetBoundedTruth (ω : V) ε (quoteNativeTuple ![x, y]) p ↔
        InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x, y]) p := by
    have hs : ∀ i : Fin 2, (![x, y] : Fin 2 → V) i ∈ A :=
      Fin.forall_fin_succ.mpr ⟨ht.transitive X hXδ x hx, Fin.forall_fin_succ.mpr ⟨hy, fun i ↦
        i.elim0⟩⟩
    rw [hp.boundedTruth_iff_eval ht hε' (quoteNativeTuple_valid _ hs),
      quoteNativeTuple_eq_quoteInternalAssignment _ hs]
  refine ⟨Y, isConstructible_of_mem_constructibleHierarchy hδ.succ hY, fun y ↦ ?_⟩
  rw [hYspec]
  constructor
  · rintro ⟨hy, x, hx, h⟩
    exact ⟨isConstructible_of_mem_constructibleHierarchy hδ hy, x, hx, (heq hx hy).mpr h⟩
  · rintro ⟨hy, x, hx, h⟩
    have hyA := hβδ y (hOut x hx y ⟨hy, h⟩)
    exact ⟨hyA, x, hx, (heq hx hyA).mp h⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleNativeSchemaWitnessSentence -/

namespace FFL.FirstOrder.SetTheory
section

/-- Single object-language predicate stating both one-step witness
properties for carriers A (source) and B (target). The code p and the
possibly internally nonstandard parameter sequence E are quantified. -/
def nativeSchemaStageWitnesses.dfn : Semisentence ℒₛₑₜ 2 := f“A B.
  (∀ X ∈ A, ∀ p, ∀ E ∈ !function.dfn A (!isω),
    !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat 1).name)) p →
      ∃ Y ∈ B, ∀ z, z ∈ Y ↔ (z ∈ X ∧
        !assignmentPrepend.dfn A (!isEmpty) z (!isEmpty) ∈
          !internalSetTruthAssignments.dfn A (!isω) E p)) ∧
  (∀ X ∈ A, ∀ p, ∀ E ∈ !function.dfn A (!isω),
    !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat 2).name)) p →
      ∃ Y ∈ B, ∀ y, y ∈ Y ↔ (y ∈ A ∧ ∃ x ∈ X,
        !assignmentPrepend.dfn A (!((SetCodeExpr.nat 1).name)) x
          (!assignmentPrepend.dfn A (!isEmpty) y (!isEmpty)) ∈
          !internalSetTruthAssignments.dfn A (!isω) E p))”

/-- One sentence packages the two properties uniformly over all
constructible stages and all native codes. It does not assert reflection
between the proper class L and a set carrier. -/
def constructibleNativeSchemaWitnessSentence : Sentence ℒₛₑₜ := f“
  ∀ α A B, !constructibleHierarchyFormula A α → !constructibleHierarchyFormula B (!succ.dfn α) →
    !nativeSchemaStageWitnesses.dfn A B”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def NativeSchemaStageWitnesses (A B : V) : Prop :=
  (∀ X ∈ A, ∀ p, ∀ ε ∈ A ^ (ω : V), IsInternalSetFormula (ω : V) (1 : V) p →
    ∃ Y ∈ B, ∀ z : V, z ∈ Y ↔ z ∈ X ∧
      InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![z]) p) ∧
  (∀ X ∈ A, ∀ p, ∀ ε ∈ A ^ (ω : V), IsInternalSetFormula (ω : V) (2 : V) p →
    ∃ Y ∈ B, ∀ y : V, y ∈ Y ↔ y ∈ A ∧ ∃ x ∈ X,
      InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x, y]) p)

instance nativeSchemaStageWitnesses.defined :
    ℒₛₑₜ-relation[V] NativeSchemaStageWitnesses via nativeSchemaStageWitnesses.dfn := by
  refine ⟨fun e ↦ ?_⟩
  simp only [NativeSchemaStageWitnesses, InternalSetEval]
  simp [nativeSchemaStageWitnesses.dfn, quoteInternalAssignment, show (0 : V) = ∅ from rfl]

private instance stageGraph.defined :
    Defined (fun e : Fin 2 → V ↦ IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      constructibleHierarchyFormula :=
  ⟨fun e ↦ eval_constructibleHierarchyFormula e Empty.elim⟩

theorem zf_proves_constructibleNativeSchemaWitnessSentence :
    𝗭𝗙 ⊢ constructibleNativeSchemaWitnessSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  suffices ∀ α A B : M, IsOrdinal α → A = constructibleHierarchy α →
      IsOrdinal (succ α) → B = constructibleHierarchy (succ α) →
      NativeSchemaStageWitnesses A B by
    simpa [constructibleNativeSchemaWitnessSentence, models_iff] using this
  intro α A B hα rfl _ rfl
  exact ⟨fun _ hX _ _ hε hp ↦ exists_constructibleHierarchy_succ_native_separation hα hX hp hε,
    fun _ hX _ _ hε hp ↦ exists_constructibleHierarchy_succ_native_range hα hX hp hε⟩

theorem nativeZFProvable_constructibleNativeSchemaWitnessSentence :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V :=
      V) constructibleNativeSchemaWitnessSentence) :=
  internalSetZFProvable_of_provable zf_proves_constructibleNativeSchemaWitnessSentence

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleNativeBoundedSchemaSentence -/

namespace FFL.FirstOrder.SetTheory
section

/-- Carrier-independent tuple graphs for the free parameters of the two
schema bodies. They are ordinary graphs in the membership language. -/
def nativeBoundedUnaryTruth.dfn : Semisentence ℒₛₑₜ 3 := f“E x p.
  !InternalSetBoundedTruth.dfn (!isω) E (!singleton.dfn (!kpair.dfn (!isEmpty) x)) p”

def nativeBoundedBinaryTruth.dfn : Semisentence ℒₛₑₜ 4 := f“E x y p.
  !InternalSetBoundedTruth.dfn (!isω) E (!doubleton.dfn (!kpair.dfn (!isEmpty) x)
    (!kpair.dfn (!((SetCodeExpr.nat 1).name)) y)) p”

/-- Uniform Separation and partial functional Replacement for the native
bounded truth predicate in L. These are semantic closure assertions in ZF;
they do not postulate a satisfaction predicate for arbitrary class formulas. -/
def constructibleNativeBoundedSchemaSentence : Sentence ℒₛₑₜ := f“
  ∀ X E, !isConstructibleFormula X → E ∈ !function.dfn (!range.dfn E) (!isω) →
    (∀ z ∈ !range.dfn E, !isConstructibleFormula z) →
    ((∀ p, !IsInternalBoundedFormula.dfn (!isω) (!((SetCodeExpr.nat 1).name)) p →
      ∃ Y, !isConstructibleFormula Y ∧ ∀ z, z ∈ Y ↔ (z ∈ X ∧ !nativeBoundedUnaryTruth.dfn E z p)) ∧
     (∀ p, !IsInternalBoundedFormula.dfn (!isω) (!((SetCodeExpr.nat 2).name)) p →
       (∀ x ∈ X, ∀ y z, !isConstructibleFormula y → !isConstructibleFormula z →
          !nativeBoundedBinaryTruth.dfn E x y p → !nativeBoundedBinaryTruth.dfn E x z p → y = z) →
       ∃ Y, !isConstructibleFormula Y ∧ ∀ y, y ∈ Y ↔ (!isConstructibleFormula y ∧
          ∃ x ∈ X, !nativeBoundedBinaryTruth.dfn E x y p)))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem native_tuple_one (x : V) :
    quoteNativeTuple ![x] = ({⟨(0 : V), x⟩ₖ} : V) := by
  apply mem_ext
  intro z
  simp [mem_quoteNativeTuple]

private theorem native_tuple_two (x y : V) :
    quoteNativeTuple ![x, y] = doubleton ⟨(0 : V), x⟩ₖ ⟨(1 : V), y⟩ₖ := by
  apply mem_ext
  intro z
  simp [mem_quoteNativeTuple, Fin.exists_fin_succ]

private instance nativeBoundedUnaryTruth.defined :
    ℒₛₑₜ-relation₃[V] (fun E x p ↦ InternalSetBoundedTruth (ω : V) E (quoteNativeTuple ![x]) p)
      via nativeBoundedUnaryTruth.dfn :=
  ⟨fun e ↦ by simp [nativeBoundedUnaryTruth.dfn, native_tuple_one, zero_def]⟩

private instance nativeBoundedBinaryTruth.defined :
    ℒₛₑₜ-relation₄[V] (fun E x y p ↦ InternalSetBoundedTruth (ω : V) E (quoteNativeTuple ![x, y]) p)
      via nativeBoundedBinaryTruth.dfn :=
  ⟨fun e ↦ by simp [nativeBoundedBinaryTruth.dfn, native_tuple_two, zero_def]⟩

private instance constructible.defined :
    ℒₛₑₜ-predicate[V] IsConstructible via isConstructibleFormula :=
  ⟨fun e ↦ eval_isConstructibleFormula e Empty.elim⟩

theorem zf_proves_constructibleNativeBoundedSchemaSentence : 𝗭𝗙 ⊢
  constructibleNativeBoundedSchemaSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  suffices ∀ X E : M, IsConstructible X → E ∈ range E ^ (ω : M) →
      (∀ z ∈ range E, IsConstructible z) →
      (∀ p : M, IsInternalBoundedFormula (ω : M) (1 : M) p →
        ∃ Y : M, IsConstructible Y ∧ ∀ z : M, z ∈ Y ↔
          z ∈ X ∧ InternalSetBoundedTruth (ω : M) E (quoteNativeTuple ![z]) p) ∧
      (∀ p : M, IsInternalBoundedFormula (ω : M) (2 : M) p →
        (∀ x ∈ X, ∀ y z : M, IsConstructible y → IsConstructible z →
          InternalSetBoundedTruth (ω : M) E (quoteNativeTuple ![x, y]) p →
          InternalSetBoundedTruth (ω : M) E (quoteNativeTuple ![x, z]) p → y = z) →
        ∃ Y : M, IsConstructible Y ∧ ∀ y : M, y ∈ Y ↔ IsConstructible y ∧
          ∃ x ∈ X, InternalSetBoundedTruth (ω : M) E (quoteNativeTuple ![x, y]) p) by
    simpa [constructibleNativeBoundedSchemaSentence, models_iff] using this
  intro X E hX hE hL
  exact ⟨fun _ hp ↦ exists_constructible_native_bounded_separation hX hE hL hp,
    fun _ hp hU ↦ exists_constructible_native_bounded_range hX hE hL hp hU⟩

theorem nativeZFProvable_constructibleNativeBoundedSchemaSentence :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V :=
      V) constructibleNativeBoundedSchemaSentence) :=
  internalSetZFProvable_of_provable zf_proves_constructibleNativeBoundedSchemaSentence

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleNativeOneQuantifierReflection -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Prepend without having to choose a transitive witnessing carrier. -/
noncomputable def internalSetIntrinsicPrepend (w v : V) : V :=
  assignmentPrepend (insert w (range v)) (domain v) w v

instance internalSetIntrinsicPrepend.definable : ℒₛₑₜ-function₂[V] internalSetIntrinsicPrepend := by
  exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
    (Language.DefinableFunction₂.comp (F := insert) (.projection 0)
      (Language.DefinableFunction₁.comp (F := range) (.projection 1)))
    (Language.DefinableFunction₁.comp (F := domain) (.projection 1)) (.projection 0) (.projection 1)

theorem internalSetIntrinsicPrepend_eq {A n v w : V} (hv : IsInternalAssignment A n v) (hw : w ∈
  A) :
    internalSetIntrinsicPrepend w v = assignmentPrepend A n w v := by
  have hsub : insert w (range v) ⊆ A := by
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact hw
    · exact range_subset_of_mem_function hv.2 z h
  have hv' : IsInternalAssignment (insert w (range v)) n v :=
    ⟨hv.1, mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function hv.2)
      (fun _ h ↦ mem_insert.mpr (.inr h))⟩
  simpa only [internalSetIntrinsicPrepend, hv.domain_eq] using
    (assignmentPrepend_eq_of_subset hv' (mem_insert.mpr (.inl rfl)) hsub).symm

/-- Agreement for one unbounded binder above a bounded native body. All
remaining parameters are supplied by a native finite tuple v and the
specified free assignment E. Both polarities use the same stage. -/
def ReflectsNativeBoundedQuantifiers (A X E v p : V) : Prop :=
  (InternalSetEval A X E v (internalSetExs p) ↔ ∃ w : V, IsConstructible w ∧
    InternalSetBoundedTruth X E (internalSetIntrinsicPrepend w v) p) ∧
  (InternalSetEval A X E v (internalSetAll p) ↔ ∀ w : V, IsConstructible w →
    InternalSetBoundedTruth X E (internalSetIntrinsicPrepend w v) p)

private def boundedWitnessTest (X i v w : V) : Prop :=
  kpair.π₁ i = (0 : V) ↔ InternalSetBoundedTruth X (kpair.π₂ (kpair.π₂ i))
    (internalSetIntrinsicPrepend w v) (kpair.π₁ (kpair.π₂ i))

private theorem boundedWitnessTest_definable (X : V) : ℒₛₑₜ-relation₃[V] (boundedWitnessTest X)
  := by
  unfold boundedWitnessTest
  apply Language.Definable.biconditional
  · zdef
  · exact Language.DefinableRel₄.comp (P := InternalSetBoundedTruth) (.const X)
      (Language.DefinableFunction₁.comp (F := kpair.π₂) (Language.DefinableFunction₁.comp (F :=
        kpair.π₂) (.projection 0)))
      (Language.DefinableFunction₂.comp (F :=
        internalSetIntrinsicPrepend) (.projection 2) (.projection 1))
      (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction₁.comp (F :=
        kpair.π₂) (.projection 0)))

/-- Arbitrarily late common limit stages reflect all indicated native
Σ₁ and Π₁ tests. Formula bodies, bound contexts, and assignments need not
be standard. The indexed sets of formulas and free environments are
arbitrary; every native finite tuple of stage elements is allowed. -/
theorem exists_constructibleHierarchy_native_bounded_quantifier_reflection
    (X P Es : V) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ ∀ p ∈ P, ∀ ε ∈ Es, ∀ n v : V,
      IsInternalBoundedFormula X (succ n) p → ε ∈ constructibleHierarchy δ ^ X →
      IsInternalAssignment (constructibleHierarchy δ) n v →
        ReflectsNativeBoundedQuantifiers (constructibleHierarchy δ) X ε v p := by
  let I := (2 : V) ×ˢ (P ×ˢ Es)
  obtain ⟨δ, hδ, hβδ, _, hClosed⟩ :=
    constructibleHierarchy_isContinuousTransitiveChain.exists_family_witness_closed_limit
    constructibleHierarchy.definable (boundedWitnessTest X) (boundedWitnessTest_definable X)
    I hβ (subset_refl _)
  refine ⟨δ, hδ, hβδ, ?_⟩
  intro p hp ε hε n v hform hεA hv
  let A := constructibleHierarchy δ
  have hi {j : V} (hj : j ∈ (2 : V)) : ⟨j, ⟨p, ε⟩ₖ⟩ₖ ∈ I :=
    kpair_mem_iff.mpr ⟨hj, kpair_mem_iff.mpr ⟨hp, hε⟩⟩
  let Q := fun w : V ↦ InternalSetBoundedTruth X ε (internalSetIntrinsicPrepend w v) p
  have hEval (w : V) (hw : w ∈ A) :
      Q w ↔ InternalSetEval A X ε (assignmentPrepend A n w v) p := by
    dsimp only [Q]
    rw [internalSetIntrinsicPrepend_eq hv hw]
    exact hform.boundedTruth_iff_eval (constructibleHierarchy_isTransitive hδ.1) hεA (hv.prepend hw)
  have hFind {j : V} (hj : j ∈ (2 : V)) (hEx : ∃ w : V, IsConstructible w ∧ (j = 0 ↔ Q w)) :
      ∃ w ∈ A, j = 0 ↔ Q w := by
    have h := hClosed _ (hi hj) v hv.mem_internalFiniteAssignments
    obtain ⟨w, hw, hL, hQ⟩ := h (by
      obtain ⟨w, hL, hQ⟩ := hEx
      exact ⟨w, hL, by simpa only [boundedWitnessTest, kpair.π₁_kpair, kpair.π₂_kpair] using hQ⟩)
    exact ⟨w, hw, by simpa only [boundedWitnessTest, kpair.π₁_kpair, kpair.π₂_kpair] using hQ⟩
  unfold ReflectsNativeBoundedQuantifiers
  rw [internalSetEval_exs hv hform.formula, internalSetEval_all hv hform.formula]
  constructor
  · constructor
    · rintro ⟨w, hw, he⟩
      exact ⟨w, isConstructible_of_mem_constructibleHierarchy hδ.1 hw, (hEval w hw).mpr he⟩
    · rintro ⟨w, hw, he⟩
      obtain ⟨u, hu, h⟩ := hFind (j := 0) (by simp) ⟨w, hw, iff_of_true rfl he⟩
      exact ⟨u, hu, (hEval u hu).mp (h.mp rfl)⟩
  · constructor
    · intro h w hw
      by_contra hnot
      obtain ⟨u, hu, hne⟩ := hFind (j := 1) (by simp) ⟨w, hw, iff_of_false one_ne_zero hnot⟩
      exact one_ne_zero (hne.mpr ((hEval u hu).mpr (h u hu)))
    · intro h w hw
      exact (hEval w hw).mp (h w (isConstructible_of_mem_constructibleHierarchy hδ.1 hw))

/-- No designated list of formulas, parameters, or arities: the common
stage reflects every one-quantifier test on every native finite tuple. -/
theorem exists_constructibleHierarchy_reflects_all_native_bounded_quantifiers {β : V} (hβ :
  IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ ∀ n v p : V,
      IsInternalAssignment (constructibleHierarchy δ) n v →
        IsInternalBoundedFormula (∅ : V) (succ n) p →
        ReflectsNativeBoundedQuantifiers (constructibleHierarchy δ) ∅ ∅ v p := by
  obtain ⟨δ, hδ, hβδ, h⟩ := exists_constructibleHierarchy_native_bounded_quantifier_reflection
    (∅ : V) (cumulativeHierarchy (ω : V)) ({∅} : V) hβ
  refine ⟨δ, hδ, hβδ, fun n v p hv hp ↦ ?_⟩
  exact h p (hp.formula.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
    ∅ (by simp) n v hp (by simp [mem_function_iff]) hv

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleNativeFinitePrefixReflection -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A fixed finite prefix, from outside in. `true` denotes ∃, `false` denotes ∀. -/
noncomputable def internalSetQuantifierPrefix : List Bool → V → V
  | [], p => p
  | true :: bs, p => internalSetExs (internalSetQuantifierPrefix bs p)
  | false :: bs, p => internalSetAll (internalSetQuantifierPrefix bs p)

/-- Native arity seen by the matrix, after the prefix has been read. -/
noncomputable def internalSetPrefixArity : List Bool → V → V
  | [], n => n
  | _ :: bs, n => internalSetPrefixArity bs (succ n)

private theorem prefixFormula (bs : List Bool) {X n p : V} (hn : n ∈ (ω : V))
    (hp : IsInternalBoundedFormula X (internalSetPrefixArity bs n) p) :
    IsInternalSetFormula X n (internalSetQuantifierPrefix bs p) := by
  induction bs generalizing n with
  | nil => exact hp.formula
  | cons b bs ih =>
    cases b
    · exact isInternalSetFormula_all_iff.mpr ⟨hn, ih (ω_succ_closed hn) hp⟩
    · exact isInternalSetFormula_exs_iff.mpr ⟨hn, ih (ω_succ_closed hn) hp⟩

/-- Class-side semantics in L. Only the (standard finite) unbounded
prefix is read externally. The bounded matrix may have nonstandard depth. -/
def ConstructibleNativePrefixTruth : List Bool → V → V → V → V → Prop
  | [], X, ε, v, p => InternalSetBoundedTruth X ε v p
  | true :: bs, X, ε, v, p => ∃ w : V, IsConstructible w ∧
      ConstructibleNativePrefixTruth bs X ε (internalSetIntrinsicPrepend w v) p
  | false :: bs, X, ε, v, p => ∀ w : V, IsConstructible w →
      ConstructibleNativePrefixTruth bs X ε (internalSetIntrinsicPrepend w v) p

theorem ConstructibleNativePrefixTruth.definable (bs : List Bool) :
    ℒₛₑₜ-relation₄[V] (ConstructibleNativePrefixTruth bs) := by
  induction bs with
  | nil => exact InternalSetBoundedTruth.definable
  | cons b bs ih =>
    let := ih
    cases b <;> simp only [ConstructibleNativePrefixTruth] <;> zdef

/-- Finite lists of individually definable witness tests can be closed
at the same stage. Their formulas need not be members of a uniformly
definable (possibly infinite) family. -/
private theorem packageWitnessTests (I : V) (rs : List (V → V → V → Prop))
    (hr : ∀ r ∈ rs, ℒₛₑₜ-relation₃[V] r) :
    ∃ S : V → V → V → Prop, (ℒₛₑₜ-relation₃[V] S) ∧ ∃ J : V, ∀ A : V,
      IsFamilyWitnessClosed (fun j t w ↦ IsConstructible w ∧ S j t w) J A →
      ∀ r ∈ rs, IsFamilyWitnessClosed (fun i t w ↦ IsConstructible w ∧ r i t w) I A := by
  induction rs with
  | nil => exact ⟨fun _ _ _ ↦ False, by zdef, ∅, by simp⟩
  | cons r rs ih =>
    let := hr r (by simp)
    obtain ⟨S, hS, J, hOld⟩ := ih (fun z hz ↦ hr z (by simp [hz]))
    let := hS
    let T : V → V → V → Prop := fun j t w ↦
      (kpair.π₁ j = (0 : V) ∧ r (kpair.π₂ j) t w) ∨
      (kpair.π₁ j = (1 : V) ∧ S (kpair.π₂ j) t w)
    have hT : ℒₛₑₜ-relation₃[V] T := by unfold T; zdef
    refine ⟨T, hT, (2 : V) ×ˢ (I ∪ J), ?_⟩
    intro A h q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · intro i hi t ht ex
      have hj : ⟨(0 : V), i⟩ₖ ∈ (2 : V) ×ˢ (I ∪ J) :=
        kpair_mem_iff.mpr ⟨by simp, subset_union_left I J i hi⟩
      simpa [T] using h _ hj t ht (by simpa [T] using ex)
    · apply hOld A _ q hq
      intro i hi t ht ex
      have hj : ⟨(1 : V), i⟩ₖ ∈ (2 : V) ×ˢ (I ∪ J) :=
        kpair_mem_iff.mpr ⟨by simp, subset_union_right I J i hi⟩
      simpa [T] using h _ hj t ht (by simpa [T] using ex)

private def prefixWords : ℕ → List (List Bool)
  | 0 => [[]]
  | d+1 => [] :: (prefixWords d).map (false :: ·) ++ (prefixWords d).map (true :: ·)

private theorem mem_prefixWords (bs : List Bool) (d : ℕ) (h : bs.length ≤ d) : bs ∈
  prefixWords d := by
  induction d generalizing bs with
  | zero => cases bs <;> simp_all [prefixWords]
  | succ d ih =>
    cases bs with
    | nil => simp [prefixWords]
    | cons b bs =>
      have hb := ih bs (by simpa using h)
      cases b <;> simp [prefixWords, hb]

private def prefixWitness (bs : List Bool) (X i t w : V) : Prop :=
  kpair.π₁ i = (0 : V) ↔ ConstructibleNativePrefixTruth bs X (kpair.π₂ (kpair.π₂ i))
    (internalSetIntrinsicPrepend w t) (kpair.π₁ (kpair.π₂ i))

private theorem prefixWitness_definable (bs : List Bool) (X : V) :
    ℒₛₑₜ-relation₃[V] (prefixWitness bs X) := by
  let := ConstructibleNativePrefixTruth.definable (V := V) bs
  unfold prefixWitness
  zdef

/-- One arbitrarily late stage simultaneously reflects *all* unbounded
prefixes of length at most d on all the given native bounded matrices
and free environments. Nothing bounds the internal depth of the matrix,
or fixes the native finite length of the stage tuple. -/
theorem exists_constructibleHierarchy_native_finite_prefix_reflection
    (d : ℕ) (X P Es : V) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ ∀ bs : List Bool, bs.length ≤ d →
      ∀ p ∈ P, ∀ ε ∈ Es, ∀ n v : V,
      IsInternalBoundedFormula X (internalSetPrefixArity bs n) p → ε ∈
        constructibleHierarchy δ ^ X →
      IsInternalAssignment (constructibleHierarchy δ) n v →
      (InternalSetEval (constructibleHierarchy δ) X ε v (internalSetQuantifierPrefix bs p) ↔
        ConstructibleNativePrefixTruth bs X ε v p) := by
  let I := (2 : V) ×ˢ (P ×ˢ Es)
  let rs := (prefixWords d).map (fun bs ↦ prefixWitness bs X)
  obtain ⟨T, hT, J, hUnpack⟩ := packageWitnessTests I rs (by
    intro r hr
    obtain ⟨bs, _, rfl⟩ := List.mem_map.mp hr
    exact prefixWitness_definable bs X)
  obtain ⟨δ, hδ, hβδ, _, hClose⟩ :=
    constructibleHierarchy_isContinuousTransitiveChain.exists_family_witness_closed_limit
      constructibleHierarchy.definable T hT J hβ (subset_refl _)
  let A := constructibleHierarchy δ
  have hFind (bs : List Bool) (hb : bs.length ≤ d) {p ε n v j : V}
      (hp : p ∈ P) (hε : ε ∈ Es) (hv : IsInternalAssignment A n v) (hj : j ∈ (2 : V))
      (ex : ∃ w : V, IsConstructible w ∧
        (j = 0 ↔ ConstructibleNativePrefixTruth bs X ε (internalSetIntrinsicPrepend w v) p)) :
      ∃ w ∈ A, j = 0 ↔
        ConstructibleNativePrefixTruth bs X ε (internalSetIntrinsicPrepend w v) p := by
    have h := hUnpack A hClose _ (List.mem_map.mpr ⟨bs, mem_prefixWords bs d hb, rfl⟩)
    have hi : ⟨j, ⟨p, ε⟩ₖ⟩ₖ ∈ I := kpair_mem_iff.mpr ⟨hj, kpair_mem_iff.mpr ⟨hp, hε⟩⟩
    obtain ⟨w, hw, _, hT⟩ := h _ hi _ hv.mem_internalFiniteAssignments (by
      simpa only [prefixWitness, kpair.π₁_kpair, kpair.π₂_kpair] using ex)
    exact ⟨w, hw, by simpa only [prefixWitness, kpair.π₁_kpair, kpair.π₂_kpair] using hT⟩
  refine ⟨δ, hδ, hβδ, ?_⟩
  intro bs
  induction bs with
  | nil =>
    intro _ p _ ε _ n v hp hε hv
    exact (hp.boundedTruth_iff_eval (constructibleHierarchy_isTransitive hδ.1) hε hv).symm
  | cons b bs ih =>
    intro hb p hp ε he n v hm hε hv
    have hb' : bs.length ≤ d := by simp only [List.length_cons] at hb; omega
    have hmat := prefixFormula bs (ω_succ_closed hv.1) hm
    have hRow (w : V) (hw : w ∈ A) :
        InternalSetEval A X ε (assignmentPrepend A n w v) (internalSetQuantifierPrefix bs p) ↔
          ConstructibleNativePrefixTruth bs X ε (internalSetIntrinsicPrepend w v) p := by
      rw [internalSetIntrinsicPrepend_eq hv hw]
      exact ih hb' p hp ε he (succ n) _ hm hε (hv.prepend hw)
    cases b
    · change InternalSetEval A X ε v (internalSetAll _) ↔ ∀ w : V, IsConstructible w → _
      rw [internalSetEval_all hv hmat]
      constructor
      · intro h w hw
        by_contra hn
        obtain ⟨u, hu, hne⟩ := hFind bs hb' hp he hv (j := 1) (by simp)
          ⟨w, hw, iff_of_false one_ne_zero hn⟩
        exact one_ne_zero (hne.mpr ((hRow u hu).mp (h u hu)))
      · intro h w hw
        exact (hRow w hw).mpr (h w (isConstructible_of_mem_constructibleHierarchy hδ.1 hw))
    · change InternalSetEval A X ε v (internalSetExs _) ↔ ∃ w : V, IsConstructible w ∧ _
      rw [internalSetEval_exs hv hmat]
      constructor
      · rintro ⟨w, hw, h⟩
        exact ⟨w, isConstructible_of_mem_constructibleHierarchy hδ.1 hw, (hRow w hw).mp h⟩
      · rintro ⟨w, hw, h⟩
        obtain ⟨u, hu, hy⟩ := hFind bs hb' hp he hv (j := 0) (by simp)
          ⟨w, hw, iff_of_true rfl h⟩
        exact ⟨u, hu, (hRow u hu).mpr (hy.mp rfl)⟩

/-- In the ordinary pure language there is no need to name a set of
matrices or environments: use Vω for all native parameter-free codes. -/
theorem exists_constructibleHierarchy_reflects_all_native_finite_prefixes
    (d : ℕ) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ ∀ bs : List Bool, bs.length ≤ d → ∀ n v p : V,
      IsInternalAssignment (constructibleHierarchy δ) n v →
      IsInternalBoundedFormula (∅ : V) (internalSetPrefixArity bs n) p →
      (InternalSetEval (constructibleHierarchy δ) ∅ ∅ v (internalSetQuantifierPrefix bs p) ↔
        ConstructibleNativePrefixTruth bs ∅ ∅ v p) := by
  obtain ⟨δ, hδ, hβδ, h⟩ := exists_constructibleHierarchy_native_finite_prefix_reflection d
    (∅ : V) (cumulativeHierarchy (ω : V)) ({∅} : V) hβ
  refine ⟨δ, hδ, hβδ, fun bs hb n v p hv hp ↦ ?_⟩
  exact h bs hb p (hp.formula.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
    ∅ (by simp) n v hp (by simp [mem_function_iff]) hv

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleNativeOneQuantifierReflectionSentence -/

namespace FFL.FirstOrder.SetTheory
section

def internalSetIntrinsicPrepend.dfn : Semisentence ℒₛₑₜ 3 := f“q w v.
  q = !assignmentPrepend.dfn (!insert.dfn w (!range.dfn v)) (!domain.dfn v) w v”

/-- Agreement with truth for a single unbounded existential or universal
over a native bounded body. A and the tag data are object-language variables. -/
def ReflectsNativeBoundedQuantifiers.closedDfn : Semisentence ℒₛₑₜ 3 := f“A v p.
  (v ∈ !internalSetTruthAssignments.dfn A (!isEmpty) (!isEmpty) (!internalSetExs.dfn p) ↔
    ∃ w, !isConstructibleFormula w ∧
      !InternalSetBoundedTruth.dfn (!isEmpty) (!isEmpty) (!internalSetIntrinsicPrepend.dfn w v) p) ∧
  (v ∈ !internalSetTruthAssignments.dfn A (!isEmpty) (!isEmpty) (!internalSetAll.dfn p) ↔
    ∀ w, !isConstructibleFormula w →
      !InternalSetBoundedTruth.dfn (!isEmpty) (!isEmpty) (!internalSetIntrinsicPrepend.dfn w v) p)”

/-- With no free names all parameters are supplied in the native finite
assignment. There is no formula domain bound or restriction to numerals. -/
def constructibleNativeOneQuantifierReflectionSentence : Sentence ℒₛₑₜ := f“
  ∀ β, !IsOrdinal.dfn β → ∃ δ A, !IsOrdinal.dfn δ ∧ δ ≠ !isEmpty ∧ (¬ ∃ γ, !succ.dfn δ γ) ∧
    β ∈ δ ∧ !constructibleHierarchyFormula A δ ∧
    ∀ n ∈ !isω, ∀ v ∈ !function.dfn A n, ∀ p,
      !IsInternalBoundedFormula.dfn (!isEmpty) (!succ.dfn n) p →
      !ReflectsNativeBoundedQuantifiers.closedDfn A v p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance internalSetIntrinsicPrepend.defined :
    ℒₛₑₜ-function₂[V] internalSetIntrinsicPrepend via internalSetIntrinsicPrepend.dfn :=
  ⟨fun e ↦ by simp [internalSetIntrinsicPrepend.dfn, internalSetIntrinsicPrepend]⟩

instance ReflectsNativeBoundedQuantifiers.closedDefined :
    ℒₛₑₜ-relation₃[V] (fun A v p ↦ ReflectsNativeBoundedQuantifiers A ∅ ∅ v p)
      via ReflectsNativeBoundedQuantifiers.closedDfn :=
  ⟨fun e ↦ by simp [ReflectsNativeBoundedQuantifiers.closedDfn, ReflectsNativeBoundedQuantifiers,
    InternalSetEval]⟩

/-- ZF itself proves the simultaneous reflection sentence. This is not an
external list of assertions for standard formulas of individually fixed depth. -/
theorem zf_proves_constructibleNativeOneQuantifierReflectionSentence :
    𝗭𝗙 ⊢ constructibleNativeOneQuantifierReflectionSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  suffices ∀ β : M, IsOrdinal β → ∃ δ : M, IsOrdinal δ ∧ IsNonempty δ ∧
      (∀ γ : M, δ ≠ succ γ) ∧ β ∈ δ ∧ IsOrdinal δ ∧
      ∀ n ∈ (ω : M), ∀ v ∈ constructibleHierarchy δ ^ n, ∀ p : M,
        IsInternalBoundedFormula (∅ : M) (succ n) p →
        ReflectsNativeBoundedQuantifiers (constructibleHierarchy δ) ∅ ∅ v p by
    simpa [constructibleNativeOneQuantifierReflectionSentence, models_iff] using this
  intro β hβ
  obtain ⟨δ, hδ, hβδ, h⟩ := exists_constructibleHierarchy_reflects_all_native_bounded_quantifiers hβ
  refine ⟨δ, hδ.1, ⟨⟨β, hβδ⟩⟩, ?_, hβδ, hδ.1, ?_⟩
  · intro γ hγ
    exact mem_irrefl δ (hγ ▸ hδ.2.2 γ (hγ ▸ mem_succ_self γ))
  · intro n hn v hv p hp
    exact h n v p ⟨hn, hv⟩ hp

theorem nativeZFProvable_constructibleNativeOneQuantifierReflectionSentence :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V :=
      V) constructibleNativeOneQuantifierReflectionSentence) :=
  internalSetZFProvable_of_provable zf_proves_constructibleNativeOneQuantifierReflectionSentence

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTarskiFragmentComparison -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Local Tarski clauses, only for parents belonging to the fragment D.
The quantifier ranges over the class C. R takes a bound-variable tuple
and a formula code; the free environment ε is held fixed. -/
structure NativeFragmentClausesAt (C : V → Prop) (R : V → V → Prop) (D X ε n v : V) : Prop where
  rel : ∀ r ∈ (2 : V), ∀ t u, IsInternalSetTerm X n t → IsInternalSetTerm X n u →
    internalSetRel r t u ∈ D → (R v (internalSetRel r t u) ↔ InternalSetAtomicTruth ε v r t u)
  nrel : ∀ r ∈ (2 : V), ∀ t u, IsInternalSetTerm X n t → IsInternalSetTerm X n u →
    internalSetNRel r t u ∈ D → (R v (internalSetNRel r t u) ↔ ¬ InternalSetAtomicTruth ε v r t u)
  verum : internalSetVerum ∈ D → R v internalSetVerum
  falsum : internalSetFalsum ∈ D → ¬ R v internalSetFalsum
  conj : ∀ p q, IsInternalSetFormula X n p → IsInternalSetFormula X n q →
    internalSetAnd p q ∈ D → (R v (internalSetAnd p q) ↔ R v p ∧ R v q)
  disj : ∀ p q, IsInternalSetFormula X n p → IsInternalSetFormula X n q →
    internalSetOr p q ∈ D → (R v (internalSetOr p q) ↔ R v p ∨ R v q)
  all : ∀ p, IsInternalSetFormula X (succ n) p → internalSetAll p ∈ D →
    (R v (internalSetAll p) ↔ ∀ w : V, C w → R (internalSetIntrinsicPrepend w v) p)
  exs : ∀ p, IsInternalSetFormula X (succ n) p → internalSetExs p ∈ D →
    (R v (internalSetExs p) ↔ ∃ w : V, C w ∧ R (internalSetIntrinsicPrepend w v) p)

private theorem pair_parts {D a b : V} (hD : IsTransitive D) (h : ⟨a, b⟩ₖ ∈ D) : a ∈ D ∧ b ∈ D :=
  kpair_components_mem_of_mem_transitive (U := {x : V | x ∈ D}) (fun x hx y hy ↦
    hD.transitive x hx y hy) h

/-- A trace on the small set of pairs (tuple,formula) suffices. In particular
the ambient candidate and class need not be definable in pure set theory.
The two closure requirements are for witnesses and for counterexamples. -/
theorem nativeFragment_agrees_of_witness_closure
    {A D X ε T : V} (hD : IsTransitive D) (C : V → Prop) (R : V → V → Prop)
    (hAC : ∀ w ∈ A, C w)
    (hTrace : ∀ p ∈ D, ∀ n v : V, IsInternalAssignment A n v → (⟨v, p⟩ₖ ∈ T ↔ R v p))
    (hLaw : ∀ n v, IsInternalAssignment A n v → NativeFragmentClausesAt C R D X ε n v)
    (hFind : ∀ p ∈ D, ∀ n v : V, IsInternalAssignment A n v →
      ((∃ w : V, C w ∧ R (internalSetIntrinsicPrepend w v) p) →
        ∃ w ∈ A, R (internalSetIntrinsicPrepend w v) p) ∧
      ((∃ w : V, C w ∧ ¬ R (internalSetIntrinsicPrepend w v) p) →
        ∃ w ∈ A, ¬ R (internalSetIntrinsicPrepend w v) p))
    {n p v : V} (hp : IsInternalSetFormula X n p) (hDp : p ∈ D) (hv : IsInternalAssignment A n v) :
    R v p ↔ InternalSetEval A X ε v p := by
  let Q (n p : V) := p ∈ D → ∀ v, IsInternalAssignment A n v →
    (⟨v, p⟩ₖ ∈ T ↔ InternalSetEval A X ε v p)
  have hQ : ℒₛₑₜ-relation[V] Q := by
    unfold Q
    apply Language.Definable.imp
    · zdef
    apply Language.Definable.all
    apply Language.Definable.imp
    · zdef
    apply Language.Definable.biconditional
    · zdef
    · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const A) (.const X) (.const ε)
        (.projection 0) (.projection 2)
  have useIH {i q : V} (ih : Q i q) (hq : q ∈ D) (u : V) (hu : IsInternalAssignment A i u) :
      R u q ↔ InternalSetEval A X ε u q := (hTrace q hq i u hu).symm.trans (ih hq u hu)
  apply useIH (i := n) (q := p) _ hDp v hv
  refine IsInternalSetFormula.induction Q hQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u _ hr ht hu hD' v hv
    exact (hTrace _ hD' _ v hv).trans (((hLaw _ v hv).rel r hr t u ht hu hD').trans
      (internalSetEval_rel hv hr ht hu).symm)
  · intro n r t u _ hr ht hu hD' v hv
    exact (hTrace _ hD' _ v hv).trans (((hLaw _ v hv).nrel r hr t u ht hu hD').trans
      (internalSetEval_nrel hv hr ht hu).symm)
  · intro n _ hD' v hv
    exact (hTrace _ hD' _ v hv).trans (iff_of_true ((hLaw _ v hv).verum hD')
      (internalSetEval_verum hv))
  · intro n _ hD' v hv
    exact (hTrace _ hD' _ v hv).trans (iff_of_false ((hLaw _ v hv).falsum hD')
      (internalSetEval_falsum A X ε v))
  · intro n p q hp hq ih jh hd v hv
    have h := pair_parts hD (pair_parts hD hd).2
    exact (hTrace _ hd _ v hv).trans (((hLaw _ v hv).conj p q hp hq hd).trans
      ((and_congr (useIH ih h.1 v hv) (useIH jh h.2 v hv)).trans (internalSetEval_and hv hp
        hq).symm))
  · intro n p q hp hq ih jh hd v hv
    have h := pair_parts hD (pair_parts hD hd).2
    exact (hTrace _ hd _ v hv).trans (((hLaw _ v hv).disj p q hp hq hd).trans
      ((or_congr (useIH ih h.1 v hv) (useIH jh h.2 v hv)).trans (internalSetEval_or hv hp hq).symm))
  · intro n p _ hp ih hd v hv
    have h := (pair_parts hD hd).2
    refine (hTrace _ hd _ v hv).trans (((hLaw _ v hv).all p hp hd).trans ?_)
    rw [internalSetEval_all hv hp]
    have he (w : V) (hw : w ∈ A) : R (internalSetIntrinsicPrepend w v) p ↔
        InternalSetEval A X ε (assignmentPrepend A n w v) p := by
      rw [internalSetIntrinsicPrepend_eq hv hw]
      exact useIH ih h _ (hv.prepend hw)
    constructor
    · exact fun H w hw ↦ (he w hw).mp (H w (hAC w hw))
    · intro H w hw
      by_contra hn
      obtain ⟨u, hu, hnot⟩ := (hFind p h n v hv).2 ⟨w, hw, hn⟩
      exact hnot ((he u hu).mpr (H u hu))
  · intro n p _ hp ih hd v hv
    have h := (pair_parts hD hd).2
    refine (hTrace _ hd _ v hv).trans (((hLaw _ v hv).exs p hp hd).trans ?_)
    rw [internalSetEval_exs hv hp]
    constructor
    · intro H
      obtain ⟨w, hw, hR⟩ := (hFind p h n v hv).1 H
      exact ⟨w, hw, (useIH ih h _ (hv.prepend hw)).mp ((internalSetIntrinsicPrepend_eq hv hw) ▸ hR)⟩
    · rintro ⟨w, hw, hv'⟩
      exact ⟨w, hAC w hw,
        (internalSetIntrinsicPrepend_eq hv hw).symm ▸ ((useIH ih h _ (hv.prepend hw)).mpr hv')⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleNativeFinitePrefixReflectionSentence -/

namespace FFL.FirstOrder.SetTheory
section

/-- Object-language syntax builders for an external finite prefix. The
matrix and its arity remain object-language variables, not quoted syntax. -/
def internalSetQuantifierPrefix.dfn : List Bool → Semisentence ℒₛₑₜ 2
  | [] => f“q p. q = p”
  | true :: bs => f“q p. q = !internalSetExs.dfn (!(internalSetQuantifierPrefix.dfn bs) p)”
  | false :: bs => f“q p. q = !internalSetAll.dfn (!(internalSetQuantifierPrefix.dfn bs) p)”

def internalSetPrefixArity.dfn : List Bool → Semisentence ℒₛₑₜ 2
  | [] => f“m n. m = n”
  | _ :: bs => f“m n. m = !(internalSetPrefixArity.dfn bs) (!succ.dfn n)”

def ConstructibleNativePrefixTruth.closedDfn : List Bool → Semisentence ℒₛₑₜ 2
  | [] => f“v p. !InternalSetBoundedTruth.dfn (!isEmpty) (!isEmpty) v p”
  | true :: bs => f“v p. ∃ w, !isConstructibleFormula w ∧
      !(ConstructibleNativePrefixTruth.closedDfn bs) (!internalSetIntrinsicPrepend.dfn w v) p”
  | false :: bs => f“v p. ∀ w, !isConstructibleFormula w →
      !(ConstructibleNativePrefixTruth.closedDfn bs) (!internalSetIntrinsicPrepend.dfn w v) p”

def nativePrefixReflectionAt (bs : List Bool) : Semisentence ℒₛₑₜ 1 := f“A.
  ∀ n ∈ !isω, ∀ v ∈ !function.dfn A n, ∀ p,
    !IsInternalBoundedFormula.dfn (!isEmpty) (!(internalSetPrefixArity.dfn bs) n) p →
    (v ∈ !internalSetTruthAssignments.dfn A (!isEmpty) (!isEmpty)
      (!(internalSetQuantifierPrefix.dfn bs) p) ↔
      !(ConstructibleNativePrefixTruth.closedDfn bs) v p)”

def nativePrefixFamilyReflectionAt : List (List Bool) → Semisentence ℒₛₑₜ 1
  | [] => f“A. A = A”
  | bs :: L => f“A. !(nativePrefixReflectionAt bs) A ∧ !(nativePrefixFamilyReflectionAt L) A”

/-- One sentence demands *one* limit stage for all the selected words.
Every such stage has to work uniformly for all native matrices and tuples. -/
def constructibleNativeFinitePrefixReflectionSentence (L : List (List Bool)) : Sentence ℒₛₑₜ := f“
  ∀ β, !IsOrdinal.dfn β → ∃ δ A, !IsOrdinal.dfn δ ∧ δ ≠ !isEmpty ∧ (¬ ∃ γ, !succ.dfn δ γ) ∧
    β ∈ δ ∧ !constructibleHierarchyFormula A δ ∧ !(nativePrefixFamilyReflectionAt L) A”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance internalSetQuantifierPrefix.defined (bs : List Bool) :
    ℒₛₑₜ-function₁[V] (internalSetQuantifierPrefix bs) via internalSetQuantifierPrefix.dfn bs := by
  induction bs with
  | nil => exact ⟨fun e ↦ by simp [internalSetQuantifierPrefix.dfn, internalSetQuantifierPrefix]⟩
  | cons b bs ih =>
    let := ih
    cases b <;> exact ⟨fun e ↦ by simp [internalSetQuantifierPrefix.dfn,
      internalSetQuantifierPrefix]⟩

instance internalSetPrefixArity.defined (bs : List Bool) :
    ℒₛₑₜ-function₁[V] (internalSetPrefixArity bs) via internalSetPrefixArity.dfn bs := by
  induction bs with
  | nil => exact ⟨fun e ↦ by simp [internalSetPrefixArity.dfn, internalSetPrefixArity]⟩
  | cons b bs ih =>
    let := ih
    exact ⟨fun e ↦ by simp [internalSetPrefixArity.dfn, internalSetPrefixArity]⟩

instance ConstructibleNativePrefixTruth.closedDefined (bs : List Bool) :
    ℒₛₑₜ-relation[V] (fun v p ↦ ConstructibleNativePrefixTruth bs ∅ ∅ v p)
      via ConstructibleNativePrefixTruth.closedDfn bs := by
  induction bs with
  | nil => exact ⟨fun e ↦ by simp [ConstructibleNativePrefixTruth.closedDfn,
    ConstructibleNativePrefixTruth]⟩
  | cons b bs ih =>
    let := ih
    cases b <;> exact ⟨fun e ↦ by simp [ConstructibleNativePrefixTruth.closedDfn,
      ConstructibleNativePrefixTruth]⟩

private def Agrees (bs : List Bool) (A : V) : Prop :=
  ∀ n ∈ (ω : V), ∀ v ∈ A ^ n, ∀ p : V,
    IsInternalBoundedFormula (∅ : V) (internalSetPrefixArity bs n) p →
    (InternalSetEval A ∅ ∅ v (internalSetQuantifierPrefix bs p) ↔
      ConstructibleNativePrefixTruth bs ∅ ∅ v p)

private instance nativePrefixReflectionAt.defined (bs : List Bool) :
    ℒₛₑₜ-predicate[V] (Agrees bs) via nativePrefixReflectionAt bs :=
  ⟨fun e ↦ by simp [nativePrefixReflectionAt, Agrees, InternalSetEval]⟩

private instance nativePrefixFamilyReflectionAt.defined (L : List (List Bool)) :
    ℒₛₑₜ-predicate[V] (fun A ↦ ∀ bs ∈ L, Agrees bs A) via nativePrefixFamilyReflectionAt L := by
  induction L with
  | nil => exact ⟨fun e ↦ by simp [nativePrefixFamilyReflectionAt]⟩
  | cons bs L ih =>
    let := ih
    exact ⟨fun e ↦ by simp [nativePrefixFamilyReflectionAt]⟩

private theorem bounded_lengths (L : List (List Bool)) : ∃ d : ℕ, ∀ bs ∈ L, bs.length ≤ d := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons b L ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨max b.length d, ?_⟩
    intro bs h
    rcases List.mem_cons.mp h with rfl | hb
    · exact le_max_left _ _
    · exact le_trans (hd _ hb) (le_max_right _ _)

/-- Object-level ZF proves simultaneous reflection for every selected
finite family of unbounded prefixes above arbitrary native bounded bodies. -/
theorem zf_proves_constructibleNativeFinitePrefixReflectionSentence (L : List (List Bool)) :
    𝗭𝗙 ⊢ constructibleNativeFinitePrefixReflectionSentence L := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  suffices ∀ β : M, IsOrdinal β → ∃ δ : M, IsOrdinal δ ∧ IsNonempty δ ∧
      (∀ γ : M, δ ≠ succ γ) ∧ β ∈ δ ∧ IsOrdinal δ ∧
      ∀ bs ∈ L, Agrees bs (constructibleHierarchy δ) by
    simpa [constructibleNativeFinitePrefixReflectionSentence, models_iff] using this
  intro β hβ
  obtain ⟨d, hd⟩ := bounded_lengths L
  obtain ⟨δ, hδ, hβδ, h⟩ := exists_constructibleHierarchy_reflects_all_native_finite_prefixes d hβ
  refine ⟨δ, hδ.1, ⟨⟨β, hβδ⟩⟩, ?_, hβδ, hδ.1, ?_⟩
  · intro γ hγ
    exact mem_irrefl δ (hγ ▸ hδ.2.2 γ (hγ ▸ mem_succ_self γ))
  · intro bs hb n hn v hv p hp
    exact h bs (hd bs hb) n v p ⟨hn, hv⟩ hp

theorem nativeZFProvable_constructibleNativeFinitePrefixReflectionSentence (L : List (List Bool)) :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V)
      (constructibleNativeFinitePrefixReflectionSentence L)) :=
  internalSetZFProvable_of_provable (zf_proves_constructibleNativeFinitePrefixReflectionSentence L)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBinderAssignmentReplay -/

namespace FFL.FirstOrder.SetTheory
section

/-- Conditions on the old tuple and its extension. In particular the new
value is not required to be in the range of the old assignment. -/
def nativeBinderAssignmentGuard : Semisentence ℒₛₑₜ 4 :=
  f“n v w q. n ∈ !isω ∧ v ∈ !function.dfn (!range.dfn v) n ∧ !internalSetIntrinsicPrepend.dfn q w v”

/-- One extension works for *all* free assignments and terms. This is
why crossing a constructibility-guarded binder need not change the free
environment or assume a previously fixed carrier contains its witness. -/
def nativeBinderAssignmentLaws : Semisentence ℒₛₑₜ 4 :=
  f“n v w q. q ∈ !function.dfn (!range.dfn q) (!succ.dfn n) ∧
    !value.dfn q (!isEmpty) = w ∧
    (∀ i ∈ n, !value.dfn q (!succ.dfn i) = !value.dfn v i) ∧
    ∀ X ε t, !IsInternalSetTerm.dfn X n t →
      !internalSetTermValue.dfn ε q (!internalSetTermShift.dfn t) = !internalSetTermValue.dfn ε v t”

theorem zf_proves_nativeBinderAssignment :
    𝗭𝗙 ⊢ ∀¹* (nativeBinderAssignmentGuard 🡒 nativeBinderAssignmentLaws) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simp only [models_iff, Semiformula.eval_allClosure]
  intro e
  suffices e 0 ∈ (ω : M) → e 1 ∈ range (e 1) ^ e 0 → e 3 = internalSetIntrinsicPrepend (e 2) (e 1) →
      e 3 ∈ range (e 3) ^ succ (e 0) ∧ value (e 3) (∅ : M) = e 2 ∧
        (∀ i ∈ e 0, value (e 3) (succ i) = value (e 1) i) ∧
        ∀ X ε t : M, IsInternalSetTerm X (e 0) t →
          internalSetTermValue ε (e 3) (internalSetTermShift t) = internalSetTermValue ε (e 1) t by
    simpa [nativeBinderAssignmentGuard, nativeBinderAssignmentLaws, isEmpty_iff_eq_empty] using this
  intro hn hv hq
  let A := insert (e 2) (range (e 1))
  have ht : IsInternalAssignment A (e 0) (e 1) :=
    ⟨hn, mem_function_of_mem_function_of_subset hv (fun _ h ↦ mem_insert.mpr (.inr h))⟩
  have hw : e 2 ∈ A := mem_insert.mpr (.inl rfl)
  rw [hq, internalSetIntrinsicPrepend_eq ht hw]
  exact ⟨mem_function_range_of_mem_function (ht.prepend hw).2,
    by simpa only [zero_def] using assignmentPrepend_zero ht hw,
    fun _ hi ↦ assignmentPrepend_succ ht hw hi, fun _ _ _ h ↦ internalSetTermValue_shift h ht hw⟩

/-- The extension need not be available as an input to the proof: for
every new witness the same tuple realizes every old term and the new head. -/
def nativeBinderAssignmentExists : Semisentence ℒₛₑₜ 3 :=
  f“n v w. n ∈ !isω → v ∈ !function.dfn (!range.dfn v) n →
    ∃ q, !nativeBinderAssignmentGuard n v w q ∧ !nativeBinderAssignmentLaws n v w q”

theorem zf_proves_nativeBinderAssignmentExists : 𝗭𝗙 ⊢ ∀¹* nativeBinderAssignmentExists := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  have hl := models_of_provable (M := M) inferInstance zf_proves_nativeBinderAssignment
  simp only [models_iff, Semiformula.eval_allClosure] at hl ⊢
  intro e
  let q := internalSetIntrinsicPrepend (e 2) (e 1)
  suffices e 0 ∈ (ω : M) → e 1 ∈ range (e 1) ^ e 0 →
      ∃ q : M, M ⊧/![e 0, e 1, e 2, q] nativeBinderAssignmentGuard ∧
        M ⊧/![e 0, e 1, e 2, q] nativeBinderAssignmentLaws by
    simpa [nativeBinderAssignmentExists] using this
  intro hn hv
  have hg : M ⊧/![e 0, e 1, e 2, q] nativeBinderAssignmentGuard := by
    simp [nativeBinderAssignmentGuard, hn, hv, q]
  refine ⟨q, hg, ?_⟩
  have hh := hl ![e 0, e 1, e 2, q]
  exact (LogicalConnective.HomClass.map_imply _ _ _).mp hh hg

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A proof transformation at arbitrary native open terms, keeping the
entire side context. The new variable and all older free labels may be
nonstandard. Only the arity of the rule, not that of the tuple v, is four. -/
theorem nativeZFReplay_binderAssignment {Γ b : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (4 : V))
    (hg : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleInstance b nativeBinderAssignmentGuard) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleInstance b nativeBinderAssignmentLaws) Γ) := by
  have hΓ : IsInternalSetSequent Γ := hg.sequent.subset (by intro x hx; simp [hx])
  have h := nativeZFRule_replay _ zf_proves_nativeBinderAssignment hΓ hb
  rw [nativeRuleInstance_imp] at h
  exact h.modusPonens_context hg

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetPartialTruthStep -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- One positive truth step on syntax trees, for an arbitrary quantifier
domain C. Unlike a satisfaction relation this is defined only in terms
of a *previous* candidate, with no recursion on a proper class. -/
def nativePartialTruthStep (C : V → Prop) (ε : V) (R : V → V → Prop) (v p : V) : Prop :=
  (∃ r t u, p = internalSetRel r t u ∧ InternalSetAtomicTruth ε v r t u) ∨
  (∃ r t u, p = internalSetNRel r t u ∧ ¬ InternalSetAtomicTruth ε v r t u) ∨
  p = internalSetVerum ∨
  (∃ a b, p = internalSetAnd a b ∧ R v a ∧ R v b) ∨
  (∃ a b, p = internalSetOr a b ∧ (R v a ∨ R v b)) ∨
  (∃ a, p = internalSetAll a ∧ ∀ w : V, C w → R (internalSetIntrinsicPrepend w v) a) ∨
  (∃ a, p = internalSetExs a ∧ ∃ w : V, C w ∧ R (internalSetIntrinsicPrepend w v) a)

variable (C : V → Prop) (ε : V) (R : V → V → Prop)

@[simp] theorem nativePartialTruthStep_rel (v r t u : V) :
    nativePartialTruthStep C ε R v (internalSetRel r t u) ↔ InternalSetAtomicTruth ε v r t u := by
  simp [nativePartialTruthStep, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

@[simp] theorem nativePartialTruthStep_nrel (v r t u : V) :
    nativePartialTruthStep C ε R v (internalSetNRel r t u) ↔
      ¬ InternalSetAtomicTruth ε v r t u := by
  simp [nativePartialTruthStep, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

@[simp] theorem nativePartialTruthStep_verum (v : V) :
    nativePartialTruthStep C ε R v internalSetVerum := by
  simp [nativePartialTruthStep, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

@[simp] theorem nativePartialTruthStep_falsum (v : V) :
    ¬ nativePartialTruthStep C ε R v internalSetFalsum := by
  simp [nativePartialTruthStep, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetFalsum,
    internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

@[simp] theorem nativePartialTruthStep_and (v p q : V) :
    nativePartialTruthStep C ε R v (internalSetAnd p q) ↔ R v p ∧ R v q := by
  simp [nativePartialTruthStep, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

@[simp] theorem nativePartialTruthStep_or (v p q : V) :
    nativePartialTruthStep C ε R v (internalSetOr p q) ↔ R v p ∨ R v q := by
  simp [nativePartialTruthStep, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

@[simp] theorem nativePartialTruthStep_all (v p : V) :
    nativePartialTruthStep C ε R v (internalSetAll p) ↔ ∀ w : V, C w →
      R (internalSetIntrinsicPrepend w v) p := by
  simp [nativePartialTruthStep, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]

@[simp] theorem nativePartialTruthStep_exs (v p : V) :
    nativePartialTruthStep C ε R v (internalSetExs p) ↔ ∃ w : V, C w ∧
      R (internalSetIntrinsicPrepend w v) p := by
  simp [nativePartialTruthStep, internalSetRel, internalSetNRel, internalSetVerum,
    internalSetAnd, internalSetOr, internalSetAll, internalSetExs, kpair_iff]


/-- Only agreement at *strictly smaller* formula ranks is needed for one
truth step. No condition is required for codes outside that initial segment. -/
theorem nativePartialTruthStep_mono_below {R S : V → V → Prop} {v p : V}
    (h : ∀ u q, rank q ∈ rank p → R u q → S u q) :
    nativePartialTruthStep C ε R v p → nativePartialTruthStep C ε S v p := by
  rintro (h₀ | h₁ | h₂ | ⟨a, b, rfl, ha, hb⟩ | ⟨a, b, rfl, hab⟩ | ⟨a, rfl, ha⟩ | ⟨a, rfl, w, hw,
    ha⟩)
  · exact Or.inl h₀
  · exact Or.inr (Or.inl h₁)
  · exact Or.inr (Or.inr (Or.inl h₂))
  · exact (nativePartialTruthStep_and ..).mpr
      ⟨h _ a (rank_lt_internalSetAnd_left a b) ha, h _ b (rank_lt_internalSetAnd_right a b) hb⟩
  · exact (nativePartialTruthStep_or ..).mpr
      (hab.imp (h _ a (rank_lt_internalSetOr_left a b)) (h _ b (rank_lt_internalSetOr_right a b)))
  · exact (nativePartialTruthStep_all ..).mpr (fun w hw ↦
    h _ a (rank_lt_internalSetAll a) (ha w hw))
  · exact (nativePartialTruthStep_exs ..).mpr ⟨w, hw, h _ a (rank_lt_internalSetExs a) ha⟩

def NativePartialTruthCoherent (C : V → Prop) (ε : V) (R : V → V → Prop) (α : V) : Prop :=
  ∀ v p : V, rank p ∈ α → (R v p ↔ nativePartialTruthStep C ε R v p)

/-- Extending the test by one layer preserves all earlier answers and
adds a rank. This is uniform in the ordinal and in the candidate itself. -/
theorem NativePartialTruthCoherent.succ {C : V → Prop} {ε : V} {R : V → V → Prop} {α : V}
    (h : NativePartialTruthCoherent C ε R α) (hα : IsOrdinal α) :
    NativePartialTruthCoherent C ε (nativePartialTruthStep C ε R) (succ α) := by
  intro v p hp
  have hsmall (u q : V) (hq : rank q ∈ rank p) : R u q ↔ nativePartialTruthStep C ε R u q := by
    rcases mem_succ_iff.mp hp with he | hi
    · exact h u q (he ▸ hq)
    · exact h u q (hα.transitive _ hi _ hq)
  exact ⟨nativePartialTruthStep_mono_below C ε (fun u q hq ↦ (hsmall u q hq).mp),
    nativePartialTruthStep_mono_below C ε (fun u q hq ↦ (hsmall u q hq).mpr)⟩

/-- Rank coherence suffices for the typed laws on the whole rank fragment.
The tuple and the free-name domain are arbitrary. -/
theorem NativePartialTruthCoherent.clauses {C : V → Prop} {ε : V} {R : V → V → Prop} {α : V}
    (h : NativePartialTruthCoherent C ε R α) (hα : IsOrdinal α) (X n v : V) :
    NativeFragmentClausesAt C R (cumulativeHierarchy α) X ε n v := by
  have he (p : V) (hp : p ∈ cumulativeHierarchy α) :=
    h v p (rank_mem_of_mem_cumulativeHierarchy hα hp)
  exact {
    rel := fun r _ t u _ _ hd ↦ (he _ hd).trans (nativePartialTruthStep_rel ..)
    nrel := fun r _ t u _ _ hd ↦ (he _ hd).trans (nativePartialTruthStep_nrel ..)
    verum := fun hd ↦ (he _ hd).mpr (nativePartialTruthStep_verum ..)
    falsum := fun hd hR ↦ nativePartialTruthStep_falsum C ε R v ((he _ hd).mp hR)
    conj := fun p q _ _ hd ↦ (he _ hd).trans (nativePartialTruthStep_and ..)
    disj := fun p q _ _ hd ↦ (he _ hd).trans (nativePartialTruthStep_or ..)
    all := fun p _ hd ↦ (he _ hd).trans (nativePartialTruthStep_all ..)
    exs := fun p _ hd ↦ (he _ hd).trans (nativePartialTruthStep_exs ..) }

end
end FFL.FirstOrder.SetTheory
